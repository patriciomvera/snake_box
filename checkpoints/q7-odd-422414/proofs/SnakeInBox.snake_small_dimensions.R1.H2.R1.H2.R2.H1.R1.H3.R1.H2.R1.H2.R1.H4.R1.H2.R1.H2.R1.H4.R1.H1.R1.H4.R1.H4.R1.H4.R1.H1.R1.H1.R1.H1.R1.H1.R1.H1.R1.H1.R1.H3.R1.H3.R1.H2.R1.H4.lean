import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2575820 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 15033213024) (lf 548875) (lf 548875)) (lf 1482805) (lf 53332555702301) (lf 3326265)) (node (lf 10035389090457605750792) (lf 1581121) (lf 128108608643239) (lf 3391851)) (node (lf 319523) (lf 129206375243915) (lf 13577380161132188991568) (lf 14630977626)) (node (lf 1417387) (lf 6241820755) (lf 1121530463204868280) (lf 131953073193006))) (node (node (node (lf 13355835527) (lf 16644874360) (lf 13355835527) (lf 13355835527)) (lf 101717107957927) (lf 14832738461) (lf 3293509)) (node (lf 117108525703317) (lf 1663171) (lf 108807751488355205353373736) (lf 3424627)) (node (lf 125356406571170) (lf 14832771277) (lf 1085498367650955440) (lf 13087506460)) (node (lf 97318524477583) (lf 680007) (lf 3187075) (lf 105565599039546))) (node (node (lf 5033517067) (lf 136902151184567) (lf 123709890896033) (lf 3408215)) (node (lf 6107389979) (lf 6912811079) (lf 131407546245347) (lf 3441023)) (node (lf 3825606697) (lf 7583965257) (lf 66528306159669) (lf 12885426211)) (node (lf 62126769446929) (lf 136903761928345) (lf 3522833) (lf 12885729344))) (node (node (lf 1171471) (lf 12953542837) (lf 827491) (lf 3490145)) (node (lf 14832345237) (lf 14564335817) (lf 132507057873069) (lf 9664503824)) (node (lf 129205167038635) (lf 1080978823225868432) (lf 66528306077753) (lf 16107462768)) (node (lf 1466419) (lf 122610245066955) (lf 3211559) (lf 15704342595)))) (node (node (node (node (lf 1335431) (lf 131956428636256) (lf 1335431) (lf 1335431)) (lf 3825639445) (lf 15101305051) (lf 3522875)) (node (lf 7674566190327676371080) (lf 175930450911280) (lf 1071984270166769830) (lf 3539307)) (node (lf 1368227) (lf 1679437) (lf 13577380161131920359472) (lf 15436284006)) (node (lf 15906250925) (lf 14564368595) (lf 1941725) (lf 12886392896))) (node (node (node (lf 145140367032329) (lf 136354877866086) (lf 145140367032329) (lf 145140367032329)) (lf 101167352135846) (lf 53332555800657) (lf 3244363)) (node (lf 972865490711117960) (lf 1646787) (lf 136905372803273) (lf 3309941)) (node (lf 1324114368224616482) (lf 5436432455) (lf 1666395641519816786) (lf 15369207836)) (node (lf 1071953480082833550) (lf 8120901717) (lf 3326211) (lf 123157785346106))) (node (node (lf 11476787339) (lf 136901614280857) (lf 1013431976714698912) (lf 3539287)) (node (lf 102814874558603) (lf 1646665) (lf 1071986469458690250) (lf 10201726992)) (node (lf 1400875) (lf 62128917192781) (lf 136905641320661) (lf 1597603)) (node (lf 132503030849709) (lf 1117015867454455960) (lf 3522845) (lf 131954281152576))) (node (node (lf 3154255887) (lf 1532085) (lf 1876195) (lf 3309923)) (node (lf 88521223381137) (lf 15638012041) (lf 16175177901) (lf 131951059927056)) (node (lf 129204361715851) (lf 63228026200147) (lf 13872528070710125199448) (lf 16644333688)) (node (lf 102816619602099) (lf 8191345281055680184474) (lf 3244331) (lf 16241279043)))) (node (node (node (node (lf 1597579) (lf 15436914790) (lf 1597579) (lf 1597579)) (lf 12148170901) (lf 14832853197) (lf 3473729)) (node (lf 12013707411) (lf 12953460897) (lf 62129454243913) (lf 3342701)) (node (lf 434217) (lf 6241787981) (lf 132507192074417) (lf 16644243576)) (node (lf 26941189349415) (lf 16443449557) (lf 1949918) (lf 15033876576))) (node (node (node (lf 109960827576454) (lf 133057014022256) (lf 109960827576454) (lf 109960827576454)) (lf 66524816023605) (lf 1585337444088873040) (lf 3440975)) (node (lf 7969822190145161560200) (lf 1745097) (lf 1117020816129425608) (lf 3449251)) (node (lf 127005875298439) (lf 183623811153990) (lf 134706483585203) (lf 133051376877596)) (node (lf 35737416622121) (lf 66526963769429) (lf 3514795) (lf 128655343566906))) (node (node (lf 13624500363) (lf 172627285393450) (lf 63229100089443) (lf 3490139)) (node (lf 120409073868939) (lf 5973352521) (lf 1071985919098699946) (lf 95667175669776)) (node (lf 58827026554891) (lf 132506252353741) (lf 134706483601589) (lf 15033720928)) (node (lf 106114751766673) (lf 1558296054712647754) (lf 3473695) (lf 14631329882))) (node (node (lf 385039) (lf 12953493661) (lf 1892455) (lf 3457383)) (node (lf 123708011454621) (lf 7181279307) (lf 16175194347) (lf 1245219)) (node (lf 8633913990596238000266) (lf 120410819158163) (lf 136905641238745) (lf 11677491246)) (node (lf 102816619585683) (lf 999919527894007962) (lf 3408175) (lf 123159932829786)))) (node (node (node (node (lf 9597689991) (lf 16108003440) (lf 9597689991) (lf 9597689991)) (lf 16443187381) (lf 15101305037) (lf 3178821)) (node (lf 945853788618653843) (lf 614467) (lf 66528037642313) (lf 3457393)) (node (lf 1482915) (lf 6241755149) (lf 132506789224625) (lf 12215091228)) (node (lf 1360113478899417126) (lf 9003002018649834406036) (lf 8657969249) (lf 15704965226))) (node (node (lf 2885804043) (lf 106115288719541) (lf 123710025179345) (lf 3162451)) (node (lf 6107144219) (lf 1876181) (lf 1630362445917470794) (lf 3416479)) (node (lf 3288670247) (lf 1712209) (lf 1099011914909499570) (lf 1490979)) (node (lf 35737416605713) (lf 136903762026649) (lf 3326217) (lf 12885450816))) (node (node (lf 112711552835723) (lf 12550824107) (lf 8634112179769926238370) (lf 3318163)) (node (lf 1279072873654468628) (lf 99135754527527676485877768) (lf 13429720636300764741676) (lf 9664225296)) (node (lf 90068884532266470469812234) (lf 123709085524113) (lf 9150688575524852891828) (lf 15436374118)) (node (lf 1080969475564880044) (lf 122610379350227) (lf 3195173) (lf 1597541))) (node (node (lf 1187857) (lf 1581213) (lf 1612345848116297766) (lf 3211625)) (node (lf 123708011454609) (lf 58829979607051) (lf 16040943791) (lf 12483493946)) (node (lf 7315234859) (lf 1089987672217763986) (lf 136905574121688) (lf 11677769774)) (node (lf 6863008549520194945170) (lf 53332555816989) (lf 3211569) (lf 128657491050586))))) (node (node (node (node (node (lf 141841429446666) (lf 15369764960) (lf 141841429446666) (lf 141841429446666)) (lf 3825639475) (lf 12839352759550854397980) (lf 3391803)) (node (lf 79724190736521) (lf 175926222979120) (lf 1071984270166999238) (lf 3441003)) (node (lf 352291) (lf 129207314768011) (lf 13577380161132188991536) (lf 15033630816)) (node (lf 15906218155) (lf 6241853525) (lf 16443613405) (lf 133052584837166))) (node (node (node (lf 13356032135) (lf 128658296356966) (lf 13356032135) (lf 13356032135)) (lf 101167352135846) (lf 15101321435) (lf 3342661)) (node (lf 954862087519248530) (lf 1728707) (lf 136905372803303) (lf 3473779)) (node (lf 1368103) (lf 15906513101) (lf 1085497268139327664) (lf 119857237147676)) (node (lf 792729753094504590) (lf 188022394601542) (lf 3195139) (lf 12482797626))) (node (node (lf 9597722763) (lf 136901614297241) (lf 123709622460577) (lf 3424599)) (node (lf 10404369013426366930954) (lf 843847) (lf 131407546245323) (lf 3473791)) (node (lf 3288670217) (lf 7584096337) (lf 66528305913909) (lf 12886237248)) (node (lf 91882494582086001678942224) (lf 1008925627771322520) (lf 3244315) (lf 15369502784))) (node (node (lf 1140973579) (lf 12953542829) (lf 860261) (lf 3514795)) (node (lf 8117288054694580748428) (lf 15638077641) (lf 15906726093) (lf 15369109520)) (node (lf 129204227498123) (lf 1728595) (lf 66528305946681) (lf 16241279011)) (node (lf 63225878454323) (lf 122610245066907) (lf 3260711) (lf 15705071722)))) (node (node (node (node (lf 1597575) (lf 133055940280416) (lf 1597575) (lf 1597575)) (lf 7852204085) (lf 123709890977949) (lf 3350935)) (node (lf 7674638256168252850316) (lf 1441222253865271344) (lf 1071983720075411622) (lf 3178861)) (node (lf 1400995) (lf 5436448843) (lf 132507192107241) (lf 15704719466)) (node (lf 1417357) (lf 14832804051) (lf 16376496348) (lf 1491011))) (node (node (node (lf 84122371432583) (lf 131957099724906) (lf 84122371432583) (lf 84122371432583)) (lf 12349530278) (lf 12987084341976316444752) (lf 3342667)) (node (lf 972878685320454292) (lf 1679555) (lf 9150666052579048063176) (lf 3252619)) (node (lf 100617059360903) (lf 5436432399) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 1071952929991475342) (lf 6510288969) (lf 3350935) (lf 12483076154))) (node (node (lf 13624270987) (lf 136902151184537) (lf 1013431976446263456) (lf 3359067)) (node (lf 120407060603019) (lf 5436416071) (lf 1071986469458690218) (lf 85771570872336)) (node (lf 58827026571307) (lf 62127843418129) (lf 136905641320629) (lf 14630469667)) (node (lf 106114751783057) (lf 1794139) (lf 3359007) (lf 133053792796736))) (node (node (lf 3154239499) (lf 12550774941) (lf 1908965) (lf 3359079)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 132507057627309) (lf 133050571571216)) (node (lf 129205167022219) (lf 7718264915) (lf 13872528070710125199416) (lf 12215238702)) (node (lf 100617462112403) (lf 999920078253867162) (lf 3309867) (lf 16241942642)))) (node (node (node (node (lf 1335443) (lf 15704342629) (lf 1335443) (lf 1335443)) (lf 16443154611) (lf 14832853149) (lf 3506497)) (node (lf 12013756563) (lf 106115221553312) (lf 62129454243881) (lf 3285391)) (node (lf 434221) (lf 7315529805) (lf 132507191877809) (lf 10469269532)) (node (lf 26941189349391) (lf 14564368533) (lf 8658034801) (lf 1491045))) (node (node (node (lf 109961364447366) (lf 136355548954736) (lf 109961364447366) (lf 109961364447366)) (lf 66524816023593) (lf 123710025212121) (lf 3457359)) (node (lf 1269787) (lf 1876169) (lf 1117024664621449416) (lf 3539321)) (node (lf 819750800901554310) (lf 183623811153934) (lf 134156727894226) (lf 136349911810076)) (node (lf 35737416622097) (lf 66526963769417) (lf 3547567) (lf 131953878499386))) (node (node (lf 9887797121270329483274) (lf 172627285393434) (lf 106994141352965631956762658) (lf 3539291)) (node (lf 837755303000948874) (lf 7047094345) (lf 1941613) (lf 12214992912)) (node (lf 58827831861259) (lf 123709085556881) (lf 16712114389) (lf 1876003)) (node (lf 132504104607917) (lf 1558296054712647706) (lf 3490079) (lf 15033172035))) (node (node (lf 96216999387275) (lf 1581237) (lf 57731273482279) (lf 3506535)) (node (lf 106113677861009) (lf 7181393995) (lf 16175194343) (lf 1335448)) (node (lf 8633913991695749628042) (lf 133604958691475) (lf 136905641238713) (lf 13087653934)) (node (lf 133603213631667) (lf 1810525) (lf 3457327) (lf 14630559834)))) (node (node (node (node (lf 11208302727) (lf 16241279077) (lf 11208302727) (lf 11208302727)) (lf 1482901) (lf 123709890863261) (lf 3195205)) (node (lf 46732801187861) (lf 680003) (lf 66528037642281) (lf 3482023)) (node (lf 1482925) (lf 14027432139) (lf 1085498367919587536) (lf 102265050841116)) (node (lf 1360113478899417102) (lf 5973368903) (lf 8657969217) (lf 16107618416))) (node (node (lf 5033287691) (lf 101717107974297) (lf 123710025179297) (lf 3277139)) (node (lf 50031738724379) (lf 1026937276964864194) (lf 1630362445917470762) (lf 3359103)) (node (lf 3825541159) (lf 6510223437) (lf 133605831098546) (lf 1491107)) (node (lf 62126769446957) (lf 136904298930377) (lf 3178765) (lf 13087801408))) (node (node (lf 95118293082253) (lf 12550824091) (lf 8929260084949279064226) (lf 3375457)) (node (lf 1279072873654468620) (lf 14027399367) (lf 13429734148748914294828) (lf 13087408144)) (node (lf 102816082665643) (lf 132505178546321) (lf 2039929) (lf 15704342563)) (node (lf 1080961229026328720) (lf 122610379350219) (lf 3227941) (lf 1876163))) (node (node (lf 44533509398541) (lf 1482909) (lf 1612345848116068390) (lf 3309929)) (node (lf 864779649611399312) (lf 99740291233316286277107722) (lf 16040911023) (lf 12886147136)) (node (lf 3288702989) (lf 1089990970752647314) (lf 136905574121656) (lf 15369355310)) (node (lf 8929061901273753084066) (lf 51133398294557) (lf 3162419) (lf 131956025983066))))) (node (node (node (node (node (lf 1138823) (lf 126458870415456) (lf 1138823) (lf 1138823)) (lf 3557187605) (lf 123709890978005) (lf 3473723)) (node (lf 88520417992841) (lf 1441222253865271344) (lf 1071984270166999206) (lf 3457387)) (node (lf 417827) (lf 981896882577490058) (lf 13577312604388730732592) (lf 1245285)) (node (lf 1450157) (lf 5973385237) (lf 2007277) (lf 136351119769646))) (node (node (node (lf 891803995215036551) (lf 131956831289446) (lf 891803995215036551) (lf 891803995215036551)) (lf 101167352135846) (lf 15034212570) (lf 3424585)) (node (lf 119307280490633) (lf 1859779) (lf 132506789404873) (lf 3506547)) (node (lf 56628003282983) (lf 15906611405) (lf 1990771) (lf 123155772080156)) (node (lf 1071953480082866342) (lf 1777753) (lf 3227907) (lf 13087752250))) (node (node (lf 11476770955) (lf 106115288703129) (lf 1013431976714764496) (lf 3473751)) (node (lf 102814874558611) (lf 109964519030918) (lf 130307900334283) (lf 3506559)) (node (lf 7046832169) (lf 6510223377) (lf 13724904574675183108148) (lf 1597475)) (node (lf 106114751783085) (lf 1117015867454554264) (lf 3391773) (lf 126456722931776))) (node (node (lf 3154255887) (lf 1581243) (lf 893029) (lf 3539297)) (node (lf 221199) (lf 14027399305) (lf 15906726061) (lf 126453501706256)) (node (lf 102816082649227) (lf 6107603027) (lf 70926621024345) (lf 16241680498)) (node (lf 1378133375302656034) (lf 122610245001371) (lf 3309863) (lf 16107044931)))) (node (node (node (node (lf 1204363) (lf 136354475212896) (lf 1204363) (lf 1204363)) (lf 12416622771) (lf 14832853205) (lf 3375425)) (node (lf 7674638256168252850312) (lf 12953526449) (lf 1908841) (lf 3244397)) (node (lf 1466531) (lf 6241755211) (lf 132507192107217) (lf 16107372656)) (node (lf 1941677) (lf 16443416787) (lf 3129472) (lf 1597622))) (node (node (node (lf 110511187435657) (lf 133056611369066) (lf 110511187435657) (lf 110511187435657)) (lf 12282380454) (lf 1585337444088905816) (lf 3359055)) (node (lf 972878684850651272) (lf 1745091) (lf 1117024664621465828) (lf 3375481)) (node (lf 127005875364007) (lf 5436399631) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 1450033) (lf 8120967257) (lf 3449251) (lf 15369453626))) (node (node (lf 11476885643) (lf 1531963) (lf 1013430876934635680) (lf 3391835)) (node (lf 120409073885339) (lf 5973286983) (lf 1071986469458493610) (lf 9663963152)) (node (lf 58827831877675) (lf 62128917192777) (lf 16443662549) (lf 14631067738)) (node (lf 132504104607919) (lf 51133398278219) (lf 3408159) (lf 136352327729216))) (node (node (lf 122891) (lf 1532077) (lf 1941733) (lf 3408231)) (node (lf 123705863938201) (lf 1663051) (lf 15906480301) (lf 136349106503696)) (node (lf 6862972516324592599178) (lf 12470512453668838203458) (lf 13872528070710125068344) (lf 102266258800686)) (node (lf 133602945179827) (lf 999920078253801626) (lf 3326251) (lf 16643981379)))) (node (node (node (node (lf 1597587) (lf 15705350250) (lf 1597587) (lf 1597587)) (lf 1515701) (lf 15101305045) (lf 3522881)) (node (lf 14161240211) (lf 1597507) (lf 66527500755017) (lf 3375473)) (node (lf 10773348927599370633250) (lf 5436448781) (lf 132507057856721) (lf 10940022812)) (node (lf 26941189316623) (lf 16443482325) (lf 8658034785) (lf 1876150))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 1405158271937314856) (lf 123710025212113) (lf 3490127)) (node (lf 1946378251) (lf 1745101) (lf 1925227) (lf 3187075)) (node (lf 1035923583015338118) (lf 183623811121166) (lf 134156727894194) (lf 11677319203)) (node (lf 62126769446959) (lf 136904298930389) (lf 3383707) (lf 133053390143546))) (node (node (lf 86321394720907) (lf 172627285327898) (lf 106994141370980030466244642) (lf 3244381)) (node (lf 981870491076804746) (lf 7047159881) (lf 62129722712141) (lf 102264245534736)) (node (lf 90067113590792198824411146) (lf 132505178579089) (lf 16712114357) (lf 1335397)) (node (lf 132503030833297) (lf 1558296054712582170) (lf 3522847) (lf 15033983072))) (node (node (lf 96216999387271) (lf 12953428125) (lf 57731273252903) (lf 3539303)) (node (lf 123705863905425) (lf 6107521035) (lf 16175194287) (lf 11678187566)) (node (lf 3288703019) (lf 133605361344659) (lf 136905641107641) (lf 119858445107246)) (node (lf 133602945163411) (lf 53332555817045) (lf 3506479) (lf 15369715802)))) (node (node (node (node (lf 13355786375) (lf 16242221170) (lf 13355786375) (lf 13355786375)) (lf 2007221) (lf 15101304989) (lf 3227973)) (node (lf 86321931657363) (lf 811075) (lf 108807456308923179341512744) (lf 3506545)) (node (lf 1876141) (lf 14832738507) (lf 1085498367919587504) (lf 105563585773596)) (node (lf 1360113478899384334) (lf 729171) (lf 8657838145) (lf 16241836146))) (node (node (lf 2885902347) (lf 136901614297269) (lf 123709890961617) (lf 3342675)) (node (lf 3959644171) (lf 1630279) (lf 1630362445917274154) (lf 3383707)) (node (lf 2751782921) (lf 7583965261) (lf 2007157) (lf 12482723875)) (node (lf 35737416572945) (lf 123709622395033) (lf 3375377) (lf 119859653066816))) (node (node (lf 112710479126669) (lf 12550758555) (lf 8929278099347788546210) (lf 3440993)) (node (lf 1279072873654419468) (lf 14564270279) (lf 16175177963) (lf 119856431841296)) (node (lf 96218878664843) (lf 132506252353681) (lf 70926621122665) (lf 15704809578)) (node (lf 1080969475564880016) (lf 121510733439179) (lf 3309861) (lf 15435874371))) (node (node (lf 10035389073414974177288) (lf 1417373) (lf 1612345298024710182) (lf 3342697)) (node (lf 1008911880453062800) (lf 129207314784459) (lf 1080995317913796782) (lf 1245251)) (node (lf 7315267629) (lf 1744981) (lf 136905573990584) (lf 126455514972206)) (node (lf 8929043885775664726162) (lf 51133398229021) (lf 3326259) (lf 133055537627226))))) (node (node (node (node (node (lf 1204359) (lf 128657893703776) (lf 1204359) (lf 1204359)) (lf 7852171315) (lf 123709890977997) (lf 3506491)) (node (lf 6493974569610265067656) (lf 175930450911288) (lf 1044962122311188646) (lf 3506539)) (node (lf 811043) (lf 1053954476615417994) (lf 13577380161132188794928) (lf 1876120)) (node (lf 11879686285) (lf 7852499029) (lf 2007261) (lf 12483739706))) (node (node (node (lf 1122313) (lf 133056342933606) (lf 1122313) (lf 1122313)) (lf 12349530290) (lf 1843297) (lf 3162443)) (node (lf 828750302635262088) (lf 11953940565911115726914) (lf 136904835915977) (lf 3539315)) (node (lf 1324083581899038754) (lf 8707854109071898132620) (lf 64329148555315) (lf 10469810204)) (node (lf 1071953480082866318) (lf 6510288981) (lf 3293443) (lf 119859250413626))) (node (node (lf 10403045515) (lf 136902151184565) (lf 1013431976714764448) (lf 3490135)) (node (lf 120407060603027) (lf 126457193447558) (lf 129207851638955) (lf 3539327)) (node (lf 7046897705) (lf 7583965201) (lf 16712114419) (lf 1335363)) (node (lf 97318524526737) (lf 1117012018828214424) (lf 3490077) (lf 128655746220096))) (node (node (lf 139279) (lf 12550840477) (lf 958565) (lf 3162467)) (node (lf 19193348110) (lf 15638143177) (lf 16175177933) (lf 128652524994576)) (node (lf 129205167055019) (lf 7718215763) (lf 66527500640313) (lf 16643981347)) (node (lf 1378164161628233762) (lf 999920078253867210) (lf 3162411) (lf 16107724912)))) (node (node (node (node (lf 1335435) (lf 15435874405) (lf 1335435) (lf 1335435)) (lf 1482931) (lf 121510733455517) (lf 3440961)) (node (lf 7674638256168252833928) (lf 12953526433) (lf 66528037642343) (lf 3309933)) (node (lf 1859747) (lf 7315497035) (lf 132507192074449) (lf 16241590386)) (node (lf 1433647) (lf 14832836821) (lf 1958111) (lf 14631223386))) (node (node (node (lf 83572548509830) (lf 136355146301546) (lf 83572548509830) (lf 83572548509830)) (lf 1515577) (lf 1585337444088905808) (lf 3408207)) (node (lf 972878685320454280) (lf 1679561) (lf 1080992019110461640) (lf 3424633)) (node (lf 127005338427527) (lf 5033746447) (lf 1666395090623021106) (lf 131951865233436)) (node (lf 35737416622125) (lf 8120901705) (lf 3482023) (lf 126456320278586))) (node (node (lf 13624369291) (lf 32439015923739) (lf 1859683) (lf 3473755)) (node (lf 120409073868947) (lf 7047028807) (lf 1062978719843958954) (lf 10939924496)) (node (lf 58827831894059) (lf 62128917192721) (lf 16443662517) (lf 15033172003)) (node (lf 132503030849681) (lf 51133398212635) (lf 3440927) (lf 14630469699))) (node (node (lf 3154239499) (lf 1532061) (lf 2007269) (lf 3424615)) (node (lf 123705863938193) (lf 6107537483) (lf 8855504637150434525356) (lf 10470227996)) (node (lf 8633859947400709554314) (lf 133605361361107) (lf 13872528070709319761976) (lf 105564793733166)) (node (lf 133603213615283) (lf 990912328639266970) (lf 3359023) (lf 16644595832)))) (node (node (node (node (lf 873787397950750854) (lf 16107044965) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416622741) (lf 123709890928797) (lf 3547567)) (node (lf 14161436819) (lf 581699) (lf 66527500754985) (lf 3441009)) (node (lf 1417379) (lf 7315628109) (lf 132507057856689) (lf 95667980976156)) (node (lf 25841409253391) (lf 14832803989) (lf 8658034753) (lf 15436529766))) (node (node (lf 1812062219) (lf 1405189058262892584) (lf 123710025212065) (lf 3539279)) (node (lf 3959660571) (lf 1876173) (lf 59930564976683) (lf 3219847)) (node (lf 1035927981061849222) (lf 183623408467982) (lf 134156727763122) (lf 11678277678)) (node (lf 62125695688721) (lf 123709622493337) (lf 3211529) (lf 136351925076026))) (node (node (lf 95117487743115) (lf 1414162721943142426) (lf 133606435250403) (lf 3293533)) (node (lf 1286173) (lf 5973286921) (lf 62129722712109) (lf 105562780467216)) (node (lf 90068884478223274941366282) (lf 132506252353737) (lf 136905641074869) (lf 15435874339)) (node (lf 132504104607889) (lf 1558295504352788506) (lf 3178789) (lf 1876035))) (node (node (lf 79174434898054) (lf 1581229) (lf 1612345848116297798) (lf 3178857)) (node (lf 123708011454617) (lf 7181262859) (lf 16040943847) (lf 1491096)) (node (lf 3020251149) (lf 981901281160872082) (lf 136904835801273) (lf 123156980039726)) (node (lf 133603213598867) (lf 53332555817037) (lf 3522863) (lf 126458467762266)))) (node (node (node (node (lf 11208351879) (lf 16643981413) (lf 11208351879) (lf 11208351879)) (lf 16443154581) (lf 14832803997) (lf 3260741)) (node (lf 99516339658901) (lf 1630403) (lf 108807751456828358694338600) (lf 3391859)) (node (lf 1876149) (lf 15906480331) (lf 1085498367919390896) (lf 10469531676)) (node (lf 1360112928808026126) (lf 729159) (lf 3162371) (lf 16644489336))) (node (node (lf 5033385995) (lf 106115288719513) (lf 123709890961569) (lf 3359063)) (node (lf 6107127819) (lf 598087) (lf 1630361895557480490) (lf 3408255)) (node (lf 7046766631) (lf 6510223433) (lf 66528306159701) (lf 12483584058)) (node (lf 62126769446953) (lf 136904298930329) (lf 3457297) (lf 123158187999296))) (node (node (lf 918828892453707914) (lf 102816283967642) (lf 1876069) (lf 3473761)) (node (lf 10805813403) (lf 15638012103) (lf 132507057873101) (lf 123154966773776)) (node (lf 129204361732267) (lf 1008921229187940496) (lf 70926621122649) (lf 16107044899)) (node (lf 1080969475564863632) (lf 121510733439131) (lf 3326245) (lf 15436636262))) (node (node (lf 10035389090457605750796) (lf 864793395117523100) (lf 131407277777123) (lf 3359083)) (node (lf 1335331) (lf 120410282221707) (lf 1974385) (lf 1597592)) (node (lf 11879686315) (lf 5973385299) (lf 136904768684216) (lf 128654538260526)) (node (lf 8929061900174174208146) (lf 53332555767837) (lf 3211577) (lf 136354072559706))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dba41bc46509b1 0x1b5a0dbc1b70382 0x6de0db86d1036a 0x203441cc3430661) (w 0xa7423b483b9066 0x41c23c483d852e 0xb8415d483f8202 0x210e0e086ec9083)) (q (w 0x19aa422c1b70a11 0x1af42e548478d7a 0x2032424c60d0b97 0x1832425c805091e) (w 0x2124144484d8d7a 0x18562d98614909f 0x1a5a428c6b10d5d 0x3043d446978d62))) (q (q (w 0x215622b848290a7 0x197242bc6bd0bdd 0x15a232ec6af0d62 0x3043d746af891e) (w 0x172c32d48598fee 0x16d435d858c90b7 0x217635e865a8b6b 0x196c42fc6bd0d75)) (q (w 0x218e21888618b1a 0x1abc23b88470d59 0x16bc3384847891e 0x1ab2433c47d10cb) (w 0x21a62c6885f90be 0x89a2f7c84d0bdd 0xc6c420486b845e 0x21be35e869490db)))) (q (q (q (w 0x21c62c685090d76 0x1a32439c5b30ba9 0xa9c26c861d0d56 0x1a36095822a89b3) (w 0x1cba43ac1b50515 0x163243bc7fb07f2 0x174c2d888798d8a 0x17cc34d85d090f7)) (q (w 0x11f4091822c90fb 0xa8415284c890ff 0x220e06080e69103 0x66a442c48f1089) (w 0xeb44314887829e 0x1422444c7a90f6e 0xa2c218888b8ace 0x2236306865b0d2a))) (q (q (w 0x223e08681f7002d 0x79c2eb86b50bf5 0x21bc33541e7822a 0x21f643e80e68bf7) (w 0x1efa448c20d03f1 0x1efa449c0eb01da 0x146a44ac7bd0812 0xe24436489789ba)) (q (w 0xfb41f584470892 0x4b424248998846 0x22761df857e9137 0x132244fc5470a6d) (w 0x9bc3d048a189ba 0x12a42bc48a384f2 0x229e3318660914b 0x1a6c31948a98c26))))) (q (q (q (q (w 0x163419a86c31157 0x22be1ab844a915b 0x22c637d859d0e05 0x17d431ac6630c69) (w 0x22d642d842e9167 0x181a325c6bd0c95 0x1ae430148b78b62 0x194245dc5cd1173)) (q (w 0x16743d448b7916e 0x16743de48bd8f42 0x1d3400b48bf8fe2 0x1d0c00b474d8fa2) (w 0x1f5400b47438f76 0x1cfc00b48c18ea2 0x16ac311473f8f4a 0x1632461c5df054e))) (q (q (w 0x105415d48c58d82 0x16bc2f948c78832 0x2326308819d0be7 0x232e008801501a5) (w 0x233615082a307cd 0x233e236846f0b15 0x5a468c6b10c85 0x17da39dc78d0e76)) (q (w 0x234431845f78b66 0x23560ae81a691a7 0xaea46bc12d0459 0xeb43cf48d98822) (w 0x16c42e948db8f22 0x17fc35b85d88b63 0x233c44c45ff822a 0x237e30c82a691bb)))) (q (q (q (w 0x16ae08a85ab0bbd 0x82615382090c46 0x14d22efc5470af9 0x22a414448e188de) (w 0x23960b381a491c7 0x132a473c5470a69 0x232414448e988ae 0x23ae35e862c9193)) (q (w 0x23be19a88ed8cb6 0x1904478c6b90c99 0xaec1a8844491e7 0x15fc2a984a9118e) (w 0x19bc23d48f58afa 0x23e62a3857891ef 0x23ee2c9859b0f99 0xaec46383510891))) (q (q (w 0x23f63dd87c30f92 0x20322d6c5ad11ed 0x1f3247bc5930b32 0x203247fc7bf0b2a) (w 0x23fe47f859d0b2e 0x24063c885950f3d 0x1d4440182770241 0x240e35886308ea3)) (q (w 0x241609684fb0911 0x1fda483c12d0355 0x1aea484c82706d6 0x21362c68289109a) (w 0x242e3de836b0f95 0x243614f82a50915 0x8da487c48f08f5 0x5a11bc81f0bfe)))))) (q (q (q (q (q (w 0x201a2ffc7370ee6 0x844051491188a2 0x1c9405c87f08423 0x24560b281a69227) (w 0x12c248bc1090269 0x246628f851d05c6 0x246e3d780b70e55 0x174c362c6630d89)) (q (w 0x20242ca88328ba7 0x11bc2bd48f791ee 0x7c4113491d88d6 0xb841738520923f) (w 0x16be2d786989243 0x1332491c3ad0f09 0x19fa492c181031a 0x6cc145467f8d7a))) (q (q (w 0x24a635886a0924f 0x1160228049010d 0x175c495c6b50b3d 0x544496c1150006) (w 0x1ae434f414b8296 0x24be0a7819e82a3 0x19b634f86b90cd9 0x17be0cd85ef0511)) (q (w 0xa34fc1e10445 0x5c22cfc5a10b3e 0x1ae42f845a182fe 0x53c3c249318c06) (w 0x16cc30449338f6e 0x43c234845a8b67 0x13402784d088b7 0x24d6247856e8c13)))) (q (q (q (w 0x18b249bc4dd0995 0x14f42c5486f90de 0x24ee26e858a9273 0x24e246cc40d11b1) (w 0x1a1249ec52909a6 0x2506302893f8d36 0x69a4a1c21d0b15 0x15624a2c181030a)) (q (w 0x9524a3c58b043a 0x1a024a0c4bd1282 0x1ac434146818d72 0x14a425c86a18d42) (w 0x252e2d982509293 0x146a4a6c4a50a35 0xa8c1f8494f89a6 0x1ad431c49518542))) (q (q (w 0x254e24684768c73 0x1ba2313c6b50c4d 0x6d44aac7810366 0x6dc4aa4957831e) (w 0x2566358866e92ab 0x146a4adc4070575 0x61413f495d8962 0x25861dd82ba92bf)) (q (w 0x1f1a4b1c14f0f41 0x10144ad4965899a 0x1f1422887c692b7 0x24f649e84b892cf) (w 0x15e24b4c53d0af1 0x17cc0cd496b895e 0x245c116496d8c0a 0x1bfc379801692df))))) (q (q (q (q (w 0x25c610a82928de7 0xa9c001892b0c31 0x25ce10781f89257 0x25d627d84f908b1) (w 0x8b24bbc3570575 0xc84223497983e6 0x12342bd497b8896 0x1124436844692fb)) (q (w 0x26060f9825e92ff 0xa4a461c8c30229 0x6b42914983830a 0x11241708446930b) (w 0x26261c8858a930f 0x262e1a8850d0576 0x10c222cc46908b1 0xe54299498d869e))) (q (q (w 0x23a627b88e8872b 0x263e1f8831d07d5 0x89a4c8c1f30a75 0x1ae42e6499383d6) (w 0x22ee45d80e6932b 0xd4c224499784a6 0x217c2b6499981f2 0x2184216485f8b1a)) (q (w 0x267647886be9337 0x24aa4cfc58d07a2 0x12224d0c2ef05ea 0x14ca4d1c2e305b6) (w 0x13c18349a588ae 0x4824d3c3eb07ce 0x15f42c58215031a 0x84c29885589353)))) (q (q (q (w 0x111c07783609357 0x26b615a82b1088a 0x26be25f824f0a5d 0x26c6246853d0ad1) (w 0x19324d9c4a30a41 0x163c4bf4995932a 0x26d61b2892a92ff 0x1a6c4dbc6c30b19)) (q (w 0xaea338c6711373 0x14824ddc3bd076e 0xed44b049bd891a 0x25de1a8897692c3) (w 0x26fe17980b907a9 0x1a16342869b0c9d 0x270617984bf07a2 0xd14073885b0861))) (q (q (w 0x8bc2b6485b80ce 0x16342e980e68adb 0x1a924e1c0710ba7 0x1a9632885290cc6) (w 0x14d24e2c4e30991 0xd0c28349c783e6 0x272e1a1842e9393 0x14ec10984e50241)) (q (w 0xac41bb89cd8a66 0x115c2c784cb058a 0x274627084b2939f 0x274e2a885490242) (w 0x884090857d13a1 0x14cc29a838903da 0xdda110c2bb13a6 0x88415889cd0ee6))))))) (q (q (q (q (q (q (w 0x1cdc241848b0266 0x115c2c787730ef6 0x132c1818301139e 0x1dcc3bd873709a2) (w 0x88600684570b1e 0xcdc180c9b90c65 0xd1c2908780939b 0x4824e7c58f0672)) (q (w 0x25ac10689d189c2 0x13743c049d58afa 0x275a4ecc59313af 0xd0c28049d78b32) (w 0x5ae0b5898093b7 0x14cc0b185510241 0x1dec39b84570442 0x88619f843082c7))) (q (q (w 0x25841c783ef0849 0x1cdc2a4853713aa 0x58c3b982b50ef6 0x277e1f9899a93bb) (w 0x11dc23e8497024d 0x196433485e508aa 0x1ac433780030b4e 0x1cd43b8858d0d82)) (q (w 0xd425a85250ef2 0x11da4f0c7850586 0x27824f1c66908aa 0x27760b1877d13ba) (w 0x27544f0c3b90de9 0x1dec39b85490a6e 0x279e492812093cb 0x19642f249e98aa2)))) (q (q (q (w 0xc09f81270b4e 0x19bc23e847713d7 0x1dc42c686c10d62 0x134422780350e6a) (w 0x1df4161858f009a 0x1dda4eec9dd02c6 0x14dc4ea896113ae 0x27564ec87850a92)) (q (w 0x1dec39b816313ba 0x16320b1c2b50ee6 0x277635c89d78d7e 0x13144f6c54d0a65) (w 0x1b14323416382c6 0x60c0b646c58b1a 0x163c29d84d1111e 0x1dec39b89d493df))) (q (q (w 0x25ba4eac2b50ee6 0x27bc22b876b03ea 0x1cdc3b98163002e 0x5c0fa876a93df) (w 0x1dcc262853b0e6e 0x1c5a0b1c16313de 0x188c15349ef84de 0x1e024f8c33b0c47)) (q (w 0x1ab435789d193a2 0x15442c686bb0d7a 0x15463bd87370a7a 0x274623b848f13a1) (w 0x27a63bd873713d1 0x14dc22781ed13a1 0x1ac433789e90a66 0x1dec39b858d0d82))))) (q (q (q (q (w 0x27943c282c30ed6 0xc124e8c77d0b1e 0x1e124f2c2b50ee6 0x248c29985490aa2) (w 0x15244f284230eee 0x1df44e884c50a66 0x1212262c163000a 0x14cc4e984830046)) (q (w 0x2754262455188ae 0x1cdc2c781630aa2 0x19c423b41638ef6 0x15463c0848f098b) (w 0x16424e8c5150af1 0x11da260c5330982 0x191a2fdc5010bf6 0x153426046478cc6))) (q (q (w 0x3d4225416382c6 0x95c2d986c68983 0x25843bb42578b1a 0x1dec3c0896b0b32) (w 0x26e434c49d38ee6 0x1aba4eac5011373 0x30412b49e590d2 0x1b044ac847693d3)) (q (w 0xaea4f9c58d091a 0x1dec3b9816309c6 0x27d612186f482c7 0xe244fbc38d12d5) (w 0x1dcc3bd84e30576 0xd0c4ea49f982c6 0x1e1424784d30b32 0x1e043bb89fb93f2)))) (q (q (q (w 0xe8a4fec4dd0efa 0x25844fb49ff8586 0x280627189f78576 0xe2c501c9d10889) (w 0x137c15d8961071a 0x58c3b9877b13f2 0x21a42b749f993fa 0xd1c34b850490d3)) (q (w 0xe8c36881b70c86 0xf1c16180f701ea 0x134c2248445074a 0x1e14247816306c6) (w 0x14161918325056a 0x6dc321c0f50de9 0x186234bc6950a06 0x186615386670d6a))) (q (q (w 0x27e43c0850513f9 0xe2c22245058efa 0x1dec3b982bb0712 0x27f60b189fd0a0a) (w 0xbbc22a83af0c31 0xb0c19885fb0746 0x1a6c35e86450c5a 0xce428086990d2a)) (q (w 0xdf41b7877513fa 0x1e0424785050576 0x1dec3bc87350ee2 0x134c25a85250ee6) (w 0x1e144ec816306c6 0x1642282c77d13f2 0x141628285fb89e2 0x18663c089fb0ef9)))))) (q (q (q (q (q (w 0x1b4234cc48f08ed 0x273c22689f981ea 0x140c0d689cf8672 0xa440ec49fb8a02) (w 0xcc419c89cf089a 0x27ec34a86bd0c5a 0xe8c1d786f51342 0x12ac24784e50d8a)) (q (w 0xdf41c4838b0f0a 0x1dc427182bb13ee 0x1dcc3bd87790e6a 0x1e040b1836309a6) (w 0x1ddc16184230eea 0x7663be85050c32 0x7644ec8a010f09 0x1dcc3bd86190eee))) (q (q (w 0x1b141d141d982c6 0x76626e81d88957 0x14d2282c16d09a1 0x26a230cc54b03da) (w 0x151c15d83890716 0x27d43b546c589c6 0x273e27b85909353 0x58a30ec61d054d)) (q (w 0x1cdc3bd87730d8a 0x121401182c48d8b 0x12cc24149d98906 0x180e4ee860293eb) (w 0x12cc4ec49dd84aa 0x115c27b86c50ee6 0x15e2362c77b03b2 0xc1428249fb8946)))) (q (q (q (w 0xb14099848a8a0b 0x7b40f78505000a 0x14d427b84570242 0x137c15d836f071a) (w 0x1dec39b86c509c2 0x76422b81630ee6 0x76607b86f482c7 0x162a282c8610855)) (q (w 0xbb426646c58a8e 0x90c11549fd8292 0x1af432d842e9403 0x1b12502c58d0d76) (w 0x1dec2cc8777118e 0xd0c5024a078ee6 0xbf420383e69413 0x124432c89e29417))) (q (q (w 0xbd400189b50b4e 0x18b431f88390746 0x196c33186bd0ce6 0xd0c161842b0cc2) (w 0x18b603386d08923 0xe943ba84910eed 0x25ac1f988d90832 0x11da248c5470d8a)) (q (w 0x3041ea463f889e 0x1dc450384908cc3 0x12d429287790e6a 0xaec184877d02c6) (w 0x12463c0877b0ee6 0x14ca4f1c621054d 0x11dc29e8a0d889e 0x1ac4356866f0d5e))))) (q (q (q (q (w 0x164c35d86c10d7a 0x1b062c9858d091e 0x196c21583f30b15 0x211c335853d0d7a) (w 0x1df4247859308ee 0x1362423c7810686 0x19742b444d982fa 0x19a422a84c48cbb)) (q (w 0xea415386210cb2 0x1dc416186c1075e 0x12d429287790e6a 0x1e1424785930612) (w 0xaec248877d0f02 0x1282248c77b0ee6 0x131623b847d027e 0x279a310c5fb0921))) (q (q (w 0x1b1429b831d041e 0x14da360c4f10a8e 0x1cdc36049e7841e 0x1dcc15d81630d83) (w 0x1db2507c4910ef6 0x27be06080b913de 0x1e142ca80670ba6 0x25dc1aa87770da2)) (q (w 0xaec0b18a0f12ba 0x1244278877b0ee6 0x1a6c2e880e6941f 0x19c19a8a118c66) (w 0x1b063bd86c09427 0x1b4403388ef0861 0xd541d685950586 0x108c4ae87770672)))) (q (q (q (w 0x1dd436087850c42 0xaec24884f1141e 0x1df40b187730ef6 0x1886144876e8923) (w 0xfc2328c6630ca1 0x9dc3b746c181a2 0x83c3bb81210b3a 0x1dec39b86c5082a)) (q (w 0x15e2507c5490a6e 0x283c16189e113e6 0x58c2a48533089e 0x1e024f0c4910efa) (w 0x153424849f393ca 0x28562a8877c941f 0xd824f9c9f30ef9 0x111415a86438c86))) (q (q (w 0xb0c2a84a17888e 0x113c3c285518efa 0x283c4f084f10a66 0x2866206858a941f) (w 0xc12507ca0f0b21 0x286e26584c900a2 0x19ba301c60304a5 0x10542c5466f9206)) (q (w 0x1ddc50ec54d1207 0x19c19a4a1f8b2a 0x1a6c19c86d10c66 0x2854361895d06ba) (w 0x1e1450f877b0b1a 0x113c42346338b1e 0x1b0e3be82c30a66 0x11dc218885d0cd5)))))))) (q (q (q (q (q (q (q (w 0x19ae3be851d091a 0x75409081ed0ed5 0x257419c835f0cd6 0x18cc3bb89230d86) (w 0xad43bd87370586 0x163c3c28a1f0efa 0x283c299844f0a6e 0x12444f08785143e)) (q (w 0x19c456463382c6 0x12442a686328cd7 0x16344ce83d28923 0x11241c7844a8c67) (w 0x211e463858a8d87 0x20e242ec2c30661 0x6040b6499d8586 0x108c2c849e184b2))) (q (q (w 0x132402889e0941f 0x23a422b853b09ee 0x124639b81630922 0xf4a4f0c4a30a35) (w 0x1afc35c864d0172 0xb0c255464d8b1a 0xe944f946bf874a 0x1dac09a822c942b)) (q (w 0xe342988377000e 0x1dcc3bd8737108e 0x39a09ac49102c6 0x288605c873780ce) (w 0x175444280f10e2e 0x1b1c35e86170d2a 0xd4c2c686d10d76 0x175622284470672)))) (q (q (q (w 0xce43be82c30cd5 0x101c22283530da2 0x19ac1d284aa8cd7 0x4d41b782bb0586) (w 0x12441b187730ef6 0x1e12335c58f0efa 0x19ac35dca070b26 0x19ae0b184f10f02)) (q (w 0x84222dc2a508b5 0x43c22c42118122 0x7fe08681fe88b3 0xdda099c1090265) (w 0x11bc2ac43778546 0x1176087845c8ab3 0xb12163c29f058d 0x4340fe42c5853e))) (q (q (w 0x5b6085816c83fb 0x5ba0b8c10b02e1 0xa84182416f8216 0xde61518378860b) (w 0x4da1bdc2a306f5 0x4340fd41378212 0x7e608681f883f7 0x13ba0b9c10b02e5)) (q (w 0xa8418344ef88da 0x1af6150886c860f 0x12ba256c46b0959 0x11ac259486d88d6) (w 0x12c623584b08967 0x2552442c10d1121 0x42c2d048918502 0x255608789748b43))))) (q (q (q (q (w 0x55a4bac46f1355 0x164c35741578206 0x1276231849c8d5f 0x10c22a2c4670a89) (w 0xa6417d49ab8b3a 0x566081815885f7 0x128224fc463093d 0x4140f244a188c6)) (q (w 0x49e080812683cb 0xdb226dc46509b5 0x40c0aa436d8536 0x4a6080812882ab) (w 0x1152229c10708a5 0x4344b94455820e 0x26362cc898c92e7 0x79a4bfc2a112fd))) (q (q (w 0x1d9c11b41e7820a 0x26b620b89ac846f 0x26820a5c1030295 0x10f44c549a18532) (w 0x26d614d89b49317 0x223247ac91d11e9 0x169c001488d8b2e 0x16a62d480028b4f)) (q (w 0xa2d1c5a30005 0x175c08a40038b4a 0x175e2ec81148b4b 0x4522ecc5db0229) (w 0x186c15341158bba 0xa9e30f82a68bb7 0x163216cc62505b1 0x1ae42e2458d8d8e)))) (q (q (q (w 0xb6635882d88b8b 0x171a2dfc69b0b7d 0x185c2e045c78cc6 0x172630b85c88b83) (w 0x179a2eec6b50ccd 0x1adc2d145e78d6a 0x175e35b85d68b47 0xa2edc6b70bb5)) (q (w 0x1aac2ec40038d56 0x185e355861c8bb3 0xa9a2f1c6930bc5 0x196432b42a78d26) (w 0x169e32c85a68c37 0x16e230ec65913c5 0x182c2f645b98c16 0x17f630585fc8bdb))) (q (q (w 0x16a2300c60b0c01 0x42400b45a98c16 0x46608c80168213 0x5a087c10f002d) (w 0x42c00b40ff81fe 0x43608680168217 0x5a08bc117002d 0x1d5400b460b8e8e)) (q (w 0x18963ac80168c3f 0x5a32bc765002d 0x1c5400b46598ec2 0x199e3b480168cc7) (w 0x5a349c75d002d 0x2409040178d9e 0x3e00781208013 0x482009c0130241)))))) (q (q (q (q (q (w 0xa7422941218e92 0x115614e845488a7 0x1152229c46108a5 0xa9422c445588c2) (w 0x1176234845c8d37 0x25d2355c46912a9 0xa9408746b1871a 0x3fe3a280fe821f)) (q (w 0x187a305c2950c15 0x1f6c090461f8fb2 0x18963ef86248243 0x196232bc7eb0cad) (w 0x1c8433146598fce 0x199e3f786668cc7 0x5a349c7e30d25 0xd5c4c540178db6))) (q (q (w 0xf5c07283368d6b 0x26dc47888ab0d6f 0x8b43b546b993ae 0xddc0038097122e) (w 0x19ac50781348d8f 0x19ae04b8376826b 0x4a367c9cf0269 0x4cc11382190302)) (q (w 0x25c16285350916 0xc1415a8377000e 0x132402886cf0846 0x4d422b88e909ee) (w 0x4d63bd81630922 0x22ac367c2f310b9 0x11644f64715936e 0x1dfa3a3c1350ee6)))) (q (q (q (w 0x1d263be81350e2a 0x287c2c9850d0f01 0x27dc28785788eab 0xce43a487550f0a) (w 0xe2c1c4838d088a 0x1dcc3bd82bb0e8e 0x116429947478eea 0x16423a4c1350ee6)) (q (w 0x10144d347478e8e 0x1dec15d874706de 0x4323a3c1350ee6 0xf5a3aac00f0012) (w 0x1d76060875985e6 0x1164335c66b0a69 0x1d1c15a81350ee6 0x23c44eb47498e92))) (q (q (w 0x1d96179899e8ec3 0x211a3b4c3250a3d 0x1dcc2c9878109ce 0x17543c047db8ef6) (w 0x1e1420c844506a2 0x13f22eac7470efa 0xd444f9485d86a2 0x6b4148862092ab)) (q (w 0x1ab42b4848d0a46 0x139c2c685b50c2a 0x10644aa8449142a 0xe943c2853d0e8e) (w 0x151c3ba87490baa 0x1c4b745d58e92 0x25d605c871692ab 0x97c4c5c18102dd))))) (q (q (q (q (w 0x278e0068095133f 0x16424f9c5b50c19 0xa2242ec44510ba 0x19c4cb49f78c2a) (w 0x784132876d0182 0x10644cc853b0da2 0x11643c285970ede 0x151c09a87470ee6)) (q (w 0x28564ca80e6940f 0x304179806707ae 0x266436882650eda 0x1e142cb876f0832) (w 0x175450383630a8e 0x1d1c09a877f0e92 0x37c06945d58eea 0x112429d809304b6))) (q (q (w 0x263c1f382ff0636 0x1d26203877308b2 0xd8c35f840710b9 0x175409a877d0e92) (w 0x3dc1e346bf8e8e 0xd4422484450e93 0x165c2c9876f0f02 0x175420382b50f0a)) (q (w 0x1e0242ec6bf0e8e 0x281e19183510d76 0x1bd250fc5470a65 0x28962228a23877e) (w 0x101c35f885d140e 0xcda2eac7470baa 0x139c4ae46bf91a6 0xe2c1ca47478f02)))) (q (q (q (w 0x14d41c6853a872b 0x1ae41b189ec90bb 0x1bd24f6c2c305e6 0x1dac09187851402) (w 0xb44169847b0ad2 0xcdc29e806d136a 0x22ac43285330d9e 0x16d44db83630d5a)) (q (w 0x27b415d83090d72 0x116439a87790ef6 0x1df416182f30ee6 0x1dfc2ea84230eea) (w 0x22dc12949ed826a 0x9944f7876d07ae 0x1d52513c5970ede 0x15f4106890309d2))) (q (q (w 0xe24513878513a6 0x1534299836306e6 0x1dec15d885d03c2 0x1dd4179877308b2) (w 0x4d43bf85d50846 0x1dcc463437393da 0x164c3a349d38ef6 0xcda3a3c77b0ab6)) (q (w 0x19c05c8a279422 0x3e407886d10e2e 0x1d1c2a387849453 0x163c3b984590a66) (w 0xdcc50385d5026a 0xdcc15a86c713da 0x26fa1b9c5d50846 0x16422eac8790ca2))))))) (q (q (q (q (q (q (w 0x1d1e3c086c789e6 0x24fc25c84d31205 0x27b6179844f136e 0xe441b986c7142d) (w 0x269c3ba89ed142f 0x1dec15d84150efe 0x285a4f6c1350ee6 0xaec4f68533082a)) (q (w 0x24aa4f6c7730ef6 0xf4401c82bf062e 0xccc19884b9097e 0x21e4455893f0ca2) (w 0x1cd43b88779136e 0x26541eb4a1785e6 0x13be0c684ee9457 0xdc2d34a2d9206))) (q (q (w 0x114c19983d70cd2 0x21e450b88ab0ca2 0xbcc39a8771136e 0xdf4238877f0a4a) (w 0x1dd420a84450672 0x27b41b1836f0712 0xdcc3b9877b0576 0x1d841ea4453826a)) (q (w 0x27b62a489fa8cd3 0xcca50bc2bf1255 0xce41ae862d8c5a 0x12e41b18a0c945f) (w 0x23c43408a0d87ae 0x240c4f784d313ae 0x1dcc3bd82bb0a9a 0x114c211877505e6)))) (q (q (q (w 0x94a229c1350efe 0x113c25c49038182 0x28ce098822a9463 0xd4c51ac0ef0891) (w 0x27cc1454a378836 0x4c1bb85329473 0x28f60a081e69477 0x17fa45dc8bb04a9)) (q (w 0x28fe00780130012 0xbcc31a80670665 0xce41a986d110f2 0x10643bf84451483) (w 0x2906520877e9487 0x2132522c60d0511 0x1dbc3638a479122 0x112407b8a4981ea))) (q (q (w 0xdcc52183c71482 0x114c20c8135056a 0x15ec23f8a3a9483 0x151c14782730b22) (w 0x28ee1a3850688ff 0x289636283231449 0x290622984191482 0x19c508ca110665)) (q (w 0xbcc521c6d113de 0x19c1a38a109497 0x192c33f8a0c949b 0x134c2c282870c1a) (w 0xce41a9862c8c97 0x80c0a688c28c5b 0x126412982550702 0x1db41ea83d7028e))))) (q (q (q (q (w 0x9944f7885f0ad2 0x1dec3b988470a7a 0xc2439a87710ef2 0x23c445c878505e6) (w 0x114c2da86ad13ae 0x276233fc1350efe 0x134c25c844f0966 0x1dcc1d2867f1187)) (q (w 0x1a04179858f06e6 0x4d43bf8a4113ae 0x26c428d467f8f02 0xe9433f84e7108e) (w 0x1dec3b981d9089a 0x1ab43c2858f0832 0x21e431a862d0b6a 0x290409a877f05e6))) (q (q (w 0x135c25c467f88a6 0x276430e844f022a 0x8c424684990702 0x15a41ea83d70466) (w 0x211c29e89ef10be 0x1dc43bc877b0ee6 0x163c18483730e6a 0x1a04478878505e6)) (q (w 0x114c2da86ad13ae 0x1dbc09a877f1482 0xe9446184998cfe 0xbcc2c783730ee6) (w 0x29043bf89d70d02 0xf5a461c781026a 0x23c424c89ef073a 0x1dfc179878113ae)))) (q (q (q (w 0x123434b4499826a 0x134c25c844f13b2 0x1e04461844d0932 0x163c20c83730ee6) (w 0x18b44eb86810b6a 0x1dfc17988790c6a 0x19fc2298a41026a 0x153c0c28a3e8933)) (q (w 0x126427388470a3e 0x1dcc43c86350c5a 0x1dfc179858f0ef6 0x126609a84531482) (w 0x1b141918a230899 0x18b622984190932 0x8bc147864b0edd 0x27bc316843b0afa))) (q (q (w 0xbcc24c85470d8a 0x4d43bf84191482 0x1204112449988a6 0x784435462d8af6) (w 0x17fc09889788c97 0x79a2ffc76b01a2 0x217c2b482030936 0x25ea33fc5b50d5a)) (q (w 0x19fa34bc3a503b2 0x14f412a8253029a 0x275c45c8697108e 0x1dec3b985ff0eda) (w 0x4d43bf85250ef2 0x12643ba842306e6 0x19fa34bc0b308a6 0x14f412982850ace)))))) (q (q (q (q (q (w 0x141c28484d7108e 0x16d445c860d0d2a 0x6dc2ff876d13ae 0x1dec3b986970ede) (w 0x4d43bf85250ef2 0x2cc24c877506e6 0xf9c1f6878106ea 0xd4c18d832306a2)) (q (w 0x1dd420384230672 0xa163c284530932 0x111422482b50e91 0xf1a2b3c423080e) (w 0x112415a83731492 0x159c2118407088a 0x114c24c8775050a 0x99400780d2850b))) (q (q (w 0xa1206fc0df04e6 0x1dd42118407144a 0x27b2142c4530932 0xd745214453876a) (w 0x26ec07b844d0672 0x1dbc3bf82f30dea 0x28b422987850b2e 0xaec2a68415026a)) (q (w 0xdcc14287730ef6 0x108c1b789a68933 0xaec20a84990eea 0x4d609a877b0ee6) (w 0x37a24cc5930e8d 0x11fc1f383ed06ea 0x166c18f84ed0ede 0x1e1415a877b0d76)))) (q (q (q (w 0x274c1b984490932 0x1d1c1428135140e 0x9dc51f40df86e6 0x165c3ed876f0a9e) (w 0x11fe14281350ef6 0x1bd41df80f70899 0x4d4503859b0ede 0x11fc3c289d3050a)) (q (w 0x128c273851a8933 0x11fc3c284990f02 0x281c1b980df0b1e 0x18c206fc285026a) (w 0x193209ac5291252 0x1c5c1f9828586d6 0xaec2028775082e 0x37c3c187730ef6))) (q (q (w 0xf443288672880b 0x11fe17982c308ee 0xf4a24cc9f3050d 0xdac31944ed932a) (w 0x26841d783a28acf 0x191c2d880e7065e 0x275c47883d710f2 0x1cd43bc89ef0bff)) (q (w 0x2e42ff464d86fa 0x27d43be467f8e2e 0x1aee47883d68d2f 0x1d1e2c584d30a01) (w 0x89a3a4c01f0211 0x14f429447db83c2 0x1dec32682ba908f 0x19ea326c36b0ee6))))) (q (q (q (q (w 0x16a433e48c38c3a 0x1e0c326878493db 0x544294464d81be 0x1de4076867e940f) (w 0x2e42e9467f8e6a 0x24fc3224a0d80ce 0xb0c22883a30972 0x1112512c36b05e6)) (q (w 0x273c3be4a4186c2 0x111c32184449487 0x1a5a321c4050846 0x1a5e3bd82bd0586) (w 0x190e32686430ee9 0x2cc524c87b0e6d 0x21e431a8a2e949f 0x1b4452783ed05da))) (q (q (w 0x108c202844506ba 0x190e32687750c86 0x283a326c3390891 0xedc37a4a0f89e2) (w 0x1dcc3bd82bb0c86 0x28be05b87368c87 0x1422527c44f0d2d 0x8bc2b08293035a)) (q (w 0xa4c0c281da94a3 0x1ab4528856e83b7 0x294635685690d2a 0x1e0424684d313a9) (w 0x154c49d85790b16 0xed4202844d0672 0x1dcc3bd82bb0c86 0x27be4f783d693ab)))) (q (q (q (w 0x1dfc17988790ca2 0x108c3ba836b13aa 0x101406f8783088e 0x1dec15d8643076a) (w 0x85451f49d58ee6 0x154c2be858b09ca 0xed42028a538ef6 0x1dcc3bd82bb0c86)) (q (w 0x162c4e884ee94ab 0xed420284450aa6 0x1dcc3bd82bb0c86 0x1e0419e884494af) (w 0x123425188df01de 0x2e44ec859f0e2e 0x7641eb877d017e 0x1a5432882c3057e))) (q (q (w 0xdac2da88790d72 0x11741798a570b1e 0x1dc43bc8a550efe 0x1dec15d837d0e6a) (w 0x1dd44ea86430ee6 0x162a422c0df0f06 0x295e2a989d589de 0x164428787470f01)) (q (w 0x101421184450672 0x190c1da8579091a 0x1a543b9877b0576 0x29544d3838d0b6a) (w 0xaec20288450846 0x162a202c7730ef6 0xb0c23b450f8aa6 0x14a452783348c87))))))))) (q (q (q (q (q (q (q (q (w 0x231443c89290c6a 0xd4436880671272 0x113419c83530646 0x25ec2c7836b13a6) (w 0x211606f8783080a 0x1b4249cc09712a9 0x23c44df49559442 0x1bd24bdc9d70efe)) (q (w 0xfec1e949d381da 0x2e44eb85ff11e2 0x156610e85588bff 0x28864e985ff0e2d) (w 0x1e1439a877906d6 0x1dd442280df0f06 0x1a9635283d0908b 0xe8a527c48d0a35))) (q (q (w 0x23142c788d10d2e 0x139c191845d0892 0x106406f877309c6 0x15642c54697880a) (w 0x1e0c1b586968ab3 0x37c15a855901be 0xe943ba84050832 0xc742644697908a)) (q (w 0x2966030833694ab 0x296e25c817909b5 0x28fa52ec8a70861 0xca42154a3f8ef6) (w 0x23c445383a307a2 0x23144eb887911a2 0x14161a1850494bf 0x217c2b481470939)))) (q (q (q (w 0x298e143876e94c3 0x107e20f84210575 0x18860d681d70c41 0xce41a2851f0da2) (w 0x299e30a863694cb 0x2622534c5ab0d21 0x266c3bb4989871e 0x75451f4a6b874a)) (q (w 0x29be4c4855894db 0x120a538c36b0a51 0x12344a74a73894a 0x29d6491899a929f) (w 0x29de16f82db0a35 0x29e628f82e30a39 0x6b40eb828b0edd 0x215627b885494f7))) (q (q (w 0xcda53ec1d70a41 0x26842cf83d5006e 0x229c215833b11be 0x275c43c88f10c6a) (w 0x1df41618a5f06ca 0x29fe22b84c88857 0x28fa540c1ad1099 0xfe438b827d04f6)) (q (w 0x151253aca751507 0x2a162b4856f0416 0x20e24c2c3391309 0x14d2543c3a3079a) (w 0x1b419b4a898a9e 0xcec31185a905ee 0x13743bf8431067e 0x2a2e39a87710ef2))))) (q (q (q (q (w 0xb6423d813d024d 0x178c153833f092a 0x4f64ac87710ef2 0x21e445386351515) (w 0x231446883a30702 0xc3419842a78586 0x13c44d342d98622 0x29b41af45e38b1e)) (q (w 0x178c536c51b0a3a 0x12342ac82b1056a 0x162c29e821d0ad2 0x16a22f1c7850ee6) (w 0x2a2e19a83310076 0x18ec1b685250bc5 0xe0415382d9027a 0x214431a83a306c6))) (q (q (w 0xb0c462887911a2 0x29d43ba84270f0a 0x217a09ec92307e6 0x127408881470a8a) (w 0x187433c86a9150a 0x44646288510bb6 0xaf41948a310905 0xe0415d83a3094a)) (q (w 0x1dec3b9811106fa 0x13cc27f87710ef2 0x1a0446288d10efa 0x149c25d411193ae) (w 0x8cc0e1817504a2 0x9cc3b6876f0512 0x15a42b78a3f04d2 0x17e43108521091a)))) (q (q (q (w 0x13fc3b887790bb6 0x120a153c6d109e6 0xaec1d184a5057a 0x1174153837d0702) (w 0x139c3bf81110a4a 0x1dec3b984e909ba 0x16cc30a877d09e6 0x231442888d10b1a)) (q (w 0xce426989d70d02 0xa9e1b683a28223 0xcfc19d83450221 0x10c409e89230f0a) (w 0x44643c88a71246 0xca608a833f0c39 0x163430a84f314c9 0x21e445384310efa))) (q (q (w 0x446088813d1246 0x218a09ec1850a39 0x12763c0836d8686 0x151630b86550805) (w 0x12722f1c3630a65 0x1dba088c9230222 0xbf4264449d9356 0x75c149461789be)) (q (w 0xcc401d82fa8c43 0xd0c218463b866a 0x225e27888968cab 0x1404284831709b1) (w 0x12e2518c48f09b3 0x266a532c317061a 0x22a421641118222 0x2a360c0816c94eb)))))) (q (q (q (q (q (w 0x16a2088c9230221 0xb7c242492380da 0x293c23b42df8916 0x2a3e036892a949f) (w 0x115c53f831d1435 0x7f610781fc94ff 0xb9c44b4a9184be 0x2541bc4a9385c2)) (q (w 0xbf45058a9587da 0x282e21182b5080e 0x1d7254bc9770891 0x120c3be4a9986d6) (w 0x113c15e82c3091a 0xcf453282d90a02 0x2a761de86f49537 0xbd617782f51369))) (q (q (w 0x211254fc3d507a6 0x10ee21186970876 0x278a34bc3630745 0x1df24f1c379012e) (w 0xbcc161877f10aa 0x1b440338333066a 0xce41ac82e305b6 0xd5c1a884049543)) (q (w 0xbb41f64aa3888a 0xc8c15a8558954b 0x2a9e4c38449080a 0x1dd2554ca93115d) (w 0x10742048717050a 0x4443bb8aa707e6 0x2a541f34aa78f06 0x1564555c31f152b)))) (q (q (q (w 0x13b439b4aad856a 0x1c5c1fd86d10172 0xdac076867f01ea 0x101415a8785078e) (w 0x15621fdc1110eee 0xfec422467f89ce 0x1ddc2028aad0eea 0xfee55387830222)) (q (w 0x16bc28381d9036d 0x1e0419c8359136e 0x134c5538aa3088a 0xac408887770ab2) (w 0xc1c1f6484587f6 0xde40068095154f 0x2a744224aad934e 0xfee1fd81110eee))) (q (q (w 0x225c50d84a508b5 0x17fa422c4dd09e2 0x1e1439a877906d6 0x107420487170eea) (w 0x1e0c088877707f6 0x1df4173848287f7 0xfcc15e82c3089a 0x117417987650d72)) (q (w 0x1dcc1ab88450efe 0xdac21d82af0b1e 0x1ddc1fd84230eea 0x28fa557c7830222) (w 0x9dc1498ab1842a 0xd6428381ad036e 0x156422684d30672 0x25d41e94ab38562))))) (q (q (q (q (w 0x2a7455983f3083a 0x21e44db86510b5e 0xdac21d8aaf0f02 0x1ddc1fd84230eea) (w 0xdac51087830222 0x1e0c1fd84230eea 0x1ddc3c287350ef2 0x2aa44bd43fb8222)) (q (w 0x1dd420e871707e6 0xfec06f89870812 0x20da21dc1110eee 0xcc42ee82ef0d16) (w 0x1e142a882c308aa 0x5f43be83fb0a4a 0x1df424785010a12 0xb6c2ea877f10aa))) (q (q (w 0x1e14225833905c6 0x1dd420e871707e6 0xfec06f89870812 0x16bc45581110eee) (w 0x2a7421d8781136e 0x4443bb83fb01be 0x115617a83d48877 0x107438b80b9153d)) (q (w 0x2a8406f455187e6 0xfec54e80de8bab 0x11322eec1110eee 0x22ac2ea85dd0aa2) (w 0x1de44eb89b711e2 0xfec06f82c90e6a 0x1ddc21d84230eea 0x255438b443b8222)))) (q (q (q (w 0x16c437a80ed01ea 0x108c3ba843b10f2 0x2a8a2a8c1110eee 0xfec06f8551153a) (w 0x1dba2a8c1110eee 0xd6452385d583b2 0x10ec1fd80df088a 0x4443bb84230aa2)) (q (w 0x1ddc1fd80df153a 0x27e437a45518222 0x15443ba80b90e6e 0x274c38b88790b62) (w 0x10ee08887770876 0x23c42ff80b908a9 0x1e1439a877913ae 0x107438b83f30592))) (q (q (w 0x37c21d84090eea 0x446088877707f6 0xfee2ec85e902ad 0x132c2aa8181147d) (w 0x10ee26e84f11276 0x115631d862711bd 0x26741d582c3061a 0x127a2a8c3830686)) (q (w 0x8c099449f9186 0x1776273858a8bb3 0xfb41b182ed1279 0x176424145e987d6) (w 0x8340ff45d9890a 0x148a2ffc22d0456 0x15fc2c1822f14f6 0x8bc14546278af2))))))) (q (q (q (q (q (q (w 0x1b442548626906f 0xd0c1a283a50f02 0xfcc217899b0672 0x185443c88a70222) (w 0x12a415d46278b1a 0xcfc19d8a8e9187 0xe8c198833706ce 0x1544217493d8586)) (q (w 0x26dc45584b50862 0x15461a18879114e 0x1daa4aac3a50861 0xb744ec49758482) (w 0x185441b42dd8906 0xf041dc82ba906f 0xcdc1d38a8e92f7 0xcec19f82c3127a))) (q (q (w 0xe3c1908840927b 0x274e05b82549083 0x15544fcc185147d 0x137449d84a30a3a) (w 0xe6c24e4a2189ee 0x14f4227852912ea 0x129c2bc857f0906 0xbf419882bb057a)) (q (w 0x13dc3bd877305da 0x25d62aa8a3e893b 0xeac26c848d0af2 0x1de421784310706) (w 0x229c24e89250ee2 0x21e449488ab0b5e 0x12d43c188c5136e 0x1e041a18a5309ee)))) (q (q (q (w 0xdb224ec1111442 0x291e3c084d9874a 0x1276088849d1442 0x1542423c8470af1) (w 0x10ec3c087710ef2 0x92c2bf443b8222 0x1df422d843a8aa3 0x10ee3ba8777093a)) (q (w 0xa2c51f81d30edd 0x12761178a79035a 0x10ec313c62711b1 0x1ddc3ba877b0ee6) (w 0x127e0a2849e8877 0x13cc529c4a305b9 0x2a3e16184c494f7 0x28fc274849d13b1))) (q (q (w 0x128c4fd857f0aaa 0xcc254ec77309e6 0xb0c3238635127a 0x12344d4857e927b) (w 0x256408882c308ee 0x26a63be8451118a 0x16d43068111153a 0xbb41cf8838953b)) (q (w 0x162c2a98a951543 0x1dd4246850109a6 0x92c5314aa38686 0x444551857f045e) (w 0x2a2a531c7770dea 0x1de426a8623073e 0x2a8e1c187350ee2 0x14042838a9b093d))))) (q (q (q (q (w 0xeac531858f1546 0x18342ad87710ef2 0x1a0443c86350d2a 0xe0c088847113ae) (w 0x1e041a18431085e 0x1e0c3b9845d153a 0x10ec3bf85b50cb6 0x1dfc3c189a90eee)) (q (w 0x8bc34f449f8876 0x25561a189549353 0x1d1e24685710e8d 0x298e2aa823d0af5) (w 0x4443b98a7b148d 0x11f417b89ea948f 0x1de4161893d08ee 0x256422887350ee2))) (q (q (w 0x291c3be8879118a 0x11743bb8783093e 0x189c21d877f0ee6 0x1ddc3ba877b0ee6) (w 0x127e17e89c48877 0x2a52313c4f708b5 0xcc4158893d85da 0x108c50582c3080a)) (q (w 0x1b42d4862a938b 0x18ae16183350c76 0x179e2d285e702a9 0x21e431a89c51485) (w 0x108c20484450672 0x2a5231dc43b0eea 0x27ae15a89c58636 0x1dd42118409088a)))) (q (q (q (w 0x24a42944a0b8876 0xac45564a43918a 0x102431d8a0b080a 0x1dd421d84230ee6) (w 0x10ee21d81111446 0x15f231dc1f10459 0x22a424e4a0b847a 0xce41908a6d085e)) (q (w 0x146c1f9857f0aaa 0x137451084a313f6 0x127627b81110eee 0x2822523c4990edd) (w 0x1ddc24e87811506 0x2a0c3bb449d8876 0x5fc4ba4a6d8876 0xc6c18e851f1276))) (q (q (w 0x13c42648a1b0996 0x1e0253dc77309ba 0x196c5368a7b1396 0x1ddc24e845b0b6a) (w 0x127621d83cb0222 0x29b615882b50809 0x14a40c0844f0995 0x138c2c5853d12ea)) (q (w 0x1dec3b98405118e 0x113c50d440589ee 0x14f44ba852909ca 0x101415784a70af2) (w 0x1dcc27b88c51252 0xdac088849d0796 0x1bd2202c43b0f06 0x12762aa857d0492)))))) (q (q (q (q (q (w 0x133c05d82ed07ad 0x9b40c087170eda 0x127451f84e504fa 0x116c43c865106d6) (w 0x4443c1843b080a 0x12764bb8896880b 0x27ba4bac4e9147d 0x1dfc179878306d6)) (q (w 0x21e4328843b080a 0x1e045418504880b 0x10141d2843b0946 0x136420249ef8222) (w 0x225c4208a2089b3 0x1dec3b984d90f02 0x13664f784050222 0xb7427989550f01))) (q (q (w 0x1dcc22e89ef080a 0x25564e785b50cb6 0xb7250dc3390a41 0x25542c784d908ba) (w 0x1ddc202877313de 0x25561b589fe89b3 0x1df44f7c8790c8e 0x1e0c21d83a509b2)) (q (w 0x10140888a23080a 0x10ee49488c4880b 0x1dcc22b84f705b9 0x282e2a58a0a89b3) (w 0xd1428f81d50da1 0xdd429d4a218672 0x58c53f86c49507 0x2a6e3b984f7094e)))) (q (q (q (w 0x58c54ec8d90d89 0x148a0b1c77b0ee6 0x1a72551c4eb03aa 0xd0c3a3869d94ba) (w 0x1d1e1d284a30f02 0x10aa52ec3210575 0x1de424884d90592 0xd8c20287350ee2)) (q (w 0x10ae1d2877714be 0x11da34bc6970a65 0x14d4322844f10ca 0xddc16180970746) (w 0x12443be83630712 0xe9424682e71536 0x191c54344918a8e 0x1ddc43c842b0c6a))) (q (q (w 0x13643be82c3074a 0x101408883cb0922 0xfcc49d878089b3 0x151c248842b09b2) (w 0x10ae1e584050222 0x1dd40b183c10de9 0x58e20281110856 0x6343a38ab10af5)) (q (w 0x1ddc53583f30d8a 0x10ae08884050a8e 0xb0c29983630955 0x58c215877d08b2) (w 0x10143b983a50a8e 0x178c3b241638222 0x21a215c77f08b2 0x28243bb449180b6))))) (q (q (q (q (w 0x128c3b9842a8957 0x151c2bc84ab0f02 0x10ae088840502c6 0x13742788a211561) (w 0xaec27386c489b3 0x1dd22f1c36f11b2 0x116429985e30856 0x12a4430842f09b2)) (q (w 0x1dcc25587810946 0x15f42bc87770ef6 0x44420281630a8e 0x1b140c68ab08857) (w 0x151c2be842b07e6 0x58e088840502c6 0x113c215c66b0a65 0x23144ac82c308ee))) (q (q (w 0x13660f982268957 0x15f411781d9148d 0x151c2bc82e30896 0x44420280df0776) (w 0x108c255466b82c6 0x129c3be848d14da 0x37c1dd85470af2 0x19ac088840502c6)) (q (w 0x58e0c1816c8223 0x15f2202c45108ed 0x175c2fc44ab8aae 0x154c4b541c38386) (w 0x128c48b45f98562 0x13840ea851e8cd7 0x15fc12185d88deb 0x1d1e52b82ba8e6b)))) (q (q (q (w 0xaea3bcc2e30af1 0x16a24b5c8d90a1e 0x28860738a09816a 0x291e15d84e30ab1) (w 0x295e13b8273147d 0x297e0dd81bf0b55 0x79a535c0b301cd 0x262415d4a6d8406)) (q (w 0x147a543c4dd1526 0x7dc12f4a9b831a 0x2aa650a83d283ef 0x2abe2c784a30e69) (w 0x1402558c61d0d51 0xeb4218469d8d3a 0x197632e84309567 0x13ba33fc2b50cfd))) (q (q (w 0xe8a277c58b0646 0x22dc12a4ab586d6 0x25842038a94956f 0x291e4638a46880f) (w 0x81c0f285fd0c45 0x81e2aa857c83cb 0x16742feca570edd 0x293255dc7771573)) (q (w 0x1c5c3688abd8172 0x166c3b780f101f2 0xeec4634abf8222 0x1df2560c44b0892) (w 0xb0c5094ac38586 0x2b1e2c18578958b 0x154c20a85150b15 0x2b263bd877312ee)))))))) (q (q (q (q (q (q (q (w 0x15e2343c6350d0d 0x1dcc4bb85531592 0x281c3204ac98ef6 0x11241618a28940f) (w 0x4443c285970ede 0x11fc2ae86a49453 0x11fe179845106d6 0x160c29181d3147d)) (q (w 0x11fc3c1842b0a9e 0xfcc20a88c705ce 0x1dfc22c82f31452 0x1e0427984f10efa) (w 0x1e142cb85930ede 0x16443bd87731446 0x74e3ba81111576 0xd1c05c8ac50ef9))) (q (q (w 0x3e43bf86d109ee 0x166c55f876f05e6 0x111420e87170896 0x44455d859103a6) (w 0xdac35244598eea 0x14f42a3878308a2 0x1df43bf857905e6 0x1e0427984f10952)) (q (w 0x1dec46383f308b2 0x16440e984450ee6 0x11663ba81111576 0x11fe05c8a15137d) (w 0x1b443bf86a580ce 0x1dbc3c080f909e2 0x11643c285970b26 0x11141f9841d0e2e)))) (q (q (q (w 0x2aec3ba81d30896 0x9520e9c5910222 0x133c32481490b66 0x13dc3be845b12aa) (w 0xbcc52644598f06 0x1c5c05d84590efe 0x1b4413282790eda 0x2584191831b06a6)) (q (w 0x164c2cd87850ede 0xb8435a80df0f02 0x4443bd8773074a 0x37c2a3877888b3) (w 0x1dfc27b8ac28ef3 0xbcc36880b91426 0x3c455f80f90e2e 0x166c3b78339088e))) (q (q (w 0x1dd422c8ac90f02 0x44455d859103a6 0x1c5e2c385788da3 0x1dcc36888c705c6) (w 0x16440e984590ef6 0x11663ba81111576 0x13c41ae8a4b0efd 0x11643c285930f02)) (q (w 0x2aec2c881d30672 0x269a0e9c7750222 0x139c26e82bb0712 0x1b4655c811088b3) (w 0x166c3c089f90a45 0x15542b88a570ede 0x37c54a831f0b16 0x1dcc1dd8961076a))))) (q (q (q (q (w 0x4440e984090ef6 0x29ba4fcc6d10eee 0x1dec3b980df08b2 0x165c2ea44598812) (w 0x102422489f90f0a 0x74c08886d10eee 0x25841da89c48bab 0x11642c9878093f3)) (q (w 0xb8406f89f90f0a 0x1b443bb84090baa 0x74c088877b0ee6 0x1ddc204844481bf) (w 0x37c0e981111572 0x1756368877688b3 0x3e417189eb06c1 0x1b463bc8409088e))) (q (q (w 0x1164368828f0afd 0x111c3c0859b0ede 0x44406f81d30812 0x27444b5428f8baa) (w 0x1b461a883570aa6 0x1dcc2ea828f12ee 0x116406f81d30ef6 0x10240ec8446851f)) (q (w 0x165c3b780df03a6 0xa3c3c285950eee 0x15c428d40df8222 0x2aea0e9c4e70b16) (w 0x17f20ecc1111446 0x764147c7850b2e 0x166c2fe41d98222 0x194435b44598222)))) (q (q (q (w 0x114423b86730c6a 0x29ec1b5877f05e6 0xdcc22d82c30f06 0x123425184a90efa) (w 0x16743bb84230eea 0x11643c08a570ede 0x146a1b9c0df0222 0x154c2aa897712ea)) (q (w 0x16743bb83730af2 0x11643c08a570ede 0x163c088877b0ee6 0x44414781d901be) (w 0x446176899c81bf 0xf4a0ecc5af1391 0x115c4fa428f8176 0xfe4137871886e7))) (q (q (w 0xc541c2820888b3 0x36c06c814102f6 0x8260a4819a82f7 0xf5218ac149034d) (w 0x2f42d4438585e6 0x6bc0d885a48bab 0x106c20b82ba8bfb 0x1dce18984da8d6f)) (q (w 0x1dd60d781b10229 0x1cea3bbc20f04bd 0x1de63ca8013001e 0x1de23bdc3450da5) (w 0xe2429947798012 0x1d40d4477d8722 0x1e060e781a68eff 0x69a4bac4570ef9)))))) (q (q (q (q (q (w 0x16840d549c98392 0x2541f345a18352 0x73c0d449eb87da 0x27e617984be93eb) (w 0x1afe16186bf12a9 0x1344265831f0609 0x23b64768332942b 0xf161e282b10791)) (q (w 0x1de21e4cab11509 0x167443c47798f2a 0xb7417382ba9447 0x115c27b89751453) (w 0x1cec4478a8292eb 0x152c29a4a4b8f1a 0x61428f41ef83de 0x29ee05c80e694af))) (q (q (w 0x293a558c1230355 0x23641f54a4f90ca 0x2aee091819c9573 0x2aea336c66d0a51) (w 0x72448c4abf8bee 0x2b2618d835e9587 0xfc41f6838b14b9 0x14cc10981f894bb)) (q (w 0x4b41154acb8a76 0x42c08481aa959b 0x2b460c1851c959f 0x942099c1330915) (w 0x58c26449319262 0x245c2ff416389a2 0x496092892c95a7 0x66256ac91d1041)))) (q (q (q (w 0x13c40b14ad78bee 0x7c010848a95b3 0x2b762b8858a95b7 0xfb256fc1510a5d) (w 0x1b0636083790716 0xde234fc1230d3d 0x128c2424ae18716 0x26f619c89bc95c7)) (q (w 0x271a572c4510a55 0x12a428d4ae78a8e 0x133c12c81f895d3 0x138c2c5831d041e) (w 0xf7412c84ce95d7 0x163c1f643dd8b16 0xf842c84aed89a2 0x96c57644c38986))) (q (q (w 0xf7426182590b12 0xb9c215857b110a 0x25c57582a30576 0x1df42a385350a66) (w 0x7e41ee842a84b7 0x1df412d811f08da 0x151c29a8533012e 0x11ac136875484b7)) (q (w 0x15f42bc8885041a 0x14cc151809704b6 0x134212dc5470a6a 0x284a18fc4cb063e) (w 0xb0c19a43dd868e 0x2bae1a385088987 0x1a72576c2e710d9 0x1b7a34ec5990686))))) (q (q (q (q (w 0x23b42184aef868e 0x1952476c5990686 0x2dc39746558b32 0x2dc3924af18f66) (w 0x13c427084ca95e7 0x2bde0c684ca95eb 0xcda57cc3430665 0x39a57dc8250586)) (q (w 0x16644ed4afd90e6 0x16b62d6863093b7 0x17aa318c94b0b19 0x1f2a0aac1550b4e) (w 0x195a4a5c6eb0396 0x2bfe40e800f0012 0x1cfa580c18102e1 0x2c0e3d6800f0012))) (q (q (w 0x69c0d184fb026d 0x42c08481a4960b 0x2c1e090800f0012 0x69c0d280470e91) (w 0x1d260098b02808f 0x1d0a581c013160d 0x1f0c004800f0026 0x2c26095822c960f)) (q (w 0x692561c4f51585 0x60412f4b0b89ea 0x2c3e16f82c4961b 0x1f12588c4570915) (w 0x263c1834b138586 0x6342c5498f87e2 0xf7e35883df162b 0x1ac60d5815f0b41)))) (q (q (q (w 0x2b0a58bc3ad13fd 0x57c57b4b1989d2 0x164258dc4f915ef 0x4241164b1d89f2) (w 0x2c8615a835e963f 0x1c6a591c9770a41 0x1472592c7a907f2 0xbcc1984b2789ba)) (q (w 0x2cae17983329653 0x1a6a244c4f70911 0x1e5a596c4f109e6 0x59c2684b2f88a2) (w 0x2b6c09781a89663 0x2cd603a81a29667 0x2cde1a983590575 0x2bd259cc4f91391))) (q (q (w 0xb9c2574af582be 0xfb2257c57b0afa 0x2c8259dc3030196 0x6240d24b218562) (w 0x5c259ec58f0306 0x140a59fc1a90092 0xb40544503891e 0xb5c0144b4181e6)) (q (w 0xb5e1a280810862 0x25325a1c21d1275 0x13cc28e494d89e6 0x13c44924b458946) (w 0x2d2621189a6968f 0x34a5a5c2ed1249 0x25dc2224b4d809e 0x2d3c2c78b22969f))))))) (q (q (q (q (q (q (w 0x2d4e2aa857896a3 0x2d562aa82150af5 0x11da5abc35b0575 0x19b423b466f8cde) (w 0x2d660a784ba8cdb 0x219e2288867136d 0x2b525adc36b051d 0x1c0a5aec803075a)) (q (w 0x7fa5afc711075a 0x14c61098531012e 0xd825b0c2c308f5 0x241a5b1c2b1056a) (w 0x1240d2490789f6 0x26ec4574b658352 0xf0c2bc4b67855e 0xacc23782b908d6))) (q (q (w 0x2dae27d859096d3 0x1de25b6c3430f35 0x102c44c41d183a2 0xb9c17480b096df) (w 0xa9422e40b18962 0x1aae15286aa88bb 0x278230bc4f10c2d 0x153450c49e189e6)) (q (w 0x2a8e1aa8aa29433 0x2c623aac0130ea9 0x57c59c4b19823a 0x2c9e2788b269673) (w 0x269a4e5c5991395 0xae42fc49a7919a 0x178e15185e28bf3 0x55252ec95114b9)))) (q (q (q (w 0x247425741558206 0x27962c989e4895f 0x2112282c5990a09 0x40409248458552) (w 0x19762ca865c824b 0x101a556c8cd1559 0x23dc4444407876a 0x23de2c98a509113)) (q (w 0x132426580510609 0x1d56090875494a3 0x29fa561c11d1585 0xabc4224a7f89ee) (w 0xdce27b8372908b 0x28c2203c423080d 0x1a419a4a318b26 0x1d225b8c2c3068a))) (q (q (w 0x270c3b647498f5a 0x2dce09585fe8edb 0x34e002800701a5 0x11e25bac32306bd) (w 0xd143654b7788a2 0x2d940c1817096f3 0x543a14b7b834a 0x2dec28e4b7d8022)) (q (w 0x2dfe23b8123091a 0x29425c0c20f044d 0x11a45c1c2b708da 0x28fe11c8a3e970b) (w 0x2e1e0ff8007122d 0x2e26235846d0a39 0x2e2e27a812d1231 0x14ea257c12d095d))))) (q (q (q (q (w 0x57408b4b8d812a 0x2df40f681f5160e 0x12be257822a82bb 0x12ca5bec04d008d) (w 0x2902259c48505be 0x290615882b50716 0x132c264805102d9 0x2e3e2f0812682db)) (q (w 0x1b5a5c8c4a30af5 0x123c41a4b93868e 0x4c5674b95904e 0x3c0098666959f) (w 0x122a5cbc8210012 0xbcc4b24b0f961e 0x108c5b5496585da 0x2e6e21183ec9733))) (q (q (w 0x1cfa04cc3630131 0x4c0874b9d802a 0x2e7e2348009001e 0x4220f4c1e90ea9) (w 0xd1c3754ba18026 0x2e96247856a9747 0x7a23c0c4f50f01 0x133a5d3c25f04d6)) (q (w 0x372313c4cd0c4e 0x7a4113405380a6 0x297e52f862281bb 0x2ea617182e10afd) (w 0x8925c7c5d7171d 0x33c0234bab825a 0x2eb6161847c808f 0x2e7a5d7c12d161d)))) (q (q (q (w 0x4c3794bb1847a 0x1c1c0048707001e 0x2ed621d852c9767 0x4c00780090d25) (w 0x21ec4414bb7902a 0x42a5ddc0671773 0xd7a5dec0130012 0x2efe28e852109ce)) (q (w 0x220c5e0c0b70e45 0x1a842954bc381ce 0x1de2350c45116b2 0x4c0048109044a) (w 0x156c56a800f0eaa 0x2f1613982770242 0x25025e3c5470af5 0x11443fb4941829e))) (q (q (w 0x2f2e17987f09793 0x2f025e6c3550575 0x13cc2ec4bc18182 0x2f3e27889368bb3) (w 0x2f1412382410ef1 0x176625185d8848f 0x1e625e2cb891605 0x14725e8c787029e)) (q (w 0x9dc1234bd38ae6 0x23041fc874c848f 0x244604bd58cc6 0x218a5ebc00f0026) (w 0x5c40d34bd98b2a 0x5a5edc005003e 0x200c5eb4bdd801e 0x4c004862497af)))))) (q (q (q (q (q (w 0x2bfa5efc811001e 0x25b412a4aff8026 0x2b5e56b858c92db 0xb0c5f0c071066d) (w 0x9615e802497c7 0xa225f2c1850349 0x155447f4be7836a 0x2fae03585a697d3)) (q (w 0x2fb6237846b0af1 0x2fbe4ab81b70f91 0x20ca5f8c8870f31 0xf525f9c59b0b2e) (w 0xc0c2684ab7956e 0x8861d9822097eb 0xb6e24182db13b1 0x11e20ecc1d90c21))) (q (q (w 0x5a40d343b38ce2 0x122c56d82c48c23 0x1cc48a42c585be 0x245649f84ba8ce3) (w 0x167a5fbc0c113b9 0xefc2be4bf9817a 0x111c20b8b3697f7 0x105e51b89bb0896)) (q (w 0xdda5fec1c115d5 0x25da5ffc53b10ba 0x18418a445388a6 0x300627a8590862b) (w 0x1482601c22f0931 0x297a602c2e905ca 0x16744264a5f8692 0x302653c88d8980f)))) (q (q (q (w 0x1262605c01f026d 0xc8c4dd4c0d8b3a 0x30462738960981f 0xfaa609c97b0afd) (w 0x12a45914c158846 0x11241db8b369647 0x60413f4c17888e 0x306e0d68a389833)) (q (w 0x29225d2c5931749 0xb3c2504c1d816e 0xaea60fc47908fa 0x308628f8921064a) (w 0x2582318c14f0c61 0x106e224844b0836 0xf044bd84e31539 0x309622b825a9847))) (q (q (w 0x67a613c0f30119 0x30a60a7825701ca 0x147a615c03b07ad 0x14aa616c4dd09e2) (w 0xd7451a443b8876 0x30861c78c20985f 0x11242238c0f14dd 0x231c2234c0f8812)) (q (w 0x122422e84869863 0x30ce0e7851e8913 0x133261ac15f0999 0x230a61bc17f0312) (w 0x230e28f852109d6 0x230c5abc35516ad 0x215c55d822a9187 0x94242bc2890c1a))))) (q (q (q (q (w 0x29b41284abb829e 0x30ee2ce8c029873 0x2dea61ec61712d5 0x16d44464c3f8246) (w 0x177c5768bc6911b 0x21b4173857c95db 0x21d2620ca630aaa 0x1445464c4393e6)) (q (w 0x7b45444c458992 0x3126091847a988f 0x312e2da860d17cd 0x1482534ca6909b5) (w 0x136a626c4a506b6 0x12fc2d5830f0d22 0xfcc4e5469196b2 0x31462478870989f))) (q (q (w 0x90c25383c10afd 0x275c34084be98a7 0x89262bc45118ab 0x270a62cc20f042a) (w 0x102c51a4c5b8182 0x31760388882946b 0x317262fcbeb0ee9 0x9543038c618b62)) (q (w 0x111a631c14f0182 0x3d460b4c6592c2 0x25b60a7896c982f 0x99e133826b0ef1) (w 0x6cc1a288e30861 0x238e0d9884c84d7 0x4c004800f163d 0x20ca58fc1e90242)))) (q (q (q (w 0x2d42d34c679396 0x170c0614c6981ce 0xcfc47740c38006 0x39a2e1c2bf0442) (w 0x16c451148499092 0x31ae0d480de91df 0x6b40308123032a 0x31be1bc83ee98db)) (q (w 0x2d12638c1bd0515 0x67a639c18d030a 0x266a63ac123007a 0xba40184c77875a) (w 0xd141a186e898f3 0x31f61cf833498f7 0x31fe43c88630c6a 0x10b41a783ad1065))) (w 0x34f885e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218257487577098),(4,125356406571143),(7,125356406571147),(9,125356406571155),(11,657604719695413264),(18,747675612596985927),(34,6494024117452704669832),(35,589325654546643882297691291803),(41,5760867891106229318638368031113226),(76,801725406000603219),(88,74961998034774437586477204),(97,27203266172774358056132618),(105,102265051635847),(110,1026923531727200428),(111,1425454),(127,80273610948643),(132,873790146729820294),(133,873792345753075846),(134,873796743799586950),(135,124804368777350),(136,1504313883556110433),(138,14905419600110310195234),(139,873793445264703622),(140,873797843311214726),(144,13087703212),(146,255045873673483133110347685898),(147,161631296618535),(148,161635054714919),(153,71939609680754869359984774),(154,1508769654561849426),(155,126456052375686),(158,1085498367919587501),(165,32342455320772238196957224),(168,3416435),(170,2435231451799768883210),(171,10994736874783114616842),(172,10994736881380184383498),(174,601696894284350887331099623488),(177,71939757254709658328088714),(181,8966176068551893532811),(182,71939794188743396533059756),(183,1053937981860438154),(184,1053944578930204810),(185,1053944579064422538),(189,3166841946426044148032764345832170247262806042),(219,864786795631353905),(225,2271877479334687806636249575604240),(232,869294795721678993),(233,75264524673631866286899405),(236,11843386218203491082288),(237,8855306451275415290000),(242,289708195437664667597495812147),(243,4206308037359240052776),(244,1026923531660058796),(247,1121529913046163637),(251,1094477525197996179),(252,837769598330101906),(253,1089973376620331187),(254,133053122240658),(255,1089973376486105234),(259,136903694680245),(260,1360181098931675150),(264,116560246309013),(272,1585337445699559497),(283,9150125523854793474088),(291,2040001),(299,576493191252230170),(301,1121529913650462902),(307,12550848669),(309,4722803380416374235153),(322,576523980396781597),(327,12765561280206010277917),(339,103375628089504463544025158),(354,1071983720075149455),(355,15436669062),(363,7140081699660586134022927570575374),(364,183624683593798),(365,8781695141208057848002),(366,8781695141208057913538),(367,1071983720075436198),(378,3689758687942767345698),(381,12175328519691929477130),(384,2744448),(386,119860459298954),(387,128656552321162),(394,1071953480081825807),(399,1071985919098724522),(404,16617317549041412775322158930233458722),(423,106394622792082213135155217),(438,70376328274008),(441,614091710584585833374241325254),(443,119860996235410),(444,133055135768722),(445,133055538421906),(450,1558304301117038618),(458,133605831188693),(473,576517933821083686),(482,136354476007576),(484,511805949951477851509452113648690531991618),(494,62127104802833),(495,9150571464888822374555),(509,2150183021712667094620374800023562),(514,13208386729564038815814),(515,616567287988934789903635005634),(523,564568668182714883271296229521),(525,616563056637872157411526312093),(527,1026942224498704541),(533,1099011914909565140),(541,576524531696156722),(553,616567590700032066023480500418),(554,55497419007053436558229601451265015874),(556,842273192386732123),(557,16242229475),(558,16242262243),(575,481935743770664974),(580,1089998668676251814),(584,53199119357155448965939336),(588,8590467128),(590,72846451646456524242059458),(591,1071985919098839245),(592,13282196226605859799080),(597,1121515068766748853),(598,136355549880550),(599,9187577558970179969199),(600,136355080093896),(601,9150666055327894225062),(608,8302034751047790174353),(609,183625354706958),(610,7302553858654636807934968194465862),(620,133603213639863),(621,1639371844329504812),(630,1292583676697788442),(631,1099010266179010769),(641,111225898316026438285582384),(642,62128917282904),(647,136905037152469),(664,134704335896755),(674,247616118703174372530829410332),(680,1121523865061171353),(684,1117025764334338260),(691,576523980396781594),(694,13872784779737511657560),(710,3539072),(719,213859441065994),(720,71939720181062681064751242),(721,216058464321546),(722,14315123789751604543522),(723,222655534088202),(724,224854557343754),(725,15089887040847405711394),(726,1508763056686546982),(727,3481969),(728,3514655),(729,3547451),(730,3383424),(732,3350793),(735,3481873),(736,3547409),(737,576527279267061774),(738,3416349),(739,3514653),(740,3547421),(741,3383583),(745,8590147598),(746,1842008535437951003),(747,14499591230488700059682),(748,9187564043226314096814),(749,14499591248083033849922),(750,134156593627341),(751,136905506881720),(753,75264598474123358187970760),(755,2028384577127457100133599765872650),(756,7505387889043061214556849848541282),(758,3350827),(759,4722659243236857823246),(761,3481903),(763,3547439),(764,1121528264047395029),(765,16175161566),(766,117269494144196338226946082),(767,1089973376687325330),(768,3350841),(769,70372704010266),(772,1071985919098314891),(773,80273610948675),(776,8781708621766947094667),(778,3547457),(779,1085496717980950733),(780,1121529913046130869),(781,3318109),(782,14942313105852063088706),(783,80273610948709),(784,1085473625417711761),(785,15052993570294320398402),(786,1035908187906162790),(787,1090000867967975594),(789,826975986577288458441941598242),(790,75264635322574957228515506),(792,576519580135342127),(793,576511335945879578),(794,3514703),(796,3187027),(797,102816619479187),(799,1612413468148555846),(801,196819561537634),(803,3514711),(805,12281389107),(806,1013431976714305617),(808,3514715),(810,193521630584920),(811,1089951383434608754),(812,1080944184179867760),(814,4464634540575601393744),(816,1558296054712582203),(817,702641815480746012),(819,1116972981198831736),(820,576511335945814042),(821,9187564044322335940742),(822,35063091988392191936053318),(823,1508763056686776390),(824,8781492448984833335435),(831,1117025764669882573),(832,3416427),(834,2974043),(835,2974031),(838,101167352111239),(840,4036587345214876296287292840751223722029154338),(841,1053922586415644778),(843,12618671958332241805382),(844,13208413754460270772294),(845,15705358563),(846,508966138500882520),(847,101167351095335),(848,287236849716500806075570077743),(850,481935743770664977),(853,16040878255),(855,13872496542763753201752),(856,71937949244090909535092874),(858,72846599202393065604653250),(859,8412728729037172129949),(860,576510785586020422),(861,1878051077896093722),(862,1026940026280878283),(863,4243215057748501282830),(864,599230082477696399194557923467),(865,1013431976244936864),(866,136905507045596),(867,16175128798),(871,1504261106326790224),(872,5050916747325275228129479150411970),(889,83572682735750),(890,8892402629445894381713),(906,576519583088468048),(907,136904768725208),(922,616566079210716153310124294297),(923,19193348113),(925,100065357152390),(927,837749804301860922),(929,864771402066083904),(931,616566683747399422821327765698),(932,102266662387770),(934,981864992377716826),(936,123158255796320),(938,125356406628524),(940,1558304301049856026),(942,1558304301049856059),(944,2842752),(946,576519582350270546),(948,8892402621749313249456),(950,837765196792938522),(953,1639371844329545772),(954,122105197422654854925770786),(955,102816485294234),(956,12215287980),(957,100065222598737),(958,133605831155925),(959,8781442908838572466311),(960,1085463728873414798),(1005,12349530163),(1051,1950160352067461168),(1052,1504264404458881094),(1053,100954456603869159950467142),(1054,196819561537603),(1055,196819561537571),(1056,1026942225639678146),(1057,9150233644884560453681),(1058,8929309628392866971849),(1059,111834825837855774541103186),(1060,21542158350),(1061,9150621011627119288416),(1062,8590467120),(1063,157788509052976),(1064,3449209),(1065,1008908577555570715),(1066,1094503917638443206),(1067,55617339787100409385312270),(1068,1035947773545725979),(1069,576514084523163665),(1070,133605831123122),(1071,576527280542253112),(1072,2891904),(1073,70375254458448),(1074,3481959),(1075,4722884455657577693222),(1076,576527279736946744),(1077,12282380345),(1078,131957033582792),(1079,3023183),(1080,576522881690370096),(1081,3547423),(1082,11806492730053185962031),(1083,8855419025868775497821),(1084,3506304),(1085,2351232),(1086,20334198798),(1087,13208693013371295645766),(1088,130857723322563),(1089,157236270161934),(1090,837771247731761298),(1091,11142315338119512449038),(1092,9150666047628291735610),(1093,911162559004888571988586995760),(1094,38690090848694060878143536),(1095,8965991420966902775942),(1096,1080959577744744497),(1097,725165861937872960),(1098,995401077208334400),(1099,132506923630800),(1100,68917073743779359821660314),(1101,8781695141208057634991),(1102,1121523865665077401),(1103,136905506832562),(1104,1085498367852429514),(1105,10536615994),(1106,1121530463808848073),(1107,3514721),(1108,2892097),(1109,3481935),(1110,70374113460238),(1111,8892344075504450085024),(1112,123158188458113),(1113,2744623),(1114,1292603468309823568),(1115,2842939),(1116,3416379),(1117,32438411804686),(1118,1008911882130563130),(1119,1008926176184377434),(1120,1008886590141939808),(1121,5050916750347700426093199841665169),(1122,3440768),(1123,1026944424931295426),(1124,4722659243236857790478),(1125,107214867234971),(1126,122060556427459),(1127,1876188),(1128,3449175),(1129,2810191),(1130,8781442908839042203787),(1131,127005875388591),(1132,1026942225773822146),(1133,136354475720793),(1134,8302025745496863408282),(1135,14315123807345938333762),(1136,133606032556210),(1137,70373106638865),(1138,8781708627814328426662),(1139,136905506963634),(1140,1094504467595583658),(1141,3383631),(1142,508960090112999438),(1143,19261038657),(1144,3416411),(1145,2842967),(1146,75264524615086170575487160),(1147,1020120928945452853645913292880),(1148,136905507012824),(1149,136352327802993),(1150,557140120883730048365980680256),(1151,136354475802753),(1152,136354475720833),(1153,172629432950834),(1154,1044962120432017583),(1155,1040432130981970062),(1156,1089997568291422291),(1157,1089990969476669504),(1158,130857387450534),(1159,13208413754460270542886),(1160,8634085096041432768608),(1161,1008926173768187931),(1162,1914089222441812010),(1163,126455515504774),(1164,74962293218737005958824112),(1165,1035930179346415643),(1166,16711983288),(1167,102816686727315),(1168,1085498366644265136),(1169,224854557343759),(1170,130857655943341),(1171,11806492703664302841873),(1172,3449203),(1173,30226244885683271100547082),(1174,30225580694794831592177674),(1175,11142315338119445266446),(1176,166579971440682),(1177,9150422825756194070571),(1178,113643749955255696299327544),(1179,1085498367852429482),(1180,1035943925054292115),(1181,134156593750236),(1182,8929224051753676865611),(1183,3481963),(1184,3984978645767281827866),(1185,15839494325),(1186,130853629173902),(1187,9150675061427435962580),(1188,35063092006408789468790858),(1189,8929021365024385925136),(1190,1085497268072218825),(1191,1085498366039531625),(1192,122060489121946),(1193,1612416766616289350),(1194,1540294301392265304),(1195,1080943079768596527),(1196,3449191),(1197,8412728729038447247554),(1198,614091106047893552814687387848),(1199,864793395117564060),(1200,9187505493132019597506),(1201,7084387452663326171179),(1202,71939793995057819854397504),(1203,8634112159971199967296),(1204,136904768684149),(1205,75264340161154582289383618),(1206,3947868970543292301326),(1207,1035928531555958918),(1208,106115020226720),(1209,102266796662930),(1210,73450914551760238665105602),(1211,8892357587952331268290),(1212,133603213631654),(1213,9187505488733100589209),(1214,136905573728361),(1215,72241730450702581410390176),(1216,1094477526070542490),(1217,106115221528736),(1218,1085497268138287153),(1219,1013431976714641568),(1220,15839469781),(1221,128654538793098),(1222,1585329197751664657),(1223,8634076146023963771018),(1224,1094498968359362743),(1225,101167352160403),(1226,2842911),(1227,32438948675598),(1228,8302034753246612430993),(1229,70375254491224),(1230,1504264404861722698),(1231,8633918497494601515146),(1232,3689758688492523159586),(1233,1071983718934585510),(1234,1099011915513651410),(1235,8634076146574324023500),(1236,100616454479923),(1237,1585320401054597185),(1238,8855450587357031080093),(1239,7505387856700126030729720984199195),(1240,13873055053439984148568),(1241,9187564047074940551344),(1242,30226503171627699851771914),(1243,3473536),(1244,3022976),(1245,8412728726838417309849),(1246,1085498363892015185),(1247,1558304301117038621),(1248,3948044635120968810538),(1249,8590319642),(1250,73148203431966120884183245),(1251,1099011914909311159),(1252,8892402596458196713614),(1253,193521630584924),(1254,70373710807054),(1255,15772475614),(1256,9187577559523492823249),(1257,172627285327901),(1258,1099010266179010764),(1259,3408000),(1260,8781695141208057774274),(1261,1657386792527921249),(1262,70372703944730),(1263,121504625598552),(1264,1121528814205984976),(1265,8929278090550621724846),(1266,544999334170386520),(1267,134156727763125),(1268,576510784042319914),(1269,999920078253801619),(1270,198466278277130),(1271,576523981134979160),(1272,123314123386402266510065730),(1273,2629760),(1274,8892402596457726746766),(1275,238052857880624),(1276,1630361895557619754),(1277,1121530463808970968),(1278,1071986469457453099),(1279,188023401283666),(1280,136901479940249),(1281,616567892931513989629069721816),(1282,70375254491216),(1283,1544798451580813394),(1284,1842008533760188443),(1285,1121529912375042229),(1286,70374851321873),(1287,132506923573467),(1288,43985431379982),(1289,43985162944529),(1290,8781708649257623699594),(1291,30226244885682721344733194),(1292,133606502260949),(1293,1085498367650693201),(1294,133606502310101),(1295,136905506963666),(1296,15090724718074006839310),(1297,28723388481),(1298,4243237584543737929816),(1299,40686628061198),(1300,589329282578656986125404045506),(1301,1292583126337929242),(1302,9003092100538791796940),(1303,157234122432529),(1304,500915750973232424705161973518060919259202),(1305,127005942538375),(1306,8302034752697057648785),(1307,1013431975707648145),(1308,70373106712624),(1309,13577380161132188532753),(1310,34458075464565442874843180),(1311,7121276478999942758446),(1312,72543851211628798608564368),(1313,576524531696156754),(1314,226507985788976),(1315,614091408168631960482851913922),(1316,8590147601),(1317,73450582456301174027010182),(1318,62127373238289),(1319,1052321879954918158025959948358),(1320,8781713157805590659276),(1321,75264524673637914204905666),(1322,8781713157805590683853),(1323,1085498367919390893),(1324,183628039012422),(1325,901329760518984575619112189995),(1326,68916963058805820916039834),(1327,153824247165813226898073070772647151149090),(1328,7627077366491404415415201427030088),(1329,136904768413877),(1330,1630361895557636173),(1331,2744641),(1332,277331515718200797126260490274),(1333,19194404878),(1334,4206308040108019122216),(1335,1117025764334338265),(1336,1666395641519816795),(1337,8892402627248079315142),(1338,1445725855640420440),(1339,1085498367919333575),(1340,1085498367919333552),(1341,157236269916174),(1342,8892402627796627103889),(1343,73450951463264434129682626),(1344,11879317569),(1345,1094498968963268755),(1346,931043344366741608341088960596),(1347,8892389114799325806786),(1348,133605830860978),(1349,15090940898555118239778),(1350,102266259726474),(1351,891425031574052344718624047176),(1352,8929066404872709161106),(1353,132506923507913),(1354,8929224051753676865738),(1355,596756016009306079611418329248),(1356,1558308700170182715),(1357,1085498366040080557),(1358,75264598451605360051028162),(1359,104575773159861363851673626),(1360,1504313883556061273),(1361,1085495067303846033),(1362,999920078253408331),(1363,70730351792736861997449354),(1364,414381199000289294),(1365,73148756843296081651073229),(1366,73148646162831639393763532),(1367,616566985868164856487181926553),(1368,1071952929991278631),(1369,1585337445699559504),(1370,1540294300586934342),(1371,3394610777814538207258),(1372,68916963058806370537586842),(1373,1414189110826254383),(1374,508956790638223377),(1375,1950150451093954574),(1376,75264044999740253590274208),(1377,9150670557827942441133),(1378,56630217752593),(1379,1121526614914212056),(1380,1008921229120831632),(1381,8966135548799832473746),(1382,127005942538415),(1383,4827778044966555561705352538964102),(1384,8892402627794479456427),(1385,73148498426729119146459270),(1386,15369437304),(1387,576487143736950822),(1388,72846451619420630209118346),(1389,1071983720074961031),(1390,1121526065225498841),(1391,1878064273109434418),(1392,133055739748498),(1393,9187564047074940698790),(1394,13651113095330943262770),(1395,1121529913046163639),(1396,9187564047075276095689),(1397,13577380161131920097297),(1398,1121529913986039992),(1399,1008885488952279121),(1400,1080966175620202523),(1401,1008892084880891931),(1402,1085496717980590253),(1403,1071985919098478765),(1404,1504264404458881038),(1405,12323506031599903391758),(1406,29058351118),(1407,1089996466230231154),(1408,128655344099466),(1409,8781677098768646135980),(1410,6715407572583371096198),(1411,105565197271104),(1412,100617260753031),(1413,1085464278964977830),(1414,102816283992218),(1415,1071983720075149446),(1416,8966189605742276296870),(1417,126456722677824),(1418,16376365229),(1419,1540297599927197778),(1420,1117025214175502509),(1421,129207784300717),(1422,15772401839),(1423,1026923531660066988),(1424,123159598211216),(1425,5050916750347700484649892280025264),(1426,8264979100320718872634),(1427,132506923630768),(1428,1504261105521393734),(1429,1504261105521393678),(1430,16175194339),(1431,1035927977571737699),(1432,8781708649256550097071),(1433,8781690634856295686279),(1434,6494042137350181625991),(1435,8412728724089973784721),(1436,1085496714558021774),(1437,8670969634721742692491),(1438,1067475718978773158),(1439,589330187723269991831885406374),(1440,7969898769480768716945),(1441,132506923532469),(1442,1121528814205984944),(1443,132506923385005),(1444,70730462473201304657821890),(1445,130857655705675),(1446,914332989407846546),(1447,596756016009306079611686912194),(1448,4888635187575354732396552516026544),(1449,136904768684213),(1450,16712007861),(1451,8892357580805304238225),(1452,13355929156955920621615),(1453,12765664863547799592989),(1454,125909115273305),(1455,136354475475033),(1456,196819561537574),(1457,131955691233424),(1458,1071953480082833547),(1459,596756016009306069164849627289),(1460,136904567423128),(1461,15503966383),(1462,131953609941073),(1463,68917073739262014017216666),(1464,1504258906900520977),(1465,8929061901823173083271),(1466,1067476271016509584),(1467,13208386729564038815782),(1468,702640713217220636),(1469,71939831077705953421156518),(1470,71938244396500787288752267),(1471,487324397251949798099251438078850222309415),(1472,12349530293),(1473,1071985919300223194),(1474,130857656164570),(1475,73148498426727470214791335),(1476,132507124932784),(1477,614091105974070521880817033383),(1478,1094498966211616915),(1479,30225064158939169960550434),(1480,1121530463808970936),(1481,864770300876300352),(1482,9150675058121249792105),(1483,136351522848888),(1484,127008694296751),(1485,1013430877135913114),(1486,878304191180750906),(1487,15235186860),(1488,68915929865476964399267974),(1489,1089950282312196177),(1490,13872496542763753201720),(1491,8412557571358597554330),(1492,136903225057464),(1493,1040432681274720431),(1494,196819494387750),(1495,8781690634856765448326),(1496,1121521114201645228),(1497,12081004696),(1498,576524531696025650),(1499,128654941454442),(1500,70374851567630),(1501,70374851567633),(1502,8412589094906856038538),(1503,72846562326918765798097040),(1504,119857236893723),(1505,1288149350664855566),(1506,8892402599207177150636),(1507,136905507012792),(1508,8486484121854260568154),(1509,1008926170479853643),(1510,72846193301957052722593937),(1511,132506923581610),(1512,1053944579600277547),(1513,75264672261105151724953776),(1514,67707889381477186628796509),(1515,123157383315552),(1516,66526963761232),(1517,589330187723269991831885373575),(1518,68915413320599808318160912),(1519,126455918198886),(1520,183623408468015),(1521,183625354657839),(1522,1071952930192834726),(1523,1441222257086570543),(1524,1103505066894467201),(1525,1823994136123162639),(1526,16711983320),(1527,8855301942176215605295),(1528,91282533276818569756532750),(1529,136355549028417),(1530,8781708649257690808459),(1531,70374851567658),(1532,1751936542890541083),(1533,1121530462734844057),(1534,13577380161131920236561),(1535,1094498968896159890),(1536,16175055023),(1537,12416188481),(1538,1085498365570318473),(1539,6510092336),(1540,596759038729710507953955029168),(1541,126456052375695),(1542,6510092344),(1543,5030636813601702141978528571457689),(1544,75264524669132665242984642),(1545,75264192587193745604542617),(1546,1013430877135978650),(1547,68917073752787108832157841),(1548,864793395117514908),(1549,97315369525304),(1550,70372703838225),(1551,891425031574052344718489354278),(1552,596759038434531075377449156784),(1553,616567590478657621391744450713),(1554,1121529913650503862),(1555,62871263855890825760325768),(1556,91278622229304971413020710),(1557,12765556771654822125579),(1558,132506923434160),(1559,8892344075504718160017),(1560,68917073752784910211891360),(1561,8892402629995650211985),(1562,8781713157803979694253),(1563,1071985917487882413),(1564,777460802746692388027088846888),(1565,12415934529),(1566,5050916749743495842778106297909442),(1567,71939831077705953421156391),(1568,9187559539074112348341),(1569,576522879072927791),(1570,71939794188743396533059755),(1571,133605830877365),(1572,1612380482799722566),(1573,70376328011823),(1574,8892402627246401388689),(1575,193528878473313),(1576,4722911480553876881456),(1577,1121523314298642585),(1578,576519582752784426),(1579,4722884455657577725994),(1580,12282405030),(1581,70374851567663),(1582,157236270161967),(1583,247607957531410640065261748239),(1584,235851351547951),(1585,58829979476015),(1586,616563056637872164009267445920),(1587,12987624852548561412188),(1588,14943150765484330426382),(1589,1071953479478657070),(1590,130845172359183),(1591,73148129640482377456369810),(1592,11806492703664302792721),(1593,136905372786861),(1594,11142585547498675355659),(1595,70376865144924),(1596,128102769434758),(1597,131951059804241),(1598,183624415182862),(1599,70375254392846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575820,get4 s2575820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0a640c07101bd 0x15f42bd838f05ce 0x32160e381a69907 0x1c40cd4c8782b6) (w 0x4840078bbc9913 0x1554124857c977b 0x32361c085449917 0xf4a647c5470855)) (q (w 0x239a648c651073a 0x3c06a4c93973e 0x9a45eb4c958026 0x6cc4fb4c9784da) (w 0x20cc26e882e9933 0x327611d8b1e9937 0x32464cd8c9110f1 0x219a64ecc9d044d))) (q (q (w 0x7641444c9f8586 0x207457f41d9836a 0xcd41cf843095ff 0x2e7c5de84ca9943) (w 0x9b43bc4ca38b1e 0x31ec4314ca584d2 0x9b41348b06994f 0x39a654cc970b3a)) (q (w 0x32ae05988ef91de 0xcec1ff8a210c45 0x1634431899b10e6 0x29d2657c5c3195b) (w 0x23ba53ac28707e6 0x327a658c0b300e2 0x4241124cb38246 0x32de004800f196b)))) (q (q (q (w 0x9a413681e90242 0x32e6121891f123a 0x1f2265dc3430f91 0x32e4652469d8d3a) (w 0x32f603486d69973 0x1f5c3948b5d195d 0x2e5c038845f0ea6 0x2d76134826d163e)) (q (w 0x32e447f826f01be 0x29d2657cc97194a 0x2e5c58388cf075a 0x8ec1368c97163e) (w 0x32e447f8caf045e 0x1c419a4a75994a 0x1cbc05c87fa963f 0x272c4548874995f))) (q (q (w 0x22a62cf868a90eb 0x32e63aa8bbd04bd 0x66a65fc87314d5 0xfe423f487d90fa) (w 0x2ef464a825e9983 0x10041ff8622992b 0x2afe55f822a9987 0x324264ec1e91939)) (q (w 0x1dec63f4cc58182 0x33263c88cc780e2 0x37c664859d0f21 0x1c405b88ee9993) (w 0x332e06f87870e32 0x29d4664879101d2 0xd140348c7e9993 0x33266648788999b))))) (q (q (q (q (w 0x31fa55fcabf0b19 0x333436a4ccf868a 0x188a666ca7501be 0xcec2d48cad074e) (w 0x1db463f80b5067e 0x1c43d587a30e7a 0x28844f8476d81be 0xe7c2d88635066a)) (q (w 0xeac038819d0bea 0x2c46149f1874e 0x6b40da87b30cd6 0x8ac091874913e2) (w 0x15fc2be8c8b0aa6 0x247406f858f074a 0x1eac3d1873d0486 0x10b419f8cc28cd7))) (q (q (w 0x16c44538a211356 0x32b6309828893e3 0x1c6a5b0c12316c1 0x3334074876d8eda) (w 0x9f43aa4ccd94ea 0x90c48e8c8b044e 0x334e0f0860299a3 0x2afa5bacb751689)) (q (w 0x9ec3aa4cd580e2 0x89c5df8571162a 0x6b44488cd10782 0x163c07e841319aa) (w 0x37c2128243123a 0x90c66a4cd79992 0x23be57888ee99ab 0x2dc091892f0e59)))) (q (q (q (w 0xce4073822b185a 0x163463f85b10bee 0x90c06f88ef10f2 0x33540d681b500e2) (w 0x37c66b80e911df 0x33366668cc914ea 0x335e36f81b3157d 0x1c9466cc0b70ba5)) (q (w 0x1c466b8cdb81d2 0x1ea4664824301be 0x2772666ca75199a 0x21cc6344cd7829e) (w 0x9ae13586d498d3 0x330c2168c690cc9 0xa1c11887750b56 0x184c14481af0362))) (q (q (w 0x9ac074871b13e2 0x1eac1d680710b86 0x9ae3db873d0f46 0x8c40738bf90bf9) (w 0x31a62c6849910e6 0x1b6436686e10dda 0x9ac038884d0366 0x337653a80df199a)) (q (w 0xa1c11b820304a5 0x17342e588b90c1a 0x337e39980b701ce 0x1c7c393871318d1) (w 0x163443980e7016e 0x119c23185688e3f 0x1c438f8cde99c3 0x3a442681af0362)))))) (q (q (q (q (q (w 0x29d406f826b19ba 0x336c36f426b999a 0x1ea4038884d0366 0x9ae53a80df04d6) (w 0x1c7e13e827b17ad 0x265a666c243044d 0x1c7c3928997816e 0x29d445e80df00e2)) (q (w 0x23fc2ce8ccd03c2 0x1b5a135ccc904d6 0x177a667c7bf199e 0x336438e4c239846) (w 0x37c0388ccf01d2 0x333e53a826b0f42 0x137413e8b431945 0x78449888869947))) (q (q (w 0x139c56e4931829e 0xf044bd8bbf15bb 0x1f1c49881ad19a2 0x163c07e84131946) (w 0x33343d087bb0f86 0x23fc3df85990f92 0x9ac0388cc9199e 0x3f62128a7501be)) (q (w 0x3f407489970e39 0x29d43d080df00e2 0x23fc1358ccd03c2 0x2b2207eccc9199e) (w 0x13742668c2d14f2 0x1d54649426b8b1e 0x265e19c83329263 0x15fa53ac925160d)))) (q (q (q (w 0x167442b4bbf8946 0x120a42bc0650366 0x2e7a241c2a5053e 0xc2c1ea4c938492) (w 0xfdc4eb8a0511e2 0x29c1c982109947 0x9a40074211815e 0x32563aa8c948727)) (q (w 0x30a664cc7b18fd 0x18342e580e7007a 0x30e2ce85ef0512 0x2f76004801317b9) (w 0x32e6134826d1971 0x32b2667c2130ea9 0x842668c0170366 0x846113822b0036))) (q (q (w 0x90c48e8cab1971 0x336665280df00e2 0x2d72658ccb101bd 0x184a5aec0df0b3a) (w 0x1ca41d68cdb93e2 0xa1c22f87530fae 0x8ec1368cb9172e 0x33646588b5d045e)) (q (w 0x9bc06f80710b3a 0x3043c34753994a 0x32962a9857c96bb 0x25ec15d84a90afd) (w 0x9f413d87789963 0x33763aa822699b3 0x38a66fc243123a 0x29a207c40f0142))))) (q (q (q (q (w 0xba40574ce3813e 0x15fc2be85530576 0x3396121891d12f6 0x24744bd8c8b19bd) (w 0x1d5465b4cdf8486 0x32de0098243123a 0x32da65ac10d1969 0x9f413d8243123a)) (q (w 0xa8465583ee996f 0x10942098cb70546 0x32ae06f8cd900e2 0x332e65587531995) (w 0x8aa42bc8570da9 0x13a45a28cd9922e 0x162c10e827e99cf 0x339c66f841109ce))) (q (q (w 0x546684ce78486 0x39c2d88ce70022 0x6cc44886cb016e 0x1c442b8cd5035a) (w 0x215e121859d01be 0x1ecc67380111739 0x27c465681ad036a 0x1eac38d80710cd6)) (q (w 0x215c2ce873d0f46 0x84421288ef01be 0x3f46558ccb0486 0x19ae3a9859d01be) (w 0x301c038859d18d1 0x1e4c39c878b0f3e 0x20ba42bc0df0f0e 0x336c14448ef9266)))) (q (q (q (w 0x167403883ad0186 0x30e39e87a30f56 0x39c1158c750b4d 0x15a24f8c5f710e6) (w 0x148430e848d070e 0x10b44d583390676 0x1dd44f886650d66 0xeb42c7822f0462)) (q (w 0x6b42ce80710b86 0x15bc4de89aa8b87 0x183c3098851114e 0x6d43d985c3050e) (w 0x1edc1d680c3035a 0x163c39e87a30f56 0x1d52061c3cb0b3a 0x147c113820109d2))) (q (q (w 0x126419c822f046e 0x20842ce858f18fe 0x6c40d781ad00e2 0x301c06f81b51066) (w 0xa5c14c83368b87 0x784128810318d2 0x1ab4117822719c2 0x16d424c86350b66)) (q (w 0xeb42ce8a230b1a 0x30c2e18c0700e2 0x1d4c3358857084a 0x4040cf40c381be) (w 0x80c11b45c38206 0x19ae41b8abe8c1f 0x289a359c0710b1a 0x325a3a9c2970532))))))) (q (q (q (q (q (q (w 0x163c37a48378186 0x215e11d82268deb 0x1aca4f8c59b1895 0x200447f880d18d2) (w 0x1ace03887d30e9e 0x6b4129869f0339 0x174467388b90be6 0x27c407388090b9a)) (q (w 0x90c3928211016e 0x1c43ea86b3196e 0x20dc3d484250f22 0x30e07e80df0186) (w 0x18c434fc69f033d 0x1ace2c685f7029e 0x2aba34fc69f04a1 0x163c162483785ba))) (q (q (w 0x28562c78a14955f 0x11f255fc2c30d31 0x152c2be4b9d889e 0x543124c4b8492) (w 0xe42d34c698022 0x24009866298eb 0x9ec3a44c97801e 0xcfc4314cab84fa)) (q (w 0x4c32c4cad8756 0x2e02665c00f0012 0x31142654b818476 0x25c4424c458b1e) (w 0x2e42442c5330a6a 0x163c41b4cd18a96 0x31cc58348378946 0x1c7266acbc70492)))) (q (q (q (w 0x2be43e448a39146 0x163c268893705da 0x147c0ea86d699b7 0x33a62c78339068a) (w 0x1cd62c782dd0e69 0x3352675c36307dd 0x30c3c44cd58946 0x4fc4f684a099db)) (q (w 0x219c23b82f7067e 0x11441618be30986 0x13fc4db88651156 0x156c3df87b90e82) (w 0x4fe061876f00e2 0x4fc3e483430985 0x1efc03889b71156 0x1dba09fc0c30ede))) (q (q (w 0x13643d04cef80e2 0x33bc3b787c70d66 0x33b4121813f0f96 0x4fe06187c70f8a) (w 0xcfc678c3671255 0x130c1d182f705e2 0x22ac16183ad17c6 0x33ce46288d1136e)) (q (w 0x1d043e08cf580e2 0x1aca67bc76f0f72 0x14cc3d0853d0ada 0x23441d183631322) (w 0xb0c2da88c50d5a 0x33dc3e58cef075a 0x1f34676869b0f7e 0x1f143b787c7027e))))) (q (q (q (q (w 0x53c4f4413f8186 0x7840f987a10adb 0x32c42558b0693d3 0x1f2427084df12f6) (w 0xcd417683430992 0x1eec3e1858f17c6 0x90c3df83010586 0x33bc0618ced0ede)) (q (w 0x116c061813f0f8a 0x327401a8ad88957 0x1f2431184e10b52 0xcec19f83670992) (w 0xcd41d182ed0686 0x231445588d117c6 0x1f043e1858f136e 0xb0c3b787b90e82))) (q (q (w 0x1f143b783ad00e2 0x12ac3e6845b0f96 0x30c09f8ced0f7e 0x2b660f688568957) (w 0xd0c3e486f5160e 0x2dc426186d70672 0x1f143b789b71156 0x67c0a48cda8deb)) (q (w 0x1efa5b8c5f31156 0x4fc25580710dea 0x4fe061876f19da 0x1aa431184951509) (w 0x266c5f585a907ea 0x16d435683ad00d6 0x12541fb899a892b 0x17cc4434495875a)))) (q (q (q (w 0x339c07381ad0ba2 0x32dc38e8211016e 0x90c3dd876f049a 0xbfc0688c6e8957) (w 0x337c3a182b50822 0x247c137826d0422 0x1c421284ab0f42 0x90c3b787bb01fa)) (q (w 0x16643e48ced11fe 0x84606187bf027e 0xee429985e30855 0x8442ef85470782) (w 0x33b447f82430f86 0x1efc09f85990f92 0x84634d80c30f8e 0x311424f816119bd))) (q (q (w 0x163c611845b126e 0x84421284dd0486 0x16643e487bb0f86 0x4fc47f80c30f7e) (w 0x12dc57c413f99da 0x17dc45589db033e 0x1a543e4848d0246 0x1cd4587858d136e)) (q (w 0x163c22e85b5106e 0x8463e387bb0ede 0xe9424684d30d39 0x177c5e38a9d19aa) (w 0x8443dd87bf0f86 0x1dbc3df842500e2 0x4fc1218a3318a6 0x20da108c0c319da)))))) (q (q (q (q (q (w 0x16643e48cd508ba 0x30c3dd87bf0422 0xfe438e4211827e 0x163c24f8ce48773) (w 0xbf45318a74893f 0x127c5008ce50902 0x84421287bb0b1e 0x33b409f80fd0186)) (q (w 0x1d0c0688cb881fb 0x67c0a787a1123e 0x1094038858d0bee 0x163c22e8b0f0246) (w 0x1dbc3e388ff0f86 0x4fc51980c301fa 0xeb45ec421199da 0x13a467487bf093f))) (q (q (w 0xd0c24f44ab8f7e 0x1a763e487bf096f 0x89c0f684ab160d 0x1f3467682110d3a) (w 0x4f2108c0c301fa 0x2f62255c58f09d2 0x123425587c90686 0x2c1c2da86ad0ade)) (q (w 0x844255c22f0476 0x23fc67687bf075a 0x84606180fd0f9a 0xbe605f82f907ad) (w 0x12040d68b270d39 0x8ac0918b71033a 0x1c43df87cd0422 0x26dc676813f0ede)))) (q (q (q (w 0x30c47f858d0bee 0x1efc1d684ab01fa 0x30c3e688ff19da 0x5fc5de40c381fa) (w 0x4fe13287a881fb 0x6b43a4807117e1 0x3322108c29304e6 0x842255c0f300e2)) (q (w 0x91c061421184ee 0x1e8c3d58cf28d3b 0x1e7c08087b10f5e 0x6b4038819d17e2) (w 0x16342fb879d0526 0xeb43bd88628d53 0x99435480f30f3e 0x1e4406f80c30d3a))) (q (q (w 0x1aa62cc879a8d3b 0x1a7406182471201 0x1e2c67a879e8d3b 0x1e643cb87930e72) (w 0x92c48087910f3a 0x92e06f80c30d3a 0x1dea34ec0b701cd 0x7419a8339184e)) (q (w 0x122c5878aaf057a 0x66c0cf81ad0246 0x1e643c3814f00e2 0x16344db85f71156) (w 0x117406f80c30b1e 0x994061401d8496 0x2200ec01d033f 0x48c2428b0f08d6))))) (q (q (q (q (w 0x92e2c781ad033a 0x1e4237ac0711981 0x91c3cf401d803a 0x76061801d0b2a) (w 0x1e4239ac2471069 0xbcc55e401d803a 0x247e1d6885e906f 0x1ec439680710d39)) (q (w 0x14f448f879e926f 0x17dc108822f110a 0x846123869b0b1a 0x1e7c1d6877b17b1) (w 0x91c108877b81e6 0x240406180df003a 0x2e7a108c0c3048e 0x92a480c27704e6))) (q (q (w 0xa4c13b827300e2 0x247c13b8b968497 0x8bc12288850a7a 0x30c12380df0496) (w 0x74108858d0bee 0x240406182470ef6 0x22d453d401d8186 0x9cc5cb421187f2)) (q (w 0x22ea125c24704ee 0x1edc3998933016e 0x92a3bdc0df00e2 0x994061801d0b2a) (w 0x1d545ff401d8186 0x22161078a888497 0x30c45ac2730ea1 0x1f6c128401d803a)))) (q (q (q (w 0x18142f98c889177 0x2edc3a4814f1176 0xa4c0d6827704e6 0x2dc42d4605847e) (w 0x20bc373872d075a 0x216e41785950f62 0x1ace06f86b30ed9 0x216c35985950ef5)) (q (w 0x18140798071048e 0x30c11f827901be 0x3cc31046b3803a 0x22e40a7869e8c43) (w 0x1a7e2e885f30b9a 0x1c92359c19f0d65 0x1c434f80eb145e 0x8fc14980f30dbe))) (q (q (w 0x181607986048d3f 0x17c439288b913a5 0x1b7c034888704f2 0x53c34f81ad0c0a) (w 0x7440380c30f52 0x760cf86b301be 0x7426e89011889 0x744149419f8186)) (q (w 0x2f0a0e8c0c304e6 0x7440ed45f190f6 0x331a0e8c0c3033e 0x74406180df01e6) (w 0x67e3c8819f0d52 0x9140e8c2770ef1 0x32520cfc0c3033e 0x9940cf41db84c2)))))))) (q (q (q (q (q (q (q (w 0x2e0c5de419f8186 0x18165cf858f142a 0x2404622846d19b9 0x67c11f827704e6) (w 0x89a34fc0c3003a 0x2e7c23684cb04b2 0x163c130826319ba 0x67c11f801d0d3e)) (q (w 0x11445ac401d8186 0x4c5cf824a8187 0x3c004874c833f 0x2064665424b8026) (w 0x1a7e1398bb284c3 0x63c00e86a984ee 0xb0c41246b3884e 0x216e13b8bb28ef7))) (q (q (w 0x1bea125c7f50495 0x109c0c7801d0d66 0x22ee11e82068d67 0x1b22499c6e317b9) (w 0xe124e9c0e700ca 0x1d524cac0e7132a 0x1df42154a1595aa 0xf261c383c89467)) (q (w 0x5b627884dd02d9 0x29d6363827708b6 0x1baa542c3431061 0x83c0ff4abd868a) (w 0x2e0e1b6826096e3 0x3c09080091741 0x2f7624788689743 0xf22592cb250f4d)))) (q (q (q (w 0x27943568349069a 0x123c2da8bd91336 0x1c6c05c87a68793 0x2dc03285d297d7) (w 0x26e64dc8aea9847 0x2e1e1138b870455 0x1bbc613c0b71385 0x1cca622c6f904f2)) (q (w 0x9e412387b7184e 0x2dc5bc8c7e984f 0x1c40c7876d0ba6 0x311411f82790c42) (w 0x7840918c288ba7 0x17dc113822b126e 0x1db443c858d0b62 0x8fc13c818f139e))) (q (q (w 0x1db614086b3188a 0xfcc4678009122d 0xeb4255899b1306 0x8ac0f68937831e) (w 0x309c622823f044e 0x1bb2613c76d0ba6 0x18843db87331846 0x2852310c23f048e)) (q (w 0x89c255898304e6 0x311413c8621047e 0x8ac13989368957 0x12ac53a8c45047e) (w 0x1acc0c7876d184e 0x174c27e44ab8502 0xa04359818f0b22 0x325a255c76d0956))))) (q (q (q (q (w 0x99425545d38e52 0x22c17280328957 0x2f7432c4033810e 0x2fba043c6250cce) (w 0x9bc65542e5831e 0x1db627d889a8c43 0x2ff244dc4f31899 0xaa45b349378b36)) (q (w 0x140e2c985029307 0x290248ccb891231 0x40c2f34a158712 0x29061588b228bcf) (w 0x29a220bc0e9082d 0x4744614a6988ca 0x21d62ce88749187 0x260a591c423181d))) (q (q (w 0x165411049838566 0x28b62a68a2c8443 0x3082520c2a91481 0x7544614b679712) (w 0x2fbe1a284c29187 0xde41c582b5154d 0x2ad43f44aa7931e 0x60c5de4bfd852e)) (q (w 0x30860c784fc981f 0x1c92611c2bd05d5 0x309e05b87031126 0x4fa614c4090855) (w 0x1c0c4498725016e 0x21e42d8828101ce 0x1be209fc4ab00e2 0x16c44e986ef016e)))) (q (q (q (w 0x3e407b826510f2 0x39a09fc13f01e2 0x224e43c85b1184e 0x14ca4e9c0b71425) (w 0x1b0c1e34c278546 0xc1431343c78896 0x112435e8a948d87 0x111c1db8a968d7b)) (q (w 0x31362558bd6988b 0x134c2c4864d0a0d 0x31be53784468c9b 0xfcc6374c978812) (w 0x325c125836b051e 0x275c34a88f10c9a 0x2bfc13085d30b6a 0x9e40d68c4d0e92))) (q (q (w 0x9cc149826504ee 0x8fc42d464d827e 0x2372326c2730c9a 0x2cc05d824b0812) (w 0x174c5db814f13ba 0x99413c8a750e92 0x193413b8bd70242 0x4fc13984ab031e)) (q (w 0x247413b8cdc8c9b 0x9cc326885b8482 0x23761a384c28c9b 0x3c0098109161d) (w 0x2e7c53ac1210012 0x161c44c824a961f 0x14d405980bb08de 0x18c40a781e113ba)))))) (q (q (q (q (q (w 0x2f5c0908bb70ba6 0x9dc13c89010e92 0x4fc13984ab04ca 0x10242244c4d8c9a) (w 0xae461488ce98df 0x25fc2674c2988de 0x217429a85850b0e 0x2f5c6148bbd0eaa)) (q (w 0x12ac62682771202 0x4fc139864d0b22 0x164427d80de827f 0x19360f8810c899f) (w 0x240609684fb0965 0x37a4bfc3ad0f51 0x2e0c5eb4c4d963a 0x1b2460e86ee9707))) (q (q (w 0xc66028030983b 0x4fc602cc0101bd 0x32c627c84ca992f 0x2f1209fc13f01bd) (w 0x37c0e684f512e2 0x1ea44c686d4978b 0x10602085e6931b 0x69a2f3c7370dd1)) (q (w 0x2cc5b74cb782be 0x331e05b82529983 0xc9a664c0b707b9 0x1c42f8405980b2) (w 0x33562288abe9997 0x2e0a59fcb3f0349 0x2e0e13b8b5f04e6 0x8d41a686011985)))) (q (q (q (w 0x150441e84790276 0x123c5ee8863085a 0x2f5c2288ce10d5e 0x2edc1308b9717be) (w 0x21e445385d315fe 0x9cc462895910a2 0x2f5a11ac2770502 0x16a2300cb97075a)) (q (w 0xd3c0738cc300c6 0x1ccc37683ab016e 0x1d9c3f6881f0f6e 0x8d41398600869f) (w 0x8d613b8b8301d6 0x9dc11a80f70d3d 0xa441398b02846b 0x4fc27c8ca71006))) (q (q (w 0x2e0c079823504ee 0x16c41d6834e8d3f 0x14221a7c879114e 0x243c46f8c6d0696) (w 0xea4031839f0b3e 0x1b7c4258893075e 0x203440087d30e9e 0x25641a787a9100a)) (q (w 0xd2e4db85af118a 0xd3e41983ad1011 0x3cc075869f0696 0x13e413282811706) (w 0x1aa2075c13f046a 0x3ae075823581ee 0x2794161853d0d2d 0x191c34d87110e12))))) (q (q (q (q (w 0x19c449434b90f2 0x3cc4c68ca70dbe 0x21e445382810696 0x31ec079870c8697) (w 0xd2e1a5880910c6 0x180234bc97f0f6d 0x1a6c623834b04ee 0x3e460e86f88697)) (q (w 0x2c741a580f101ee 0x3ae09f826501d6 0x8bc14981cb194d 0x9845ef8b9717ba) (w 0x9cc09f827717ae 0x9dc139860101d6 0x10245ad824a8697 0x9e422485d307e6))) (q (q (w 0x16d432888f70672 0x123c3a48aff10f2 0x2f741178cb48d3f 0x30a4004800f0026) (w 0x9cc5cf81210d3e 0x6b4438469f84ee 0x2ecc19c823f0526 0xd2c34f83a50896)) (q (w 0x9845cb8bdf091e 0x994075827304ee 0xd2e03386ec81d7 0x3aa34fc12316ed) (w 0x2dac09f40eb992e 0x1cc30840eb81d6 0x184648b8978827f 0x8a231dc9170c75)))) (q (q (q (w 0x161c1f6483d845e 0x1a6c02889c717fe 0xe4a449c16b04be 0x7cc449439384da) (w 0x23de1d6836c9127 0x37a449c00d1125 0x6d4446491793e2 0x27407480a6911b)) (q (w 0x27961768be2931b 0x2fd25adc3f307da 0x97a0b4c4f902d2 0x1ef25c1c16703e2) (w 0xfaa1dcc99b0772 0x1d643de4bdd8826 0xd3c4cd4bf58f8e 0x32b43114c1d884e))) (q (q (w 0x9b41304c6d8b52 0x9ec1304c9784d2 0x329e4cd887704fa 0x329c1f5836313fd) (w 0x21e4323899b07e6 0x23dc4128427069e 0x34443b8c1c994f 0x307665388f70192)) (q (w 0x8c411981751259 0x1ecc6038c0d13ba 0x3ac3e48035183a 0x23dc40b87e50ebe) (w 0x266a60ecca70166 0x336e06280cf10ee 0x39c08acc750229 0x16c4118823302ea))))))) (q (q (q (q (q (q (w 0x21e46038c0d13ba 0x19641a78cdb0f66 0x3ac3e48427183a 0x23dc40b87e50ebe) (w 0x20ca47bcca70166 0x20841c94c1d93e2 0x2672653c8f718eb 0x21e431a8cad1342)) (q (w 0x16d432d89cb07ea 0x20a440f87670ffe 0xfb266dc8f71066 0x336c4e583f30222) (w 0x16d443c865b0c6a 0x336e47b88331052 0x2a0a66fc4130e65 0x13e409f4a8383ea))) (q (q (w 0x6ec0df860e827f 0x303432586028c1f 0x3ac3e687b719cb 0x336c05988f7194e) (w 0x1ffc1fc8c90994f 0x2cc06280cf0e66 0x336c47b8ca70cce 0x30343078602994f)) (q (w 0x20cc65387b7180e 0x2cc07588f70f9a 0x1ca41c9460f99b6 0x14ba47bcc7707f2) (w 0x16a4082c105020e 0xdac55a82c10c46 0x23de13788f6994f 0x23de47b87f50725)))) (q (q (q (w 0x31da66dc0730f01 0x267a5eac42717aa 0x9bc5ea8ce783e2 0x23de30785fb11ee) (w 0x97c26882a10219 0x23da5c1cb8302ce 0x220a47bc60f1802 0x1d8c6364495892a)) (q (w 0x24a443c8647194e 0x266c1fb83f5118a 0x1d5c6364bd5806a 0xfdc5fe8ce117aa) (w 0x266c323885107ea 0xeb401a8879118a 0x31c61198c7097ab 0xb0c674c2f317c1))) (q (q (w 0x27a43e34ced8f62 0x1d6c3f0849493d3 0x2ffc0f08ced0ada 0x16c434d8525001a) (w 0x18d4462885119c2 0x125606f83ad10f2 0x12543ab87dd18d9 0x23144288ce1006a)) (q (w 0xeb44cd83f707ea 0x21341188774892b 0x2f522b6c61d0932 0x183c60088f7092a) (w 0x2d0c13e800e892b 0x109c4cd83f3164a 0x183c21386970f5a 0x2f5662d80de964b))))) (q (q (q (q (w 0x2c9647b8495164a 0xce449d89b1112d 0x266c5ec885107e6 0x2c745924851918a) (w 0xb2c0f24495892a 0xdac55a852f1486 0x231449488790c8e 0x10c41fa83f703cb)) (q (w 0x1eac2da865b085a 0x1ebc3d884510f46 0x2f543da84270d2e 0x24e429d49b191ee) (w 0x318434d873f03ea 0x12544d880df10f2 0x6045e7449591ee 0xeb4428416d82da))) (q (q (w 0x79224ac4950c1e 0x1e0437541e588a2 0xc1618e83049273 0x125624a8c010c1d) (w 0x251c1be8cad0ad9 0x53c22884bb09a6 0x1fe434083f30622 0x21444eb899b10c6)) (q (w 0x1fd43a587f30f9e 0xeb43fe87a70fee 0x251e65982228adb 0x1fe4380823b16e2) (w 0x1fdc58c88510496 0x15b406f83ad0ffa 0x26c630780eb0f7a 0x4c0f5823b128d)))) (q (q (q (w 0x2c6442887f90e02 0xeb43fe87f70fea 0x2b0e2708ac2928f 0x15b406f89471361) (w 0x125407587bd0c1e 0x6bc0f3456d91ee 0x213431882310466 0x1fcc42887f90932)) (q (w 0x30141d685250f4e 0x3ac30781e78f7a 0x125647b84950ada 0x89a2b6c5891811) (w 0xfcc63b4851812e 0x17ec449899e91ef 0x8bc66c489383e6 0xe8c58989478932))) (q (q (w 0xd8c07588790c8e 0x20f424c49b187d6 0x26c2086c109021a 0x300447b8495075a) (w 0xdac61544958c1e 0x1cc4653872a91ef 0x26c61fa83f917fa 0x1d2c39183ff18d9)) (q (w 0x21e432389b10f9e 0x218c18888c51252 0x1ab467089b19336 0x32601a80c90b6a) (w 0x24a41fa82f9194d 0xdac65186470ca2 0x189443c88c51336 0x1d3432b861f0c16)))))) (q (q (q (q (q (w 0x125405980c90d26 0x1324150810a8193 0x13c426e8bcf0c12 0x116c24a860f0192) (w 0x1cac0f2872c8193 0xc441fa83f90e62 0x1ff464f87f883cb 0x48c00081e50fee)) (q (w 0x126411782231362 0x266c43186ad19c2 0x3ac1dc824d0b6a 0x116c12e8bce8003) (w 0x32404980c50002 0x61d684950c1e 0x266c1f988cd0219 0x33c0688743075a))) (q (q (w 0x624a80eb0002 0x2942062c4f512dd 0x335c39f40c9863a 0xa6c646410d8d26) (w 0x1e8406187ca83cb 0x2b4a061c7c70f8a 0x85413f43b99802 0xee4049896e9363)) (q (w 0x183c6008001092a 0x217404a83768003 0x424a81f31322 0x251c4f443b98d36) (w 0x37c0f3869b17fe 0x14f4435891e83cf 0x79c04980950a72 0x183c0758c010d36)))) (q (q (q (w 0x79e1dc8001092a 0x21dcc0931719 0xf7c13f45398c22 0x13c06583e7018a) (w 0x2cc4cd83f3021a 0x12540f38c47075a 0x1a6c00080eb0c1e 0xee429c80df0b22)) (q (w 0x300424a80010d36 0x17ec30740018c1e 0x11444fc40018002 0x22c0168bcc809f) (w 0x1540398045081e 0x1160e7801119b6 0x32b417783a711bd 0x1d9c2cf8be313de))) (q (q (w 0x20d401a881f0fda 0x1ffc41488790c6a 0x1eda062c0010cce 0x3143c2410d98ba) (w 0x279436040c58002 0x1e1443c86350cce 0xd9c29641e79052 0xc2c311820b03c6)) (q (w 0x31fc65685a9046e 0x207c3f6876717c6 0x1c446289290c6a 0x79c569423790f2) (w 0x1cca062c0c50002 0x5ac417826f0dea 0x23bc12a416b8cce 0x22e42fd87b70182))))) (q (q (q (q (w 0x5ac3db8c5d0b9a 0x43c2860f0ffe 0x2e74268416b818a 0x64416184f10606) (w 0x6bc61c814911de 0x16cc606884d0282 0x207c462858d12b2 0x224c3db85250f0a)) (q (w 0x20a430780c502d6 0x433380eb0f9a 0x18ec062c60f1802 0x21e42d8810d02d7) (w 0x43600087850ffe 0x2f40a081af046d 0x1c40738c0d109a 0x21e42d8816b0f6e))) (q (q (w 0x20a43c280eb0f9a 0x2f8a0b5c001106a 0x20a443c81e78c6a 0x4341ba83f105da) (w 0x314000878502d6 0xa1c3258252818b 0x312086c6130c0e 0x97a062c60f1802)) (q (w 0xbc175416582ca 0x5ae0918b64805f 0x146a11bc2b51555 0x269a175c46b08da) (w 0x17a1b3c2b506de 0x70451d4187830e 0x20643f382ba8773 0x103e4ad836687bf)))) (q (q (q (w 0xa9415180151595 0x2bc10b80a2892b 0x137452845398152 0x18465bd851e8c0f) (w 0x43231dc0c107a5 0x2ec55b46c18ca2 0x1e160ea824a8deb 0x112a190c3210ed1)) (q (w 0xd0c3fd476986b2 0x224e62e87f090d7 0x1ef2260c3590981 0x1f2248fc7ff0b2e) (w 0xc5247dc8fb17e6 0x226a4a3c255035a 0x73c53c489b839e 0x13c453c49e58b1e))) (q (q (w 0x8c42d249e989ba 0x16642ce87c89477 0x27060a789c09557 0x2ade5eb8595172d) (w 0x12aa3b4c0f90ed1 0x141440c4ad38b2a 0x1c6c35286d48a0b 0x4bc3bf46a58f62)) (q (w 0x1dfe459819a825f 0x1f1a459c1b51911 0x3252592c71d08fe 0x74c4b04b7b84da) (w 0x15e42aa8afe971b 0x290457484a90312 0x2bfa5cec81d0776 0xaec2a9857d042a))))))))) (q (q (q (q (q (q (q (q (w 0x1fac40e84e709d2 0x61410e8afe979b 0x231c5e6851f0b16 0x231c5c6881d0fd6) (w 0x2e363f5881d173a 0x2e762a98bcd0b15 0x1a45e6c1a701bd 0x27442c54bd580c2)) (q (w 0xed41ab88c70aa6 0x2e343f5881d12ee 0x1ad41ab8c3093a3 0x25b2560c58f1582) (w 0x12a438b496d8176 0x2b04463843f0e2f 0x10fe40e87eb13a2 0x14445aa818515fd))) (q (q (w 0x30442914ac193a2 0x2e725a8c97716a2 0x25825c6c2b1076a 0x2e345a78b5115ba) (w 0x27442c7843f1582 0x309a21fc81d0fd6 0x139c15d89d1854a 0x2b0646786c50a8e)) (q (w 0x2e36152846912ed 0x2b025cec3bb1581 0x67a5f9c547114a 0x12a40c485790a96) (w 0x29065f68a4115d2 0x19be161866f066d 0x24c25cecb9d17e5 0x1b142748bfd842a)))) (q (q (q (w 0xed42a4857d0572 0x48c6354b9d973a 0x130c23d806100e2 0xb0c19c88ab10ca) (w 0x2e765ce843e9813 0xba31fc9590c7d 0x2584520402f858e 0x11a45968b8d118e)) (q (w 0x105420c84090856 0x1c6a163c54713a2 0x29063d387b108fe 0xb1e21f82c71739) (w 0x130a5c6c8cb12a1 0x14545284b9d80c2 0x22dc1474c1186a2 0x116c60848b784aa))) (q (q (w 0x304628f8b450a3a 0x2372324cafd0c91 0x2b3406f48dd80ce 0x309e5f38287045e) (w 0x2dc424c8490511 0x316e5b3844a9857 0x1a5421783170a0d 0x16218bc3490cb6)) (q (w 0xfdc217405989d6 0x13d44e443498676 0x3360668ba69393 0x26ca5d3cabd1015) (w 0x13a452b49b389e6 0x31862a989fa94af 0x31ae4f081891365 0x2bfa636c4e11689))))) (q (q (q (q (w 0x2df2122c293048a 0x2940474b7d801a 0x17602e80a581c6 0x113263bc5970931) (w 0x1cd263fc0f51376 0x1cc64347358b2a 0x327e00087cc991b 0x234e26188d312a9)) (q (w 0x1efa653c12d0915 0x20e43e446b38d66 0x32ce0678424995b 0x3046211858f1821) (w 0x8544a188410af9 0x302c0d24cd9843a 0x15f412186fa9817 0x1eec3e1858b1082))) (q (q (w 0x130a676c78911fe 0x114423c86730c6a 0x9ac0918bd50f8e 0x2d5c3e5822b0dae) (w 0x33b42a985470ae6 0x14743e2848d0f12 0x163c0c0818518e6 0x1eec19c87bf1556)) (q (w 0xf0a135c8ff0f86 0x9ac5834bd5803a 0x1eec3e188ff19b2 0x250c46c842484d7) (w 0x9ac5748a57160e 0x1f0c3dd87bf1556 0x89a135c8ff0b1e 0x16743c8820f042a)))) (q (q (q (w 0x20242c78a5717ae 0x33b6135859d0b36 0xb0c39289d31179 0x128c402827d04da) (w 0xce42cd880911fe 0x9ac2ce86df19da 0x166c404858f027a 0x25aa09ec26b0b3a)) (q (w 0x23fa1adc35b06aa 0x16743ea880319b2 0x4f24e9cced04d6 0x1f54401855316ae) (w 0x33b45eb859b1012 0x9ac2ce89d311fe 0x6142b68424827b 0x274c5eb813d0b16))) (q (q (w 0x166c40187d51012 0x4f62c7826b0b3a 0x1f544bd8c8b17ad 0x274e10a857c84d7) (w 0x13a4273826b0e05 0x4f4236859b1012 0x1bea135c7bf11fe 0x2fa410a857d12f6)) (q (w 0x1eec273846d11fe 0x9ac2ce813d1556 0x2aac2ce84e9160e 0x2ad209ec13d04d6) (w 0x2e4451426b8c8e 0xdac1eb48a38182 0x139c4dd86fa99b3 0x1eec3e1858f0a3e)))))) (q (q (q (q (q (w 0x2c1a676c13d0872 0x33b428b894314ae 0x4f421c84330b1e 0x33ce1df86fa99db) (w 0x33b609e8ced11f6 0x2c1a4e9c55513a5 0x23ec67689d3031a 0x6140c5808e99eb)) (q (w 0x2c4c1ee86d70317 0x1c7425382e90172 0x10744638437086a 0x108c3de87bb0f86) (w 0x274c58387c9027a 0xf5a67bcced11f6 0x2d2e3de8bf51696 0x16cc48187db0f11))) (q (q (w 0x1e841b58b4b0ca6 0x9b445185730f96 0x2c1c67b858b0d8a 0x163c47d8cf513a6) (w 0x33b409e84230f7a 0x17344788b4a8ca7 0x15343e5873706d6 0x295c1ae89770dae)) (q (w 0x162c4a188a3160e 0x1ef43dd87c30b1e 0x29423edc13d0846 0x1cdc59285cf0c7e) (w 0x1c7405c858f00ce 0x18fe09e84230f7a 0x2c9443e89fd144d 0x1ef438e80b90b1e)))) (q (q (q (w 0x37c09e80710846 0x6b431f86d713ca 0x129453c87c51626 0xfcc20e88c70832) (w 0x1f0c09e858f0fb6 0x18fe329848d0f76 0x10ac43284050f95 0x1f14589869b0c9e)) (q (w 0x160c38e84a5137e 0xfcc20e8415118e 0x108c3de87bb0f86 0x13743e3848d027a) (w 0x1bea202c6530c7e 0x289c03386d718fe 0x1e2243ec7bb0f86 0x1e844a0876f159a))) (q (q (w 0x21f4589821504d2 0x1f1c17984e709a6 0x4f421187bd09ba 0x13a458384050a2a) (w 0x1ef445186530c7e 0x1e22202c13d0846 0x1f6a31fc6fb0486 0x4f42c7851b086a)) (q (w 0x8545834653880a 0x18fc47d865309d2 0x2c1c10782270fb7 0x12e2329c65309d2) (w 0x194c3c446858d0a 0x23ec679857e8ca7 0x101409e87db0ca6 0x10142cd8260880b))))) (q (q (q (q (w 0x37c28b8b028ca7 0x258417989410af2 0x134c2c78121176e 0x1d2412580c1172e) (w 0x108c49d85dd0b16 0x10142cb8653119e 0x15cc66e4517827a 0x4844bb851b0ef2)) (q (w 0x1074467858f0aa6 0x145c5cb858504fa 0x165c137827d0ca6 0x9ec09e841d080a) (w 0xf5c0a989b48a2f 0xff445c88f104aa 0x289c4ca85cd057e 0xbcc05c80670e6e))) (q (q (w 0xd7463f871087fb 0x9a43db83fd0dda 0x20844a184e71936 0x15ce40f87670fde) (w 0x146c4a680b10e21 0x2c610a85890436 0x2c228dc451105d 0x15cc4638437086a)) (q (w 0x1ffc3f788210b1e 0x67c42240b18846 0x163c463843514ae 0x295c5cb45738846) (w 0x113c53888348ca7 0x162c29e8a510a9a 0xd4421187ff0ae6 0x1fbc2c7865312ee)))) (q (q (q (w 0xbcc417454d9042 0x544455854d0666 0x19c39b85cd0ba2 0x194c19c835d0dda) (w 0x153621187ff0b1e 0x2c42a6818d172d 0x108c39987ff0172 0x1b92058c59b0b2e)) (q (w 0x1e040d586d3025a 0x12e425e84510292 0xdac1eb864f127e 0x1cdc17980610b1e) (w 0x28ac073807101be 0x274a2a6c36b05e6 0x1f44125857392c2 0x15cc5db464f8846))) (q (q (w 0x1374327854d0fc6 0x11b4269818d09ce 0x101428b80b1058e 0x325413f454d827a) (w 0x194e46789430ae7 0x10cc5f689d30ae5 0x5a2b9c4230ca6 0x1f443d287e307fa)) (q (w 0x4400a87450fb2 0x162c2a982bb0016 0xd741a883571822 0x295c1368185086a) (w 0x108c2c78573023a 0x145c05882c70a4a 0x193a1fec13d080a 0x634273854d0172))))))) (q (q (q (q (q (q (w 0x145c05883fd08da 0x1caa1fec13d080a 0x8541d28b91144a 0x16142e9872d13a6) (w 0x1536269818d09ba 0x1cac3658bc11589 0x31cc19c835d0e36 0x15342b98a5704da)) (q (w 0x108c2c783fd0e46 0x101428b80b1058e 0x274c13040b1827a 0x15361df870c87fb) (w 0x2ba1fec18d07fa 0x1ba407a802d0486 0x15ce39b870d0f36 0xbb417989251055))) (q (q (w 0xd4c226464f87ae 0x1ba446383df01ea 0x206439b85730e1a 0x132441543538fce) (w 0x14a417682f3089e 0x15ce478815107ae 0x15cc2e6854d06a5 0x154c2a3883106d6)) (q (w 0x1ec509454d8a7a 0xb0c37480db0506 0x20940c585c50c1a 0xba411785cd0b96) (w 0x15f41a98261094e 0x10d446389d30af2 0xfcc20a8433086e 0x1f9c1fe854d0b16)))) (q (q (q (w 0x1cbc47d87fb1032 0x163c28b80b1195e 0x10142cd813d0846 0x2c645484da80f7) (w 0x164209ec19d01bd 0x2456743fd80f6 0x145e59c8405801e 0x15360e48ad11391)) (q (w 0x15ce583859d17ad 0x2aac404859b0f7d 0x1e442ce87888ca7 0x47c08e85728e47) (w 0x1f542ce87ba8e8b 0x1f6613685728f03 0x1f6e3db85970f41 0x21f63e585971069))) (q (q (w 0x1c941b580bb116d 0x1f12454c59d1016 0x1f2a45bc8050b3a 0x2ef2481c8310b36) (w 0x25362be8941842a 0x1c724f2c2491779 0x1f1a37ac8a90dea 0x202a454c8070b3a)) (q (w 0x12ec06184510b3a 0x22f4454814f116e 0x250c52b85728187 0x9842cd8b0693fb) (w 0x2fa41248580958b 0x202c2ce87ca8b03 0x20bc2cb87c6959f 0x2e5c2cb8b0695a3))))) (q (q (q (q (w 0x199c2cb87429673 0x2e462cb86fa9697 0x1ec3634be98e22 0x1c8c11e85729823) (w 0x1f0c3dd82ba9937 0x1c72676c3df0b36 0x1c72679c7330b2e 0x1fea67ac72f0b36)) (q (w 0x1bea67bc7bd0b36 0x191267cc70d0b36 0x28944aa84d3149e 0x136a527c4510586) (w 0x5340584cfb8d16 0x16743e040b182a6 0x167438e4cfd9002 0x40414d89ec99ff))) (q (q (w 0x6641d184c500de 0x17dc4688959110e 0x53c06186890d06 0x194c27f88ff0ab6) (w 0x2b3c228824d19fa 0x1be45b82c31152 0x289456785471465 0x30e47f83a5117e)) (q (w 0x6662a385831559 0x23fc473820d0ae5 0x23fc64d857a8d07 0x1ec27481990d13) (w 0x27b632984f111fe 0x151c519c1850d11 0x6b465488bd00de 0xb9c06189ed0a46)))) (q (q (q (w 0xe9415782b10592 0x13cc45b8b2d11fe 0x13d406f84f11152 0x1a22037c65307fa) (w 0x23642c58b150a16 0x30c3c087450ca6 0x22a427988b7165a 0x1c8a285c65309e2)) (q (w 0x2b3c35081e1044e 0x142c29e85470aea 0x13cc45b88ff117a 0x13d406f84f11152) (w 0x32a4037865307fa 0xbcc64786f480df 0x104445e88bf029e 0x32a415d83f30842))) (q (q (w 0x148c2b882e70b16 0x2cb43c0874511fe 0x13d406f84f11152 0x1bc26989890ca6) (w 0x1444519406f87fa 0x2e1c391450b8ca6 0x32f42ce86de8a23 0x1f64288468980d2)) (q (w 0x23fc2aa85470aea 0x13cc27a806f0a16 0xff2037c3fd0ca6 0xff603786530a26) (w 0x22dc56788d3117d 0x23fc5a286c506b6 0xce43c087450ca6 0x144652988b68a17)))))) (q (q (q (q (q (w 0x1a0425c844f0186 0x22fc17983330c5e 0xd5454388a90672 0x23fc285850d09a6) (w 0x1d143c0884107fa 0x269c0378653074a 0x2d5c1aa8389150e 0x1bc420865300f6)) (q (w 0x1a9a061c7450f02 0x14f4228852915fa 0x162c45483630166 0x1ec30b83e714ba) (w 0xd7c1918ac90e8a 0x194c5908ac1159e 0x1a1c25f450b91fe 0x1144179814f0666))) (q (q (w 0x194c45e816d1152 0x29ac12f4513831e 0x12fc295814903c2 0x18bc439868102a2) (w 0x114417983330c6e 0x14f42b88b271152 0x142c45f85130b16 0x2b3c5a288b708b6)) (q (w 0x2c841af8ac10646 0x194c47f83fd0186 0x1d143c088410672 0x1442061c06f05c2) (w 0xe94269850d144a 0x2a1c4d388bf1152 0x2b3c03d884106aa 0x2d5c1c483910a66)))) (q (q (q (w 0x1d14329806f0f02 0x1bc5ab898911fe 0xff632987810e8a 0x2a1c1fe8c110d35) (w 0x30c344835586aa 0x1d143c0806f0ca6 0x1d143c083548187 0x15ca1aac65300de)) (q (w 0x23fc28c81c916aa 0x2b7428e43fd8ca6 0xd541af832307fa 0xb8406180df09ea) (w 0x1d143c0806f1082 0x2b42037c8ff0ca6 0x30e03787e312c2 0x2582170c43f10f9))) (q (q (w 0x1f142cb88290fbe 0x545a5435580de 0x30021afc00b0022 0xb741aa43fd80f6) (w 0x1ad42698515144a 0x1bc1a88a870186 0x269c48f8a6f074a 0xab41da8a8708ba)) (q (w 0xd4421e807b0572 0x2a5a16ec06f05c2 0x10fe03d835f1042 0x144625184f30905) (w 0xd5446988cd0fa1 0x5400b80690a22 0xe944bb800b0022 0xff406f835d0672))))) (q (q (q (q (w 0x23f42cb843f06a2 0x110c03d84ff06ae 0xb721fec06f087a 0x233c17083fd0712) (w 0x164216ec06f087a 0x1494163835f0d6a 0x1ec21e88cf05ba 0x2cb42c842dd80de)) (q (w 0x2ce21fec07b0efa 0x1f6c53784e904d2 0x190447883d70182 0xb841b580c305e6) (w 0x2a1c4d3891f07fa 0xad41c482b9055a 0x1bc1da807b071e 0x25543638354887b))) (q (q (w 0xff417083a5087a 0xab454389a7123e 0xed403d838f0712 0xae615a82b900de) (w 0x2ab21c7c17904a9 0xfcc1e843fd8812 0x190426988f114de 0xbcc4aa8a2506d6)) (q (w 0x1ec1aa83fd123e 0xd56568806f074a 0x10f608f811d1671 0x28a221fc4190cfd) (w 0x2a1c1aa845d09e6 0xae41af843d087e 0x27e21aac06f05c2 0x24fc06f847d032e)))) (q (q (q (w 0x114432284f510ca 0x255435f8a4f0586 0x14443e88c6905e6 0xe944b080c30016) (w 0x1bc1aa82e105ba 0xf4447989548187 0xfcc179836b1022 0x233c40a87f513c2)) (q (w 0x1ec1fe80c308da 0xb8415c82dd074a 0x2eca061c06f06aa 0x2d440c28943077e) (w 0xadc15585dd0ae2 0x1bc20c82b906aa 0x24ea061c0c309ce 0x22042358571118e))) (q (q (w 0x30c26e889709e2 0x1bc1aa83bb05ba 0xb1c23884b08187 0xb9c03780c30a4a) (w 0x20a42cb87c4832f 0x13cc52b8b388557 0xb1c16e81970556 0x30c4a1806f0a4a)) (q (w 0x148c0c28b38832f 0xb1c16e8943032e 0x65e03780c30a4a 0xd7c21e89bb0e21) (w 0x1bc0618525058e 0x26ec5c8819709ce 0xd7c21e819709ce 0x1bc0618525058e)))))))) (q (q (q (q (q (q (w 0x231c1de8be8832f 0xb1c1af843d032e 0x30e03780c30a4a 0x65e3e2859b1049) (w 0x33e215cca070745 0x1bc06188fb077e 0x1074077844680df 0x1f1c27b89248187)) (q (w 0xc6c0768cf5106e 0x33b45838445088e 0x234c0cb8c53118e 0x194c03d834700ce) (w 0x322c3e487bb0f86 0x15f42a985df1206 0x1e2403786fb0486 0x130446342dd91f6))) (q (q (w 0x1bec16e86d7182e 0x1f0c329806f00f6 0x130467c42dd8f76 0x194c3dd87c3118e) (w 0x33e2173c07b00de 0x194c03d82e7182e 0x2b12173c7bb0f86 0xbb427b89251916)) (q (w 0x3ec52687c71626 0x35c05c883707ba 0xb9c36b87c911f6 0x194c03d806f088e) (w 0x33d40768cf886ab 0x1bc03d844706aa 0xe6c27643558ca6 0x33d405c83dd14f6)))) (q (q (q (w 0x19c1aa83f3083a 0x194c16e82e70dae 0x18fc5d442dd8f92 0x111418d88fb19da) (w 0x194c55582dd112a 0x177c54a806f00f6 0x1e2460b824316c6 0x1eec3e188fb0df6)) (q (w 0xb7444a844519ee 0x1bc03d86531556 0x1b3c228813485bb 0x193c562413586d6) (w 0xafc0cb82f509ee 0xccc179882b0586 0x17342e888f11156 0x32bc0338a7b1426))) (q (q (w 0x3b464586e919ea 0x1d7c3f388fb182e 0xb742cd8819102e 0x1bc22384450672) (w 0x33e467b865300f6 0x9a41368ac4857f 0xa0c53384c285cf 0x37c448819700d2)) (q (w 0xc6c5568b1d139e 0x2b1458a8547152a 0xce447d822f042a 0x206459b86e9057e) (w 0x194c037807b088a 0x1a616e859b0fce 0x177c5d489c506c1 0x2cdc15f88fb00d2))))) (q (q (q (q (w 0x1bc03d84451032 0xb742cd87e70ca6 0x15f417389b080d3 0x1a44d68553162a) (w 0x194c47d806f00f6 0x17344788a9e80d3 0x23ec0378caf06a6 0x10541f988170ebe)) (q (w 0x20643f388c70592 0x102467b82dd0b36 0x1a63298069083a 0x15e20cbc8af1861) (w 0x1a24285428380de 0x148c28e84f501be 0x31cc0c2845b116e 0x23e415784111546))) (q (q (w 0x177a15fc8ff00de 0xb7647f806f0d06 0xbcc22889691291 0xc6c18e89fc85cf) (w 0xc7627884c90c0e 0xbcc228868507a1 0x2c3f187d118d2 0x11141f988c70812)) (q (w 0x134c23684a90a2a 0x13c4440435389ba 0x11bc4bb43558fc6 0xdec1cc436193c2) (w 0x219433c84c486f7 0xa6417886a30bb6 0x14a4231856505aa 0xb0c33682b91292)))) (q (q (q (w 0x6e42d542b988a2 0x231c22088448737 0x165c36b43dd8812 0x2cc50844438dda) (w 0x13161f38ab905da 0xb0c276c9d90555 0xd7422180b31426 0x143449d836f08ba)) (q (w 0x13141c6858b0a2a 0x11044bb833906ae 0x23fc21e835f032e 0x144e034807b00de) (w 0x5442f4845109d9 0xbb4199862f0d02 0x143428a851307da 0x162c170845d15a2))) (q (q (w 0x13141c6836f1276 0x65c22083570672 0x1a44bb807b00de 0x13b647f843d06be) (w 0x29ec5f480ed19e5 0x29c4170451391fe 0x181c50e853d089e 0x2b4427984dd1276)) (q (w 0xccc26182f30556 0x17342e881511156 0x25dc276891f0a26 0x65c19c83510882) (w 0x1a447f843d06be 0xaaa170c07b00de 0x29fc246844f0c86 0x13c41ee849d0c0e)))))) (q (q (q (q (w 0x256420c841509ba 0x102448f85130b9e 0xd7c0cb82e1088a 0x1bc03488ff087a) (w 0x165c39942ab80f6 0xaac5688b25137e 0x247c28985cd11e2 0x11141f98409083a)) (q (w 0x10f41af819705c2 0x1ec037806911fe 0x11142c4851e8557 0x110c27a835d039e) (w 0xaac038806701be 0x1a4037807b11fe 0xb8624189d88557 0x1a403d80711809))) (q (q (w 0x10f6563852286bf 0x104420687170575 0x1a415587810e8a 0x2ab2206c40900de) (w 0xabc1588bf30bf6 0x1bc155840d00f6 0xafc15d444380d2 0x15e42b9855309d2)) (q (w 0x233c03d88cd14c6 0x1a403782ab081a 0x116c1ad850a857f 0xafc2518515116e) (w 0x1a422184c50bc6 0x1ec466835f0556 0x1c8c19c840d119e 0x225c2738198898b)))) (q (q (q (w 0x27ec63084a313c2 0xbb40598a268333 0x13b646683e71572 0xfb2285c4dd1879) (w 0x11dc1768675197e 0x142c45484510cde 0x13b42f18acf08b6 0x1c8c22182bf091a)) (q (w 0x13140cc88b70586 0xd7c155806900de 0x1034467807b119a 0x11143688b4e8333) (w 0x103446688cf0332 0xaac034806f00f6 0x9f413d85728333 0x299441f80b0857f))) (q (q (w 0x1a044ac84b9097e 0x173c3a9899508a2 0x2f0c0608acf0b9a 0x1a6c45e82f305ba) (w 0x46c5a182691152 0x66445f835f09fe 0x128c45b848d057e 0x19ba16ec2ab00d2)) (q (w 0xc7445482f308a2 0x13a43628acf08b6 0x128c45b82dd0ae6 0xd7c1558069091a) (w 0x244a16ec199117e 0xc7645f80b919fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,614087780911355058662230925409),(1,218257487577098),(4,125356406571143),(7,125356406571147),(9,125356406571155),(11,657604719695413264),(14,123160269013145),(18,747675612596985927),(23,574473699432974587806878924934),(24,8892402597006006100102),(25,53198639705774138227523718),(32,247610677356250354299502420008),(34,40047618304680856867353801497666265227),(35,589325654546643882297691291803),(39,13355960682153648021546),(41,5760867891106229318638368031113226),(44,72845898136035275971076235),(46,36558171682014199202284711022618157201),(52,16107700353),(55,14564196481),(61,14966849665),(67,5030631862443092946351995080081464),(76,801725406000603219),(82,36558171682005433899783182154179158156),(88,277331515976455221855782264866),(97,1013431976445845649),(98,614087780911355069657749913697),(100,71939794188743398882230475),(102,8412701688746569187485),(105,102265051635847),(110,1026923531727200428),(111,1425454),(117,1117014766332076160),(126,125356406612139),(127,80273610948643),(130,203417369329699),(132,873790146729820294),(133,873792345753075846),(134,15791237156200291721242),(135,124804368777350),(136,1504313883556110433),(138,247607957051759262052789796879),(139,873793445264703622),(140,873797843311214726),(144,13087703212),(146,255045873673483133110347685898),(147,161631296618535),(148,161635054714919),(151,8781690607368437637255),(153,71939609680754869359984774),(154,4280162597888548626512),(155,126456052375686),(158,1360182748199043086),(159,1058442681200550027),(165,32342455320772238196957224),(168,3416435),(170,2435231451799768883210),(171,10994736874783114616842),(172,10994736881380184383498),(174,601696894284350887331099623488),(177,71939757254709658328088714),(178,842270998598467723),(180,1058470171944280203),(181,1071953480082612263),(182,1085496717980680366),(183,1053937981860438154),(184,1053944578930204810),(185,1053944579064422538),(189,3166841946426044148032764345832170247262806042),(195,918831641232777354),(197,936843840987472008),(203,72846193360510995777732768),(204,14698414209),(207,1094500068407804076),(219,864786795631353905),(225,2271877479334687806636249575604240),(232,12953501876),(233,75264524673631866286899405),(236,4722875449007676071983),(237,8412697188445745152156),(242,30226576990133040641015836),(243,235852156977199),(244,1026923531660058796),(247,1121529913046163637),(251,1094477525197996179),(252,837769598330101906),(253,1089973376620331187),(254,133053122240658),(255,1089973376486105234),(259,136903694680245),(260,1360181098931675150),(264,4722803382066648162318),(272,193522167455817),(282,15101075617),(283,8929291606847666217165),(290,73147133322625620112515186),(291,2040001),(293,119858848432218),(299,576493191252230170),(301,1121529913650462902),(304,131953476337776),(307,12550848669),(309,1932107468168167494),(321,1121530463204671617),(322,576523980396781597),(327,12765561280206010277917),(339,103375628089504463544025158),(341,16644571265),(348,2616718075720929563953662266081362),(351,123158188499073),(354,1071983720075149455),(355,136905372737650),(363,7140081699660586134022927570575374),(364,183624683593798),(365,8781695141208057848002),(366,1049461873245159553),(367,1071983720075436198),(368,1071984270166999240),(370,1080969473349263407),(371,5050894460773731848784937935921234),(373,132507124932816),(378,3689758687942767345698),(380,1558304301049856011),(381,12175328519691929477130),(384,2744448),(386,121510666264714),(387,128656552321162),(394,1071953480081825807),(395,15200693639617891115056),(398,8265123235304232198171),(399,1071985919098724522),(400,1085498366912733360),(404,16617317549041412775322158930233458722),(420,1585337444088897613),(421,136349106503695),(423,1117024664016519257),(425,41377110016373993633481674373236416594),(426,132506990436458),(429,616566986052641302224039329937),(431,12885958671),(432,616568195162964392985472172226),(435,8966171584196203208917),(438,70376328274008),(441,614091710584585833374241325254),(443,119860996235410),(444,133055135768722),(445,604187887300901555128363024530),(450,1558304301117038618),(455,1414190210337841178),(457,15302353035),(458,133605831188693),(461,1012665177679242374300435759121),(473,576517933821083686),(476,13577380161132188672017),(482,136354476007576),(483,74961702850853658038632600),(484,2596448045215476163395107301294146),(494,599235825465752493527372677281),(495,1080980472493310064),(509,2150183021712667094620374800023562),(510,73148646176343537787502796),(514,71939498856165342952390798),(515,616567287988934789903635005634),(519,4929204958542815223774395204436162),(523,68917073752772812697968785),(525,616563056637872157411526312093),(527,1026942224498704541),(533,1099011914909565140),(541,576524531696156722),(542,75264524646610818211381424),(543,1117025764669923533),(553,616567590700032066023480500418),(554,55497419007053436558229601451265015874),(556,842273192386732123),(557,16242229475),(558,16242262243),(575,481935743770664974),(577,130857454854339),(580,1089998668676251814),(584,53199119357155448965939336),(586,133603750527158),(588,8590467128),(590,72846451646456524242059458),(591,8120967248),(592,13282196226605859799080),(597,869295341987176495),(598,136355549880550),(599,9187577558970179969199),(600,136355080093896),(601,9150666055327894225062),(603,8121098337),(608,8302034751047320412305),(609,183625354706958),(615,15503966254),(620,133603213639863),(621,1639371844329504812),(631,1099010266179010769),(641,13577348635934797389872),(642,1080989811160612952),(647,136905037152469),(648,136905372786883),(651,596759038692817004960511549582),(653,9150638968851158327395),(664,134704335896755),(668,65289816399338940839116936),(674,247616118703174372530829410332),(678,8892402627794412347534),(680,1121523865061171353),(684,1117025764334338260),(691,576523980396781594),(694,72846562308902719296389296),(697,1008911881728262273),(704,616564265526771253498552197249),(710,3539072),(719,213859441065994),(720,71939720181062681064751242),(721,216058464321546),(722,14315123789751604543522),(723,222655534088202),(724,224854557343754),(725,15089887040847405711394),(726,1508763056686546982),(727,3481969),(728,3514655),(729,3547451),(730,3383424),(732,3350793),(735,3481873),(736,3547409),(737,166029410197518),(738,3416349),(739,3514653),(740,3547421),(741,3383583),(745,98967590502428),(746,1842008535437951003),(747,14499591230488700059682),(748,9187564043226314096814),(750,134156593627341),(751,136905506881720),(753,75264598474123358187970760),(755,1288161444487888922),(758,3350827),(759,4722659243236857823246),(760,981870489264152590),(761,3481903),(763,3547439),(764,1121528264047395029),(765,16175161566),(766,117269494144196338226946082),(767,1089973376687325330),(768,1117015864971198553),(769,70372704010266),(770,8670974137219241312394),(771,8892402629447102709964),(772,1071985919098314891),(773,80273610948675),(775,614090803521227667738425557089),(776,596759038655833440422230089894),(778,3547457),(779,1085496717980950733),(780,1121529913046130869),(781,3318109),(782,14942313105852063088706),(783,80273610948709),(784,1286202),(785,15052993570294320398402),(786,1035908187906162790),(787,1090000867967975594),(789,826975986577288458441941598242),(790,75264635322574957228515506),(792,576519580135342127),(793,576511335945879578),(794,3514703),(796,3187027),(797,1558296054712647739),(803,3514711),(804,23018553358),(805,12281389107),(806,7158178974346951868550),(808,3514715),(810,193521630584920),(811,1089951383434608754),(812,1080944184179867760),(814,4464634540575601393744),(816,1558296054712582203),(817,702641815480746012),(819,1116972981198831736),(820,576511335945814042),(821,130872972058111075510771726),(823,468430992672636942),(824,8781492448984833335435),(831,1117025764669882573),(832,3416427),(838,101167352111239),(840,4036587345214876296287292840751223722029154338),(841,1053922586415644778),(843,1117015865373171770),(844,13208413754460270772294),(845,15705358563),(846,157234122432526),(847,13208620921142909927527),(850,70729023338891939555270714),(852,1581208),(853,16040878255),(855,13872496542763753201752),(856,71937949244090909535092874),(857,1008928924962914351),(859,8412728729037172129949),(860,576510785586020422),(861,1878051077896093722),(862,4908907692751887074604536039112864),(864,12802864616259344359450),(865,73148720008353628869181578),(866,136905507045596),(867,16175128798),(871,1504261106326790224),(889,83572682735750),(906,576519583088468048),(911,15033671776),(922,1089977221353717857),(923,19193348113),(925,100065357152390),(927,837749804301860922),(929,864771402066083904),(930,125909115338881),(931,616566683747399422821327765698),(932,102266662387770),(934,981864992377716826),(936,123158255796320),(938,125356406628524),(940,1558304301049856026),(942,1558304301049856059),(944,2842752),(946,576519582350270546),(948,8302034751047320739985),(950,1044962122311065775),(953,1639371844329545772),(954,122105197422654854925770786),(955,102816485294234),(956,12215287980),(957,131956831289415),(958,133605831155925),(959,1508732266602643470),(960,123158390112385),(962,8892312527214696603738),(1051,508965587872096273),(1052,1504264404458881094),(1053,100954456603869159950467142),(1054,100617260679225),(1055,196819561537571),(1056,1026942225639678146),(1057,9150233644884560453681),(1058,8929309628392866971849),(1059,111834825837855774541103186),(1060,576496489652764686),(1061,9150621011627119288416),(1062,8590467120),(1063,157788509052976),(1064,116010826260627),(1065,1008908577555570715),(1066,1094503917638443206),(1067,100617462104217),(1068,1035947773545725979),(1069,136902151168180),(1070,133605831123122),(1071,576527280542253112),(1072,2891904),(1073,70375254458448),(1074,3481959),(1075,4722884455657577693222),(1076,576527279736946744),(1077,1080983763846643793),(1078,131957033582792),(1079,3023183),(1080,576522881690370096),(1081,3547423),(1082,4169401060404111015983),(1083,8855419025868775497821),(1084,3506304),(1085,2351232),(1087,13208693013371295645766),(1088,130857723322563),(1089,157236270161934),(1090,16309305525),(1091,11142315338119512449038),(1092,9150666047628291735610),(1093,911162559004888571988586995760),(1094,38690090848694060878143535),(1095,8965991420966902775942),(1096,1080959577744744497),(1097,10552546536331604877359),(1099,132506923630800),(1100,68917073743779359821660314),(1101,1085494517279613073),(1102,1121523865665077401),(1103,136905506832562),(1104,1085498367852429514),(1105,105559223697435),(1106,1121530463808848073),(1107,3514721),(1108,1053965470992965738),(1109,3481935),(1110,70374113460238),(1111,8892344075504450085024),(1112,123158188458113),(1113,1360149214235320362),(1114,15033966688),(1116,3416379),(1117,136903694672053),(1119,1008926176184377434),(1120,1008886590141939808),(1121,75264524673627466696597649),(1122,3440768),(1123,1026944424931295426),(1124,4722659243236857790478),(1125,107214867234971),(1126,122060556427459),(1127,1876188),(1128,3449175),(1130,8781442908839042203787),(1131,127005875388591),(1132,1026942225773822146),(1133,136354475720793),(1134,183626025984017),(1135,14315123807345938333762),(1136,133606032556210),(1137,70373106638865),(1138,8781708627814328426662),(1139,136905506963634),(1140,1094504467595583658),(1141,3383631),(1142,508960090112999438),(1143,9150639005139001606187),(1144,3416411),(1146,75264524615086170575487160),(1147,12765664862993681342475),(1148,136905507012824),(1152,9150666051479267631279),(1154,1044962120432017583),(1155,1040432130981970062),(1156,1089997568291422291),(1157,1089990969476669504),(1158,130857387450534),(1159,13208413754460270542886),(1160,8634085096041432768608),(1161,1008926173768187931),(1162,1914089222441812010),(1163,11677868097),(1164,9150670558927857172656),(1165,1035930179346415643),(1166,16711983288),(1168,1085498366644265136),(1169,224854557343759),(1170,130857655943341),(1171,11806492703664302841873),(1172,3449203),(1173,30226244885683271100547082),(1174,30225580694794831592177674),(1175,11142315338119445266446),(1176,1121529913180324012),(1177,98967590404112),(1178,113643749955255696299327544),(1179,1657386792259166225),(1180,73148904205551995882192912),(1181,134156593750236),(1182,8929224051753676865611),(1183,3481963),(1184,125356742115499),(1185,15839494325),(1186,130853629173902),(1187,94909458278089849632407567),(1189,8929021365024385925136),(1190,9187577552375257596075),(1191,1085498366039531625),(1192,122060489121946),(1193,1612416766616289350),(1195,1080943079768596527),(1196,3449191),(1197,8412728729038447247554),(1198,614091106047893552814687387848),(1199,864793395117564060),(1200,9187505493132019597506),(1201,7084387452663326171179),(1202,71939793995057819854397504),(1203,8634112159971199967296),(1205,75264340161154582289383618),(1206,32342123247851515010064398),(1207,1035928531555958918),(1208,106115020226720),(1209,102266796662930),(1210,73450914551760238665105602),(1211,8892357587952331268290),(1212,133603213631654),(1213,9187505488733100589209),(1214,136905573728361),(1215,1008908579233275962),(1216,1094477526070542490),(1217,8892344075503443116185),(1218,1085497268138287153),(1219,1013431976714641568),(1220,15839469781),(1221,128654538793098),(1222,6789108968389117878408),(1223,8634076146023963771018),(1224,1094498968359362743),(1225,101167352160403),(1226,481935743770640398),(1227,183632468197390),(1228,8302034753246612430993),(1229,70375254491224),(1230,1504264404861722698),(1231,8633918497494601515146),(1232,3689758688492523159586),(1233,1071983718934585510),(1234,1099011915513651410),(1235,8634076146574324023500),(1236,100616454479923),(1237,1585320401054597185),(1239,7505387856700126030729720984199195),(1241,1121528813870252208),(1242,30226503171627699851771914),(1243,3473536),(1244,576522881690107921),(1245,8412728726838417309849),(1246,1085498363892015185),(1247,1558304301117038621),(1248,32342381650910976496066607),(1249,8590319642),(1251,1099011914909311159),(1252,1085463729074946190),(1253,193521630584924),(1254,70373710807054),(1255,15772475614),(1256,16376553667),(1257,16711876789),(1258,1099010266179010764),(1259,3408000),(1261,1657386792527921249),(1262,70372703944730),(1263,121504625598552),(1264,1121528814205984976),(1265,8929278090550621724846),(1266,9187505471138766872729),(1267,134156727763125),(1268,132506923376816),(1269,999920078253801619),(1271,576523981134979160),(1272,7583834159),(1273,2629760),(1274,8892402596457726746766),(1275,238052857880624),(1276,1630361895557619754),(1277,1121530463808970968),(1279,188023401283666),(1280,136901479940249),(1281,616567892931513989629069721816),(1282,70375254491216),(1284,1842008533760188443),(1285,1121529912375042229),(1286,70374851321873),(1287,132506923573467),(1289,43985162944529),(1290,8855450587356829737104),(1291,30226244885682721344733194),(1292,133606502260949),(1293,1085498367650693201),(1294,133606502310101),(1295,136905506963666),(1296,15090724718074006839310),(1297,28723388481),(1299,40686628061198),(1301,1292583126337929242),(1302,8966198612391372693708),(1303,157234122432529),(1304,500915750973232424705161973518060919259202),(1306,8302034752697057648785),(1307,1013431975707648145),(1308,70373106712624),(1309,960678044181140015910979174434),(1310,34458075464565442874843180),(1311,7121276478999942758446),(1312,70730204065627242857185294),(1313,576524531696156754),(1314,226507985788976),(1315,614091408168631960482851913922),(1316,8590147601),(1317,73450582456301174027010182),(1318,62127373238289),(1320,8781713157805590659276),(1322,8781713157805590683853),(1323,132507124760749),(1324,183628039012422),(1325,901329760518984575619112189995),(1327,153824247165813226898073070772647151149090),(1328,7627077366491404415415201427030088),(1329,136904768413877),(1330,1630361895557636173),(1332,33853944681719847509622818),(1333,19194404878),(1334,4206308040108019122216),(1335,1117025764334338265),(1336,1666395641519816795),(1337,8892402627248079315142),(1338,8781690635959162798252),(1339,1085498367919333575),(1340,1085498367919333552),(1341,157236269916174),(1342,8892402627796627103889),(1343,73450951463264434129682626),(1344,11879317569),(1345,1094498968963309715),(1346,1090003058870198353),(1347,8892389114799325806786),(1348,133605830860978),(1349,15090940898555118239778),(1350,102266259726474),(1351,891425031574052344718624047176),(1352,8929066404872709161106),(1353,132506923507913),(1354,8929224051753676865738),(1355,596756016009306079611418329248),(1356,1558308700170182715),(1357,1085498366040080557),(1358,75264598451605360051028162),(1360,1504313883556061273),(1362,999920078253408331),(1363,73148646162831085275332746),(1364,414381199000289294),(1366,73148646162831639393763532),(1367,1040455773703159951),(1368,1071952929991278631),(1369,1585337445699559504),(1370,1540294300586934342),(1371,1117015864971198593),(1372,68916963058806370537586842),(1373,1414189110826254383),(1374,1089950282312065105),(1375,1612355194636263522),(1377,9150670557278186627245),(1381,8966135548799832473746),(1382,127005942538415),(1383,1089994268011929714),(1385,869295341517414447),(1386,15369437304),(1387,576487143736950822),(1388,133602945179801),(1389,1071983720074961031),(1391,1878064273109434418),(1392,133055739748498),(1393,9187564047074940698790),(1394,13651113095330943262770),(1395,1121529913046163639),(1396,9187564047075276095689),(1397,13577380161131920097297),(1398,1121529913986039992),(1399,1008885488952279121),(1400,1080966175620202523),(1401,1008892084880891931),(1402,1085496717980590253),(1403,1071985919098478765),(1404,1504264404458881038),(1405,12323506031599903391758),(1407,133052987965554),(1408,128655344099466),(1409,8781677098768646135980),(1410,6715407572583371096198),(1411,105565197271104),(1412,100617260753031),(1413,1085464278964977830),(1414,102816283992218),(1415,1071983720209481900),(1416,8966189605742276296870),(1417,126456722677824),(1418,16376365229),(1419,1540297599927197778),(1420,1117025214175502509),(1421,129207784300717),(1422,15772401839),(1423,183623811121199),(1425,614091407910364029352292909209),(1426,70729244699792236700237838),(1428,1504261105521393734),(1429,1504261105521393678),(1430,16175194339),(1431,1035927977571737699),(1432,8781708649256550097071),(1433,8781690634856295686279),(1434,6494042137350181625991),(1435,8412728724089973784721),(1437,8670969634721742692491),(1438,1067475718978773158),(1439,71939720181063231424790694),(1440,7969898769480768716945),(1441,132506923532469),(1442,1121528814205984944),(1443,132506923385005),(1444,70730462473201304657821890),(1446,914332989407846546),(1447,596756016009306079611686912194),(1449,136904768684213),(1451,8892357580805304238225),(1452,13355929156955920621615),(1453,100953497278563250831335471),(1454,102266795941915),(1455,136354475475033),(1456,196823789404263),(1458,1071953480082833547),(1459,72846562277375322143342768),(1460,136904567423128),(1461,15503966383),(1462,131953609941073),(1463,68917073739262014017216666),(1464,133053390676114),(1465,8929061901823173083271),(1466,616566985868155841590272065680),(1467,13208386729564038815782),(1468,702640713217220636),(1469,1026940574358732956),(1470,8781523974182225010827),(1471,487324397251949798099251438078850222309415),(1472,12282405017),(1473,4827795385798770404393713549787270),(1474,130857656164570),(1475,73148498426729669506531502),(1476,132507124932784),(1477,614091105974070521880817033383),(1478,999919526887243932),(1479,30225064158939169960550434),(1481,864770300876300352),(1482,9150675058121249792105),(1483,136351522848888),(1484,127008694296751),(1485,1013430877135913114),(1486,183628039250000),(1487,15235186860),(1488,125356406571175),(1489,1089950282312196177),(1490,13872496542763753201720),(1491,1089994264790581329),(1493,1040432681274720431),(1494,196819494387750),(1495,8781690634856765448326),(1496,1121521114201645228),(1497,12081004696),(1498,576524531696025650),(1499,128654941454442),(1500,70374851567630),(1501,70374851567633),(1502,125356406571179),(1503,1121528813870317752),(1504,119857236893723),(1505,1288149350664855566),(1506,1085473624612405294),(1507,136905507012792),(1508,8486484121854260568154),(1509,1008926170479853643),(1510,1071953479747092526),(1511,132506923581610),(1512,1053944579600277547),(1513,75264672261105151724953776),(1514,8265145767050023076014),(1515,123157383315552),(1516,66526963761232),(1517,589330187723269991831885373575),(1518,999919527893639322),(1519,126455918198886),(1520,183623408468015),(1521,183625354657839),(1522,1071952930192834726),(1523,1441222257086570543),(1525,981886983817609243),(1526,16711983320),(1527,1504258906900275214),(1528,91282533276818569756532750),(1530,104580717454782197068726298),(1531,70374851567658),(1532,1751936542890541083),(1533,1121530462734844057),(1534,1121529913180364972),(1535,1094498968896159890),(1536,16175055023),(1537,12416188481),(1538,16175054894),(1539,6510092336),(1540,15680804434275210166375),(1541,71939572589096243238879375),(1542,6510092344),(1543,130307430187179),(1545,75264192587193745604542617),(1546,1013430877135978650),(1547,68917073752787108832157841),(1548,864793395117514908),(1549,97315369525304),(1550,1117024657036812335),(1551,891425031574052344718489354278),(1552,1080995317913796655),(1553,8560262142083443261511),(1554,1121529913650503862),(1555,11806956639301940420673),(1556,133606032556257),(1557,4722659249284238778382),(1558,132506923434160),(1559,8892344075504718160017),(1561,8892402629995650211985),(1562,8781713157803979694253),(1563,1071985917487882413),(1564,777460802746692388027088846888),(1565,12415934529),(1567,71939831077705953421156391),(1568,9187559539074112348341),(1569,576522879072927791),(1570,596756016009306079610210091161),(1571,133605830877365),(1572,1612380482799722566),(1573,1121529912375025817),(1574,15772401710),(1575,193528878473313),(1576,4722911480553876881456),(1577,1121523314298642585),(1578,576519582752784426),(1579,4722884455657577725994),(1580,12282405030),(1581,4888650041949021116283637539930272),(1582,157236270161967),(1583,247607957531410640065261748239),(1584,1121528813870317781),(1585,58829979476015),(1586,616563056637872164009267445920),(1587,12987624852548561412188),(1589,1121528813870252205),(1590,9187564045425672847533),(1591,1013431976647590048),(1592,11806492734451232350225),(1593,136905372786861),(1594,136351992340600),(1595,8120705080),(1596,128102769434758),(1597,131951059804241),(1598,183624415182862),(1599,564568668108990981562980049041),(1600,1425423),(1601,9187577550176569983128),(1602,8781438404139701903502),(1603,8781492448434943303822),(1604,166029477404714),(1605,136903694655641),(1606,8781492448434943303819),(1607,1121529913046417620),(1608,576514084792131610),(1609,1121521114201555097),(1610,8412697185146740506780),(1611,16107659376),(1612,1950129011758063633),(1614,1026923531660001433),(1615,5030607101226152902634003258679360),(1616,12988012100542320476174),(1617,576514084724908058),(1618,136903694917816),(1619,8781690634857772146863),(1621,12483534906),(1622,100954161239721376408453184),(1624,1062978719843737770),(1625,1008928924628115603),(1626,7158165463545855164550),(1627,8781708621766947348622),(1628,15302353050),(1629,1080969470195408960),(1632,68917073739262014017216539),(1633,123314123386407213708361757),(1634,576514084792131643),(1635,172627285393437),(1636,508945244759498769),(1637,981870489264152623),(1638,136901480038553),(1639,134705476690092),(1640,9187573055923462537397),(1641,98414881103898),(1642,13208413755560453562471),(1643,576519580135317530),(1644,1558308699096301594),(1645,1085463728873414795),(1646,1026921882392625324),(1647,1117014218320576540),(1648,1693423836756484184),(1649,6789217058629136621704),(1650,6752084845060675821594),(1651,70729060353993773749002378),(1652,1504261105521311791),(1653,990912328102002771),(1655,105564793733135),(1656,284756435243629658350480015370),(1661,1747458235386396716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e45678cd9117d 0x23c4155806f05ba 0xafc18e80e70b9a 0x22a215fc35f0332) (w 0xafc17682f3168e 0xafe0cc88bf00d2 0xafc2b985811161 0xafe155806f05ba)) (q (w 0x2532141c2830555 0xf5417684cd124a 0x22a447884dd09e2 0xc7407389950b9a) (w 0x1bc14184a9083e 0x1d141af82ab00d2 0xfcc0cc88bf0f02 0xa0e15f8587057e))) (q (q (w 0x1a94228836b1381 0x15fc121826d0f2e 0x7540e480fb01be 0x10f463583f3083a) (w 0x12a41ab88af169e 0x1bc03d82a90562 0x4741558283058e 0x198a15fc4b500d2)) (q (w 0x2c008801508fe 0x1a9216ec41d118e 0xd7413689950182 0x1ec16e844504fa) (w 0x474141835f00de 0xafe15f84b500d2 0x154c5a781350fbd 0x162c19c8c730a7a)))) (q (q (q (w 0x1ec15f83f3088a 0xaac14182c700de 0x4d603484e9023a 0x17cc1368bf10f61) (w 0x37c2e880fb0486 0x29ec0d681d511ea 0x2ba4396843d09ea 0x231c4bb83dd0952)) (q (w 0x14941af8415083a 0xd540cb82ab058e 0xa0c08e84e9026a 0x75603d806f00d2) (w 0x75415fc50f169d 0x474274813506aa 0xaac141806f00f6 0x85447a413580d2))) (q (q (w 0x24ec16ecbb703ab 0xc761aa8b4f0aa6 0x137428a8b53176d 0xd5c5f6831c86af) (w 0x2fb44bb431d888a 0x11ac44b881486af 0x10341ee82dc881b 0x10541aa83570896)) (q (w 0x229415d42dd863a 0x11b426e85830fc6 0xc7420a841905ba 0x16245a742dd8a4a) (w 0x1054501431d88da 0x1a415582830aa6 0xb9a1aac07b00de 0x14443ef836b06a6))))) (q (q (q (q (w 0xb742698355063a 0xaac14182c7026a 0xb9e03d806f00d2 0x9a451380c10f49) (w 0x14443ef81210586 0x18bc0a88846863b 0xb0c3378337091a 0xd4e1b582f308a2)) (q (w 0xd560608a2b1105 0xd5e5ef82690f5d 0xd864fd8c6106c1 0xd841ab836b06a9) (w 0xb1c16e82f3063a 0xb9c03d835f026a 0x1bc03482ab0506 0x1ec09a82dd06a6))) (q (q (w 0xd7c0348283058e 0xaaa09ac06f0556 0x66409a87d103aa 0x1ec03780690506) (w 0x3ec121878e83ab 0x12a421e878511ea 0x65c20e88c70882 0x1f440ea807b0fea)) (q (w 0x1bc03482ab0506 0x13a415f8199026a 0x1f443fa81d50496 0xaac0cc8283026a) (w 0x1a6037807b00d2 0x86c08c83710731 0x132418d8a5080df 0x3ee0af8bbc80f7)))) (q (q (q (w 0x29fc20a85830855 0x222a09ac4570846 0x6664db8a390b5e 0xcda0eac15f1909) (w 0x279a141c6350742 0x163c57b42ab843a 0xb1e15e8488857f 0x23216ec0691099)) (q (w 0x3112173c0750056 0x21e218dc9830d6e 0xd4e2d8831d80d2 0x28a1aac22f10e9) (w 0x302c0d340a3872e 0xd7e4bd85de86af 0x13021b0c59b1885 0x305c4638371877a))) (q (q (w 0xe6603485b4872f 0xc6a1d0c167179d 0x1a424c431b81da 0x10364858bf487bb) (w 0x1e6420fc36b0eb1 0x28bc38c443d8f1e 0x110607c80f10da6 0x19841bf803b1255)) (q (w 0x39c3288ca3051e 0xb4405b88790b62 0x1f12147ca051336 0x534496437f8d32) (w 0x16c407382550072 0x9564eb88b910f2 0x110e1d383ab0c45 0x1e7c2c989350f2d)))))) (q (q (q (q (q (w 0xd0419e862288ff 0x6e40de8a3a8983 0xfaa262c289050e 0x3362276c3e7169a) (w 0xf743e4450b8ca2 0x13ec56d89068a1f 0x145611d82608a27 0x1e3a28cc06913ad)) (q (w 0x3043d94565956a 0x9dc03445718ff6 0x15d601d859e8ae7 0xa6414e84b90fc1) (w 0xb7614082dc8b03 0x189c26e8a151529 0xc0c5cd83e7009a 0x3dc38745838cae))) (q (q (w 0x1fac40e88990b13 0x17ec41845db8812 0xbb42ed80b3149a 0x10242c1840913d6) (w 0x162422345838dd6 0x3e42c145898812 0xde41fe86bd000e 0x102440e85890712)) (q (w 0x3b44c34379934e 0x107407684488b07 0x2b404280aa8b13 0xedc1de8a46810b) (w 0x17a64208b668bb7 0x2cc2313c1c90ea9 0x114421d462f89f2 0x18fe1728c888877)))) (q (q (q (w 0x110a320c9111009 0x3bc63246438b52 0x1ef2327c6b7146e 0x13cc57146539146) (w 0x1ff457287f88cdb 0x2022296c52d06d6 0xca337cc7b15de 0x2da2019c00500ae)) (q (w 0x32c202bc91d0486 0x7345c4467582ce 0x2b4c51f46838b1e 0x8e611c8bd7172e) (w 0xe5429983d90855 0x2c0c1468cdc872b 0x1a0c282428d8b1e 0x9cc14688cf07e6))) (q (q (w 0x9dc139860104ee 0x14161a1870c851b 0x9dc120805719b9 0x15e45a828d04e6) (w 0x156c1208ad519b9 0xa3666982268483 0x20842b9823919b9 0x37c3a884ab0b2a)) (q (w 0x15e139885b00ae 0x8e608e845318d5 0x1b4a229c3470669 0x8f466844ab80ce) (w 0x1a0e121889c8ae7 0x1a1607c81cb0525 0x2e5a343c5110fcd 0x9dc344c2610b26))))) (q (q (q (q (w 0x1a7437746a184e6 0x2ada352c6f90d47 0x91e123827704e6 0x25e2011c02312f1) (w 0x2e7c470401f803e 0x7cc4c081811282 0xa8c4c846a7842a 0x89a35ac10b021e)) (q (w 0x1f2a353c1f30d4e 0x1a43e387c50876 0x269c1c68aac8877 0x13d429046b78cfe) (w 0xeb421646bf81be 0xcb467883a28da3 0x1bd66618a2100da 0xe4622383910d79))) (q (q (w 0x111235ec46d181d 0x1a2171c2e3077a 0x15c03447178e6a 0x1cd635080688e47) (w 0x264a3a2c2b51459 0x104433f47518476 0x1d662cd8be68ea7 0x2df2097c4fb025d)) (q (w 0x108c63747818022 0x8e628882388f0b 0x30a2123c24700d1 0x1654000451188d2) (w 0x8de19282368003 0x339a18bc599062d 0x165c6384325801a 0x1f660c686748b2f)))) (q (q (q (w 0x25722f4cb890bd1 0x13e45c147db85d6 0xb6e24182da9023 0x1012241c069193d) (w 0x40c1fd44058242 0x7662ce81d887f7 0x31422cec3bf0bb5 0x13d430845938b26)) (q (w 0x145e27885168bb7 0x1ba2cdc59b184d 0x3a402e406f843a 0x87614d8cf080bb) (w 0x2c2022c0e90089 0x1a414440b18206 0x2420c2810c23 0x13c430340018ab6))) (q (q (w 0x211e11e8c408c0f 0x1ba1b6c59906d9 0x32c022406f855a 0xab621183fc808b) (w 0x19603281b31091 0xff61368269173d 0x2d3a068c0d102c9 0x10241bc41658846)) (q (w 0xae438443799016 0xd8c36384ff0e16 0x3ac2ca837901ee 0x1adc2c584d306fa) (w 0x156c3a989a7055a 0x19141d142b98812 0x157c38482c31812 0xa4428682b90aba))))))) (q (q (q (q (q (q (w 0x1adc1c4858b088a 0xd8c36380eb055a 0x156c3a98409134e 0xab41c4819701ee) (w 0x102446688cf134e 0x3aa148c55b0ea6 0x3aa123c723048e 0x102402bc24700ae)) (q (w 0xae635080ea848f 0x15a1bcc0570846 0x2a0c33f450d941e 0x1c422aec4ed134e) (w 0xde428680f70522 0x1c22148c0570846 0x173c46883a30586 0x37c1d280710d4a))) (q (q (w 0xa441b38c0102ca 0x143434d855d06c6 0x3c413283790d8e 0x108c46688cf01ee) (w 0x2d22078c24700ae 0x2a5c1a88389150e 0x1e1421188cd119e 0x111c13986890523)) (q (w 0x15c21180eb04ee 0x37a078c0f1048e 0x91e0308071196e 0x2f1211ac23500ad) (w 0x37c39a84f5128a 0xd46030823500e2 0x9cc1bcc0671265 0x18403880df128a)))) (q (q (q (w 0x14361a880eb0b1e 0x25c4581823f0e0d 0x1840e58685128a 0x15c1a880eb0b1e) (w 0x3ae64082350a1a 0x6b43a4896d176d 0x63c149826502da 0x8fc5d94293973e)) (q (w 0x9cc12585d30526 0x9dc5e280eb01e2 0x3a11ac279046a 0x8fe2c78605170a) (w 0x14440788277033d 0x17c43a4405780ae 0x3ac07882770d12 0x3ae1398265046a))) (q (q (w 0x21e4179850b15fd 0x92c5db80c100ae 0x1cd413a823f0e92 0x8d407880eb04e2) (w 0x90411a82b904ca 0x130a02bc27704e6 0xeca075c2c30b5a 0x3c6402880b0c82)) (q (w 0x17a446c8b2d0855 0x1b144e889890952 0x2e1c2a385df178e 0x61408e811b04da) (w 0x201211ac18d18e6 0x21e443186350986 0xce4639805700d2 0x147c6008439074a))))) (q (q (q (q (w 0x1840c6818509ea 0x3ae07586248483 0x8d40c082411391 0x545ab80768483) (w 0xa4c09180ea8527 0x15f42a4833900c2 0x14c411340eb8256 0xc84600842507de)) (q (w 0x1e0402582bb12ee 0x15f42a480eb0022 0x29e4639811d0482 0x12340c089c91616) (w 0x8d427a851f0a3a 0x3ae26c8185031a 0x3c443183a51949 0x1a403b835d1186))) (q (q (w 0xce428e848d18e6 0x27240c681850a3e 0x604585812b0246 0x540c2823509ea) (w 0x9b408d81ff001a 0x32c402b80eb044e 0x6040c680eb08b6 0x2422075cc73046a)) (q (w 0x3c65da81510a5a 0x147a11ac20f0ea9 0xc7c26f807b01fa 0x9060af835680f7) (w 0x39a149c1c105b9 0x153215ccbc317d6 0x3403b431f8b1e 0x2e438c4321800e)))) (q (q (q (w 0x1b140c6875486a3 0x21ec15c43b391ce 0xa3e1fc828e8873 0x181a26fc22f015d) (w 0xdb4419450b80f6 0x18421c450d901a 0x6360c686c48a5b 0x4fa296c52d1289)) (q (w 0x2eec3d04531838e 0x152603487bd0dae 0x15361f68ae107e1 0x157626486bd09a1) (w 0x3d438e8a0d0dad 0x13222afc06901da 0x112c2c7844d0192 0x14bc0f088d68193))) (q (q (w 0x1666292844f08b6 0x8ec3a8868d1969 0x174e1a187b28b5b 0x31222f4c61904b5) (w 0xa6422a4605891a 0x1e5a322c331061a 0x5ea350c3a30586 0xd64327417b85a2)) (q (w 0xac24843598836 0x90c5fd441b80ea 0x1b4c41b87988923 0x1462327c79b0e32) (w 0x28e43e546a580ae 0x12340138c228d6f 0x22ac49b808108a6 0x7041a385af0b7e)))))) (q (q (q (q (q (w 0x39c0598cb8804f 0x1fd420e80818572 0x1a4033887b0846 0x184630887bc8b7f) (w 0x17a040c7f50101 0x23c021c0430316 0x183430881ad011a 0x10d420c80810b96)) (q (w 0x1b74016841d086e 0x1f443fa88c70b7e 0x27cc308405f8846 0x17c030808d035a) (w 0x231c2df86dd005a 0x10d421187f50fa2 0x2a202fc069086e 0x19a2040c0af042e))) (q (q (w 0x10a0c5c06912ca 0x10dc21a8419083a 0x30465c871a8087 0x2022dfc0b30172) (w 0x62a308c433086e 0x3f41458b070312 0x23c0d685bf0c22 0x10741f9858f0086)) (q (w 0x17c0348437086a 0x8bc15983990c1a 0x61c00685388317 0x10740c58089011a) (w 0x10dc21a8419082a 0x10cc21b80af0866 0x10cc21b80ae8317 0x231c14587ba8b7f)))) (q (q (q (w 0x8bc1cc860d00d2 0x18460d6818b0b7e 0x6b4308828b0f85 0x8bc1cc860d00d2) (w 0x10c04746118b7e 0x10e21b84350c22 0x1ca428882851039 0x2340c38011118e)) (q (w 0xfcc0c580430112 0x10dc21a8419083a 0x77a021c05f00d2 0x772044c11d05d6) (w 0x1e943f1862f0c0e 0x5c0338c2b132a 0x4400a82a10f76 0x6b403482a50016))) (q (q (w 0x137c51c40178172 0x6b40348433086e 0x61e09a8b12811b 0x2c942b38a130f96) (w 0x1b5c3e48067068e 0x5c05c8069011a 0x106402f8043083a 0x11da046c42307e6)) (q (w 0x113c24687c51626 0x181c24e8959026a 0x29ec59285cf108a 0xfcc21186d700ce) (w 0x107421a8419082a 0x213c53d4135918e 0x72404084048317 0x4d40c5807101be))))) (q (q (q (q (w 0xfcc2118017011a 0x1a421984370832 0x10c04481ad00be 0x291200bc58f086a) (w 0x1a400b871d0732 0xae200bc1ad083a 0x108c040c07106a6 0x30640d34089883a)) (q (w 0x163c10b808901be 0x10dc2df80a9083a 0x2c7a044c0170866 0xd1c3e588ab030e) (w 0x29ec3e485670ba2 0x1b5c09a8b250172 0xfcc3dd87c30e3a 0x37c038841d00d2))) (q (q (w 0x13a410a8c94811b 0x249c4ab86e30a3e 0x8bc034858f0516 0x108c04689f301be) (w 0x23620e8069086a 0x183410a8287160d 0x2340d3815b0732 0x5c04480af045e)) (q (w 0x1a421984370b1e 0x14e200bc04300be 0x10cc02180170642 0x5e20e8415086e) (w 0x2904013849d0f65 0x10e39b80670ba2 0x1c6a044ca490dad 0x231a046c0b90182)))) (q (q (q (w 0x231a054c7bb0f86 0x4d620e87290e42 0x61e3d687a5118d 0x62e03484990151) (w 0x1a46018bbb0dad 0x10e02186d483bb 0xb404681dd0f42 0x62c15482b305d2)) (q (w 0x10741f98423045e 0x17c2198435082a 0xb4021408d802e 0x1e840c380b905d2) (w 0x108c3d687a50e36 0x10d420a841d07e6 0x10e00b805f0866 0x188c2cb82310735))) (q (q (w 0x1d7c41982871856 0x1cb20c3c72f102e 0x148444b81ad1856 0xd9433082ef030e) (w 0x23c4013860d0536 0x17442e589951552 0xb2439b80670b9a 0x194408686d2804f)) (q (w 0xbd4319410d87aa 0x9c37086cd021a 0x10cc21a83f30b1e 0x107402f80c100d2) (w 0x5c01682e90592 0x5c21982e90afe 0x1252013c043011a 0x2072086c7eb051a)))))))) (q (q (q (q (q (q (q (w 0x43446381878a22 0x9c06083f30ace 0x10c046805f00d2 0x2a40168088804f) (w 0x1a402180c1004e 0x2bfa00bc01700be 0x47c08e85110ace 0x5406a8cb8804f)) (q (w 0x108c01388c70022 0x5c034841d07e6 0x4602f81350172 0x5c00882b316f5) (w 0x5c1348423083a 0x24cc0518b408023 0x2eda00bc2770026 0x8fc1bc824b132a))) (q (q (w 0x108c00b807904ee 0x9cc219841d07e6 0x2faa00bc8c70022 0x17e13280439782) (w 0x1fd45f68689004d 0x17c00b811d05d6 0x10741f984230b1e 0x441398433086a)) (q (w 0x4600880570f1a 0xa1437740178d52 0x4420e83f30e1e 0x44380801700d2) (w 0x9b40cf40278846 0x17e01385110846 0x163430a82870df5 0x4400b808980d2)))) (q (q (q (w 0x14019802e811b 0x295c182804b095a 0x115c463892512be 0x163c27280c91102) (w 0x67c21b8435083a 0x177c02f85110846 0x440138433045e 0x1c2a013c08d002e)) (q (w 0x194438086ef137e 0xfcc211802710f2 0x1074008801700d2 0xbe00886f6804f) (w 0x222019c269004d 0x14dc1bb8851045e 0x108c37b854f03da 0x9c00b8011082a))) (q (q (w 0xdac36083d2804f 0x1a437c87010df6 0x4420e83f30086 0xbc2118033002e) (w 0x4600880270e1e 0x224301864b0ded 0x108c02186f900d2 0x17c44a38288802f)) (q (w 0x9e2c685b30c2a 0xbe0138ccb01bd 0x75409f85ad19b9 0x6b411787b101be) (w 0x18403886d50f0e 0x1cdc426828705e6 0x1ed41b583d70572 0x10c2c787a50f4e))))) (q (q (q (q (w 0x185443c86510b62 0x163c01740338b1a 0x4446780170066 0xbe211804300d2) (w 0xce03487610819 0x9fc10d875106f5 0xbb44b289250b0a 0x11343c483d7166e)) (q (w 0x157c36b86510292 0x1674524887917ee 0x1e843e5836b0066 0x163c01787bb0f7a) (w 0x10c0348011119e 0x21e2017c0170846 0x91c49282ed0506 0xd8c155827f12be))) (q (q (w 0x1ffa019c0690b1e 0x1e7a02fc7f7157e 0x1e4c39c89a1075e 0x2261d18383044e) (w 0x18cc044832f0571 0x194432385b107ae 0x17c3fd408990f2 0x115c46289590112)) (q (w 0x8544428bfb089e 0x108c021820f0a9e 0x257c12384388113 0x163c019808904fe) (w 0xbc00b842300d2 0x226034852c8067 0x9fc044808101bd 0x2c12044c4230b1e)))) (q (q (q (w 0x2fd415c80611502 0x37c43c85b10ca2 0x343a8808102e2 0xaac1b18377000e) (w 0x10c03480890236 0xbc3a28423002e 0x1c45e640338066 0x31fa044c58f00c2)) (q (w 0x1cdc369408d86ba 0x2eac051c8790b62 0x854046808101be 0x153c54489d10d36) (w 0x139c274819f046a 0x1a400888cf09ba 0xbc00b84230086 0x2e2c06f40178066))) (q (q (w 0x25dc48684950102 0x28744af851f1232 0xcc00b86c51286 0x233c211858f005e) (w 0x9cc0e840178022 0x5e00b802f80ae 0x108c0cf403384f2 0x5c13e8011119e)) (q (w 0x30420f8bb68103 0x92c11f862115fe 0x9f4019851911e2 0xce0408423002e) (w 0x7fc049809101c5 0x2365ae878e8103 0x5e019827b002d 0x1f2c41889370dd5)))))) (q (q (q (q (q (w 0x233c3108c948067 0x14041ef4091849a 0x2a626983390646 0x1f2403482e513ed) (w 0x17c5e487f88193 0x1e3c1a880e680bf 0x1d643cd40d580e2 0x108c1348090821b)) (q (w 0x1aea008c0170022 0xbcc28c831d0506 0x9b4008409180e2 0x5ec2164011802e) (w 0x196c1448287085e 0x17342e585c50c1a 0x25145c08404802f 0x2dc01341358b1e))) (q (q (w 0x1a42c787330f6e 0x3392013c0570f9a 0x203402b87cd00d2 0x1edc05b80270846) (w 0x1a74640879f0e66 0x330a013c7330f6e 0x4fe21789ab0756 0xa240bb82051479)) (q (w 0x185406d80d9050e 0x2ec4ee40d98b92 0x5de166862281b7 0x5ee18583130971) (w 0x4ee0a3813b08f1 0x51e5a283231365 0x62e2ef8bed17f9 0x9fa03dc61700f5)))) (q (q (q (w 0x67e623818d15ce 0x7463d884510f5d 0x720eecb2f0f31 0x12820efc58f06ae) (w 0x13dc58842058cfa 0x85e1b8895a842b 0x62a11fc6a70f11 0x2954303418b831a)) (q (w 0x320a125c4f109ba 0x151c1af85df12c2 0x1b6c371831a84ff 0x3041eb42838d92) (w 0x233c11a428586d6 0x1fcc538881a846b 0xe8a164c46708c2 0x3c44eb42e9875a))) (q (q (w 0x20a4559880481e3 0xbd60038b7285d7 0x1a9a182c23b19c5 0x7cc4c88bff012a) (w 0xd4600883968647 0xd965d08b9f0cd9 0x253a1b8c4fb194d 0xb1c19a43778672)) (q (w 0x2baa0d0c0610342 0x27e43ad42c790de 0x721bcc103020e 0x26644b0437b8846) (w 0x9dc57f4397888e 0x256c622439984e6 0x1f2a1cdc4231306 0xa243e543d387ba))))) (q (q (q (q (w 0x1a42c686150513 0x27c43c143df8732 0x1122206c3990f96 0xe641e9441598b6) (w 0x6cc1a886ea87a7 0x1f2c3c187eb103a 0x1f2c4fb870f0732 0x10661cc80690b1a)) (q (w 0x10ce1f98aa515f1 0xc1421ac05b15fd 0x1c3c074802b011e 0x29607480a4860b) (w 0x1c3c04e83050cad 0x18741be82ba860b 0x8c40538775005a 0x1541828c0d045e))) (q (q (w 0x25ec41a879d014a 0x6b43f5881d00ba 0x1d8c2c687e913ee 0x1c407380b31036) (w 0x1c3c07485b10f06 0x218c19f833b0672 0x229c405842d07e6 0x1f2c20c806910f2)) (q (w 0x300c05540a58732 0xac21a808e814f 0x13ac193430581d2 0x12c01682bb15fe) (w 0x195c02a808b011e 0x274050809f060a 0xce41f980a5014e 0x1fac40e8863085a)))) (q (q (q (w 0x229c20688311016 0x10642c689f7035a 0xe6403488790f96 0x162052c70f01d2) (w 0xb415d8aff01c2 0x154045808f0096 0x27c5ab83050cae 0x1fac40e809d0142)) (q (w 0x2941d280a701d2 0x1034418870f01d2 0x1f2c2c689f7035a 0x14a016c39900d2) (w 0x330c3ba85bb0136 0x28242d3859f0c46 0x2f8419982cb0676 0x14e05a81af00e2))) (q (q (w 0xe2c46c89e913c5 0x14c17683ed07e2 0x2e434e87fd0f6a 0x6b4059802d0e62) (w 0x18d403889f701ce 0x21e42c685c70b62 0x207440d87e90ec6 0x202c03487830fd6)) (q (w 0x106400e83990f96 0x103441880790e1e 0x1a44718782805b 0xb437583990f96) (w 0x27d2029cb1d005b 0x924609405589ea 0x6b40e6828880b3 0x23e2698c328117))))))) (q (q (q (q (q (q (w 0xb204dc56d1275 0x48c59f408b8116 0x1c5c4ee87b48143 0x1e72052c0111016) (w 0x2940ad870f193a 0x296016881d0292 0xe7c54582d90885 0x19544e589b71156)) (q (w 0x206c3f487630686 0x18449c40a78e2e 0x21ec01680e70e6e 0x202c38b8860816b) (w 0x29c41840e18022 0x2940708717016a 0x38a052c0111016 0x21404183a513be))) (q (q (w 0x2940598717131a 0x27407480111016 0xb403a80730cae 0xb440e81348107) (w 0x1262041c0830f3a 0x1f2c008880b0e2e 0x20c11780e9048a 0x16b43ce40838dd6)) (q (w 0x2dc3da867115fe 0x1fac37580830e62 0x20e052858f005a 0x22ac55e80671941) (w 0x1c5c2da89b70cb6 0x20c03c80111016 0x154411786b680f3 0x19c16b40838afe)))) (q (q (q (w 0x20d40cc849b1296 0xb5431185b90106 0x1fa418b8509091a 0x16f40d6802d1036) (w 0xe942da86950cb6 0x1c5c50288630706 0x20c2041c0111016 0x16d430680830116)) (q (w 0x44405871700f2 0x2160088ba68107 0xb404281cf1509 0x20c008880b00f2) (w 0x148441840798e1e 0x11ec19c8343091a 0x4b441382c30986 0x26dc4ac88ab0f3a))) (q (q (w 0x1840d28123118a 0xb44a281850302 0x4440587170b1e 0xd0c63e407980f2) (w 0x248c595408386da 0x2ca40bb89b71156 0x14a042c9b71156 0x1d8c042405380f2)) (q (w 0x218c1c1881b0fd2 0x20b438b8a0507ee 0x5240d1405380a6 0x17e449e899c810b) (w 0xb42c884fb104e 0x218c1d289b71156 0x1c5c03c8a0507e6 0x14e02987fd09fe))))) (q (q (q (q (w 0x1c5c43183ad1069 0x1e42c8405380a6 0x29e01680a589ea 0xb2029c0531062) (w 0x20c205ac07916d6 0x81c57f40e19802 0xb46008a8481c7 0x2029c05300f2)) (q (w 0x26ca09ac12b025a 0xa041ee417785b6 0x73620e85828333 0x2d441386cf0ff9) (w 0x20744dd870e840f 0x916029880b0fd6 0x2ec06d80d904a5 0x16cc3e5881b0f6a))) (q (q (w 0x1e7402b80690b1a 0xed42fc40d98e62 0xf7c0e086eb166e 0x14c40587eb103a) (w 0x1e7402b87cb016a 0xd4438740db89fe 0x2e54019c0330513 0x1fac40e84ff01b6)) (q (w 0x14c40585b50d2a 0x2d43ce805700d2 0x36e03c802d01c2 0x1fac40e848f0065) (w 0x2d441380531016 0xce27f879d00ae 0xcc43fe82ed080d 0x1fac40e82c30d9e)))) (q (q (q (w 0x2c7441680b5104e 0x1e4029880b005a 0x1114204820681c3 0x20d458e882d01c2) (w 0x202c03c802d0066 0x16d434a80db00a6 0x15c03488790c6a 0x29441840e18f3a)) (q (w 0x1f6a052c02d01c2 0x20d2070c2af09ce 0xf4c117803301c6 0x36413680a71062) (w 0xfcc20e84090ffa 0x14c4058079088a 0x1a42da869501b6 0x2e8a019c79d00ae))) (q (q (w 0x202c3f5881d0512 0x147a03cc0a500a6 0x20744b084e70116 0x36c029880b0fd6) (w 0x15c03485b50c1a 0x20c427a80330f3a 0x912029c02d00f2 0xcc05a80db01c2)) (q (w 0xb403c883109ea 0x102c223402d80a6 0x1a42b084988067 0x6140f440538502) (w 0x4b427d81a50f86 0x1e646b805702ce 0x114a045c48d0341 0x22c28440a58602)))))) (q (q (q (q (q (w 0x16d44db86951156 0x71c36b81ad068e 0x3f458387c9120e 0x1f0c03481eb0c4e) (w 0x2dc402b876f11ae 0x15c3b7807911ae 0x69410680fa80f3 0x4b43e18079159a)) (q (w 0x15c3b788d709f6 0x694599815c80f3 0x22e27d812d00ae 0x3f4583818911d1) (w 0x1f0c22b81ed0116 0x1dbc03c88d700ae 0x13ec5d7407980ae 0x2b6c02b876f014f))) (q (q (w 0x1dbc03c845d09f6 0x342ff40b580ae 0x13ec09680b50b42 0x96402b876f00f2) (w 0x2d602b876f11ae 0x29a06cc2c708a5 0x2d403c845d0a26 0x188a053c0570ede)) (q (w 0x17541d783a905e2 0x113c12b886918aa 0x189c0d2808b0292 0x235c3d081e1041a) (w 0x1f0c034848d12f2 0x13ec3e087b90e82 0x4b405380790f8e 0x8bc02b87cd0ede)))) (q (q (q (w 0x72462c800e8117 0x2414010807716ca 0x4b427d87c30116 0x2dd2010c0570ede) (w 0x31ac0e482391346 0x2b34010857306ca 0x1dbc27d812d0f86 0x2c0a010c057014e)) (q (w 0x4b43e181a50302 0x22e02b876f09f6 0x1f24034848d1371 0xaf405240b58dae) (w 0x1a40d680b5120a 0x1b5c01087c90ede 0x7c0b8402180ae 0x2d9404587430236))) (q (q (w 0x1e427d8021034a 0x1dbc09680a70642 0x3164583401f80ae 0x7c0d4890702fe) (w 0x15c3b784fb025a 0x7c03386d6803f 0x4b462c401f80ae 0x1dbc0e38b070043)) (q (w 0x235a03cc01f00ae 0x2d94053874303ea 0x1e409784fb025a 0x7e02b876f003e) (w 0xfb403cc2ed135d 0x22e5ee841306c6 0x6cc36440a58166 0x2d61808b28814f))))) (q (q (q (q (w 0xb206dc41d088d 0xfdc46f40e1842a 0x96c01640e387ea 0xa94150862e81f7) (w 0x5fe2ca843082bb 0x10240088291032d 0xa5c14c8be08313 0x6862378cce832f)) (q (w 0xb2103c4091829 0x102446642158a76 0x103c01642398022 0x11b4204858a848b) (w 0x78c129425b88de 0x75c1ae84148503 0xa2600889ce83af 0x12fa148c89f0059))) (q (q (w 0x1a2163c15305ee 0x14d40164069805e 0xb5e42e802c85ab 0xb6e1a0833d1369) (w 0x2c2c03a88431065 0x1e7a182c1ad0346 0xc1442643179302 0x1a402b87cd0256)) (q (w 0x7f6003831703fa 0x7f433381f10f3d 0x29220f8c25f18ea 0x59c0f841fd80d2) (w 0x1c441368c9c83e3 0xb2182c8210f3e 0x21343e441f783ee 0x2e4648431780d2)))) (q (q (q (w 0x39a193c06907f2 0xcec2d884431246 0x1a450288791336 0xcf63e087b90e82) (w 0x2dc11fc23f0f41 0xa9a19ec33d0166 0x7c31e84431626 0x1c403687890b52)) (q (w 0xffc3e087b90e82 0x1a446288d10802 0x1a74059823e8683 0x21e42d8834101ce) (w 0xc9c19e80690a4a 0x8fe00887bf0e3a 0x28a193c0691385 0x1a4438433d80d2))) (q (q (w 0xe2e327878e8683 0x21e21ccc58f161d 0x23405143b580d2 0x1a445640a380d2) (w 0xdfe1bf87c887a7 0x7fa1eec4570bd1 0x7b401641ff8a4a 0xf7e2a5802c83db)) (q (w 0xb21f8c5330059 0x115c01644078a6e 0x103e447802c881b 0xa2a20ac52508b9) (w 0x1a4218428b80d2 0x10b6034842c8833 0x15ba218c5470059 0x1a42b4443580d2))))))))) (q (q (q (q (q (q (q (q (w 0x10e6034856a886f 0xb21b7c36f0059 0x1a4283437586ea 0x1176034850088af) (w 0xb2217c069085d 0x14940fd41f383e6 0x7d60fa802c83f7 0x1422143c069050d)) (q (w 0x149422d447980d2 0x1266034899a88b7 0xb224dc9910059 0x1d14016449d8d8a) (w 0x12b629285588943 0x1ae226fc8550059 0x1a42da44eb80d2 0x141e034885e8a03))) (q (q (w 0x1632284c06914c1 0x1a4462451180d2 0x14b603489d68a27 0x1d92299c069136d) (w 0x1a412b453580d2 0x14de50c802c84af 0x2a5229cc5251559 0x178c016453b8a4a)) (q (w 0x10ae215802c8a8f 0x27ba2a5ca0b0059 0x1494537454f80d2 0x1566292867e8aa3) (w 0xb21b9c3730059 0x1a42f7455f8efa 0x15a629285fe8ac3 0xb22b5c06910c5)))) (q (q (q (w 0x292c01641ef83de 0x15be03488668adb 0x2baa2b9c0691485 0x239c016458380d2) (w 0x16560348a048b1b 0xb226cc4d90059 0x2f1c01645b5938e 0x16ee565802c8b73)) (q (w 0x180a2deca9d0059 0x1a44e645bf80d2 0x171e2928b228b8b 0xb22e4c0690c61) (w 0x186401645cf8bbe 0x178e612802c8bbf 0x2b5a2f4c06918ad 0x1a466245ef80d2))) (q (q (w 0x180e0348ce08bff 0x2772303c0691945 0x1a4464461180d2 0x18c6442802c8c33) (w 0xf22108c0690421 0x14945c343c980d2 0x17c603485f08c67 0x1b0a31ec9a50059)) (q (w 0x1a4043464b8a4a 0x193e576802c810f 0xb2307c0690c1d 0x149411b46579506) (w 0x19862928752846f 0xb2062c0690189 0x1254016436786ce 0x10fe292843e892b))))) (q (q (q (q (w 0x27da1a4c0690691 0x1a42b3466780d2 0x122629284888acf 0x2a9a334c9810059) (w 0x1494156466d8a4a 0x19ae034866a855b 0xb233fcc8f0059 0x27440164689943e)) (q (w 0x1ae647c802c8d6f 0x30aa1afc35f0059 0x1a412a46bb80d2 0x131603484c484ab) (w 0xb2360c06918a9 0x1a414742ab8556 0x1b0e0348714851f 0xb2362c0690da1))) (q (q (w 0x1a41464395872a 0x10ee292843a851b 0xb235ac6b50059 0x149454846a78d4e) (w 0xe4629283908d9f 0x2ed22cec5250b39 0x1a403246d180d2 0x8e011802c80cb)) (q (w 0xb22a6c5250a99 0x24c4016418d831a 0xece1d9802c8dc7 0x2ee21dcc0690771) (w 0x1a409f46eb80d2 0x2062928080827f 0x2a200bc069002d 0x1a460d40a980d2)))) (q (q (q (w 0x1c5603488e28e1f 0x335a13fc27f0059 0x25d4016471780d2 0xbae03482ea8e47) (w 0x3c2394c0691119 0xb22078c52500d2 0x149417a42c98a4a 0x62e0c5802c85eb)) (q (w 0xb2292c0691931 0xc8c016419f833e 0x36603480d88647 0xc0205ac0690169) (w 0x312c016406980d2 0x1cc656c802c8603 0xb211fc23f0059 0x6dc09e402d87ba))) (q (q (w 0x6de10b8c16827b 0x24da10bc011088d 0x71c00743dd9096 0x14cc22889148e6b) (w 0x1fc41d687fe8e8b 0x16cc0f18aba8ea7 0x123c5bb475b8a22 0x1d8e32383b48ec3)) (q (w 0x12623b2c34d14bd 0xdb43c8477d87e6 0xe9424c47818f36 0x1e4c11086f48f07) (w 0x1064200878b0e72 0x269c1c485388deb 0x21cc32386f48f3b 0x1c643cf8511076a)))))) (q (q (q (q (q (w 0x77454746f5874a 0x8dc4ac89e10f2e 0x1e6c3c9879d0a26 0x13c40e947b58ab6) (w 0x19ec3da47c3950e 0x1e2c3c9833f0c3a 0x1bd43e183ff0802 0xe9420c83390f36)) (q (w 0xfcc38c83f90f1e 0x1bda1fcc7950f1a 0x163c0e983ff92f6 0x1e543cd86f507f2) (w 0x106419c83f30f1a 0xfe61d28655074a 0xfe433dc5010cb5 0x104429d43f98f06))) (q (q (w 0xee237ac2b505fa 0x15443cd83b989a6 0xd4446386d3087e 0x1e541df83bd1376) (w 0x1e4428086950f1a 0x10f21dec6f707f2 0x1e1c05d86f70b3a 0x19441de878904ca)) (q (w 0x1e343ca878f076a 0x2ee1fc87910e32 0xef61f383890a75 0xfe43c883bf0ded) (w 0x8dc4dd86f687cf 0x1e343ca83e70aa2 0x1e4400880bb0812 0x2cac3c740bb87f2)))) (q (q (q (w 0x1e6425583390c6a 0xd442c483b50b8e 0x1bdc1df80ed0b3a 0x2ec3c687950022) (w 0x9be13780ba846f 0x167c05f88f701cd 0x2f6424c82cb01c6 0xf9e1da86510b62)) (q (w 0xfcc11b87830f21 0x2ec13c878887f3 0xe9411b87808f07 0x1d963b288408f6b) (w 0x30429380a50f1d 0xca40a6861104a2 0x1d943cd893b0f32 0x8c4119853d0a7e))) (q (q (w 0x1ce43c98435086e 0x1e7c3c380bb0f16 0x144c49486ad0c1a 0x14cc49f85110b66) (w 0xe944d584990622 0x8dc3c885010cb6 0x15cc44b81dc814b 0x188c284838108e2)) (q (w 0x1e4c2eb85ab0cf2 0x1ab41d2878b0e72 0x1afa128c4ff0a02 0x94442081ad035e) (w 0x141c11882330f6a 0x29424682d300a6 0x26ac24c83390622 0x1404306865b0f06))))) (q (q (q (q (w 0x8dc3c883a50f3e 0x1062029c3f904de 0x21cc28840a58cb6 0xb4e1b183f084a3) (w 0x1e3400884170ded 0x3b437b43298f2a 0xfc420e821687e3 0xbb45cd4217846e)) (q (w 0x330405143f98816 0x1b4c3c6879503fa 0x99e13383f10652 0x1f52194c8650a65) (w 0xfcc20488d9085e 0x105e1f9853487e3 0x2b221aca7714e5 0x56c1ab443798f2))) (q (q (w 0x2e4193450989ea 0x11d424487c48a4f 0x18d4246813d08a6 0x14441da83410bee) (w 0xd1c3b784ff05ca 0x3324369413d8dae 0x1e3413381b70e32 0xd0c1e944758f2a)) (q (w 0x1c437b84750f22 0x1e5c3cd876b0586 0x163c27b84f109f2 0xb6422a43d38f0e) (w 0xeac1da85950c6a 0x1e2c3c9856b074e 0x115625a83430796 0x18e40368649054d)))) (q (q (q (w 0x188c46f85d50b52 0x14dc21a82ba854f 0x1e34206861709ba 0xcec15344358f2a) (w 0x1e7c46d849f0442 0xf2c3c587390f26 0xa9e1da88a7084e 0xa9c362838113fd)) (q (w 0x191c213879f11b6 0x2292153c3b5114e 0x13742de84311526 0x10d43cb82a70913) (w 0x1e543c684550f36 0x331a153c3d30f0e 0x22e4306828714da 0x17342e581b9037a))) (q (q (w 0x12ac3c487370d76 0xe6c0db80f70da6 0x1bdc3ca878d0f26 0x99c38c80b70846) (w 0x11d43cd41bd8f0e 0xa9c3c88423037a 0xb8a0dec6f70f0e 0x25ca153c4230812)) (q (w 0x18f416a82e386ea 0x1e441a1865d0a7a 0x178c3cf8373054e 0xe7c37b87950f36) (w 0x1e5c26f848d081a 0xa9e0de82bd0586 0x6840038af50265 0xdbc16b863d0b76))))))) (q (q (q (q (q (q (w 0xa9c30b84a50576 0xb0c3cb840d09be 0x1e543c681bd057a 0xce42b541bd87a6) (w 0x8dc3c883a5054f 0x1e343ca83fe85ab 0xfcc0e9866085af 0x13cc2b583390932)) (q (w 0x8dc3c8836d0f36 0xdec3ce4373874a 0xdf415d889b078a 0x1e4c1b982d70a8a) (w 0x1e3c3ca878d0f16 0xc441f980bb01ae 0x1b4c1b6879b0932 0x1e441d2856b068a))) (q (q (w 0xcfc2b5439b846e 0x8dc3c883a50736 0x1e543c683cb150e 0x1e7c1f385648737) (w 0x1e3c28982d711a2 0x1e2c39c8793074a 0x14821e9c2370f22 0xe6c0e789210962)) (q (w 0xdb41a2879b0da6 0xf4c029858f06f6 0xb543c883a50ad6 0x14e11b82d7078a) (w 0x237c2cf806b1105 0x126455a83f50596 0x16c428988d10ad6 0xdcc3cb42d5876a)))) (q (q (q (w 0x1e645e882ed0bd2 0xb543c786f50a76 0xe945ea826f0f0e 0x1e443c587390f26) (w 0xc2415a82af046e 0x14c05d84210ed6 0x51e0e7814685ab 0xb9c06380cb0e75)) (q (w 0x1b4c0e780e900ba 0xfcc1b683450f36 0xe942b583390932 0xabc1e182d50176) (w 0x8dc3c88053056a 0x237c2ba8cd880bb 0x1bac1fa80c10596 0x23c402e878f0aca))) (q (q (w 0x144c296856b11a2 0x1ce43c983a50932 0xc2411b87910f16 0x14e137878700a6) (w 0x7ea02ec2bd08a5 0x11ac17040bb841e 0xeac4d041fb8566 0x2abc0af841484df)) (q (w 0x2c0c2c781a9034a 0x11a40fd41a5825a 0xace359801e83f7 0x6962c781fb0349) (w 0x2efc4fd821906c9 0x2ec453a42b58392 0x1ffa0fdc1fb047a 0x105c46742d5883e))))) (q (q (q (q (w 0x11b42348675102a 0x148c1ae893285af 0x47408f81ad0366 0x6d440c846d08d6) (w 0x11bc248870685c3 0x16d41b582d685cf 0x16d216bc46908de 0x2f7c234846f0a9e)) (q (w 0x192a1b2c11f023a 0xadc01a806b0412 0x5e40ac420988da 0x188c2f682091912) (w 0x206428185930626 0x1f5c22f88150bf6 0x11a423785b5049a 0x15cc2b1828a82b3))) (q (q (w 0xea41d7815908a2 0xb5c06f82e106ca 0x14042d785f30c1a 0x16d4008836b0a66) (w 0x1fd4583846f08d2 0x4745ef82e71042 0x8bc3194159823e 0x18340c782e10516)) (q (w 0x47408f8b070a02 0xa2e27c84cc8413 0x205215bc33908b9 0x82406f828b0eba) (w 0x23c40a48cd905da 0x304236852d0c22 0x5640c3836b0f5a 0x33a440a41598fea)))) (q (q (q (w 0x121424384f7057a 0x11a4038819d0246 0x14cc2f988ab08d6 0x5643b680df05c2) (w 0x47c583846b08d2 0x1de20acc7f5023a 0x5660ac811d023e 0x5620c3c22f0519)) (q (w 0xe944ff415984b6 0x96e11781988413 0x11ac16e89850b29 0x200c46783f308da) (w 0x47408f8b0702b2 0x200c62788ce823b 0x196c08e881902b2 0x15c3ca411d8a02))) (q (q (w 0x102c466411d823a 0x8e41a8411f9196 0x3bc0194159823a 0xa2e2118a348067) (w 0xa363df849f0f99 0xaea03dc11d00f5 0x47446342bb823a 0xb5e08e88d8857b)) (q (w 0x4a170c11d1375 0x4740074013823a 0x2608e8008801f 0x1d1a173c11d12d5) (w 0x4745434313823a 0xdce08e854686cb 0x1d521cdc11d12f5 0x47455c43c5823a)))))) (q (q (q (q (q (w 0xffe08e8b3687a7 0x7a220bc11d1605 0x4745c541e9823a 0x37608e80dc883f) (w 0x171a21ac11d0b79 0x47460b4453823a 0x117e08e8cb888ab 0x2ef2234c11d1939)) (q (w 0x47466e446b823a 0xe4e08e839288db 0x256a022c11d0089 0x4741ad446f823a) (w 0x11d608e851686b7 0x2d5a242c11d13c9 0x4742024487823a 0x33608e80cc880b))) (q (q (w 0xd7a18dc11d0635 0x4740ed435f823a 0xd4608e835083b7 0x2e8207ec11d01f9) (w 0x4745b74491823a 0xe4608e8390894b 0x59226fc11d0b39 0x4743714165823a)) (q (w 0xece08e83b28a2f 0x189a1acc11d06b1 0x4742854523823a 0x9fe08e827e8a17) (w 0x1622a3c11d0e45 0x47404d4059823a 0xe5e08e83968137 0x9120dbc11d036d)))) (q (q (q (w 0x4741cc4245823a 0x62608e81888733 0xfc22b1c11d0e69 0x47424443f1823a) (w 0x47608e82b48913 0x62a03dc4f100f5 0x37215ac3a507e6 0x2f822b2c11b047a)) (q (w 0xa6414b85f50c6a 0x9944f887b88aeb 0x15d62ba88870f46 0x65e1da8635032d) (w 0xa6406f814f0d81 0x69a2c9c7a3053a 0x1b0431a814914b2 0xa7414c8297076a))) (q (q (w 0x108c27587ce834f 0x16d60cb87708b3b 0x11dc19883770971 0x14cc4ac88ab127e) (w 0xa7414c82970a26 0xa6414b84ea86ef 0x1a441c45bb8536 0xba22dec299052e)) (q (w 0x16fa174c29b052e 0xfac3d181e10166 0x1034211849b042a 0xbf40b145c78f16) (w 0x38416f80230576 0x13dc14a860b0262 0x8e3c5840d0cae 0x8c18186091735))))) (q (q (q (q (w 0x103427b85c706de 0x1c42ba40238812 0x1e2c02b87b9036a 0x38601187e10ee2) (w 0x1f940b282b10489 0x8c211829501c2 0xa5c3b183a28047 0x8c1d280e18536)) (q (w 0x8e2118b6b0812 0xd1c36c83510df9 0x1a6433986350662 0xa7414a8299052e) (w 0x4c62118c010fca 0x102424e84d30b01 0x1a04352878a848b 0x1f7409887ed048a))) (q (q (w 0x16d42118b1d0046 0x1bf466687ec8047 0x1e2c0f980e1075a 0x8c2de87d281c3) (w 0x3842c941318fca 0x1f4c2fd8c010fc2 0x30d2070c1310046 0x2e7c268424589c2)) (q (w 0x163c122846b048a 0xa561bd86fc848b 0xe943ee876313fd 0x1e2c14d854b005a) (w 0x1a340fa860a805b 0xc0c37e8243199a 0x38414a802d048a 0x2b32016c1310f16)))) (q (q (q (w 0x69c3ee81c903f6 0x1e2c14a858f06ee 0x38401687e10262 0x1f4c3b182e8805b) (w 0xb43f640238046 0x16ec3e740238046 0x2b7c29640238046 0x8e011829b053a)) (q (w 0x21fa016c1a11999 0x8c28981e112b2 0xa7414b80238fba 0x27d436c40e18f16) (w 0x20e41a280610fca 0xa6414b8331066e 0x1e2c09687d300d2 0x3840cb877109f6))) (q (q (w 0x16745b585b480d3 0x1a414d8299052e 0x1e2c14e82970046 0x204406781088047) (w 0x1a6095816902ba 0x1112070c4f70265 0x2fc07341098022 0x259c360413180da)) (q (w 0x121c28f4197896a 0x9160e38b34834f 0x1eca14ac7370dc9 0x155c15d4297992e) (w 0xa6e205844c8533 0x59c4a287770809 0x109c212429d89f2 0xb7e2c788e48563)))))))) (q (q (q (q (q (q (q (w 0x19fa174c22b0ded 0x6c453443038abe 0x4321a3c17d036a 0x276a086c5010c1a) (w 0xdde269858512fa 0x362125c24b1685 0x159400440d98382 0xdc16c892a889b)) (q (w 0x26842e283d107ae 0x8c1b583af0752 0xb745898cac806f 0x72417685331156) (w 0x163c12081ad186e 0x41c5d6875687a3 0xf6434441018202 0xac41e8869b0316))) (q (q (w 0x41e1d28427003a 0x41c158c3010ef1 0x2dc0fe4107874a 0x108c3d487250dbe) (w 0x5fe1d6817e8603 0xc021e8c251004d 0x6621e8c3d1093e 0x15c36b8187830e)) (q (w 0xd1436a80b70da6 0xf4618083d116f2 0x322c49981c91535 0x16dc01443d78b1e) (w 0x1fc03e85a30286 0x19c39b8319017a 0x1c6c38986cb0a8a 0x170443983cb0e4e)))) (q (q (q (w 0xe9c1d5842f0a22 0xa601183010832 0x1b436686e10c85 0x8c05b869d0e6e) (w 0x110c0338a2080fb 0x1f43d586d50e7a 0x10bc01484010046 0x144443983010832)) (q (w 0xe6c16b81d28053 0xd141eb86db0782 0x163c014833918f6 0xf441808423003a) (w 0x1a7437c40298cf6 0x94401486ef00ce 0x61a03ec0290d92 0x22434e407f816e))) (q (q (w 0x18442d881ad0292 0x22605b83b505ba 0x10a407182cd0169 0x4421240b58046) (w 0x74e125850a8287 0x22125c023142d 0x64c34e430184d2 0xc5c30885b10633)) (q (w 0xf4639787b3076a 0x1c1ebc18f12dd 0x7542f344018126 0x18342e5869d00c2) (w 0x8bc10c8491050e 0x1f243558227045a 0x100406f422d80ae 0x195c34d8407045a))))) (q (q (q (q (w 0x1ecc04a80930166 0x24e063872f019e 0x5d40a081150d39 0x143c18b85b103c6) (w 0x1d7c1da85bf0c22 0x8c39787b3102e 0x2cc02b8093012b 0x24e3cd80c7019e)) (q (w 0x133a08ac423036d 0xed42d8869d00e2 0x31c39780cf0f66 0xc9c06f41b78126) (w 0x22400f879a845b 0x1cbc04981b7064e 0x2cc06780c70f66 0xa1c0a08c388127))) (q (q (w 0x31e30a85b31082 0x1024404834f0931 0x24c1f583f30522 0x5061ba879b03ea) (w 0xbb426386c11055 0x113c0a4858707de 0x103c10a81f7080e 0x24c0068015000e)) (q (w 0x1b1441941b786ea 0xc5e1f984231012 0x2c2200c3750521 0xc1c25f84b90612) (w 0x14cc49f800d05da 0xc5c1f743098046 0x24c41584010612 0x196c22781b70f66)))) (q (q (q (w 0x5041ba82150a02 0x8bc111879a836f 0xa44419834f0a0e 0x20943bd847d0246) (w 0x14cc43281b7081a 0x854203844f0a7a 0x5060a0842306ea 0x5060a081f50f35)) (q (w 0x6de1bd8243095d 0x4b40e383210d61 0x88e2c7800d034a 0xfcc02d80e90101) (w 0x127c24c872f0cde 0x984419834f00fe 0x1f243d9870d036e 0x1e6c02b864d03d6))) (q (q (w 0x540a084231012 0x16fa006c007001a 0x2f7202dc7b315e2 0x78402d80970126) (w 0x2ee05d81408103 0x117a006c00d0101 0x2bc404a40818126 0x24bc62f85ee812b)) (q (w 0x7ae01185330be6 0x14ac22882bf1055 0x209422d852d02a2 0x1c341bd81a10446) (w 0x14f410981e10282 0x3604080bb001a 0x25c0068bdd00b5 0x36040809303c2)))))) (q (q (q (q (q (w 0x254368809d0131 0x340a080810126 0x90c63b883280b7 0x15c11387c9045e) (w 0x363cd870d001a 0x191c19883cd13fd 0x20943bd83b50c6a 0x1ba403386ea8127)) (q (w 0x15c0c387c8812f 0x325c3d9800d0ae2 0x2ee11782868133 0x2643cd41418c1a) (w 0xbcc52d89f88133 0x163424085b88343 0x88e1f985fe8427 0xa0a5c0230295))) (q (q (w 0x8c2d340038046 0xafe01185a884c3 0x1512184c0231461 0x8c30e43178046) (w 0xf3601188de86f7 0x167a200c0230c45 0x8c2d144198046 0x11f60118a8a8853)) (q (w 0x1752243c0230c55 0x8c0aa44c78046 0x496011812482ab 0x330a270c02317f1) (w 0x8c510450b8046 0xf2601183c88a1f 0x952058c0230161 0x8c22142558046)))) (q (q (q (w 0x130601184c08887 0x4fa147c023051d 0x8c00b413f8046 0x38e01180e2802f) (w 0x30a011c02307cd 0x442c440c38022 0x1516008898687cf 0xaca0c4c2390311)) (q (w 0x13e40ea42b380ae 0x73600881cc83ab 0x1102229c23908a5 0x15c0cf444180ae) (w 0x90627c8240833f 0x1a722a5cbdb167d 0x155e3d0871d04a2 0x18422afc7150d95))) (q (q (w 0x123434f4565816e 0xc5a2bac57f0456 0x26ac16c83ab074e 0x196c29988ab0b2a) (w 0x10641e645818a02 0x12e40bc81548b0b 0x2dda2c3c2f313f2 0x2cc19343298652)) (q (w 0x11f416c84428b13 0x1f2446e86d68b27 0x18342cd459d8f8a 0xc9a2cfc5010b37) (w 0x50411545a38182 0x1d402a41418a02 0xb0c48d80e68b4f 0x26a412945a9866e))))) (q (q (q (q (w 0x2bc41e845b5850e 0x27fc29e82d287a3 0x10a42f042d38d5e 0x136c5ac45b7824e) (w 0x8c42a1843908e6 0x1064092868b079a 0x196221cc533127e 0x2ac057809d0056)) (q (w 0x258c3e3409d81d2 0x2be5cf855c8157 0x58a070c16701c1 0x1e341b8817309ee) (w 0x42c150829f021e 0x5ce2c4895082c7 0x13dc150810f1141 0x19640da85ee88e7))) (q (q (w 0x15c3a1814908e6 0x13dc245812301be 0x43c14f837102de 0x58a0b7c1810216) (w 0x56c248418184d2 0x4ce14f81330916 0x38409984fb1315 0x5bc085829f021e)) (q (w 0x852070c18102c6 0x42c08782a304b2 0x13c445986588267 0x1f420b1c0570e86) (w 0x114425f82f302e6 0x17cc2c781630d26 0x1e343128533127e 0x42c070813301be)))) (q (q (q (w 0x272c46041638292 0x1f44466823907e6 0xed436088a705e6 0x13d4349865908a2) (w 0x524099816302ba 0x163c07086250216 0x58c27c8b0082c7 0x1bca0b1c163151a)) (q (w 0x58c2c88011003a 0x110c05f82be82df 0x16542b580e707ee 0x268205fc3b50b62) (w 0xdac27583ab074e 0x18420b9c2c30a9e 0x59c0c0c73f0182 0x14cc49f804f0fc6))) (q (q (w 0x18940b7810b0292 0x60212cc74d01c2 0x9643a681490266 0x72c09b81a88267) (w 0x9741f7418180ae 0x12f212cc2a10546 0xce419587e7011e 0x9641f983f11396)) (q (w 0xed429988a7127e 0x230434982a90292 0x19c36d815d0472 0x42c099816302de) (w 0xeb428e8086811f 0x1fbc258822f0d7a 0x3334113885701fa 0x95c3c681e10dfe))))))) (q (q (q (q (w 0x58c08582a90292 0x23c07280e10e7e 0x8e6091856e810f 0x47e211811f12a1) (w 0x4cc04780870faa 0x104c5c640878216 0x13a40b8408f919a 0x1b6c45081cf0a3e)) (q (w 0xce41a183450fce 0x1894150810f0986 0x21c0b7816301c2 0x386085811f1182) (w 0x382099ca6b12a1 0x110a070c3b50c6a 0x10bc24c833b0a1e 0x9641f984130cc6))) (q (q (w 0x16c4043861f01fe 0x42c07083b5114e 0x1f54211813281c3 0x21c1da85b101c2) (w 0xb0c2e240878216 0x3fe1d2856a81c3 0xcec199830d0b29 0x1e82085c3b50c6a)) (q (w 0x38a099c7bd0182 0xcc416681638832 0xafa0b7c131079e 0xb743df4257807e) (w 0x864106840684b3 0x86613181da841b 0x3f60d480fd0355 0xbea166c36d0e19)))) (q (q (q (w 0x1e62001c0030c52 0xfc36042fb80ae 0x1414381403d807a 0x9f4377430d89fe) (w 0xf3e1cf847c8667 0x165431a83330a16 0x1bc4382830d076a 0x3aa186c7030756)) (q (w 0x9f4136895f17a6 0x1c3413b84e90dee 0x2d7c2aa858f061a 0xc365af85551766) (w 0x1be2199c36b0c75 0x2cc328833308be 0xcce3808567076a 0xfc64e98b151765))) (q (q (w 0xb5c25485050b29 0xfcc2bc86ff0666 0x2d7c381830d07e2 0x88c1f84333874a) (w 0x2d7c1d28703061a 0xff41ca42238df2 0xfdc111870087ef 0xc341d283f10666)) (q (w 0x249434d422396be 0xa4410684a7078a 0x88c1ec83db05ae 0x15f41f88333072a) (w 0xe942c7830d0af2 0x37a106c6ff16be 0x129c16b422382b6 0x148c18b0d72))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8486502173637977514081),(1,3911115109379363586058),(4,12081004679),(6,131956093378672),(7,12081004683),(8,1843423),(9,12081004691),(11,710607809274381360723245899802),(14,123160269013145),(15,127005874454574),(16,127005875413167),(17,299616249814161661053811351586),(18,747675612596985927),(19,10552654625477481431160),(20,8228234247457905778832),(22,1121531009671987353),(23,193),(24,8892402597006006100102),(25,8302034752697594519697),(27,7018540703383969845598863781052450),(30,58830448975883),(32,247610677356250354299502420008),(33,119859250954267),(34,72845861093901949281116299),(35,589325654546643882297691291803),(39,13355960682153648021546),(41,14564114547),(42,1085463728604979342),(43,1581239),(44,9187523495984113295513),(45,594277414629845288768240484402),(46,1504311684532150286),(47,886440030163260558101455970394),(50,35737282232337),(52,71032730817071915745009831),(55,66499000725603519040667782),(60,7505387883296789250697935456788507),(61,1085496717980836020),(62,1004423125910388880),(63,100609676501021),(64,1080984319642722416),(65,183626025934862),(66,792729752825872427),(67,986382336437338246),(68,122599909056541),(69,503678055113035390572941681966875486412827),(70,119859251167259),(71,122060489121978),(72,864749958434512922),(73,72544035183605948539928656),(74,8855301948774091219056),(75,1080943082923057211),(76,16107331696),(77,73753367399121826289828016),(78,594276507640350690315997364336),(80,71939720181063231424790567),(81,119859251167376),(82,226505905602640),(83,684626312559992879),(84,111230030909170938604486760),(85,8633941019883402027051),(87,1071985917487906988),(88,4132561623699295789099),(90,117269752556264099083411545),(93,21476352065),(95,3689785713938913312782),(97,123709554925713),(98,74961887318280648151580769),(99,130870426281328114764447786),(100,15975961337305821478959),(102,986391135013650589),(104,986391134678147211),(105,102265051635847),(106,1288149352410480687),(108,4169432573506874384398),(109,1013431976445870237),(110,102816686727340),(111,1425454),(112,6912819214),(113,14315123814493904920648),(117,1121528810715930797),(120,8634112174264918368306),(125,1121525514999611506),(126,1071955679106089102),(127,14563418192),(128,24026857507),(130,203417369329699),(131,5050889511132036023468452597211225),(132,123709823844560),(133,6510190606),(134,131953609678895),(135,124804368777350),(136,1504313883556110433),(138,1013430325701976209),(139,873793445264703622),(140,873797843311214726),(142,9187564043225642967215),(143,123709756563642),(144,13087703212),(146,31133529438104465258635274),(147,161631296618535),(148,161635054714919),(151,1040428282691068039),(152,19193880587),(153,981890284365807643),(154,8191178623677325320289),(155,126456052375686),(157,1612345298024603689),(158,4016392523092514450817533532962830),(159,123323420558933361764605981),(160,12282282049),(161,1827034),(163,9187564043224904753297),(165,3948053620327037886504),(168,3416435),(170,261234070108069898),(171,10994736874783114616842),(172,123709756219537),(174,129205704024239),(177,30226724577600826977304586),(178,72846082657526906116276418),(180,1058470171944280203),(181,1071953480082612263),(182,1085496717980680366),(183,55501069840784209811181177627587395611),(184,1053944578930204810),(185,4243215062696907726882),(187,75264524673638464296337584),(189,1630361895557537869),(191,193522167455824),(192,71939572638635287370645638),(195,100609676501018),(196,132506252435616),(197,136903963377778),(198,136903963025522),(203,69520318695538267999698986),(204,532536),(207,9187496483181703692402),(208,110025605532102609328627788),(210,69823694154859408967196787),(211,72846562344926566835159185),(219,75264635363105157200404633),(222,1058466321439047794),(225,2271877479334687806636249575604240),(230,123708548292761),(232,8634112156672665083962),(233,1085498367852429530),(234,1058442131310518414),(235,596759038323855101889428586641),(236,508966138030858287),(237,981890834189615260),(238,1053968768856645731),(239,69521499773588983699030169),(242,30226576990133040641015836),(243,235852156977199),(244,102816619585708),(245,2170465435245807330168779493916706),(246,100617462112370),(247,1121520564580032626),(248,9150643509288452178040),(249,102816619585650),(250,100617327632498),(251,842266599142613106),(252,837769598330101906),(253,9187550532424680530092),(254,213009),(255,837768498751094899),(258,15053083657681976754216),(259,123709756686490),(260,188031051817042),(262,123160268832857),(264,436899197002948622),(265,9187518981388295790706),(266,124258908258418),(267,123707273224307),(268,119859720970396),(270,34760307036575886028849162),(272,193522167455817),(273,102815948431406),(278,1425434),(282,14765416620),(283,123709622239347),(284,752164366870962246),(287,1004408280489803840),(288,8671005642625155195053),(290,6457139642003507781767),(291,1071985915743019023),(293,3689727158896816308234),(296,287),(298,32342455289247040335527962),(299,224855161323547),(300,123158187999280),(301,1515585),(304,27179368458),(307,15100985501),(309,1932107468168167494),(311,30226724568592529016578082),(319,9187473956388212244594),(320,1414193508872790042),(321,8892344075500490194960),(322,1558308699096301627),(323,21475369016),(324,15772475617),(325,1013430326641533073),(326,1117015865775751232),(327,3689785713937504026653),(328,9187519000632299634802),(329,7583834129),(330,1288155946929668122),(331,16107044922),(332,9187582042779671871669),(333,8302021240248908120221),(334,1058448728514576526),(339,14026547288),(341,14094344306),(342,8634089656822980509811),(344,9187451426293970837618),(345,1040454674191671360),(346,136896848830553),(347,1657439569421631592),(348,1288149352678916110),(349,116561924391106),(350,123709890822338),(351,27447803914),(354,1071983720075149455),(355,1630361895557357579),(356,203424281813093),(358,131951596675160),(361,931034281038656337069954883672),(362,104581233963576680732516378),(363,121510733349058),(364,183624683593798),(365,34155844162801217355137034),(366,532528),(367,8670974120176542671014),(368,1013429226861772953),(369,8080624266072955445362),(370,1080969473349263407),(371,9187541518629631230146),(372,12349391000),(373,12987624847057982636112),(378,837770147750010995),(380,1558304301049856011),(381,15705055338),(384,12550766727),(385,1121520566660702322),(386,16644530296),(387,128656552321162),(388,61146942257474661218891842470466420808),(393,75264487762129319485833410),(394,1071953480081825807),(395,30226576990133590396829724),(396,10551803349481067733021),(397,8892344075502973329561),(398,3506368),(399,8892375601248845799566),(400,9866182799),(401,1017933375104016498),(402,8633918500243380584595),(403,385050),(404,517972787999858726),(414,12214992922),(416,62129386946608),(419,32946032782360415232712738),(420,193520556793933),(421,136349106503695),(423,1117024664016519257),(424,123708078497937),(425,2351296),(426,6825804267362915459119),(427,8781686107067412504746),(428,75263934305749616066535569),(429,75264524664624116739358865),(431,9187397389696317464690),(432,62126769504303),(434,1085496717376848066),(435,8634076146574324047986),(438,7584096344),(439,120410819158130),(440,1040455772025577647),(441,9187564036628237844594),(442,120410684416114),(443,13577925164861922091105),(444,199027308847139),(445,1824012830304206920),(447,886437612163876186140134916160),(450,1558304301117038618),(453,8855491117552371990672),(455,1414190210337841178),(456,74055008486149284502438003),(457,1532043),(459,616562149832817967101484728465),(460,127008559759532),(461,1121515617918664857),(464,1085496717980688559),(473,1121520566794616946),(474,428),(476,1657454962584068113),(478,8191345281056149946483),(482,12081062060),(483,74961702850853658038632600),(484,36574212409954727766007896),(486,1747451636638908488),(487,1842155872009715746),(488,8855301948774091194415),(489,8191340772507579334810),(491,1035928531555631151),(494,911198830801367131686361899025),(495,136905640812658),(499,123709018054809),(508,1013430323218956363),(509,262473513392659557448776220682),(510,1859771),(511,1013426478418247825),(512,1837523629186318408),(514,1071955679106138254),(518,129208120270962),(519,7158178972145177116786),(522,15705333875),(523,1071955679173271724),(524,26105626634),(525,435807790716356108556700885127),(527,74962293209700666021634215),(532,26374062090),(533,1099002568523808882),(534,193520556802136),(536,16712114290),(537,827011049705990156308127129614),(538,9187541518629362745458),(539,70427898814738445961920646),(540,2304963846643437458465936362296058726996964250543892742154),(541,70730646814484620961644594),(542,12766200861178796597274),(543,1117025213840203891),(544,1288153201439416379),(545,1837523630058840140),(550,1121499123834781831),(553,9150598490883357876339),(554,8302034753245873905809),(555,1657386792527724592),(556,842273192386732123),(557,15436898419),(558,1657386792527921232),(564,102816619528345),(565,12081004715),(566,101167352152236),(567,1013431426891710658),(570,8892389096105144869006),(572,1657386792259289136),(574,1842155871405654050),(575,113648177664763679797346360),(577,614087780911395617997314596928),(578,1121498023584948377),(579,100949217111485407524651042),(580,9187564045424867688562),(584,12081004711),(586,107214867447922),(588,6510313560),(589,1017928977057505394),(590,136905037152370),(591,8120967248),(592,1080992568530608242),(594,8302021228151058964634),(597,12214992911),(598,1117022464725647475),(599,9187577558970179969199),(601,9150666055327894225062),(603,8121098337),(608,1837530777085706321),(609,183625354706958),(610,117277610963816738915106833),(611,224854087581723),(615,15503966254),(620,102816686727282),(621,1639371844329504812),(623,8670983143869679607923),(624,213858971303963),(629,50033282596934),(630,67103500542408130997485714),(631,1099010266179010769),(640,413),(641,13577348635934797389872),(643,66528238829624),(644,72846266976328511858794669),(645,15052993577442286829597),(646,1117024664016584792),(648,432),(649,420),(650,8855270421928506237040),(651,136901278662770),(652,3408064),(653,9150638968851158327395),(657,1085466478256726191),(658,238048629874705),(659,6107291677),(662,416),(664,1058442131310518411),(665,424),(666,58830046847058),(667,129757070663794),(668,70730351792736862534729843),(669,8191345281055814402163),(674,123709823721632),(675,8671010165468115255410),(676,981890284366463040),(677,71939720181063231424790663),(678,8191340768106445422707),(679,63228831555672),(680,1117022464725688435),(683,864793393506025486),(684,1117025213504659571),(686,1071985919098699956),(687,702640711069458460),(688,292760367212609550),(689,810745251450986635),(690,3959767069),(691,63228093358106),(692,837770147146121331),(693,6510280784),(694,68312389324404028293038194),(695,517972787932479526),(696,1080983769819512859),(697,63779392733266),(698,886440331730425490280893210727),(704,30226724564083980647276572),(705,1657386792259026961),(706,3689727158896883417098),(707,109411734719758509309018122),(710,136904365719666),(713,826974172967211623360617824290),(714,6510313552),(715,1441218405574451217),(716,13651613032277540233298),(717,1855610052351500353),(718,12323506031605272674368),(719,127005874856001),(720,71939720181062681064751242),(721,6107389999),(722,14315123789751604543522),(723,1085463728604979335),(724,100955858511361877297676302),(725,15089887040847405711394),(726,7158160958848662446218),(727,3481969),(728,3514655),(729,3547451),(730,96725650948698619211374618),(731,207187575709122570),(732,136904768422002),(735,3959832602),(737,166029410197518),(740,58827831918639),(741,3383583),(743,136903694680178),(745,1080966171660525626),(748,9187564043226314096814),(749,72846414644858892733243558),(750,134156593627341),(751,1121520564311597170),(760,119857236893710),(761,3481903),(763,3547439),(764,1121528264047395029),(765,16175161566),(766,117269494144196338226946082),(767,53332488708155),(768,1117015864971198553),(769,206716307021912),(770,1612416770911297606),(771,53332421484570),(775,74962256289212361784475745),(776,3959767066),(778,3547457),(779,1085496717980950733),(780,292760367212576782),(781,3318109),(784,1286202),(786,1035908187906162790),(790,75264635322574957228515506),(791,1058470170803527855),(792,15168086130),(794,3514703),(799,11142914389993918423082),(800,8634112177563386011744),(802,6774587281134563412350251209130054),(803,3514711),(807,1121528264047132786),(808,3514715),(809,119859652853787),(810,193521630584920),(811,1017933924591100018),(812,1080944184179867760),(816,1117025213437550707),(819,29058670640),(820,842273747041992818),(821,15975704562301630013454),(822,70730351788197524349730931),(823,131956428898385),(824,8781492448984833335435),(831,1121520566660661362),(832,3416427),(833,1121523865665069209),(834,1013416031379906705),(835,136904701403248),(836,136904365981810),(838,101167352111239),(840,4036587345214876296287292840751223722029154338),(843,1117015865373171770),(844,13208413754460270772294),(845,15705358563),(846,157234122432526),(848,1540357528612438098),(849,1288115265535959054),(851,102816619380850),(852,1581208),(853,16040878255),(855,13872496542763753201752),(858,56524034345510701504708722),(859,16376160370),(860,136904768684146),(864,58830449360938),(865,58830785044560),(866,193522167455836),(867,16175128798),(871,6899902032168378056819),(872,63779392602162),(885,6107389966),(890,1058467972921270387),(903,11878801464),(906,4362461201),(907,58827831894042),(911,15033671776),(916,4464621025927287545903),(920,100617461899378),(923,19193348113),(925,100065357152390),(929,864771402066083904),(930,517973337956999210),(932,102266662387770),(936,100617461899411),(937,1117015867520663641),(940,175929444278319),(941,517972784979550255),(942,1558304301049856059),(944,108203325485551235583762470),(948,8302034751047320739985),(950,1044962122311065775),(953,1639371844329545772),(954,122105197422654854925770786),(956,12215287980),(957,131956831289415),(958,14831853656),(959,1508732266602643470),(960,131956429209688),(962,123709756670112),(1004,1058470169796796589),(1053,100954456603869159950467142),(1054,100617260679225),(1055,196819561537571),(1056,21475369008),(1059,1121528264047124661),(1061,9150621011627119288416),(1065,1008908577555570715),(1068,1035947773545725979),(1074,3481959),(1077,1080983763846643793),(1078,131957033582792),(1081,3547423),(1083,8855419025868775497821),(1092,9150666047628291735610),(1096,1080959577744744497),(1097,10552546536331604877359),(1099,132506923630800),(1101,1085494517279613073),(1104,1085498367852429514),(1107,3514721),(1109,3481935),(1114,15033966688),(1117,136903694672053),(1120,1008886590141939808),(1128,3449175),(1130,8781442908839042203787),(1131,127005875388591),(1133,136354475720793),(1134,183626025984017),(1141,3383631),(1142,508960090112999438),(1143,9150639005139001606187),(1152,9150666051479267631279),(1158,130857387450534),(1159,13208413754460270542886),(1161,1008926173768187931),(1163,11677868097),(1164,9150670558927857172656),(1165,1035930179346415643),(1172,3449203),(1175,11142315338119445266446),(1177,98967590404112),(1179,1657386792259166225),(1181,134156593750236),(1183,3481963),(1186,130853629173902),(1192,122060489121946),(1193,1612416766616289350),(1196,3449191),(1203,8634112159971199967296),(1208,106115020226720),(1215,1008908579233275962),(1223,8634076146023963771018),(1227,183632468197390),(1230,1504264404861722698),(1231,8633918497494601515146),(1235,8634076146574324023500),(1237,1585320401054597185),(1246,1085498363892015185),(1253,193521630584924),(1255,15772475614),(1257,16711876789),(1258,1099010266179010764),(1261,1657386792527921249),(1268,132506923376816),(1272,7583834159),(1279,188023401283666),(1280,136901479940249),(1293,1085498367650693201),(1297,28723388481),(1307,1013431975707648145),(1309,960678044181140015910979174434),(1323,132507124760749),(1329,136904768413877),(1330,1630361895557636173),(1332,33853944681719847509622818),(1342,8892402627796627103889),(1356,1558308700170182715),(1360,1504313883556061273),(1362,999920078253408331),(1368,1071952929991278631),(1370,1540294300586934342),(1373,1414189110826254383),(1377,9150670557278186627245),(1382,127005942538415),(1400,1080966175620202523),(1401,1008892084880891931),(1402,1085496717980590253),(1404,1504264404458881038),(1405,12323506031599903391758),(1411,105565197271104),(1412,100617260753031),(1414,102816283992218),(1417,126456722677824),(1418,16376365229),(1419,1540297599927197778),(1420,1117025214175502509),(1421,129207784300717),(1422,15772401839),(1423,183623811121199),(1428,1504261105521393734),(1437,8670969634721742692491),(1438,1067475718978773158),(1439,71939720181063231424790694),(1444,70730462473201304657821890),(1452,13355929156955920621615),(1453,100953497278563250831335471),(1456,196823789404263),(1458,1071953480082833547),(1461,15503966383),(1462,131953609941073),(1467,13208386729564038815782),(1471,487324397251949798099251438078850222309415),(1479,30225064158939169960550434),(1481,864770300876300352),(1483,136351522848888),(1484,127008694296751),(1486,183628039250000),(1487,15235186860),(1490,13872496542763753201720),(1494,196819494387750),(1497,12081004696),(1503,1121528813870317752),(1504,119857236893723),(1505,1288149350664855566),(1509,1008926170479853643),(1511,132506923581610),(1515,123157383315552),(1516,66526963761232),(1518,999919527893639322),(1519,126455918198886),(1521,183625354657839),(1522,1071952930192834726),(1527,1504258906900275214),(1536,16175055023),(1538,16175054894),(1539,6510092336),(1542,6510092344),(1550,1117024657036812335),(1551,891425031574052344718489354278),(1552,1080995317913796655),(1558,132506923434160),(1559,8892344075504718160017),(1565,12415934529),(1567,71939831077705953421156391),(1574,15772401710),(1575,193528878473313),(1577,1121523314298642585),(1580,12282405030),(1582,157236270161967),(1585,58829979476015),(1587,12987624852548561412188),(1589,1121528813870252205),(1590,9187564045425672847533),(1593,136905372786861),(1595,8120705080),(1598,183624415182862),(1600,1425423),(1603,8781492448434943303822),(1605,136903694655641),(1606,8781492448434943303819),(1609,1121521114201555097),(1611,16107659376),(1621,12483534906),(1624,1062978719843737770),(1625,1008928924628115603),(1626,7158165463545855164550),(1629,1080969470195408960),(1638,136901480038553),(1642,13208413755560453562471),(1644,1558308699096301594),(1645,1085463728873414795),(1647,1117014218320576540),(1653,990912328102002771),(1655,105564793733135),(1661,1747458235386396716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x832186c44f12a5 0x159c3de420d8022 0x104c39243338266 0x9d41388398872b) (w 0x83c52b8bb287b3 0x163c1138bd90672 0x8341b6870d0dee 0x83e38884230e06)) (q (w 0x83c1edc22f18ed 0x50e37d81430e22 0x8e511802304d5 0x1c220a1c6a90285) (w 0x83e364870d11ba 0xf7c2ef81ed0c59 0x7ee2c781fb08da 0x9ae0ad858f17c9))) (q (q (w 0xba41f8c60514c5 0x50c11e851312b2 0x1df40c6423d8dee 0x1bda174c143041a) (w 0x1c34251814314c6 0xfde0a1820d06da 0x8345d982a718d5 0x8341fb82cd0286)) (q (w 0xbe420c42a78e06 0x39c01f80e0859b 0xcfc4ff821d00da 0x21cc46888ab05b2) (w 0x144c29984990ad6 0x1c2410ec2c30a22 0x1bc4382820d054e 0x7ec37b420d8e06)))) (q (q (q (w 0x8f20a1c11b0286 0x2ecc0a187090586 0x44106870305d2 0x240429181a48287) (w 0xe7401088d70b32 0x54446d8143003a 0x8bc38741518a5a 0xacc5668021034a)) (q (w 0x1ba0d2c143003a 0x1de41e68419006a 0x147c15d84e906fa 0x73c44d8559025e) (w 0x1e3411083450da6 0x1e0402987390f26 0xce41f983110f3e 0x742c7856b0932))) (q (q (w 0x1094280865b0286 0x5440d28791034a 0x128c08e8176806b 0x31b4649406f8b1e) (w 0x50c08e8bbf00de 0xd0c32289ca82a3 0x1e4c25a81510f36 0x5de2c989ca82a3)) (q (w 0x1054037879b0686 0xe7c3c9873902a2 0x140432d83a70756 0xf2c1d283b50c6a) (w 0x69400e84250f22 0x1fc2037c143006a 0x47450d415190a6 0x1e443c089ab0946))))) (q (q (q (q (w 0x742c7878900a6 0x140432d80350286 0x131201ac06f034a 0x11a43a4406f8832) (w 0x4760b481430b5a 0xf9414e83210d9d 0x1e1c0d2c1670c5e 0x5743d241fb88b6)) (q (w 0x116c0fd811d823a 0x50c2d6847482bb 0xa8404384d083f7 0x1dc0fd8015802a) (w 0x21e0b4858f05ea 0x1e5c46d87930439 0x7ee28989590202 0x2b0c0ae824d010e))) (q (q (w 0x7401a845b084a 0xd2c261415d8286 0xed424f86351052 0x57601a815d0cde) (w 0x743d4811d0349 0x1e4208ec4250286 0x2b0c08e824d010e 0x109422d8143003a)) (q (w 0x36208ec03502ba 0x19c08e88091096 0x1efc40286df0586 0x87206cc03502ba) (w 0x1edc4bf87ab0e7a 0x1a41ab411d8f5e 0x73c2c7816705be 0x57608e87a880d3)))) (q (q (q (w 0x50c2c785ad082d 0x5a42c782f5002a 0x83601a81fa834b 0x73c5618069034a) (w 0xd422d842501b2 0x6943c88143003a 0x10940e78ac300d2 0x50c00e803508b6)) (q (w 0x1f64234406981b2 0x740ae80d98286 0x20211ec45b0286 0x1b3c1d6806111da) (w 0xbb41f281f1053a 0x7408e81670c5e 0x8f4212845b0286 0x8f43c8803500d2))) (q (q (w 0xb642434081806a 0x4764e583430586 0x59e1d6834f1052 0xdb20f8c00d0cb1) (w 0xed431a810102ce 0xf2c11ec51312b2 0x32c214ec42503e2 0x48c0098b3d02be)) (q (w 0x23042d682c3121e 0xa7440687d5100a 0x5a425a82f503e2 0x50c00e845b084a) (w 0x8720f8c51312b2 0x8f40b38825102e 0x25641da86350202 0x7c43c881678a26)))))) (q (q (q (q (q (w 0x20412685010cb6 0xf2c25a803500d2 0x3640d24069884a 0xa62040c1cf15ea) (w 0x16602c857d0952 0x21a06cc45b0741 0x12ac5f740818102 0x18d43cb80878da6)) (q (w 0x121402c41a5876a 0x163c1cd81df082e 0x5202cc143003a 0x962005c58f0016) (w 0x1640d681cf034a 0x2bd430b80d90102 0x740b4800b00d2 0xd422d84250286))) (q (q (w 0x89c58d83c4802b 0x116c0a182430b5a 0x40408e879a80b3 0x18d4280865b0f2e) (w 0xd42898959076a 0x5402c83cb096a 0x10940b480690016 0x50c00e803508b6)) (q (w 0x2c03480590f22 0x10940a1801d02d2 0x2e5a005c03508b6 0x560a187ef0b5a) (w 0x16b439580450dc9 0xbac5ef807f068a 0x743ef87c50f5e 0x2fbc37640598286)))) (q (q (q (w 0x5401380450696 0x8e462c40158286 0xeb4301821c804f 0x14043568101002a) (w 0x25641da86350b62 0x50c00e80590a26 0xd421285010cb6 0x19c63e856a802b)) (q (w 0x1cac02286e5068a 0x1f143d7862500fe 0x1161da86350286 0x144c4ac83f118b1) (w 0x1d4402282c300b3 0xbd400a824308da 0xd42128143003a 0x50c58c801c802b))) (q (q (w 0x11ea033c035002a 0x163c16184c3137a 0x50c12180ea80d3 0xc7a00ac01500ce) (w 0x1a423d8061091a 0x2f5a033c1c90586 0x2cf428e406998b2 0x123409180690392)) (q (w 0x190416184770ade 0x256400a8807100a 0x2c01a858f0a26 0x50a00ac143003a) (w 0x54136806988d2 0x10da040c20d002b 0x15f42bf8055043e 0x204242800f026e))))) (q (q (q (q (w 0xd40a1801d074a 0x1260248005002a 0x126435083f319d5 0x5402680510092) (w 0x109401a83b50c8e 0x27c21b857e8093 0xe94040800f0492 0x12466d807d000a)) (q (w 0x3e2128143003a 0xfbc02581370355 0x126435083f306c6 0x336c03e80cb001e) (w 0x742c780050092 0xed432380150286 0x1682007c425006a 0x1262c7813700ee))) (q (q (w 0x2b400c801b0355 0xd5c0e780488033 0x14c00c401b8b1e 0x1f404f81fb0492) (w 0xd5c00d81cf0012 0x163c212800f02e2 0xd400a8143003a 0x18d403340098016)) (q (w 0x3e2898959076a 0x3c0918b9d0351 0xce41da86350f2e 0x7240ef81830a3e) (w 0x163c0a1801d0012 0x543c88015006a 0xe944e987788013 0x1ce410e400f83f6)))) (q (q (q (w 0x3c3cb80198f26 0x1422007c015006a 0x50c00e800f0392 0x2601a8009002a) (w 0x2600480150f21 0x3e5ef88471051 0x5641780270c01 0x54121805908d9)) (q (w 0x241d6800f073e 0x3e0a180350016 0x87200ac36d1049 0x6e28989590202) (w 0x5428086ad0c06 0x143401681b6804f 0x24212800f004e 0x1caa007c143006a))) (q (q (w 0x1f143d7808904fa 0xd0c1cf8176805b 0x196c1a78767103e 0xeb41da86350a02) (w 0x8ac2468b608093 0x12e02482430afe 0x25640a183a5005a 0xb601a80090a26)) (q (w 0x7840ff865500b5 0x90c2578ccd0a7a 0x196c01680270a1a 0xd400484250a02) (w 0x3c08d8143003a 0xd0c1e7813e801f 0x203c3ab80150e56 0x18d4280865b0f8a))))))) (q (q (q (q (q (q (w 0xe940254027876a 0xdb428989590286 0x1a40ad80cd004e 0x74212800f192e) (w 0x3e01a80090286 0xdac2ff82cd01c5 0x1a5c3a9882f0ece 0x1fea013c3ab075a)) (q (w 0x8e3e4875f0046 0x15bc40681231401 0x25640a182c319aa 0x201c40288090a26) (w 0x2c01a8009001e 0x106423183cc8017 0xb6417b845108ee 0x272c161899d023a))) (q (q (w 0x106433b400f8202 0x1e5c007879a805b 0x140432d83a70756 0x10941e583b50c6a) (w 0x2c004851312b2 0x6400a404b806a 0xd4004804b0033 0x2600587910016)) (q (w 0x2e3fd8097052d 0x199c36b805d0279 0x48c1da86350192 0x17dc06f82e5033a) (w 0x4400440358a22 0x108c13380d48013 0x13613387188097 0x105a028c8db0f01)))) (q (q (q (w 0x72c079897104ee 0x50c02ac58f0052 0xf6413280598012 0xcf202dc009084a) (w 0x3dc02b89710396 0x108c02180090286 0x91c12882b880bb 0x163c02e8399038a)) (q (w 0x16c00483d90846 0x174211821880bb 0x176004805b07b2 0x108c0ed82630011) (w 0x10c21e40698012 0xf641da865100d2 0x15c02e805b0846 0x944025405b8012))) (q (q (w 0x2400e80df00ae 0x692025c14300b6 0x9d45eb84170396 0x163c212805904e2) (w 0x74025800900ae 0x4400482650286 0x8ec0f682248013 0x12e0048143025a)) (q (w 0x1e7a02cc3ad0791 0x16e3cb87930792 0x1762c781cf034d 0x8fc3c380890e31) (w 0x7402580698012 0x7d446b404b8286 0x105c5b28077822e 0x243400481cf0b4e))))) (q (q (q (q (w 0x1da03ec58f025a 0x2e7c0e38b65025e 0x4b4486807d1202 0x17203bc0090b1e) (w 0x1dc034405d8a6e 0x10940a18029003a 0x90c56640698096 0x634208839a80ef)) (q (w 0x125400481430522 0x12c1cc806900ee 0x10940048143003a 0xe62034c27b0097) (w 0x12e025806904fa 0x1cc2034ccbb0519 0x85203bc1430012 0x2e7c1e280af07c2))) (q (q (w 0x16a203ec0090b1e 0xa1c30685cb11d6 0xbb40fa8227045e 0x13340308075021e) (w 0x2c6c27281d50a62 0x8fc03b807d02be 0x74004858f0052 0xa602584250286)) (q (w 0xa413d827d00f9 0xd2c19a4029884a 0x15ac24f8635073e 0x7043694077876a) (w 0x137402e40819082 0x10940a1801d0012 0x740c2824080bb 0x240de40978286)))) (q (q (q (w 0x10d2014c4250052 0x1adc1e0839b09c6 0x240a184310b9e 0x27c124807c813f) (w 0x1f62128143012e 0x741a28b191265 0x12c03b866f0286 0x1de0a180090e62)) (q (w 0x542ed812b0089 0xbac1d681c70672 0x50c00e882917be 0x229c004869b0cae) (w 0x12c2128029076a 0x246461f8066812f 0x27e2c781cf082e 0x1f341a1807f0b01))) (q (q (w 0x1a5c1d6834f103e 0x25c04f82c30796 0xed431a851312b2 0x109403b80090e62) (w 0x50c00e804b0052 0xe0403f8316815f 0x88419d8cbb0f66 0x12641b689ff0c06)) (q (w 0x27c057850d0ad6 0x229c32386350796 0x256428086ad076a 0x1cc404b84250a26) (w 0x7402580290012 0x19a03bc0770286 0x165c40480bd0b6e 0x740c783dd0e6e)))))) (q (q (q (q (q (w 0x1d3c402880d0286 0x18541da86350b62 0x256428086950a22 0x5ac48740978a26) (w 0x71c20d8809022e 0x25c36f80e9013e 0x18d44ac873117ae 0xb0c1da85130e4a)) (q (w 0x1ea4402880d00fe 0x163c03b87bf0faa 0x1a6c32b8143003a 0x1094004804b0052) (w 0x88419d81e480ef 0x2242b584990d42 0x1e4c3c388db0f3e 0xed432388a70f12))) (q (q (w 0x1dc02584250796 0x101203bc0770f22 0x163c039856311aa 0x541d285ce80e7) (w 0xa434d8657008a 0x1a3421280090096 0x50c00e80770486 0x48c033864e808b)) (q (w 0x114666822b078a 0x177c0a18243003a 0xed431a80090d36 0x12c014851312b2) (w 0x19c404404580ee 0x8ac46e8bd70246 0x144c36f863512b2 0x20144608073076a)))) (q (q (q (w 0x177c32b868d008a 0x50c00e80090486 0x12c21280290d36 0xd8c344404580ee) (w 0x240a181070d42 0x1141da86470d36 0x1e4403b804b0052 0xf8c3344029808a)) (q (w 0x2408786b50936 0x11465986a6808b 0x240f980d11612 0x1162128143003a) (w 0x7dc13582ab08d5 0x1cec24083751966 0x19c409785210ada 0xce41a286d3039e))) (q (q (w 0x163c46d80510ad6 0x10940a1801d0012 0x1143c88029008a 0x103c586404b8052) (w 0x321c0e38075008e 0x242c7815b191a 0x11e2128143003a 0x19e00482b10285)) (q (w 0x15ac31a83cf0885 0xd1451180738216 0x1ce43c986d30956 0xe6c0a3878080eb) (w 0x1d40238067074a 0x50c00e87890f1a 0x1e440258029008a 0x1d2025c029008a))))) (q (q (q (q (w 0x1763c6805100ba 0x23ac1a2865b02fd 0x172033c0870da6 0x18c43bc405d808a) (w 0x19c023805d0d36 0x1e243cf87970f1a 0x12c01480450012 0x17601480450f22)) (q (w 0x1b4c47583450149 0x11403e4067810e 0x1a6c0f7877880eb 0x41c0338075008e) (w 0x240a187970f1a 0x17401480450096 0x2601480450f22 0x10940a180550039))) (q (q (w 0x9d43bc401d8012 0x74004805704e2 0x26008800904ca 0x207a008cc5d0f79) (w 0x8407e401d8c06 0xa3c3c74021825a 0x1e4c39c87870e32 0x165419583d48053)) (q (w 0xa60148790808b 0x82023c0090d8d 0xed42d880e700c2 0x12e0048b1c8043) (w 0x16c409887930b09 0x1e7c1fa8221076a 0xde44538349008a 0x1561da85b101ce)))) (q (q (q (w 0x1bda02ec0091801 0x1d6255806786a2 0x1b5203bc05d01bd 0x242fd407d86a2) (w 0x37c27d802080ff 0x12dc3f84087864e 0x82044c7ff0ff6 0x168c06f84fb0182)) (q (w 0x11c2cf87b28043 0x27e1a886dc812f 0x11c2b880870f35 0x2be00489ce814b) (w 0x1654439863502dd 0x21c28883b506da 0x1eac39e87a90686 0x1e7a010c0890042))) (q (q (w 0x843c88343093e 0x292010c047014a 0x1e3403a40898b3e 0x1e3a052c7870dd6) (w 0x8404480a50112 0x2262e5859a8043 0x843c48133010d 0x26c1c683d28043)) (q (w 0x2433089e90576 0x55c13085ea8137 0x32e02580de814b 0x28ea066c0090b21) (w 0x742e18c0d09c2 0x6c40d786ad0bee 0xc9c16e85010a22 0x1a7206ac3ad00e2)))))))) (q (q (q (q (q (q (q (w 0x319a06cc3fb00da 0x8cc0e140e98d8a 0x1c40da856081d7 0x3ce06f883311de) (w 0x276a07bc9f11011 0x4a2083c46308ca 0x2dac079410f8bca 0x3ce00480af008e)) (q (w 0x11c3d983431111 0x245b5411b8f52 0x4bc06a80de825f 0x37a06ac11b01e6) (w 0x20244f880f3825e 0x23a06ac04701aa 0x11c034411b8012 0x1eca034c0d50f7e))) (q (q (w 0x13842fe40d593e2 0x4de07388410b86 0x6d444881590e19 0x1a401082dd01be) (w 0x43a010c12f008e 0x24bc0cd82610272 0x144404385f7017a 0x1f1c00f814f00e2)) (q (w 0x11c401087410f42 0x13bc3c24069815e 0x2420481890722 0x4e6255869c821f) (w 0x8601080690f11 0x3362034c4f103a5 0x1a2a09ec7f11796 0xd2409881a10832)))) (q (q (q (w 0x1cf43d487b103a2 0x16c4280865b0f4e 0xbd406f4143876a 0x201c417800118ba) (w 0x241da85b10ff2 0x405982d4828f 0x58a062c009018a 0xdac03582cb020a)) (q (w 0xed432386eb156a 0x15ac24c85131252 0x1d2c10e87f680d7 0x31417a80df00d6) (w 0xb241da8651004e 0x840a385131252 0x9c0a8813c804f 0x841da8651028e))) (q (q (w 0x9e010845b00d2 0x1e3c3c8808d00a9 0x19443408143004e 0x116c03483b50a32) (w 0x5b2013c4ff0042 0x24010845b163a 0x24bc110843880ab 0x1cb43998727035e)) (q (w 0x2f408585c305ba 0xc9c038891b016e 0x1404356865b0042 0xc9c57985110bee) (w 0x57427f8c05018b 0x4f6004802100aa 0x207c417875b0bf9 0xc1c00280010832))))) (q (q (q (q (w 0x2cc05e82dd07da 0x144c4948105064e 0x244d383630012 0x1c43ad81368287) (w 0x37c0a188071002 0x183409e841300ba 0x17dc1da85b10a02 0x198402a815d0a22)) (q (w 0x3aa09ec021004e 0xa042b281750e6e 0x31460380b7050e 0x16c4280860d0e32) (w 0x1e4428885b3076a 0x31639c879f0f26 0x1d14119824f04a9 0x14f42c584d3181a))) (q (q (w 0xd8c297852903c6 0x7740628413134e 0x1e4c3cf87390f32 0x57409e87970f22) (w 0x198402a85131252 0x2427f8021004e 0x2dc66f83ec804f 0x1e2062c0090166)) (q (w 0x22c392407986c6 0x22e00480b3016e 0x1e7c06f82f50c1d 0x8a075c009183a) (w 0x24a416483ad06da 0x8401380eb0a26 0xde16180368047 0x2034402836b13fe)))) (q (q (q (w 0x8c3f8874f1002 0xed432886470c6a 0x1d9c08e40238042 0x140432d88331052) (w 0x12d440683b50c6a 0x196c0b340eb8796 0xc2208ec0210a02 0xdb44e582210762)) (q (w 0x47209ec1070686 0x9c01183cb096a 0x50e07280e0823b 0x1c9420983ed05da) (w 0x51e00480b3016e 0xb0c48781230b6a 0x1ea4280860d100a 0x14442d9851312b2))) (q (q (w 0x202401180eb0f22 0x3ae010811d004e 0x6a024c0490a19 0x6e40b8825069e) (w 0x1abc06b853f062d 0xc441a68015003a 0x3a424f83ad01a6 0x1c024801b0cda)) (q (w 0x1ab432d860f000a 0x9c01080eb0a02 0x1e00480230796 0xd0416381bf0b6d) (w 0x1e640ee87610686 0x2564247883f0d02 0x1e7c3cd87970a26 0x1464003810d0f0e)))))) (q (q (q (q (q (w 0x1e010802701d6 0x11e425f81ad0109 0x27c4196832f01be 0x48c03085010d2a) (w 0x1a643b0884b01ce 0x203440288090116 0x1c32088070f52 0x256449486810046)) (q (w 0xed428985190b62 0x1e010802701d6 0xb7434581af09b5 0x7aa00dc32709c2) (w 0x172405e81e3024a 0x207c06f88ef0e2e 0x265a011c82f0ece 0x107406184450696))) (q (q (w 0xed42b286350e66 0x5241b282ed0012 0x2f3c278843f0992 0x9e3f7845b09ba) (w 0x2cc06082070ffd 0x14ac1b181e304aa 0x24a43b3881f0ae6 0x5f425d40498a26)) (q (w 0x28460f4085829a 0x8c33e84f51632 0x12410580850b56 0x207c09d82dd035a) (w 0x20bc22884ff0ece 0x9c28989591052 0x146434081990f6e 0x3132011c021000e)))) (q (q (q (w 0x1c42013c00913e2 0xb740e086ed06a2 0x1c01188330fde 0x1cac18d87088047) (w 0xb8405640498012 0x1d1402084b88117 0x107c5bb84d3092e 0x1ec43d58b3f0246)) (q (w 0x105c10084f5031e 0x6e406f8b1909ea 0x6b41a886d50e2a 0x74416e87870df2) (w 0x1c01187a50f5e 0x1a04289895900aa 0x1b2a020c0210a32 0x53c34840a186a2))) (q (q (w 0x1cac389872708a2 0x2461740ad8e5a 0x1bc405b825481a7 0x8c4377870b0e0a) (w 0x22a074c1990466 0x86c20f803109ce 0xd4420b854b167e 0x6b411787210e32)) (q (w 0x1a72018cb1909ea 0x13d40188565062a 0xc60d683b50b62 0x6bc05683190ac9) (w 0x13fc074803101be 0x8c416e83b50b62 0x105a018c1990466 0x8427a8b1904f6))))) (q (q (q (q (w 0x6cc141408b835a 0x1074069808b01be 0x1a0402082dd0062 0x8c00380210a32) (w 0x1f2018c00900aa 0x1e9416e86f90382 0xc400387b30083 0x137c07680da8117)) (q (w 0x2b600487df0e56 0xed42d880d90ac9 0x112426982b681b3 0x107406180ef0aa2) (w 0x6ec36480d90dde 0x1c2424781c1036a 0x140434a870d0e0a 0x30e00482330462))) (q (q (w 0x1cbc39081c10141 0x5d401c80a48143 0x159434e81030326 0x1f4201cc3b50b62) (w 0x114c1d284df0a9e 0x28420e80ed088e 0xb740618039015a 0xc401184b50332)) (q (w 0x2404580070042 0xd440608294814b 0x159a056c7df0fee 0x24e2b887fb0126) (w 0x1d8404281b5171d 0x1c14378870908a2 0x203a061c70b0e1a 0x25412a81230ec2)))) (q (q (q (w 0x52403080df0346 0x1a7401c87170206 0x16c405080b70aca 0x8c42898959076a) (w 0xb740d681990466 0x123c05485508073 0x2b41d283b70126 0xf9c08784470672)) (q (w 0xe420e80ed039a 0xb7411882330186 0x1c04580a50332 0x140434a80310046) (w 0x144c4ac83b50b62 0x2401085190d02 0x5ec26a845c800f 0x2cc1f681328047))) (q (q (w 0x65c17680318012 0xe63d08179071e 0xc609984090061 0x22e2df81e304a9) (w 0x4cc0188079040d 0xdec34740318166 0x5ec16887730762 0x203cc5950932)) (q (w 0x2d6406f878905ea 0x259c28c86810f42 0x1c72049c0090f8e 0xe409980b70826) (w 0x12b201cc7a1071e 0x30405b840306fa 0x1842052c3f30f42 0x1a3c30d80a50162))))))) (q (q (q (q (q (q (w 0xe403c8a6509b6 0x1e843e0809309a6 0x14442d984ff0f9a 0x844b385190d02) (w 0xe600380550f8e 0x144c49480310f41 0xca2018c5190d02 0x18424b84f51562)) (q (w 0x39c04580df0292 0x1efc01887170c22 0x1544b387c70072 0x1f043a083b50b62) (w 0x843e287cd0f42 0x4f43df4031800e 0x196c3e287cd0f92 0x8401885010d2a))) (q (q (w 0x2c4a01cc007096a 0x6a202ac0070042 0x1840ca80df09f2 0x6b41da85b101ce) (w 0xa2c5c940798246 0x1e409980b70e3a 0x117419c8055121e 0x1f2424787a10a06)) (q (w 0x140434a87c50f9a 0x84018851312b2 0x12b202ac0070072 0x81c204858b071a) (w 0x33ba03cc0b30266 0x18440a484cb09f2 0x154269807901ce 0x16c43d0845b0072)))) (q (q (q (w 0xe60108007076a 0xe44b38b1306fd 0x1f34018851312b2 0x10a003c021000e) (w 0x44c06340319956 0x37c0a78071026e 0x1fcc00485f71802 0x16c4280860d0a22)) (q (w 0x30403f87f9076a 0xe402c87fa8073 0x3043ff87f70fe6 0x37c38a86dc8073) (w 0x1560048c0101a6 0x3bc1ff8545078d 0x1e6004841d06a2 0x128403c89370db9))) (q (q (w 0x1543fd848f004e 0x1a5401c8151083a 0x1ffc3fb87d10a02 0x8402180310182) (w 0x2d6c2164027800e 0x1ebc60083ad01be 0xed431a85010cb6 0xc601087b70012)) (q (w 0xd8c1b7820902c9 0xc43d482070812 0x191c3d7800712a2 0xc60048021076a) (w 0x1eac21386970791 0x1043d440398f6e 0xc43d980390083 0xc600380210f5e))))) (q (q (q (q (w 0xed431a8be31051 0x18d4088403980ee 0x23743764055876a 0x20cc02a880d00f2) (w 0xdbc1da86350072 0x31439982ed17ba 0x2dc05989511052 0x39409b40398012)) (q (w 0xeb463b801d0462 0x1ab4306805d01be 0x17dc1da85b10a02 0x2f7439240558a22) (w 0x2012049c009040e 0x10241ca40498092 0x1240f383b4814b 0x2941f682ed00ee))) (q (q (w 0x2cc4a8802100aa 0xc401c8009016e 0x8400380270166 0x2409a822a8093) (w 0x15402d879a80ab 0x8bc118813701be 0xb2c18b83870a0e 0x3941f583630746)) (q (w 0x1b1400e83f30622 0x2dc1e583ad093e 0x1404356865b0c1a 0x17dc1da86470b62) (w 0x2cc01880390a22 0x1240108007004e 0x160c365401d8012 0x1bbc24783510142)))) (q (q (q (w 0x2dc392872f1236 0x201202dc5010d2a 0x3b410740a1828e 0x16c05084a500f2) (w 0xdbc31a89510042 0x2cc05b8093000e 0xe400e8009076a 0x1c01380b30062)) (q (w 0x301200ec0490042 0xc60048027864e 0x4d401580251651 0x41a186f9027a) (w 0x10400487af0f6e 0x35439b80df0daa 0x18d428086950cb6 0xed42d880e700c2))) (q (q (w 0x1e1c3d380310f66 0x110a012c021003a 0xafc406850d05de 0xb0c03683511076) (w 0x1fbc3b3881f0696 0x1bac31a87110ffe 0x1ffc4148031076a 0xae012801d0042)) (q (w 0x201438483510dc9 0x10627a822c8073 0x32a024c06300dd 0xd44386405b864e) (w 0x3132005c8090016 0xf6c02a4063864e 0x1d741ce82d280ab 0x201c40488050fe2)))))) (q (q (q (q (q (w 0x1f9c005406f8d36 0x8cc093890e8017 0xe203ccba50586 0x178400580790fbe) (w 0x40439b806d0852 0x256428086ad0042 0xed42d880e70a26 0x1bc250842b0a7a)) (q (w 0x1a6c19380df00aa 0x1ab4323865100b6 0x1c0108501076a 0x74012802b0062) (w 0x1e3403a87908017 0x961da85b101ce 0x2c012842700a1 0x225a005c01d0062))) (q (q (w 0x2672012c069061a 0x2034286844305e2 0x1c440368159057e 0x20a441788330696) (w 0x1002015c81f0ece 0xcc437386e105e2 0xea4222833907fe 0xb0c4ff83a5075e)) (q (w 0x1cdc0368039057e 0x1be00480e70202 0xd0202ac0551901 0x178409384c1037e) (w 0xafc214890f0752 0x1d3c03682c305a6 0x202403888051096 0x28dc37440759002)))) (q (q (q (w 0xe745a484ed05a6 0x1cdc037803906c6 0x2425084090d36 0x195c015805500ea) (w 0x1404356805b0d36 0x144c4ac86470c6a 0xc41da85b101ce 0x7400380210236)) (q (w 0xe042c2402b8016 0x1b14350806d0442 0x236c24f86c50622 0x12436981590f22) (w 0x196c37b87930e72 0xed42d880e70c8e 0x74280860d0f3e 0x2e010800b0056))) (q (q (w 0xa00ec0d51899 0x130c19b830b007e 0x5e00b80e68007 0xae005813300b5) (w 0x1bac1da86510089 0x1f1409e87cc8063 0x1b411081628073 0x1bac3e087410062)) (q (w 0x1f34280865b0f7a 0xc600587a10266 0xe141f984550df5 0x1f1c09987bb0a92) (w 0x241da86510f7a 0x2c01580310f7e 0x2f741b18b168057 0x2cc05b871d0012))))) (q (q (q (q (w 0xed432387c50f42 0x16402e87c88063 0xc419380df0f82 0x1c01587c50f9a) (w 0x1c72003c0210016 0x2cc05b814307f2 0x1cdc08a86d68063 0x1e843dd86fb0062)) (q (w 0x1efc1da85b10f8a 0x84005802b000e 0x18d401b854e800f 0x382005c3b50ca2) (w 0x9242bd402185e6 0x10543b6402b87be 0x105416280fc8063 0x2427d8b1d025a))) (q (q (w 0x16c462e80d4806f 0x22ec01b4045876a 0x21ac02280df16da 0x5440438790806f) (w 0x1160238007006e 0x3dc024c06b10d5 0x14c56680df01aa 0x15dc28989290592)) (q (w 0x11c0038045074a 0x2458e8030808b 0xdc12187028063 0x12444940558afe) (w 0x37c06a8055074a 0xb241da85b10062 0x1e42018c5131252 0xc40298031006e)))) (q (q (q (w 0xc60238007008a 0x18d42b5839f163d 0x2426780f7076a 0x145a018c0470062) (w 0xfcc43b818d04f6 0x174c1a180378bfe 0x22462e404590d6 0x1263d487f11012)) (q (w 0x1c410886210e35 0xdc3fd40558f4e 0x124022805513e2 0x62a01bc12f01be) (w 0x1e1c2ff83f301fe 0xdc3c88b6d0f1e 0xc600380470062 0x1eac39e81730f5d))) (q (q (w 0xdc0608026806f 0x943d840278012 0x144c19c82f312b2 0x1c416180bf01c2) (w 0x963d5873d0f5e 0x62c49d869b0605 0x37c01285ff07e6 0x9c00484311802)) (q (w 0x29a2012c0070062 0x2aec5ac81e30216 0x1dc28885b300e2 0x66409d82dd010a) (w 0x13fc03487f908a2 0x256422d874b0f4e 0x146434087f70a26 0x1772013c0250062))))))))) (q (q (q (q (q (q (q (q (w 0xae4121835f0842 0xed403887010b62 0x1f442188c0101be 0x1c01280270012) (w 0x76004801c804b 0x9e00e85a30195 0x16c405a81310831 0x1ec41da856b0b2a)) (q (w 0x1163d5873d0ba6 0x92c15f84431569 0x1bac30383f50076 0x7406085ff050a) (w 0x4141da86510c8e 0x761b585131252 0x110c00a82c11569 0xfd401d82bf0802))) (q (q (w 0x17fc14286eb0c0e 0x41400e80450182 0x191c32889290592 0xc41b583b50a26) (w 0xeac007401d804a 0x196c1c1863512b2 0x15ac2ca83b50a26 0x21ac3fd803b8a02)) (q (w 0x94018801d0fee 0x9e0128026803b 0x17fc1f983030315 0x9c34d80450093) (w 0x7401280070062 0xeac23e850a803b 0xdb42ca85810c6a 0x21ac3fd82c3076a)))) (q (q (q (w 0x743fb874b0fe6 0x18a00ec031004a 0x96004801d02a2 0x5443f880911809) (w 0xb6a013c009100e 0x38436184eb00da 0x2f2c01388090586 0x20043f88025100e)) (q (w 0xc400e88050e9e 0x9601b87a6803b 0x9ba013c45b00d1 0x336400c83a7020a) (w 0x1e3c06082c906d6 0x194449480270f0e 0x7401883b50a26 0xdb415a8594804f))) (q (q (w 0x1163d985d3006f 0xfcc3c083a50315 0x1fc3c780450bfe 0x9e00e8007004e) (w 0xed432880c10879 0x74018878f004a 0x1243c34025804e 0x9c012878f0d36)) (q (w 0x1e4400e8031000e 0x5c397401d803a 0x1d7c1f9841315e2 0x2cec04e4025902e) (w 0xf4401282430736 0x210404182e50e1a 0x1bd402580df00e2 0xed431a85010c1a))))) (q (q (q (q (w 0x240598951000e 0x9e0438047003a 0x314c20982ff0625 0x1c34578854d0cda) (w 0x3600480b3001a 0xdb4083839f0b01 0x21c1e5800d0686 0x21c05b85010d2a)) (q (w 0xc61b88916801b 0x1054006829f0d0e 0x25c00e8007004e 0x151c148400d808e) (w 0x10342ef855d05fa 0x84c114402789ee 0x6341e182350486 0xa4401382d706ce))) (q (q (w 0x92022c009000e 0x27542dc83f306aa 0x1c402282af094e 0x9c218812f01be) (w 0x740068047000e 0x110a006c01d0236 0x42c10e8be304ae 0x300406f8071064e)) (q (w 0xed431a873d0f56 0x5a022c0090f5e 0x203c3ab872b1236 0x12643938442802f) (w 0x24ba024c3f30826 0xbb407088230252 0x10a42f0804907da 0x2f40d88101057e)))) (q (q (q (w 0x25642fb80b3016e 0x144419382dd0216 0x37c038816d0a26 0x24022845b1802) (w 0x1560728186808b 0x382031c4430439 0x11400e406b954a 0x174c01d4045801a)) (q (w 0xee1e587af0f66 0x5e1f98413002d 0x1be1da86350105 0x15fc29c82af10d9) (w 0xfcc121804b0bf2 0x544e583a50e12 0x24280865b104a 0x131c40b806280eb))) (q (q (w 0x16c408580e700de 0xcec2c04079876a 0x205c04a806301ae 0x4fc2c040838586) (w 0x196c0418343020e 0xafc16185010d2a 0x37a03cc07900da 0x1e441289f100ea)) (q (w 0xec28989590202 0x741e58007008a 0x5dc1b6403b801a 0x1ebc3d985d30586) (w 0x18d4280865b0f56 0x144c4ac8101076a 0xbb401283ec808b 0x1bc0738afb0166)))))) (q (q (q (q (q (w 0x241da86350b62 0x340228055004b 0xd7a022c01d00ba 0x2cc12183ed0822) (w 0x38419382ed0df2 0x17600480710f5e 0x1a6c0cf827b0765 0x1aa00bc489002e)) (q (w 0x9408580170092 0x2dc08084c70012 0x144c19389590166 0x37c047807100ba) (w 0xec0068007008a 0x1582006c009003a 0x6d40578807029e 0x20245b580df00e2))) (q (q (w 0x3402387a90012 0x20140a38186802f 0x343d4801d002e 0x13741ad8c2c802f) (w 0xb0c5bf856e804b 0x943cb879903ba 0x144c4ac81a5039e 0x9600484f5011e)) (q (w 0x774085801b16b1 0x37c0b680710f32 0x13fc3c38101004a 0x1464340851312b2) (w 0x7400b804708b6 0x2a8429d401b800e 0xfcc3bc8b150aa6 0x1e6c37b89cb1916)))) (q (q (q (w 0x140432d80530f02 0x1c00483b50c6a 0x6e00d8017003a 0x9620880bb04fd) (w 0x9424e80bb06ed 0x199432f86150b5e 0x1e6c14883a50caa 0x5c00e8047092a)) (q (w 0x1632012c0070036 0x6f434d868905c6 0x111c3b482bc8077 0x133a022c4410956) (w 0x1e3c3c3879918c6 0x12600480570512 0x3e4223876908dd 0x2dc19340538012))) (q (q (w 0x1763c382670e32 0x15c0248b9901be 0x128c53e86d28093 0xce45b6834509e6) (w 0x1b1c028406b80ae 0x1d600480570092 0x37c03880730769 0x1ce403a806b16d6)) (q (w 0x15c02487910f26 0xeec23740498012 0x1ae0048053072e 0x7e2039c2790e31) (w 0x1e7c344858d06ea 0x1ca02cc27300b2 0x18a039c057016e 0x78c2d284930046))))) (q (q (q (q (w 0x53420c82bf04a6 0x140434a861102a6 0x14b434085110b66 0x1e4c024879703ba) (w 0x1cc02c80570e72 0x1e5c45a82fb0d36 0x15c3cd87930092 0x8c13c80288047)) (q (w 0x272a011c04b00ae 0x2cc04680710866 0x18d4193800901be 0x37c28083b50cb6) (w 0x8c3c880570f36 0x24600802380ae 0x37c03987168053 0x8c2fd82fb0052))) (q (q (w 0xe0424c40238012 0x12e02b87868053 0xfc57c40238046 0x4e201fc06d01ce) (w 0x8dc10b871900a6 0x12c0118057023e 0x85c02285f080b3 0x16c402c878d046e)) (q (w 0x12c0118057076a 0x23402d40458012 0x11602b8045037a 0x152a02cc00903ad) (w 0x16e0e58181128a 0x18e02b82670045 0x1a74030805b0955 0x16c402580630e32)))) (q (q (q (w 0x15c0228049076a 0x15c02e80228097 0x11fa025c04b01be 0x1ac34283a5045e) (w 0x110434e84ab00a6 0x18c3c3879b0e32 0x140435683b50b62 0x12c27e80570046)) (q (w 0x8c0c48049008a 0x12422087868093 0x8c02b83b50b62 0x8c02b80668093) (w 0x12402280570716 0x10402c404580c6 0x18c02180450046 0x15c19e40418092))) (q (q (w 0x10402480630086 0x10407c80a28083 0x8e01180570092 0x1f44390840b07d1) (w 0xa8c05980c1016e 0x8a020c0090542 0x112a011c0570f1a 0x241f640438012)) (q (w 0x126004898e808b 0x2025c00908a9 0x2430740018012 0x166004848280a7) (w 0x153202dc0090635 0x241ac405d8012 0x18e004813480c3 0xca035c0090779))))))) (q (q (q (q (q (q (w 0x4ac06f40098012 0x1b635580de8067 0x37a039c18f133d 0x63c2ec40759612) (w 0x20e0c7832480f3 0x37a042c0d101bd 0x91406f406380c6 0xd60c78034810f)) (q (w 0x1a044c5a701bd 0x2cc022408d8046 0x119c230852a808b 0x2460778060811f) (w 0x20ac417813d1045 0x140434a865b100e 0x10e1df80428127 0x134c4538c4f0939))) (q (q (w 0x2563ac81d90c26 0xde3e48cbb006d 0x22a04bc41d01a5 0x80c06c408b8276) (w 0x16fc0cc8175037e 0x27605b856505ba 0x1e42050c0230155 0x28e01187890036)) (q (w 0x1c00e80250075 0x9601187890f22 0x1efc037c07100dd 0x5c06580230f92) (w 0x2a60518023014b 0x8c05480a50049 0x1bec1218574814b 0x144c4ac83a5000e)))) (q (q (q (w 0x15ac011801f0f8a 0x1bc0118cbb0f8e 0x28c01187c90f7e 0x8c0518017014a) (w 0x1efc0118036803f 0x940118007002e 0x1144045401f803e 0x27405b828710ca)) (q (w 0x140438c85330c1a 0x1ce43c982670f2e 0x9601187890f0e 0xde409809d0e59) (w 0x1eec2ce81150df5 0x45437c406f8046 0x22e3d282930daa 0x2403083bf0dfd))) (q (q (w 0x48c0a0400981de 0xdc16180618ade 0x2601280cb0012 0xb0c46e80610dcd) (w 0x22ac037808b0012 0x23401280cb0a66 0x4543844009803e 0xa4c37240378fbe)) (q (w 0x8c00487c5006e 0x1f437c4009803e 0x14cc45587a511ba 0xfcc02586fa80c3) (w 0x12e01187bb0666 0xaa443686830dfd 0x2445e0818680fb 0x12c03ec01f00fa))))) (q (q (q (q (w 0x24046801f004a 0x1b7454c86e68097 0x14cc45580cb11ba 0x18402583b50ca2) (w 0xa52025c009003e 0x1f143d7885900fa 0x144443980090096 0x23400f8023004a)) (q (w 0x15bc09185688013 0x264065882b0ef6 0x26004879b104a 0x2dc19e81150ded) (w 0x47c3c382670e32 0x244204819e804b 0x9600f8025023e 0x237436483bf0315))) (q (q (w 0x9420485331156 0x234066806d003e 0xee4372404b8012 0x16bc01b8409093a) (w 0x8c00387c50a66 0xde00f80090096 0x2bc41df80ed0535 0xcd439b870d0672)) (q (w 0x9445588730dd2 0x1dec02a85330a22 0x1ecc00380cd00da 0x8c01b879b0f92) (w 0x19fa012c009003e 0x32c34d80250942 0x26004801f011a 0x1e6c01189f10f11)))) (q (q (q (w 0x1c434e871c804b 0x7a01bc0230f42 0xb9416e404b80de 0x7c011809100ab) (w 0x27c41e840618012 0x14cc455804b00c2 0x12e0048023011a 0x4601180110f41)) (q (w 0x156004802300a9 0x1540488bc1064d 0x16c400880d5003e 0x24025808d076a) (w 0x1eec4f887e68097 0x2600480230096 0x22025c83d06c1 0x96012805581e6))) (q (q (w 0x18fc01a80270141 0x1c400880370122 0x16c40128009003e 0x14cc2f98023063a) (w 0x1544f88055011a 0xf4404880c88023 0x23400885110046 0x1a8a008c01f00aa)) (q (w 0xc43f3401f80e2 0xa9414f878d0f76 0x2601180090022 0x22008c0630111) (w 0x1dc0044025808e 0x460088000804f 0x743c8801b0075 0x27fa00bc023002e)))))) (q (q (q (q (q (w 0xcfc22184010052 0x191c05e84c3057e 0xed4193810b1156 0x1efc03887c50a66) (w 0x5c3d087410f82 0x1c42ab401b8046 0x45415c401d8046 0x2402d80710daa)) (q (w 0x2f0c08a855e8053 0x6cc01480710d3a 0x7428882dd10e6 0x234013801b00b6) (w 0x5c37d401b8012 0x5e00d808d0046 0x29a00ec0230df5 0x16c400f82dd0122))) (q (q (w 0x8c00e86f9063a 0x5c013801b011a 0xd1424f4017804a 0x7641786e70037) (w 0x1dd200fc231068d 0x343c6402586f6 0x5c3ea80230f76 0xd7407a8042801b)) (q (w 0x21cc39b86db0dfe 0x8c00380410a22 0x5c00680090f4a 0x1a004c24d000f) (w 0x9a4003400d860a 0x8e0b08006802f 0x1a013c0cf000d 0x7cc003402984be)))) (q (q (q (w 0xd611180068063 0x1a01bc263000d 0x974003403b84da 0x10e22c80068083) (w 0x1a02ac1ef000d 0x240aa405b80e6 0x18e0f4800680c3 0x1a036c0dd000d)) (q (w 0x20c003406f8726 0x1f664b800680e7 0x1a041c085000d 0x1a9c003408587fa) (w 0x22e19180068113 0x1a046c4d9000d 0xc040034091889a 0x260048586800f))) (q (q (w 0x1e5c1d583a7001d 0x22ac280865b0032 0x32ea007c53310ca 0x135c0ba845705ba) (w 0x6603085010d2a 0x1e443cd83cb001d 0x15401d8516801f 0x3c065869b00a2)) (q (w 0x201c66a8804801f 0x1e01d800680a3 0x144406405580a6 0x1f4299886500aa) (w 0x14e03a805280a3 0x20c02980751181 0x1a6c02880310cae 0x11aa028c0cb001e))))) (q (q (q (q (w 0x3c0288035108e 0x1d0c61d8cb4806b 0x20c013800700ae 0x1e00780350052) (w 0x1c029c03b00c5 0xcc0434007801e 0x7f446086df0122 0xa404180b3004e)) (q (w 0x14401a800700a6 0x146c4144007801e 0x1e03b8006801f 0x196c4e580430f1d) (w 0x1e44003879b0a02 0xce38f8912804f 0x17a013c077004d 0xd603e853310ca))) (q (q (w 0x15c027803f0031 0xed431a851110e6 0x6603e8533127e 0x5600c83ad0029) (w 0x54007803f0011 0xed431a851110e6 0xd403e8533127e 0x6c36e400f8126)) (q (w 0x38c1b48534802b 0x88415f84190802 0x541bc83490262 0x144443982c9003a) (w 0x14cc49f85010cb6 0x3400885131252 0x32c0138007001e 0x19040988008801b)))) (q (q (q (w 0x24fc00687f1100e 0x32c288853310e6 0x32c34d808b000e 0x2eca003c027000e) (w 0x32d408c81170486 0x3601d80128013 0x1bc004803b0121 0x9c0038847001a)) (q (w 0x19c040400780ee 0x263c485010c1a 0x363c780b90099 0x1c01780090f35) (w 0x19c19e400780ee 0x20f40cc4009801a 0xec00b8b070922 0x1c029800700ae))) (q (q (w 0x8c235400781e6 0x3600380cd1842 0x3401b83c50051 0x1c0868788801b) (w 0x1fc006c00d001f 0xb7400f82868023 0x18343a286c1061e 0x64433340138a02)) (q (w 0x21940ee8511175a 0x1e6400987970a66 0x1ce43cb81dd0f3e 0xbc0088789000e) (w 0xb740d689e88023 0x13740e982e70f12 0x33ea009c07b09e2 0x1d14360830f0832)))))))) (q (q (q (q (q (w 0x6440168c1e802b 0xf40d881af002a 0x7743cc832705ba 0x156c27f87390f2e) (w 0x4c3c4853310ca 0x116c003802f0022 0xafc102400d801a 0xca40ce82cf028a)) (q (w 0x5c00640118ade 0x2cc1938006801b 0x1045e7400d801a 0x36023800c8027) (w 0x1c4f8802f0f11 0x1b4a006c00d0f36 0x19ac28840198e2a 0x1c0da801b80e2))) (q (q (w 0x7e1188286803b 0xbb419c806b0211 0x12a011cbe30986 0x18c00b8b070922) (w 0x1c00680570076 0xec12d806c804f 0x3401380570f92 0x42014c047004f)) (q (w 0x114401e80150322 0x4628885f70b86 0x244003806307ad 0xb6014800d0076) (w 0x26c0d6877f17c5 0x4c03482ed0292 0x1c27888a1179e 0xf3429f843a8027)))) (q (q (q (w 0x1402d841903c2 0x1d0402c810b0442 0xed445387cd0f82 0x1024011403580ae) (w 0x2cc01a87bf0ca6 0xed4193803d0c6a 0x116c00987c712ce 0x1c402b87c5000e)) (q (w 0xa40038027001a 0x14fc0124013805a 0x1fc01340238a82 0x199c0d78010804b) (w 0x1c4193882f1052 0x8c00d40118a22 0x7841b1808f0da2 0x884002805b0092))) (q (q (w 0xed445380010216 0x1c42e185131252 0xc9c05985110bee 0x6c40a580148037) (w 0x199c01e801f035e 0x200440388050c82 0x1c42e186150036 0x4419385110bee)) (q (w 0x199c01180f0802b 0x1402d81e1011e 0x229c000810b0442 0x170c2898929076a) (w 0x2cc28885f700e2 0xc9c00a8033064e 0x265c08440018022 0xab402e838905da))))) (q (q (q (q (w 0x1621f82070812 0x149c37280970e55 0x1c0200ac7f70e2a 0x1c42e1800b013e) (w 0x1c5428885f7000e 0x1400a82c9000e 0xed431a80730002 0x2cc03885131252)) (q (w 0x1c27f8011064e 0xa4013800d004a 0xa000c013005a 0x43400340038586) (w 0x2e03c8006800b 0x407380b30111 0xd4c006c00700e2 0x4e35486f70023))) (q (q (w 0x56000808501f5 0x400980311999 0x7401c87be8037 0x172c32d85d10b5e) (w 0x1454046400d801a 0x2bc00680130002 0x3c25a803b0036 0xc032400d80fe)) (q (w 0x12ca001c5250c6e 0x1c40da86190246 0x13dc02387890f36 0x540008007081a) (w 0x45400186d2801f 0x1c39c879700e2 0x3c3c483cb0026 0x34004800d096a)))) (q (w 0x31cc5cf40038022 0x4251802b0016 0x11c00240098026 0x25400340058f12) (w 0x1e6c00087910f12 0x17 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589363),(1,15772172480),(2,127006613700790),(3,1589294),(4,1121528813870137526),(5,9187559535776248627382),(8,13020692663),(9,1589400),(11,181),(12,100065222336559),(16,58830785044494),(23,193),(29,173),(34,120960977551387),(35,1974503),(74,9186992021193794002991),(112,6912819214),(144,13087703212),(403,385050),(424,123708078497937),(441,9187564036628237844594),(588,6510313560),(836,136904365981810),(845,15705358563),(860,136904768684146),(916,4464621025927287545903),(1133,136354475720793),(1462,131953609941073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575820 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0xdcc1e084a90d71 0x2c00980010d12 0x1600180050d36 0x1c3cd80010129) (w 0x82000c0090f12 0x1e5c003878f00e2 0x1e4400080098f32 0x1ca2000c003000a)) (q (w 0x1e443cf879b16da 0x11c00380010f12 0xfcc1768044800b 0x1c424c80e1064e) (w 0x143cb8791000e 0x22000c00111b6 0x4400080050006 0x1c00c87888003))) (q (w 0x44000801306a2 0x5c0904001805e 0x10076 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  intro h11 h15 h16 h31 h39 h43 h55 h59 h61 h79 h84 h94 h95 h107 h123 h125 h126 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u43 (R u15 (R u11 Z519 11) 15) 43)
  have u9 := (R u43 (R u15 (R u11 Z525 11) 15) 43)
  have u3 := (R u43 (R u15 (R u11 Z530 11) 15) 43)
  have u27 := (R u43 (R u15 (R u11 Z531 11) 15) 43)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2575820 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4133,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1288,Z2344,Z3587⟩,⟨(R Z378 u16 16),Z1606,Z2624,Z3803⟩,⟨(R u18 (R u1 Z833 1) 18),Z1888,(R Z2880 u55 55),(R Z3930 u12 12)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u34 Z2122 34),(R Z3123 u128 128),Z4030⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4150,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1369,(R u126 Z2375 126),Z3639⟩,⟨Z498,(R u98 (R u65 Z1692 65) 98),Z2673,Z3837⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u98 Z1942 98),(R Z2910 u128 128),Z3948⟩,⟨Z1161,(R u43 (R u11 Z2185 11) 43),Z3318,Z4050⟩⟩,⟨⟨(R u1 Z213 1),Z1427,Z2476,Z3718⟩,⟨(R u15 Z634 15),(R u43 Z1754 43),Z2727,Z3883⟩,⟨(R u18 Z981 18),(R u39 Z2017 39),Z2969,Z3987⟩,⟨Z1202,Z2269,Z3399,Z4071⟩⟩,⟨⟨Z300,(R u94 Z1527 94),(R u34 (R u18 Z2551 18) 34),Z3762⟩,⟨(R u94 Z716 94),(R u98 Z1836 98),Z2783,Z3910⟩,⟨Z1058,(R Z2060 u103 103),Z3086,Z4010⟩,⟨Z1235,Z2313,Z3500,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4137,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1302 18),(R u126 Z2358 126),Z3596⟩,⟨Z401,(R (R (R Z1630 u16 16) u30 30) u31 31),(R Z2645 u123 123),Z3809⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,(R Z2884 u55 55),(R Z3934 u12 12)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),(R u126 (R u94 Z3223 94) 126),(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u12 12),Z4156,(R (R (R Z165 u2 2) u3 3) u12 12),(R (R (R Z165 u2 2) u3 3) u12 12)⟩,(R (R Z1391 u75 75) u123 123),Z2446,Z3665⟩,⟨(R Z613 u75 75),(R u98 Z1730 98),Z2690,Z3848⟩,⟨(R (R Z941 u3 3) u27 27),(R u39 Z1959 39),(R (R Z2933 u59 59) u61 61),Z3954⟩,⟨(R Z1180 u95 95),(R u43 Z2226 43),Z3327,Z4056⟩⟩,⟨⟨(R u65 Z232 65),Z1436,(R Z2485 u128 128),Z3724⟩,⟨Z652,Z1799,(R Z2747 u125 125),(R Z3895 u12 12)⟩,⟨Z1023,Z2025,Z2994,Z3992⟩,⟨Z1212,(R Z2274 u107 107),Z3458,Z4075⟩⟩,⟨⟨(R u39 Z310 39),(R u126 (R u94 Z1533 94) 126),(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨Z814,(R u98 Z1841 98),(R u126 Z2794 126),Z3914⟩,⟨Z1065,Z2070,(R Z3092 u59 59),Z4014⟩,⟨Z1262,Z2324,Z3521,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4142,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1322 82),(R u126 Z2363 126),Z3617⟩,⟨(R u65 Z440 65),(R u94 Z1646 94),Z2653,Z3817⟩,⟨(R u18 Z891 18),(R u34 Z1916 34),Z2892,(R Z3938 u12 12)⟩,⟨Z1130,(R u98 Z2157 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4162,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1407,(R (R Z2460 u16 16) u47 47),Z3683⟩,⟨Z617,(R u98 Z1736 98),(R Z2697 u84 84),Z3861⟩,⟨Z963,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2948,Z3958⟩,⟨Z1187,Z2235,Z3337,Z4060⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2499,Z3739⟩,⟨Z664,(R u34 Z1810 34),(R Z2752 u125 125),Z3900⟩,⟨Z1039,Z2051,Z3001,Z4000⟩,⟨Z1222,(R (R Z2297 u47 47) u61 61),Z3464,Z4084⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u94 Z1538 94),Z2594,Z3789⟩,⟨Z819,(R u39 Z1855 39),(R u127 Z2834 127),(R Z3920 u12 12)⟩,⟨Z1074,Z2097,Z3111,Z4020⟩,⟨Z1273,(R Z2328 u125 125),Z3538,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1329 82),(R u126 Z2369 126),Z3632⟩,⟨(R Z455 u75 75),(R u34 (R u1 Z1666 1) 34),Z2664,Z3829⟩,⟨(R u82 Z903 82),(R u34 Z1923 34),Z2904,(R Z3944 u27 27)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2166,(R u63 Z3272 63),(R Z4045 u27 27)⟩⟩,⟨⟨(R u1 Z206 1),Z1421,Z2466,Z3697⟩,⟨(R u15 Z622 15),(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),Z3875⟩,⟨(R u18 Z971 18),Z2011,(R Z2962 u123 123),(R Z3983 u27 27)⟩,⟨Z1196,Z2265,Z3359,Z4065⟩⟩,⟨⟨Z283,(R u94 Z1478 94),Z2537,Z3756⟩,⟨(R (R Z694 u16 16) u30 30),Z1824,(R Z2778 u62 62),Z3904⟩,⟨Z1048,Z2055,Z3015,Z4006⟩,⟨(R Z1230 u84 84),Z2303,Z3489,Z4089⟩⟩,⟨⟨Z353,(R u126 (R u94 Z1542 94) 126),(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨Z823,Z1872,(R u127 Z2847 127),(R Z3924 u12 12)⟩,⟨(R u18 Z1083 18),(R Z2114 u107 107),(R (R Z3118 u123 123) u128 128),Z4026⟩,⟨Z1282,Z2333,Z3546,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4134,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,(R u18 Z1290 18),(R Z2354 u62 62),Z3591⟩,⟨Z380,(R (R (R Z1627 u16 16) u30 30) u31 31),(R Z2641 u123 123),Z3805⟩,⟨(R u18 (R u1 Z836 1) 18),Z1898,(R Z2881 u55 55),(R Z3931 u12 12)⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),(R u126 Z3220 126),Z4031⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1388 u75 75) u95 95),(R u127 Z2411 127),Z3641⟩,⟨(R Z510 u66 66),(R u98 (R u65 Z1694 65) 98),Z2678,Z3839⟩,⟨Z917,(R u98 Z1943 98),(R Z2911 u128 128),Z3951⟩,⟨(R Z1176 u95 95),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3319,Z4051⟩⟩,⟨⟨(R u65 Z221 65),Z1430,Z2479,Z3719⟩,⟨(R Z643 u9 9),(R u43 (R u39 Z1763 39) 43),Z2729,Z3884⟩,⟨(R u18 Z982 18),(R u39 Z2019 39),Z2981,Z3988⟩,⟨Z1205,(R Z2271 u107 107),Z3445,Z4072⟩⟩,⟨⟨(R u15 Z302 15),(R u94 Z1528 94),(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨Z719,(R u98 Z1837 98),(R u126 Z2787 126),Z3911⟩,⟨Z1059,Z2064,Z3087,Z4011⟩,⟨Z1242,Z2315,Z3503,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4138,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1303 18),Z2359,Z3613⟩,⟨Z403,(R (R Z1631 u16 16) u31 31),(R Z2646 u123 123),Z3810⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1906 34),Z2886,(R Z3935 u12 12)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u98 Z2148 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z172,Z4158,Z172,Z172⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z2456 u47 47),Z3670⟩,⟨(R Z614 u75 75),(R u98 Z1731 98),Z2694,Z3854⟩,⟨Z960,(R u39 Z1962 39),(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨(R Z1181 u95 95),(R u43 Z2228 43),Z3328,Z4057⟩⟩,⟨⟨(R u65 Z233 65),Z1439,(R Z2486 u128 128),Z3733⟩,⟨Z653,(R u34 Z1800 34),(R Z2748 u125 125),Z3896⟩,⟨Z1027,Z2027,Z2995,Z3997⟩,⟨Z1216,Z2276,Z3460,Z4076⟩⟩,⟨⟨(R u15 Z314 15),(R u94 Z1534 94),(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨Z815,Z1850,Z2795,Z3915⟩,⟨Z1069,(R u43 Z2076 43),(R Z3093 u59 59),(R Z4017 u27 27)⟩,⟨Z1264,(R Z2325 u125 125),Z3524,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4143,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1323 82),(R u126 Z2365 126),Z3618⟩,⟨(R u65 Z449 65),(R (R Z1657 u95 95) u128 128),Z2654,Z3823⟩,⟨(R u18 Z894 18),(R u34 Z1917 34),Z2895,Z3941⟩,⟨Z1132,(R u98 Z2158 98),(R u63 Z3269 63),(R Z4042 u27 27)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4163,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1412,Z2462,Z3684⟩,⟨Z618,(R u98 Z1737 98),(R Z2699 u84 84),Z3864⟩,⟨(R Z964 u84 84),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨Z1190,Z2240,Z3339,Z4061⟩⟩,⟨⟨(R Z270 u2 2),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2512,Z3741⟩,⟨(R Z665 u79 79),(R u34 Z1811 34),Z2753,(R Z3901 u27 27)⟩,⟨Z1043,Z2052,(R u126 Z3003 126),Z4002⟩,⟨Z1223,(R (R Z2299 u47 47) u61 61),Z3465,Z4085⟩⟩,⟨⟨Z329,(R u126 (R u94 Z1539 94) 126),Z2598,Z3791⟩,⟨Z820,(R u39 Z1866 39),(R u127 Z2837 127),(R Z3921 u12 12)⟩,⟨Z1075,Z2100,Z3112,Z4021⟩,⟨Z1274,Z2329,Z3540,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4147,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u94 (R u82 Z1331 82) 94),Z2370,Z3633⟩,⟨Z478,(R u34 (R u1 Z1668 1) 34),Z2665,Z3830⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R Z2906 u128 128),Z3945⟩,⟨(R (R Z1153 u31 31) u55 55),(R u43 Z2172 43),(R u63 Z3273 63),(R Z4046 u27 27)⟩⟩,⟨⟨(R u1 Z207 1),Z1423,Z2468,Z3703⟩,⟨Z628,(R u98 (R Z1745 u66 66) 98),(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨(R u18 Z972 18),(R u39 Z2013 39),(R (R Z2964 u123 123) u125 125),(R Z3984 u27 27)⟩,⟨Z1197,Z2266,Z3372,Z4066⟩⟩,⟨⟨Z287,(R u94 Z1479 94),Z2538,Z3758⟩,⟨(R (R Z695 u16 16) u30 30),(R u98 Z1826 98),(R Z2779 u62 62),Z3905⟩,⟨Z1051,Z2056,Z3071,Z4007⟩,⟨(R Z1231 u84 84),Z2304,Z3491,Z4090⟩⟩,⟨⟨Z369,(R u126 (R u94 Z1545 94) 126),(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨(R Z824 u79 79),Z1877,(R u127 Z2850 127),(R Z3925 u12 12)⟩,⟨(R u18 Z1088 18),(R Z2116 u107 107),(R (R Z3119 u123 123) u128 128),Z4027⟩,⟨Z1283,Z2336,Z3553,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4135,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1296 18),Z2356,Z3594⟩,⟨Z384,(R (R Z1628 u30 30) u31 31),(R Z2642 u123 123),Z3806⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1900 u103 103),(R Z2882 u55 55),(R Z3932 u12 12)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u34 Z2132 34),(R u126 (R u94 Z3221 94) 126),Z4032⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4154,(R Z139 u75 75),(R Z139 u75 75)⟩,(R (R Z1389 u95 95) u123 123),(R (R (R Z2430 u79 79) u103 103) u107 107),Z3654⟩,⟨Z606,(R u98 (R u65 Z1695 65) 98),Z2679,Z3840⟩,⟨Z924,(R u98 Z1948 98),Z2912,Z3952⟩,⟨(R Z1177 u95 95),Z2223,Z3321,Z4052⟩⟩,⟨⟨(R u65 Z226 65),Z1432,(R Z2482 u128 128),Z3721⟩,⟨Z650,(R (R Z1794 u103 103) u107 107),Z2732,Z3885⟩,⟨(R u18 Z983 18),(R u39 Z2020 39),(R Z2990 u62 62),Z3990⟩,⟨Z1210,(R Z2272 u107 107),Z3452,Z4073⟩⟩,⟨⟨(R u15 Z308 15),(R u126 (R u94 Z1530 94) 126),(R u34 (R u18 Z2560 18) 34),Z3764⟩,⟨(R u15 (R u11 Z735 11) 15),(R u98 Z1838 98),(R u126 Z2788 126),Z3912⟩,⟨Z1063,(R u43 Z2065 43),Z3088,Z4012⟩,⟨(R (R Z1256 u9 9) u27 27),Z2317,Z3505,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4139,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1316 82),(R u126 Z2361 126),Z3614⟩,⟨Z404,(R u94 Z1643 94),Z2647,Z3813⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),Z2888,(R Z3936 u12 12)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u98 Z2151 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4037 u27 27)⟩⟩,⟨⟨⟨Z185,Z4159,Z185,Z185⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2458 u16 16) u47 47),Z3680⟩,⟨(R Z615 u75 75),(R u98 Z1732 98),(R Z2695 u84 84),Z3858⟩,⟨Z961,(R u39 Z1965 39),(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨Z1182,(R u43 Z2229 43),Z3333,Z4058⟩⟩,⟨⟨(R u65 Z237 65),Z1447,(R Z2487 u128 128),Z3735⟩,⟨Z654,(R u34 Z1801 34),(R Z2750 u125 125),Z3898⟩,⟨Z1032,Z2028,(R u126 Z2997 126),Z3998⟩,⟨Z1217,Z2281,Z3462,Z4077⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u126 (R u94 Z1535 94) 126),(R u98 (R u82 Z2586 82) 98),Z3786⟩,⟨Z816,Z1852,(R u126 Z2799 126),Z3916⟩,⟨Z1070,(R Z2089 u9 9),(R Z3094 u59 59),Z4018⟩,⟨Z1265,(R Z2326 u125 125),Z3525,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4144,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 (R u82 Z1325 82) 94),(R u126 Z2367 126),Z3619⟩,⟨(R u65 Z450 65),Z1659,Z2655,Z3826⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1918 34),Z2897,Z3942⟩,⟨Z1135,(R u98 Z2160 98),(R u63 Z3270 63),(R Z4043 u27 27)⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,(R (R Z1415 u12 12) u27 27),Z2463,Z3686⟩,⟨(R u15 Z620 15),(R u98 Z1739 98),Z2700,Z3866⟩,⟨(R Z966 u84 84),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z3981⟩,⟨Z1191,Z2261,Z3341,Z4062⟩⟩,⟨⟨Z275,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2513,Z3745⟩,⟨(R Z666 u79 79),(R u34 Z1813 34),Z2756,Z3902⟩,⟨Z1044,Z2053,(R u126 Z3004 126),Z4003⟩,⟨Z1224,(R (R Z2300 u47 47) u61 61),Z3467,Z4086⟩⟩,⟨⟨Z332,(R u94 Z1540 94),Z2604,Z3792⟩,⟨Z821,(R u39 Z1867 39),(R u127 Z2841 127),(R Z3922 u12 12)⟩,⟨(R u18 Z1077 18),Z2109,Z3113,Z4024⟩,⟨Z1277,Z2330,Z3542,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u94 (R u82 Z1332 82) 94),(R u126 Z2371 126),Z3635⟩,⟨Z486,(R u34 (R u1 Z1669 1) 34),Z2670,Z3831⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),(R Z2907 u128 128),Z3946⟩,⟨(R (R Z1154 u31 31) u55 55),(R u43 (R u11 Z2174 11) 43),(R u63 Z3274 63),(R Z4047 u27 27)⟩⟩,⟨⟨(R u1 Z211 1),Z1424,Z2472,Z3706⟩,⟨(R u15 Z632 15),Z1746,(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨(R u18 Z973 18),(R u39 Z2014 39),Z2965,Z3985⟩,⟨Z1199,Z2267,Z3392,Z4069⟩⟩,⟨⟨Z288,(R u94 Z1481 94),Z2539,Z3760⟩,⟨(R (R Z697 u16 16) u30 30),(R u98 Z1827 98),(R u126 Z2781 126),Z3908⟩,⟨Z1052,Z2057,Z3082,Z4008⟩,⟨(R Z1233 u84 84),Z2307,Z3495,Z4091⟩⟩,⟨⟨(R Z375 u16 16),(R u126 (R u94 Z1546 94) 126),(R (R Z2620 u55 55) u59 59),Z3800⟩,⟨(R Z827 u79 79),Z1886,(R Z2855 u103 103),(R Z3926 u12 12)⟩,⟨(R u18 Z1089 18),Z2117,(R (R Z3120 u123 123) u128 128),Z4028⟩,⟨Z1285,Z2338,Z3561,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1297 18),Z2357,Z3595⟩,⟨Z400,(R (R (R Z1629 u16 16) u30 30) u31 31),(R Z2644 u123 123),Z3808⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1901 u103 103),(R Z2883 u55 55),(R Z3933 u12 12)⟩,⟨(R u82 Z1114 82),(R u34 Z2134 34),(R u126 (R u94 Z3222 94) 126),(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z141,Z4155,Z141,Z141⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2435,Z3661⟩,⟨(R Z612 u75 75),(R u34 (R Z1729 u2 2) 34),Z2681,Z3841⟩,⟨(R (R Z938 u3 3) u27 27),Z1955,Z2921,Z3953⟩,⟨(R Z1179 u95 95),(R u43 Z2224 43),Z3325,Z4055⟩⟩,⟨⟨(R u65 Z231 65),Z1433,(R Z2484 u128 128),Z3722⟩,⟨Z651,(R (R Z1798 u103 103) u107 107),Z2745,Z3886⟩,⟨(R u18 Z985 18),(R u39 Z2021 39),(R u126 Z2992 126),Z3991⟩,⟨Z1211,(R Z2273 u107 107),Z3456,Z4074⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u94 Z1532 94),(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1839 98),(R u126 Z2793 126),Z3913⟩,⟨Z1064,(R u43 Z2067 43),Z3091,Z4013⟩,⟨(R (R Z1259 u9 9) u27 27),(R Z2323 u125 125),Z3517,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4141,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u94 (R u82 Z1319 82) 94),Z2362,Z3616⟩,⟨Z405,(R u94 Z1644 94),Z2652,Z3816⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1911 34),Z2891,(R Z3937 u12 12)⟩,⟨Z1129,(R u98 Z2154 98),(R u127 Z3260 127),(R Z4040 u27 27)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4160,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,Z1394,(R (R Z2459 u16 16) u47 47),Z3682⟩,⟨(R Z616 u75 75),(R u98 Z1735 98),(R Z2696 u84 84),Z3860⟩,⟨Z962,(R u39 Z1971 39),(R (R Z2938 u59 59) u61 61),Z3957⟩,⟨Z1184,(R u43 Z2231 43),Z3335,Z4059⟩⟩,⟨⟨(R u65 Z238 65),Z1464,Z2488,Z3738⟩,⟨Z663,(R u34 Z1802 34),(R Z2751 u125 125),Z3899⟩,⟨Z1038,Z2031,(R u126 Z2998 126),Z3999⟩,⟨Z1218,Z2285,Z3463,Z4083⟩⟩,⟨⟨(R u39 Z316 39),(R u126 (R u94 Z1536 94) 126),(R u98 (R u82 Z2587 82) 98),Z3787⟩,⟨Z818,(R u39 Z1854 39),Z2802,(R Z3918 u12 12)⟩,⟨Z1072,Z2096,(R Z3096 u59 59),Z4019⟩,⟨Z1268,(R Z2327 u125 125),Z3536,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4145,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1328 82),Z2368,Z3620⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1663 1) 34),Z2656,Z3828⟩,⟨(R u82 Z902 82),(R u34 Z1922 34),Z2898,Z3943⟩,⟨Z1141,(R u98 Z2161 98),(R u63 Z3271 63),(R Z4044 u27 27)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1418 u12 12) u27 27),Z2465,Z3688⟩,⟨(R u15 Z621 15),(R u98 Z1740 98),Z2710,Z3868⟩,⟨(R Z967 u84 84),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2961 u123 123) u125 125),Z3982⟩,⟨Z1192,Z2262,Z3352,Z4063⟩⟩,⟨⟨Z276,(R (R Z1473 u31 31) u61 61),Z2525,Z3747⟩,⟨Z671,(R u34 Z1814 34),Z2757,Z3903⟩,⟨Z1046,Z2054,Z3007,Z4005⟩,⟨Z1228,(R (R Z2302 u47 47) u61 61),Z3488,Z4088⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u126 (R u94 Z1541 94) 126),(R (R Z2615 u55 55) u59 59),Z3793⟩,⟨Z822,(R u39 Z1868 39),(R u127 Z2843 127),(R (R Z3923 u12 12) u27 27)⟩,⟨(R u18 Z1082 18),(R Z2112 u107 107),Z3117,Z4025⟩,⟨Z1280,Z2331,Z3543,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1334 82),(R u126 Z2374 126),Z3637⟩,⟨Z497,(R u98 (R u65 Z1689 65) 98),Z2671,Z3835⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),(R Z2909 u128 128),Z3947⟩,⟨(R (R Z1155 u31 31) u55 55),(R u43 (R u11 Z2179 11) 43),Z3317,(R Z4048 u27 27)⟩⟩,⟨⟨(R u1 Z212 1),Z1426,Z2474,Z3716⟩,⟨(R u15 Z633 15),(R u43 (R u39 Z1751 39) 43),(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨(R u18 Z974 18),(R u39 Z2016 39),Z2968,Z3986⟩,⟨Z1200,Z2268,Z3395,Z4070⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1499 u95 95) u125 125),Z2541,Z3761⟩,⟨(R u94 Z700 94),(R u98 Z1828 98),Z2782,Z3909⟩,⟨Z1053,(R Z2059 u103 103),Z3083,Z4009⟩,⟨(R Z1234 u84 84),Z2309,Z3496,Z4092⟩⟩,⟨⟨(R Z377 u16 16),(R u94 Z1547 94),Z2621,Z3801⟩,⟨Z830,Z1887,Z2859,(R Z3927 u12 12)⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),(R (R Z3122 u123 123) u128 128),Z4029⟩,⟨Z1286,Z2342,Z3582,Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
