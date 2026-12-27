import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2576589 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 139100905971869) (lf 3490127) (lf 141838208024582)) (node (lf 6107389979) (lf 1558296054712582170) (lf 131951596797976) (lf 6107389979)) (node (lf 7315365933) (lf 1941613) (lf 133057014022256) (lf 7315365933)) (node (lf 16443154611) (lf 139104597278908) (lf 16443154611) (lf 16443154611))) (node (node (lf 3154255887) (lf 7181393995) (lf 3424615) (lf 3154255887)) (node (lf 157231907782670) (lf 139103053766813) (lf 131953073193006) (lf 157231907782670)) (node (lf 1360113478899384334) (lf 16175194343) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 100617327796375) (lf 3293443) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 5570256915) (lf 50033618214931) (lf 3375481) (lf 5570256915)) (node (lf 127005875314855) (lf 194621209362531) (lf 128655343566906) (lf 127005875314855)) (node (lf 7583703081) (lf 1999091) (lf 7583703081) (lf 7583703081)) (node (lf 101717107875993) (lf 3490079) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 12215058583) (lf 122060287959190) (lf 100065222246416) (lf 12215058583)) (node (lf 58827831894059) (lf 136905372803303) (lf 131955757547606) (lf 58827831894059)) (node (lf 11289668611578937106450) (lf 13872528070709319761976) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 103366643761306) (lf 3309875) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 4765048839) (lf 1135011022027194524) (lf 3490135) (lf 4765048839)) (node (lf 14631256219) (lf 122060556427418) (lf 100066027552796) (lf 14631256219)) (node (lf 15906218155) (lf 68727060930605) (lf 15906218155) (lf 15906218155)) (node (lf 12685058197) (lf 1949918) (lf 12685058197) (lf 12685058197))) (node (node (lf 122887) (lf 5167996941) (lf 3441003) (lf 122887)) (node (lf 10805780625) (lf 14967070935) (lf 117659958689846) (lf 10805780625)) (node (lf 792729753094504590) (lf 16040911023) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 100617260679318) (lf 3482023) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 12080873621) (lf 6241820755) (lf 3375485) (lf 12080873621)) (node (lf 3825541159) (lf 1612345848116068390) (lf 138550948364346) (lf 3825541159)) (node (lf 132503030849709) (lf 68727597867123) (lf 132503030849709) (lf 132503030849709)) (node (lf 136901614182553) (lf 3227941) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 7969822190145161576596) (lf 66526426882133) (lf 126453501706256) (lf 7969822190145161576596)) (node (lf 102816082665643) (lf 136355549880488) (lf 128657491050586) (lf 102816082665643)) (node (lf 133603213631667) (lf 136905574121656) (lf 133603213631667) (lf 133603213631667)) (node (lf 4094124077) (lf 3391803) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 1812062219) (lf 175930450837552) (lf 3490139) (lf 1812062219)) (node (lf 8117414157133615939732) (lf 68725718605909) (lf 119857237147676) (lf 8117414157133615939732)) (node (lf 15906349229) (lf 139104396091627) (lf 15906349229) (lf 15906349229)) (node (lf 31339772796951) (lf 8658034801) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 720655664502898824) (lf 581647) (lf 3244397) (lf 720655664502898824)) (node (lf 1482925) (lf 14899970264) (lf 131953610063926) (lf 1482925)) (node (lf 1071952929991475342) (lf 13577380161132188991536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 3825655833) (lf 3244301) (lf 3825655833) (lf 3825655833))) (node (node (lf 3691192343) (lf 48934106587207) (lf 3383707) (lf 3691192343)) (node (lf 12416524455) (lf 15571148966) (lf 1917034) (lf 12416524455)) (node (lf 132503030800529) (lf 139104933028021) (lf 132503030800529) (lf 132503030800529)) (node (lf 1414163272303001642) (lf 3211559) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 1946378259) (lf 66526426882073) (lf 85772107743256) (lf 1946378259)) (node (lf 102266259734699) (lf 1630362445917274154) (lf 138553095848026) (lf 102266259734699)) (node (lf 1482805) (lf 14020102025498824900700) (lf 1482805) (lf 1482805)) (node (lf 8389107765) (lf 3506497) (lf 8389107765) (lf 8389107765)))) (node (node (node (lf 11544002701) (lf 5839052807) (lf 3514795) (lf 11544002701)) (node (lf 157231907782670) (lf 68725718491165) (lf 133051376877596) (lf 157231907782670)) (node (lf 26941189316623) (lf 131957302050988) (lf 26941189316623) (lf 26941189316623)) (node (lf 1396146674501730326) (lf 3187075) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 1543675923) (lf 925769) (lf 3482023) (lf 1543675923)) (node (lf 10846928735012546469894) (lf 14899937440) (lf 1523770) (lf 10846928735012546469894)) (node (lf 3288719377) (lf 132506990739632) (lf 3288719377) (lf 3288719377)) (node (lf 8120639529) (lf 3359007) (lf 8120639529) (lf 8120639529))) (node (node (lf 3691175943) (lf 1540279456911376406) (lf 3506559) (lf 3691175943)) (node (lf 15637881001) (lf 66527500755017) (lf 2064508) (lf 15637881001)) (node (lf 32439284441139) (lf 2039929) (lf 32439284441139) (lf 32439284441139)) (node (lf 103916399648939) (lf 3457327) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 3959644179) (lf 14564384921) (lf 117657945423896) (lf 3959644179)) (node (lf 3288703019) (lf 130857723322538) (lf 138553901154406) (lf 3288703019)) (node (lf 7852204085) (lf 139104664527069) (lf 7852204085) (lf 7852204085)) (node (lf 139100906021045) (lf 3293509) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 1543626759) (lf 139100905906333) (lf 3342675) (lf 1543626759)) (node (lf 120409073885339) (lf 1558295504352788506) (lf 133051108442136) (lf 120409073885339)) (node (lf 11879686315) (lf 68727060930667) (lf 136355548954736) (lf 11879686315)) (node (lf 12685090997) (lf 139104060407996) (lf 12685090997) (lf 12685090997))) (node (node (lf 139279) (lf 6107521035) (lf 3457383) (lf 139279)) (node (lf 88521223381137) (lf 16980353181) (lf 136351119769646) (lf 88521223381137)) (node (lf 1360112928808026126) (lf 16175194287) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 101167352135846) (lf 3326211) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10182981059645284720658) (lf 12470512451469814947858) (lf 3449251) (lf 10182981059645284720658)) (node (lf 127005875364007) (lf 1892455) (lf 131953878499386) (lf 127005875364007)) (node (lf 7583703057) (lf 16376553650) (lf 7583703057) (lf 7583703057)) (node (lf 136901614297257) (lf 3522847) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 14362542231) (lf 122060287959190) (lf 102264245534736) (lf 14362542231)) (node (lf 58827831861259) (lf 136904835915945) (lf 136353804124246) (lf 58827831861259)) (node (lf 11289920815357093109778) (lf 136905641107641) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 102816283967642) (lf 3424567) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 92919001391241) (lf 4094107697) (lf 3359067) (lf 92919001391241)) (node (lf 1286173) (lf 122060556427418) (lf 102265050841116) (lf 1286173)) (node (lf 12685025453) (lf 13429734148749316948012) (lf 12685025453) (lf 12685025453)) (node (lf 16443220149) (lf 8658067577) (lf 16443220149) (lf 16443220149))) (node (node (lf 385039) (lf 893005) (lf 3457387) (lf 385039)) (node (lf 160532187676712) (lf 14967087321) (lf 119858981978166) (lf 160532187676712)) (node (lf 1071953480082866342) (lf 1080995317913796782) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1515577) (lf 3514795) (lf 1515577) (lf 1515577))) (node (node (lf 1237015) (lf 6241853525) (lf 3391869) (lf 1237015)) (node (lf 3825606697) (lf 1612345298024710182) (lf 1753174) (lf 3825606697)) (node (lf 97318524493969) (lf 139104933028083) (lf 97318524493969) (lf 97318524493969)) (node (lf 1116994424628740264) (lf 3260709) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 7969822190145161576584) (lf 48934106603545) (lf 131951059927056) (lf 7969822190145161576584)) (node (lf 129204361732267) (lf 1925227) (lf 131956025983066) (lf 129204361732267)) (node (lf 102266796671155) (lf 136905573990584) (lf 102266796671155) (lf 102266796671155)) (node (lf 4094124061) (lf 3522875) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 2885804043) (lf 178126521466952) (lf 3539291) (lf 2885804043)) (node (lf 8117414157133615939724) (lf 68725718605901) (lf 126454307012636) (lf 8117414157133615939724)) (node (lf 15906218125) (lf 139104127639725) (lf 15906218125) (lf 15906218125)) (node (lf 30239992635415) (lf 1056889) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 792721505079378060) (lf 5033746447) (lf 3285391) (lf 792721505079378060)) (node (lf 12081004712) (lf 122060556402848) (lf 133053121708086) (lf 12081004712)) (node (lf 1450033) (lf 132507124990184) (lf 1450033) (lf 1450033)) (node (lf 8120639543) (lf 3227925) (lf 8120639543) (lf 8120639543))) (node (node (lf 5838675991) (lf 47834326425623) (lf 3408255) (lf 5838675991)) (node (lf 15637749927) (lf 15973802150) (lf 1966192) (lf 15637749927)) (node (lf 1080961229026328720) (lf 136355885498548) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1414163272303001626) (lf 3309863) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 1946378251) (lf 66526426865689) (lf 100065759117336) (lf 1946378251)) (node (lf 128654538801323) (lf 1630361895557480490) (lf 128658296356966) (lf 128654538801323)) (node (lf 3825639475) (lf 14020102025498824900668) (lf 3825639475) (lf 3825639475)) (node (lf 8389107757) (lf 3522881) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 1171471) (lf 5973286983) (lf 3162467) (lf 1171471)) (node (lf 19193348118) (lf 12839492372788570325020) (lf 136349911810076) (lf 19193348118)) (node (lf 25841409253391) (lf 138554371817644) (lf 25841409253391) (lf 25841409253391)) (node (lf 1396146124410372118) (lf 3195139) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 1812127763) (lf 925713) (lf 3391859) (lf 1812127763)) (node (lf 10847144907794660253702) (lf 14765719712) (lf 117660227125306) (lf 10847144907794660253702)) (node (lf 7583703087) (lf 1990771) (lf 7583703087) (lf 7583703087)) (node (lf 8120639513) (lf 3408159) (lf 8120639513) (lf 8120639513))) (node (node (lf 5838659591) (lf 1540278906820018198) (lf 3539327) (lf 5838659591)) (node (lf 15637749897) (lf 66527500754985) (lf 119861129461846) (lf 15637749897)) (node (lf 32439284424723) (lf 13872528070710125199448) (lf 32439284424723) (lf 32439284424723)) (node (lf 102816351084699) (lf 3522863) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 6107127827) (lf 16711884953) (lf 119856968712216) (lf 6107127827)) (node (lf 4094009387) (lf 130857723322538) (lf 131957099724906) (lf 4094009387)) (node (lf 12416622771) (lf 139104664527037) (lf 12416622771) (lf 12416622771)) (node (lf 103916399599773) (lf 3342661) (lf 103916399599773) (lf 103916399599773))))) (node (node (node (node (lf 4764852231) (lf 851282596235411612) (lf 3424599) (lf 4764852231)) (node (lf 12483526811) (lf 14899970267) (lf 136349643374616) (lf 12483526811)) (node (lf 12684992683) (lf 68726792478797) (lf 138554572243056) (lf 12684992683)) (node (lf 12416622741) (lf 3129472) (lf 12416622741) (lf 12416622741))) (node (node (lf 3154255887) (lf 58829979607051) (lf 3506535) (lf 3154255887)) (node (lf 10805813401) (lf 1827035) (lf 102266795671606) (lf 10805813401)) (node (lf 97318524510375) (lf 16040943847) (lf 97318524510375) (lf 97318524510375)) (node (lf 101167352135830) (lf 3350935) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 99516339658901) (lf 12470512453668838203410) (lf 3187075) (lf 99516339658901)) (node (lf 100067236446375) (lf 1612345848116297798) (lf 133053390143546) (lf 100067236446375)) (node (lf 91882494582086001678942224) (lf 1990834) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136901614297241) (lf 3178789) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 14362787991) (lf 14899929238) (lf 1179664) (lf 14362787991)) (node (lf 10994520702001000833034) (lf 136905372803241) (lf 138552827412566) (lf 10994520702001000833034)) (node (lf 102816619602099) (lf 136904835801273) (lf 102816619602099) (lf 102816619602099)) (node (lf 1548349) (lf 3522871) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11275468937) (lf 175930450870328) (lf 3391835) (lf 11275468937)) (node (lf 10478164998020038606868) (lf 14899962010) (lf 1277980) (lf 10478164998020038606868)) (node (lf 11879686285) (lf 13429788191944845393964) (lf 11879686285) (lf 11879686285)) (node (lf 16443154581) (lf 8658067569) (lf 16443154581) (lf 16443154581))) (node (node (lf 1425551) (lf 7315628109) (lf 3506539) (lf 1425551)) (node (lf 1417385) (lf 14967087265) (lf 126456051843126) (lf 1417385)) (node (lf 1071953480082866318) (lf 1974385) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 3825655861) (lf 3547567) (lf 3825655861) (lf 3825655861))) (node (node (lf 1677910035) (lf 7852499029) (lf 3416479) (lf 1677910035)) (node (lf 7046832169) (lf 15973810407) (lf 1785946) (lf 7046832169)) (node (lf 132503030849705) (lf 136905641320629) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531963) (lf 3309861) (lf 1531963) (lf 1531963))) (node (node (lf 7969822190145161560200) (lf 66526426882121) (lf 133050571571216) (lf 7969822190145161560200)) (node (lf 129205167038635) (lf 1630362445917470794) (lf 133055537627226) (lf 129205167038635)) (node (lf 133053122248883) (lf 136904768684216) (lf 133053122248883) (lf 133053122248883)) (node (lf 8389107771) (lf 3350935) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 2885902347) (lf 5839069255) (lf 3178845) (lf 2885902347)) (node (lf 1812127759) (lf 68725718605853) (lf 128653330300956) (lf 1812127759)) (node (lf 1433647) (lf 139104396091565) (lf 1433647) (lf 1433647)) (node (lf 1396146674501828646) (lf 1056881) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 792721505079378056) (lf 183623408467982) (lf 3375473) (lf 792721505079378056)) (node (lf 1368103) (lf 122060556402848) (lf 136351656640566) (lf 1368103)) (node (lf 3288719405) (lf 132507124990128) (lf 3288719405) (lf 3288719405)) (node (lf 3825639449) (lf 3375389) (lf 3825639449) (lf 3825639449))) (node (node (lf 3691175955) (lf 1540279456911474758) (lf 3441023) (lf 3691175955)) (node (lf 12416589993) (lf 1908841) (lf 1982578) (lf 12416589993)) (node (lf 1080961229026295952) (lf 138554908754100) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1414163272302936090) (lf 3244331) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 3959660571) (lf 66526426767385) (lf 102264782405656) (lf 3959660571)) (node (lf 128655344107691) (lf 131407546245291) (lf 131956831289446) (lf 128655344107691)) (node (lf 4094074931) (lf 14020102025498824769596) (lf 4094074931) (lf 4094074931)) (node (lf 8389107741) (lf 3547567) (lf 8389107741) (lf 8389107741)))) (node (node (node (lf 1140973579) (lf 729161) (lf 3309923) (lf 1140973579)) (node (lf 19193348110) (lf 16980353243) (lf 138548935098396) (lf 19193348110)) (node (lf 1360113478899417126) (lf 138554573168812) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 101717107957911) (lf 3260675) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 5570224147) (lf 50033618231379) (lf 3424627) (lf 5570224147)) (node (lf 100617059377319) (lf 63229100089443) (lf 119859250413626) (lf 100617059377319)) (node (lf 7583703085) (lf 1666395641519816786) (lf 7583703085) (lf 7583703085)) (node (lf 101717107974297) (lf 3440927) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 5838921751) (lf 122610110881943) (lf 83572547584016) (lf 5838921751)) (node (lf 1400875) (lf 66528037642313) (lf 126458199326806) (lf 1400875)) (node (lf 63225878470707) (lf 13872528070710125199416) (lf 63225878470707) (lf 63225878470707)) (node (lf 103366643826858) (lf 3211569) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 3959644171) (lf 1558296054712647754) (lf 126454038577176) (lf 3959644171)) (node (lf 4094042157) (lf 15839617194) (lf 136355146301546) (lf 4094042157)) (node (lf 12685058227) (lf 139104597410012) (lf 12685058227) (lf 12685058227)) (node (lf 139100906021037) (lf 3440975) (lf 139100906021037) (lf 139100906021037))))) (node (node (node (node (lf 2617434119) (lf 1135011022429913260) (lf 3473751) (lf 2617434119)) (node (lf 14631010459) (lf 122060556427418) (lf 138548666662936) (lf 14631010459)) (node (lf 11611234445) (lf 68727060930637) (lf 138555109113976) (lf 11611234445)) (node (lf 16443187381) (lf 1958111) (lf 16443187381) (lf 16443187381))) (node (node (lf 122891) (lf 630859) (lf 3391851) (lf 122891)) (node (lf 10805813393) (lf 1827031) (lf 1490998) (lf 10805813393)) (node (lf 97318524477583) (lf 16040943791) (lf 97318524477583) (lf 97318524477583)) (node (lf 101167352037526) (lf 3449251) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 12080840853) (lf 5973385299) (lf 3219847) (lf 12080840853)) (node (lf 126455515512999) (lf 1612345848116297766) (lf 136351925076026) (lf 126455515512999)) (node (lf 97318524526737) (lf 2007157) (lf 97318524526737) (lf 97318524526737)) (node (lf 136901614280857) (lf 3195173) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 7969714099905612644488) (lf 1777753) (lf 119856431841296) (lf 7969714099905612644488)) (node (lf 10994736874783114616842) (lf 131957033582760) (lf 126458467762266) (lf 10994736874783114616842)) (node (lf 133603213615283) (lf 136905574121688) (lf 133603213615283) (lf 133603213615283)) (node (lf 4094124085) (lf 3359035) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 1006739467) (lf 175930450870320) (lf 3473755) (lf 1006739467)) (node (lf 10478164998020038606860) (lf 1810525) (lf 117658213859356) (lf 10478164998020038606860)) (node (lf 15906250925) (lf 13429788193594314162220) (lf 15906250925) (lf 15906250925)) (node (lf 1499191) (lf 1056893) (lf 1499191) (lf 1499191))) (node (node (lf 26939175854093) (lf 614415) (lf 3178861) (lf 26939175854093)) (node (lf 1482921) (lf 14967054497) (lf 128655075131446) (lf 1482921)) (node (lf 1071953480082833550) (lf 62129722695729) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 3825655849) (lf 3383707) (lf 3825655849) (lf 3825655849))) (node (node (lf 1677910023) (lf 1761367) (lf 3359103) (lf 1677910023)) (node (lf 11879653543) (lf 130857454854310) (lf 1884262) (lf 11879653543)) (node (lf 132503030849681) (lf 139104664576181) (lf 132503030849681) (lf 132503030849681)) (node (lf 33539064487963) (lf 3326245) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 1269787) (lf 48934106505241) (lf 136349106503696) (lf 1269787)) (node (lf 129205167055019) (lf 1630362445917470762) (lf 136354072559706) (lf 129205167055019)) (node (lf 133053390684339) (lf 2072701) (lf 133053390684339) (lf 133053390684339)) (node (lf 68723570860061) (lf 3375425) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 9887797121270329483274) (lf 6912925767) (lf 3318163) (lf 9887797121270329483274)) (node (lf 157231907782670) (lf 68725718556701) (lf 131951865233436) (lf 157231907782670)) (node (lf 26941189349391) (lf 138554573168874) (lf 26941189349391) (lf 26941189349391)) (node (lf 1396146674501828630) (lf 3162371) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 792721505079361672) (lf 925773) (lf 3457393) (lf 792721505079361672)) (node (lf 56628540203047) (lf 14899970208) (lf 138550679928886) (lf 56628540203047)) (node (lf 3288719401) (lf 132507124957360) (lf 3288719401) (lf 3288719401)) (node (lf 8120639541) (lf 3490077) (lf 8120639541) (lf 8120639541))) (node (node (lf 5838659603) (lf 1540279456911474710) (lf 3473791) (lf 5838659603)) (node (lf 15637815465) (lf 66528037642343) (lf 2031736) (lf 15637815465)) (node (lf 1466419) (lf 138555110105268) (lf 1466419) (lf 1466419)) (node (lf 1414162721943142426) (lf 3309867) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 6107144219) (lf 16711885015) (lf 1245208) (lf 6107144219)) (node (lf 128655344124075) (lf 15973843179) (lf 133056342933606) (lf 128655344124075)) (node (lf 4094107701) (lf 14020102025498287898684) (lf 4094107701) (lf 4094107701)) (node (lf 103916399665309) (lf 3178821) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 1140973575) (lf 6107537483) (lf 3342691) (lf 1140973575)) (node (lf 19193315342) (lf 14832853149) (lf 1425454) (lf 19193315342)) (node (lf 1360113478899417102) (lf 16175194347) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 101717107859607) (lf 3285391) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 3422773267) (lf 63228026216531) (lf 3252619) (lf 3422773267)) (node (lf 127005338443943) (lf 194620672491619) (lf 126456320278586) (lf 127005338443943)) (node (lf 3288670225) (lf 1666395641519685682) (lf 3288670225) (lf 3288670225)) (node (lf 136901614297269) (lf 3473695) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 118209782161559) (lf 14899937495) (lf 85771570872336) (lf 118209782161559)) (node (lf 58827831877675) (lf 66528037642281) (lf 128657222615126) (lf 58827831877675)) (node (lf 63225878437907) (lf 13872528070710125068344) (lf 63225878437907) (lf 63225878437907)) (node (lf 103366643826842) (lf 3277107) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 6107127819) (lf 1558296054712647706) (lf 128653061865496) (lf 6107127819)) (node (lf 7315267629) (lf 15973834922) (lf 138554169589866) (lf 7315267629)) (node (lf 12148170901) (lf 139104597409980) (lf 12148170901) (lf 12148170901)) (node (lf 139100906021021) (lf 3457359) (lf 139100906021021) (lf 139100906021021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee2284c021023d 0x142e1f783b988a2 0x26a286c45107dd 0xeb41f9450f8102) (w 0x8441d583f087e7 0xb5c1ad43f18782 0xebc22783848a23 0x144e228844e875f)) (q (w 0xf321f3c45107cd 0x84c05583f9082e 0x108e1d484228a2b 0x3440d245178596) (w 0x144c22045198352 0x146e28883850a27 0xba228ec1ab0349 0xeb41e1451f81a6))) (q (q (w 0xf2421f84308787 0x3bc098430d861a 0x148e0b481dc8a43 0xe12292c13b0421) (w 0xf041d5852788b2 0x14ae0f584968a53 0x14b610681eb0921 0xfba297c0810139)) (q (w 0xc4419943e787ce 0xec421f83b28a63 0xece15282b68763 0xffa299c31105ed) (w 0x106420043ff8872 0xe9e1d383e28803 0xfa21f1c4510815 0x20c26643e9889a)))) (q (q (q (w 0xf8c224440b8972 0x114622a838487c7 0xf621d9c29d0765 0x110c20244558752) (w 0xf6421c8456880b 0xeb41ed4535870a 0xff620283fc87b7 0xf0229bc44d0895)) (q (w 0x34c05943ab8756 0x14ee0e281a48a73 0xf2c0b1839f07bd 0x2ac1d283ce873f) (w 0xdb41a68538874b 0xc3405543cb86d6 0xf3e226840c861b 0x27a29ec3ff077d))) (q (q (w 0xefe1ec83a9077e 0xf6627b823f09cd 0x13de0f681eb0939 0xe14107850d089d) (w 0x12fc0f58492889f 0x143616b82c88927 0x1221f8c3f1013d 0x34c19b417f82fe)) (q (w 0x116620c84588a7f 0x14a404f43c18782 0xea61d484368a83 0xbee082811105f5) (w 0x75221bc2d5066d 0x10f20f7c1ef01c2 0x11041b045438886 0x5ec0c181de86c3))))) (q (q (q (q (w 0x151e1f7820c8a8b 0xf142a4c445072d 0x10ea2a5c0ab0002 0xe5c000443b889a) (w 0xd2419f43978732 0x6c40d984848733 0x131c07084a28a9b 0xeb61d683ea8947)) (q (w 0xd821f5c34906e9 0x7941c0436185ae 0xc441be454f868e 0x154e0d984d68aa3) (w 0xdf2215c4390855 0x4b221cc3830316 0x74a2aac1050216 0x1134213455782ba))) (q (q (w 0x10f42218428884f 0x742214c33d05da 0xb54162443d875a 0x128409c846a8ab3) (w 0xdda250c1150276 0x110c210455b8606 0x110e138835e8843 0x54e0aa80ad02a5)) (q (w 0xfda0aac42b05e1 0xfde10980010a92 0x56e0ac815b0a95 0xdaa2a4c16903c5) (w 0x2aa2aec36701b2 0x14c04d439f873e 0x15860b483448abf 0xd7a1ddc44d0775)))) (q (q (q (w 0x114a1afc3850a26 0xe1413e8513879e 0x87c11183f68ac7 0x98613b82608acb) (w 0x159e1c781f50419 0xcda2b4c30305d9 0xeec206456b85c2 0x204140850f0777)) (q (w 0x90411e83f68adb 0x88403b82808adf 0xccc087831a8ae3 0x62c0ee431b866e) (w 0x1d404d45738302 0xe141e0809c8aeb 0x14a404d43c18056 0xe122bcc0770aef))) (q (q (w 0x112c226857b88a6 0xe1422c84088897 0x85c2bec25908b3 0x1606294850e8aff) (w 0x84a2c1c44b06e1 0x1742be43fb87f6 0x161620c84088afb 0x75c2c3c3ad08b5)) (q (w 0xfd41f241d7870a 0xe140cb845b07cb 0x162613382b087eb 0xe122c5c0c70345) (w 0x17404d445788ae 0x163e16b82c48b1b 0xe222c8c0d5034d 0x3441b64593864a)))))) (q (q (q (q (q (w 0x165e17182cf0b2b 0x65a2ccc0c1059d 0x147c169459b80ba 0x62c0ef451f859a) (w 0xd9e17083668b3b 0xa022cfc0d305cd 0xfe410945a18102 0xd140c083568427)) (q (w 0xc7c1c443578682 0x168e152838887f3 0xe12208c4190821 0x10942ac45878b0e) (w 0x102620484190666 0x9fa2d2c58703a5 0xcca289c3850a26 0x1dc13f45a785c2))) (q (q (w 0xe14229844d081a 0x1136011809c881b 0x2229c3910a21 0xe8c00043a18742) (w 0xe6e1cd80008747 0x2aa000c39d0001 0xf1c055439d878a 0xf1e1e480aa878b)) (q (w 0xe12055c3cd0155 0x10641db438588b6 0xf26222841a876f 0xf121cdc4470735) (w 0x10fc1e343c5888e 0x62198000878f 0x84a1d0c4170741 0xfb41d14213882e)))) (q (q (q (w 0x9b413482128747 0x96c04a82348427 0xf3c20283ff0506 0x9a62bd845108ae) (w 0xdcc1e6c20b06b9 0xea429b84410662 0xea622b857b075e 0xa0a1f6c0810abd)) (q (w 0x105e04083ff8442 0x15ea20cc1eb0419 0x8842b1441b879e 0x77c08280f28867) (w 0xebc1f7443f83c6 0x111e1dd809c888b 0x74a1f0c3a107c1 0x95222dc1eb00ea))) (q (q (w 0x8c04f4511842e 0xff61fe82348ac7 0x2722d4c0770b19 0xe2229ec2350a7a) (w 0xeec14145ab8642 0xe0408883188b5b 0x86410a83f68b5f 0xa5420d85708b63)) (q (w 0x16ce05382b68837 0x100a2dac4450421 0x8542b745b78746 0x95c12c8029004e) (w 0x1dc2af45b9813e 0xc6e170831a8b77 0x103228ec1570a39 0x1044212440d847e))))) (q (q (q (q (w 0x88410b82c504fa 0x16f6222820c884b 0x101a2dfc3cf0505 0xaf412a82ed0856) (w 0x95611f8221042e 0x170618483070a29 0xdaa2d7c5af06f9 0x9fa2e1c1ab068e)) (q (w 0xe0a2e2c077052a 0x62c1a945c78316 0x1bc0ab81de8b93 0xdf42e483828b97) (w 0xc2e218830a8b93 0xafa218c05f04c5 0xc7c29845cd883a 0x173e15483888a63))) (q (q (w 0x9622e8c0ad0189 0x5f40b642318462 0xaca2e9c1e303c2 0x8fc20b42b384ce) (w 0x175e0f6844e8bab 0xc722ecc23f0865 0x176e17f82f701da 0x8322eec04900d9)) (q (w 0x39a1afc35f0a9e 0xc6a1eac3c707aa 0x7b4106431b8642 0x177e0f6820e8a9f) (w 0x178618981fd0705 0x178e1a881f90701 0xcf22f2c16d03b9 0xcda19ec4510a86)))) (q (q (q (w 0x6fc1b5454381aa 0x7dc0b281de8bcf 0xc4c10183828bd3 0x17b60e1836c8bd7) (w 0x14422f7c28f0561 0x116622c8511847e 0xe022f3c34d0bcd 0x14404d45f18222)) (q (w 0x17d60b481de8be7 0xdfa2fbc1f10419 0x5a42c545f9862a 0x17ee08480f08b17) (w 0x5160a283c507b9 0xe921eec1810b39 0x27a2cec13d0282 0x17428745fd80ba))) (q (q (w 0x5861ef81608bff 0xf7e17181c906d9 0xd82300c23f04ad 0x111c2b84361875e) (w 0x8ec230444780ee 0x18160dd84b48c07 0x1702303c0dd0259 0xe8a16ec2dd05be)) (q (w 0x17da16fc07900fa 0x5e41ba45f7836e 0xe820bcc1f1041a 0x8320f8c07b00fe) (w 0x2aa0dac1e7036a 0x78a09ac135026e 0xe0209bc1e102fa 0xff4288460982fa))))))) (q (q (q (q (q (q (w 0x180c25843fd842e 0x182e03b809c8c07 0x822306c1490669 0x6040b5460f82fa) (w 0x152a0b5c3450682 0x34c06240fb81f6 0x83a308c2cd05a6 0x17ec17b461383d6)) (q (w 0x57419f45fb85fe 0x185e21d833e8c2b 0x65208ec3db0239 0x6041bf461982ba) (w 0x187618f85fa8c37 0x48a2e1c5c306e9 0x14d409143bf877e 0x188601585408c3f))) (q (q (w 0xe12311c0d506d1 0xf5a21ec1ed087a 0xd4c1bf46258742 0x18a60c181dc8c4f) (w 0xdf22f2c1fd0bc9 0x15540f0437d8be2 0x5ec31445f181d2 0x3bc19382fe82f7)) (q (w 0x148619385208c53 0xdfa315c23b092d 0x167c1b4462d8632 0xb5c198435586aa) (w 0xc442e385508663 0xd440fc837e86d3 0xde406a83388aa3 0x167e172855d06da)))) (q (q (q (w 0xa022e3c31106fd 0x20c144462f8442 0xa2610083808107 0xd961b280d905d1) (w 0x115a318c2e3059d 0x11d228bc2bd0a2e 0x11ca319c4c704e2 0x13fa31ac4b504e2)) (q (w 0x6040d146378442 0x5be0b781a28c73 0x4ba31dc3270711 0xe2231ec0d701a6) (w 0x14a4305463f8652 0x169e19085a68c83 0xfaa2efc38f0bbd 0xe342ad43eb8716))) (q (q (w 0x17de1c585f68ab7 0x5e228dc3910a35 0xc8c1c44179871e 0xea61c583a88c87) (w 0x10f22ebc38f0bad 0x42418c443d871e 0xb1e15e82c68c8b 0xb3a323c21709f1)) (q (w 0x8ec23442cf85d2 0x4b408380328c93 0x19361e880b88c97 0xbca327c34909c9) (w 0xc5419a46518442 0x17141f183748ca7 0x17e02f81a486eb 0xe0a32ac31f0669))))) (q (q (q (q (w 0xd4c2fc4657862a 0x196e08481dc8cb3 0x11b6280823b08d9 0x14020b2c1650165) (w 0x12a232ec5050692 0xaf42c746358c6a 0x198616b835c8cbf 0x198e03980710745)) (q (w 0x4b2332c58504b5 0xfea333c323029e 0xd4c3164669846e 0x19b617f83188cd7) (w 0x1092337c27b00c5 0x3040b24425847e 0xfaa338c1a5034e 0xd6a1f5c38b0896))) (q (q (w 0xe2c2e082dd04da 0xb760ae819684db 0x8d2225c1f903bd 0x69a2e0c5270802) (w 0x1242339c1c1017a 0x274297867580ea 0x109615e84248cef 0x15b233ac0810ce9)) (q (w 0x14423c456d8442 0x1dc245467980ba 0x11d402984ba8cf7 0x11cc02984a88cfb) (w 0x4741c244a98cf2 0x19e61c68456823b 0x83233fc05d0331 0xac04f46818362)))) (q (q (q (w 0x1632342c04b0d07 0xac04e46878a52 0x4e401083f08d13 0xfc611f86148043) (w 0xdd230ac1b30b69 0xdd60fa8295071e 0x2ca345c28f0125 0x5ba346c1470296)) (q (w 0x1c05d468f8676 0x1a4621582ee8177 0xe5a2c3c58703a9 0x9ec1b5407d80fa) (w 0x18c605f86308d27 0x1502185c3c70615 0x1a4433c43c78096 0x9ec15d46798606))) (q (q (w 0x1a5614782ba8d23 0x4aa303c01b0c0d 0x1641cb4697816a 0x1a6e1c986148d33) (w 0x1a7615180a5056d 0x198234fc34b0701 0x4ec2eb46618722 0x1e603c807c8d43)) (q (w 0x15434c407d873a 0x1956188865480ab 0x25a050c5290141 0xaf433c40978056) (w 0x61c0c1837e8cf3 0x61e06c85988307 0xb2206bc0d70a61 0xd443164531816a)))))) (q (q (q (q (q (w 0x15ec21382f28b33 0x1a66015852e8c5b 0xe4c16b83cd0661 0x8be11782f0879b) (w 0x58a351c1b30911 0x414104416387c2 0x17f21f0c1df03c6 0x4240f046a58056)) (q (w 0x142c04e41118222 0x464097849e8d4f 0x466099801b016a 0x144a01fc03f02c5) (w 0x6b41ce4163847e 0x1aa62f8849e8a27 0x3bc0f0860f03c5 0x127a307c5f103c7))) (q (q (w 0x51c09646ab8056 0x47a357c0e90d5b 0x181423946b18056 0x93c25446058a9a) (w 0x1ace0298682849f 0x52e0a580bd025d 0x164605e8591025d 0x2ca35ac34b0681)) (q (w 0x196a35bc1c1037a 0x1adc0d2465b83fa 0x1ae617283328d6f 0x188232bc1fd0cad) (w 0xe5c21746bb8096 0x1af604381e0885f 0x7040a8853f034d 0x59435b4151870e)))) (q (q (q (w 0x1ade0ab85a48a7f 0x69a35fc0c102dd 0x844360c0b50356 0x17425546c38242) (w 0x1ec1fb46c589b6 0x89e113828087ef 0xe1c08880ed05f1 0x1a6032806885f3)) (q (w 0x1b1e0fc81fd0165 0x1292364c1810165 0xb941b646cb8102 0x11410080908d9b) (w 0x128e25184fc808b 0x70629f81c10ce1 0x1852338c1eb08bd 0x14ba30ac3930276))) (q (q (w 0xe1c17f46cf8756 0x186e30d86268da3 0x10de10b84370591 0xdaa313c1c90d99) (w 0xdb20e3c1c7069a 0x1a8c24d45598ab2 0x42e08586528d47 0x194e0ee81570335)) (q (w 0x89603f82250505 0x18621b8c3e306e1 0x1d404e43e3816a 0xd0a366c02b0c33) (w 0x7ba0bec17d0316 0x131c283849b00ea 0x7be04381de8317 0x11c21a1c21709e9))))) (q (q (q (q (w 0xf0c04d46d38d66 0xeec31744138826 0xc7c29943bb813a 0x132404084f08dab) (w 0x62e0c584fc8daf 0x1a2235fc0af0d7d 0x1dc25e468980de 0x5ba36dc48b0db3)) (q (w 0x143c248416f86aa 0xeac34446dd8aea 0x1b7e08980188d13 0x93a370c32505fd) (w 0xe1c2c8424f831e 0x14961ca85248b23 0x1962198c3910661 0x197422146598162))) (q (q (w 0x110e240850309c2 0x3ca32ec1090165 0x18cc25d41038206 0x13241f684f08977) (w 0xeac33b43ed890e 0xca416746338a4e 0x40b046e38186 0x58619482d28003)) (q (w 0x190c24f46e58186 0x1ba631d849e8dcf 0x1272375c0eb0259 0x18ca366c4c90d9a) (w 0x3d409546ed8056 0x1bc607480b28ddf 0xf1a379c1bb08ed 0x2f409543c78036)))) (q (q (q (w 0xd7a095c323029a 0x18221afc3af07de 0xaf432846098302 0x4c406a86f08deb) (w 0x19c423140d5825e 0x8ec2334671841a 0x61e0c386be8def 0x97a35fc27709ad)) (q (w 0x43400c46f984ee 0x156e0fa855a821b 0x19c03581850091 0xe441c585048df7) (w 0x13fc31784f08dfb 0xe2c1c685028dff 0x1c06040827e8717 0xd9a381c0510b01))) (q (q (w 0x2dc30f434d869a 0xc0c1b8862e86cf 0x187e37e850686e3 0x15a237ec699093d) (w 0x7ac2a347058442 0x75409986068a8f 0x53e0a7812e8c0f 0x187a37cc2a70df1)) (q (w 0x1dc2f9438b8716 0x17ce242849b096a 0x9fa30fc1b108f5 0xe342c1427f8826) (w 0x59c37844138606 0x18c2378c1e103be 0x14434146318652 0x1c2601184628e0f)))))))) (q (q (q (q (q (q (q (w 0x127a20dc38f0835 0x4b424f40d581aa 0x1c361c784d88e17 0x1c32387c3210599) (w 0xa401f47118d6a 0x1c4638884d48e27 0x19ea38ac0850519 0xdaa33dc09b0a1e)) (q (w 0x184a31cc1bf0c72 0x3ea309c0750d4e 0xec00a80070192 0x27c04e8121023e) (w 0x1e0bb83c307b6 0x169c08783210ad5 0x844003820e8193 0xf6c361400787e6))) (q (q (w 0x3742c340fb87e6 0x5de1c9835e823f 0x6921afc5ef04f9 0xe1c17b41bd837a) (w 0x6c01580d48ad7 0x188c19b40d5870e 0xdb2311c38705ca 0x60c1b545438a86)) (q (w 0xe5426946a786a2 0x1b0c18a80b28d87 0x133a38bc2a30706 0x88421482cd057a) (w 0x132c26684d1047e 0xa9c1c382e50e22 0xe4c18884d7054a 0xe041a383830602)))) (q (q (q (w 0xa8c1ca871709a6 0x135c31180b28853 0x1332311c3930d86 0xe1c35c4717854a) (w 0xdec10180b30d73 0x80c361862309ae 0x135a1bdc3930852 0xdec100838106a2)) (q (w 0x135a100c3930546 0x30c23443518726 0x374333813108c2 0x10ac17682f1057a) (w 0x8fc2d48283081e 0x1134110801b070e 0x16b404e802b093e 0x1344098c23f0442))) (q (q (w 0xc0418884cb0e2e 0xbc61a88711054e 0x2ca1bdc4390165 0x42c1bd82ab0d4e) (w 0x42e1a883870d72 0x42c17880770e2d 0x1342085c201091a 0x13342b584cf084a)) (q (w 0x169c19982d50996 0xa9c1c38383051e 0x1dc09842f1854a 0xc44180848d09a2) (w 0x4c61a8871105e2 0x1332178c2a70995 0xa9408582f10262 0x1c341ca84d30402))))) (q (q (q (q (w 0x4c6217830e8217 0x95428883010811 0x4c2100c2bd042e 0x69a071c0e301be) (w 0xb8438741318d0a 0xc3e14e828484ab 0x127c165811b0ca1 0x101c19184230856)) (q (w 0xff41008217057a 0x133426782210a22 0x99c26884cb04aa 0xc3c1a8827709aa) (w 0xbda08dc70d0216 0x1b5408d4201863e 0x1c441a8411b8e1a 0x46e361811b0676))) (q (q (w 0x9de15180a70569 0xb2e08d810b0561 0xd7a199c25f0995 0xaf4176842d0822) (w 0x804268435f8442 0xb8617082cc8403 0x1b0c085802b0dcd 0xe4e369848e86f7)) (q (w 0x42c158829d0e19 0x167c16543958236 0x1c3408d86c306a2 0xa8c223848c8597) (w 0xdec08d810b0562 0x46c08585ef0e1a 0x1c3436183150402 0x80418884d087fb)))) (q (q (q (w 0x133c11f835e8403 0x80418082550666 0x46c36183510e22 0x12e21afc10b0e1a) (w 0x85c2a8853d0102 0x95419984cf0166 0xb2c1fe82010442 0xd441af810b06f6)) (q (w 0x1334386811b0d86 0x46e2da810b872a 0x96a100c10b0a81 0x19ec25e42cb847e) (w 0xebc2a343518dba 0x7600e809c86bf 0x1ab21bdc0ef0dc1 0x42c293439581d6))) (q (q (w 0x264129823487fb 0x42c2bd42538802 0xf0608583c0880f 0xf3c26885710919) (w 0x42c14782a30af6 0x185c2bd44098e2e 0x132c26a823f081f 0xe0408583470847)) (q (w 0x109615381fd0e2e 0xa44141822507ed 0x86410a83cf0526 0x884134857b0866) (w 0x8cc12d4225847e 0x115a04cc2830132 0xeac1fe415582aa 0x10a6003838487ef)))))) (q (q (q (q (q (w 0xd12216c1190331 0x42c227442f82ce 0x4ec08584288873 0x5d60ba839e8853) (w 0x16621cfc10b075d 0x15cc1bf44478162 0x94003437f83f2 0x5ec18880f2800f)) (q (w 0x8840aa40258306 0x5ee11f83fe82ab 0x60e25984ab095e 0x152a1ffc10b0a59) (w 0x754009800301be 0x149c1d58577013a 0x19a20eac57b07d2 0x42c10643e98472))) (q (q (w 0x14b608585768a23 0x156229ec22509d5 0x11442bf842104ce 0x101a2a3c217057a) (w 0x6cc263454b8876 0xffe1ff84bc8aa3 0x156627580810985 0x9122b8c15d03ad)) (q (w 0x15ce12c825b048e 0x6bc0f4807d0139 0x113c1e18059035a 0x42c1c285410b6a) (w 0x74c0f3839c8b33 0x144a02ac09500aa 0x1542bb83f500f2 0x42c1c283ad02b6)))) (q (q (q (w 0x7a40d780270052 0xfbc10782110b32 0x195202ac10b075e 0x33c29040d781ae) (w 0x33e0778327025a 0x56e1b480d70165 0x19ba0d7c10b078d 0x152c19f425d84ba)) (q (w 0x1334265833f847e 0xd1c26a82a5054e 0x6740ab825d06d6 0x42c35d425d82d2) (w 0x1afc1994369893e 0xd6408585470996 0xe2419484cf0096 0x6741b4852109a2))) (q (q (w 0x6bc0b484d50342 0x42c310419d84ba 0x97610b82ca8343 0xb2e2bf83d904ad) (w 0x19b21acc13b0a09 0x1b3c2934369870e 0x12c35b81a4878f 0x3442a280b287b3)) (q (w 0x71413d836c8a27 0x2cc05e86ee8a43 0xf661ec85768a8f 0x69a2a5c29d010d) (w 0x4142894599833a 0x6940d485f50a92 0x2c42f2459f82d2 0x68a2d3c6450632))))) (q (q (q (q (w 0xe3c2a745998b32 0x960588024871f 0x110a18bc5a7062d 0xe441b0438b8716) (w 0xdc61c6837086c3 0x192a1c6c0a90d21 0x1bac24f4147828e 0x126a1c8c01b0056)) (q (w 0xe6611f80770732 0xa0c13e806f0d15 0x153e33a86d88887 0xbda05ec0bd093d) (w 0x6cc1fa431d863a 0x16b636b86fe8b4f 0x179623a81bb098d 0x17be0fe865b0705))) (q (q (w 0x185e33b86db0139 0x1dc24446238056 0x18de31b84f08c97 0x135a01fc173007d) (w 0x14a430b41738de6 0x15462a884a48cab 0x127a32dc1ab00d5 0x6c32a46698b22)) (q (w 0x6cc1c745558aaa 0x127c00d80ce8cdb 0x1fc389466f813e 0x1c0c2bb83f50a82) (w 0x7d4264467780a2 0xa2227bc4f70916 0x2240484289869e 0x15ae2b582b88123)))) (q (q (q (w 0x14c2256c05d0959 0x3fc1ce453185aa 0x834065837702f2 0x3e41ea4685841e) (w 0x74e0e981d1002a 0x1a4a209c3470825 0x42c219468b838a 0x115e08584568d27)) (q (w 0x197a353c1ab0235 0x5fc0f7465f842e 0x49c01b41ef80da 0x1940d18019005a) (w 0x1ac2ee817f0162 0xab415182a700da 0x6609986a70556 0xbdc03b83bb09a1))) (q (q (w 0x6401b86df091a 0xa8c14783870036 0xd200cc717055a 0xa8c00c8031021a) (w 0x1b540a94019855a 0xeec25c84d10c52 0x42c23280230c26 0x196a018c0770266)) (q (w 0xab42bb85b50096 0x1dc099810b0556 0x15b424a40358e2e 0x634025848b0b8e) (w 0x1b403585dd03de 0x84410781ab03ca 0x117c1cf83ef0c56 0xab414782a5006a))))))) (q (q (q (q (q (q (w 0xa8c38b810b0556 0x7ba01ac0190266 0xde03685dd0312 0x1ac02585290cf5) (w 0x1c5c08582ab055a 0xa8c02440658546 0xfdc30b4049830a 0x1064252406b8056)) (q (w 0x2d40cf867f0912 0x19c2036c1ab0216 0x1b4097849f0042 0xef41dc83a707de) (w 0x124033804b0cf6 0xe1c26580650356 0x42c15582ad054e 0xd415180190e2e))) (q (q (w 0x9406c80b28043 0x128419a8337062a 0x6ac08583870422 0x960858445093e) (w 0x3a401b80870a25 0xdc012812f025a 0xa941c380350042 0xa8c00c82ab055a)) (q (w 0x640d786fa8033 0x6615182ad0556 0xd7c010c2a30919 0x960d5810b0972) (w 0xa3c1c38031066d 0x58c26a40318042 0x13541ec816a806b 0xa9c265828f02c6)))) (q (q (q (w 0x42c01081eb0102 0x9625c80250e2e 0x1ad421781cb00d1 0x77c0bf80350ac2) (w 0x2c26580870d8e 0xa8c14782a5054e 0x9408582ab055a 0x1c5c01080770032)) (q (w 0xc411d84d28017 0x2c006846501b6 0x1b6a005c0190e2e 0x15e424c400d8cea) (w 0x9603b848c8033 0x6600c823f04fe 0xa9c00c8579091d 0x66151810b051e))) (q (q (w 0x14c241840d08e1 0xa8c147801905e2 0x1af2005c10b0016 0x2c266401981d2) (w 0x182c1c9400b854a 0x106423840318056 0xe14029867d07e6 0xd6265810b0aee)) (q (w 0x2a01bc34b0ab9 0xde42b5400b8682 0x102415582ad0016 0x126359866e8017) (w 0x12cc27686770905 0x132c029852c80cb 0xa940068067854e 0x12c28e84a880d3))))) (q (q (q (q (w 0x42c2bb80350b4a 0x1a4238847503d6 0xd6152800d054e 0x127c2c881bd0165) (w 0x129400d802b0096 0x16a430581570aee 0x1314245823f081e 0x149c1d5800d097a)) (q (w 0x181c10740698216 0xeb41f981eb0c66 0x42c246806d870a 0x36c311849e81b7) (w 0x149c1d5800d070e 0xe041a380690216 0x2c15384cb006a 0xeac1a84069854a))) (q (q (w 0x122403686fc81b7 0x12c02e81bd0d8a 0xeac006838701b6 0x132c08582a50a4e) (w 0x1bb424f40db854e 0x175424a410d80da 0x104408684910932 0x5ec260410d8a4e)) (q (w 0x104408684bd098a 0xe0c03483130a4e 0x34085800b070e 0x1a615384cb054a) (w 0x43417d80db0409 0x12e42d28157070e 0x132c03481e5006a 0xa94006810b054e)))) (q (q (q (w 0x36e0d583d880d3 0x1552086c3ab04a5 0x1ac24f41278216 0xa941c38205024e) (w 0x1c2a035c06902fa 0x49e1c3801b0056 0x4b608582a50ca9 0x12c02e867308c1)) (q (w 0x5aa0a9c4cb0aee 0xa9c1c381530296 0x8c152800d0216 0x4b400d802b093e) (w 0x49a01ac03500d2 0x43e059865d021e 0xe041a7812d006a 0x1a4005806b0706))) (q (q (w 0x5342a3816a806b 0x552034c0ad015e 0x133425c84d101c2 0x38604084cc80d7) (w 0xfdc04d812d854a 0x54e287847a829b 0x92c22c82bf0679 0x105420e829b049a)) (q (w 0x87c11183970742 0x104420b82830e02 0x42c040823f07fa 0x14c02b847b0906) (w 0x22c1b7814d00b6 0xa9c26582a5006a 0x132c096855e8117 0x43c086412d854e)))))) (q (q (q (q (q (w 0x11fc1c184170442 0xa2405985eb0406 0x43e23d80810822 0x14bc34c801b0cd1) (w 0x11cc0a9804b021e 0x149c1d5812d08f6 0x22c15384cb054a 0x22e085800b006a)) (q (w 0x43e085858109dd 0x4b6045818f02d5 0xfd40ae815900c9 0x1534032c10b031e) (w 0x132c045824f054a 0x1920a6c12d054e 0x54e265824f0356 0xfc40acc1b10905))) (q (q (w 0x101c032843b0c3e 0xa9c26582a5049e 0x5ee1a3812d0116 0x161430f860102b1) (w 0xdac133852700ca 0x534085817b02a6 0xa94045824f025a 0x19625c82a70996)) (q (w 0xa9408980890125 0xe0c01a8065014a 0x1ac24f408b8016 0x3740ab81d680d7) (w 0x12e41b483450102 0x42c1528311099a 0xc64034806a8127 0x22c05980930602)))) (q (q (q (w 0xe1c1c1838106a6 0x1a6085800b054a 0x12e41a280810d6d 0x42c1e3406b899a) (w 0x42c152806a8117 0x12e2035c06903ca 0x134426684d50baa 0xa9420383cf01ae)) (q (w 0x2cc15384cb00d6 0x24e01a80690406 0x12e43688081023d 0x1a40f2810b099a) (w 0x14640c14069854a 0x12aa06bc04b00ba 0xd4c2d741138d96 0x1ac03480930016))) (q (q (w 0xa94044804480d3 0xd403280a50016 0x1143488068808b 0xd403280a50016) (w 0x11631e849e806b 0xd0a01bc0370165 0x12b2032c2170c92 0x103c12d81930592)) (q (w 0x180c032846d047e 0x161421084cb071a 0x34c29384510b32 0xdb41a3810b05aa) (w 0x7241ef86270aba 0x2c2668035054e 0x6c0224065854a 0xeac1c385410d06))))) (q (q (q (q (w 0x166425480458a4e 0xd415380d901a6 0x3542a040698216 0x12a4068810b00d7) (w 0x1a41b682a70bda 0x178c01b80b300ca 0x1aa01bc00b006a 0xa9c0e180d10952)) (q (w 0xd4085800b0bc6 0x1614165406584f6 0x166429384cb0952 0x132a034c2e301a6) (w 0x116423e406b8596 0x132c029847b0906 0x1ad4293858500d6 0xa94085826704f6))) (q (q (w 0x1a41c382cd054e 0x99c13d80650d6a 0xa9c15280350216 0x2c2f180b3006e) (w 0xac3204037806a 0x1a634483fc80cb 0xe02035c13b0d61 0x22601b800b06a6)) (q (w 0x42c2758065092d 0xf6c04481ff00d6 0x18a40858385093e 0x1b4406e82a5006a) (w 0x1ae03584d280cb 0x42c1c2849f07b6 0x7e40ee80dd01de 0xd400580650c12)))) (q (q (q (w 0x22606b857680cb 0x1722049c1330871 0xdc032800b0632 0x13340aa84d080cb) (w 0xc0401a81dd01ba 0xa94085800b0706 0x344304835281a3 0x34601b800b0702)) (q (w 0x12c09c815108bd 0x1a0c22780310c16 0x127c01585270756 0xc608582a70256) (w 0x1a8c09981270c15 0x764018820d089e 0xeac1d783ef03ca 0x222018c10b0a4e))) (q (q (w 0xf3c0858031004a 0xa9c26582a5080e 0x7e40ff80b3099a 0x194152803501a2) (w 0x2c032815b006e 0x55c02e85a6804b 0x135c2b08345094e 0x94018c10b0996)) (q (w 0x9601a82a7006e 0x174362864b0139 0xde01584cb0d06 0x19630585fd0911) (w 0x101c1fe810d0b7d 0x1092044c02b0442 0x942f7815702d2 0xc2068c00b006a))))))))) (q (q (q (q (q (q (q (q (w 0xa9c06883170d3e 0x7f41c185e10cae 0x2e012800b006a 0x42c0ab84230999) (w 0x6741be834704c2 0x7f41c1810903ba 0xd4c00582850016 0x1662012c37d0162)) (q (w 0xc60568363018e 0xd618980ed05f9 0x2c1c480190655 0x9414e82a303fa) (w 0x197c2734019806a 0x34627784e909b6 0x8fc0b185cb081d 0x13542ec84ca81ab))) (q (q (w 0xa7414784cd09a2 0xd60858025006a 0x42c13286bb093d 0x641c48329006a) (w 0x35426540198016 0xc4266825f09aa 0x17e42d583470c86 0xa3c14e80190cb2)) (q (w 0x7f4085800b004a 0xe0c151854a8033 0x6429185f50212 0x894270401983fa) (w 0x4ec28084eb09f6 0x1b2012c10b06b2 0xe1c24d84c700ea 0x186435582a50216)))) (q (q (q (w 0x14fa018c49b098e 0x6ec23840358ce6 0x35619282d280db 0x1a06bc04b0b3d) (w 0x3640b240078272 0xe1206cc1a70352 0x13dc2de4007800e 0x43600582b68213)) (q (w 0x1e208fc2e50a85 0x7e04f809b003e 0x12c03cc2a704c9 0x436151810c8257) (w 0x4b6148823d0865 0xa0a03ec1b500f9 0x104403d8577007a 0x8ac186403d8a4e))) (q (q (w 0x53e191814e829b 0x2620a9c00b0711 0xa3204cc24100ae 0xa8c15a4159854a) (w 0x7b42e1838e82b7 0xa41cb868482c7 0xebc2a083f30892 0xaf4382417b870a)) (q (w 0x5fe011846e82fb 0xef406e83a70ca5 0xac05b809f077e 0x11ec13884ee8307) (w 0x61612c825b047e 0x13520c4c05108ed 0x2c187418d868a 0x67602e84ca8327))))) (q (q (q (q (w 0x326064834d0165 0xaec14784130681 0xe1c357853e833f 0x72431e836c8347) (w 0x10c1d880168353 0x8f407f800f005e 0x23c046837702f2 0x7d414a85c5089e)) (q (w 0xebc22483b507de 0x16ec305857b079e 0x15dc02b85270756 0x12f2007c10b00ee) (w 0xf6424f814b0346 0x1b1400d802b08ce 0x15dc04e844d0096 0x42c29383ab070e))) (q (q (w 0xfec10a8572802f 0x5ec33182970806 0x114420280950052 0x42c038807303ea) (w 0x12c2cf86c4805f 0x1bc2a7802f0a82 0x11ea017c10b0676 0x42200bc55f002e)) (q (w 0x68c27b848b01b6 0x11c424f845f0296 0x113402584890036 0x163404e855f0112) (w 0x149c1d583870aee 0x35c03240438216 0x42c29383ab0a82 0x1c610e83fa80cb)))) (q (q (q (w 0xa5403b8227001d 0x125426f84e909fe 0x1ce085857b079e 0x5a044c41b09b1) (w 0x42c26d85270756 0xa641828376802f 0x159c0d58017005e 0x22426d84f103ea)) (q (w 0xfbc00582a5054e 0xbe08583af0892 0x114420280710b71 0x1c608585270756) (w 0x1a140aa81f301c9 0xf5c0388293060a 0xa40f883a3072e 0x1fc03280950056))) (q (q (w 0x1bc040800d00f6 0x124424e8043025a 0xfbc039802f091e 0xa9415383af0892) (w 0xa02017c10b0016 0xed41e7808f0452 0x7d41d7857b001e 0x3e085829500ee)) (q (w 0x5a021c2a70996 0x162a00bc5bd0356 0x3bc1f080af0a8a 0xd5a032c54902d2) (w 0x52c36440718016 0x1a2c29d849f072a 0x11c400d802b08be 0x12c029809d089a)))))) (q (q (q (q (q (w 0x123c29385770756 0x10c00b40738216 0xa9c1c3807303ea 0x42c038802f054a) (w 0xa943628576802f 0x127a021c10b054e 0xbe40f182090306 0x2c30f827b038e)) (q (w 0x153c2de82a509ce 0x12ac362804300de 0xbc15281f5001e 0x42c15380710996) (w 0x6c307849e801f 0x1504310806f001a 0x3c244805d0aee 0xbc00582a5070e))) (q (q (w 0x3e08582a70996 0x13c425b80770d0d 0x2c152800f093a 0x3e08582a70996) (w 0xa9403780650019 0x10e007802f0016 0x16f2032c561001d 0x19427b84c901b6)) (q (w 0x10c007800b002e 0x30c06a400f8216 0x158400683c1093e 0x5e017800f054a) (w 0xda021c0eb0da1 0xdec24f82a70a52 0x5c0b5810b054a 0x7ec007c02f001e)))) (q (q (q (w 0x13ec29e8504802f 0x11c048402f8216 0x67c26a4037840e 0x1962ed84d0808f) (w 0x42c11f83490679 0xa4c183858280e3 0x1ec04c40738216 0x5740d681d28113)) (q (w 0x59c26a408f8196 0x2661a084d48123 0xd6a06bc33b02d9 0x42c1ae40db8216) (w 0x3ae085837281cb 0x1352084c3cb09a9 0xd5c26a412d8ac2 0x5a608583f482cf))) (q (q (w 0x9a20b6c10b0af9 0x42c1c241798216 0x60e085845082f7 0x13520cfc10b03ad) (w 0x42c22c41a38bce 0x5ae0b584d4835b 0xd520d7c10b0a2d 0x42c19e41b58676)) (q (w 0x72619d866a837b 0x16920e5c10b0b05 0x42c34041d78216 0x78e08585c083bb) (w 0x161a08ec10b0239 0xcec30d41ef8216 0x7f619d838a83f7 0x16020b7c33b02dd))))) (q (q (q (q (w 0xcec0c341ff8216 0x80e0858366830f 0x3ea102c6f109a9 0x1ad426a40fb8216) (w 0x82621784d4840f 0x15c2106c10b0a69 0x42c0ea420f8216 0x846085857e83ab)) (q (w 0x18b210ac10b0449 0x42c0aa421f8216 0x28608580a082ab 0x174a111c10b07b1) (w 0x42c2de42258676 0x9619d8024844f 0x1a12022c10b0089 0x42c00342298216))) (q (q (w 0x1f6085807c800f 0x58a01ec10b0079 0x32426a410b8216 0x58e0e384d48193) (w 0x1352007c00f09a9 0x14ac2614017802e 0x8f616b82c6838f 0x58a120c4050305)) (q (w 0x2c34e416384f6 0x93e03b83c0849b 0x2ee0cb80bb0329 0xff20cac1b30a21) (w 0x6ac11142538cca 0xa9414f80828447 0x96613380da8107 0xa120b6c26702d9)))) (q (q (q (w 0x95a042c085053e 0x2c406b42418482 0x896112843f01e6 0x91c02085b70489) (w 0xa410b821104a6 0x106100852d0022 0x7742af81cf0b35 0xc9430841b18362)) (q (w 0x18441bd816a839f 0x4b42fd41dd864a 0x3540ee80c3064a 0x3cc09685d081ab) (w 0x30c07b41dd81ee 0x3540ee4245825a 0x77405f820483bb 0x6340b581db03b2))) (q (q (w 0xdc205fc0d5048a 0x133426884b90102 0xb4a0ecc4d309b2 0x5c1c381e1017e) (w 0xdc426c40178166 0x1bc26684d109a6 0xd1c147816b002e 0x165c04c818d0302)) (q (w 0x59c18d82ab070e 0x76200bc2a501aa 0x59c18d8017025a 0xa9404c80d5068e) (w 0x1fc04e4017851e 0x4dc34640bf804e 0x142c2884127824e 0x50c08d41818136))))))) (q (q (q (q (q (q (w 0x17c409b80b283b3 0x33e19380ef019e 0x66c33f8011007d 0xf0c1f2858d0bfa) (w 0x4be2ca812e807f 0x136418e804709a1 0x47c00780a509a6 0x2b41c3800b04f6)) (q (w 0x12c0d384a8808f 0x2b4084836d008a 0x55c0c64109854e 0x12a42538197023f) (w 0x60c1d381ab0386 0x8c41004137854e 0xda0cbc183080a 0x2bc15384a9025a))) (q (q (w 0x65c007800b015a 0x42413382af0556 0xa9c02384cb026e 0x140c33684c2806f) (w 0x36a023c5050962 0x42616c82c50436 0x13e209bc223044d 0x13740d3c00b042a)) (q (w 0x16620eec4f309ce 0x34e0e185ed01a6 0x127c357814b0165 0x7861c3801b0056) (w 0x75a102c1c7044d 0x130c29682050322 0xeac3524191838e 0x5b20ebc49f07fa)))) (q (q (q (w 0xa4414982bb0b62 0x7b409b416d851e 0x86e0058276840b 0x7ba024c0530091) (w 0x4e4284422380ea 0x7b404081368273 0x7cc0dc839c826f 0xfbc2fb84390236)) (q (w 0xa4c13e41f3873e 0x4c1ea42318b62 0x73e07781ce848b 0x382123c30302a9) (w 0x17426582650552 0x60c1d3819b0096 0x12e40ae80dd041e 0x38619482d3016a))) (q (q (w 0x83e07b83250bf5 0x1b9410740e181c2 0x38607084a7041f 0x386070820f02d5) (w 0x110c23b80a308c9 0x115411086b30272 0xff422b83ab0822 0x28e372849f047e)) (q (w 0x1662106c20d0245 0xc8419982e906ca 0x83e16982d1070e 0xac10780b50419) (w 0x1b94268849f0146 0x133420581588147 0xa32051c1cd0146 0x566152806980d2))))) (q (q (q (q (w 0x1332106c6e5093e 0x1b9424f820d049e 0x41c08280a3091a 0x4b406e80ad01da) (w 0xc942e740a381c2 0x9540b98180841f 0x17c0f285db0096 0x144c0ef844b034a)) (q (w 0x83c266808700ee 0x2cc07081650996 0x3cc19282d30182 0x1de24680a30dca) (w 0x135c26c834906e9 0x5ce19282550a66 0x5cc269813b0239 0x834266411d847e))) (q (q (w 0x3742468077023a 0x38405a849f025a 0x1b94079832505a6 0xf0424f40778146) (w 0x5ce037811d8dca 0x2cc03b81f703be 0xc9416980c102ca 0x38437280a301e6)) (q (w 0x9540e7844680ef 0x31416740a383f2 0x30607783250a66 0xcd40b2c30102a9) (w 0x37428f82d3024a 0x304079832909a2 0x2c403b80af0146 0x112c0e6840b01c2)))) (q (q (q (w 0x64c043412581c2 0x21e070844b024a 0x133406e816503f5 0x134404380910326) (w 0x2bc0fc80a30182 0xb42043c0e100ee 0x3cc05680c505d2 0x14e2048c3290642)) (q (w 0x184416682d301d2 0x21c03b80e10147 0x30419280908183 0xa3c140409180ee) (w 0x884082806f0706 0xff4079843f0822 0x28c26886450652 0x95410380d7039e))) (q (q (w 0x38403b84cd0122 0x28a043c193010e 0x9e403040918412 0x186153826504be) (w 0x134410a80a38996 0x133404384d9039e 0x38403b80910b46 0x62405480328123)) (q (w 0x8ec016809708ca 0x8941fe806f0756 0x1332016c49f094e 0x6340ed828d02aa) (w 0x134c0838303005a 0xc8426880f30206 0x2441c383250652 0x38403b808709b2)))))) (q (q (q (q (q (w 0x9940ce402d81ba 0xe1c05b819b0096 0x134a019c183074e 0x18a419184d1048e) (w 0xa342668033093e 0x154c0724077870e 0x134c1cf82d70882 0xe1c04c83470c86)) (q (w 0x1dc26c820709ae 0x129c0c6815703b6 0x37401684cf025a 0x1dc019849e80ef) (w 0x4b40c684a702ae 0x80a03bc02d099e 0x1aa043c49f0056 0x1a4266406b863e))) (q (q (w 0x134415e82f30442 0x10ac22a838700d6 0x1dc24f84cf08ae 0x1332034c0dd005a) (w 0x87c26c82210326 0x134426982bd0cf2 0x1dc03486290646 0x1a601684cf01ba)) (q (w 0x8841c1829d0999 0xaf433c821f09b2 0x134401684cf01ba 0x414191864509a6) (w 0x1ae034832701ea 0x7441c181eb0041 0x5ec21e83ad09b2 0x1ac010c18d02ae)))) (q (q (q (w 0xc8c07a8645020a 0x1a425c80dd064e 0x8601084b880d7 0x1de34781ab0a49) (w 0x1dc253815d0065 0x31c010839f07de 0x2c4056810509a6 0x3dc078861d05ea)) (q (w 0x1a425c806b093e 0x8601684cf01ba 0x129a019c5fb01ed 0xb426780dd010e) (w 0x11940a8853e80d3 0x1acc09c804b08ee 0x161422a825b01da 0x85c26880650756))) (q (q (w 0x85411f83fd08ae 0xa9c26c84cd0996 0xcc034800b054a 0x8401684cf093e) (w 0x196010838901ba 0x4b425380dd0405 0x133c03280210066 0x127c015849f005a)) (q (w 0x196037828c8067 0x54c26c4069813a 0x12e404081ef03da 0x10ac37a84d101de) (w 0xcc01080dd08ae 0x86266802d099e 0x1ae0c7805d0145 0x8ac10e856f04a5))))) (q (q (q (q (w 0x132c0aa82170422 0x4b4314806109a2 0x37404a80810972 0xa401684cf0066) (w 0x47c0cf4061804e 0x1ac253812d0972 0x133406e80610a5a 0xe41cb40218042)) (q (w 0xa3c04682290a5a 0xedc1f7844900de 0xe7c146828503ea 0xa9426c848d07fa) (w 0xa401381930106 0x21414640398042 0x860108039054a 0xe614282a10e29))) (q (q (w 0xeac030c2a500d1 0x78a034c02107fa 0x4b4051406b842e 0x134411086f500d6) (w 0x133401080dd0c52 0xcc03484570856 0x12e2016c02d099e 0x1a4266802d0116)) (q (w 0xf9c0ca40218042 0xa4000402d8aae 0xeac05f820103fe 0x17a4263403387fa) (w 0x66a034c06f0102 0xf940ae80550232 0x1440d0405582f6 0x1de153843080a3)))) (q (q (q (w 0x14b2042c129093d 0x6d42cc408780f6 0x1bc00d86a8811b 0xe1c29682010342) (w 0x13bc03480308123 0xa9c26582710abe 0xc409b847a8063 0x2c15283ed0976)) (q (w 0xa9c26583fd0756 0x181425482dc8063 0x5ec1f280310c6a 0xe62018c2a70976) (w 0x141c034807b0066 0x9c42af805309de 0xeac0b8800b05e2 0xa94203843b07fa))) (q (q (w 0x16c0004069831e 0x2fc000c33f0066 0x11ec24383490112 0x63c034848508f2) (w 0x16141d581710016 0xa9415383fd0822 0x46a018c031039a 0xe1c30281990232)) (q (w 0xa9c254817b07ca 0xc431a84a90402 0x14c0874031854e 0x814254403384e2) (w 0xcc23d81ff0102 0xa9c25d84cb07da 0xff41d5800b054a 0xfec03981fc8067)))))))) (q (q (q (q (q (q (q (w 0x33416a83a5066e 0x89c072813301fa 0x193c0dd85f70236 0x136c272827504e6) (w 0x2c1c384e308f2 0xa941cf844107de 0x7840bf4069854e 0x1ce13880530402)) (q (w 0x22405f85f70001 0x121423d84870692 0x2c0c7806900e6 0x10442c283ab0062) (w 0x7341cf83ef07fa 0x9f2000c2a50066 0x8cc053803182da 0x141c2f9817f0112))) (q (q (w 0x10442c283ab09de 0x8542e6403387fa 0x121c0f8807104ba 0x14019827108f6) (w 0x14b40c2801104a2 0x18d426584a90402 0x2c1fe85850002 0x692000c2a7054a)) (q (w 0x6fc1b586c900c6 0x99c15380af0162 0xe4405940058002 0x118c260814b0d1a) (w 0x6c1c381ff042a 0x1a0c24f82010046 0x1a52019c3fd0756 0x12f4233810b014e)))) (q (q (q (w 0x8041a880230066 0xfbc1fe83ab00a6 0xfb4152839f0892 0xeac000800b04ce) (w 0x1417882a507fa 0x18e04880b28067 0x1401980d300a6 0x11dc178800104ce)) (q (w 0x94c2b28230800b 0x10442c2823f0112 0xff41d5855f0022 0x12f2008c2010052) (w 0xeac25380110362 0xf941cf83ef07fa 0xa9c26582a502f6 0xeac254800b07da))) (q (q (w 0x9ac13782a507fa 0x4615380050996 0xce2a283dd06d5 0x1440318631093d) (w 0x132c00584b70c8e 0x18c42794051854e 0x97410a849f0092 0x16141d586b300c6)) (q (w 0x8fc129805107fa 0x12601982a70996 0x119c022868d025d 0x1c1c2b18063093e) (w 0x80400d80490956 0xa941fe83ab070e 0x44033806f0066 0x14254800104ce))))) (q (q (q (q (w 0x33c23f4001854e 0x11d400d806f093e 0x8042968683042a 0x11ec24384730bfe) (w 0x12a41fe83ab0002 0x2c15380050996 0x2c0b38001854a 0x8c0a38462800b)) (q (w 0x684100849f0036 0x2cc1c382ad03fe 0x401b82670346 0x1c241004011854a) (w 0x4415d80a703fe 0x14c000800f04ce 0x139a008c00505e2 0x4426640418082))) (q (q (w 0xfa42614011854a 0xfc1d180b5029e 0x6c011802908c6 0x804252807f093e) (w 0x7fc29680870342 0xfa201fc2f102f6 0x32401484eb05be 0x12f4020852d0402)) (q (w 0x99c0298011007e 0xa9401b82f104d6 0xca008c0050002 0x24429680b300de) (w 0xa9401b82f100a6 0x413380050022 0x14c0cb400188ee 0x13f410a8506800b)))) (q (q (q (w 0x14178401189de 0xf4a000c4770002 0x17c405940058742 0x23a019c3870066) (w 0x1b8a01fc2dd0416 0xfc2ef4041830e 0xfe1f983e5075a 0x1161c3802105fd)) (q (w 0x7141b685310c71 0xe1c21b40498002 0x802029c14900a3 0x2d40a7405580aa) (w 0x6c0194063835e 0xeac04d820100de 0x6c0d4403387fa 0xe1c02e85fd0066))) (q (q (w 0x19e1fe83ab0002 0x1a600081110381 0x16c2fb83a10269 0x1a426584a30dae) (w 0x12c0998015066a 0x1bc01d81210246 0xe1c1e0802b0d06 0xe7c1f7849f054e)) (q (w 0x5ec1ed83fd0756 0xb4c17080b50186 0x114152800b070e 0x6c0318466802b) (w 0x974100856309d2 0x8fc0bc403b842e 0x1302031c4f10c6e 0xe3a034c215026e)))))) (q (q (q (q (q (w 0x13a425e81af0d82 0x85c1cf83ef00d2 0xa9c0ee821700c6 0x1a6152800b008a) (w 0x3a40a4869700a5 0xec0258069006a 0x774000838705e2 0xff42c283ab008a)) (q (w 0xa9c00a81830842 0x2d406c4053854a 0xbc403480510222 0x3ec0998335066e) (w 0xac341806f0096 0x1084029849f0782 0xff40bd81830756 0xa9c1c3801503ba))) (q (q (w 0x48200ac045054a 0x5ec1ed802b004a 0xb4c05a80c3093e 0xa9400582a7070e) (w 0x1382012c015008a 0x137c26d84e502fa 0x714024816e80a3 0x97410880d104ce)) (q (w 0x161400080690096 0x85c0c1842107fa 0x101c2138051005e 0x2c153802503ba) (w 0x12600a8045054a 0xff42c2825d0999 0x1a60be84d080a7 0x1a406881c50119)))) (q (q (q (w 0x14401780010162 0x1a6152800b054e 0x1a401a804b00a5 0x18c0c184210002) (w 0x101c2138051042e 0xa9c012801503ba 0x124152800b008a 0x1260158428806b)) (q (w 0x1440178035093e 0x940ee8407084e 0x2c1538045002a 0xfc25c4015854a) (w 0x2c29681130dae 0x45400a82a502f6 0xd602e84a6804b 0xa9c00a84cb004a))) (q (q (w 0x129a012c2eb0c52 0x127c01fc02b0bfa 0x132c1fe83ab004a 0x1322022c2a7002a) (w 0x14627884b70bfe 0x17f434d81b30859 0x132c1c384b700ba 0xf941fe83ab054e)) (q (w 0x854255405382f6 0x3940d98063895e 0xe7c22080530692 0xa9c00a84cb0022) (w 0xb3416a800b054a 0x1a61c3804505c2 0x13c425b805d04b9 0xa9c01f84ca80e3))))) (q (q (q (q (w 0x1c402e8062807f 0x127c01281dd0076 0x16141d5800b007e 0xa9c00a84cb07fa) (w 0xca012c069054a 0x174008827b0c62 0x425b805100a6 0xeac01f849f0016)) (q (w 0xa9415384cb07fa 0x1302008c045002a 0x12f2019c2150bfe 0x1741c3803300aa) (w 0xff41d5804500c6 0xa9c00a84cb054a 0x8cc05280308067 0x8540448253092a))) (q (q (w 0x1614000823f0b52 0x17f4013805d0822 0x8ba018c3fd0756 0x119c181812701ba) (w 0x1bc019803109d2 0x1742fe858d0ac6 0x127c203842700c6 0xbc1fe83ab007e)) (q (w 0x94152800b008a 0x9615380150996 0x13fc0388011034d 0x2c022802509e2) (w 0x5426583fd0b0a 0x59c008c2a5054e 0x5c15d40158016 0x294005801504f6)))) (q (q (q (w 0x5e0008011001e 0xdc0b180430165 0x5400082a50022 0x127c0638130804b) (w 0xa940088037002e 0xbe00a8001038a 0x72c180860d05cd 0xeac01780250b5a)) (q (w 0xe1c20383fd079e 0x58c059800b002e 0xaec14782a5006e 0x4400780a504f6) (w 0x434583470a42 0x2e008816b002a 0x129a007c0110259 0x4600784cb03ae))) (q (q (w 0x400a827b00cd 0x2c00784a70996 0x440054001854e 0x15ba000c001054e) (w 0x42d5400b80fe 0x46000863a801f 0x12d428381ed0aad 0x5e0f6802c802b)) (q (w 0x472012c0010b25 0x29c086402d8102 0x3411d8463005f 0xca402040318986) (w 0xde0d08033893e 0xdc04a84290065 0xb400784c3023a 0x154c1f181608067))))))) (q (q (q (q (q (q (w 0x127c0bd83e5094e 0xcc25c80810782 0x9e40ad4033899a 0x11c23584cb0152) (w 0x8c02e81890322 0x22c0ff84b107e6 0x1564275811d02f6 0xde000800f0986)) (q (w 0x131a01dc0010c7d 0x16740f9402d805a 0x17dc160841f0792 0x88401884c90ad2) (w 0xb0c08e80810982 0x109c06a817b07e6 0x3c01b8407005a 0xbc233402d8066))) (q (q (w 0xb601684cc8063 0x5a405d80590009 0x4f40a0803d02ea 0x1a6c0ca86150442) (w 0x131c25285510982 0xf0c05f83e507e6 0xd4121400582f6 0xf412483a30806)) (q (w 0x134411084170c5e 0x20404581ff0052 0x5ec1e180bf000a 0x13c2002c3fd0822) (w 0x19b40ec83ff0062 0x12f427784ab0366 0xdc016817b07e6 0xdc06a802d000a)))) (q (q (q (w 0x39a002c0330586 0x4424f402d8c4a 0x62c1f586cc8023 0xeac1d686e5093e) (w 0xc627b83fd02f6 0x155c00a83eb096d 0x89c1d686a300ea 0xe4002401582f6)) (q (w 0xec24f40338002 0x401c8166806b 0xa3c14f8030806f 0xa1a012c005004a) (w 0x14019802502e6 0x9600280370002 0xa7427b80150971 0x94002828f053e))) (q (q (w 0xa1c0378016802b 0x64c26b84a709b2 0x9400280150972 0x1600280370002) (w 0xf4176802901c5 0x88a00ac08b0ca2 0x8b400a401783d6 0x132a00ac2ed0b42)) (q (w 0x3fc177402580be 0x741d0403181be 0x7c027804d00fa 0x76055839d028a) (w 0x136200fc18905b9 0x93424640338daa 0x7ac0dd8477006f 0xaf411080148073))))) (q (q (q (q (w 0x133c0c984d1099a 0x561fe8411065a 0x5201dc0010b65 0x1420384270066) (w 0x57c0ea40158972 0x5600a84d88067 0x82c19881010299 0xf60e381b70372)) (q (w 0xd1c18083cd09a5 0xf415183810706 0xf60f282eb099e 0x40e385250dd1) (w 0xb6c250801c807f 0x1984072821b0902 0xe040bb834704ce 0xfbc267803f0546))) (q (q (w 0xff41d5839f0882 0x46c0f481e703ca 0x2941598176807f 0xf401f848d0546) (w 0xe7c220843503d6 0x91430c403d8002 0xfe1fe83ab002e 0xfc03682a30b65)) (q (w 0x50c09d813d08ba 0x6e40dd81b70902 0x57c016403f8002 0x45c07c80130006) (w 0x5c2ba861908b6 0x5ec1d683fd0756 0x13340d684ca8007 0xad41d9826704f2)))) (q (q (q (w 0x133c24682a3014a 0x89c21c803f0006 0x5426b82eb007a 0x4e00084b9000a) (w 0xb14004c0090c99 0x50411e82bd078a 0x124c24a82d70a4a 0x4fc00e4017838e)) (q (w 0x120401784a108d6 0xb60178468803b 0x764016858906c1 0x7c00b82a3003a) (w 0xff41d5839f07de 0x7ac0c18421074e 0xe408d81e903ce 0x5e0f580370002))) (q (q (w 0x4ec1e280090b1d 0x11f415e823d0062 0xa004c47f0902 0x123403a845b0066) (w 0x6e40db817b075a 0x241268439044e 0x6540db81bb0372 0x4c00b82270872)) (q (w 0xfbc00a84d70972 0x109c0c18421073e 0xe26c8005080e 0xce415882d504b1) (w 0xa3c07583010002 0xfac22084490266 0x7b41a4839f0bae 0x2600184d70972)))))) (q (q (q (w 0x2ac10980770995 0x17940dc83070612 0x3941d485f70aa2 0xb5c13383ef0882) (w 0x12fc261851b073e 0x84c01240138692 0x2ac0e980db02ae 0x7b427a86a1065e)) (q (w 0x9b4012401581fe 0x114c0e9824b02ae 0x129c00a830b0d42 0x32c0bd83ad0882) (w 0x89c0db81b30356 0x3ac07f83eb045a 0xd240f6839f0892 0x145200ac5d709ae))) (q (q (w 0xaf40de81090492 0x11dc00a830309ea 0x6ec075822d01fe 0x112421080cb036e) (w 0x175c11383eb0882 0x7b41a4839f0306 0x1400484d70026 0x41fc40038006)) (w 0x127c00384668013 0x1e00086430076 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,223),(1,16644522099),(2,16644890810),(3,1085488471106363482),(4,1974507),(5,27506272503542194532212742),(6,119859250954267),(7,1974503),(8,1925166),(12,139100771770541),(16,171),(23,16979828881),(26,1892398),(36,925743),(48,19194929166),(50,14899961883),(53,56630687907854),(60,1761430),(65,14698373277),(66,792727004046802990),(68,12766687287315840819219),(73,1450044),(76,1998962),(80,1745010702),(81,1491030),(94,100616656707630),(149,1761303),(150,12550856818),(172,1794095),(179,16913465458),(189,432),(190,109412398879118454434881627),(193,420),(196,10200997911),(201,2072795),(208,385046),(228,626472622134709627167352127603),(256,180238),(288,48384350765078),(297,47834259308566),(447,1139540460647653546),(461,216055242899462),(463,413),(469,3514655),(480,385050),(481,3547423),(510,428),(512,3514703),(515,416),(520,3514715),(528,3449191),(531,3416427),(550,19193348113),(646,13208413754460270542886),(662,213014),(667,3416445),(685,14020088508102268911645),(687,157236001456153),(695,27506272503542194532073478),(706,3514711),(710,157236001693722),(716,1121499123901980838),(728,3210111812980367835146),(815,108203325485551235583762519),(816,13872496542763753201720),(819,1085463728873414798),(841,58830046847058),(875,1135026965348057115),(883,16175054894),(891,119856432029786),(892,2040023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2576589,get4 s2576589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2576589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x1c275802f0ded 0x3425c80810546 0x1e00080650dae 0x1b9a006c29f0515) (w 0x992009c0010782 0x56000852d0096 0x2e42864017800e 0x133c33082170372)) (q (w 0x9c1cd83d109a6 0xe7c220818f000a 0x15c02d81830842 0xff41d5809d0a5a) (w 0x132c1e08099068e 0x135c0098003002e 0x16342534005800e 0xff41d580150996))) (q (q (w 0x59a002c007000a 0xe002800306de 0x1611c82370add 0x1d4266800d0919) (w 0x1e000806f0102 0xae2006c00104c5 0x414240138002 0x4e13d80128003)) (q (w 0x134a00ac667093d 0x2a400940178092 0x11342af846508ee 0x1be40bd84cb0786) (w 0xe25c8003000e 0xdfc0014007825a 0x762cc80028027 0xa00cc0190005)))) (q (q (q (w 0x2f400e40038106 0x24c042401d8386 0x12c0f2809f0036 0x90200fc0bd00f2) (w 0x16c400586930496 0x1fc11c82370432 0x17411080a1046a 0x16141d580890802)) (q (w 0xd2005c3fd0822 0xa3c2ad4025802e 0x64c000848d09b2 0x600884d10006) (w 0x12c0c482790019 0xe00584cb0402 0x17410b800504a5 0xc01380290146))) (q (q (w 0x133400884d1031e 0xe20385370002 0x72432f801f0995 0x4c059801d09ae) (w 0x136417680190602 0x129c003817d057a 0x426682210006 0xeac21084270a6e)) (q (w 0x13441fe8183080e 0x133c26980170022 0x1192000c021004a 0x4ac0d04003802a) (w 0x4ac10040058996 0x8c00140078996 0xe01080010036 0x1ac267800f0001))))) (q (q (w 0x140ac84cd0442 0x400484d10056 0x140018006800b 0x1ac01a84ce800f) (w 0xeac03084cd0442 0x14001800707fa 0x800909a2 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h32 h39 h40 h55 h59 h61 h79 h95 h96 h97 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576589 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1545,Z3686,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z634 15),(R (R Z2300 u47 47) u61 61),Z3936,(R u15 Z634 15)⟩,⟨(R u18 Z1094 18),Z2753,Z4162,(R u18 Z1094 18)⟩,⟨(R u82 Z1323 82),(R (R Z3226 u125 125) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u15 Z308 15),(R u39 Z1866 39),Z3787,(R u15 Z308 15)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2365,Z4030,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u127 Z2837 127),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1381,Z3325,Z1381,Z1381⟩⟩,⟨⟨(R u1 Z424 1),Z2077,Z3858,(R u1 Z424 1)⟩,⟨Z952,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4060,Z952⟩,⟨(R u32 Z1200 32),(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1428,Z3465,Z1428,Z1428⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R Z2219 u105 105) u123 123),Z3901,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨Z1038,Z2678,Z4120,Z1038⟩,⟨(R Z1256 u17 17),(R Z3096 u59 59),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3560,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1552 u96 96),Z3722,(R u1 Z104 1)⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R (R Z2325 u105 105) u125 125),Z3944,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z1109 82),Z2768,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u82 Z1331 82),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u34 Z1912 34),Z3805,(R u39 (R u15 Z318 15) 39)⟩,⟨(R u112 Z821 112),(R u127 Z2420 127),Z4039,(R u112 Z821 112)⟩,⟨(R Z1176 u95 95),(R u127 Z2850 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3335,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u34 Z2122 34),Z3873,(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨(R u18 Z972 18),(R (R Z2619 u55 55) u59 59),Z4064,(R u18 Z972 18)⟩,⟨Z1212,Z2966,Z1212,Z1212⟩,⟨Z1440,Z3491,Z1440,Z1440⟩⟩,⟨⟨Z614,Z2226,Z3912,Z614⟩,⟨Z1051,(R (R Z2699 u100 100) u114 114),Z4128,Z1051⟩,⟨Z1274,(R (R Z3119 u123 123) u128 128),Z1274,Z1274⟩,⟨(R u32 Z1502 32),Z3591,(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u32 (R (R Z1631 u16 16) u31 31) 32),Z3739,(R u1 Z205 1)⟩,⟨Z720,Z2335,Z3951,Z720⟩,⟨(R u82 Z1120 82),Z2781,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1344,(R u63 Z3269 63),Z1344,Z1344⟩⟩,⟨⟨(R Z401 u104 104),(R u40 (R u39 Z1965 39) 40),Z3813,(R Z401 u104 104)⟩,⟨(R u82 Z910 82),(R (R u112 (R Z2482 u104 104) 112) u128 128),Z4046,(R u82 Z910 82)⟩,⟨(R Z1181 u95 95),(R Z2881 u55 55),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u32 Z1400 32),Z3375,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R u15 Z518 15),Z2172,Z3881,(R u15 Z518 15)⟩,⟨(R u82 Z998 82),(R (R (R Z2644 u99 99) u113 113) u123 123),(R u97 Z4094 97),(R u82 Z998 82)⟩,⟨Z1227,Z3004,Z1227,Z1227⟩,⟨(R (R Z1469 u31 31) u61 61),Z3500,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z619 15),Z2233,Z3918,(R u15 Z619 15)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2724 u55 55) u61 61),Z4132,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1288,(R Z3198 u61 61),Z1288,Z1288⟩,⟨(R u32 Z1513 32),Z3618,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R u39 Z1764 39),Z3763,(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z2349,Z3958,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1135,(R (R Z2802 u102 102) u114 114),Z1135,Z1135⟩,⟨(R (R Z1366 u31 31) u59 59),Z3318,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z408 1),(R u40 (R u39 Z2017 39) 40),Z3830,(R u1 Z408 1)⟩,⟨(R Z938 u17 17),(R (R u112 (R Z2486 u104 104) 112) u128 128),(R u97 Z4052 97),(R Z938 u17 17)⟩,⟨(R u32 Z1190 32),(R (R Z2911 u104 104) u128 128),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u32 Z1412 32),Z3460,(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z2195 u47 47) u59 59),Z3885,(R u15 Z529 15)⟩,⟨(R u82 Z1011 82),Z2655,(R u97 Z4102 97),(R u82 Z1011 82)⟩,⟨Z1236,Z3071,Z1236,Z1236⟩,⟨Z1478,Z3540,Z1478,Z1478⟩⟩,⟨⟨(R u15 Z630 15),(R u112 Z2256 112),Z3929,(R u15 Z630 15)⟩,⟨(R u18 Z1077 18),(R (R Z2748 u113 113) u125 125),Z4157,(R u18 Z1077 18)⟩,⟨(R u18 Z1303 18),Z3220,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1533,Z3639,Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1546,Z3706,(R u1 Z99 1)⟩,⟨Z654,(R (R Z2302 u47 47) u61 61),Z3937,Z654⟩,⟨(R u82 Z1103 82),Z2755,Z4163,(R u82 Z1103 82)⟩,⟨(R u82 Z1325 82),(R (R Z3227 u125 125) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u39 Z1867 39),Z3789,(R u39 (R u15 Z309 15) 39)⟩,⟨Z814,(R u112 Z2371 112),Z4032,Z814⟩,⟨(R (R Z1155 u31 31) u55 55),(R u127 Z2841 127),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3327,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z483 u2 2),(R Z2088 u33 33),Z3861,(R Z483 u2 2)⟩,⟨Z961,Z2594,Z4061,Z961⟩,⟨(R u32 Z1202 32),(R (R (R Z2960 u113 113) u123 123) u125 125),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1429,Z3467,Z1429,Z1429⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R Z2221 u99 99) u123 123),Z3902,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨Z1043,Z2682,Z4122,Z1043⟩,⟨(R Z1260 u17 17),Z3113,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3575,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z184,(R u32 Z1617 32),Z3733,Z184⟩,⟨Z671,(R (R Z2326 u101 101) u125 125),Z3945,Z671⟩,⟨(R u82 Z1113 82),(R Z2776 u50 50),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u82 Z1332 82),(R u63 Z3265 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u40 (R u34 Z1917 34) 40),Z3806,(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u112 Z2462 112),Z4040,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1177 u95 95),(R Z2855 u103 103),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1394,Z3337,Z1394,Z1394⟩⟩,⟨⟨Z512,(R u34 Z2128 34),Z3874,Z512⟩,⟨(R u18 Z981 18),(R (R Z2620 u55 55) u59 59),(R u97 Z4082 97),(R u18 Z981 18)⟩,⟨Z1214,Z2992,Z1214,Z1214⟩,⟨(R Z1442 u96 96),Z3493,(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩,⟨⟨Z616,Z2227,Z3914,Z616⟩,⟨Z1053,Z2700,Z4129,Z1053⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z3120 u123 123) u128 128),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u32 Z1503 32),Z3596,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3741,(R u1 Z206 1)⟩,⟨Z721,Z2337,Z3955,Z721⟩,⟨(R u82 Z1121 82),Z2788,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1355,(R u63 (R u32 Z3271 32) 63),Z1355,Z1355⟩⟩,⟨⟨(R Z403 u104 104),(R u39 Z1971 39),Z3823,(R Z403 u104 104)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u112 (R Z2483 u104 104) 112),Z4047,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,(R (R Z2906 u104 104) u128 128),Z1182,Z1182⟩,⟨(R u32 Z1401 32),Z3415,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨(R u15 Z519 15),Z2185,Z3882,(R u15 Z519 15)⟩,⟨(R u82 Z1000 82),(R (R (R Z2646 u99 99) u113 113) u123 123),(R u97 Z4096 97),(R u82 Z1000 82)⟩,⟨(R Z1232 u96 96),(R (R Z3015 u106 106) u114 114),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3505,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z620 15),Z2239,Z3923,(R u15 Z620 15)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2726 u55 55) u61 61),Z4153,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1290 18),(R Z3199 u61 61),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u32 Z1515 32),Z3619,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨Z300,(R u34 Z1801 34),Z3765,Z300⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R Z2355 u48 48),Z3959,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1141,(R (R Z2804 u102 102) u114 114),Z1141,Z1141⟩,⟨(R (R Z1367 u31 31) u59 59),Z3319,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z417 1),(R u40 (R u39 Z2021 39) 40),Z3835,(R u1 Z417 1)⟩,⟨(R Z940 u17 17),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z4054,(R Z940 u17 17)⟩,⟨(R u32 Z1191 32),Z2912,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u32 Z1413 32),Z3462,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z2196 u47 47) u59 59),Z3886,(R u15 Z530 15)⟩,⟨(R u82 Z1012 82),Z2656,Z4114,(R u82 Z1012 82)⟩,⟨Z1247,(R Z3092 u59 59),Z1247,Z1247⟩,⟨Z1490,Z3543,Z1490,Z1490⟩⟩,⟨⟨(R u15 Z631 15),(R u112 Z2268 112),Z3930,(R u15 Z631 15)⟩,⟨(R u18 Z1081 18),(R (R Z2750 u101 101) u125 125),Z4158,(R u18 Z1081 18)⟩,⟨(R u82 Z1316 82),Z3221,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1534,Z3641,Z1534,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z1547 u96 96),Z3719,(R u1 Z101 1)⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R (R Z2323 u101 101) u105 105) u125 125),Z3938,(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z1107 82),Z2761,Z4164,(R u82 Z1107 82)⟩,⟨(R u82 Z1328 82),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1872,Z3791,(R u39 Z310 39)⟩,⟨(R u112 Z816 112),(R u127 (R u112 Z2411 112) 127),Z4034,(R u112 Z816 112)⟩,⟨Z1156,(R u127 Z2843 127),Z1156,Z1156⟩,⟨(R (R Z1390 u95 95) u123 123),Z3328,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z497,(R Z2089 u33 33),Z3866,Z497⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2615 u55 55) u59 59),Z4062,(R (R Z964 u67 67) u81 81)⟩,⟨Z1205,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z1205,Z1205⟩,⟨Z1430,Z3488,Z1430,Z1430⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R (R (R Z2222 u99 99) u105 105) u123 123),(R u97 Z3905 97),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R Z1044 u17 17),Z2691,Z4123,(R Z1044 u17 17)⟩,⟨Z1262,Z3117,Z1262,Z1262⟩,⟨Z1500,Z3579,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z3735,(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R Z694 u16 16),(R (R (R Z2328 u101 101) u105 105) u125 125),(R u97 Z3948 97),(R Z694 u16 16)⟩,⟨(R u82 Z1114 82),(R Z2778 u50 50),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u82 Z1334 82),(R u63 Z3266 63),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103),(R u34 Z1922 34),Z3808,(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103)⟩,⟨(R u82 Z906 82),(R u112 Z2465 112),Z4044,(R u82 Z906 82)⟩,⟨(R Z1179 u95 95),Z2859,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u32 Z1395 32),Z3339,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u15 Z513 15),(R u34 Z2134 34),Z3875,(R u15 Z513 15)⟩,⟨(R u18 Z983 18),(R (R (R Z2641 u99 99) u113 113) u123 123),(R u97 Z4084 97),(R u18 Z983 18)⟩,⟨Z1215,Z2995,Z1215,Z1215⟩,⟨Z1447,Z3495,Z1447,Z1447⟩⟩,⟨⟨Z617,Z2231,Z3915,Z617⟩,⟨Z1058,(R (R Z2721 u55 55) u61 61),Z4130,Z1058⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z3122 u123 123) u128 128),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u32 Z1504 32),Z3613,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u39 Z1751 39),Z3742,(R u1 Z211 1)⟩,⟨(R u15 Z735 15),Z2339,Z3956,(R u15 Z735 15)⟩,⟨Z1129,Z2794,Z1129,Z1129⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 (R u32 Z3273 32) 63),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R Z404 u104 104),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3826,(R Z404 u104 104)⟩,⟨Z917,(R (R u112 Z2484 112) u128 128),Z4048,Z917⟩,⟨(R u32 Z1184 32),(R (R Z2909 u104 104) u128 128),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u32 Z1406 32),Z3451,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z2191 u47 47) u59 59),Z3883,(R u15 Z524 15)⟩,⟨(R u82 Z1007 82),Z2647,(R u97 Z4098 97),(R u82 Z1007 82)⟩,⟨(R Z1233 u96 96),(R (R Z3016 u106 106) u114 114),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3521,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z621 15),Z2243,Z3924,(R u15 Z621 15)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2730,Z4154,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u18 Z1293 18),(R Z3200 u61 61),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u32 Z1516 32),Z3620,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u15 Z302 15),(R u40 (R u34 Z1810 34) 40),Z3773,(R u15 Z302 15)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u112 Z2358 112),Z3960,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2805 u102 102) u114 114),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1370,Z3323,Z1370,Z1370⟩⟩,⟨⟨(R u1 Z421 1),Z2065,Z3837,(R u1 Z421 1)⟩,⟨Z948,Z2499,Z4055,Z948⟩,⟨(R u32 Z1197 32),(R (R Z2933 u59 59) u61 61),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1423,Z3463,Z1423,Z1423⟩⟩,⟨⟨(R u15 Z531 15),Z2203,Z3895,(R u15 Z531 15)⟩,⟨Z1023,Z2664,Z4118,Z1023⟩,⟨Z1248,(R Z3093 u59 59),Z1248,Z1248⟩,⟨(R (R Z1495 u95 95) u125 125),Z3546,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z2297 u47 47) u61 61),Z3934,(R u15 Z632 15)⟩,⟨(R u18 Z1087 18),(R (R (R Z2751 u101 101) u113 113) u125 125),Z4160,(R u18 Z1087 18)⟩,⟨(R u82 Z1319 82),(R (R Z3224 u125 125) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1535,Z3683,Z1535,Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z1548 u96 96),Z3721,(R u1 Z102 1)⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R (R Z2324 u101 101) u105 105),Z3939,(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z1108 82),Z2767,Z4167,(R u82 Z1108 82)⟩,⟨(R u82 Z1329 82),(R u127 Z3260 127),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u40 (R u34 Z1906 34) 40),Z3803,(R u39 (R u15 Z315 15) 39)⟩,⟨(R u112 Z818 112),(R u127 (R u112 Z2414 112) 127),(R u97 Z4037 97),(R u112 Z818 112)⟩,⟨Z1161,(R u127 Z2847 127),Z1161,Z1161⟩,⟨(R (R Z1392 u95 95) u123 123),Z3333,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R u34 Z2119 34),Z3868,(R (R (R Z509 u66 66) u73 73) u106 106)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2616 u55 55) u59 59),Z4063,(R (R Z966 u67 67) u81 81)⟩,⟨Z1211,Z2965,Z1211,Z1211⟩,⟨Z1436,Z3489,Z1436,Z1436⟩⟩,⟨⟨Z613,Z2223,Z3908,Z613⟩,⟨(R Z1046 u17 17),(R (R Z2696 u100 100) u114 114),Z4127,(R Z1046 u17 17)⟩,⟨Z1268,(R (R Z3118 u123 123) u128 128),Z1268,Z1268⟩,⟨(R u32 Z1501 32),Z3589,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u32 (R (R Z1630 u16 16) u31 31) 32),Z3738,(R u1 Z195 1)⟩,⟨(R Z695 u16 16),Z2329,Z3950,(R Z695 u16 16)⟩,⟨(R u82 Z1115 82),(R Z2779 u50 50),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1341,(R u63 (R u32 Z3268 32) 63),Z1341,Z1341⟩⟩,⟨⟨Z356,(R u40 (R u39 Z1962 39) 40),Z3810,Z356⟩,⟨(R u82 Z907 82),(R u112 Z2468 112),Z4045,(R u82 Z907 82)⟩,⟨(R Z1180 u95 95),Z2872,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u32 Z1399 32),Z3341,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨(R u15 Z517 15),Z2170,Z3880,(R u15 Z517 15)⟩,⟨(R u82 Z997 82),(R (R Z2642 u113 113) u123 123),(R u97 Z4092 97),(R u82 Z997 82)⟩,⟨Z1218,Z2998,Z1218,Z1218⟩,⟨Z1453,Z3496,Z1453,Z1453⟩⟩,⟨⟨Z618,Z2232,Z3916,Z618⟩,⟨Z1064,(R (R Z2722 u55 55) u61 61),Z4131,Z1064⟩,⟨(R (R Z1286 u73 73) u81 81),Z3177,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1510,Z3614,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),(R u39 Z1763 39),Z3756,(R Z270 u2 2)⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z2348,Z3957,(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨Z1132,(R (R Z2800 u102 102) u114 114),Z1132,Z1132⟩,⟨(R (R Z1364 u31 31) u59 59),Z3317,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R Z405 u104 104),(R u40 (R u39 Z2014 39) 40),Z3829,(R Z405 u104 104)⟩,⟨Z935,(R (R u112 (R Z2485 u104 104) 112) u128 128),Z4049,Z935⟩,⟨(R u32 Z1187 32),(R (R Z2910 u104 104) u128 128),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u32 Z1407 32),Z3456,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z2193 u47 47) u59 59),Z3884,(R u15 Z525 15)⟩,⟨(R u82 Z1009 82),Z2652,(R u97 Z4100 97),(R u82 Z1009 82)⟩,⟨Z1235,(R (R Z3017 u106 106) u114 114),Z1235,Z1235⟩,⟨(R (R Z1473 u31 31) u61 61),Z3524,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z622 15),(R u112 Z2255 112),(R u97 Z3927 97),(R u15 Z622 15)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R (R Z2747 u101 101) u113 113) u125 125),Z4155,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u18 Z1299 18),(R Z3201 u61 61),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1532,Z3632,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u15 Z305 15),(R u39 Z1854 39),Z3774,(R u15 Z305 15)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u112 Z2359 112),(R u97 Z4021 97),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u127 Z2834 127),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1375,Z3324,Z1375,Z1375⟩⟩,⟨⟨(R u1 Z423 1),Z2076,Z3854,(R u1 Z423 1)⟩,⟨Z950,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4059,Z950⟩,⟨(R u32 Z1199 32),(R (R Z2935 u59 59) u61 61),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1424,Z3464,Z1424,Z1424⟩⟩,⟨⟨Z548,(R (R (R Z2217 u99 99) u105 105) u123 123),Z3896,Z548⟩,⟨Z1032,Z2665,Z4119,Z1032⟩,⟨Z1254,(R Z3094 u59 59),Z1254,Z1254⟩,⟨(R (R Z1496 u95 95) u125 125),Z3559,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z2299 u47 47) u61 61),Z3935,(R u15 Z633 15)⟩,⟨(R u18 Z1089 18),(R (R (R Z2752 u101 101) u113 113) u125 125),Z4161,(R u18 Z1089 18)⟩,⟨(R u82 Z1322 82),(R (R Z3225 u125 125) u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1536,Z3684,Z1536,Z1536⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
