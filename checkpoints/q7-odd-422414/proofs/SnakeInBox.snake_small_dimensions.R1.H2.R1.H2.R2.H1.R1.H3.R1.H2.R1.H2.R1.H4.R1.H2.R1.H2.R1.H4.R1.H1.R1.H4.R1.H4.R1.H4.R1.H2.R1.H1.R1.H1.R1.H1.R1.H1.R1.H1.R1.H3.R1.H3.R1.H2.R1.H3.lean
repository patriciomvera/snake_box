import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695688749) (lf 8265118743802991411352) (lf 3408225)) (node (lf 9731956871) (lf 66524816023607) (lf 66527500755017) (lf 9664544784)) (node (lf 10330573028832560988180) (lf 12027664485213765386246) (lf 13872528070710125199416) (lf 12482723886)) (node (lf 1466531) (lf 6241820755) (lf 3490079) (lf 1597552))) (node (node (lf 4764852231) (lf 32439284441139) (lf 8389369885) (lf 3342701)) (node (lf 1812127763) (lf 1414162721943142426) (lf 68726792478765) (lf 10201374744)) (node (lf 237595) (lf 15638143177) (lf 16980549853) (lf 12214362166)) (node (lf 30239724199943) (lf 48934106587207) (lf 3359031) (lf 15033221216))) (node (node (lf 92919001325703) (lf 133603213598867) (lf 6510321753) (lf 3424633)) (node (lf 10182981059645284720658) (lf 1135009372759752860) (lf 1666395641519685682) (lf 123155772080156)) (node (lf 1279072873654468628) (lf 15906480331) (lf 3187075) (lf 123157785346106)) (node (lf 15637749897) (lf 66526426882133) (lf 3506497) (lf 16913309820))) (node (node (lf 7453250302387237781643) (lf 31339772796951) (lf 860261) (lf 3309953)) (node (lf 5838659591) (lf 1663171) (lf 112434528969722038816768052) (lf 1597603)) (node (lf 123705863938201) (lf 1728595) (lf 3178773) (lf 12885770304)) (node (lf 1417387) (lf 136903762043093) (lf 3244369) (lf 1417387)))) (node (node (node (lf 1597575) (lf 62126769446959) (lf 6241804315) (lf 3539297)) (node (lf 1140957193) (lf 66524279119897) (lf 108807751488355205353373736) (lf 138548129792016)) (node (lf 119307817394327) (lf 14430036103) (lf 136905574121688) (lf 14362001454)) (node (lf 1417379) (lf 7852433429) (lf 3309861) (lf 16912449603))) (node (node (lf 10134560903) (lf 32439284424723) (lf 53332555702301) (lf 3457393)) (node (lf 5570453523) (lf 12953542829) (lf 130307430383788) (lf 10201464856)) (node (lf 221203) (lf 7181262859) (lf 8658067577) (lf 12214640694)) (node (lf 100616656707719) (lf 1540279456911376406) (lf 3522871) (lf 136354475212896))) (node (node (lf 1138699) (lf 8929061900174174208146) (lf 15101296800) (lf 3219847)) (node (lf 1237015) (lf 175926222979120) (lf 134156727894226) (lf 10469900316)) (node (lf 14832378013) (lf 1663175) (lf 3293443) (lf 12483117114)) (node (lf 58827026571307) (lf 53332287348761) (lf 3195205) (lf 16643981414))) (node (node (lf 86321394720907) (lf 1396146674501730326) (lf 1908965) (lf 10939924496)) (node (lf 118207768879251) (lf 11953940565911115726914) (lf 136905641320661) (lf 15033720928)) (node (lf 106113677861009) (lf 7718232147) (lf 3375385) (lf 138551351017536)) (node (lf 1417357) (lf 123709622509721) (lf 3408215) (lf 1417357)))) (node (node (node (lf 1335443) (lf 62126769446929) (lf 190221686226970) (lf 3424615)) (node (lf 792713258540826760) (lf 66524279021593) (lf 1630362445917470794) (lf 10200924184)) (node (lf 7969714099905612644488) (lf 7047028807) (lf 136905574121688) (lf 835630)) (node (lf 1876137) (lf 14295916693) (lf 3440943) (lf 15369683030))) (node (node (lf 11208351879) (lf 92487031301390908245950482) (lf 123709890928797) (lf 3473779)) (node (lf 10403111059) (lf 16980074669) (lf 70926084186161) (lf 10940022812)) (node (lf 3959644179) (lf 1679437) (lf 8658034801) (lf 12214730806)) (node (lf 3825606697) (lf 118211661586583) (lf 3440955) (lf 1876074))) (node (node (lf 5033287691) (lf 7852204085) (lf 63229100089443) (lf 3359103)) (node (lf 1677910023) (lf 1441222253865271344) (lf 2007157) (lf 376867)) (node (lf 1812127759) (lf 7583932433) (lf 3482023) (lf 138550948364346)) (node (lf 58827831861259) (lf 53332287332377) (lf 3342661) (lf 16643981418))) (node (node (lf 918828892453707914) (lf 12282380438) (lf 1612345848116297798) (lf 105562780467216)) (node (lf 118209782145171) (lf 1876169) (lf 139104933028021) (lf 1335402)) (node (lf 1008894837687255184) (lf 102158438002440724053245970) (lf 3375389) (lf 15033983072)) (node (lf 26941189316623) (lf 136904298930389) (lf 3539287) (lf 26941189316623)))) (node (node (node (lf 1006706695) (lf 97318323159184) (lf 6510321741) (lf 3441003)) (node (lf 1204243) (lf 1414162721943142426) (lf 1941613) (lf 10201096216)) (node (lf 1269787) (lf 7047028745) (lf 1711438235534524508) (lf 16643981358)) (node (lf 1026919682631073954) (lf 16443482325) (lf 3162419) (lf 133055269191766))) (node (node (lf 7305658333200028598407) (lf 102816485367955) (lf 139103053652125) (lf 3309941)) (node (lf 14161436819) (lf 12953428125) (lf 1990771) (lf 105563585773596)) (node (lf 85772310036618) (lf 893005) (lf 8657969217) (lf 105565599039546)) (node (lf 11342766217) (lf 118761685827734) (lf 3350935) (lf 16242221170))) (node (node (lf 10403045515) (lf 1482901) (lf 125359560868002) (lf 3473791)) (node (lf 47832447000599) (lf 614467) (lf 68727329415253) (lf 12482723875)) (node (lf 19193315342) (lf 7584096273) (lf 3244301) (lf 123158187999296)) (node (lf 3288703019) (lf 66526963769369) (lf 3244363) (lf 16912449648))) (node (node (lf 3154239499) (lf 35737953558581) (lf 1908841) (lf 123154966773776)) (node (lf 963870385950048390) (lf 1026937276964864194) (lf 2039929) (lf 16643981347)) (node (lf 417827) (lf 963886882651390098) (lf 3359007) (lf 1597542)) (node (lf 1360113478899384334) (lf 123709622395033) (lf 3490139) (lf 1360113478899384334))))) (node (node (node (node (lf 1138823) (lf 35737416622121) (lf 9150562459341049888920) (lf 3440993)) (node (lf 79174434898054) (lf 66524279136281) (lf 66527500754985) (lf 9664593936)) (node (lf 10330573028832560988168) (lf 12027736542807803314182) (lf 13872528070710125068344) (lf 12885426222)) (node (lf 1859747) (lf 7852433491) (lf 3522847) (lf 16241942642))) (node (node (lf 4764917767) (lf 63225610018867) (lf 68725987057749) (lf 3285391)) (node (lf 3422740499) (lf 12550824107) (lf 68727060930637) (lf 15369175064)) (node (lf 32437539397643) (lf 14564270217) (lf 16980484317) (lf 13087719478)) (node (lf 56628540203047) (lf 48934106587159) (lf 3408183) (lf 15033253984))) (node (node (lf 92919001391241) (lf 6863008549520194945170) (lf 1585337444088905816) (lf 3449251)) (node (lf 10182981059645553156114) (lf 1135012671294636188) (lf 1666395090623021106) (lf 15369207836)) (node (lf 1279072873654468620) (lf 13758980237) (lf 3195139) (lf 12483076154)) (node (lf 1044931881915957384) (lf 48934106603545) (lf 3522881) (lf 868454))) (node (node (lf 15944059559947) (lf 31339772698647) (lf 893029) (lf 83572547584016)) (node (lf 5838921751) (lf 1728707) (lf 112434676543674628493180980) (lf 14362001443)) (node (lf 106113677893777) (lf 5839167571) (lf 3227925) (lf 12885819456)) (node (lf 11611234445) (lf 119311441764505) (lf 3293521) (lf 11611234445)))) (node (node (node (lf 1204363) (lf 62125695688721) (lf 6241738779) (lf 3162467)) (node (lf 10035244958226898321416) (lf 35737953443865) (lf 136904835670185) (lf 85772107743256)) (node (lf 119307280507017) (lf 963880284776317062) (lf 16712106216) (lf 15033172014)) (node (lf 1482915) (lf 14564368595) (lf 3326245) (lf 16913031292))) (node (node (lf 11208302727) (lf 63225878470707) (lf 68725987057693) (lf 3482023)) (node (lf 82814444134824463330082835) (lf 12953542813) (lf 70926084186217) (lf 133051108442136)) (node (lf 3959644171) (lf 12175328511995280900106) (lf 8658067569) (lf 15369420854)) (node (lf 92370185240710) (lf 119311441748167) (lf 3277113) (lf 138553498501216))) (node (node (lf 1006739467) (lf 1482805) (lf 15101264032) (lf 3375485)) (node (lf 1677910035) (lf 1441222253865271344) (lf 134156727894194) (lf 133051376877596)) (node (lf 121506572181645) (lf 1630351) (lf 3326211) (lf 12483166266)) (node (lf 32438747488267) (lf 66526426882121) (lf 3227973) (lf 16912449638))) (node (node (lf 112709673787531) (lf 1396146124410372118) (lf 1941733) (lf 9664053264)) (node (lf 100615582834823) (lf 1679555) (lf 136905641320629) (lf 1876003)) (node (lf 123705863905425) (lf 5839151123) (lf 3424537) (lf 14362001475)) (node (lf 1941677) (lf 136903762043081) (lf 3424599) (lf 1941677)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 190221015138330) (lf 3457383)) (node (lf 792721505079378060) (lf 94298575369917379513745432) (lf 1630362445917470762) (lf 100065759117336)) (node (lf 972861642219094152) (lf 729161) (lf 2072701) (lf 868398)) (node (lf 1482925) (lf 14832836821) (lf 3457327) (lf 14362132566))) (node (node (lf 11208417415) (lf 92487031319405306755432466) (lf 139103322218701) (lf 3506547)) (node (lf 12013723795) (lf 16980074653) (lf 7584194609) (lf 10469359644)) (node (lf 102814874558611) (lf 630859) (lf 8658034785) (lf 133053121708086)) (node (lf 7046832169) (lf 118761685926086) (lf 3473723) (lf 917605))) (node (node (lf 2885902347) (lf 1482931) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 3691192343) (lf 12953460897) (lf 68727597867123) (lf 1335342)) (node (lf 157231907782670) (lf 7584096329) (lf 3514795) (lf 12885450816)) (node (lf 102815948431499) (lf 66526426865689) (lf 3211591) (lf 16912449642))) (node (node (lf 1171471) (lf 100617260679318) (lf 1612345848116297766) (lf 9664225296)) (node (lf 118209782145159) (lf 1745101) (lf 9150688575524852891828) (lf 917539)) (node (lf 1008911880453062808) (lf 133605092925651) (lf 3391773) (lf 1876035)) (node (lf 25841409253391) (lf 123709622493337) (lf 3211609) (lf 25841409253391)))) (node (node (node (lf 2617319431) (lf 105564995944592) (lf 8389402717) (lf 3457387)) (node (lf 1543675923) (lf 172627285393450) (lf 68727060930667) (lf 13087473688)) (node (lf 1946378259) (lf 14564270279) (lf 1711438235534458972) (lf 16912449582)) (node (lf 1368103) (lf 14832803989) (lf 3277107) (lf 136353804124246))) (node (node (lf 13745036271623) (lf 102816619585683) (lf 1008927826794610844) (lf 3342709)) (node (lf 7748434236364146507923) (lf 16980123821) (lf 64329148424243) (lf 10469531676)) (node (lf 1286173) (lf 630797) (lf 8657838145) (lf 12482797626)) (node (lf 15637749927) (lf 118211594469526) (lf 3375425) (lf 16643981413))) (node (node (lf 11476787339) (lf 2007221) (lf 1089996469384528034) (lf 3506559)) (node (lf 3691175955) (lf 680003) (lf 68727329415221) (lf 12483584058)) (node (lf 157231907782670) (lf 1513271053890715720) (lf 3326223) (lf 12885729344)) (node (lf 7315267629) (lf 66526426767385) (lf 3293515) (lf 136355683172466))) (node (node (lf 3154239495) (lf 31339772813337) (lf 66528037642343) (lf 9664503824)) (node (lf 1253401) (lf 1630279) (lf 66528306077785) (lf 16644333688)) (node (lf 811043) (lf 1089987672217763986) (lf 3408159) (lf 868419)) (node (lf 1360112928808026126) (lf 136904298930329) (lf 3539291) (lf 1360112928808026126))))) (node (node (node (node (lf 1204359) (lf 62125695688745) (lf 9150593986187708924056) (lf 3490145)) (node (lf 1187857) (lf 35737953542169) (lf 66528037642313) (lf 133050571571216)) (node (lf 88520954929301) (lf 14430052551) (lf 13872528070709319761976) (lf 548910)) (node (lf 10773348927599370633250) (lf 7852499029) (lf 3178789) (lf 16643981379))) (node (node (lf 4765048839) (lf 63225878454323) (lf 53332555767837) (lf 3375473)) (node (lf 5570224147) (lf 102816283967642) (lf 68727060930605) (lf 10201382936)) (node (lf 3959660571) (lf 1663051) (lf 139104597410012) (lf 117659958689846)) (node (lf 56628003266567) (lf 1540279456911474758) (lf 3424567) (lf 15033303136))) (node (node (lf 110511187435657) (lf 8929061901273753084066) (lf 15101296856) (lf 3506553)) (node (lf 86321931657363) (lf 1581121) (lf 134706483716275) (lf 10469818396)) (node (lf 10805813403) (lf 14832738445) (lf 3260675) (lf 15369453626)) (node (lf 1400875) (lf 53332287348809) (lf 3547567) (lf 917606))) (node (node (lf 24740957921293) (lf 1396146674501828646) (lf 958565) (lf 85771570872336)) (node (lf 84023517546404981246148614) (lf 1859779) (lf 112434676557187076642734132) (lf 14362632278)) (node (lf 123705863938193) (lf 7718215763) (lf 3277077) (lf 133053792796736)) (node (lf 1450157) (lf 123709622509769) (lf 3162451) (lf 1450157)))) (node (node (node (lf 1335435) (lf 62126769446957) (lf 190221686292554) (lf 3228003)) (node (lf 6493974569610265067656) (lf 66524816023593) (lf 128108407095464) (lf 10200834072)) (node (lf 119307280490633) (lf 1646665) (lf 16712106200) (lf 827438)) (node (lf 1417385) (lf 14832804051) (lf 3359023) (lf 123159664394326))) (node (node (lf 13355786375) (lf 63225610002451) (lf 68725718556701) (lf 3391859)) (node (lf 10134659219) (lf 16980123835) (lf 7584194665) (lf 136349643374616)) (node (lf 221195) (lf 13758980235) (lf 8658067553) (lf 12214648886)) (node (lf 1384489) (lf 119311441748119) (lf 3359035) (lf 1876070))) (node (node (lf 1812062219) (lf 3825639475) (lf 123709823844512) (lf 3391869)) (node (lf 30238247673875) (lf 175930450911288) (lf 134156727763122) (lf 136349911810076)) (node (lf 14832345237) (lf 13557612686) (lf 3350935) (lf 133053390143546)) (node (lf 58827831894059) (lf 66526426882073) (lf 3260741) (lf 917610))) (node (node (lf 112710479126669) (lf 100617327796375) (lf 2007269) (lf 100065222246416)) (node (lf 118207768879239) (lf 1679561) (lf 139104664576213) (lf 1335398)) (node (lf 123708011454617) (lf 63227757748243) (lf 3490073) (lf 14362894422)) (node (lf 26941189349415) (lf 119311441666201) (lf 3473751) (lf 26941189349415)))) (node (node (node (lf 873787397950750854) (lf 106114751733905) (lf 1810525) (lf 3342697)) (node (lf 792721505079378056) (lf 1531963) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 972865490711134344) (lf 860233) (lf 14020102025498824900700) (lf 917550)) (node (lf 1876141) (lf 16443449557) (lf 3506479) (lf 14362165334))) (node (node (lf 13355901063) (lf 102816619602099) (lf 123709890863261) (lf 3539315)) (node (lf 14161207443) (lf 12953493661) (lf 7584161841) (lf 100066027552796)) (node (lf 102814874558603) (lf 7315497035) (lf 8658034753) (lf 136351656640566)) (node (lf 7046897705) (lf 972895731106496662) (lf 3506491) (lf 1876080))) (node (node (lf 5033385995) (lf 12148170901) (lf 106994141352965631956762658) (lf 3408255)) (node (lf 5838675991) (lf 12953452704) (lf 66528306159701) (lf 12214255651)) (node (lf 19193348118) (lf 6510157841) (lf 3547567) (lf 13087801408)) (node (lf 102266125508770) (lf 66526963769417) (lf 3342663) (lf 16241279088))) (node (node (lf 1140973579) (lf 12282282134) (lf 1612345848116068390) (lf 13087408144)) (node (lf 819738705199775878) (lf 1876173) (lf 9298262528114529304756) (lf 1335408)) (node (lf 319523) (lf 133605092909203) (lf 3490077) (lf 1876163)) (node (lf 1360113478899417126) (lf 136903762026649) (lf 3359067) (lf 1360113478899417126)))) (node (node (node (lf 1543626759) (lf 105564995911824) (lf 6510321693) (lf 3178861)) (node (lf 1812111379) (lf 172627285393434) (lf 62129722712141) (lf 117657945423896)) (node (lf 1946378251) (lf 15638012103) (lf 1711436585663037532) (lf 102266795671606)) (node (lf 30239724216359) (lf 16443416725) (lf 3309875) (lf 138552827412566))) (node (node (lf 40133852274697) (lf 133603213631667) (lf 1135028616360984732) (lf 3252619)) (node (lf 15944596496403) (lf 16980123805) (lf 1666395641519816786) (lf 13087506460)) (node (lf 51129237069845) (lf 7315496973) (lf 116061638501487749844697152) (lf 13087752250)) (node (lf 11879653513) (lf 1777753) (lf 3440961) (lf 16644874360))) (node (node (lf 13624369291) (lf 1499191) (lf 1876069) (lf 3539327)) (node (lf 5838659603) (lf 811075) (lf 68727597867093) (lf 12885426211)) (node (lf 88521223381137) (lf 1513262256455483408) (lf 3375377) (lf 15369502784)) (node (lf 7315234829) (lf 103972048106303450790821912) (lf 3178833) (lf 138554706460786))) (node (node (lf 9961448974183116652550) (lf 35737953558569) (lf 62129454243913) (lf 15369109520)) (node (lf 31337759301641) (lf 56630687899719) (lf 66528305946681) (lf 16912769148)) (node (lf 1368227) (lf 1089988771729391762) (lf 3440927) (lf 1597546)) (node (lf 1450033) (lf 136903761928345) (lf 3318163) (lf 1450033))))) (node (node (node (node (lf 1335431) (lf 35737416622097) (lf 6241804363) (lf 3514795)) (node (lf 26939175854093) (lf 66524816023605) (lf 66528037642281) (lf 136349106503696)) (node (lf 84122774184073) (lf 13490512007) (lf 136905641238745) (lf 1597486)) (node (lf 1384611) (lf 6241820693) (lf 3260709) (lf 16644595832))) (node (node (lf 9597689991) (lf 63225475784723) (lf 68725987057741) (lf 3408241)) (node (lf 3422773267) (lf 12953542837) (lf 110016824881924623227781164) (lf 10201415704)) (node (lf 3959644179) (lf 7181279307) (lf 3129472) (lf 123157516910646)) (node (lf 56628540137479) (lf 1540279456911474710) (lf 3506487) (lf 133055940280416))) (node (node (lf 900812294652502150) (lf 8929043885775664726162) (lf 123709823844512) (lf 3187075)) (node (lf 954862087519248530) (lf 70922862534705) (lf 134706483585203) (lf 10469851164)) (node (lf 10805813389) (lf 1062970472097464460) (lf 3285391) (lf 12483084346)) (node (lf 32438747504683) (lf 66526963769431) (lf 3178821) (lf 16241279078))) (node (node (lf 9887797121270329483274) (lf 1396146674501828630) (lf 1876195) (lf 9663963152)) (node (lf 100615582834835) (lf 630857) (lf 139104933028083) (lf 15033172003)) (node (lf 123708011454621) (lf 63227623530515) (lf 3277079) (lf 136352327729216)) (node (lf 11879686285) (lf 136904298930391) (lf 3359063) (lf 11879686285)))) (node (node (node (lf 1597579) (lf 62126769446953) (lf 190221686292506) (lf 3309923)) (node (lf 720655664502898824) (lf 66524816023577) (lf 59930565173323) (lf 10939990040)) (node (lf 720660063086346376) (lf 598087) (lf 16712007896) (lf 1876014)) (node (lf 1482921) (lf 16443416787) (lf 3408175) (lf 14362124374))) (node (node (lf 10134610055) (lf 92484965266054652776169490) (lf 139103322218709) (lf 3424627)) (node (lf 12013707411) (lf 16980074677) (lf 62129722695729) (lf 138548666662936)) (node (lf 483355) (lf 112163810721930) (lf 8658067521) (lf 12214681654)) (node (lf 3825541159) (lf 119311441649815) (lf 3391803) (lf 868453))) (node (node (lf 2885804043) (lf 7852171315) (lf 1859683) (lf 3416479)) (node (lf 47830433718291) (lf 175930450911280) (lf 133605831098546) (lf 138548935098396)) (node (lf 8117288054694580748428) (lf 7584096333) (lf 3449251) (lf 136351925076026)) (node (lf 58827026554891) (lf 66526963769429) (lf 3293509) (lf 16241279082))) (node (node (lf 774704907479523466) (lf 12282380454) (lf 56631493189671) (lf 102264245534736)) (node (lf 118209782161559) (lf 1745097) (lf 139104933028053) (lf 868387)) (node (lf 123708011454609) (lf 7718199315) (lf 3522841) (lf 15033172035)) (node (lf 26941189349391) (lf 136903762043033) (lf 3490135) (lf 26941189349391)))) (node (node (node (lf 1105927) (lf 105564995944616) (lf 6510321749) (lf 3391851)) (node (lf 792721505079361672) (lf 32439015923739) (lf 1630361895557480490) (lf 105563317338136)) (node (lf 972865490711117960) (lf 598025) (lf 1711438235534524524) (lf 16241279022)) (node (lf 1876149) (lf 14564368533) (lf 3522863) (lf 14362214486))) (node (node (lf 13356032135) (lf 133602945179827) (lf 139103322218653) (lf 3277173)) (node (lf 14161240211) (lf 16980123829) (lf 13577380161132188991536) (lf 102265050841116)) (node (lf 837755303000948874) (lf 761933) (lf 8657969249) (lf 138550679928886)) (node (lf 11879653543) (lf 118761685926038) (lf 3522875) (lf 16241279077))) (node (node (lf 13624254603) (lf 16443154611) (lf 106994141370980030466244642) (lf 3441023)) (node (lf 30238247673863) (lf 581699) (lf 66528306159669) (lf 12215148598)) (node (lf 19193348110) (lf 7583899665) (lf 3383707) (lf 117660629778496)) (node (lf 94569476931722) (lf 53332287234073) (lf 3162443) (lf 16643981424))) (node (node (lf 3154255887) (lf 100617260679318) (lf 1612345298024710182) (lf 117657408552976)) (node (lf 963853893275631750) (lf 1876181) (lf 9298276040562678857908) (lf 16241680498)) (node (lf 352291) (lf 1089988771796639938) (lf 3522845) (lf 835651)) (node (lf 1360113478899417102) (lf 136904298930377) (lf 3391835) (lf 1360113478899417102)))) (node (node (node (lf 2617368583) (lf 1466419) (lf 8389369941) (lf 3244397)) (node (lf 3422724115) (lf 172627285327898) (lf 62129722712109) (lf 123155503644696)) (node (lf 3959660571) (lf 13490512009) (lf 16980549869) (lf 105565330604086)) (node (lf 56628003282983) (lf 1761367) (lf 3326259) (lf 15369764960))) (node (node (lf 84122371432583) (lf 133602945163411) (lf 1843297) (lf 3375481)) (node (lf 46731190542357) (lf 16979959965) (lf 1666395641519816754) (lf 117658213859356)) (node (lf 10478164980977407000588) (lf 14832738507) (lf 3162371) (lf 117660227125306)) (node (lf 15637815465) (lf 53332287348821) (lf 3473729) (lf 16912449637))) (node (node (lf 13624500363) (lf 31339772796967) (lf 827491) (lf 3277185)) (node (lf 3691175943) (lf 1630403) (lf 68727597867061) (lf 12886237248)) (node (lf 106113677893785) (lf 1513271052548505616) (lf 3424531) (lf 12885737536)) (node (lf 11879686315) (lf 123709622509781) (lf 3211601) (lf 138555109113976))) (node (node (lf 9731956875) (lf 35737953558553) (lf 62129454243881) (lf 9664512016)) (node (lf 10330573011789929414664) (lf 56630687883271) (lf 13872528070710125199448) (lf 12214255662)) (node (lf 1400995) (lf 5973385299) (lf 3473695) (lf 917571)) (node (lf 35737416622125) (lf 9150593986187843240136) (lf 3375457) (lf 35737416622125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f8633c820b0e15 0x1f8e10582110e05 0x1f8c33582090ce1 0xb5c16e84708cd7) (w 0x5d40bd84728fc7 0x1f9e03b81f68fcb 0x16ec2bcc6530af1 0x16423f5c1550fd3)) (q (w 0xf6435247ed8c86 0x1fc632985ba8fdf 0x1aa23f9c7e9059d 0x1fd63eb87a507b2) (w 0x170a3fbc12f02a9 0x1fbc3d045c38aaa 0x190c32047ef8f92 0xbe22dec5bd0c83))) (q (q (w 0x194c2c643ed87da 0x180e32186028ff3 0x17fa3fdc47b09fd 0x194429347fd8af2) (w 0x194c32845578aae 0x200629385ff0fff 0x16222d6c6530b59 0xba40c285cf0bfa)) (q (w 0x20162a886129007 0x1ffc31f480788ee 0x1fec404c5270fff 0x16363f8858c9017) (w 0x1892406c3590d01 0x160a407c6510ca6 0x68c0fa45838aaa 0x204e1ac86869023)))) (q (q (q (w 0x9c240ac7d70f52 0x8241684817847a 0x206e20e86c89033 0x154c40ec65b0a4d) (w 0x18ac2bf481f8b02 0x32413848218b26 0x11dc0cd82769047 0x209e0978156904b)) (q (w 0x52414c1cd03ed 0x1662415c1810482 0x8c42c285998c8e 0xa04132482d830a) (w 0x14a426f8516905f 0x81424384b69063 0x20d601580469067 0x56241bc82102ad))) (q (q (w 0x5843ac483981a6 0x18f42b1483b82be 0x18f42e545598ab2 0x20f61f7850e8ac7) (w 0x1d4241fc4e70999 0x1ce2420c7690556 0x210642082bd0566 0x210e3b686e50029)) (q (w 0x1704302c6070c09 0x1ef41fd85108b83 0x1692288c46908da 0x194c2fa454f8a9e) (w 0x16ba422c5ff0beb 0x21262bd88478c9e 0x522fac5f50c95 0x5236fc7550dbe))))) (q (q (q (q (w 0x52374c6e90ee2 0xb0236dc73d0db6 0x149a3b8c2d503ca 0x10cc22446578cae) (w 0x112c1fc83f305f2 0x10cc21782f89097 0xfb61f183ec909b 0x7e4427c5510b25)) (q (w 0x194c2d048518b7e 0x169a2d0c2690b76 0x214e2c082690aa6 0x15f442ac6430bd5) (w 0x179a42cc3a910af 0x15f22f3c63f0ca6 0x1b5c00a485b8a9e 0x18ac32c46d78e46))) (q (q (w 0x217e293859310bb 0x15542cb486183f2 0x17c62f881f90b2f 0x1d5c39282810f35) (w 0x1c941e3873490c7 0x193c32648658e4e 0x154e2a9858090cf 0x6622c0c3ef0a19)) (q (w 0x151c2cd48698376 0x6622a3c5870466 0xba2372c7910dca 0x1bf40cc486b8b8e) (w 0x15342c546fd8f82 0x139c286454d830a 0x21a2436c3fb0b17 0x1434287846d09d6)))) (q (q (q (w 0x11b426544eb82fa 0x60413b486988ce 0xb8c1dd486f82fa 0x211c2d1487185be) (w 0x21d6135829d10e7 0x17da43bc4e70995 0xda420748798c9e 0x14c429c876690f7)) (q (w 0x14b429487a890fb 0x14c429b87a890ff 0x220e40285ec9103 0x6622d2c7ed0b49) (w 0x1434287825b037e 0x60413747ed83ca 0xfec28887ed02fa 0x14460b682d509f2))) (q (q (w 0x9641cd814d018d 0x96616f830a829b 0x164c2a8857f02b1 0xe6e129826e8617) (w 0x5322c9c85902b1 0x1fc432840ad815a 0x11d20a6c527059e 0x1c1c00a47ed88f6)) (q (w 0x21bc00a46d38da6 0x11443d147f190e2 0x31e12a80c690df 0x132212ac1210d81) (w 0x7e2442c46708da 0x5f40d548878616 0x1d1c08f86c48357 0x196e303865a9113)))))) (q (q (q (q (q (w 0x1f5a445c81f02b1 0x220644087a50a66 0x2236234846d0a15 0x223e073823b04e1) (w 0x1c62448c5510c51 0x1eaa449c709078e 0xa7a44ac6c10842 0x81c1684897839a)) (q (w 0x226e321862e9133 0xed244ec4bf0b62 0x14121dac2df05c6 0x16ec166489f8c7e) (w 0x16962d281fa9143 0x1614451c6470a7d 0x73c452c1850002 0x135428148a78392))) (q (q (w 0x22ae1ec85029153 0x1d82316c64f0c59 0x1242456c7d10502 0x14fc00048af864a) (w 0x219c313453f8a82 0x22c626984c08a83 0x16be2d7864f0b1d 0x22ce13f82810d59)) (q (w 0x22d60c6818f0581 0x22de3a781cd0e31 0x22e637f82810e05 0x16da45dc1a303f5) (w 0x134c28c45558aaa 0x22ae14188aa8b6f 0x116a45ec1a308ed 0x192a22dc18308ce)))) (q (q (q (w 0x11ec44f48bf8b5a 0x18a42a885be913f 0xd64354455185a2 0x18a6439829a8b7f) (w 0x16cc30dc62b0c35 0x149412d84f28c57 0x2306115829c90e7 0x18ae24a862b053d)) (q (w 0x186230bc64f0c2d 0x12f4248862f0c86 0x171c32385e48c33 0x175e32385d68bcb) (w 0x1a0a317c323012d 0x824461c715040e 0x230e33588c2918b 0x9c2463c49b0a35))) (q (q (w 0xa0c3b348c9843e 0x233618283b89197 0xe3422248cf87ca 0x190c30848d18716) (w 0x234e1c982f88c23 0x235601880370699 0x235e1ef83e505f1 0x236614182750e3d)) (q (w 0xbe246dc3090775 0xe3417c48dd87ee 0x23861e6850291bf 0x86e10e818d0435) (w 0x1d8210ec21f0549 0x143a471c75f08a2 0x1a3c00a48e5837e 0x228c2e3468f8d36))))) (q (q (q (q (w 0xec2e3c2e90002 0x40c05f80bd007a 0x8a4452403d8202 0x96c27b48a38442) (w 0x61c00a48e78a42 0xe542548524830f 0x8f415248e985f2 0x23b60f282d491d7)) (q (w 0x1afa477c3950a49 0x122c28448f1824a 0x1166233845891e7 0x1bfc47ac0770cd9) (w 0x151e2a3818491ef 0x200a47cc3450121 0xa341c4833d03ba 0x50c28c851b050e))) (q (q (w 0x15c432582cd0282 0x1ff422141dd8b76 0x5523fec155067b 0x8f426748fb81aa) (w 0x23fe327857a91fb 0x140a480c16f0891 0x134c3ffc5270ffe 0x241640084429207)) (q (w 0x1034483c8790ca9 0x2426296841b0a4e 0x77629a812103b9 0x23ec485c849053d) (w 0xf9c1db490d823e 0x99c42d8158921f 0x125c14b84c29223 0x245624d84909227)))) (q (q (q (w 0xb6016831f008d 0x1fdc18fc8ff0bed 0x178247fc12f0822 0xd761ae82e90ac6) (w 0x158e1b583630b8d 0x245e1fc83f305f1 0x55246ec3f111b9 0xf2442c4919823e)) (q (w 0x11a42cc8fb01aa 0x9e04b8093004e 0x211620788450885 0x55248dc23d0995) (w 0x247e090891d903e 0x216e0aa885b04cd 0x17ae2f586030885 0x180e1d3885702b1))) (q (q (w 0xb52490c3d90885 0x6dc0d54923842a 0x249e32a8526924b 0x145a494c64d0c9e) (w 0x149c32886530c96 0x194e039888a8ca3 0x196e293865b0bdd 0x207c3fb492b8752)) (q (w 0x193c3008442925b 0x10ac482492f8c9a 0x24ce15986b29263 0x24d620d841d0e36) (w 0x241249bc9290a29 0x193c32a49398836 0x1744174464d8c9a 0x24ae071892a8ba3))))))) (q (q (q (q (q (q (w 0x11c4293885d0c25 0x212a309c71508f6 0x181c2f7485d82da 0x149c326851a8bdf) (w 0xe541cc84448c9b 0x24f60b5844a9277 0xa8449fc5550cb9 0x17142d449418a4e)) (q (w 0x149c133865d0b53 0x251606c82831287 0x251e1d98035076d 0x143a4a4c3bd0889) (w 0xf9c286494b877a 0x253e1f38444929b 0x9bc13880330355 0x254e097894092a3))) (q (q (w 0x55232cc6590a4d 0x2024282495581c6 0x203e40785269013 0x138c2e785fd0c71) (w 0x11ec238495785d2 0x256e42a83a692b3 0x9c24aec50d0e31 0x172c174495f816a)) (q (w 0x2586097829e8b97 0x22e4141816d0d21 0x139c29248b98dfe 0x25960dd848c92c7) (w 0x5624b3c0eb04e1 0x173c17449698192 0x133c12b84f68b9f 0xef4286496b8992)))) (q (q (q (w 0x484499870092db 0x17941744933825e 0x25be1fa850c8bcb 0x149a2fcc6070bf1) (w 0xe4c286493f927e 0x25ce405871492e3 0x1c42309c6130e21 0x24fc14e497392e6)) (q (w 0x149c483840e927f 0x112a4bac125120f 0x14924bbc4490726 0x4842074979909a) (w 0x195432785f712f7 0x1acc20a85f78a4e 0x25cc38c4655886a 0x116e172845a92fb))) (q (q (w 0x31a41ac1b91069 0x60c22c40c7815e 0x9260c0824888b3 0x13ca1bcc2e306f1) (w 0x11b427a44f388da 0x91e0c0824689eb 0x7521bdc2e306f5 0x5fc0eb41d582fe)) (q (w 0xdde171837683af 0x9121bec2e306f9 0x60412142458302 0x13de23684f68487) (w 0x12a2197c2e1065d 0x11a4246446b88d6 0x12a616288c2891b 0x1fea461c39911cd))))) (q (q (q (q (w 0x119427147fb8a62 0xcae16c832a89c7 0x1392244c4610911 0x119427044e588ca) (w 0x8ce0bc823289c3 0x8ba118c1790461 0x118c253422f82f2 0xdc616d8370894f)) (q (w 0xc02181c2d70605 0x5ec22a430185ae 0x114e0bd845288ab 0x22aa22bc17b08ad) (w 0x14c441948ab8a66 0x20b60bc882c9067 0x229a46cc28f11b1 0xb6c2b148a782ee))) (q (q (w 0x239e297814c8ac7 0x22a4c5490001 0x150c000454b8a96 0x62a280008a87) (w 0x612055c55f0155 0x161c0c245458b0a 0x6162c481848abf 0xba22c2c5c905d1)) (q (w 0x197429342e98b9a 0x161e32f853c8a4f 0x15ca29ec6610a79 0x190c2b545738c9e) (w 0x2ae32180aa8ad7 0x15d22b6c6070ad9 0x17142b745758c0e 0x15de2e285768adf)))) (q (q (q (w 0x150a2c4c6470c15 0x19242c245438c92 0x171631e860c8b0b 0x22e4c63d0b95) (w 0x188c2af40018c46 0xba631182e88abf 0x178a2e5c5fd0bb5 0x17f42a445cd8bfa)) (q (w 0x173e2fe85ce8a93 0x167a2adc5b90ab5 0x16e42a5459f8b72 0x5f60be80148a97) (w 0x520c5c18b0029 0x5fc00a41838306 0x6060c0801482ff 0x520c4c1890029))) (q (q (w 0x1bdc00a45b98dda 0x178e37a80148bb7 0x522fec6b10029 0x1bc400a46078df6) (w 0x5633480148c17 0x662003c0070331 0x440cc400d801a 0x66637081988023)) (q (w 0x114a22ac2dd08a9 0xb7422b445385ba 0x115622f845488af 0x115a229c45f08a5) (w 0xb9422c445788be 0x188e23688c28c1b 0x6620c1c2e50305 0x1de42dc41998eea)))))) (q (q (q (q (q (w 0x16e63c185da85cb 0x17f22edc7810bc5 0x1e1c30345e38d7a 0x181e3be860a8bfb) (w 0xb2a00ac6750029 0x14b449c460b8a5e 0x190e19f84448c7b 0xa72323c8470539)) (q (w 0x11642644649824a 0xbe449d864f8e0e 0xbe446887070e1e 0x145a32ec7070e1e) (w 0x1c0c0465f917e 0x4bc47d4661801a 0x10d422481610d22 0x154c42386490d66))) (q (q (w 0x1122334c81d124e 0x211c32486b3086a 0x105422446b1924e 0x1b8606989428d7b) (w 0x8f437f86ed8506 0x1ac438046f1843e 0x112c1f486910de2 0xbcc05c8379043e)) (q (w 0xd8432a84448d63 0x1bfc45c86e08cab 0x1bc6192834c8dc3 0x4bc0ab841300e6) (w 0x17e4370823d0e02 0x1a4410f881d0aa6 0x1ac432a83ab07d2 0x116426580b906f2)))) (q (q (q (w 0xd8432e82f30e0e 0x1bfa1d5c7190c9e 0x17bc1d380d904e2 0x1a4405a80b9103a) (w 0xf9c1fd870906f2 0x193c1b0850d077a 0xeae32e82f30756 0x2574327c5310e29)) (q (w 0x2e426546558756 0x19541f386b186f2 0xeac264864f0e32 0x1974179870708b2) (w 0x25ac21984448757 0x1c1c22c82f30e1e 0xa3c16846558cba 0x1bd61de89728dc3))) (q (q (w 0xeac32a871909a2 0x120424188028cab 0x1bde49485188907 0x1c6c26886fb882a) (w 0x11141d5865509ce 0xca425084908eeb 0xbf42e78563030a 0x6bc13d81a708de)) (q (w 0x250c13583a906c6 0x8f437f80d9074e 0x1c0430b85ef0b52 0x19a4493881d0a4e) (w 0xf9c1fd87090d22 0x133c10f8775077a 0x116436887050e1a 0x197419887110e0e))))) (q (q (q (q (w 0x1954273871b0e26 0x7840eb446f8756 0x2dc32ac2a50943 0x155c2dd40b78016) (w 0x213437d871a8cd3 0x1114268870f0e0e 0x1bd438c47758756 0x1bd61d584d10eea)) (q (w 0xe9c06c895f0dfd 0xde4348881d0bde 0x1bd41f383fb0e12 0xd842638775077a) (w 0xeac32e82f308de 0x193e327871888df 0x197638d852b0e29 0x167237ac64f09ce))) (q (q (w 0x1bd4237459d8a92 0x179c1d343ab8756 0x3541d3446f8a06 0x15ea32dc65b0bcf) (w 0x4844aa46478c8e 0x132c1c784ce8deb 0x245430d86588eeb 0x11aa3bcc7130e2a)) (q (w 0x2d41bc41eb83d6 0x10d40b2844888d7 0x15062a085169173 0x1412461c66905a1) (w 0x13322dec2d10b7a 0x48447d48d186c2 0x59c34886b31273 0x126c326493b82da)))) (q (q (q (w 0x256a326c7130e2a 0x5324adc57d079a 0x6dc137495d8952 0x128625088ea92d7) (w 0xeac38b84d30df5 0x1c3c17c842f0e36 0x11ba37dc7190e0e 0xda42fb446f81b2)) (q (w 0xe644b845f78e12 0x1bec383870f05f2 0x19a633482cc8df7 0x48447d831f081d) (w 0xb524b8c16d0d22 0x1bec226497f83fa 0x24ec06a895a9303 0x256e0b6869106d2))) (q (q (w 0x196a4c1c21f1045 0xa0c2374985877a 0x1c241b4898488df 0xfcc34883ab0e2e) (w 0x1c3c17c898107be 0x1bec22249818e0e 0x261614786688df7 0x1c24348895b0e06)) (q (w 0x260437d83df07e6 0x1c64383870f05f2 0x200a1f9c3ab0e2e 0x862251c4a50946) (w 0x14324adc2d503ca 0x354445498189de 0x152c2ea8302930f 0x7ae0f585248607)))))))) (q (q (q (q (q (q (q (w 0xbe41f983f10df5 0xeda1f9c7070e1e 0x108420745d586c2 0x2e44af46fb8242) (w 0x19ac370869092bf 0x1b860b381610e06 0x1b82279c25b09e5 0x13cc29246e182ca)) (q (w 0xdc62f2837089e7 0x18822f2c4070979 0xe4c47746218a9a 0x23be482870a8727) (w 0xe4c2794989877a 0x13ce48984128727 0x1452489c12f0825 0x2d41bd45158936))) (q (q (w 0x138a4c5c3b90766 0x13224c6c50504a2 0x13fa4c7c4ed06e6 0xd0c047498d931a) (w 0x264e06481549323 0x110a497c92f0a31 0x14522e0c2cd0b82 0x31c089499589a6)) (q (w 0x44e1298246818f 0x3a43694997854a 0x59c22446d381da 0x266e27e85189333) (w 0x2da0eec42103b9 0x134c37b40b78172 0x4540568116933b 0x267e06485d4815b)))) (q (q (q (w 0x268610f83610981 0xbe24d1c23d04dd 0xbe21f0c3eb07c2 0x14321fec3fd07ea) (w 0x13c428549a589ea 0x195c44d84bc934f 0x26ae12d84f49353 0xfca08ac0430229)) (q (w 0x13d24d6c2ef05e6 0x152a4d7c48d031e 0x1c0427981d106de 0x106420b89350ba2) (w 0x125c36887050e1a 0x13ce44d865683a3 0x1c2434883690cb5 0x55232dc3e707f6))) (q (q (w 0x1ac426449b181a6 0x26ce11e89508d63 0x1c6a4dac1bf0919 0x11e428749b78c9a) (w 0x262c17d84711373 0x1c4c38884511302 0x26dc38b86570c22 0x175c19549bb9312)) (q (w 0xbfc23849bd90d6 0x29c284853f08f2 0x114425e84c309a2 0x130c12784e4937f) (w 0x26fc43549c1897a 0x1543898711064e 0x184444d840d081e 0x195c1e283bf0bf2))))) (q (q (q (q (w 0x1c143868905103a 0x1c2438b83690da2 0xefe4c4870b1376 0x12fa1e2c31d0a1d) (w 0x262a26dc4db0446 0x264a4c4c2ef060a 0xbec38d83b91266 0x114438a8613132a)) (q (w 0x20742a985570c96 0x24141de87170e22 0x76424949938e32 0x6bc0c2849f096e) (w 0x135c28284730b9e 0x11ec1a9834f09aa 0x1c14386871512e6 0x18fc31284510da2))) (q (q (w 0x185c32b86110aae 0x224c4ddc711124e 0x1c5c38987191326 0x26fe2c285d29327) (w 0xefe1df89930e15 0x836106820f0a99 0x234a107c0e302b1 0x134435848d3867e)) (q (w 0xdd407883b69327 0x271627484c89387 0x26dc273896d11dd 0x1f21dfc719077e) (w 0x12423a8159034e 0x3bc36982fb0dfe 0x1f61db83b30192 0x1f41b08933081d)))) (q (q (q (w 0xd641a785d10ab6 0x1c4423d87050e1a 0x154c38a83d5079e 0x195c308881d0bf2) (w 0x13e444983d90d22 0x23bc1df89b7077a 0xbcc1ff407d8e16 0x94c12141a785da)) (q (w 0xffe19f88de877f 0x18e2117c59b045d 0x32448e455b8b9e 0x1c2c20d871a8b37) (w 0xe2c1bd46d380fa 0x11cc01284709127 0x101c24881d1095a 0x144c22889bb1382))) (q (q (w 0x185c40e85f90e22 0x195c30889270c5a 0x1c541a985cf0c72 0x106420b87050e1a) (w 0x1b4c389807d0e16 0x110438541d18e2e 0x7460e8849180fa 0x237e40e85f91225)) (q (w 0x2702477c5ef0c65 0x139c4be496d8ab6 0x102c14e497d89a2 0x87c49388df108e) (w 0x1324265870106c2 0x1c2c03e81d1126a 0x25f203ec70708b2 0x1f40e886d30922)))))) (q (q (q (q (q (w 0x141425a82d080fb 0x195c2ab86410b76 0x102e1b483a683a3 0x180a1d2c3690749) (w 0x227a248c0d506d2 0x33c2e346038aae 0xe9c01182fd09b2 0x1a441b483a5097a)) (q (w 0xef41f383fb0e12 0x33e36887050e1a 0x33c22284150c99 0x17bc44d8329064e) (w 0x114440e86570ef2 0x1c4c388807d0e2e 0x52421e40cf8e36 0xbb41fb844b088a))) (q (q (w 0x1f44d680cf0756 0x26542f28778819f 0x226c38a845109a6 0x1c6449388670cae) (w 0x1c6c3898711019e 0xf944c989728293 0x1c1c22c89ad077a 0x1c5c1d580cf0e32)) (q (w 0x10f2193c07d0292 0xc9c22584450dc2 0x52438b83ab05da 0x33c38c85270b86) (w 0x33e38a807d135a 0x5261de865b00f9 0x55c193c0730699 0x213443983411266)))) (q (q (q (w 0x1c1c38789ad07e6 0x149c2c1807d019e 0x136610f826e87e7 0xda414184c30dfe) (w 0xf941fc87090d22 0x141417d819b07e6 0x114423d861308e6 0x1c44308889b0c82)) (q (w 0x52438c86570e26 0xef438b807d0e2a 0x10544c485f68293 0x10dc3598717109a) (w 0x1c1c3878149088a 0x1ac20a4c0cf00fa 0xef41f2845912fa 0xeac06789ad0e0e))) (q (q (w 0x33a1f9c07d0292 0x17961f981490b16 0xc141d9836112f5 0x1a440b5895c8bef) (w 0x24ec4be8703079a 0x17e42fb87090d62 0x1c64293881d0b06 0x10dc35984590bca)) (q (w 0xfcc2258445082a 0xeac0678707135a 0x25c203ec07d0292 0xfdc42640cf86d2) (w 0x24420a4c44b0892 0x155414f43f381a6 0x17962d4826888b3 0x17de03e85370e29))))) (q (q (q (q (w 0x33e0b380cf0d65 0x179a309c65d00f9 0x193649d857d10aa 0x196e38185390e29) (w 0x1c5c22483690c9a 0xeac42687090d22 0x1c1c1fb83e707f6 0x17dc385807d0e1e)) (q (w 0x1f432783bd0c26 0x262406787088757 0x10541d5844b0e2e 0x1c1c3878613109a) (w 0x11142c585f70e16 0x184c2fb870b0756 0x1f4327807d0cb6 0x33e1ca84f480fb))) (q (q (w 0x96c28543ab8a16 0x184e1a785d08bef 0x5f2326c125081d 0xee2327c033016a) (w 0xacc35a465b8612 0x197620d841d0e6e 0x128a359c28f0e69 0x1702243c485090e)) (q (w 0x152a2e0c3d9051e 0xb32368c1270256 0x94428c46d3850e 0x80c2a246e1859a) (w 0x4b42a4470183fe 0x10c417c47078252 0x1c2e2228431886a 0x612386c2850599)))) (q (q (q (w 0x1b5a387c1ff0406 0x1c3958011001a 0xe541c584c88ef3 0x227e1c5837890e7) (w 0x11aa2c9c0d50b25 0x156c4c6446b8716 0x1de639587788ab7 0x207246fc8b9122d)) (q (w 0x6f401649118a76 0x16f2016c08f0126 0x1b5a2dec20908f6 0x225a499c08100fe) (w 0x4840ab4935824a 0x225c45f88c69277 0xc24040834c917f 0x25ce0cd81f892e3))) (q (q (w 0x25ee28789af0a19 0xee24b9c59712e5 0xb0a327c3b30c9e 0xb42161c1e504a6) (w 0x95c12142d18b42 0xb424bec4cf0992 0x16bc14f42d184fe 0x264e0e687a2931b)) (q (w 0xc2446d838b0771 0x264e4c987408717 0x9c22d7c5af0535 0x9d40d5818f0492) (w 0x26be105866e935b 0x7d413581c50439 0x15062a084b6843b 0x143c286847909a2))))))) (q (q (q (q (q (q (w 0x26ee44687bc936f 0x26fe16b89bf0601 0x7d24e3c59703e9 0x14844d5458d8b1a) (w 0x16be2d781fa9357 0x13624e4c4d30a01 0x15540fa829b0336 0x68c3d044d98b2e)) (q (w 0x16142ef835a9397 0x273624d85168bbf 0x9624e7c3990a19 0x19445249d18636) (w 0x114425f406380c6 0xc2e18581fa80cb 0x218242fc85f03f5 0x272c39348618346))) (q (q (w 0x1d2c08f86c8914b 0x274e09086c89397 0x1d3a4eac5390fb1 0x1c7439c87410a22) (w 0x1c2dc49d78d2a 0x1b6a2dcc7b9001a 0x443a2800d000e 0x276e00886de93b3)) (q (w 0x276a4eec3590eb1 0x276e3ae8007001a 0xde24eec9dd0ce1 0x107436749df871a) (w 0xf6434549e18836 0x134c34249e38d9a 0x17ac20549e58d12 0x279e228872c8bd7)))) (q (q (q (w 0x10f2468c4d111a1 0x22524f4c2ed05de 0x27a4224489593c2 0xedc4a380f493c3) (w 0x1434190896493d7 0x259428749ed8a16 0x27b427a839505de 0x27be2958516872b)) (q (w 0x8244f8c47b096d 0x116e262845a93e7 0x2412262c89b0985 0x73424949f58a76) (w 0x11be1e6846e93ef 0x1f7a4fcc16d0891 0x21fe43f87ab0a66 0x201e22888070cb1))) (q (q (w 0x27ee3a783cd0d29 0x27f61e383cd0d3d 0x27f435683c90f51 0x1e341ec869c93fb) (w 0x131c05c824893ff 0x27fc3cd4a0184ae 0x280413849ff93fa 0x210a501c50d076e)) (q (w 0xf2435347f18fe2 0x183426748438f46 0x9bc0598248940b 0x245c2254a0784ea) (w 0x102c47784c29413 0xf141d948ef86d2 0xef428789fe878b 0x16fe2df86629417))))) (q (q (q (q (w 0x1ad2038c05700e1 0x10d45044a0d823e 0x283e40f893a9413 0x28462e880790a95) (w 0x26aa235c3ad08d5 0x11a44b249ab8732 0x284e0b4892292cb 0xffa469c2e111a5)) (q (w 0x4433043ff85c6 0x16de29485b68cc3 0x1b4a463c52b118d 0x14c44f946d38a52) (w 0x285629d82cc93e7 0xdc21e2c3eb0789 0xb644de437185b6 0x22fe29588be937b))) (q (q (w 0x202a4f6c88d13d9 0x14a4481480b8a62 0x128e23184a29207 0x121a2e0c5330b81) (w 0x14bc370448788c2 0x120e23084828dc3 0x19824dbc52b136d 0xfac4c446618332)) (q (w 0x26562988994942f 0x27622dec5390b79 0x13dc26549d98e8a 0x1409b44f78eea) (w 0x114423941378006 0x286e30284429433 0x287612480050355 0x5f250fc02f04e9)))) (q (q (q (w 0x1122510c00d0332 0x11ec3ef4a2391a6 0x6dc5034a258f96 0x28a617e8562944f) (w 0x28ae3e3847b0fb5 0x28b63e1847b0fa1 0x1c00680110bf9 0x102c3c64a2f8f7a)) (q (w 0x17d428c4a318f4e 0x3bc13845f58df6 0x28d630684f69467 0xda425e4a37847a) (w 0x28ee21a88d69473 0x128a51ec6bd0a31 0x6dc4d14a3f86ae 0x134c3e04a419366))) (q (q (w 0x173a521c7bd0f72 0x440c1435786ae 0x29162338007001a 0x5f2523c2350cc1) (w 0x6640068a498022 0x1f6426987d49497 0x293e21086cc949b 0x102a528c4d30e69)) (q (w 0xe644bd4a5381aa 0x47408d854a8733 0x295605882a4823b 0x8f44d1803304e1) (w 0x6a4523827094af 0xf342054a598066 0x287e0188a1e94b7 0x29761f383fb01ed)))))) (q (q (q (q (q (w 0x13d611e823509e9 0x267252fc0f104e1 0x234428c499d8a52 0x155c2fc864b081e) (w 0xeac28748d1903a 0x111c0de80ac8757 0x13fa056c16d05aa 0x14a425184870796)) (q (w 0x29860b682d48947 0xb2a531c22b04cd 0x443474a6590a2 0x1a8c00386a3001a) (w 0x3400386068d1f 0x5fa533c7b10022 0x1b1a534c011000e 0xa740e68a6b823e))) (q (q (w 0x142a536c8470536 0x7343154a6f89ce 0x38c069869c8c57 0x1c740e6872e94e3) (w 0x14cc1ec890494e7 0x178c20e86e894eb 0x4400386e894ef 0x48435b4a79801a)) (q (w 0x1a5406a873e94f7 0x1a4c06a872494fb 0x34c3524a7f94e2 0x20844134a818346) (w 0x3400a4a8383ee 0x29e63cf8a78950b 0x34008800705c9 0x442dc4a878f5a)))) (q (q (q (w 0x2a260d188868b73 0x734545c0770d01 0x2a0e03b8a82951b 0x2a0a4e3c9c70a4d) (w 0x14ac32c4a83839a 0x2a460718268951f 0x27ca549c11f1361 0xb2a2a8c2090aa2)) (q (w 0x82416742cb8b1a 0xb3254ac5bb0b1b 0x9440c24a9784fe 0x15220d7c465035e) (w 0x17bc518425180f2 0x13842cf863a9463 0x1422118c24f0462 0x1d8a234c46d08d2))) (q (q (w 0x1f0a270c8c50cd6 0x7e4414872f0346 0x14e429a87d68a13 0x18ee24d89f68b3f) (w 0x1afc21a876d122d 0x85a335c3e90f22 0x2a66049808f037a 0x17d254dc2811185)) (q (w 0x55a2fac4210a5e 0x2a7e0978a9d80ee 0x9d250ac28f1429 0x8343094aa181d6) (w 0x2a8e30d84928c27 0x155c325899b1209 0x14fa4cdc5571142 0x211c4b04aa58256))))) (q (q (q (q (w 0x2a9e1fd850c92c3 0x149a554c0c91115 0x237c225445988b2 0x2aae097893e91bf) (w 0x98649f82611239 0x1dd6267877506f1 0x2ab615a82b90dc9 0x56a557c6bd118d)) (q (w 0x14fa558c29f1092 0xc4c2e34ab381be 0x12c1c4809b003a 0x55422185190676) (w 0x192c0a1814102ae 0x16b42ba85530c0a 0x47c215829d0b6a 0x58c16a409b8a5a))) (q (q (w 0xd64425878c8677 0x1e5c33b876d0f22 0x16b648b844c8aeb 0x2ad621b81610891) (w 0x2aaa272c38309c9 0x1c94555c7990456 0x21b64368862956f 0x286a55cc22b127d)) (q (w 0x1b9250dc5b5083a 0x23cc3724abb8576 0xfdc15b82bb0a42 0x23ce3c8876d109a) (w 0x14fc03d80df02b1 0x1c042a981270256 0x19a40a6891104c2 0x4ac13c86688257)))) (q (q (q (w 0x11dc18884888257 0x18a4132426188e6 0x1c060e687948c53 0x2aca093c1271549) (w 0x14ac3cb4aa581b6 0x4bc14f8847124e 0x6840ce88a29567 0xb52451c1c70396)) (q (w 0x1c045594abd82de 0x2ace39f879d0e12 0x112a55fc1cd12a5 0x1124560c43511ba) (w 0x1dac29d812a9587 0x1d5c3c686e30f1e 0x87c55f412b8e4a 0x11cc22788770f2a))) (q (q (w 0x68c273850b08f2 0x2b1639286570c22 0x4ae384812b0e7d 0x139625f84e50985) (w 0x2b1e14f82bd11e1 0x249c4238795039a 0x2aee15b8aba9593 0x2b1a299c5331591)) (q (w 0x1b8c3c7876b1146 0x114c26b84be958f 0x1cfa229c60f030a 0x4ac55987090a66) (w 0x2aaa095c78d0f36 0x1e5c29b8725158a 0x1c24559878d0f26 0x942095c12b0e7e))))))))) (q (q (q (q (q (q (q (q (w 0x2e4121425180f6 0x1154128860e8487 0x1b8c3b582508a67 0x22ec3fc88a09557) (w 0x734165870f1556 0x1e3c11082290f2a 0xb2e0d185350dc6 0x68c16587010c51)) (q (w 0x1e6c3ab88630f26 0xb2e39f87250e12 0x9a2314c9610b1d 0x211c2d4829f02a2) (w 0x18a40fd89270a4e 0x211c5634629839a 0x1c943ca8629124e 0x18a429887968c53))) (q (q (w 0x1fe642e8a7e8c53 0x15d2314c6290f35 0x5b416a8abb042a 0x18a42bac2830d3a) (w 0x2acc38487250e7e 0x18a6165879b0256 0x99c3b687910ff1 0x1c9414d85b10a9e)) (q (w 0x2afc3ca47018e02 0x1c942ba870090bb 0x4ac55987090e7e 0xb2e31482cb0f36) (w 0x15d6103807714c9 0x2a5a314c3fb1279 0x18a434e8a7f0b42 0x15d639285750cee)))) (q (q (q (w 0x1c942ba81a30f25 0x168629c87968aeb 0x21b434e45758aea 0x15d43ab872504fe) (w 0x168433445758eae 0x9440e381848e03 0x55c13180db03ea 0x16d4427855302aa)) (q (w 0x2adc16388c10b66 0x1c0413e8279025e 0x1e3c3b585750f32 0x1c24392873f0dc6) (w 0x1d5c165812b1566 0x15d630686b0858f 0x2acc273858b07e2 0x1132380c2cb0256))) (q (q (w 0x21b61fd816d11e6 0x154c4368a7f02a9 0x4bc39288c10b6a 0xb2c16387010f32) (w 0x4ae0958ab30e7e 0x266a163c82103ed 0xf72165c53b0836 0xa6a1eec5850be6)) (q (w 0x95c1ca4585839a 0x260c14e45f393da 0x208622884c28e03 0x26d2436c1fd0299) (w 0x22862c58a6f0642 0x13c424683210a19 0x155c54a48bb934e 0x258603b867691e7))))) (q (q (q (q (w 0x1cfa310c621094d 0x23cc3cb48f191e2 0x249c30b84969337 0x153430a8260934f) (w 0x29960b28ac2936b 0x111a54ac5c3059d 0x32413a4aab91ba 0x56455bc19b1567)) (q (w 0x1e5c29c899a958b 0x11224cdc7570e12 0x26344144ac782d6 0x79454c498d839a) (w 0x106c19e8a9e9593 0x854556433d8a5a 0x1da2565c99b05aa 0x16741194acd8c7a))) (q (q (w 0x2b3e20d87de8b3b 0x110a568c2110299 0x81c0a64ad38836 0x2b5e1e3863c95ab) (w 0x221a56cc3590fb1 0x95448e4adb80ee 0x5e4053859c95bb 0x2b7e17d834c8b3b)) (q (w 0x241a2cdc59b04e1 0x1dc4454ae186d2 0x2b9603b866495c7 0x1bea523c2a9148d) (w 0x4843fe4ae786d2 0xd641e387d68ffb 0x26ac2864ae98886 0x155c2dd88989357)))) (q (q (q (w 0x2bae29587a49133 0x1a4a37bc41b0ded 0x1a5a359c8b30d66 0x1302459c8b31196) (w 0x3453444f389e6 0x139c35848cb8332 0x2bb608e85d094d3 0x2bbe2fc83a3081d)) (q (w 0x4e6008800d0271 0x1a0a578c36909e5 0x1dc0fc4af380ee 0xccc03d8a1095eb) (w 0x104449d836f06fe 0x21e41898583081e 0x10744938527120a 0x1dec377836f8242))) (q (q (w 0x28463e786c70f5e 0x241440e8aef1239 0x1ff620e87fc95df 0x24742f78409074d) (w 0x2be640e8af7920a 0x16e257dc8850f71 0xa0433645b98f72 0x5f41374afd8d0e)) (q (w 0x2bfe20d87d882fb 0x1f52580c41b0d11 0x1dfc37987b306de 0x4e41524b038d92) (w 0x10942e841399196 0x25cc13a4b058852 0x2c1e1038a9492e7 0x2bba584c5831275)))))) (q (q (q (q (q (w 0x3244b94aef825e 0x1dc585c88b0a4e 0x87c4118918961b 0x1c0638089189047) (w 0x1162587c21f127d 0x2c3c2cd4b11839a 0x119423084fe8b37 0x2c5612989509627)) (q (w 0x24ea58bc1290b8d 0xd4c2e84b198aa6 0xccc2084b1b882e 0x10644938b1d90f2) (w 0x74e0e98a98963f 0x2c86034807f011d 0x2a1209cc6610271 0xeaa542c0070022))) (q (q (w 0x4bc3a84b23837e 0x2c9e0c0817c964b 0x244629d8af71221 0x7ea45bc8b70fa1) (w 0x2a6a57bc17702ea 0x9aa594c5350412 0x14e447945a58b4a 0x13d627a850c9657)) (q (w 0x11da596c043021d 0x66c4e3444f889e 0x13e0278548965f 0x3400380110bc5) (w 0x1c00885da8a93 0x1dfc40145e3801a 0x1f4a401c6f30f66 0x1ac0464b318836)))) (q (q (q (w 0x1ae2046c10b07fa 0x13444d4410b9082 0x2c7c2e848418a1a 0x1e403d81510a96) (w 0x8f455f87389667 0x28a41d44b35843e 0xca42094a29874e 0x68c50c4b37825a)) (q (w 0x2cee58485fa9673 0x2cf63a48a9f0d01 0x1d3c3e889350d99 0x14dc29687d8926b) (w 0x1d2c0e687cc967f 0x2d0e08f84589683 0x31e07780c71465 0x8660c781930431))) (q (q (w 0x1d2a2d7c1cd0b5d 0x47c33249af935e 0x2d164e5820b0cde 0x56a5a3c10904e9) (w 0x24443cb46478c8e 0xf2406a8af89223 0x19da5a4c75715f3 0x1ff43664b4b95c6)) (q (w 0x178e3da85e2969b 0x7e25a7c3d90e9d 0x19f45424ac5958a 0x2a1603b866e8cfb) (w 0x2d4635783d90fbd 0x1b325a7cb4f0d29 0x1dc0ac4b538856 0x2c041ac8afe96ab))))) (q (q (q (q (w 0x84c2f14aff8886 0x2d4e5a987de96af 0x198a5acc0d516a9 0x55c5adc8fb00ee) (w 0x2d7e54e867696bb 0xeaa5b0c2150675 0x63c0db81bf1346 0xe6e1cd8a0696c7)) (q (w 0x16e25b2c9bb0cc1 0x23b25b3c2b9056a 0xc842464b6982c6 0x12825b5ca6f0b16) (w 0x9c407b800b0162 0x156a250c23d14ae 0xd4c19b8641070a 0x241432b847b1016))) (q (q (w 0x1a2403b849096db 0x102c42b87f696df 0x2414155889490af 0xae435f4b71887e) (w 0x1dac3c7873f0136 0x2dce372879d0dc6 0x1232565c1631595 0xfae286850b07d6)) (q (w 0x2dd610981e90121 0x23b45ba82b902e1 0xee420282f10cc2 0x287c13a80370056) (w 0x248449a42f181e6 0x15ec2bc88470bfe 0x1432490c43f112a 0x22d249aca0108d6)))) (q (q (q (w 0xdc219dc2150676 0x110c05483d107ae 0x21e42ff8585081e 0x15ec2bc8333108e) (w 0x4bc20d87f711fe 0x87c11b8b728153 0x1e5405480c904e2 0x12e43ce878f0e7e)) (q (w 0x19bc2c2868091ff 0x160c2aa815900ee 0x2c925b9caff0c12 0x160c43381550a32) (w 0x225422186090c02 0x143c1de8b7316d2 0x24d426883c5091a 0xfac10f82370cc2))) (q (q (w 0x2234064843f12a2 0xf6440987f4878b 0x3ec21f8b730c03 0x276422e80a89027) (w 0x2c963308a670dfa 0x24145a7891913c5 0x2c945b488951242 0x254410f82371026)) (q (w 0x12e457c80fb087e 0x2da415a8a209027 0x23fc1e288129243 0x18021e2c0c915f2) (w 0xbc2300c0fb087e 0x236c1c58a0107d6 0x9c411b82750356 0x3ec21f88ff078a))))))) (q (q (q (q (q (q (w 0x2a43ca42f195f2 0x2a63ce878f0e7e 0x20041e2c60115fd 0x18341d684ce87d7) (w 0x18060c6826f09d6 0xd2c0a3814500c1 0xb7c16a81870692 0xef428783b3037e)) (q (w 0x180410f893516e6 0x3cc064818d03aa 0x4bc337460181e2 0x204e0ac815500ee) (w 0x18041e286090b06 0x12e457c80c90152 0x2a6178833b116a 0x1cfc33b8a0b0679))) (q (q (w 0x18219ec43f0f3a 0x280419683bb0696 0x63427589ed07c2 0xcf41f5800f0322) (w 0x1fc416a8147028a 0x8fc0dd81a9036e 0x754054827104ea 0x2be407d88b50676)) (q (w 0x28d2054c2f1031a 0x11ac47e4145831e 0x28dc138860d0a1e 0xa9c4d9826f0376) (w 0x22fa054c0a9047a 0x9220a3c42b023e 0x254405981d584a6 0x140ea42f18152)))) (q (q (q (w 0x1dc413874a83ab 0x20042218b0106b2 0x240c3ea433d903e 0x7343e943c58fb2) (w 0x7540d543eb8ea2 0x2a4178827104ea 0x7ec029815683ab 0x207429385530b2e)) (q (w 0xcec19e42f180f2 0x257c1db433d83aa 0x1dc44580c9135a 0x6ec505850f0d0e) (w 0xef40c78a070352 0x75419e83d90676 0x75605480fb087e 0x269219ec3c50fad))) (q (q (w 0xeac24682ef0642 0x7521e2c951046a 0xd3c4df460196e2 0x126c24981f308ee) (w 0x222c03d87d108a2 0x185c3eb87bb0192 0x200632b8611124e 0x1f6c4008a4704e1)) (q (w 0xf145a887ef0f7a 0x75405480fb087e 0x18041ec83d707a2 0x1943e948ff95f2) (w 0x18b428c87dd0f96 0x22542ab89270c96 0x134413782ab043e 0xef421f850d072a))))) (q (q (q (q (w 0x1f4249ac191031e 0x9d417d819b100e 0x1fbc3ed88010772 0x23fc49a8b5113fe) (w 0xef41e883d707b2 0x10fc05481d50c02 0x1cfa054caf901f6 0x1c52441d590ba)) (q (w 0x1322300c00d0332 0x11ae273858b08d6 0x156a400c7fd0d89 0x11ec58983850fc6) (w 0x18441a783531016 0x155c32b881b0c7e 0xaf45a68801120a 0x12e4289860d08d6))) (q (q (w 0x101242ec0a90192 0x23fe1db83bb0636 0x235249ac4e713d9 0x193c20282ed065e) (w 0xd32202c0030612 0x1ac02b82f9060a 0x193e438807f0122 0xb5432782bd02e1)) (q (w 0x6ac0c881b9036e 0x263c49a84050fe2 0x8fc30681d510e2 0x10fc1388275043e) (w 0x21740548af901f6 0x4bc48587f6880b 0xef42c58b4f116e 0x193c34347f18192)))) (q (q (q (w 0x6ac2a981b7153e 0xc242da88350bfa 0xee44c78585060a 0x2d3c3e8821f047e) (w 0x26ec138827513fe 0x18341de843f0b16 0x3ec20283d90fe2 0xadc12444058152)) (q (w 0x95c12445fd8172 0x254400282488c9f 0x13c450381bb0356 0x26fa3f8c50f0a1a) (w 0x11c435f81a5084a 0x19dc2568acb08e6 0x18441ac834f13ee 0x241422883530c2e))) (q (q (w 0x1cfc3ca89270cae 0x1e3c3cc87930f2e 0xd3419683e0906b 0x222c53b8073001e) (w 0x3c41d782bd120a 0x223421f80c901e6 0x286c2c2485d8fe2 0x257e3e7874d0d96)) (q (w 0x152c068807b1115 0xb7422f83810ba2 0x257c25f84c102f6 0xbc4316881b06a6) (w 0x26415e8927120a 0x134427883310492 0x87c0cd89ed07c2 0x2174138827510e2)))))) (q (q (q (q (q (w 0x5ee44687f1106a 0x1744368811d0d6d 0x202c3f287e3070a 0x2004589835308f6) (w 0xaf403d8b4d1036 0x155c31f891d1116 0x241419b86570c22 0xbcc0c688e8823b)) (q (w 0x23fc0d5830505ee 0x17f446d83b70776 0x324138827510e2 0x20d44828415023a) (w 0x5ee07d817b087e 0x2474445807b0da1 0x27041b083b70192 0xcd42e785d10c72))) (q (q (w 0x185c31689f7092e 0x22dc3e8892708a2 0x1f6c3c286f90f76 0x1fc44ff8b4f0fde) (w 0xef41e883d707b2 0x144c07d843f02f6 0xab40548af9080a 0x51c33240a98152)) (q (w 0x1a220a3c3590cde 0xae4533417b86b2 0x440be4249856a 0x1dc105898c82fb) (w 0x1d443678689023e 0x2afc4ec4147828e 0x10160e68b2e85e3 0x1bcc3d9809b0d91)))) (q (q (q (w 0x13c63ec874b0efe 0x10122fec8f116bd 0x281c4ec8a6703fa 0x57c15a82b905aa) (w 0x1b4615a868e880b 0x1e162bd8847112d 0x31a184c3090355 0xedc13a83730372)) (q (w 0x289c16a40c781de 0x16ac1a982e88fc7 0x202426e84df0526 0x11ec1a7863f0ff6) (w 0x208c04d42938aae 0x1a6434686a10d16 0x2da419d86d08137 0x254450e8a068677))) (q (q (w 0x22d44a882530b57 0xcec05485be8da3 0x47c3c2433b8152 0x1a9c19d868b0136) (w 0x26e05486950d5e 0x87c12482b905e1 0x1a0c24d89f08493 0x92219dc6890d02)) (q (w 0x1a022dfc951046e 0x2d543f2c66f157e 0x32410f881d0aa6 0xb540db827504de) (w 0x25422dfc5bf02be 0xad416a82150492 0xbc4533424982be 0xbc64a8821f046e))))) (q (q (q (q (w 0x1fc63a38abf0f85 0x20063a78abf0fa1 0x92604d82490b7d 0x87c27881471019) (w 0x92445a824912a2 0xb540f282f0828f 0x9240a388b502d2 0x293403241478136)) (q (w 0x2732124c7d50f9a 0x1f1c3e184f189a6 0x1f8a2dfc7c50f96 0x26c0af8405031e) (w 0x51c368409b828e 0x51e15e809b8136 0x101648e89831281 0x47c35386d1839a))) (q (q (w 0x2a434a81470d16 0x24d45a382d4901b 0x1012411c58b1142 0x1d3c366811f116e) (w 0x26c40681471046 0xf1c27c811c880b 0x47c35d8b6c823b 0x2c4c14e88891396)) (q (w 0x155c293863f0aaa 0x324138821f0d77 0x51c28983c7023a 0x476202809b0972) (w 0x4743ca88f10da1 0xf1c5b6411d828e 0x1cec3a587470e7e 0x12e4289811d0e86)))) (q (q (q (w 0xee208ec4050136 0x3bc13a80c70612 0x12e428986ba818f 0x1d2c5b687468613) (w 0xef418487430e76 0x474519821f018e 0x12e440681470a26 0x152204dc4050136)) (q (w 0x232415040c7842a 0x7340a880c9023b 0x1d32184c8270fee 0x1d0c39d86b706de) (w 0x154c50883090db2 0x51c2938555103a 0x231c353409b8136 0x192c155868b0856))) (q (q (w 0x2a435786a90aae 0x126c49b40a98136 0x4242878144828f 0x290413881bb05aa) (w 0x2a411e89a31366 0x146434441458136 0x2c0c2ab83590c96 0x42428684d1112a)) (q (w 0xe5416a827502d2 0x22341e2818f16c6 0xc2604d82ab087e 0x1f7c3eb88c70fa1) (w 0x155c32582ab16a6 0x2a404d81450612 0x265421586c28613 0x1bf42f18a670cc2)))))))) (q (q (q (q (q (q (q (w 0x155c32582a90b72 0x26c1558951046a 0x2d2a202c309028a 0x3240778b71078e) (w 0x1aee05483090136 0x11ec3408a190d09 0x66c2df824906b2 0x1aec1388275043e)) (q (w 0x249c31685570c96 0xc240a286570c22 0x2a605484051426 0x15220a2c83703ed) (w 0xaa406343098d86 0xaac36182d5054e 0x2a4156809a818f 0x1aa41e487968137))) (q (q (w 0x101656c86888153 0x1afa2a4c8430f29 0xeaa35dc68b0792 0x134c40546d18bee) (w 0x6be0ba81ae901b 0x2062411c21516ad 0x14c44f848198a72 0x20de0ae88de906b)) (q (w 0x18820bcc1791145 0x5a4063462188c6 0x154629c8550818f 0xe5237bc52d0ded) (w 0x22342f94395911a 0x236007808c8be7 0x2a6a2adcb130ab5 0x42404648438a6a)))) (q (q (q (w 0x1f5c12487c4811b 0x12dc24d86808493 0x77e0ef81d690bb 0x21c655f8a6b127d) (w 0x28fa444c49b0f45 0x12dc26f84dd0522 0x2b1226ec4ff0a0a 0x225e33c87e100ee)) (q (w 0xdb418148a182d2 0xe9c1d4807b00f2 0x13fc06a848502b2 0x1dbc4fe869f1016) (w 0x155c31f86e70f52 0x195c42a85270b06 0x149c42785831142 0x26c3d484d30cb2))) (q (q (w 0x1e343d587a70f4a 0x20ec36043038136 0xdb606a811f0d3e 0x134c03b89870d5d) (w 0x2d6434148a193ca 0x1dc4c348a38d52 0x2326332868b116b 0x2284451880b0b7d)) (q (w 0x155c293864b0b06 0x1a1445a86aa9143 0x18c04548a19142 0x34406582890522) (w 0x2d2c481855d01fa 0x1e5c03b820b0aae 0x1dac35f87990cee 0x1a743ce86e30f1e))))) (q (q (q (q (w 0x22d43cd40639142 0x18c045c6870d5a 0x87c15289fa80c7 0x13040e28119023e) (w 0x226c1d181f716ba 0x195c445884f0b06 0x1dc10586590a4e 0x1abc354866309a6)) (q (w 0x3f61e6868b0d56 0x3441a88aed16bd 0xf6c2938b4b0b06 0x1afc33b879707a6) (w 0x1a74371878f0ed6 0x18e045806301fa 0xc0c0b3816f02da 0x1dc0b186788117))) (q (q (w 0x1a7c06a888b15ba 0x1d0207ec09b0f1a 0x9c40ab823d023e 0x222c40e80c90aa6) (w 0x20ec33c86c100ee 0x26c16280fd02d2 0x4845ae40fd8116 0x5b440e88c90aa6)) (q (w 0xa2607e816702de 0x154c06488170bf9 0x19dc03b881d1116 0x5bc0b3808b0512) (w 0xab43a0408b81fa 0x19ba07ec6c1023e 0x47c53e828995c6 0x17f45ae88c90523)))) (q (q (q (w 0x2b72181c81d0aa6 0x5a40b1869f01aa 0x222c1b681568747 0x19e21b6c81d0aa6) (w 0x1d041b680770746 0x154c1488b5c8747 0xe8a148c81d1192 0x1e3404582c5055a)) (q (w 0xab418143a38136 0xe8c0b3816f02da 0x225c3d2408b8116 0x20742a98659109e) (w 0x7bc24943a38136 0x126c2288479096e 0xa9c3d287a10756 0x35444589190e82))) (q (q (w 0x5a40b1869f0d82 0x224430d85530746 0x22c3d18659103a 0x26c3d387ab0f1a) (w 0x35407e891c87a7 0xe8c0b481630d3e 0x3f604d878d07a6 0xaa427581090941)) (q (w 0xe8e11e89a304e2 0xb1433c807706d9 0x3f41d187410f1a 0x24621b6c09b0116) (w 0x1a7c36083d381aa 0x154c1b6816902c6 0x1e341d18741103a 0x3f604d808b01fa)))))) (q (q (q (q (q (w 0x32448e81211191 0x1b441e281bb04ea 0x22c288816f02ce 0x5bc0b3829101fa) (w 0xa4607e808b0a22 0x32413a85f304e1 0xa4433b80771116 0xab407e816f0116)) (q (w 0x22c28881670606 0xc0a148c0fd02de 0xa44250816f02ce 0x22e04580fd0a22) (w 0x2d0407ec20b0d01 0x203c41a4291839a 0x25dc20143038936 0xe8e4f0836d8896))) (q (q (w 0x2ab435f84211339 0x1ada1e2c79d0f36 0xda44ba43db8842 0x2672201ca4f0e9e) (w 0x100c3ef44a18d7a 0x28c440e44038d9a 0x1e344ff869f01aa 0x20244818a248983)) (q (w 0x17f606a8a5a8abb 0x1aac3cc89390d95 0x1b9449c83088da3 0xa9c03189230d1e) (w 0x20742a982a90556 0x22544ce46e38116 0x1dae3d487a70f56 0x1b3c41dc0771275)))) (q (q (q (w 0x154c25088978d12 0x20ec36548a1903a 0x2b9c36648a38d0a 0x225c45188a10f36) (w 0x20742a9892710f2 0x26c04582ab0ed6 0x1bf457386e49143 0x228449180c70b72)) (q (w 0xa9c154892710f2 0x256a371c08b0dc6 0x18c15a82d5144e 0x1a3a031c08b0dc6) (w 0x21541d182b50bfa 0x84c16a43a38cae 0x28ba1d1c3a30bfb 0xe8c20182b50572))) (q (q (w 0x2d9c36842b9878a 0x154c03189230572 0x1304371808b103a 0x6b425140638136) (w 0x107c49f8a79044a 0x267409782b50a2e 0x1e943b5874109a6 0x1b9c3c687a70f56)) (q (w 0x192c31f876f0f52 0x86451341ad8aae 0x1b8c04582d512b6 0x267420a89008433) (w 0x2b1c20a864c8573 0xda415c87510d9e 0xad425086fc8573 0xae649388790572))))) (q (q (q (q (w 0x1ef43c388370805 0x86449183c50572 0x22c16a81e5035a 0x18e04d86e300c6) (w 0x4bc22c81cd0f9d 0x1b8c03181ad8e9a 0xaa41538a2e80c7 0xaa415385b88433)) (q (w 0x1c006817c8573 0xa9c5b1819916ca 0x5f60f2888d09f2 0x24820ccc18f1645) (w 0xb0450380070022 0x794446895b162a 0x22c16a819902fa 0x289c53c401180c6))) (q (q (w 0x1122031c2d50136 0xab43f141998a46 0xe8e0458011056e 0x193420a8393088d) (w 0x249c43c819906d2 0x2aec4ec85b90612 0xaec15e80630746 0x22c00882b7055a)) (q (w 0x281c0db860080c7 0x223416a82ad0576 0x22c00882b700c6 0x1e8c55f87408023) (w 0x189c4338aae80c7 0x1d443a4849b106a 0x18fc1e684dc8333 0x1bbc3bd86a70c4a)))) (q (q (q (w 0x66455f85570fa6 0x7f40ea87f108f6 0x22c49187e51002 0x6dc137821f00c6) (w 0x66604d80111482 0x7563a58abf0f99 0x1d241d38409118d 0x56c1f5812f0e7e)) (q (w 0x2154427855303ee 0x196440e80770c96 0x2b41de85570cae 0x1f9403181d50332) (w 0x9bc13a821f0192 0x22c04d8923036e 0xbc40088a4103fa 0x56e00881e51482))) (q (q (w 0x20c4053845f1059 0x2afc0e6829f0c76 0x56c16a41998936 0x18bc013415b8116) (w 0x188c35840278896 0x183422588730892 0x87c04d82ad00c6 0x22c16a81b704de)) (q (w 0x2d0a008c01102b6 0x299c184808b839a 0xab415d82bd13b2 0x460ad82b70022) (w 0x8ba0adc63d0809 0x157451541d58002 0x134c357422f9012 0x8be117833c8613))))))) (q (q (q (q (q (q (w 0x1f2a008c01100f9 0xc0c3d1433d96da 0x1e943d087a90f56 0x126c5458b0a8607) (w 0xe8e2ab8625096e 0x1a0a1e2cb0d0d0d 0x2c3433f4403961a 0xcee586833a880b)) (q (w 0x155c31283c5080a 0xc0e04d830302de 0x299a202c1fd00fa 0x20d41d1849b1246) (w 0x10262ab862508f6 0x100e0fe88230805 0x102437e89230675 0x155c31281fd0806))) (q (q (w 0x192c15482a70b7e 0x248c1e2433b8aae 0x7f4202833b0432 0x126c26985408433) (w 0x1c4438b871308f6 0x86438a87190e36 0x13c43d1421983fa 0xcee3d387a50f56)) (q (w 0x1a244f289cd0d01 0x2aa413843c58416 0x924341821f00ee 0x26c19d816f078a) (w 0x18b42ab864b0606 0x82c343433b924e 0xcec3d487d702de 0x26fa181c09b0606)))) (q (q (q (w 0xb52012c473004a 0x86603e82190606 0x8f430682a709ed 0x1f14105867e8677) (w 0x86619d8218878b 0xc0e16a830300f9 0xcee50381b70b55 0xc0c19d818f1629)) (q (w 0xf6c28d43038432 0xcec0b189ae8677 0x7f410082d50332 0x12e424d88351066) (w 0xb540b786888333 0x136419dc1fd0416 0xf6e3a883eb0f56 0x26c3d1816f0745))) (q (q (w 0x235c21a82c08747 0xe8c225844903ca 0x1e8c3be87b103fa 0x3f41d144038136) (w 0x3f604d87a302de 0x794201818f05e1 0xf6c0cc80fd05aa 0x155423d825d0136)) (q (w 0x155c32586250a4e 0x4403e89270c2e 0x1362008c3030432 0x7f403e80fd839a) (w 0x1e840b386c48333 0xb54463841b0842 0x149c2ab864b0332 0x443e587470f86))))) (q (q (q (q (w 0x6643e640118432 0x1c02178c74b0a4e 0x15542c186c91396 0x1e92181c74b0a4e) (w 0x57c0b387f50c7a 0x1f6417882d50606 0xd5a008c2190022 0x293c28d415f86a2)) (q (w 0x59c0b1881485e3 0xc0c0cc82d48607 0x192c178874f0a4e 0x1f5c3e8849b0aae) (w 0x4610c80110fbe 0x19bc03e89af1619 0x8661de85d48333 0xbc635b883b0cdd))) (q (q (w 0x1162181c2ad0021 0x3f607e81cd168a 0x1b021a8c96b12a1 0x22e3a087a30116) (w 0x149c2a980fd1679 0x5bc03e8199103a 0xaf403e809b0116 0xbc2045c0110606)) (q (w 0x20744ec8553042a 0xaf41a8821f10e2 0xc0c03e82d511da 0x460458011056e) (w 0x1e92045c4370891 0x3f63eb8797078e 0x27220ccc23b14bd 0x1fd431f86ab08f6)))) (q (q (q (w 0x155c1ec87ef16a2 0x1a40b9422f845e 0x6aa178c0950122 0x20343b241b98372) (w 0xc0e3af87630ed2 0x1abc352880d0d55 0xd5e181828f0d52 0x2c4c31e87890679)) (q (w 0x120a19ec5570c7e 0x7fc19b842309be 0x239c4fa87ff1012 0x1f643e286a9051e) (w 0x1f43b186f30efe 0xd5c117433d867a 0x2cac34b4357887e 0x1a9c24d89ee8747))) (q (q (w 0x13f41ec8b510fea 0x155c11783570c96 0xcf2117c011087e 0x8be11784b90022) (w 0x174447386d30419 0x1a5c2ab85bb069e 0x1fd4350868d0d32 0xf641e783d516a2)) (q (w 0x83621f8011045e 0xc0c117cb2b00f9 0x18f43ec43038022 0x9c2181c303067b) (w 0xd5e07783b71342 0x1da43b2875709a6 0x1f41e383bd1656 0xf6e00889270c5a)))))) (q (q (q (q (q (w 0x29343ea835701f9 0x10fc493862d07b6 0xc0e18183bd041a 0x3bc1abc60d0ee9) (w 0xc0c11e8817111e 0x106c49743db841a 0x20cc24d87608807 0x1da454782931122)) (q (w 0x2cac3a9875b0ebe 0x1f412e801101f6 0x14fa149c33d041a 0x103c43581a50262) (w 0x20142fc834f0fda 0x2a3c024841b103a 0x1d7c3b487390dbe 0x2cac3a9875b0dba))) (q (q (w 0x270c1ea83cf00fa 0xedc1dc82fb06c2 0xef41e3899b01de 0x8341ed83030526) (w 0x67c40141318022 0x11d430581db066a 0x13ec27e84df0a36 0x1bdc2dd864b0c22)) (q (w 0x1f448485570cae 0x106c3e283d5079e 0xbec09887630fb2 0x3bc1db83b906c2) (w 0xa4c1de83c71336 0x17aa098c011041a 0x67e3ab8765083a 0xd32106c23d06ad)))) (q (q (q (w 0x1ec58b42938762 0x247426a841906a6 0x1d4c40589051116 0x32403e86dd0eb6) (w 0x1d4c2898b6d0092 0x1a5c1ec86df0eb6 0xc0c0788b488607 0xbc2181c6970ebe)) (q (w 0x236449281b900fe 0xd64338843f0c06 0x1b7c34b83d90ebe 0x6645a441b98606) (w 0x1ae20dcc6970372 0x8340cf83038566 0x67e06480ef01ce 0x1d6c3a9836f0605))) (q (q (w 0x83640b87650dba 0x8320cfc07d033e 0x67c1e3875701de 0x4c400881b900fa) (w 0x6e6479807c833f 0xacc364419f833e 0x12042e8420d8ffa 0x20242a58419082e)) (q (w 0x83406580d113ea 0x1243d9877f0de6 0x10fc3fa86a9051e 0x1f1400887630262) (w 0x3f448840d1833e 0x1d8c21f80c901de 0xacc58140fd8022 0x1f406880fd102e))))) (q (q (q (q (w 0x1702068c19f0262 0x223c35440fd9036 0x3442ed82b301fa 0x67c00887630262) (w 0x110c2a58b1a81a3 0x2a62065c3d90196 0x1ae40ae8069057e 0x250207ec443083a)) (q (w 0x2ccc3f680a303e6 0xf1c1e783d5137e 0x1ec065869701fa 0x1844338882700e6) (w 0xd6458f85ff0aa6 0x24b42ab881d0cae 0x1b743af8739025e 0x12403e87530eb6))) (q (q (w 0x4c406880110372 0x39458d8aee81fb 0x32c2a580010ace 0x154c413807b00f2) (w 0x155c40e8b1f0bfe 0x1f412e812f125a 0x1ce436e875b0ea6 0x34400886df0132)) (q (w 0xa7a000c1b901fa 0x4bc29385551682 0x4068807d0e96 0x32e1b984cc8003) (w 0xd7a068c045011d 0x74027407580ea 0x2cac3eb404f830a 0x1c64008876701cb)))) (q (q (q (w 0xda441040018002 0x1d94403876081fb 0x18f43a841318ebe 0xf6198803c833f) (w 0x236a045c1670115 0x6e6002838b06f6 0x1542065c4ed0195 0xf944c4420d851e)) (q (w 0xb8c16f83b2857f 0x206410488508607 0xd7e1478818867b 0xf943de878705f1) (w 0xf9c181436f87ce 0xf6e182884c8717 0x1432202c8d70895 0x26e423a43998732))) (q (q (w 0x162c4f4440985f6 0x1ed43c082f8883f 0x1206459871e886b 0x120e29885290fb1) (w 0x1286294852b0fad 0x2342251c12f081d 0x34c3f544c1961e 0x68c42f44d9952e)) (q (w 0x130609284c089bb 0x1d8a26fc9dd0ec5 0x2b0a276c52b0a5e 0x239416a44f182ce) (w 0x148e0b2844a89f7 0x1e92241c4830fbd 0x167c3b1452f9112 0x250c38f454190fa)))))))))) (q (q (w 0x2cc26745518902 0x5522aec3b712fa 0x14ec3b1456790a6 0x2124150459f8a6e) (w 0x1f4429887cc8543 0x1f2429887c48b7f 0x17561f2884c8b83 0x1bea2f5c3e90895)) (w 0x128424146019676 0x128609089b08907 0x182e35686cd0e6a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116993321895460961),(3,1026919682631073927),(6,1026919682631073931),(8,136352395354240),(10,657604719695413264),(18,59485062437019639940397353019881619527),(19,68008571363929545369591948),(22,7342524800849396482188),(30,3122383375952297372136621685297776514333548554),(39,16616688715104353277841031299877453839),(49,8264979084927757074479),(50,13651113095330943262770),(56,918845935957803149),(58,12396716462477357998091),(62,46),(69,139103321989277),(70,5050884557557899726109563908374667),(77,869295341987176495),(84,963853890657984601),(85,127242468005662085500534803),(86,1013428676367556761),(91,14161502355),(99,869297542688546844),(101,1139544310817661106),(103,1135041812513890484),(104,7416311777693990502540),(114,136347495440431),(126,13651108587333000814642),(133,864759302471499804),(137,133053122240658),(138,7969754636150751019153),(142,11585379519488739065882),(147,14351864159359312551942),(149,117660227911766),(152,8929088893177320439846),(155,102265051635847),(156,8412557569709464420508),(162,216198623455821838),(163,4722929496602325114972),(164,9335174022963675021472),(166,8590467120),(173,138548129570904),(175,14942371661443848749073),(188,247607957310063223079140941863),(189,1134986279256989793),(190,9298280515572252205233),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,14905419600110310195234),(195,873791246241448070),(196,873793445264703622),(197,873797843311214726),(204,118210050842771),(207,1135009367189028922),(211,1117015867454570701),(213,11275657350),(214,1089973372995911727),(215,1819518574713471015),(220,133055336595591),(232,4722911480552870125624),(233,475425498677160138348350767243),(234,1338782651207984607975840436797446),(235,11544125578),(238,8356662278288005276187728172826653),(239,11879669898),(245,139104597278924),(262,36574175493948579860832281),(263,157236001693710),(268,118207567044691),(269,12886352016),(270,6288294749438710112992674367979542),(279,925761),(280,36272091640008663909163026),(281,11289920815357093109778),(289,950361788171845811),(290,1089973376620331187),(291,1089971177462849682),(292,13651725658006848667698),(296,14942159963120948363279),(298,123155772080155),(300,117661167575174),(304,891425031574052344718489354278),(324,6862837384138931429398),(328,6862837346205176291371),(329,968389931918614670),(336,1292565532004139034),(348,1089977225246474354),(351,133056008216777),(353,1135012671227568284),(355,1292559484488859662),(357,68727597703233),(360,38688024552122086167093270),(370,80273610948710),(372,14794739153262386675778),(376,554655172533130406168439644296),(384,1468220762355195910),(385,14497276099),(388,9297843626821280489496),(389,211692274780913678),(399,2842911),(403,13557612559),(405,1486246156249423882),(407,13691871370),(413,76170628539817712691847215),(414,4169256925423617753102),(424,12282380465),(427,133605025530002),(430,30226687643572036574920720),(431,11806461204855794294809),(438,9150598488137263218840),(439,8302012232500166361208),(440,282280555275775397087943393298),(443,133055269994707),(444,117661972979858),(445,133055135768722),(446,133055269986450),(453,136904298913987),(457,9335169527061367455961),(458,1135044011536842919),(460,9298280542512569057480),(461,133053390708902),(465,864774698922532888),(466,1540294300385599558),(469,1135044011537268916),(474,118761685803158),(479,102266796662930),(482,79171682705455),(489,1288077326143430681),(493,76472970819354333478969538),(494,2434136767347830231678982132613144),(496,9187505488733838868674),(501,1135009369000632363),(502,8412692696941886718105),(505,252231819058159630),(510,9187505488733100589209),(511,1026942225236975816),(513,576529479565582424),(514,8412728725738905682080),(516,13208990271843865518118),(517,1540294300385599510),(527,9187573044927339765916),(536,8412728729037172129949),(538,116561924391024),(551,1612413468081176614),(553,549957784193497929607120731413282958934050),(554,194621209362531),(555,194621209395299),(556,70372703944730),(557,16443531443),(564,16711983320),(565,1139547611231699095),(567,38690090862199362336251929),(576,9150449851754151936057),(577,16913465473),(579,2535600816102142132265419658395682),(580,13282196226605859799080),(582,15638003880),(584,517962341497905166),(592,157233853997081),(593,190221686292539),(595,13429788193594314162220),(596,9664208945),(608,8965694149300796743709),(610,1896078671618916402),(620,576496490122526745),(621,13651153627726985224245),(622,4722830383870988599310),(623,123158188392512),(624,105562780344367),(625,13724936101522781667380),(626,921139219441970303187357696050),(629,1121529912374952103),(630,12885958781),(632,9187505493130476003485),(633,576524531696025650),(634,76171514087164425658622131),(635,9298276039463032750258),(637,1121515067424448672),(644,11142653108091565236238),(648,1121520015226888345),(650,114852675792886373922201692),(657,123709554925713),(659,3539072),(663,123153691811936),(665,282281160218219465731658104847),(670,122106267599560895718228032),(671,14351864145614343323654),(672,16644571265),(673,14499438098204019736582),(674,14315123789751604543522),(675,2312442300355490579888528234397714),(676,1008923974476578905),(677,15089733908562725388294),(678,15089887040847405711394),(679,3449143),(680,614076294640189578897028169750),(681,3514655),(682,3547451),(683,3383424),(684,2269453),(685,511805950012342414503419243233543486767170),(686,73450582442805770187129014),(687,14794739135668052885538),(689,247614305056154502556540813318),(691,252231818252861462),(693,3449113),(694,3514649),(695,3547417),(697,3416349),(698,134156727795924),(699,3547421),(700,3383583),(704,136905573982361),(705,3547423),(706,1414189110826254383),(707,120897341779946266543521856),(708,3187043),(709,139104933011672),(710,1441222257086570543),(713,396364600662237198),(715,3547439),(716,3186995),(717,100613904359450),(718,282270278373146871828672757766),(719,12885958753),(720,117656401920065),(722,16624574905800796888285198),(724,3547447),(725,1089973376687440040),(726,68917073743771113484451993),(727,3947868971642804027406),(731,1711436585998639196),(732,1089970077414260850),(734,36574175471422335386845231),(735,16644055146),(736,16644055142),(737,3547457),(738,3252579),(739,2028448957264014187361744988487686),(740,14647165200672710262850),(741,3318091),(742,3318097),(743,14942313105852063088706),(744,15052993570294320398402),(746,76472970819354333613318338),(747,3187019),(749,80273610948720),(751,33853612730416107618893890),(753,98967590600816),(754,1950089428668301334),(755,1540279456911474713),(757,123709487841433),(759,3514711),(760,1544761063621574670),(761,1135044011536834727),(762,563013730599182365),(763,16712007861),(764,3514715),(766,106114483224721),(768,68724979900430),(769,4722911480553876947000),(770,3514721),(771,80273610948714),(773,10552654602935479763064),(774,227),(776,3449191),(777,18777373921608059592012769921887248418),(779,3416427),(780,35063092006408789468790858),(781,3481963),(784,307042983687456028022492430370),(788,136904298406033),(789,3984978645767281827866),(790,3416435),(797,109412398870107956040917039),(798,8389402712),(800,3449209),(801,123709555318987),(803,265739867550564366),(804,172627285393437),(806,1558296054108479517),(807,1103514962096447634),(808,70377133736044),(809,9597616150),(810,102816283836554),(811,3440768),(812,3473536),(813,118761685434503),(814,842273192386732086),(815,1418704259755442284),(816,1026919683100868776),(820,8590467128),(821,8302030247994227081244),(830,810742502202146832),(856,1099011914909532372),(857,1116992773347090489),(861,7895909108658951888924),(862,15100805213),(873,1441220608355999797),(875,819735405792378934),(877,837749804301860922),(879,864771402066083904),(880,14020966716625669070901),(882,963869287847886934),(884,1008886590141939808),(886,576527276448301081),(888,13288718411),(890,157236001693725),(891,8389558369),(893,190223900885021),(894,1135006073687965820),(899,1823994135250690054),(901,8412728726288393060509),(902,1441222253865246745),(903,122105197422654854925770786),(952,9298028310144358809756),(954,1094498968627724434),(956,819754099772031030),(962,1292591920887226394),(1008,1008885488952279089),(1011,1360113478899417105),(1012,2629919),(1013,21542158358),(1014,13208413754460270542886),(1015,1117015863091576921),(1017,157788509052976),(1018,1117015863091658841),(1019,19193618454),(1020,626466576952119163117052018711),(1021,13872496542763753201752),(1022,576514084523188246),(1023,576527280542253112),(1026,3481959),(1027,4722884455657577693222),(1028,576527279736946744),(1029,544999334170386520),(1031,3022976),(1032,11142297321521979711530),(1033,1288131757673406486),(1035,133603213631638),(1036,1441214007528063023),(1037,85769423954013),(1038,3506304),(1039,2351232),(1042,108205613165563492789141574),(1043,19193618446),(1044,11142315338119512449038),(1045,8965991420966902775942),(1047,11437526296992653131814),(1049,13577348635934796931113),(1050,13577348635934797389872),(1051,8412728714190879137937),(1052,157233853964302),(1053,157233317126161),(1054,136904768675993),(1055,1139547611231568050),(1056,9187451396603331231826),(1057,66524816007216),(1058,4722803382616941281306),(1059,3416379),(1060,2580767),(1061,9335079445720152146073),(1062,9335079445721964413122),(1063,3481903),(1066,3449175),(1067,517962341498183702),(1068,436896997308579865),(1069,252231819058167830),(1070,911167394966475503928498061328),(1072,4722830383871055749134),(1073,9150548936445525671993),(1074,9150593984536427307062),(1075,3416445),(1076,16309330098),(1077,14315123807345938333762),(1078,11879317569),(1079,1008869545362612320),(1082,2176963526167573512214),(1083,1139547611231699122),(1084,3416411),(1085,1558308699163516954),(1087,138555109933185),(1088,16644833409),(1089,2941271),(1090,16309330130),(1091,216198623187353614),(1093,8590114830),(1094,2040037),(1097,133055471313042),(1098,138553498763357),(1099,10552672603039532548143),(1100,576496490189807633),(1101,3449203),(1102,1418697662014439474),(1103,119311374639250),(1105,10552627567043258761263),(1106,1008906378531954727),(1107,2170465435547780508135207559380998),(1108,113643749955256794804297784),(1109,13872496542762679066649),(1110,1116998267818156087),(1111,1630414672786972770),(1112,13651153631026661179442),(1115,136351925076011),(1116,123708816728209),(1117,139104932503720),(1118,13208332681418425950255),(1119,37783101309053561691562010),(1120,1414193508872806426),(1121,70373106712624),(1122,79169199677487),(1123,1711436585461702748),(1125,1026919682631098536),(1126,118761685852310),(1127,123709488177302),(1129,1026942225639629000),(1130,13557358727),(1131,8412728726839155589314),(1133,118211594076295),(1134,9187505493132019597506),(1136,113643749955257344492765209),(1137,105560834596928),(1139,8389140528),(1141,1094477526070542490),(1142,12953428128),(1143,4243192538101029683222),(1146,819734300642893839),(1147,100065222246415),(1148,8154384215269987958920),(1149,157236001456153),(1150,1094498968359362743),(1151,74961665925842512922214550),(1152,123709823656081),(1153,563016481593032760),(1154,70375254491224),(1155,70374918864922),(1156,68725986967626),(1157,157783878352922),(1158,391845605993062425),(1159,1121520016703504534),(1161,190221015138363),(1162,13356005721448725102666),(1163,8412728726838417309849),(1164,157234122432534),(1165,1099011914909311159),(1166,8590147606),(1167,8590172182),(1169,106114214789265),(1170,11879637126),(1171,3408000),(1172,3121280),(1173,576509136654090295),(1174,8590417942),(1176,576529478290440221),(1177,819735406262214710),(1178,139104933011623),(1179,576529479565672540),(1180,157236001480729),(1181,19193372686),(1182,123709554892945),(1183,70372704010266),(1185,576491542320398358),(1186,4722911466257004249113),(1187,118761685926023),(1188,15101296729),(1189,16712007769),(1190,136905574064343),(1191,136904298954967),(1192,12282380456),(1193,70372704010282),(1194,157236001693722),(1195,2515308503280075497729613917339700),(1196,13208413754460270772294),(1197,106114147680400),(1198,9664725057),(1200,963849490866233359),(1201,1139547611231781084),(1202,15638003879),(1203,100617260572807),(1204,19194372110),(1206,503638508511097500995821946896978467684418),(1207,136905573965977),(1208,118211057164423),(1209,15975704609030874193934),(1211,15101239456),(1212,76473561164708137047490754),(1213,9298280542512233480392),(1215,12953321521),(1216,139104932790485),(1218,70376864882713),(1220,133055404237001),(1221,1089989871509602502),(1222,3947868970543292301326),(1223,1139544311555875029),(1224,7564079388915934544008),(1225,1008908577555210283),(1226,114852565094406983399596124),(1227,8929066404872709161106),(1228,123709823656093),(1229,14362869846),(1230,68727597850716),(1231,118761684885527),(1233,133603213631654),(1235,576519582752784426),(1236,576524531696156754),(1237,136905439813848),(1239,837748699420827695),(1242,487304290122605574901487157182466651111458),(1243,9187451394953929654320),(1245,1876088),(1246,32040223946946570214768650),(1247,30226318708690562383929350),(1249,1094493471136735379),(1250,1121529913046376658),(1251,576487143736950822),(1253,102265051283483),(1255,136904030486741),(1256,119311374540934),(1257,10469900315),(1258,138547123159105),(1259,56219478263038699408637976),(1260,837768498281513018),(1261,864790096045736000),(1263,121510397894802),(1267,819718361281486902),(1268,138553297805468),(1269,7969961829223346929810),(1270,16712106151),(1273,111225640025577860217970735),(1276,123709823656089),(1279,1117015867252736089),(1280,134704335896755),(1281,9187451444436852465814),(1282,16309174450),(1283,1089973376687440038),(1284,68917073748269213271957657),(1286,819740898048262171),(1287,8590172174),(1289,106114214731921),(1290,1441218407722131481),(1291,136905439764681),(1292,13208386729564038815782),(1295,12282093703),(1297,8412728726838350250144),(1298,1135043453861634153),(1300,56826586155608937123874756305851858950),(1302,136347026014313),(1303,1116991675178483832),(1308,1666395641519816791),(1309,68917073748281861346967709),(1310,14020538893904938770548),(1313,1135043461781430389),(1314,124806650757288),(1317,8412526040113757872262),(1318,1135040155125457008),(1320,9150404784419448447030),(1321,1540294300385599513),(1322,842270998262898835),(1323,133603213631623),(1324,8412557571358731853959),(1326,9187491977930661314694),(1328,123708011577497),(1329,11437499272096421175318),(1330,9187505493130475708561),(1331,98967590600810),(1332,9335174031210079502548),(1334,1878086810480295983),(1335,139104933011688),(1336,117657945169943),(1337,837769589873303595),(1338,66526963793945),(1340,1008905284121591904),(1341,102265050841115),(1342,963872585039691799),(1343,117659959230487),(1344,684577383084515351),(1345,481917598943272977),(1346,837748699420811279),(1347,98967590600806),(1348,3800277003555106373646),(1350,648550785088839695),(1352,1396163716999208998),(1353,1288061932712206361),(1354,238052857880624),(1358,157233317101585),(1360,100616455266439),(1361,1914089222441812010),(1362,14351864157160289263626),(1363,136905574064281),(1364,10134487054),(1365,75264044999739153810210976),(1368,265735469504053262),(1369,12282282007),(1370,139103321694361),(1371,12281241623),(1372,576523978181894170),(1374,123708011577489),(1375,576519580135342127),(1376,75264044999739702894657693),(1377,9187505493130475733149),(1379,123709823328401),(1380,7084346949409174569100),(1382,1135012665723912256),(1383,1135043453593067613),(1384,70376328011793),(1385,1585337445967994968),(1386,70373106638865),(1387,68727597703255),(1389,216198623187353617),(1390,1008892087028678678),(1391,13557153863),(1392,576523980396748826),(1394,702640709861343247),(1395,1558314198265159709),(1396,106394622287662012103843857),(1397,123153960378464),(1400,576524531696066610),(1401,79172353777679),(1402,1360113478899384337),(1403,166029410197518),(1404,70375254450201),(1405,15369650290),(1406,9150404794861318774800),(1410,123314123386407213708361757),(1411,1950129011758063633),(1412,29058375694),(1416,576519580135317530),(1420,28789940238),(1422,229254349037594),(1424,720662261773983880),(1427,873798942822842502),(1428,544997681681326127),(1429,7583834159),(1430,6235720156976914792593),(1432,138545579434077),(1434,601696894284350861488280829999),(1435,190222692925451),(1436,108203104088588605979025455),(1439,16912490593),(1440,102262097961003),(1442,6862891436129948917787),(1448,9298275989428407902297),(1450,157233317068817),(1453,86443804561210571946672143),(1456,106114214764689),(1458,810746350761476216),(1460,106114483200145),(1461,139104933011624),(1462,21270163250965454835942612282781663298),(1463,623965305704648277820914917401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188e33f81a30cd9 0x1eaa313c82b0ca9 0x28ec225452f8a5e 0x1a3e0b08ac28c5f) (w 0x13b627689d50ed1 0x1b463e281a30e61 0x1b8e59f8aeb0f55 0x1f52373cb090d71)) (q (w 0x160c0aa47018a6e 0x1c4e092898c8e23 0xea211bc23716c9 0xea606c81a30be2) (w 0x11122f8c1cd1219 0x1fdc53d47199356 0x2a243c9471b82aa 0x14ac37e473f8e4a))) (q (q (w 0xda4300476b8bc6 0x180629586c90f2e 0x5f23b7c069029d 0x3cc32d417d855a) (w 0x1e2612b89ec8cb7 0x5623f1c11f02ad 0x1f9603b82c7858e 0x1fc6001800b01ed)) (q (w 0x2761c3809d0b8d 0x143c18e896504e9 0x16e218ec3ef0772 0x2cb42dc4387842a) (w 0xe1e1c382d48b8f 0x7e2400c81f02a5 0x2824224480382f2 0x53c0868096901b)))) (q (q (q (w 0x14d4334409780da 0x1f9a29ac28f021b 0x87c47747e78416 0x208611d8a54902b) (w 0x42e09781210215 0x104a411c3690825 0x2a0c3d14413863e 0x14e43ac482d8cf2)) (q (w 0x262a2cfc59f0f4a 0xf6c27685410b16 0x1504234859f088a 0x13b21edc30309da) (w 0xf6e1ed85411302 0x15041ed83e70b3d 0x20c6071888687b7 0x21463ea85390ec9))) (q (q (w 0x1e5a429c3690ead 0x214e429853906d2 0x15042cf858b0e31 0xfdc2cf485f89da) (w 0x21ce42f88718a82 0x14e43ae875505f1 0x220c1d34435886a 0x21f60d180d908e6)) (q (w 0x9d413780c91029 0x142c23c887d0e3e 0xda43af854113da 0x18cc2f78a52902b) (w 0x114440a84d1097a 0x1834534885106d2 0xef43af87030ec2 0xf6c3ab83f109da))))) (q (q (q (q (w 0x167c1fd85390d2e 0x1cc240ac54110be 0x130c0d1821f04e2 0x17a4402862d08ee) (w 0x27441d280350bda 0xda43e283bd05f6 0x1cc24845e98f2e 0x214422885e9069a)) (q (w 0x18343e6807d14d2 0x20543cb86a90f8a 0x15042cf83f107f6 0x217c1de83db09da) (w 0xa140e486208bd3 0x186c16484970516 0x12f431a86310b86 0x1f341b484510c32))) (q (q (w 0x1e5c37986a90f8a 0x2adc20542858a72 0x20142f7871f08e6 0x12ac318863310fa) (w 0xda42288619097a 0x1d8c34b875f0ec2 0x149426882850eae 0x21441988341067e)) (q (w 0xfc41fd8a69086a 0x15042cf860d09c2 0xf6c276851300fa 0xc94439885f077a) (w 0x14e435c42858bd2 0x14e434b428b8d92 0x16843ab42c98d52 0x29a41b48850892f)))) (q (q (q (w 0x21541d3849709da 0x35447d860d0afa 0xa2c16484970242 0x5ac2a083e707e2) (w 0x111422483bd02ca 0x21422d0c59f050a 0x21e420788530b16 0x13b424b88fb0af6)) (q (w 0xf6c1648541082a 0xa2c438893d0242 0x10bc2198437086a 0xa1427685a10b3e) (w 0xa2e30e84a6850b 0x9aa164c6b30901 0xc0c3b643db8456 0x1d1c430871c885f))) (q (q (w 0x34c16844358a12 0x12061e685e685a3 0x207224bc4210981 0x82446144c1850a) (w 0x104075810e89db 0x43e40c87968083 0x142615382a90dc9 0x19422a0cb2b0ead)) (q (w 0x13442cfc49b0a56 0x179e53f888a8b43 0x872168c20905a1 0x142210ec5970b52) (w 0x29fc48f4509842a 0x4aa2f4c1690d7e 0xaac2f445ed8a12 0x150409585ed05aa)))))) (q (q (q (q (q (w 0x150638489610a6e 0x5bc284c50905a9 0x17b638489610bd3 0xfec3cd88630b79) (w 0x1a740b5844b077a 0xa143ab896105a2 0x4ac2a0878d0bda 0xb4638487250346)) (q (w 0xa143ab820910c1 0x179a2a0c7090e4a 0x14243c681690a6e 0xb4409585410bd2) (w 0x7e458c85948a13 0x19dc10582d10346 0x150639287090a12 0x218c1ac868f0f19))) (q (q (w 0x1afc1558757067a 0x4ac39f8a7f0a82 0x19dc10587910eda 0x1c2439281a30a12) (w 0x2e4123412b85a2 0x4ae095879285a3 0x2b1c42683f91279 0x13b629c84ec867b)) (q (w 0x2032284c27b0b39 0x10ac4ce454182c2 0x98612f82608bcf 0x1e5a2f4c2830ffd) (w 0xa14334412b8256 0x120c04588808c33 0xa444d74631850a 0x24da319c1f903f6)))) (q (q (q (w 0x1dc38a463589a6 0xb2328c16f0d06 0xbe4241834507f6 0x1ed43c0831b109a) (w 0x23c15d80708cd3 0x237419184830c62 0x19a41a6833f11a6 0x1e0438a80770d06)) (q (w 0x112c22480730f6a 0x19a6142865112ee 0x1e0421b8ac30905 0x120a347c4490f6a) (w 0x1ed43c083e70baa 0xccc19485628d67 0x1f34208840f05fe 0x164c2bd88790f8a))) (q (q (w 0x19a43d986f31272 0x1acc3cb83bd082a 0x1b241fc86a9061a 0x1e04224884d0d1e) (w 0x1b24090844b0f6a 0xbfc29f45638d1e 0x1f342ee832906d6 0xd6c208840f0f8a)) (q (w 0x164c2bd830f10f2 0xfec35489d31272 0x158c21e84830662 0x1a3c36486b30f2e) (w 0x112c4bb8415077a 0x19a4379877f0892 0x274c20845638f4a 0x23b414246b3882a))))) (q (q (q (q (w 0xca619487cc8d7f 0x1cc4156811d0e95 0x5b435480c901a6 0x274c0ab857b108e) (w 0xab43a5411d82ce 0x59c4e9811d1562 0x158c33482850906 0x2d0438a411d8f4a)) (q (w 0x120c08e8285055a 0x2fc1c0813e823b 0xc4c1878592827f 0xcc446e84448b27) (w 0x4fa372c7b50f02 0xf0c07f83a70112 0x164c37285cf017e 0x1acc4a7879701aa))) (q (q (w 0xb143d9877f0a7a 0x59c364816f0d06 0x47427c816d0d52 0x15ac2bd88790ae6) (w 0x19a40ab857d10aa 0x1ace3d282850ac6 0xf0e06a83c301fd 0x59c364842d0821)) (q (w 0x19a40ab857b10f2 0x1dfc2ef442d850a 0x158c359842d0f66 0x1054208442d8f4a) (w 0x21e42c98797129e 0x1042359c1570af6 0x21e4359842d066e 0x1aa433481570af6)))) (q (q (q (w 0xa143d2856302da 0x2fc1e14411823a 0x178429f85c90076 0x274c208403b8bba) (w 0x1e94142856302ce 0x158c0b389d28787 0x107a208c2850f4a 0x111414283f702ce)) (q (w 0xba42c3441f87ee 0x27a4207851306ca 0x1ecc3bf841f0faa 0xccc27c8167058a) (w 0x55c2bd88790786 0xa142b186690822 0xfdc2228415061a 0x1bea1b2c7a5023a))) (q (q (w 0x173401d853d06d6 0xa14162859306b6 0xdfc04480fe8077 0x1472044c0bf027e) (w 0xc5423880bf891e 0xbec06480890bbe 0x1f641b083b3076e 0x105442684d1081e)) (q (w 0x1e5c4a783e7129a 0x1dfc3e2832b0076 0x1ed43c087b30de6 0x59c364816f0d06) (w 0x47427c816d0d52 0x21e42b983c30666 0x18442b5857b10ce 0x19a420881570afa))))))) (q (q (q (q (q (q (w 0xd943d282850ac6 0x12e405f84568077 0x253420a839909a2 0x11c43cb894f07ce) (w 0xc3418a830f0b26 0x177428987c506b6 0x172c2eb85c50a7a 0x5b435482c50bb2)) (q (w 0xf0c199811d09f2 0x15f4308857b10ce 0x158c334841102ae 0xea044c7a5050a) (w 0xee1e180890652 0x22615782b10bc5 0x120a05fc2851239 0x3cc2ed40ff855a))) (q (q (w 0xa14493411d81e2 0x112c1fc8a22827f 0x149c0a686e68653 0x1cc41b81fd050a) (w 0xd3401f89d08657 0xd141958333811e 0x112c56383e9122e 0xa9c09c432b8652)) (q (w 0x1f42938597086a 0x1cc1fd84830022 0xfa448b83450666 0x240410a82130896) (w 0x7f419488370656 0x4bc3a542139096 0xcae10481f48653 0x2182199c8490c91)))) (q (q (q (w 0x1f521a2c0770416 0x34c496435b8a56 0xdae03b814486cb 0xf0e1f38aa701ed) (w 0xbc0b6894f01ed 0x107e371888a8823 0xe6403980c90822 0x8f427d848b055a)) (q (w 0x1982208c50f0476 0x223411a84110552 0x33c1e1841e8823 0x1cc0648235055a) (w 0x8f411d802f0822 0xa140398aa88823 0xc8427a44118822 0x8f41d5848d05de))) (q (q (w 0xb7c1a64321846a 0x8ec0c0841105c2 0x14441c580f68303 0x26c29b87808717) (w 0x1e821c5c38b0dd2 0xab4371441f90de 0x10d6197834c885b 0x1384167810b017d)) (q (w 0x123428981bf0122 0xd0c200850f12f6 0xd3419782ed05e6 0xa414285270b86) (w 0x287c079803501d6 0x1f411e80c90302 0x1e3412a8ae0817f 0xaac04d88950f4e))))) (q (q (q (q (w 0x1f411e82ad0dc6 0x2fe0c080bf01e6 0x21542f6840b1145 0x149c32b888b0b06) (w 0x19a430044f580fa 0x1aba28ec35b0a56 0x14743ee879d16de 0x5bc1de807d09ea)) (q (w 0xab416a82ab0e32 0x2fc07580f30192 0x5f60be823d0302 0x10c445c81651555) (w 0x6fc0f2800689eb 0x8f41d58181111a 0x5343b0451d846a 0x203a29ec2850936))) (q (q (w 0x14f425b4587850a 0x82403e453d850a 0x1d8437884948b27 0x222c03e820903de) (w 0x1716142813f0c2e 0x171424d85930ec1 0x1c229ec5870a7a 0x6340b280718686)) (q (w 0xc840488095069a 0x1c5444580770d06 0xd40148a1f0192 0x6040be8285017e) (w 0x2440f181d68b0f 0x14f4117876883c7 0xd450f80c90b0e 0xeac23c818102fa)))) (q (q (q (w 0x147628e8235047a 0x1d5a29ec433065d 0x5342c3c7650816 0x141c33081c303fa) (w 0x195c29288550562 0x11141de88dd0682 0xa14446834d0a7a 0x32411a823d0a3a)) (q (w 0x3cc50f800904da 0x5f405f80350052 0xff407b40bf8302 0x194363417d87c2) (w 0x1b120c0c1210d96 0x18b40c081c38242 0x606142813f123a 0x1c5a054c0a90f49))) (q (q (w 0xd063ea87651656 0xf0a283c38f06f5 0x141c28640cf819e 0x297438c43c39126) (w 0x1f404d8adc8a3b 0x324155851d0dc6 0x8f411d80bf0006 0xebc12c451d855a)) (q (w 0x5f4176832d069a 0x60229ec00f0006 0x32429e850d09a2 0x147410f888d0566) (w 0x194c11e823b017e 0x164e28e82850192 0x5f647c817d0731 0x33e00180cf05e1)))))) (q (q (q (q (q (w 0x3bc067844505e1 0x45c0ae8180819f 0x14344bd84d1073a 0x5f406780f7011a) (w 0x223400780030192 0x1a2442e8682811b 0x234270888b00ee 0x122c0e085570c4a)) (q (w 0x8ec10f8321037e 0x11e414280bf0192 0x147403e82350756 0x2362088593047a) (w 0x23411e85f304e9 0x1d443f186ce817f 0x1e5c24886a8819f 0x45e04d85370e02))) (q (q (w 0x1d5a031c09b00c5 0x5f634b86b91272 0x20b20c0c7231585 0x47c48e41c18fc2) (w 0x58c178c7410d82 0x5bc178432182de 0x204a178c2d516c2 0xbc440e83998aa6)) (q (w 0x1f404d892512a2 0x9b613680330192 0xbc63d287e1110d 0x248c16a81e51495) (w 0xe6c0f28236873b 0x9bc27c892305aa 0x1d042c287a2846f 0x26c19082368757)))) (q (q (q (w 0x1f9211bc0110192 0xccc48c4321839a 0x199419086c68667 0x87c06482890666) (w 0xa840aa428982ce 0xa244d78b450522 0xa260b3821f0192 0x18a150c895118d)) (q (w 0x8dc137821f0512 0x197a144c07d04da 0x26c1d587ab0a5e 0x28f2190c26f043e) (w 0x2afc3e943339252 0x134419083330ea2 0xe6c0df850b14de 0x8dc14482d512b6))) (q (q (w 0x44136826f043e 0xcec0fa423780fa 0x1f6414d85b3109e 0x22fa136c3eb0ea2) (w 0x1a0c34086650842 0x16cc42781fb00ee 0x26bc1488b450536 0x7d454686328513)) (q (w 0xc84536858e8643 0x221c1f38a7c8667 0x19bc24d8077136e 0xa24199874b0e92) (w 0x2d92144c16f02ce 0xb540db833b83ca 0x66c27c826d0512 0xf9c501426d843e))))) (q (q (q (q (w 0x29f456d42898022 0x94c136439b8cde 0x1444138827500fa 0xcca136c2370022) (w 0xeae3cb86770416 0x213c2a98b5b03f5 0x2d1414c85b30b6a 0xa661d583330522)) (q (w 0x9c410f819b00fa 0x8dc13a82890a22 0xcce008826d057a 0x248c15d82b716c9) (w 0x6dc4ad43ab82de 0x26bc1cd441185aa 0x9b41d583330737 0x66c138807d09f2))) (q (q (w 0xa24008851104ea 0x94c19d426d846e 0xa2627c82d51246 0x8dc138821f00c5) (w 0xe72031c07d04da 0xd4416a4237856e 0x223411b426d82de 0xcce03f853c846f)) (q (w 0x2234199838b164d 0x1a7c2f8878c8667 0x45c3a087a30d82 0xbb4197834d00e6) (w 0x2c078840113a2 0x143c27783bd0666 0x6ec03e89ed126a 0x5a415b82bb1496)))) (q (q (q (w 0x9b437182bd046e 0x223413782710066 0x14c4517403380c6 0x248c15b82bb0bc6) (w 0x45e440848302de 0x24d426880650fa9 0x32413a87c513da 0x16c42a9889b1232)) (q (w 0x272c14e87cd0b6a 0x58c10f874b0d92 0xcc144816f0dc6 0x12fa032c063022e) (w 0x24d426887a7083e 0x2464064827513da 0x16d42d885531136 0x1d04360811f053a))) (q (q (w 0x58c37180650a6e 0xcc10f828902de 0xe6a019c063022e 0x1960b883e70532) (w 0x3ec0b681c113ad 0x1f427c82c500ca 0x9c410f819b04ba 0x143c15e82750822)) (q (w 0x14dc01982750376 0xe642ca406580c6 0x12c43158680822f 0x45c1908b450416) (w 0x1bc46e8347064a 0x29743f8839b0026 0x3240c8818d07ce 0x147c08481710212)))))))) (q (q (q (q (q (q (q (w 0x27b428782bd0a42 0x6a40dd807d0822 0x19403180330336 0x281c306846a80df) (w 0x63c032806f022f 0x63c08b827480cb 0x42452e817080df 0x3c44868796822f)) (q (w 0x1d2c08486a9022e 0x22742c241098d92 0x11440848271043e 0x2d0415e84d10faa) (w 0x10444f689350a1e 0x6a40dd87c500fa 0x1943a587cd00de 0x59c16040658066))) (q (q (w 0x18c371818f031a 0x1e2c278406f80ca 0x1bc3b8868f0a56 0x63c03180650dc6) (w 0x15d450340658322 0x112c22485d50a42 0x63c16a81b712ee 0x64424188810f0e)) (q (w 0x1f445b87e680df 0x22dc105836a8213 0x59c366811f00fa 0x14c43a7868700de) (w 0x272c0a2406f9102 0x45e16a81fd057a 0x1b244e5890b0fc5 0x73403b811702ce)))) (q (q (q (w 0x1d2c34185bf00fa 0x194440848300de 0x178a032c03300c6 0x120c037c2b70576) (w 0x1f8c31886cc822f 0x42403b85950aa6 0x45c298874f0d0e 0x194019806300fa)) (q (w 0x272c3c281568213 0x1d2c37181670ca2 0x1f44ad87cd00de 0x1be032803300c6) (w 0xadc08bcb6b0b55 0x512084c10900ca 0x1b3c08f807707d6 0x1f44ad820b02ce))) (q (q (w 0x42437187510d12 0xcc032806f0a56 0xd6c3ee403380c6 0x19643f801080c7) (w 0xca037c11f06d5 0x16844f64109855a 0x1e9403280bf04de 0x1f404d87ab0f46)) (q (w 0x19601981090dc6 0x4601980ff0021 0x236137808d04e9 0x23415382ad0729) (w 0x195204dc0330022 0xf9c52e87f10162 0x295c154827109d6 0x1444046809b047a))))) (q (q (q (q (w 0x4601980650022 0x23f2019c1e11041 0x1960bf818305c6 0x2c410803303ad) (w 0x8f41ab8033902e 0x2c63f5858c8137 0x164306829311f9 0x16640b809b00ba)) (q (w 0x1b7c2ed80b100f9 0x44142811900b2 0x16640b80c90066 0x1dd2058c29301ed) (w 0x183447e80b101de 0x23ac032805b00be 0x8f440b803300b2 0x164079809a80b3))) (q (q (w 0x3f43b24059902e 0x16e3b0875f0eae 0x1fea032c48b12a1 0x6a4046409b878e) (w 0x24401f81728163 0xf7c1b740bf8126 0x3fe27384c881fb 0x2b4a084c5390b19)) (q (w 0x14b420141458a5a 0x5fe14a829082e3 0x51a0e0c16b0425 0x14b449841478a56) (w 0x25e0ae809683c3 0x7420c0c72b0301 0xa142a841d18a76 0xb1414282ce8427)))) (q (q (q (w 0x8f62988602846f 0x18d2098c2850261 0x3bc18e426d8a52 0xa461428b348513) (w 0x1dc10387f302ad 0xa6618382f88527 0xb3e3f1811f1215 0x14c4366811f0e9d)) (q (w 0x14c434143079396 0x14c4364431d8d0e 0x14c43a743218d9a 0x14ac36443338e96) (w 0x28044f6433b8d9e 0x103c18f815686a3 0x1a7c37687a8863f 0x23c10d43578e4e))) (q (q (w 0x209c53d81568437 0xdd412084ce86b7 0xdbe126859c86d7 0x1f5a1c5c26b04d2) (w 0xe6639887630502 0x4aa1cdc3610df5 0xd321cec99b0022 0x20d439a43ab805e)) (q (w 0x51a1efc7310e5a 0x22e4202440189a2 0x10160978a7a8807 0x104620787110bf5) (w 0xd6a20fc5530e35 0x4241cc435b8aa6 0x86a235c285059a 0x1dc03e41e783ce)))))) (q (q (q (q (q (w 0x9601284708437 0xa3c35a80110d71 0xeda245c68b0506 0x1d1a1f1c37307c6) (w 0x1cba248c74908a2 0xd4c3ac44b193ce 0x1da43aa875d12f2 0xc3c4ac430d861a)) (q (w 0x202c268830c89d7 0x2862186c49b0932 0xc342ad85cf035e 0x184432087530eb6) (w 0x8f423d82850cae 0x127424d849f1016 0xe0c1c2840c835f 0xa144938879035e))) (q (q (w 0x2720d7c75f1016 0x1854244430d862e 0x122623d8b38870b 0x286425688af0699) (w 0x186c01b88050336 0x1d9422882850cb2 0x20400887610ec6 0x11c41d08840806f)) (q (w 0x1d84228894b08f2 0x196440287650ebe 0xe861de8011050a 0xf343ac893d0d2d) (w 0xef41d08767078e 0x3242c343a18022 0x17bc01b83a104ea 0x1b7c142875f103a)))) (q (q (q (w 0x6ba01bc0110eae 0x12545328767079a 0xd341e983250d72 0x1d7407580350d2e) (w 0x7343b180810eaa 0x154c38187390ec2 0xa1432c861b103a 0xa4413b41af8022)) (q (w 0x1c0c3b081af04ef 0x1d5c3ac80590022 0x7a403841af8022 0x7f404a809102ca) (w 0x1f43b081cd138e 0x6bc0cd802b11aa 0x1ce404082850eb2 0x12520d7c01100b2))) (q (q (w 0x23544e383250966 0x1d840e687630336 0x196430d87030e72 0x134404d4291850a) (w 0x26e4b185250ece 0x110c1e48aa10d2d 0x26c20a8011050a 0x125424c849b0ed2)) (q (w 0x26e0088761064a 0x26c1a6803504ed 0x1d840e687630ebe 0x18fc2ff87030e72) (w 0x16432c861b0aae 0x2041488011050a 0x1d5c0d7801100b2 0xde01b80110dbe))))) (q (q (q (q (w 0x73433887e70ec5 0x441428659109e 0x1f400887610e72 0x29c06e81528137) (w 0x93c03b8b3703aa 0x114402d83691352 0x154c2fc862d0ebe 0x1643b284c1124e)) (q (w 0x1d4c142825d00fa 0x19c436f80170dba 0x1d5c01b809b052a 0x78a01bc0110ec2) (w 0x235413a405b83be 0x29e1a680350137 0x117c3db8a390f1d 0xbc04d415388ca))) (q (q (w 0xa1454a40a7814e 0xc00280370952 0x6be00882850a4e 0xa3c3d485bd0f49) (w 0x28520eac7a90d3e 0x1e6a0efc5270b86 0x1401b81df15f2 0x77e00882850006)) (q (w 0x7540ef8b2b0d51 0x27fc0018005006e 0x1a9414781d083ab 0x7543e487c50f42) (w 0xc002803713fe 0x1f141af86a483a3 0xa144c241d58f92 0xc00280370022)))) (q (q (q (w 0x1f6c52986ac83bf 0x13541ae41e38f36 0x27cc3fd82fd0672 0x1a6435586a9074a) (w 0x2140f181df0d3a 0x18fc31284c10bde 0x249c31681530aae 0x7540d781d1087e)) (q (w 0x4414285270b86 0x77e0018005006e 0xf044f9833906b9 0x1a7434c86a90796) (w 0xf34147810e83c7 0x7540ef80e503c6 0x2140018005006e 0x155c31285270b86))) (q (q (w 0xa14493862d02a6 0x6bc0e8843f0022 0x85a042ca5700fa 0x2540e081e70322) (w 0xe5c14c40e582d6 0x10408a8039034e 0x79c10b8191036e 0xfc07280eb012a)) (q (w 0xe600880090102 0xc002886d006d 0x29a020c011050a 0x10404881e900e2) (w 0x20401f803902ba 0x17ca01cc085035e 0x2234003803f8562 0x295c0468271046a))))))) (q (q (q (q (q (q (w 0x1e01c80b101d6 0x23452c8a57007d 0xfe01c80b112a2 0x17bc23483bd14a5) (w 0x1a8c48d85b90982 0x119c23681950f22 0x2c4008803f032e 0x1eaa003c0070072)) (q (w 0xfac4a9403991ce 0xe40cf803f91ce 0x20404b80be8073 0xe2020c1fd118a) (w 0xdc00882850952 0x1c001807d000a 0x4dc020803880e3 0xa14038899102ba))) (q (q (w 0xc00280370022 0xd0c19f807d000e 0xbb4246850f077a 0x45c053802b0062) (w 0x9c410f89ed04ae 0x1c55081a901d6 0xae00180a7065e 0x1aa2018ca7d1239)) (q (w 0x2cac01cc32911f6 0xe7400884c10aa6 0xc002803700fa 0x10f2015c02b000e) (w 0x112c2228161067e 0x193c07f89c50136 0xfec4b3845b1402 0x10600280eb154e)))) (q (q (q (w 0x10f4532828512b9 0x1c60048445067e 0x4414284f512b9 0x101449f80308103) (w 0x87c03883f70102 0xc01b8011050a 0x11b405380050082 0xde42738a050012)) (q (w 0x1322018c00509d2 0x141bc80310c1a 0x1c41f8850c80e3 0xef442b40318062) (w 0x1a8c23487b901aa 0x299440940718e8a 0x130448e8553080a 0x87c01f4081850a))) (q (q (w 0x9bc104818f1176 0x13042a98039140e 0x1401b8011050a 0xe603e839d0006) (w 0x6a44a887890b55 0xe601880410072 0x2401c8a7d0101 0x1041ce80710022)) (q (w 0x196a018c03100fa 0x1c018803987ce 0xd4413840318072 0xac07988db04ea) (w 0x295c07981b88057 0xae018802b000e 0x145a018c5cf08a5 0x18fc26984ff095a))))) (q (q (q (q (w 0x110429885570c96 0x1b3201cc6c10d9a 0xe601c803f933a 0x5b43328ad10d71) (w 0xe435e853102d6 0x1112020c6cd007e 0x240c1de803f082a 0xe436680410916)) (q (w 0x20a440885328073 0x137422a403f839a 0x15140c2858904a2 0x18ec01f8201040a) (w 0x594201403f839a 0x1c643087c68083 0x1c429582ad0fb9 0x82c03b80110e66))) (q (q (w 0x1c63ea86850e2e 0x2060b482a90b8d 0x1aaa042c2a9070d 0x207c00887330942) (w 0x58c36587a70e02 0x1c4040808502de 0x44c0598239015e 0x14a429340718022)) (q (w 0x160c3ed82ad0fba 0x21650982b88103 0x20438b8a9d0d0a 0x1ccc26e87c68103) (w 0x14a434280770022 0x21415281c50fb6 0x46415687dd0e2e 0x1e62038c0710102)))) (q (q (q (w 0x1f1c41e81a31062 0xb540fe82b9037e 0x1a1403b80110e66 0x1c638b8071010a) (w 0x5b43d383590fa9 0x1c6042868500e2 0x160c25082ab0d95 0x1aac00887330a4e)) (q (w 0x5243ee407180e2 0x1c0429587db0f4e 0x2063c187b90a62 0x18e03882ad00c5) (w 0x2a0a038c3fb0159 0x2040b786850416 0x1c043d387d50f9e 0x206031874d0e2e))) (q (q (w 0x20403181ad0e2d 0x213c401806e80c7 0x2042040c7e30afe 0x18c1a0408592fe) (w 0x25e42487e280c7 0x130a04dc2c50c31 0x14fc2e4822706ce 0x129c310861d0c3e)) (q (w 0x840ed81b3095e 0x7ec4e3831100a2 0x201429385971432 0xcd4493862d0cb2) (w 0x1a52010c451134e 0x8242c28697055a 0x126410f84b700fa 0x18942aa89790996)))))) (q (q (q (q (q (w 0x202c2ab852709a2 0xf94353860d077a 0x1a8c354847b0a62 0x1a941f386ad0d36) (w 0x1a5c55e8662814f 0x7f403e82090416 0x1aa423d849b096e 0x1abc29485570c4a)) (q (w 0x1ab435286a7014e 0x13ac01240a787ce 0x202c32c84d5100a 0xe7c350853108f6) (w 0x1a6c46b8331077a 0x18c1f386ad0d46 0x29c03184510d52 0x167a053c6a70d4a))) (q (q (w 0x262442640ad89a6 0x1f41d186a88163 0x1a92072c2ad017f 0x5bc3318691068a) (w 0x14ac05f80110d26 0x112c35480e50d5e 0x14ac49f40e5814e 0x43c05886ae821f)) (q (w 0x1a4c35480630456 0x29c08f84450022 0x1a8c34d84f10d16 0x2c60728695017e) (w 0x162c357852b092d 0x1a8c278868b0162 0x2fc35480a70d36 0x1932058c0e50d2a)))) (q (q (q (w 0x17e406483b706c2 0x1aa4298881d123a 0x111420a80b10d5a 0x112c0b3868b023e) (w 0x39434a80bf014e 0x105c20c886a8163 0x884114803e817f 0x2afc2cb861b0456)) (q (w 0x1aa201fc5270cb2 0x14dc393410f8a6e 0x43c34f41138e62 0x1a1c57487a8821f) (w 0x1dc17841159102 0x1c9c452867901c6 0x222c08f8a84822f 0x4de4458ae5123a))) (q (q (w 0x1f45a085371325 0x5bc0a485be833f 0x1ec43be80770d02 0x49c0f986468353) (w 0x5dc0e3819d0a8a 0x1dec3d781790342 0x1f414a8a73039a 0x1f32093c2850022)) (q (w 0x9ec09341798a6e 0x34c040888707e6 0x1b1c340817f0352 0x5b40b3816f0d4e) (w 0x1dec3d780110e5e 0x14ac3e982ad0e92 0xa140bc87a30f9a 0x14ac2df87d30292))))) (q (q (q (q (w 0x1ec40bc87a30f9a 0x73419940818efa 0x1cf43a281490102 0xa141568081039a) (w 0x49c1f38482824f 0x10fc295856282f3 0x164442a8a2882ff 0x3641d481f905fe)) (q (w 0x1efc3e580770346 0x4439b812b0d12 0x1abc46e8331050a 0x64410a817f0f16) (w 0xb5435f81fd0ed6 0xef404081cf02ee 0x5e424183fb050a 0x112c14282a7024e))) (q (q (w 0x1a24295868281b3 0x8b411188a682f3 0x9a4133819d0342 0x1cdc295873082ff) (w 0x1d2a0d4c2850022 0x3641f581ad8a56 0x36604081cd024e 0xa1406c842d033d)) (q (w 0x49e216828481b3 0x1e020d7c2ad0509 0x3920dbc78b0a56 0x2a220e3ca7f01a6) (w 0x1dc3ec87cb0416 0x5e40e3803b0a56 0x10fc00881af0352 0xa14093816f02da)))) (q (q (q (w 0x14c439a403b81b2 0x49e14280110e62 0x2ac0a0838102bd 0x61445380bd0236) (w 0x7240bb83f304f6 0x221c0d0819d0afa 0x34c0ac857b0ae6 0xf446e40ab80ee)) (q (w 0x5fc031858b077a 0x15ac2a780ab04be 0x1dc0ac88870afa 0x19bc4d783eb01a6) (w 0x5bc29586950d6e 0x2d04199816d02ce 0x1cf43a2873b033e 0x4401d8a730e86))) (q (q (w 0x73c0e68177050a 0x39201dc0d90102 0x34c058403d82da 0x1be037831c8103) (w 0x29fa055c2fb0de1 0x9a058c0d30162 0x1f12013c44b07f6 0x5e205ec7cb0a56)) (q (w 0x3962d280d980ee 0x4ac16a80e302de 0x91c16880b3121e 0x94c10f82850022) (w 0x39208dc1a90906 0xb54530816f038e 0x3960d482850022 0x7a40bc816f004d))))))))) (q (q (q (q (q (q (q (q (w 0x16941608077031a 0x221409580e309e2 0xefc05980b9121e 0x2f40d1811b01ca) (w 0x4424181a9036e 0x94c10f803b050a 0x19bc08f8874804f 0xc2c03b88f70cca)) (q (w 0x3fa072c2850022 0x212454e411b8c1a 0xccc183831d0536 0x87c01d816f0236) (w 0x2e41298245057a 0xa1400882ad077e 0x9e142802705aa 0x46c190806f0665))) (q (q (w 0x2e44428661042a 0xab415e83bf048a 0x7f4129803b0022 0x1be01381e5050a) (w 0x4403b8a7f058d 0x13ec1f383fb050a 0x8540bc8483050a 0xb4c0f2806f0ed6)) (q (w 0xec142802703fa 0x4842b3402784a6 0x91405c811a80df 0x220437182ad077e) (w 0x9c12982850022 0x16cc4278084804f 0x216142822b0536 0x18a05cc077059d)))) (q (q (q (w 0xd6c2ca411b899e 0x1d2c29b874082bf 0x1b2429b86c082ff 0x33c3f181ac831b) (w 0x1b8c14281670676 0xc2c2ca81c70aa6 0xec142801103f6 0x2f2067c6e30352)) (q (w 0x56205ec1a90346 0x120c22583e714fe 0x154c14280110dc6 0x33c01d81fb0b2a) (w 0xfec22540bd817a 0x120c37180bd02da 0x148422340bd850a 0x33e0b68aa707f6))) (q (q (w 0xc8453081fd0e25 0xa1444085bf0666 0x67e3068876833b 0x25c14d822b00c6) (w 0x33c089817f031a 0x9c01d8011033a 0xa1405e82bd055a 0x178c29b8a78812f)) (q (w 0x16d42a98a92819f 0x67c031822b0536 0x44c0bf818d021e 0xab4013803b0022) (w 0x25c14280bd057a 0xa6c1158a0c812f 0x18c1428011053e 0x8ac0d185ae833b))))) (q (q (q (q (w 0x27643bc8a67150e 0x188c10586d08343 0xa1400881fb03ee 0x12ac59c41a98076) (w 0x1c7424887470926 0x18440ce874b0e92 0x163c2c888470c2e 0x142c29089010352)) (q (w 0x44306887700c6 0xaf415680270076 0x67604b8285017a 0xb540b7815f0351) (w 0x21dc03181a1037e 0xab401380110c1a 0x2f415b82bb057a 0x25e0ce8097050a))) (q (q (w 0xa140b780b90639 0x170205cc8810076 0x16cc42781fb0346 0xccc1908125053e) (w 0xab415e8097024e 0x25e01d8285017a 0x46a05ec4491101 0x18342e08361010a)) (q (w 0xa7c2da85f9081e 0x2e405e8415024a 0x49c013803b0666 0x120c440808b0642) (w 0x22e24181af050a 0x1dc0bc86750291 0x64404b82d3042a 0x39205cc08b050a)))) (q (q (q (w 0x19b433780d30456 0x18c03b86230cc6 0x59c06c819f055a 0x2e416a8a6102de) (w 0x9c01d82850022 0x19f205cc08b012e 0x5bc06c82b700ee 0x2f605c8097050a)) (q (w 0x21dc0318085150d 0xab44ec8779148a 0xec1428011056e 0x2f405c808b004e) (w 0x14341fb848c8077 0xec3b5825b0bee 0x17f201dc0b90116 0xaec14280d902de))) (q (q (w 0xee04b82850076 0x1dc33c853715e5 0x43c0698874810b 0x284c08f80b98456) (w 0xaf4067817f031a 0x21dc03182bb055a 0x44c013860d114a 0xadc04b80850022)) (q (w 0xec142808b0dc6 0x272c50980b8817b 0xab415e85e302fe 0xa1400881130576) (w 0x1b4443b80630dc6 0x21405e85370c1a 0xadc0088097004e 0xa14045803b0dc6)))))) (q (q (q (q (q (w 0xee0558476804f 0x29c2042c83f00c5 0x13dc03140818102 0x9e013807c8117) (w 0x2ae4aa8097903e 0x222a05cc0270ca5 0x5343b140bd804e 0x156403340cf804e)) (q (w 0x76c02580870182 0x50428d86e106c6 0x108437d814d0286 0x155c32585710b76) (w 0x24e449d892710f2 0x247406e881d0aa6 0x1f32025c0270242 0x134c4d44067945a))) (q (q (w 0x18a060c02706d2 0x133403140d98992 0x43e415806281cb 0xdea089c4b9048d) (w 0x9c22141258972 0x5062738062824f 0x14120a4c0270a05 0x9c27f415f804e)) (q (w 0x5fe013850082f3 0xdda0c6c37300c5 0x12e41be419d8972 0x6861ba8062833f) (w 0x146a0d4c4c700c5 0x9c25b41ad804e 0x6de0138516835f 0x18a0dfc0270a31)))) (q (q (q (w 0x90403141c789d2 0x74611f8062839b 0x22a20eac0270599 0x9c48241db804e) (w 0x78e013894283bf 0x21120f2c0271289 0x9c49541e7804e 0x81625c898a83d3)) (q (w 0x155a10ac98f00c5 0x9c2934217804e 0x89e01386568443 0x2072114c027124d) (w 0x9c32c4235804e 0x8fe013846e8473 0x18a120c0271239 0x270c03142458d62))) (q (q (w 0x94e25c8392848f 0x1c3212bc4b9142d 0x9c403425b804e 0x9be25c839484bf) (w 0x290a13ac87700c5 0x12e452642778972 0xa1648d806284f7 0x2382148c9a300c5)) (q (w 0x9c49b4299804e 0xac6013893e8537 0x18a0a6c0270299 0x9c4e342b98b16) (w 0xb1e01387fc8583 0x1162166c02710c1 0x9c57c42cf804e 0xb560138ab885a3))))) (q (q (q (q (w 0x922176c02716d9 0x24d403142498972 0xbf6013880885e3 0x226215fc4b9057d) (w 0x12e409842ff804e 0x601380008263 0x24b2065c0cb00c5 0x12e40dc4307804e)) (q (w 0xc2e01384d88373 0x18a18ec02709b9 0x9c48343218aba 0xcee31380628667) (w 0x230a19fc0271529 0x29a40314341804e 0x3fe07f8062868b 0x283a1a8c02706c9))) (q (q (w 0x9c4d3435b804e 0xd7e013880086bb 0xf0a02cc05900c5 0x9c2cd43638972) (w 0xd9e25c899686cb 0x13ca019c03300c5 0x9c1494373804e 0xdd643480628527)) (q (w 0x25721bbc4b90a0d 0x9c28a437b804e 0xe0601385e886fb 0x18a1abc02706ad) (w 0x9c56a436b86d6 0xe4e0138b10870f 0x54a1cac02715e1 0xf8c03141538972)))) (q (q (q (w 0xe5e0138b0680c7 0xfa010c0270041 0x9c09b403f804e 0x4de57e8670804f) (w 0x5fa1d0c41f0469 0x9fc04d417f89a6 0x84e0a682128747 0xea611c84511545)) (q (w 0xefe3a4825f0e8d 0x28621e0c16d0101 0x2ce438e43c388f6 0x184a1e4c7490e8e) (w 0x10540ef43cb86a6 0x1d8459c871e87a7 0x10cc0d343e38ebe 0xf9c0ef8726834f))) (q (q (w 0xf4a1f2c3bd082a 0x1cac2ea8727077a 0x267439b43d38e46 0x10541f2873507a6) (w 0xf9620e81de87a7 0x1c9c1f5c6b5077a 0xef40ef43f187ce 0x240447b835a87ef)) (q (w 0x1c7c164810c8807 0x1c9c1f48403021b 0x1cd41e986b507d6 0x8441ef43d387e2) (w 0x19b412987310932 0xfec1fc833d109a 0x85c31287230e56 0x102c53f83eb0e4e))))))) (q (q (q (q (q (q (w 0x4ac1de82350bde 0x1fe438f421187a6 0x8d42f7840b0422 0x4ac1de87230e56) (w 0x8461f5872707a6 0x902129c3fb14fd 0x17bc20543df8232 0x4ac1de83eb846a)) (q (w 0x1c9a201c3d307e3 0x1cdc35a83bd03c2 0xf4c108840304a6 0x1ad421085b684a7) (w 0x94c39a82170c96 0x1cc2108c2110e6e 0x192c0bc81b7095a 0xef426982170c7e))) (q (q (w 0x4ac53f83ea84a7 0x94c39a83e707f6 0xf9c1f84253877a 0x4321e9c3e714fe) (w 0x1cd421b844902ce 0x844129873707a6 0x8441298737156a 0x55c0288822821b)) (q (w 0xc3c05f853f025a 0xfac06e80e103be 0xe9411a85f90aa6 0xef432e81de80a3) (w 0x1c9a070c10d0e4e 0xc2129c10d07ee 0x2b424284a5044a 0x6dc39884871016)))) (q (q (q (w 0x6d439086d50e52 0x240c213842302f2 0x94c15e873714a2 0x1c9c10883bd0e3e) (w 0x192c31f8735021a 0xc6113889b042e 0x16ec39884b5046d 0xf2c11b41b5842e)) (q (w 0x5e414384d50e62 0x1c8436a872902be 0xef431f85bb0e6a 0x6d40868727042e) (w 0xc6070871d0062 0x16b2070c14b0899 0x52e022843100da 0x1b448b80e10221))) (q (q (w 0x3661b080d881c3 0xd340398a7f0179 0xc6c1918b21065e 0x2b0c45c852306da) (w 0x1cac0b288370082 0x23dc05e40418e46 0x2662088c04114fe 0x1bfa0bcc1670c5e)) (q (w 0x1c7c164866d05fe 0x1c8c395811102f2 0x1c8c39585410082 0xe1c33641118302) (w 0x4440b3871f0082 0x201411c40418dfe 0x47e08f82d48223 0x13920c0c0770599))))) (q (q (q (q (w 0x153431b861504c2 0x6d613c827d0abe 0x9a4051824f0a8d 0xc8c1d941b784ca) (w 0x902016c08f005a 0x18f439342538192 0x4aa130c3bd021a 0xff434983e105a2)) (q (w 0x43439387230e56 0x1cdc15e82108593 0xef408687270c7a 0xfb450a869285a3) (w 0xb4438f80510256 0xb2442a85bb0e6a 0x1ca41de8227042e 0x1cac39187210daa))) (q (q (w 0x25b2028c10d0e4e 0xd5420b889b080e 0x12c40ef822706ba 0x29cc39787210e52) (w 0xb2627c83310dfe 0x1cbc53984b106b9 0xea2168c6ff064a 0x1cb424c872f14e6)) (q (w 0x19b403682d1068e 0x10e401883bd0592 0x14437f87370422 0x844159810d0e4e) (w 0x8fa018c2610e6e 0x226c113405189a6 0x6761c6819c821b 0x752108cacf0f51)))) (q (q (q (w 0x219c114423f8502 0x47c3614261918e 0x126c1d442c9857a 0xdd41218afa85a3) (w 0x3cc0dc4243832e 0x64411789da81e7 0x6e63da8195032e 0x1d1439582c90485)) (q (w 0xb260dc8011055a 0x13f441a8201036d 0x126c4ca88330346 0x1eb43d8807d028e) (w 0x77c1de84690f7a 0x4439586eb08ba 0x6540c882c90dfa 0x18940dc8295032e))) (q (q (w 0x8842d482170c96 0x64416486fd0836 0x6de3da8197032a 0x90c44682770ded) (w 0x1bf40dc8011036e 0x65c0ca81910592 0x6061058180836f 0x9b421082ab0d85)) (q (w 0x87c1ba81b91376 0x6e4008872b04d6 0x38c09d866a8403 0x112c100843d0102) (w 0x60433e890102de 0xfc3a28a870346 0x126c110807d0b52 0x1bac22e82f705ea)))))) (q (q (q (q (q (w 0x1ed4008872b0ee6 0x144c0db879f0372 0x1ec40cb81950322 0xab40088242807f) (w 0x1d1409782d50372 0x1cac01f87c1055a 0x16201fc1b90022 0x1fc1a6413b833e)) (q (w 0x32405c834c8323 0x65603b80bc8173 0x104a0cbc0110ce2 0x5340cb41b7825e) (w 0x65e008807d09c2 0x65a0dbc1b70fed 0x14bc10641978192 0x1d643d287a10d3e))) (q (q (w 0x422281eb0f52 0x8141bb8363071a 0x13b20dcc65b0022 0x1d643d2869f051e) (w 0x80600880010f52 0x143428781a900c9 0x80429183a080cb 0x1640c682f900ca)) (q (w 0x1f432d82e30372 0x2d4064832d007e 0x65c05c80ef075a 0xb8c1d6865b164e) (w 0x11144ff4065816a 0xe741138855074e 0xd8406480f70056 0x19405a89df113e)))) (q (q (q (w 0xa1418389d88173 0x61c0c181890316 0x67c1c780b901d6 0x2d417180c906f2) (w 0x25c40940b980ca 0x53a075c07d012f 0x3ac0ae806907be 0xe4409d80ef8742)) (q (w 0x1fc406489df06f2 0x19605a80650172 0x96205cc15d0edd 0x2d401a837905de) (w 0x44a032c0650762 0xd9c32a81d70326 0xc179843481ef 0x19407c802f006a))) (q (q (w 0x19fa01ac0b506f2 0x6dc38e4113832a 0x204c05c871a8277 0xc07780f48307) (w 0xe341c880b50192 0xd41d683b1040a 0x8ac26240ef80ca 0xb9436d8451044e)) (q (w 0xcbc1d586d70c0e 0xbcc05a836101de 0xd41d683b1040a 0x4641b340ef80ca) (w 0x46407b41878482 0x19405a80c90482 0x17c0c340f781de 0x3dc05e8073069a))))) (q (q (q (q (w 0x19405a80c901de 0xe2a077c0350762 0x1dc03d86730c46 0xa54024807d11ee) (w 0x88412080bd0b52 0x32409a80b90093 0x2d4032800301ea 0x7ac16140b981de)) (q (w 0x17415240f78352 0x23c048816901ee 0x17c02b82f9008a 0xb8c03f8191065a) (w 0x2e4022c049007e 0xec4077818d0192 0x19400180f5006a 0x6340224057816a))) (q (q (w 0xaac1bd84de808b 0x41c0228b2100bb 0xec40648057020a 0xc07a803501de) (w 0xffa022c0b500ca 0x644034815d01a2 0x17402bc03f00fe 0xcb40c8804880bf)) (q (w 0x324022805f0876 0xd41d880ef031a 0x2d4032800301ea 0x101402b80ea808b) (w 0x41c59040578482 0x1f40c18813020a 0x9042a98119080a 0x11402b80c9046a)))) (q (q (q (w 0x3d401a83b10192 0x11605a80650006 0x2f202bc0c901d5 0x9a200ac0150436) (w 0x19cc331826b0a12 0x13447b80770346 0x88412080bd0b52 0x5c076807d0226)) (q (w 0x32402b8295002a 0x3bc0228065016a 0x19742064015806a 0x167202bc7270276) (w 0x87414b824d0e76 0x68c408826b04d2 0x16a408c804d00ae 0x90405e85f90b2e))) (q (q (w 0x5c1b082350442 0xb4c2868212802f 0x7f4152821f0352 0x464209815480af) (w 0x5c0db874700ae 0xd0c4c8809103fa 0x16c192832f00fa 0xa401780ed12e2)) (q (w 0xeb403283610192 0xd40778015008a 0x46419d86da802b 0x32400a8241060e) (w 0x3bc1718045016a 0xd34321832e802b 0x3d449e8082802f 0x19405a8017005e)))))))) (q (q (q (q (q (q (w 0x5401a83b1075a 0x4940248026802f 0x11140b58161071a 0x3d403e80c90896) (w 0x2d403280170006 0x5601a83ad002a 0x57415581d300c1 0x27ac02e813500d2)) (q (w 0x251c181811b021e 0x1b4200bc60d0642 0x9e31188a506b2 0xd2400b40298582) (w 0x5e00a83b30696 0x4d41b381c50051 0xa603e84e1002e 0xb9430381a304bd))) (q (q (w 0xf6c539402f8dae 0xa401383bf03ea 0x89c2a780c909c2 0x5c01782210b2e) (w 0x251c03e83b305f6 0xad40064029802a 0x10c564803f16d2 0x27ac0ae8b210126)) (q (w 0x5c017834b00d2 0x251c03e83b305f6 0xa60148017802a 0xa4017c2ab012d) (w 0x44064807d002e 0x3e401f800f02f2 0x1f200bc0110006 0xfb41968191005e)))) (q (q (q (w 0x3c0648017075e 0x4400180f501f2 0xfc3854003807e 0xa601f82f8802f) (w 0xfb2017c03f1099 0xfc48b4035807e 0x3601f800c8087 0x1982022c03f07c1)) (q (w 0xfc4694049807e 0x16e01f8ac080af 0x20da02ec03f1585 0xfc09c405f807e) (w 0x19601f88ca80c3 0x10c2041c03f1475 0xfc2a04091807e 0x2e601f81c0812f))) (q (q (w 0x2992068c03f0679 0xfc0a540eb807e 0x38601f80e081df 0x40a01fc03f09e1) (w 0x3d619b8101061a 0x244a07bc2630681 0x11da07cc2db05b2 0xb7416b81a30222)) (q (w 0x3e2082c7050eee 0x130a07cc2350bf2 0x3e439d4107821a 0x41402c872081f3) (w 0xb7408340f981f2 0x209207cc0f905b6 0x3e4113821f0c22 0x440a6875281f3))))) (q (q (q (q (w 0x1c12083c1050e42 0x184423b810703e2 0xb7416b8227017a 0x1ddc07c80c90eee) (w 0x41439082dd05ae 0x1a7c069824081f3 0x5543f481d4820b 0x2a44026836e820f)) (q (w 0x16a44aa820f04d6 0x255a086c0f90b06 0x44e07c8419082e 0x4d610b85bb08d5) (w 0x7c40864139858a 0x2f4110834100f6 0x38c1f5413b81c6 0xae4598414b8f2e))) (q (q (w 0x5e604d876282d7 0xb3c2a981ef0fc5 0x1b243a58235019e 0x6c402787e28307) (w 0x33c2a9822503b2 0x90415882cf02f2 0x1d2c3d986f3046a 0x1e5a027c0f90d92)) (q (w 0x272c02740ab8156 0x33e22887cc809f 0x1f5a070c0ef01c1 0xfe4048417980ba) (w 0x1d8a048c4490896 0x1d2a0c3c2ab0746 0xeda0c3c18706a2 0x1e5c07481a107d2)))) (q (q (q (w 0x61c04886a88313 0x3bc04941878026 0x41a04ac0b9012a 0x1f5c3cb828f01aa) (w 0x4c224805b0106 0x16419480110ec6 0x1aa422581870e62 0x2e400980908173)) (q (w 0xca412982708123 0x1aa205cc05903a2 0x1cc40b387630746 0x2440b080b901df) (w 0x1d2c19483648123 0xf340b281788173 0x1aa41c383eb0d06 0x1d8c00980c901ce))) (q (q (w 0x41e048807d0022 0x38405d819d029d 0x1f5c24086a9018a 0x17bc341816500ba) (w 0xda40838235070e 0x443b18013073e 0x2e4099823b00fa 0x474138405d8122)) (q (w 0x2e411d805d0f2e 0xe1c03e405d8016 0xef41f4814a8173 0x112c048805d0e62) (w 0x20c22440bb82c2 0x1f5a041c0130896 0x10dc3ec805100b6 0x1aa402e87310026)))))) (q (q (q (q (q (w 0x20c3cb83690176 0x2ec07784490122 0x274c120405180ba 0xd6a02ec05100b7) (w 0x144364807d15e6 0x1e5c1f48083927a 0x17602e80e30102 0x66404c8011009d)) (q (w 0x13e028805d0e62 0x9ec3548aa70fad 0x10442fa80d509a2 0x1084027879706d2) (w 0x1d8c4e986c90fb2 0x14402e87310022 0x8dc04381428123 0x15dc35480d10d06))) (q (q (w 0xc7c2fd80d50b86 0x1d8c364887b0822 0x1a0a043c3690022 0x35435480d10172) (w 0x1cc400887630026 0x102a05cc09100ba 0x5542be88551292 0x4c04384150172)) (q (w 0x14402e873113a6 0x14d43eb405d8122 0x13c3cb408787ce 0xa4c03e404f80ba) (w 0x1763b1805113a6 0x172048c04b0fb1 0x2e6563868313f2 0x10c19881a70121)))) (q (q (q (w 0x10e1cf86c907f6 0x4c068805d0d05 0x85c17381dc80bb 0x1f5c02e87d90096) (w 0x62436487b30de6 0x3e4028804f0ec6 0xcc44e7843c80bb 0x10c36487d90096)) (q (w 0x1d8c021805d0572 0x14402780b90312 0x1cc56f40438026 0xfe402b835f03d2) (w 0x1cc40718083077a 0x274c0c480430022 0x10e05c804f00a2 0x12e39880810481))) (q (q (w 0x60c03e40578022 0x274c02180570066 0x10c0258051009e 0x9c2021c05113a6) (w 0xa72025c0e703a2 0x18241c185550462 0x106c0a2817103ce 0xcc3a580850fb2)) (q (w 0x74412e809909f2 0xef40d080430f4a 0xb2c3ec4033848e 0xcc3eb88ff0196) (w 0x1d8c0e881a101e2 0x12c02187a50022 0x57c18881128067 0x1f5c147829910b2))))) (q (q (w 0x49c2be86410f66 0x23ec2bc85ff028a 0xbc4139404f8f2e 0x96c0278085016a) (w 0x16ec2ff81450fb2 0x1e5c05488fb0af2 0x1d8c02586a90066 0x10c3d2801103a2)) (w 0x67 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136351723864161),(1,869281049879920779),(3,117660295028871),(6,98967590600843),(8,1581239),(10,1728663),(11,1013428676837523613),(16,1382802750310584181911351040286974821047517218),(18,7261360160768999016161786257309768),(19,1008906381753180199),(20,116561924391106),(21,16711606407),(22,532377692914555063382530179212),(23,1139534415615557826),(24,119309226369078),(25,824239553564770330),(26,977399330331181209),(27,963870935370252352),(28,9150287690829002579996),(29,13208508324554551681062),(30,8302003213204605640728),(31,1121520015294079133),(32,123707273224246),(33,15100698736),(34,1121515618656944322),(36,98968060395688),(44,12550856818),(45,10469900310),(47,1013416579323601041),(48,842272097908883612),(49,968391028141899890),(50,98967590625448),(51,16643866729),(55,252231818252886038),(56,1121520015226773657),(58,12396716462477357998091),(62,46),(64,123705259122711),(66,1139547609016713330),(67,8302012232493454336025),(68,139100771647600),(69,9298276030114096889970),(70,136901748514982),(74,68009235410685752694153358),(75,123708078530713),(77,532536),(78,16617236399593237087901235419493253126),(83,1013429227599626264),(85,117655260815386),(86,563016481593237611),(88,1013409981917487127),(91,14161502355),(94,180238),(95,14315123814493904764994),(96,563016481593114711),(99,869297542688546844),(103,63229435633763),(104,1139534413803233425),(108,134155586125907),(114,134154512908402),(117,1121520015293784209),(121,118209782014067),(122,3122240456195116081670165679162816794684637190),(123,292764215570391063),(124,67),(126,1013429227600052344),(127,1139547610090717298),(130,1008889885857603610),(132,175929444278319),(133,105561438289947),(134,1072090531616993042837090254854),(135,7158178972145177116786),(136,359),(137,307044495029306098179413442612),(138,106394622720033416733753431),(139,8264961079325340917807),(141,124258908258418),(143,63225878470685),(146,116562393710707),(147,193520556802136),(149,14362787926),(152,864754355071877158),(154,1116998272918495279),(155,9150449851753615007760),(156,136351656189999),(157,34457595885251622315941935),(159,3408064),(160,139104933027954),(162,193522435891288),(163,563013732679901276),(164,1693419988130136120),(166,532528),(169,203424013377637),(173,138548129570904),(175,1693419987324829752),(181,9187451388906145849437),(189,1134986279256989793),(190,10552501486045707305024),(191,13872514559911175979064),(192,508963386433069073),(194,14905419600110310195234),(204,118210050842771),(208,118211661160562),(213,11275657350),(214,208915598770268),(215,1657386792527921200),(218,276899572657911084732245871725231149004965029429477410),(223,208915598835804),(225,10469818395),(227,136905641074802),(230,102816350888050),(234,21475369016),(237,13872496542212319518776),(238,8356662278288005276187728172826653),(239,6510313560),(240,68725987016733),(241,30790016974870),(242,544983387359035417),(243,436899747296067610),(263,157236001693710),(264,1135043460572577885),(266,1139534964968824946),(267,413),(268,118207567044691),(272,432),(275,420),(276,416),(279,925761),(281,11289920815357093109778),(282,428),(283,21475369008),(284,424),(286,544997684231733304),(287,175929981149239),(288,213014),(290,1099002568255373426),(292,13651725657998325841970),(296,14942159963120948363279),(298,123155772080155),(299,136903627710579),(303,517972787932479526),(304,68727060914268),(311,1135044007375986803),(314,1139547610090455154),(324,136903627563161),(325,14315231909132372639788),(328,102816619479154),(333,68727262249052),(336,114857251031295008038592619),(348,139104932790386),(351,123709488177267),(352,26391433527334),(355,53332219764758),(358,463901001410535438),(360,4612203994514123972650),(372,14794739153262386675778),(374,2515318406800869481699318296150082),(382,66527433523256),(384,1468220762355195910),(387,483350),(388,9297843626821280489496),(389,35737819103257),(398,463901001343385614),(403,13557612559),(404,12483166235),(405,11142342363015744405542),(409,6174687258),(415,29058670640),(418,9335174021863425343602),(427,9150593966942228054066),(429,237582),(430,58830449360938),(435,6899902032168378056819),(437,1017931725836279922),(440,282280555275775397087943393298),(441,63779392602162),(446,14020088509751939129436),(448,544999332492271641),(450,15053083657681976754216),(451,4362461201),(457,58827831894042),(458,63779392643122),(459,238048629874705),(460,1116998272918880313),(461,190229672599581),(462,1753174),(468,517973337956999210),(474,118761685803158),(479,837732757307605030),(480,1013416029835419671),(481,108203325485551235583762470),(482,79171682705455),(484,108205723864023092169228335),(494,2434136767347830231678982132613144),(497,108205945224951976683896879),(498,6510280733),(501,63227824889878),(505,252231819058159630),(512,1103450635766685788),(514,12483526683),(516,13208990271843865518118),(520,50583038017558),(535,14497112150),(551,1612413468081176614),(555,194621209395299),(576,1540297598853333017),(580,886401642377635721902182293551),(592,157233853997081),(593,190221686292539),(600,100063276458038),(608,3506368),(621,13651153627726985224245),(625,13724936101522781667380),(630,62126769504303),(663,138553498378336),(671,14351864145614343323654),(673,14499438098204019736582),(675,2312442300355490579888528234397714),(676,1008923974476578905),(677,15089733908562725388294),(678,15089887040847405711394),(679,3449143),(681,3514655),(694,3514649),(695,3547417),(700,3383583),(704,136905573982361),(705,3547423),(708,3187043),(715,3547439),(716,3186995),(718,282270278373146871828672757766),(724,3547447),(737,3547457),(740,14647165200672710262850),(743,14942313105852063088706),(744,15052993570294320398402),(749,80273610948720),(753,98967590600816),(754,1950089428668301334),(755,563016481593106461),(757,123709487841433),(759,3514711),(762,563013730599182365),(764,3514715),(766,106114483224721),(770,3514721),(771,80273610948714),(773,10552654602935479763064),(774,227),(776,3449191),(779,3416427),(785,819734300173066256),(788,136904298406033),(790,3416435),(798,8389402712),(800,3449209),(810,102816283836554),(861,7895909108658951888924),(872,100063074705447),(873,1441220608355999797),(879,864771402066083904),(880,14020966716625669070901),(888,13288718411),(890,157236001693725),(893,190223900885021),(894,1135006073687965820),(899,1823994135250690054),(903,122105197422654854925770786),(1014,13208413754460270542886),(1015,1117015863091576921),(1018,1117015863091658841),(1026,3481959),(1029,544999334170386520),(1032,11142297321521979711530),(1037,85769423954013),(1043,19193618446),(1047,11437526296992653131814),(1052,157233853964302),(1053,157233317126161),(1054,136904768675993),(1057,66524816007216),(1059,3416379),(1063,3481903),(1069,252231819058167830),(1074,9150593984536427307062),(1075,3416445),(1077,14315123807345938333762),(1084,3416411),(1098,138553498763357),(1099,10552672603039532548143),(1101,3449203),(1103,119311374639250),(1107,2170465435547780508135207559380998),(1109,13872496542762679066649),(1110,1116998267818156087),(1112,13651153631026661179442),(1118,13208332681418425950255),(1120,1414193508872806426),(1123,1711436585461702748),(1126,118761685852310),(1127,123709488177302),(1133,118211594076295),(1137,105560834596928),(1146,819734300642893839),(1147,100065222246415),(1156,68725986967626),(1159,1121520016703504534),(1162,13356005721448725102666),(1164,157234122432534),(1169,106114214789265),(1177,819735406262214710),(1180,157236001480729),(1187,118761685926023),(1190,136905574064343),(1194,157236001693722),(1196,13208413754460270772294),(1204,19194372110),(1207,136905573965977),(1209,15975704609030874193934),(1230,68727597850716),(1231,118761684885527),(1242,487304290122605574901487157182466651111458),(1246,32040223946946570214768650),(1247,30226318708690562383929350),(1257,10469900315),(1260,837768498281513018),(1269,7969961829223346929810),(1270,16712106151),(1273,111225640025577860217970735),(1289,106114214731921),(1292,13208386729564038815782),(1298,1135043453861634153),(1329,11437499272096421175318),(1338,66526963793945),(1340,1008905284121591904),(1343,117659959230487),(1344,684577383084515351),(1358,157233317101585),(1362,14351864157160289263626),(1363,136905574064281),(1369,12282282007),(1370,139103321694361),(1382,1135012665723912256),(1387,68727597703255),(1395,1558314198265159709),(1401,79172353777679),(1402,1360113478899384337),(1403,166029410197518),(1410,123314123386407213708361757),(1422,229254349037594),(1428,544997681681326127),(1429,7583834159),(1430,6235720156976914792593),(1432,138545579434077),(1436,108203104088588605979025455),(1440,102262097961003),(1448,9298275989428407902297),(1450,157233317068817),(1456,106114214764689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x12e01980ab0e61 0x51412783150225 0x17fc0a4815f024e 0x216c2be85790c82) (w 0xa743a5404f82aa 0x1344072821f021e 0x15f442386410292 0x2c00980050af6)) (q (w 0x163eb804b0342 0x172455285e100e9 0x14607c8417017e 0x1bcc028831505f9) (w 0x140ab83310f66 0x3241db8013006a 0x13c06986a90342 0x1ecc02187a50fae))) (q (q (w 0x1602580330e62 0x14602181df0f49 0x143ec82bd0731 0x1e94028881b0836) (w 0xeda002c0330086 0xef43fa805181d2 0x12c0d08043000a 0x15ec58e8370800b)) (q (w 0xf5c20d81550822 0x21435487d907a2 0xedc06480b301d2 0x1e943d98099077a) (w 0x12c0d0839f0086 0xc2c3b14057800a 0x17fc0a287d9057a 0x55416385790d92)))) (q (q (q (w 0xfbc028405d81a6 0x1402b805d0d52 0xcc398804b0342 0x229a002c0430f4a) (w 0x3e40ee403381f2 0x12e07c854a8087 0x173a02bc0f905d1 0x3e4435405d81f2)) (q (w 0x20e07c85d080eb 0x150a042c0f90a7d 0x3e4383409181f2 0x2a607c82508133) (w 0x2c12055c0f91549 0x3e42ce40b581f2 0x2ee07c82ec8173 0xf7204ec0f90139))) (q (q (w 0x3e401040bf81f2 0x31607c80f48043 0xfbc1fa860d0689 0xa44398827f0d52) (w 0x170c0ea850b0376 0x14343b181270c12 0xacc04482ad1036 0x22631e87d90282)) (q (w 0x1f436885e50441 0xaac4e940cb8e62 0x16a002c5db000a 0x324002800b0006) (w 0x3ec01e85ea800b 0x274c40d8332807b 0x16c10c81de80b7 0xf43d282ab1036))))) (q (q (q (q (w 0xaac3644005800a 0x1435480d58942 0x4411a85530e62 0xd84155805a800b) (w 0x3b401e87a511b6 0x154c06a4005800a 0x1cc400286a9046a 0x21c35440058022)) (q (w 0xf6002876307d2 0x13443ec85f50d91 0x4e44a682b9002e 0x1e04467805900fa) (w 0xedc1b080050ec6 0x123c0d64017807a 0xae43ec841b1212 0x1b4423b87cd0272))) (q (q (w 0x89c03e88670c22 0x1d8c02c87c50452 0xd8417d80050f4a 0xf600b83b9076e) (w 0x1643b1813900f9 0x1e9401e83bd0112 0x113a00bc005002e 0x87c1d9811b05f6)) (q (w 0x1844354826b07de 0x89c13f83990a9e 0x1f1403e80cb0da2 0x5406480050ec6) (w 0x1602c8731002e 0x1f2001c00b0005 0x21403a400b822e 0x5e13381db045a)))) (q (q (q (w 0x36201ec1111431 0x106404e405b89a2 0x40409383170032 0x169c2b686050206) (w 0xfcc133885b009a 0x4b4062408781a6 0x55441c81270032 0x15b42a986050206)) (q (w 0x12ec0f3401981a6 0x15c119812d0832 0x15842b28599010a 0x6c04f83890186) (w 0x93c08181010632 0xc5400b80b88037 0x49c096801f0832 0x15e430481551072))) (q (q (w 0x93c00d85690ade 0x169c455815f04d2 0x34c04380190c8a 0x841d4401787b2) (w 0x6e09787388033 0xe200fc2830479 0x8627c899d0842 0xbac1cf80fd085d)) (q (w 0x22604885d280af 0xe636780390d91 0x23c04981bd008d 0x23e00a83b2808f) (w 0x11a041c54d0105 0xaac3a4402d805a 0xdfc37d84a30d8e 0xc4c19c85f9017e)))))) (q (q (q (q (q (w 0x1ebc31e82350536 0xae43e9816b01f6 0x13441f784f9073e 0x267c19940918b02) (w 0x10ac0df409d8482 0x85c32584d10fa6 0x160415586c7055a 0x181c00186c6813f)) (q (w 0x251c06480e91232 0x8ac1b98361076e 0x8d42a9809f0e92 0xfbc2c084d10122) (w 0x181a048c0110e5e 0xedc4a380e90006 0x22c415e87d28007 0x8a4316800306c2))) (q (q (w 0x4439787490456 0x1cbc3a4811f0d8e 0xe04887d10022 0xab43e9409f8556) (w 0xc04887d10bce 0x1b1a001c09f0d8e 0xab43a482bd023e 0x1f3440584d30fa6)) (q (w 0x1f44008872f0f86 0xe00183bd0122 0x17204fcb3103bd 0x27c1a783d5079e) (w 0x11cc22b82ad0c1e 0x1ebc0d182270c22 0xc3e880110e5e 0x24403387c30f9a)))) (q (q (q (w 0x162422b8024817f 0xd3c1ea83cf00ea 0x1f441cf87af013e 0x89c30880670f9a) (w 0x2fc03e40258f86 0xef4220809c813f 0x4bc01285130176 0x1f0c3e6809f0e92)) (q (w 0xc04887d10f5e 0xb1c15586c68007 0x1cbc001879501c6 0xc1c3a440258022) (w 0x15ec43381be8123 0xaac26886c70dea 0xef41e387d10a1a 0xab401287d31662))) (q (q (w 0x4439780030f2a 0xc3ca80e30122 0x1b1a001c0110e5e 0x10241d94025857a) (w 0x4b44de4015802a 0xedc1b083331212 0x15241eb834f002a 0x18f420d83bd07a2)) (q (w 0xc353843f0f5e 0x1f43e181a30f9a 0x4411386110e5e 0x1cbc2508024802b) (w 0x1f4c00882350aa6 0x5600186a7002a 0x21c097822b009d 0x1ebc37780d3002e))))) (q (q (q (q (w 0xf64008872f0506 0xc35380150fa2 0x48c0e5829e802f 0x211c02582ad0e92) (w 0x8a418a80b50fa6 0x1bbc17e81df03c2 0xf64141807d0f5e 0x35c00b80150fa2)) (q (w 0x1a9c008872f019a 0x93c0f140258006 0xc5402e863909c6 0x941ec828305fa) (w 0xc35380150fa2 0x10943d780110e5e 0xe0400b842b0852 0x1a9c00a87d107b2))) (q (q (w 0x77c008872f0006 0x1a9c00a87d107b2 0x29d43e8404f8006 0x17600186a7002a) (w 0x211c080813d1181 0x298c2d385a30ada 0x21c1568748810f 0x13c02e842b0fa6)) (q (w 0xa0c1ec8017004a 0xc35380150fa2 0x902001c0110e5e 0x1541ae40178252) (w 0x48435d402580a6 0x5600a87a2809f 0x14e0208ae70d69 0x1cd202ac0410d69)))) (q (q (q (w 0x17639687290176 0x1bca017c02f0889 0xe72043c1750656 0xef404e409187d2) (w 0x53204fc41b0c7a 0x16ec36980a90e1e 0x233401440a9842e 0x13bc01440b5806a)) (q (w 0x30e1e0844a817f 0x202062c1c712dd 0x2762061c0c307d2 0xc3d140cd9426) (w 0xc09783928007 0x27c3e540d580fa 0x36c044830081af 0x62044c0e301be))) (q (q (w 0x88c01940d985a2 0x2f4135807b045a 0x1a52070c2270a9e 0x38c069839d107a) (w 0x11fc3a780d901c2 0xf241df83c308f2 0x18443a486d90e86 0x4438e81a3044e)) (q (w 0x22423a40d98e8e 0x4b41668353096a 0x18443a086d902a2 0x1c743a381a3044e) (w 0x332072c0d50022 0x27c3a882b70576 0x34c1ce869501ca 0x604337874101c6))))))) (q (q (q (q (q (q (w 0x1f4008871d0e8e 0x2e2066c0d50e96 0x1ec03c80b9849a 0x90405e826b04d2) (w 0x1f40d180d9019a 0x89c2a7871d0e8e 0x33606a874b0022 0x1ec13580b904d1)) (q (w 0x1fb2026c04d0346 0x23c05a40b98112 0xa60148305006a 0x16a40aa804d02b1) (w 0x17ac1ce40358b06 0x33407180810782 0x23e008871d009b 0x1d3a026c04d0481))) (q (q (w 0x1d1c3a58695003e 0x112c04083bd060e 0x1040b3803f012e 0x24200fc0cd0022) (w 0x1cba040c08101c6 0x23c03e80810726 0x334008844b0482 0x13447b4091880a)) (q (w 0x9042a9808f104e 0x1362028011046a 0x132047c01f0121 0x7c04780cd02de) (w 0x2041da839c803f 0x154c12089550192 0x1c8c39e812f046a 0x7e00880cd003e)))) (q (q (q (w 0xa2026c0bf0a19 0x114026406380c6 0x344338404584ae 0x20610481ae809b) (w 0x2042047c0cf0f89 0x26d2048c1c903fe 0x106c0d640b584fa 0xf9c12b802e817f)) (q (w 0x1c7a017c4f900ae 0x8bc3a540579656 0x1d8400d8392819b 0x6e03e801f0e72) (w 0x8bc5a08329053d 0x1f400f813f108e 0xae200dc01b019a 0xfec15c401f913e))) (q (q (w 0x7e00f80fe819b 0x6a067c2950035 0xb443ef40d5855a 0x22b40bf40d98f92) (w 0x1cbc3e887d300ce 0x1f5a033c2170c7e 0x14bc1d440d981b2 0x6a072c7a30f42)) (q (w 0xabc00d40e7854e 0x3b6159801a81d3 0x6a077c2a50035 0x73400d40f18552) (w 0x3e6151801a81eb 0x6a05bc0b70035 0x31c00d40fb8556 0x3f60cc801a818f))))) (q (q (q (q (w 0x6a07fc6550035 0x16400d406180c2 0x236046801a80b3 0x151a080c3670035) (w 0xdac00d4103819e 0x1e003801a820f 0x4ea086c0cf0219 0x1400d410f819e)) (q (w 0x6e0678034800b 0x28c05284b10985 0xb4439b403581b6 0x25541ce40a38e5a) (w 0x1cba052c731000a 0xf92067c731118e 0x152088c6b510ca 0x4ac0ab820f0242))) (q (q (w 0x29202ac2350aa6 0xa0c0f140a593a6 0x28c39841138186 0xb4433f40a38e5e) (w 0x46e34181178d02 0x1cbc39b80ad0e61 0xdf436340ad8e6a 0x90208ec9d30d9e)) (q (w 0x8d42a98157003a 0x47e1e3815a803b 0x48e1de81210139 0x182c35480210d5d) (w 0x284c08d8896824f 0x4842508a9d024e 0x3fc0788039001a 0x8d42a980a301f6)))) (q (q (q (w 0x3540e2807d01f2 0x9040278254801b 0x248c53f816f07d6 0xe60958b611426) (w 0xc40ef82550209 0x134408e4031877a 0x192c04e850d0242 0x1bd435d404f842e)) (q (w 0x77c1de804f0256 0x5a40b180e5112a 0x8d42a980a302de 0xf141688688809f) (w 0x7ec1608af300ee 0x8e44278015004e 0x17f44918064813b 0x1f2027c1c5009e))) (q (q (w 0x1dc08b4065813a 0xf140fb409d95e6 0xfc44b809d063a 0x28c006804f00ca) (w 0x8d42a980d5038a 0x3603e8239109e 0xd5c4638b5103bd 0x13e10b864b0006)) (q (w 0x13a032c1691659 0x44c053404f912a 0x154c30583b7009e 0x794184404f846a) (w 0x182c027812b072a 0x3ec11a855300ca 0x2bc05b80f10092 0x92405681010166)))))) (q (q (q (q (q (w 0x3406a80ef043e 0xa027c2271136 0x60434340a78542 0x289459c40e58f92) (w 0x8407cc7cb0fa6 0x2b4124804f01ca 0x35407d80ef043e 0x226c11c8805001a)) (q (w 0x1cda010c07d044e 0xc41db404f81f2 0x1940b788950072 0x272018c0b71246) (w 0x14c02a826b03e6 0x1c44878a7f0256 0x89c2a782350bf2 0x2bcc1ad86c88073))) (q (q (w 0xc444b8039014e 0x2dc10f80af0166 0x3c408080ef0092 0x8d42a980d501f6) (w 0x3401082170c96 0x2a040f1400d80fa 0x86113854f04ca 0x1cdc3e581810d11)) (q (w 0xe609c87628063 0x13c59482d10ebd 0x19c06c80a30072 0x1d82024c239100a) (w 0x1d7c3b3871f0912 0xe411c8805026a 0xee2029c00d00fa 0x38c34b812b07de)))) (q (q (q (w 0x6407080c901a6 0xf8c098847f05f6 0x1b743ad81a30ec2 0x14c006875f0e3e) (w 0x1f411c88050a26 0x26a032c07d1656 0x213c4028091036a 0x1f3409f82390c5a)) (q (w 0x1cc43e28763011e 0x144c03286f30f66 0x14c27c800d00fa 0x1c604480e080cb) (w 0x97c23e847f039e 0x1d841f181a305a2 0x1d7c36e875b0ed2 0x2765958239100a))) (q (q (w 0x9e413240a780ae 0x2d404d40ad8446 0x2be04787cd0122 0x213c402854f015a) (w 0x1b443b18239044e 0x1bcc3d987310f8a 0x3403e8065014e 0xa2a006c05309f2)) (q (w 0xd740d28335010a 0x8e442781fb0752 0x6cc025838480a7 0xf40fc80230622) (w 0x39c02b403d84be 0xf0c356404b8e62 0x196188808880af 0x73c0bb847f00e1))))) (q (q (q (q (w 0x201459c831108c2 0xe40d1825f0472 0x1d8a01cc0670092 0x27437987b3015e) (w 0x68c074803909f2 0x8e4402884f0496 0x1f14595875e8073 0xe607380390093)) (q (w 0x7cc17d86f106b9 0x8e440283c312b2 0xe4025406780e6 0x1d7a006c00d00fa) (w 0x1e8201cc7c50212 0x1a940b480d70bd6 0x9040698a9d0cfe 0x8d42a989550256))) (q (q (w 0x222025c11900fa 0x1c659c825f08fa 0x2160d186810cce 0x23c45e806508e5) (w 0x68c11c88050de6 0xee41f7868c80cb 0x97c23e82fb0112 0x32406180031672)) (q (w 0x1a9a044c1a301a6 0x5a42f5405780ae 0x118423f8032814f 0x2ce41e180d909b6) (w 0x15c053800308a2 0x1940428089009e 0x2a7400e8239100a 0x34c113889b006a)))) (q (q (q (w 0x4ac0ab80790482 0x46411a855312aa 0x1f4006804b0346 0xd6024807c803b) (w 0x7401a809d00c9 0x464120815700f2 0x1f411a8553001a 0x1f406a8038803b)) (q (w 0x6600c825e806b 0xe60bb80870db9 0x1d82024c1a300e1 0x19401c80491656) (w 0x55c03c803501aa 0x85c2dd81190482 0x184411085830b2e 0x3400e807d044e))) (q (q (w 0x1c7c5958730803b 0xd606a801d00fa 0x28c48a81f30075 0x185c11386110e62) (w 0x1cbc39684b10452 0x55c01a873700e6 0x4641108583003a 0x7e2006c07d001a)) (q (w 0x37c04c401d81ee 0x2b5c3b34035830a 0xa1c0ea403b8eb2 0x160c4b489728093) (w 0x14c0f6803c8097 0x2bdc0508451004a 0xca01ec2210b2e 0x87c01184bf09ae)))))))) (q (q (q (q (q (q (w 0x7140f680ef04be 0x940ff820300a6 0x55c19f81190142 0x8d42a98221017a) (w 0x8e22882271136 0x660f781f10031 0x154c008810b02ad 0x5ca012c513046a)) (q (w 0x494035802d01da 0x11407e82f30dbe 0x3401580110512 0x13444f6808c805b) (w 0xb43ab8369097a 0x1cc47182271136 0x1f401280770ce2 0x5f2016c00d0022))) (q (q (w 0xb401780d101d6 0x1f401280770ce2 0x3411a85530022 0x1f1401e87cc804b) (w 0x55c02581ff0412 0x154c11084f9017a 0x2043d9402d846a 0x532017c46108c6)) (q (w 0x1f143e680338032 0x94016802f1656 0x4403e85130072 0x85c31282210b2e) (w 0x37400b4025801a 0x6ac0c7826e802f 0x34012802b011a 0x1dc0268768804b)))) (q (q (q (w 0x25c35c835b0df6 0x1d641b484810d2e 0x4403e87670eae 0xae11a85f90bde) (w 0x66c0338ab30179 0x1d8c3b087670786 0x238c11386110022 0x1e92016c0110ebe)) (q (w 0x254023403d9656 0xb2022c16500d2 0xca023c07d1656 0x9c410f82490a26) (w 0x274c1ad82410192 0x176c03f80450d92 0x11c3e287cd0d06 0xbc1c3803d057e))) (q (q (w 0x85c31280fd005a 0x4401c82271136 0x8842cb800100fa 0xb4000802a805b) (w 0x8a000c00d004a 0x1f143e687d70032 0x170c28982371656 0x4411085970072)) (q (w 0x23c06087d88033 0x6411787d70f2e 0x226c01681530002 0x34012807d044e) (w 0x407980068003 0xec3b44001801a 0x360008058800f 0x34c00cc01b0441))))) (q (q (q (q (w 0x9627687308047 0x1a5c38f80230ebd 0x8e000805900fa 0x1cc4354827f0195) (w 0x12015ca7f045e 0x8c015802d845e 0x2fa011c00100b2 0xae24d82170c96)) (q (w 0x8a017c7690ec2 0x10ac0d6403381aa 0x1e8407d849b0d8a 0x34c00d87cb0f8a) (w 0x192c110800100fa 0x126c05f4039842e 0xe4357869f0d52 0x85c32580150066))) (q (q (w 0x6c0e140158046 0x4403e80b10482 0xfc00080230442 0x33a00ac023002a) (w 0x192c39b87270836 0xcc0088015042e 0xe6c4f540398046 0x1ad4000810707ce)) (q (w 0xee01180110082 0xec01ec9390255 0x154c01c80410d6a 0x1834114823510f2) (w 0x4400a87370d26 0x1e8200ac0330046 0xe63e587ef0c7a 0x4b400283d50171)))) (q (q (q (w 0x1ab434f809f0c7a 0x29fc069868d0d5e 0x184401c81a30036 0x403e82270442) (w 0x8c00880150066 0x400c807c8073 0x39c10f808a8033 0x1f24141860d0042)) (q (w 0xe405880190d4a 0x54019800100fa 0x18f2010c0230022 0x16c0a3403987b2) (w 0xf400284210df6 0x10435a860d0e5e 0x21e42a980390e4e 0x1cd439b8229046a))) (q (q (w 0xcc00a80210d26 0x5601180110002 0x19b2010c14702f5 0x38c00c4023872e) (w 0x1f2a019c71f0ebe 0x643e487a115ae 0x1bc332403981c6 0x14201dc623026e)) (q (w 0xf600080150342 0x3d400f83ef0571 0x7e00a800104ea 0xbe3ac802f0ec5) (w 0xbc016c0010059 0x1f1201fc60d003e 0x4ac071822f0032 0x183400f802f007e)))))) (q (q (q (q (q (w 0x7c0158736805f 0x1c9c397860d0e62 0x2b343ac401f805e 0xbe14087c88057) (w 0x26fa01fc019021e 0x2ec1a987ed079e 0x4ac03180050662 0x184406480e301be)) (q (w 0x1d7c0d182270032 0x43ad87590ece 0x144c00f807d002a 0x43c00d802e8083) (w 0x884016812b01c6 0x7c03e80010082 0xf3c24f80828037 0xa1c1a9805d13e6))) (q (q (w 0x940028331051a 0x5400082150052 0x1ca436a85130c1a 0x189439687350e5e) (w 0x442012c07d042e 0x1c7c393802501da 0x1d200dc01f0036 0x27c198812d0156)) (q (w 0xf5409580c900c6 0xac0038019079e 0x1d643b387690ebe 0x5400086dd0eb6) (w 0xd2003c01b003e 0x24404f86e104fa 0x1f7c108809b0032 0x1f2437c87a90fa2)))) (q (q (q (w 0x213c10b85bb0f76 0xe4095807d0472 0x4fc4338007047e 0x7c00d82170b76) (w 0x24c0368062800f 0xcfc05e81fd0192 0x1ad4094815d0152 0xf40218933013e)) (q (w 0x19b41de886507aa 0x1cd439b83870c7a 0x1b54394871f0e4e 0x6c10b8221000e) (w 0x7c00a800100fa 0x40664007801a 0x2ad400a401b802a 0x19c441d86b8803f))) (q (q (w 0x20bc1018102804b 0x210c024809101b6 0x188c333867b0d02 0x4343867f0076) (w 0x89c2a782170b76 0x154c0128239109e 0x2d52014c07d0982 0xa403b8207003a)) (q (w 0x154c0128239109e 0x94011807d0982 0x6c26082210aa6 0x7c00a80d100fa) (w 0x18a400a401b800e 0x13440df401d800e 0x111444b8415154e 0x541fd807d012e))))) (q (q (q (q (w 0x4fc26088670aa6 0x7600e801b000e 0xd8437d80970d71 0x4ac06483e9076e) (w 0x1d7c3b480330032 0xb400cc0150e3e 0x1c00d813f10f2 0x1f4071803e803f)) (q (w 0x5c05440238002 0x1b5439487350e6e 0x7c09580550046 0x7409f88790032) (w 0x3400d800700fa 0x77a006c0d5000f 0x5e33c86650246 0x284c2fe80e700c1))) (q (q (w 0x6600a800702d2 0x29e437e842b04c1 0x17f406380030bc6 0x5a4006892301ce) (w 0xc200dc015000e 0x1f400285810802 0x5400d800d0022 0x7600380010006)) (q (w 0x13442a980210149 0x4ac122800b046a 0x314001860d003a 0x1c00880150002) (w 0xe00688950036 0x165c105802715e9 0x40028221002e 0x1f400688950036)))) (q (q (q (w 0x452002c0070022 0x2c11a811f0c0a 0x225400180050256 0x6c00680070022) (w 0x62001c00701f6 0x16001801500be 0x1ec07186230219 0x4ac02a807711ea)) (q (w 0x142f5807d0442 0xc00a801102da 0x24000c001000e 0x1617180008007) (w 0x2003c2df0001 0x4c0004009801e 0x3617080008017 0x1db405e80c90775))) (q (q (w 0x160008007000a 0x83c59580370e45 0x176c11a8553073e 0x4004800b000a) (w 0x3400383270006 0xfa 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h16 h31 h40 h45 h55 h59 h61 h79 h92 h94 h95 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1186,Z2271,Z3759⟩,⟨(R u103 Z333 103),Z1401,Z2655,(R Z3913 u117 117)⟩,⟨(R Z588 u16 16),(R Z1768 u39 39),(R Z3093 u59 59),(R Z4018 u87 87)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2122 34),Z3465,(R Z4096 u120 120)⟩⟩,⟨⟨(R u1 Z101 1),Z1236,(R u45 Z2339 45),Z3817⟩,⟨(R u1 Z417 1),(R (R Z1473 u31 31) u61 61),Z2762,Z3932⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1839 98),(R u94 Z3222 94),Z4036⟩,⟨Z934,Z2172,Z3572,(R Z4135 u115 115)⟩⟩,⟨⟨Z175,Z1280,(R u40 Z2446 40),Z3860⟩,⟨(R Z483 u2 2),(R u94 Z1551 94),(R (R Z2935 u59 59) u61 61),Z3952⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z1937 98),Z3318,Z4056⟩,⟨(R u82 Z1012 82),Z2226,Z3618,Z4152⟩⟩,⟨⟨Z244,Z1344,(R u34 (R u18 Z2557 18) 34),Z3891⟩,⟨(R u15 Z530 15),(R u98 (R u65 Z1692 65) 98),Z2989,Z3992⟩,⟨Z816,Z2064,Z3412,(R Z4074 u117 117)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2252,Z3691,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1191,(R u45 Z2283 45),Z3764⟩,⟨(R u40 Z366 40),Z1410,Z2673,Z3917⟩,⟨Z598,(R u103 Z1790 103),(R (R Z3118 u123 123) u128 128),(R Z4023 u87 87)⟩,⟨(R u82 Z902 82),(R u34 Z2137 34),Z3495,Z4101⟩⟩,⟨⟨(R u65 Z116 65),Z1247,Z2344,Z3829⟩,⟨(R u1 Z426 1),(R u94 Z1528 94),(R (R Z2802 u117 117) u120 120),(R Z3936 u120 120)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u45 Z1872 45),(R u63 Z3265 63),Z4042⟩,⟨Z951,(R (R Z2195 u47 47) u59 59),Z3579,Z4139⟩⟩,⟨⟨Z194,Z1286,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3868⟩,⟨Z512,(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R Z2959 u123 123) u125 125),(R Z3957 u120 120)⟩,⟨(R u94 Z713 94),(R u119 (R u103 Z1996 103) 119),Z3325,(R Z4060 u117 117)⟩,⟨Z1027,Z2230,Z3633,(R Z4156 u115 115)⟩⟩,⟨⟨Z275,(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨Z542,(R u34 (R Z1729 u2 2) 34),Z2994,Z4000⟩,⟨Z820,(R u45 Z2076 45),Z3432,Z4078⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2256,Z3718,(R u94 (R u82 Z1119 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1202,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3787⟩,⟨(R Z402 u104 104),Z1414,(R (R Z2721 u55 55) u61 61),(R Z3922 u87 87)⟩,⟨Z613,(R u34 Z1802 34),(R (R Z3123 u92 92) u128 128),(R (R Z4028 u87 87) u115 115)⟩,⟨(R u82 Z909 82),(R u98 Z2152 98),Z3539,Z4117⟩⟩,⟨⟨(R u65 Z126 65),Z1259,Z2368,Z3839⟩,⟨(R u65 Z443 65),(R u94 Z1535 94),Z2874,Z3942⟩,⟨(R u45 Z637 45),Z1905,(R u63 Z3269 63),(R Z4046 u120 120)⟩,⟨(R u18 Z981 18),Z2211,Z3593,(R Z4144 u117 117)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1303 18),Z2499,Z3880⟩,⟨(R u15 Z517 15),(R (R Z1631 u16 16) u31 31),Z2965,(R Z3981 u87 87)⟩,⟨(R u15 Z735 15),(R u40 Z2027 40),Z3335,Z4064⟩,⟨Z1043,Z2236,Z3641,(R Z4160 u117 117)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3903⟩,⟨Z554,(R u98 Z1737 98),Z3004,(R Z4008 u117 117)⟩,⟨(R Z825 u79 79),Z2088,Z3451,Z4086⟩,⟨Z1135,Z2261,Z3724,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1231 u87 87) u120 120),(R u45 Z2331 45),Z3805⟩,⟨Z406,(R (R Z1468 u30 30) u31 31),Z2753,Z3926⟩,⟨Z618,(R u34 Z1815 34),(R (R Z3200 u30 30) u61 61),(R Z4032 u87 87)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2160 98),Z3553,Z4121⟩⟩,⟨⟨Z139,Z1267,Z2375,Z3848⟩,⟨(R u65 Z452 65),(R u94 Z1540 94),Z2912,Z3946⟩,⟨(R (R Z666 u79 79) u109 109),(R u40 (R u34 Z1917 34) 40),(R u63 Z3273 63),Z4050⟩,⟨(R u82 Z999 82),(R (R Z2221 u111 111) u123 123),Z3613,Z4148⟩⟩,⟨⟨(R u65 Z231 65),(R u94 (R u82 Z1331 82) 94),(R (R Z2537 u115 115) u117 117),Z3884⟩,⟨Z522,(R u34 (R u1 Z1666 1) 34),Z2971,Z3985⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u40 Z2031 40),Z3375,Z4070⟩,⟨(R u18 Z1077 18),Z2242,Z3665,(R Z4164 u120 120)⟩⟩,⟨⟨(R u15 Z314 15),Z1395,Z2647,Z3909⟩,⟨(R Z564 u79 79),(R u98 (R Z1745 u66 66) 98),Z3071,Z4013⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2112 u109 109),Z3460,(R Z4092 u115 115)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2267,Z3739,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1187,Z2273,Z3760⟩,⟨(R (R Z347 u79 79) u87 87),Z1404,Z2656,(R Z3914 u120 120)⟩,⟨(R Z590 u16 16),(R Z1769 u39 39),(R Z3094 u59 59),(R Z4019 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2125 34),Z3467,Z4098⟩⟩,⟨⟨(R u1 Z103 1),Z1239,Z2341,Z3823⟩,⟨(R u1 Z420 1),(R u94 Z1478 94),Z2767,Z3933⟩,⟨Z626,(R u98 Z1840 98),(R u94 Z3223 94),Z4037⟩,⟨Z935,Z2174,Z3574,(R Z4136 u117 117)⟩⟩,⟨⟨Z184,Z1282,(R (R Z2458 u16 16) u47 47),Z3861⟩,⟨(R Z484 u2 2),(R u94 Z1552 94),(R (R Z2938 u59 59) u61 61),Z3954⟩,⟨(R (R Z695 u16 16) u30 30),(R u98 Z1938 98),Z3319,Z4057⟩,⟨(R Z1021 u92 92),Z2227,Z3619,(R (R Z4153 u115 115) u117 117)⟩⟩,⟨⟨Z249,Z1349,(R u34 (R u18 Z2560 18) 34),Z3895⟩,⟨(R u15 Z531 15),(R u98 (R u65 Z1694 65) 98),Z2990,Z3995⟩,⟨Z817,(R u45 Z2065 45),Z3415,(R Z4075 u120 120)⟩,⟨(R u82 Z1108 82),Z2253,Z3694,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1192,(R u45 Z2285 45),Z3765⟩,⟨(R Z374 u16 16),Z1411,Z2693,Z3918⟩,⟨Z600,(R Z1796 u115 115),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4025 u87 87)⟩,⟨(R u82 Z903 82),(R u98 Z2145 98),Z3496,Z4102⟩⟩,⟨⟨(R u65 Z117 65),Z1248,Z2345,Z3830⟩,⟨Z429,(R u94 Z1529 94),Z2870,Z3937⟩,⟨(R u15 Z632 15),(R Z1875 u39 39),(R u63 Z3266 63),Z4043⟩,⟨(R (R Z966 u87 87) u115 115),Z2198,Z3585,Z4140⟩⟩,⟨⟨(R u1 Z195 1),Z1288,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3873⟩,⟨(R u15 Z513 15),(R (R Z1628 u30 30) u31 31),(R (R Z2960 u123 123) u125 125),Z3958⟩,⟨Z715,(R u119 (R u103 Z2003 103) 119),Z3327,(R Z4061 u120 120)⟩,⟨Z1037,Z2231,Z3635,(R Z4157 u115 115)⟩⟩,⟨⟨Z277,(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),(R Z3900 u87 87)⟩,⟨Z546,(R u98 Z1731 98),Z2995,Z4002⟩,⟨Z821,(R u45 Z2077 45),Z3434,Z4081⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2257,Z3719,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3789⟩,⟨(R Z403 u104 104),Z1415,(R (R Z2722 u55 55) u61 61),Z3923⟩,⟨(R Z615 u92 92),(R u40 (R u34 Z1810 34) 40),Z3177,(R (R Z4029 u87 87) u117 117)⟩,⟨(R u82 Z910 82),(R u98 Z2154 98),Z3540,(R Z4118 u115 115)⟩⟩,⟨⟨(R u65 Z128 65),Z1260,Z2369,Z3840⟩,⟨(R u65 Z446 65),(R u94 Z1536 94),(R u40 Z2875 40),(R Z3943 u87 87)⟩,⟨Z650,(R u40 (R u34 Z1906 34) 40),(R u63 Z3270 63),Z4047⟩,⟨(R u18 Z983 18),(R (R Z2217 u111 111) u123 123),Z3594,(R Z4145 u120 120)⟩⟩,⟨⟨(R u1 Z211 1),(R u94 (R u82 Z1319 82) 94),Z2511,Z3881⟩,⟨(R u15 Z518 15),(R u94 Z1646 94),Z2966,(R Z3982 u87 87)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u40 Z2028 40),Z3337,Z4065⟩,⟨Z1057,Z2239,Z3644,(R Z4161 u117 117)⟩⟩,⟨⟨Z300,(R (R Z1391 u92 92) u123 123),(R (R Z2616 u55 55) u59 59),Z3904⟩,⟨Z558,(R u98 Z1739 98),Z3015,(R Z4009 u120 120)⟩,⟨(R Z826 u79 79),Z2093,Z3452,Z4088⟩,⟨Z1141,Z2262,Z3726,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1232 u87 87) u120 120),(R u45 Z2332 45),Z3806⟩,⟨(R u1 Z408 1),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2755,Z3927⟩,⟨(R u15 Z619 15),(R u98 Z1827 98),(R (R Z3201 u30 30) u61 61),(R Z4033 u87 87)⟩,⟨Z917,(R u98 Z2161 98),Z3559,Z4122⟩⟩,⟨⟨Z146,Z1273,(R Z2377 u109 109),Z3849⟩,⟨Z455,(R u94 Z1541 94),Z2922,Z3947⟩,⟨Z671,(R u40 (R u34 Z1918 34) 40),(R u63 Z3274 63),Z4051⟩,⟨(R u82 Z1000 82),(R (R Z2222 u111 111) u123 123),Z3614,Z4149⟩⟩,⟨⟨(R u65 Z232 65),(R u94 (R u82 Z1332 82) 94),(R Z2538 u115 115),Z3885⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1668 1) 34),Z2972,Z3986⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u40 (R Z2032 u39 39) 40),Z3390,Z4071⟩,⟨(R u18 Z1089 18),Z2243,Z3668,Z4165⟩⟩,⟨⟨(R u15 Z317 15),Z1397,Z2652,Z3910⟩,⟨Z565,Z1746,Z3085,Z4014⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2115 u109 109),Z3462,(R Z4093 u117 117)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2268,Z3741,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1189,Z2275,Z3762⟩,⟨Z353,Z1406,Z2664,Z3915⟩,⟨Z592,(R u103 Z1777 103),(R Z3096 u59 59),(R Z4020 u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2134 34),Z3488,Z4099⟩⟩,⟨⟨(R u1 Z104 1),Z1242,Z2342,Z3826⟩,⟨(R u1 Z421 1),(R (R Z1499 u95 95) u125 125),Z2768,(R Z3934 u115 115)⟩,⟨(R u45 Z628 45),Z1852,(R (R Z3224 u125 125) u128 128),Z4039⟩,⟨Z936,(R (R Z2191 u47 47) u59 59),Z3575,(R Z4137 u120 120)⟩⟩,⟨⟨Z185,Z1283,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3863⟩,⟨Z486,Z1606,Z2947,(R Z3955 u115 115)⟩,⟨(R u94 Z700 94),(R u98 Z1949 98),Z3323,Z4058⟩,⟨Z1023,Z2228,Z3620,(R (R Z4154 u115 115) u120 120)⟩⟩,⟨⟨Z261,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨Z536,(R u98 (R u65 Z1695 65) 98),Z2991,Z3996⟩,⟨Z818,(R u45 Z2070 45),Z3417,Z4076⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2254,Z3697,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1197,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3769⟩,⟨Z400,Z1412,(R (R Z2696 u115 115) u120 120),Z3920⟩,⟨Z606,Z1799,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4026 u87 87)⟩,⟨(R u82 Z906 82),(R u98 Z2148 98),Z3536,Z4115⟩⟩,⟨⟨(R u65 Z118 65),Z1251,Z2348,Z3835⟩,⟨(R u65 Z434 65),(R u94 Z1530 94),(R u40 Z2871 40),Z3938⟩,⟨(R u45 (R u15 Z633 15) 45),(R u103 Z1882 103),(R u63 Z3267 63),(R Z4044 u115 115)⟩,⟨Z970,Z2200,Z3589,(R Z4142 u115 115)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1290 18),(R (R Z2487 u104 104) u128 128),Z3874⟩,⟨Z515,(R (R (R Z1629 u16 16) u30 30) u31 31),(R (R Z2961 u123 123) u125 125),Z3959⟩,⟨(R u94 Z716 94),(R (R (R u103 Z2006 103) u104 104) u111 111),Z3328,Z4062⟩,⟨Z1038,Z2233,Z3637,(R (R Z4158 u117 117) u120 120)⟩⟩,⟨⟨Z288,Z1381,(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨Z547,(R u98 Z1735 98),Z2997,(R Z4006 u115 115)⟩,⟨Z822,Z2080,Z3437,Z4082⟩,⟨Z1130,Z2258,Z3721,Z1130⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1225,Z2329,Z3800⟩,⟨(R Z404 u104 104),Z1447,(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨(R Z616 u92 92),(R u40 (R u34 Z1811 34) 40),(R Z3198 u61 61),(R (R Z4030 u87 87) u120 120)⟩,⟨(R u82 Z912 82),(R u98 Z2157 98),Z3542,(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1262,Z2370,Z3841⟩,⟨(R u65 Z447 65),(R u94 Z1538 94),(R u40 Z2878 40),Z3944⟩,⟨Z652,(R u34 Z1911 34),(R u63 Z3271 63),Z4048⟩,⟨(R u18 Z985 18),(R Z2218 u111 111),Z3595,(R Z4146 u120 120)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1322 82),Z2512,Z3882⟩,⟨(R u15 Z519 15),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2968,Z3983⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u40 Z2029 40),Z3339,Z4066⟩,⟨(R (R Z1071 u87 87) u117 117),Z2240,Z3651,(R Z4162 u120 120)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3905⟩,⟨(R Z559 u79 79),(R u98 Z1740 98),Z3016,(R Z4010 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2106,Z3456,Z4090⟩,⟨(R (R Z1151 u31 31) u55 55),Z2265,Z3733,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1233 u87 87) u120 120),(R u45 Z2333 45),Z3810⟩,⟨(R u1 Z411 1),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2756,Z3929⟩,⟨(R u15 Z620 15),(R u98 Z1828 98),(R (R Z3202 u30 30) u61 61),Z4034⟩,⟨Z922,(R u98 Z2163 98),Z3560,Z4123⟩⟩,⟨⟨Z159,Z1274,(R Z2380 u109 109),Z3854⟩,⟨Z460,(R u94 Z1542 94),(R (R Z2933 u59 59) u61 61),Z3948⟩,⟨Z678,(R u34 Z1924 34),Z3290,Z4052⟩,⟨(R u82 Z1008 82),Z2223,Z3616,Z4150⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2541,Z3886⟩,⟨(R u15 Z525 15),(R u34 (R u1 Z1669 1) 34),Z2977,Z3987⟩,⟨Z814,(R u40 (R Z2033 u39 39) 40),Z3392,Z4072⟩,⟨(R u18 Z1095 18),Z2247,Z3689,Z4166⟩⟩,⟨⟨(R Z323 u39 39),Z1399,Z2653,Z3911⟩,⟨Z573,Z1754,Z3087,Z4016⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2116 u109 109),Z3463,(R Z4094 u117 117)⟩,⟨Z1182,Z2269,Z3756,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1190,(R u45 Z2281 45),Z3763⟩,⟨Z356,Z1407,Z2665,Z3916⟩,⟨Z593,(R u103 Z1779 103),Z3111,(R Z4021 u87 87)⟩,⟨(R u82 Z901 82),(R u34 Z2135 34),Z3493,Z4100⟩⟩,⟨⟨(R u65 Z115 65),Z1245,Z2343,Z3827⟩,⟨(R u1 Z423 1),(R u94 Z1527 94),Z2779,(R Z3935 u117 117)⟩,⟨(R u15 Z630 15),(R u45 Z1860 45),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4041⟩,⟨Z937,(R (R Z2193 u47 47) u59 59),Z3578,Z4138⟩⟩,⟨⟨(R Z191 u66 66),Z1285,(R (R Z2484 u111 111) u128 128),Z3866⟩,⟨(R Z510 u66 66),Z1624,Z2948,(R Z3956 u117 117)⟩,⟨(R u94 Z711 94),(R Z1955 u104 104),Z3324,(R Z4059 u115 115)⟩,⟨Z1025,Z2229,Z3632,(R Z4155 u115 115)⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3898⟩,⟨Z541,(R u34 Z1719 34),Z2992,Z3999⟩,⟨Z819,Z2074,Z3427,Z4077⟩,⟨(R u82 Z1114 82),Z2255,Z3716,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1200,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3773⟩,⟨(R Z401 u104 104),Z1413,Z2706,Z3921⟩,⟨(R Z612 u92 92),(R u40 (R u34 Z1800 34) 40),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4027 u87 87)⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),Z3538,Z4116⟩⟩,⟨⟨(R u65 Z125 65),Z1256,Z2367,Z3837⟩,⟨(R u65 Z440 65),(R u94 Z1533 94),Z2872,Z3939⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R Z1903 u109 109) u117 117),(R u63 Z3268 63),(R Z4045 u117 117)⟩,⟨(R u18 Z972 18),Z2205,Z3591,(R Z4143 u117 117)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1297 18),Z2488,Z3875⟩,⟨Z516,(R (R (R Z1630 u16 16) u30 30) u31 31),(R (R Z2964 u123 123) u125 125),Z3960⟩,⟨Z719,(R u40 Z2025 40),Z3333,Z4063⟩,⟨Z1039,Z2235,Z3639,(R Z4159 u117 117)⟩⟩,⟨⟨(R Z294 u66 66),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2610,Z3902⟩,⟨Z548,(R u98 Z1736 98),Z3003,(R Z4007 u117 117)⟩,⟨Z823,(R u45 Z2083 45),Z3439,Z4085⟩,⟨Z1132,Z2259,Z3722,Z1132⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1230 u87 87) u120 120),(R u45 Z2330 45),Z3803⟩,⟨(R Z405 u104 104),Z1464,(R (R Z2726 u55 55) u61 61),Z3925⟩,⟨(R Z617 u92 92),(R u40 (R u34 Z1812 34) 40),(R (R Z3199 u30 30) u61 61),(R Z4031 u87 87)⟩,⟨(R u82 Z914 82),(R u98 Z2158 98),Z3543,(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1265,Z2371,Z3847⟩,⟨(R u65 Z450 65),(R u94 Z1539 94),(R Z2881 u55 55),Z3945⟩,⟨(R Z665 u79 79),(R u40 (R u34 Z1916 34) 40),(R u63 Z3272 63),Z4049⟩,⟨(R u82 Z997 82),(R (R Z2219 u111 111) u123 123),Z3596,Z4147⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1323 82),Z2513,Z3883⟩,⟨Z520,(R u34 (R u1 Z1663 1) 34),Z2969,Z3984⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u40 Z2030 40),Z3341,Z4068⟩,⟨(R (R Z1072 u87 87) u117 117),Z2241,Z3661,(R Z4163 u120 120)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3907⟩,⟨(R Z560 u79 79),(R u98 Z1742 98),Z3017,Z4012⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2111 u109 109),Z3458,(R Z4091 u115 115)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2266,Z3735,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1235,(R u45 Z2335 45),Z3813⟩,⟨(R u1 Z414 1),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2757,Z3931⟩,⟨(R u15 Z621 15),(R u98 Z1829 98),(R u94 Z3221 94),Z4035⟩,⟨Z924,Z2170,Z3561,Z4134⟩⟩,⟨⟨Z172,Z1277,Z2435,Z3858⟩,⟨Z472,(R u94 Z1546 94),(R (R Z2934 u59 59) u61 61),Z3950⟩,⟨(R Z693 u16 16),(R u98 Z1936 98),Z3317,Z4054⟩,⟨(R u82 Z1009 82),Z2224,Z3617,Z4151⟩⟩,⟨⟨(R u65 Z239 65),Z1343,(R u34 (R u18 Z2551 18) 34),Z3890⟩,⟨(R u15 Z529 15),(R u98 (R u65 Z1689 65) 98),Z2978,Z3988⟩,⟨Z815,(R u40 (R Z2034 u39 39) 40),Z3405,(R Z4073 u115 115)⟩,⟨(R u82 Z1103 82),Z2250,Z3690,Z4167⟩⟩,⟨⟨(R u103 Z330 103),Z1400,Z2654,(R Z3912 u115 115)⟩,⟨(R Z587 u16 16),Z1766,(R Z3092 u59 59),(R Z4017 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2119 34),Z3464,(R Z4095 u120 120)⟩,⟨Z1184,Z2270,Z3758,Z1184⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
