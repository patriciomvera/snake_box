import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2563551 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1515577) (lf 136904835915945) (lf 141838208024582)) (node (lf 14161436819) (lf 14027399367) (lf 139104933028083) (lf 14161436819)) (node (lf 123156108116120) (lf 133605092909203) (lf 3342675) (lf 123156108116120)) (node (lf 15906218125) (lf 6174621722) (lf 1884262) (lf 15906218125))) (node (node (lf 13355835527) (lf 1531963) (lf 1941613) (lf 13355835527)) (node (lf 100615582834835) (lf 7315497035) (lf 136905641238745) (lf 100615582834835)) (node (lf 100616656707719) (lf 16443416725) (lf 100065222246416) (lf 100616656707719)) (node (lf 1080961229026328744) (lf 123709890928797) (lf 136354475212896) (lf 1080961229026328744))) (node (node (lf 10403045515) (lf 68723570860061) (lf 1925295) (lf 10403045515)) (node (lf 1946378259) (lf 5369315342) (lf 139104597409980) (lf 1946378259)) (node (lf 12416524425) (lf 53332287348809) (lf 136349643374616) (lf 12416524425)) (node (lf 133603213598867) (lf 123709890961569) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 44533509398543) (lf 5839069255) (lf 63228495937586) (lf 44533509398543)) (node (lf 121508719730843) (lf 123709085524113) (lf 3326245) (lf 121508719730843)) (node (lf 102816082649227) (lf 123709622509721) (lf 123157516910646) (lf 102816082649227)) (node (lf 16443220149) (lf 57181517660230) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 9799024774) (lf 11511025036863824265240) (lf 1080992019110232232) (lf 9799024774)) (node (lf 1677910035) (lf 14564335817) (lf 139104664576181) (lf 1677910035)) (node (lf 1482925) (lf 5973385299) (lf 3342691) (lf 1482925)) (node (lf 26391433527310) (lf 6510321741) (lf 2031736) (lf 26391433527310))) (node (node (lf 7305658333200028598407) (lf 32989308600346) (lf 68727060930637) (lf 7305658333200028598407)) (node (lf 118209782145171) (lf 14832738507) (lf 136905574121656) (lf 118209782145171)) (node (lf 127005875298439) (lf 48384350765078) (lf 123154966773776) (lf 127005875298439)) (node (lf 32439284424723) (lf 139103053717661) (lf 133056342933606) (lf 32439284424723))) (node (node (lf 86321394720907) (lf 139100906021045) (lf 62129722695729) (lf 86321394720907)) (node (lf 3959644179) (lf 6510223437) (lf 3187075) (lf 3959644179)) (node (lf 1400875) (lf 66526426882073) (lf 1277980) (lf 1400875)) (node (lf 1482805) (lf 123709555343520) (lf 1482805) (lf 1482805))) (node (node (lf 1204243) (lf 5839052807) (lf 134156727894226) (lf 1204243)) (node (lf 8117414155484147122316) (lf 1080978823225868432) (lf 3277107) (lf 8117414155484147122316)) (node (lf 1417261) (lf 136904298930389) (lf 136351656640566) (lf 1417261)) (node (lf 30790016974886) (lf 128108608643271) (lf 30790016974886) (lf 30790016974886)))) (node (node (node (lf 4764852231) (lf 136901614297257) (lf 59930564976683) (lf 4764852231)) (node (lf 3691175955) (lf 630859) (lf 1117027414004367540) (lf 3691175955)) (node (lf 56628003282983) (lf 7852499029) (lf 3342701) (lf 56628003282983)) (node (lf 11745452199) (lf 8389369933) (lf 128657222615126) (lf 11745452199))) (node (node (lf 1812062219) (lf 103916399583387) (lf 139104127639725) (lf 1812062219)) (node (lf 963870386017198226) (lf 15906611405) (lf 68727329366077) (lf 963870386017198226)) (node (lf 3825606697) (lf 119311441748119) (lf 136349106503696) (lf 3825606697)) (node (lf 11289920815357093109778) (lf 1135030266232471708) (lf 133056611369066) (lf 11289920815357093109778))) (node (node (lf 139279) (lf 139100905906333) (lf 62129386946608) (lf 139279)) (node (lf 483355) (lf 7583965201) (lf 3326211) (lf 483355)) (node (lf 58827831894059) (lf 53332287234073) (lf 128653330300956) (lf 58827831894059)) (node (lf 7852204085) (lf 194620672491619) (lf 7852204085) (lf 7852204085))) (node (node (lf 3422773267) (lf 118210990497927) (lf 133605831098546) (lf 3422773267)) (node (lf 213006) (lf 63227757764691) (lf 3244349) (lf 213006)) (node (lf 4094042157) (lf 123709622395033) (lf 123157785346106) (lf 4094042157)) (node (lf 101717107957927) (lf 1908841) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 11208302727) (lf 1116994424628740264) (lf 58830449360938) (lf 11208302727)) (node (lf 5838659591) (lf 129206375243915) (lf 66528238960728) (lf 5838659591)) (node (lf 56628540137479) (lf 14295916693) (lf 3252619) (lf 56628540137479)) (node (lf 97318524526737) (lf 68725987057741) (lf 126458870415456) (lf 97318524526737))) (node (node (lf 5033385995) (lf 103366643761306) (lf 1974507) (lf 5033385995)) (node (lf 7969714099905612644488) (lf 5436432399) (lf 68726725247036) (lf 7969714099905612644488)) (node (lf 12416524455) (lf 118211594469526) (lf 1245208) (lf 12416524455)) (node (lf 133603213615283) (lf 53332555800657) (lf 136355548954736) (lf 133603213615283))) (node (node (lf 3154239499) (lf 1745097) (lf 63228563054643) (lf 3154239499)) (node (lf 85772310036618) (lf 132506252353741) (lf 3178789) (lf 85772310036618)) (node (lf 10994736881380184383498) (lf 136903762043093) (lf 1425454) (lf 10994736881380184383498)) (node (lf 16443154611) (lf 16242229475) (lf 16443154611) (lf 16443154611))) (node (node (lf 12013723795) (lf 5973286983) (lf 68727329415221) (lf 12013723795)) (node (lf 123705863938201) (lf 63227757748243) (lf 3227973) (lf 123705863938201)) (node (lf 15906218155) (lf 6241804315) (lf 136351925076026) (lf 15906218155)) (node (lf 101167352135846) (lf 66527500755017) (lf 101167352135846) (lf 101167352135846))))) (node (node (node (node (lf 1138823) (lf 66524279136309) (lf 136905372803273) (lf 1138823)) (node (lf 954862087250813074) (lf 14564270279) (lf 136905641320661) (lf 954862087250813074)) (node (lf 160532187676712) (lf 133055269994707) (lf 3211609) (lf 160532187676712)) (node (lf 8707709976289488486540) (lf 5503533082) (lf 1917034) (lf 8707709976289488486540))) (node (node (lf 11208417415) (lf 33539064422427) (lf 68727060930667) (lf 11208417415)) (node (lf 100615582834823) (lf 6241787981) (lf 136905641238713) (lf 100615582834823)) (node (lf 127005875314855) (lf 1761367) (lf 102264245534736) (lf 127005875314855)) (node (lf 1466419) (lf 139103322218701) (lf 138553498501216) (lf 1466419))) (node (node (lf 13624270987) (lf 11658900734477227950124) (lf 1892527) (lf 13624270987)) (node (lf 1946378251) (lf 5369282574) (lf 139104597278908) (lf 1946378251)) (node (lf 15637881001) (lf 66526963769431) (lf 138548666662936) (lf 15637881001)) (node (lf 837769598330101906) (lf 123709823844560) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 6493974569610265067656) (lf 6912811079) (lf 134706483716307) (lf 6493974569610265067656)) (node (lf 121508719763613) (lf 132505178546321) (lf 3309863) (lf 121508719763613)) (node (lf 129205167055019) (lf 136903762043081) (lf 126456051843126) (lf 129205167055019)) (node (lf 1499191) (lf 57181517660198) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1105927) (lf 101717107974297) (lf 1117020816129196200) (lf 1105927)) (node (lf 1677910023) (lf 15638077641) (lf 139104933028053) (lf 1677910023)) (node (lf 12081004712) (lf 6241820755) (lf 3342697) (lf 12081004712)) (node (lf 26391433494542) (lf 8389402717) (lf 2064508) (lf 26391433494542))) (node (node (lf 92918464454791) (lf 32438948806682) (lf 13429788191944845393964) (lf 92918464454791)) (node (lf 118209782145159) (lf 13758980237) (lf 136905573990584) (lf 118209782145159)) (node (lf 1035923583082487942) (lf 48384350666774) (lf 128652524994576) (lf 1035923583082487942)) (node (lf 63225878470707) (lf 139103053652125) (lf 136354877866086) (lf 63225878470707))) (node (node (lf 95118293082253) (lf 103916399599773) (lf 62129655578704) (lf 95118293082253)) (node (lf 221203) (lf 6510223433) (lf 3195139) (lf 221203)) (node (lf 58827026571307) (lf 66526963769429) (lf 117658213859356) (lf 58827026571307)) (node (lf 3825639475) (lf 1013430876934635680) (lf 3825639475) (lf 3825639475))) (node (node (lf 1812127763) (lf 6912794631) (lf 134156727894194) (lf 1812127763)) (node (lf 8117414157133615890572) (lf 1080987069898653840) (lf 3309875) (lf 8117414157133615890572)) (node (lf 3288703019) (lf 123709622493337) (lf 138550679928886) (lf 3288703019)) (node (lf 30790016974870) (lf 15504007367) (lf 30790016974870) (lf 30790016974870)))) (node (node (node (lf 4764917767) (lf 136901614297241) (lf 59380809351242) (lf 4764917767)) (node (lf 5838659603) (lf 876619) (lf 1135041812513849524) (lf 5838659603)) (node (lf 56628540153895) (lf 14564368595) (lf 3285391) (lf 56628540153895)) (node (lf 792729753094504590) (lf 8389369885) (lf 131955757547606) (lf 792729753094504590))) (node (node (lf 2885804043) (lf 102816351084699) (lf 139104396091565) (lf 2885804043)) (node (lf 963870386017198214) (lf 14832738445) (lf 68727262249052) (lf 963870386017198214)) (node (lf 7046832169) (lf 118761685926086) (lf 85772107743256) (lf 7046832169)) (node (lf 102816619602099) (lf 1135030266232406172) (lf 136355146301546) (lf 102816619602099))) (node (node (lf 3154255887) (lf 1135011022027194524) (lf 16175177961) (lf 3154255887)) (node (lf 3959644179) (lf 62128917192781) (lf 3350935) (lf 3959644179)) (node (lf 58827026554891) (lf 66526963769369) (lf 131951865233436) (lf 58827026554891)) (node (lf 7852236853) (lf 194621209395299) (lf 7852236853) (lf 7852236853))) (node (node (lf 5570256915) (lf 126458200129735) (lf 2007157) (lf 5570256915)) (node (lf 180238) (lf 7718215763) (lf 3350935) (lf 180238)) (node (lf 7315267629) (lf 136904298930329) (lf 126456320278586) (lf 7315267629)) (node (lf 101717107957911) (lf 66528037642343) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 13355786375) (lf 1116994424628740248) (lf 130307900334251) (lf 13355786375)) (node (lf 5838921751) (lf 13691871370) (lf 66528238960696) (lf 5838921751)) (node (lf 10847144907794660253702) (lf 14832836821) (lf 3187075) (lf 10847144907794660253702)) (node (lf 132503030849709) (lf 53332555702301) (lf 128657893703776) (lf 132503030849709))) (node (node (lf 5033517067) (lf 846779546229620890) (lf 1974503) (lf 5033517067)) (node (lf 7969822186296669536392) (lf 5436399631) (lf 139104664527037) (lf 7969822186296669536392)) (node (lf 15637749927) (lf 1777753) (lf 117657945423896) (lf 15637749927)) (node (lf 102816619585683) (lf 6510313560) (lf 138554572243056) (lf 102816619585683))) (node (node (lf 3154239495) (lf 1745101) (lf 63779392733266) (lf 3154239495)) (node (lf 51131384569883) (lf 123709085556881) (lf 3195173) (lf 51131384569883)) (node (lf 102816082665643) (lf 119311441764505) (lf 102266795671606) (lf 102816082665643)) (node (lf 12685090997) (lf 16242262243) (lf 12685090997) (lf 12685090997))) (node (node (lf 14161207443) (lf 7047028807) (lf 13724918087124272185396) (lf 14161207443)) (node (lf 123705863938193) (lf 7718199315) (lf 3293509) (lf 123705863938193)) (node (lf 12685025453) (lf 6241738779) (lf 138550948364346) (lf 12685025453)) (node (lf 101167352135830) (lf 66527500754985) (lf 101167352135830) (lf 101167352135830))))) (node (node (node (node (lf 1204359) (lf 66524279136297) (lf 136904835670185) (lf 1204359)) (node (lf 954862087519248530) (lf 15638012103) (lf 136905641320629) (lf 954862087519248530)) (node (lf 1417385) (lf 117661972979858) (lf 3318163) (lf 1417385)) (node (lf 1433647) (lf 1810525) (lf 1966192) (lf 1433647))) (node (node (lf 13355901063) (lf 32989308665898) (lf 62129722712141) (lf 13355901063)) (node (lf 118207768879239) (lf 7315529805) (lf 136905641107641) (lf 118207768879239)) (node (lf 100617059360903) (lf 48934106488855) (lf 1179664) (lf 100617059360903)) (node (lf 63225610018867) (lf 123709890863261) (lf 128658296356966) (lf 63225610018867))) (node (node (lf 11476885643) (lf 11658900734476825231388) (lf 131957100691630) (lf 11476885643)) (node (lf 237595) (lf 4966629390) (lf 139104060407996) (lf 237595)) (node (lf 15637749897) (lf 53332287348761) (lf 100066027552796) (lf 15637749897)) (node (lf 1089971177462849682) (lf 123709823844512) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 7674638256168252850312) (lf 56630687899719) (lf 134706483585203) (lf 7674638256168252850312)) (node (lf 6936696433977169445004) (lf 132506252353681) (lf 3309867) (lf 6936696433977169445004)) (node (lf 129205167022219) (lf 119311441666201) (lf 128655075131446) (lf 129205167022219)) (node (lf 31339772698647) (lf 57181517430822) (lf 31339772698647) (lf 31339772698647)))) (node (node (node (lf 1543626759) (lf 136901614297269) (lf 1925227) (lf 1543626759)) (node (lf 3691192343) (lf 15638143177) (lf 139104933028021) (lf 3691192343)) (node (lf 1368103) (lf 7852433491) (lf 3178861) (lf 1368103)) (node (lf 25841342136334) (lf 6510321693) (lf 123159664394326) (lf 25841342136334))) (node (node (lf 92919001325703) (lf 103916399648939) (lf 13429788193594314162220) (lf 92919001325703)) (node (lf 819738705199775878) (lf 14832771277) (lf 136904768684216) (lf 819738705199775878)) (node (lf 1035927981128999046) (lf 47834259308566) (lf 131951059927056) (lf 1035927981128999046)) (node (lf 63225610002451) (lf 1135030266232471756) (lf 138553901154406) (lf 63225610002451))) (node (node (lf 1171471) (lf 139100906021037) (lf 62129655578672) (lf 1171471)) (node (lf 3959644171) (lf 7584096337) (lf 3260675) (lf 3959644171)) (node (lf 58827831877675) (lf 53332287332377) (lf 123155772080156) (lf 58827831877675)) (node (lf 4094074931) (lf 1859683) (lf 4094074931) (lf 4094074931))) (node (node (lf 3422740499) (lf 12027736550504451858438) (lf 134156727763122) (lf 3422740499)) (node (lf 1812127759) (lf 1080987069898621072) (lf 3211577) (lf 1812127759)) (node (lf 4094009387) (lf 136903762026649) (lf 1523770) (lf 4094009387)) (node (lf 30790016876566) (lf 15504007335) (lf 30790016876566) (lf 30790016876566)))) (node (node (node (lf 4765048839) (lf 136901614182553) (lf 59380809351210) (lf 4765048839)) (node (lf 47832446984211) (lf 614411) (lf 1135043461982617780) (lf 47832446984211)) (node (lf 56628540203047) (lf 14832804051) (lf 3178869) (lf 56628540203047)) (node (lf 1450033) (lf 68725987057749) (lf 136353804124246) (lf 1450033))) (node (node (lf 5033287691) (lf 103366643826858) (lf 139104127393965) (lf 5033287691)) (node (lf 101715094462613) (lf 15906480269) (lf 68727262249020) (lf 101715094462613)) (node (lf 7046897705) (lf 118761685926038) (lf 100065759117336) (lf 7046897705)) (node (lf 100617462112403) (lf 1135028616360984732) (lf 138554169589866) (lf 100617462112403))) (node (node (lf 3154239499) (lf 178126521466952) (lf 1085497268139327664) (lf 3154239499)) (node (lf 102814874558611) (lf 62128917192777) (lf 3162391) (lf 102814874558611)) (node (lf 58827831861259) (lf 103972048106303450790821912) (lf 133051376877596) (lf 58827831861259)) (node (lf 12416622771) (lf 133606435250403) (lf 12416622771) (lf 12416622771))) (node (node (lf 5570453523) (lf 126457260597382) (lf 68727597867123) (lf 5570453523)) (node (lf 1745010702) (lf 63227623530515) (lf 3178821) (lf 1745010702)) (node (lf 11879686315) (lf 136903761928345) (lf 128655343566906) (lf 11879686315)) (node (lf 101717107859607) (lf 62129454243913) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 10134610055) (lf 1116994424628641944) (lf 15772442795) (lf 10134610055)) (node (lf 47832446984199) (lf 5436448843) (lf 66528238829624) (lf 47832446984199)) (node (lf 100617059377319) (lf 16443449557) (lf 3219847) (lf 100617059377319)) (node (lf 97318524493969) (lf 68725987057693) (lf 131956428636256) (lf 97318524493969))) (node (node (lf 9597722763) (lf 102816283967642) (lf 1974447) (lf 9597722763)) (node (lf 7969822190145161576584) (lf 5033746447) (lf 139104664395965) (lf 7969822190145161576584)) (node (lf 12416589993) (lf 53332287348821) (lf 123155503644696) (lf 12416589993)) (node (lf 133603213631667) (lf 6510313552) (lf 136355683172466) (lf 133603213631667))) (node (node (lf 122887) (lf 14228750536) (lf 63779392733234) (lf 122887)) (node (lf 121506840682651) (lf 132505178579089) (lf 3227941) (lf 121506840682651)) (node (lf 102815948431499) (lf 123709622509769) (lf 1490998) (lf 102815948431499)) (node (lf 12416622741) (lf 1892455) (lf 12416622741) (lf 12416622741))) (node (node (lf 12013756563) (lf 5973352521) (lf 13724936101522781667380) (lf 12013756563)) (node (lf 123705863905425) (lf 12470512451469814947858) (lf 3342661) (lf 123705863905425)) (node (lf 15906250925) (lf 6174687306) (lf 1753174) (lf 15906250925)) (node (lf 101167352037526) (lf 13282196226605859799080) (lf 101167352037526) (lf 101167352037526))))) (node (node (node (node (lf 1204363) (lf 66524279136281) (lf 1117024664621465800) (lf 1204363)) (node (lf 1237015) (lf 13490512009) (lf 139104664576213) (lf 1237015)) (node (lf 1482921) (lf 133055135768722) (lf 3309923) (lf 1482921)) (node (lf 26391433527334) (lf 6510321749) (lf 1982578) (lf 26391433527334))) (node (node (lf 13356032135) (lf 32989308665882) (lf 62129722712109) (lf 13356032135)) (node (lf 118209782161559) (lf 7315628109) (lf 136905574121688) (lf 118209782161559)) (node (lf 127005875364007) (lf 48384350765126) (lf 117657408552976) (lf 127005875364007)) (node (lf 63225475784723) (lf 139103322218653) (lf 131956831289446) (lf 63225475784723))) (node (node (lf 13624369291) (lf 103916399665309) (lf 1974385) (lf 13624369291)) (node (lf 3959660571) (lf 1712209) (lf 3162371) (lf 3959660571)) (node (lf 8560118009301034123400) (lf 66526426882121) (lf 102265050841116) (lf 8560118009301034123400)) (node (lf 1089973376486105234) (lf 123709823778976) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 7674638256168252833928) (lf 6912925767) (lf 133605898215603) (lf 7674638256168252833928)) (node (lf 8117414157133615939724) (lf 1080987069898653896) (lf 3326251) (lf 8117414157133615939724)) (node (lf 1053937981860438154) (lf 136903762043033) (lf 131953610063926) (lf 1053937981860438154)) (node (lf 30239992635415) (lf 56631426072614) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 2617368583) (lf 101717107875993) (lf 59930565173323) (lf 2617368583)) (node (lf 5838675991) (lf 1663051) (lf 1135043461982863540) (lf 5838675991)) (node (lf 30239724216359) (lf 7852466261) (lf 3244397) (lf 30239724216359)) (node (lf 11879702699) (lf 8389369941) (lf 126458199326806) (lf 11879702699))) (node (node (lf 1138699) (lf 103916399648923) (lf 139104127639757) (lf 1138699)) (node (lf 963853893275631750) (lf 15906513101) (lf 2072701) (lf 963853893275631750)) (node (lf 3825541159) (lf 119311441748167) (lf 133050571571216) (lf 3825541159)) (node (lf 11289668611578937106450) (lf 1008927826794610844) (lf 131957099724906) (lf 11289668611578937106450))) (node (node (lf 3154255887) (lf 139100906021021) (lf 62129655382064) (lf 3154255887)) (node (lf 221195) (lf 6510223377) (lf 3293443) (lf 221195)) (node (lf 32438747488267) (lf 66526963769417) (lf 126454307012636) (lf 32438747488267)) (node (lf 4094107701) (lf 63229100089443) (lf 4094107701) (lf 4094107701))) (node (node (lf 5570224147) (lf 127008023060679) (lf 1099011914909499570) (lf 5570224147)) (node (lf 213014) (lf 1728595) (lf 3178813) (lf 213014)) (node (lf 7315234859) (lf 136904298930377) (lf 117660227125306) (lf 7315234859)) (node (lf 30239925518358) (lf 1044962122311188646) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 10134560903) (lf 833265998702641304) (lf 59380809154602) (lf 10134560903)) (node (lf 3691175943) (lf 7181262859) (lf 2039929) (lf 3691175943)) (node (lf 56628003266567) (lf 16443416787) (lf 3309941) (lf 56628003266567)) (node (lf 62125695688721) (lf 53332555767837) (lf 138552827412566) (lf 62125695688721))) (node (node (lf 2885902347) (lf 103366643826842) (lf 1080994218401956012) (lf 2885902347)) (node (lf 101715631349911) (lf 8707854109071898132620) (lf 68727262117948) (lf 101715631349911)) (node (lf 11879653543) (lf 118761685827734) (lf 102264782405656) (lf 11879653543)) (node (lf 133602945179827) (lf 1843297) (lf 133057014022256) (lf 133602945179827))) (node (node (lf 122891) (lf 1679561) (lf 1990771) (lf 122891)) (node (lf 102814874558603) (lf 62128917192721) (lf 3211543) (lf 102814874558603)) (node (lf 10994520702001000833034) (lf 123709622509781) (lf 138548935098396) (lf 10994520702001000833034)) (node (lf 12685058227) (lf 15705358563) (lf 12685058227) (lf 12685058227))) (node (node (lf 10403111059) (lf 1646665) (lf 66528306159669) (lf 10403111059)) (node (lf 88521223381137) (lf 7718232147) (lf 3195205) (lf 88521223381137)) (node (lf 12684992683) (lf 9150593986187708924056) (lf 131953878499386) (lf 12684992683)) (node (lf 100617327796375) (lf 62129454243881) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 11208351879) (lf 1116994424494424216) (lf 1062978719843958954) (lf 11208351879)) (node (lf 84023517546404981246148614) (lf 6241755211) (lf 66527433523256) (lf 84023517546404981246148614)) (node (lf 96218610196615) (lf 16443482325) (lf 85771570872336) (lf 96218610196615)) (node (lf 132503030833297) (lf 139103322218709) (lf 133055940280416) (lf 132503030833297))) (node (node (lf 10403029131) (lf 1548349) (lf 1925351) (lf 10403029131)) (node (lf 1269787) (lf 5369315398) (lf 139104597410012) (lf 1269787)) (node (lf 15637815465) (lf 66526426882133) (lf 126454038577176) (lf 15637815465)) (node (lf 133602945163411) (lf 6510280784) (lf 138555109113976) (lf 133602945163411))) (node (node (lf 385039) (lf 1630279) (lf 63779392602162) (lf 385039)) (node (lf 121506572230797) (lf 132506252353737) (lf 3309861) (lf 121506572230797)) (node (lf 129205167038635) (lf 136904298930391) (lf 117659958689846) (lf 129205167038635)) (node (lf 16443187381) (lf 57731273252903) (lf 16443187381) (lf 16443187381))) (node (node (lf 14161240211) (lf 7047159881) (lf 13724936103172250435636) (lf 14161240211)) (node (lf 88521156264080) (lf 133605092925651) (lf 3162439) (lf 88521156264080)) (node (lf 15906349229) (lf 6174687258) (lf 1835104) (lf 15906349229)) (node (lf 100617260679318) (lf 136904835915977) (lf 100617260679318) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x170629281970ab1 0x3ba2e1c04f0311 0x1dc11b45c581a2 0x172605f82368b8f) (w 0x12622e5c36504b9 0x141426f45cd87e6 0x173e12a810309f6 0x11422e8c13903f5)) (q (w 0x34407845d387e6 0x13e428c850e8bab 0x7ea215c2550856 0x2fc11c45d7837a) (w 0x176e0de82348bb3 0xefa052c0a5066d 0x70400445dd8686 0x17860ef84948bbf))) (q (q (w 0x178e1408289066d 0x3ca2e4c23f0b91 0x7540e145e5811a 0x5dc0bc84c08bcf) (w 0x17ae07c857e8bd3 0x11b22f6c3730959 0x93c2b645ef8902 0xb7c1e445f18b16)) (q (w 0xe8c1cf825c8be7 0x172e1ad85ca8beb 0x7fa2fbc1a3044d 0x84c0fd4127824e) (w 0x17ee27a82548bf3 0x134e08184d309c1 0x8d2270c4810955 0x11aa2fec237008a)))) (q (q (q (w 0x120425345ff8902 0x180e17b85a88c03 0xf92302c2f70b0d 0xf3c2cd460787e6) (w 0x2840dd81fa8c13 0x15341c985a28c17 0x8a60a882288a9b 0x86e10e81070435)) (q (w 0x8760ea81db046d 0x1364306c51b098d 0x54c307c1030002 0x131c00046118296) (w 0x4540c644c78992 0x184e23a84b68993 0x127a30ac11507cd 0x65c228461787e6))) (q (q (w 0xc7424842d785ae 0x186e0d582268c33 0x7a230ec4730981 0xc7c262461f822a) (w 0x188e1f883e08c43 0x1622312c1490479 0xa0c13a4627840e 0x113a314c339066a)) (q (w 0x1744095462b8846 0x18b618d825c8ba3 0x972317c027066d 0x972318c35706ba) (w 0x68c0ff436f86de 0x87e082821e8c67 0xf6620f843f07b1 0x124a31ac31504b9))))) (q (q (q (q (w 0x18de25384ad03be 0x18e62c083cf0b05 0x102210bc1d5042d 0x18ee25384ab0286) (w 0x7fa31ec1390255 0x183427a463f8ba2 0xf5a27ac2550002 0x1252306c4430882)) (q (w 0x190e25e864183c2 0x7fa16fc2df04b9 0xab41e24645837a 0x6f411e46478792) (w 0xf1c14483c48c93 0xec412d83b28c97 0x2962e580a48763 0x129a1d9c31f08d1))) (q (q (w 0x12aa2e5c40506c6 0x3ba326c4a70286 0x6f4238464f811e 0xa4414a84f48ca3) (w 0xa561af83348523 0xf0c1e280fb05d1 0x104a329c25b04b2 0x3441c046558846)) (q (w 0xdc41b5825c8caf 0xda61b4836e8cb3 0xe0216cc2d905bd 0x106216fc293018a) (w 0x78411a436f8526 0x17c078465b83b2 0x197e0de846a8cbb 0xfd61fa82d50895)))) (q (q (q (w 0x7aa330c2cd0895 0x8040f546638346 0x199e1c683ba8ccb 0x1922334c09b01dd) (w 0xb2c1df466b82ca 0x19be1a983ba8cdb 0xcaa338c04d01e5 0x1dc31f432b84ce)) (q (w 0x19d61c583ba8ce7 0x3ba27ec4fd04a9 0xfcc1f04677817e 0x19ee04d80f28cf3) (w 0xcca113c241044d 0x9419a467d84ea 0x84c255467f8666 0x1a0e04d81ea8d03))) (q (q (w 0x18ea33ec67f0cf9 0xd7c1e1468586be 0x1a26011812a8d0f 0x8aa345c1f903f6) (w 0x41c344468d81a2 0x12b2344c1f903f6 0x3441bf46238c46 0xac415783c28d1f)) (q (w 0x1a4e13383268d23 0x7ea34ac13d03f9 0x13e412a469780f6 0x1a660f0823689f3) (w 0x19f234dc481097d 0x12940fd469d86be 0x1a861c583bc8d3f 0xef2351c33b0775)))))) (q (q (q (q (q (w 0x4ec20446a5859a 0x13ee27d82548277 0x1252353c3cd08d1 0x1aa6234847103b2) (w 0x1aae166833b077d 0x10aa356c2cd0d41 0x31c1c0442b82e6 0x10a6214844a8d5f)) (q (w 0x10a21abc3570cf9 0xe7c25f4429859a 0xdfa359c4870d63 0x17d425f46b5818e) (w 0x1ae613382be8d6f 0xdfa35dc0bf06fd 0x97c16146bd818a 0x1440798087066e))) (q (q (w 0x190e18f86428d7f 0x2329c3a10ca5 0x134400044cf899e 0x132e265800089a3) (w 0x40a000c4cd0001 0x136c08144cd89b2 0x136e26e810289b3 0x952081c4df0205)) (q (w 0x146c27f425589ee 0x135628d84d489bb 0x1362265c51d0995 0x147412a44d98a3a) (w 0x136e28c84da84ab 0x226fc51909f1 0x141426740018a26 0x13de28284fa899f)))) (q (q (q (w 0x1342273c4f309cd 0x3b416244d189e6 0x1ae2279c383065a 0x31c11344f98526) (w 0x13ee068864e844f 0x34427fc2930705 0x144e149837c8a0b 0x1466182808108d5)) (q (w 0x94a28dc27d0b9d 0x11406c451d82ee 0x12dc2e4837e8d73 0x13ae26784ea8b93) (w 0xeca360c0c50cd1 0xc5c23843b3862a 0x5fc21b46c388d6 0x1ac635886c58986))) (q (q (w 0x1a9a363c39305bd 0xe1416f46a785de 0x1b2e03d83048d93 0xf1a2fec5fd02cd) (w 0x1b361d282db01f6 0x1272367c2ef08d9 0xb441604207840e 0xc0419c46d180a2)) (q (w 0x1b5617d82908da7 0x117a35ec2f70d79 0xbdc1bf46d78346 0x1b6e04380ee8db3) (w 0x12d236ec0c501e1 0x108c22546df8846 0x122c36284be8dc3 0x1b8e17783348d8b))))) (q (q (q (q (w 0x1b96062839306fd 0x1b9e05f81a3046d 0x144a374c0210671 0x4413646eb85de) (w 0xea41d5825c84db 0x1bbe177837c8ddb 0x12ca269c4d30a21 0x1ec18345118846)) (q (w 0x1342378c3370666 0x1442ea46f380ba 0xb0413682be8deb 0x127c0e8847c84db) (w 0x11f616683be83a3 0x11aa0e8c1d10931 0xa7c15f44898912 0x34268449f8546))) (q (q (w 0x1bde16182bf006a 0x112c22882a70855 0x97c19b442b87e6 0xa9c14f84128df3) (w 0x1bf613783328df7 0x1a2237fc4750a21 0x712344c4950bc2 0x1c0611e823903ae)) (q (w 0x594381c0d70471 0x1c1e16c83c68e0b 0x1bc2282c2f70a09 0x1bc2384c2590502) (w 0x1b8a385c25904de 0x1c3e289870d810e 0x68c388c2ef08bd 0x1c560de81f88e27)))) (q (q (q (w 0x1c36077870d06fd 0x71a38bc271066d 0x1c660ff81fd03aa 0xd661b1835904b9) (w 0xd8e1ba836d04b9 0x18da1b6c3990779 0x76c0854375863e 0x123410684a88733)) (q (w 0x10c412684c48e37 0x8e403e81c48e3b 0xf3c22d471f846a 0x1c8e0dd81fe8e43) (w 0x42a0f0c1e10925 0xb3437047258422 0x1b5617986d48e4f 0x11aa394c2f70d25))) (q (q (w 0x57c11a469f8d3e 0x67c22a472b837a 0x1cbe0bf84c28e5b 0xeba398c1bd046d) (w 0x120434d84c1049e 0x1cd621984c08e67 0x107a28cc51908d1 0x122c31d4737879a)) (q (w 0x1b1412e473984b2 0x1cee14584a68d8b 0xeba39ec08701e5 0x44c1f1473f84b2) (w 0x145c23d411387f6 0xc3e0e9830f09ee 0xfee18080a90669 0xc3e25c830f0965))))))) (q (q (q (q (q (q (w 0x8f223dc09b0b89 0xaa431a44b98382 0x6be27481ae8c6b 0xc1a274c4f70a2d) (w 0x85425644f78626 0x96c21b45178802 0x1d0e17b83288e83 0x8da193c2f7064d)) (q (w 0x5f426047458bbe 0x12a418e84928e8f 0x8c03d80088e93 0x1d360b082388e97) (w 0x223a7c361066d 0x3342684751808a 0x33c26740c98192 0xe8412e40cd8196))) (q (q (w 0x1d561e18753874a 0x1d5e18e831308d1 0x130a3acc3130609 0xc4c365475b83ae) (w 0x74627481d08d97 0x1312274c1c1046d 0x11aa3aec17b02fa 0x19523afc1b9090a)) (q (w 0x1f411a46a78d4e 0xdd425347618472 0x1d8e210841486eb 0xcda3b2c1d90389) (w 0x1e400444f789ee 0x4e40e381fa8ecf 0x1da638c812b020e 0x44608b81110c1d)))) (q (q (q (w 0xcda307c1ab08bd 0x7823b5c28d050a 0xcec37c41e1897a 0x10d621a84c48df3) (w 0x1172319c10d0c65 0x120432f476d879e 0x107c11681c28edf 0x12fc26082a903ae)) (q (w 0xd6428c4771885e 0x11ac23480810ee2 0x13023b8c7570902 0x7540858431049a) (w 0x1dc4255864d0bce 0x120423584690102 0x159c26485a68ee3 0xcec23e857e8ee7))) (q (q (w 0x15842f2853c8eeb 0x1dd61af87748bcb 0x14623bbc2670585 0x17c3b987570eea) (w 0x70c0a481630ab2 0x2041468409020e 0x16723b9c46b08d2 0x3ca3bac5bb0cea)) (q (w 0x1dee046877980be 0x19843bec5610a7a 0x19d42f846618eea 0xd7c12982210afe) (w 0xcec3b882390a32 0x102408381c3020a 0x1d5c146846b0102 0x11f42f2477f88d2))))) (q (q (q (q (w 0x179619d804d0eea 0xa400487050201 0xd9c198832f0bca 0x1d5c3b8851906be) (w 0x20408381c3045e 0x1462197c46b08d2 0x3ac06c45e58eae 0x107c15482ab0532)) (q (w 0x11042ac86610842 0x17941af83670106 0xfc419d8771065e 0x1dfc11781450276) (w 0x11ac04081070386 0xa3412e87730812 0x1562075c4690eae 0x11f42b042998c3e))) (q (q (w 0x11f42d342ab8ace 0xaac14c8599065f 0x80428c835f0882 0x11ac0d180eb0952) (w 0x10e421f87570676 0xf2406e83b481d7 0x1de42ac42998786 0x21c2f2c4410557)) (q (w 0x10e421f863b0ed6 0x1de230fc0eb094e 0xb341604661810e 0x1dd613382c48ee7) (w 0x18ec12c861f0a31 0x3ae0758439087e 0x187e0ab84cf09c9 0x4b60c984430259)))) (q (q (q (w 0x12423bfc315060d 0x1e0626284c1063e 0x17823c1c15b0215 0xef22f0c46b0d86) (w 0x99c2be4785859e 0x76c11a47878b02 0x1e26126871e83b7 0x12423c5c3150609)) (q (w 0x10f421b46218c42 0x130c26081670562 0x1cbc25f478d8bd2 0xfbc21f83da897f) (w 0x76e0ea81da8e5f 0x1e3e09e81390325 0x155a247c621091d 0x11aa310c38b071a))) (q (q (w 0xa4c15f47918c1a 0x1e5614982c08f27 0x4b23cbc3010c51 0x4940ff47998f1e) (w 0x10e421d83d68f37 0xf1432383b48f3b 0x1e8624084c08f3f 0x10da3d1c3cf0ac5)) (q (w 0x92411a47a58562 0x1b3e23986ce8f4f 0x1ea612b82590769 0x130a2a6c6210a99) (w 0x2b2310c4c10f4a 0x972056c3350cfe 0x4ea16dc2db05c2 0x1e9625484ab051a)))))) (q (q (q (q (q (w 0xc7412c813b0959 0x146a09dc7a50926 0x5c409881cf0546 0x113425a84b30896) (w 0xbac12b82ec8263 0xbae1f9844c82e3 0x102a176c40308a9 0xf0a205c4550876)) (q (w 0xa4c1c044b385b2 0x1bc400282748a37 0x54420a47ab860e 0x1ebe1ff825c8f5b) (w 0x1ad23d8c3cf07cd 0xd2429e47b385ee 0xd142d043498686 0x14ea1a4c3490a82))) (q (q (w 0xba229ec58d06a6 0x16522a0c25904b6 0x16d21a4c3490a7a 0xa1433e453d8526) (w 0x1e40e345958666 0x17ca3dac1fd03f2 0xd2232cc2570cb2 0x1d9a1a4c33b095a)) (q (w 0x1ede11b823902c2 0xf223dcc2cd0acd 0x15426847bb8c62 0xcc4365405589fa) (w 0x78618f81e08663 0x1e6a365c07f0efd 0xa24384477f8156 0x2c400280b28e13)))) (q (q (q (w 0x2ce0bc84368163 0x1256361849508d5 0x1c62374c01d0dd1 0xf3c1f1479b824a) (w 0xf9613383e48f7b 0x4ae0e380050255 0x11c23dfc275066d 0x13b410447c180fe)) (q (w 0xba41e1420989b2 0x136612c825b062a 0x11aa041c3210105 0xfcc2de432187da) (w 0xe143d944ed8b52 0x1ece18b83348b7b 0x17823e1c0a703f5 0x10cc26245e1837a))) (q (q (w 0x189605f86248f8b 0x123e219848f0e69 0x8d239ac3a50c61 0x42a3e3c19303e2) (w 0xb4429747c98366 0x16ec23a85b68a5f 0x8e402380d88f97 0x119405640478ec2)) (q (w 0x1f3e1f9849a8f9b 0x1f4621184410ac9 0x30606180c109a1 0x8e2061c08b09a1) (w 0x1f4e11e87c90496 0x6f438a802303f5 0x4843e481fa8fab 0xa0c31640238046))))) (q (q (q (q (w 0x18aa316c3350672 0xe9c06c462b85a2 0x1e043a084908faf 0x740fe47418c42) (w 0xa2425647d9803e 0x6cc24942898516 0x1dc11e4493837a 0x1f7605481fa8fb7)) (q (w 0x7ec0fe81230f91 0xdfc36784b68fbf 0x1b3e16382c2896f 0x8da392c20d0e49) (w 0x1a6432f47e18492 0x1f8e0ad87608d33 0x12a23f2c1b503f1 0x23429d47e78902))) (q (q (w 0x19bc29b453b8136 0x3142a3466f8ae2 0x14dc047856e8fd3 0x14d4047855e8a6f) (w 0x4540c545358a76 0xb122afc04f0a77 0x1fae133856f80be 0x7ba3f6c09b03d9)) (q (w 0xbdc30741a98352 0x1fbe2e085848c1f 0x11b20d0c13d0341 0x10740b347f1837a) (w 0x42410f47f38c1a 0x1d2c0b2865a843f 0x19442eb8715092a 0x175e2f0865f037a)))) (q (q (q (w 0x1ed2336c34f0cd9 0x354004474b88ae 0x1fde02480e48feb 0x12aa3fcc11507c5) (w 0xe8416d47fb86e6 0xc123fec3c9078a 0x7ba3ffc4710d86 0x25c2634801821a)) (q (w 0x1ad61c686b49007 0x1c4223fc30d08fd 0xdac16d471188e6 0x130a402c3c5078e) (w 0x25c07948078902 0xf9c13d83fc9013 0x244401480b87c6 0x8960a882249007))) (q (q (w 0xf1c1e483a506d1 0x117423f8460901b 0x70e04081c288ff 0xd52407c3a70989) (w 0x4ea12ac2550a06 0x118209dc7a503b2 0xa343764355879e 0x140e27087e7100e)) (q (w 0x1234204828d0955 0x75c310471b8e36 0x12223d2c109091a 0x134c2164489836e) (w 0x1236246862089a7 0x1752405c50b1015 0xda41e2481180be 0x201607e88049027)))))))) (q (q (q (q (q (q (q (w 0x6c240ac6750b15 0xe2c2df41b189d6 0x1c0e0b0870289d7 0x8f23e9c0d70fa5) (w 0x16e228ec2370a3a 0x15341dd48178d4a 0x206e027818a9033 0x6c240ec2f708bd)) (q (w 0x99c30a407180e2 0x207e0d186828363 0x14b616782cd0a59 0xefc07983250585) (w 0x208e02f85589043 0xeea3a4c7490959 0x78425548258686 0x189e3138538904f))) (q (q (w 0x152414c08f0ef1 0xbec184829d00b6 0x9f41bf83810dba 0x3141c683bd0776) (w 0x9f61a1866680ab 0xeec07783790651 0xca62fe82348613 0x20821bcc24d0f89)) (q (w 0x14c29245fd859a 0x199e1c5851280a7 0x1b72410c05f0585 0x14b41de482b80be) (w 0x154e06285528a5b 0x13f2416c4c70a19 0x3621cbc39b072e 0x12b21cdc2390ec2)))) (q (q (q (w 0x97c367482f8402 0x1f1612887c48d9f 0x13d2418c8110ad9 0xb541df48338196) (w 0xef414e8380906b 0x35c3fa48378712 0xc00280d89073 0x42c3e487e09077)) (q (w 0x20fe04980ee907b 0x1f0a26bc4d7013d 0x12aa0dbc20b036e 0x4f410c420b8926) (w 0xf9608a83e48433 0x85610a84010951 0x124e1c4838709f9 0x179a420c38b0b69))) (q (q (w 0x179e234846b0102 0x13d22f8c5f10a91 0x54434642f185e2 0x68c0de856d0d1b) (w 0x21161c685489087 0xaaa2eec2cd0bb9 0xa5c1c14847810e 0x5d40854297819e)) (q (w 0x212e08a87bc9093 0x1a92368c2930da1 0x164c2cb854b073a 0x23c184439d814e) (w 0x20442bb484d868a 0x150c1a28596909f 0x150e4158556868b 0x7422cbc6a50b09))))) (q (q (q (q (w 0xf542eb41d18622 0xce401386288623 0x1d5c354402783fa 0x2a4055800887ab) (w 0x1d1e3a386208baf 0xcd419c828306ed 0x71e0ec81c68673 0x1d5e30c87b30921)) (q (w 0x173416982d503a1 0x7461f983bf0776 0x1ed216ac3f305ad 0xbaa095c68b0256) (w 0x6143f742d78846 0x1e603c85c68d17 0x1ac22e3c1b30d31 0x4242474699873e))) (q (q (w 0x136618984d8891f 0x13da243c4870d31 0xf62010c6e90042 0x13c36e429b8536) (w 0xf141b5870689ef 0x1a66168877686d7 0x22358c0c70a9d 0x40d746e98376)) (q (w 0x4c6098849a8003 0x1b8a0d7c6fd04b9 0xd0c2ce46e38676 0x181a2c9c5b90b26) (w 0xf9a37ec25f021a 0xbbc12f84610c66 0x146a1f3c335066e 0x97c33c4633818e)))) (q (q (q (w 0xf9e1e783e68e0f 0x2a4236831d0671 0xc7618083fb037e 0x125438a81910cb5) (w 0x6f430687910bc2 0xf5c2e384948673 0x19122e3c1bd0cd6 0x18fa2e8c1bd0ba2)) (q (w 0x14e232dc1bb0152 0x11f42c247b386a6 0x18f439147b38f66 0x16ea305c0a10c16) (w 0x18fa31ec47d0cea 0x11d405383350e26 0xcec2c585870afa 0x18f43d987138686))) (q (q (w 0x11d421181308f6b 0x162c2c3858307e6 0x29c1f341318b02 0xd2c220813087cf) (w 0x16bc17787208263 0x164c22080a7066a 0x4c42d387cb0b6e 0xedc31e833b0f6a)) (q (w 0x35c40c41318f66 0xd0c00485c7076e 0x242e380d7073a 0x4c419c85d10c16) (w 0x20438c43398f66 0x34c263439d83fe 0x181c1bf85fb022e 0xfcc017838b0852)))))) (q (q (q (q (q (w 0x16042c5856d0012 0xfec1a7834b0ab2 0xcd419b825f05de 0xcec1a1857d014e) (w 0x1ecc19c81310c7a 0x162c333858281a7 0xcd417780d30882 0xcec1a1857d014e)) (q (w 0x34e2c287b30c7a 0x4c633583d70ffd 0xce611c824d1079 0x10a611e87e10f05) (w 0x42c08e878f0e29 0x8f4124824d0082 0x164e0de81610bb6 0x11f2098c1bd0261))) (q (q (w 0x1522333c53906a6 0x149238cc0d700aa 0x1fda16ac55905aa 0xc642a4824f01ee) (w 0x161c38c830700aa 0xce40ae883c80ab 0x174402a82d48633 0x182c05383350012)) (q (w 0x11f419d83430afa 0x34c33385810ab2 0x4c6003813080ab 0xcdc12f82cd1041) (w 0xce6374823685ab 0x15f202ac0550b09 0x29e33380a70bba 0xcec1a182d50af9)))) (q (q (q (w 0x29e2ac80a708fa 0xee4225840f0855 0xd2c1f9838306fe 0xcd42be42d5869e) (w 0x11f4207c33b0686 0x15622eec07700fe 0x1560538055109e 0x1524166838d0779)) (q (w 0x182e3388192814f 0x58411c824f014d 0xcdc16a87068ccf 0xd0c207857d05de) (w 0x344043847d0676 0xb562c0856d0b8a 0x1540698667095e 0xb5406b80a68ccf))) (q (q (w 0xb5633380d3095e 0xd0c2be80a90e45 0x6ec214811d08fa 0x1bf41ce44298012) (w 0x2a41fd840f066e 0x11f419d83430afa 0x34c21485810012 0xeea02ac2d500aa)) (q (w 0x135404f40d3908a 0x1b7407785fb001a 0x2204fc54b106e 0x15616a80550bba) (w 0x160a16ac24f0671 0x13439e440f89fe 0x162402a85848853 0xeec371837e80ab))))) (q (q (q (q (w 0x1efa26ac0ef010e 0xc4e18382590626 0x9f62be827d0a91 0xeec26882650925) (w 0x1d0c04c8093064e 0x16042c3857d0686 0x24c13284f48927 0x24e3a183270132)) (q (w 0x41c3c081490ec5 0x99618c824f0472 0x4c6098802f0925 0x153c2aa83e70aa1) (w 0xcec1a980c50a66 0x10e442283bb09aa 0x992098c13100aa 0x161c2c1858b079e))) (q (q (w 0xc9e33a82658b02 0x99429c84af0e25 0x4c6098832706a6 0x4c6098843d00a9) (w 0x9961a987130a71 0x4c602a84390261 0x5842ac86610ba1 0x4c609881bd047a)) (q (w 0x19d2193c65b0011 0xd52132c58b04ca 0xb54132435585ee 0x996098832704fa) (w 0x16042c387b10b05 0x15421e826484fb 0x10f421c816684cb 0x6f411b823d02ee)))) (q (q (q (w 0x4c6098805504ca 0x18a2132c5c50ad9 0x10e402a42d58626 0xc9e149856e8627) (w 0x210c2c143e784ce 0x4c441885588927 0x1562098c055087a 0x10f42ac44d59022)) (q (w 0x177621c858289ff 0x1a5a19cc74d0671 0x7643ad465b8102 0xa0c14380ba83b3) (w 0xa0e2e380088177 0x15542a580930a9d 0xefc1518387071a 0x1b6c16a40938776))) (q (q (w 0xbc06b8093050f 0x24e0988009017e 0x4c404980d501a5 0x3bc037837e8127) (w 0x27e2a5809f071a 0x78c00480d7050e 0xd4c1a18131017e 0x34e049834f0696)) (q (w 0x1fc06a8335013d 0x2fc0f180d300ee 0xd4c1a1833b0262 0x1de049834f0696) (w 0x10f405f86db0ed1 0x24c03e86728127 0x15421e80770262 0x1b6c249863e80ef))))))) (q (q (q (q (q (q (w 0x1dc0988559017e 0x1f0203bc055087a 0xc4c03b407d80fa 0x24e1e7836e80ef) (w 0x1f5204fc2f905e1 0x1401040d38bc2 0x95c21786b68043 0x4c6241868481ab)) (q (w 0x6fe0df830108e1 0x1b4a0fac1f50959 0xa1e1ed80090bae 0x12ac326821708d5) (w 0xc5418f846e842f 0xbc614083328547 0x3aa17cc1650011 0x189c2ae40eb88ca))) (q (q (w 0xd4e28d85b48627 0x11be06385f7096d 0xeb2249c43d09a9 0x19f225bc25704b2) (w 0x90423744d58dd6 0x992237c5490483 0x1a3c1778335010e 0x1f0a132c221070a)) (q (w 0x1a942d145c78426 0x1cd41c2846e8b47 0x19d42bf446f84ca 0x11be23782650676) (w 0x19522ebc4410ab1 0x11bc2c545f78526 0xb8407e83c888df 0x29613880a48cab)))) (q (q (q (w 0x199e18981eb0ab9 0x19ce043843d0555 0x1c5a347c2570e7d 0xd742fa46978156) (w 0xe141dd857e86bb 0x994237835d0676 0x157404682aa84cb 0x1ade289858288df)) (q (w 0x1a22237c46f0a71 0x1522369c65f037a 0x1ada375c58305be 0xe1437546b785de) (w 0x1c1e28985508dfb 0x144428984730d4d 0x9942b646a78526 0xd5e18a83568e27))) (q (q (w 0x18be322862f0ba1 0x52420f84670479 0x3f402f868b0312 0xe141bf80bf08de) (w 0xac4154844105de 0x107435d864888cf 0x15641c284670da6 0xbbc1d883b50882)) (q (w 0x1c4c21c83c10cfa 0xec437e843f06ae 0xc4c30b43c18f52 0x119e2c485850b02) (w 0x10fc1ab83c10f3d 0xf0637e87a90762 0x1924198883b0c7d 0x1b4c344841d08da))))) (q (q (q (q (w 0xcec1b08467037a 0x1c4c22084390782 0xec437e843f06ae 0x1b9438343c18f52) (w 0x119c26a85b488cf 0x10ec34e82ef06be 0x1ea41d883c1070a 0x1a2c2e1852488cf)) (q (w 0x1524363858288db 0x11be22185590a86 0x64c20481f50259 0x8d4129817b020a) (w 0x9d40208045066e 0x15b428e883b01b2 0x1194242844506be 0x1a74180835f0c76))) (q (q (w 0xf043d4826508de 0x10e4096c4670762 0x1604264855c83eb 0x36428e425380be) (w 0x1b942bd446782ca 0x107c13284670a8e 0x18ec242846508c6 0x18d41da82b103ea)) (q (w 0x1a741ab82ef0602 0xf041af812d087e 0x1e0a096c7a90762 0x1c0c3a241f58372) (w 0x8e40fa823686af 0x124025816683eb 0xcec37783348093 0x4a405586448097)))) (q (q (q (w 0x1cc402287f48253 0x1adc35443b18bb6 0xf5c1d9838507ae 0x1f3411b43b58876) (w 0x38c07c873109d2 0x100c2f98299094e 0xe941af875305b2 0x160c38782aa8533)) (q (w 0xe142bf83bb0676 0x4b41da87130532 0x10f421d83d70766 0xe96198869e8533) (w 0x162c2c186a70b09 0xd5a14cc299070a 0x7e21abc7030fea 0xed60de87250246))) (q (q (w 0x19421e0c3bb0ef9 0x221d2c1bd074a 0x119431d446782c2 0x168c2dd446f8cfa) (w 0x13562208298890b 0xdfa2a1c4390531 0xccc28382ef019a 0xf8c12f826b07a6)) (q (w 0x15741f981150c0e 0xe142c285810b12 0x156439a840d08ae 0xa6426a8543087e) (w 0x20e4141457b825a 0x1cd43a983fb0d2e 0xa64096857b0622 0xc6c33e42838e26)))))) (q (q (q (q (q (w 0x107424a4311862a 0xc6e11b823d048e 0x4540a4873707c5 0x16242ae825307e6) (w 0xaa42ac85850b02 0x12dc18883ad0562 0xa0c2a18299087e 0x3842ed425389aa)) (q (w 0xc44369831b083a 0xa6421f84b7025a 0xc7c3f8431b837a 0xc6c1294543862a) (w 0x94e38984d50506 0x8dc20e80eb0159 0x37407c823909d2 0xdfa056c35f01c6))) (q (q (w 0xbbc23281890c4a 0x1a2c02f84a70666 0x203416d828b0502 0x1d4c1d08385015a) (w 0x135421c855906be 0x4b414c82530e26 0x3843358008815b 0xfec34b87130762)) (q (w 0x4b41af8753015a 0x15da056c2530532 0xe1421c80eb8d4a 0x2b414c82650ae2) (w 0x11cc2e484848507 0x19f431d846f05de 0xcec1b383c08637 0xc6e2ac83850636)))) (q (q (q (w 0xe8633e84630c75 0x110412984390635 0x2b425b843f0506 0xbe420f431b8532) (w 0x18bc1d083fb0156 0x176c070864885f3 0x4b417c83a5083a 0x110415482b1096e)) (q (w 0xc6c2a183ad0872 0xa6412980ad087e 0x21c33140ad8506 0x144c177862d08e2) (w 0x1a2c40d40e1870a 0x1dec29c412d8a4a 0xd7408a812d0caa 0x11042ac85810bea))) (q (q (w 0x2b437e843f0872 0x4b44158544825b 0x4b637e84410ab2 0x15fc1c284390b2d) (w 0x4b609686fd04a7 0xbbc1dd833b035d 0x6be21f85830a26 0x2943168357108d)) (q (w 0x384289862705de 0x3861c283d70b06 0x38405683a704a5 0xea41d58385035e) (w 0x15fc2ae8713049e 0x2b409686ed074e 0x1674368852881c3 0x19c29681af8b36))))) (q (q (q (q (w 0x2406b80e480cf 0x1dac05280b5016e 0x6042ff82170382 0x100c281862107ae) (w 0x93c1ac84a707fe 0x76c08540b58902 0x2d43b884310836 0x12041d585030b96)) (q (w 0xe9c399824f0dda 0x38409683ab0752 0x15d205ac0ad0e26 0x9941c2854705be) (w 0x1a5c21d8076816f 0x35c1b2866e81af 0x15c407585710af2 0xe1405b83a70dda))) (q (q (w 0x2de05a80ad04ca 0x1cc42ed86970ea1 0x197c32185f506ba 0x211c19b40d7837e) (w 0x18342fa835d04de 0x2d405680d707ae 0x1ae42ed40d7816e 0x6fc32f86430e62)) (q (w 0x1142ed40e18f3a 0x40403340458e62 0x1c5409e8141041e 0x92412683210216) (w 0x4a40048045097a 0xab40de80ad070a 0x3842a183af0566 0x19e05a80b701ae)))) (q (q (q (w 0x1dfc32180450011 0x19c1eb84450cbe 0x2d405b80e1037a 0xa1c1f5862880cf) (w 0xc7418080a1037e 0x35c0338005000e 0x29410f4067816a 0x1dfc3ea825d02ce)) (q (w 0x93c1d885db008a 0x6f42a180670756 0x19e05a80ad016e 0x11041ae88470c5d) (w 0x1c4c03380ad087e 0x1542bf40a1816a 0x2de1bb862f0156 0x42a06bc24d0e55))) (q (q (w 0x2dc0db87c3041e 0x284347843f0882 0x10e406b8543037a 0x2d43898067015a) (w 0x7c031846c8143 0x156432281a10032 0x37c05587d50292 0x1cc41d885db01ba)) (q (w 0x10e4050824f0882 0x2d4033871301ae 0xed40854019815a 0x240228249049a) (w 0x12043f883010252 0x138419881fa803f 0x7c1eb80d70e4a 0x12043b781bd0fe2))))))))) (q (q (q (q (q (q (q (q (w 0x2b405a80190e26 0x19f418887aa8033 0x2a4004401f8032 0x1462031c1ff0efe) (w 0x19e240839f0f3a 0xd7c25384030be9 0xf0a033c48100ce 0x17143f440a1904e)) (q (w 0x7401040ad81de 0xd341a884fc803b 0x2d622185588043 0xef205bc1b50fb9) (w 0x134206bc2c90712 0x1cc27a40dd8112 0x11c1ec40738616 0x37e0dd87da808f))) (q (q (w 0x7f40fd81250dd1 0x34406285f081c3 0x3ae3f5855881cb 0x16ca080c2f70705) (w 0x20b42164129879e 0x4f60c58558825b 0x4b20a0c24d0471 0x129a096c155029a)) (q (w 0x1eac181414d8b2a 0x152c414853282cf 0x68617b832c8303 0x10d20dac3930481) (w 0xa4c08041b7849a 0x6fe3eb84c48203 0x146c2c886d90b61 0xe0c14b883283b7)))) (q (q (q (w 0x9a41308391071e 0xbdc14984f30a26 0x3d602f80f4841f 0x85e32c875306d5) (w 0x71210fc3e9094d 0xdc432a40818102 0x90640285f5038b 0x85a129c1090919)) (q (w 0xa4c209421781f2 0x996149841684c3 0x3c407980970181 0x11c403e83048183) (w 0x18142074269846e 0x40608085648507 0x13f2143c6790b01 0x7a14bc33d0682))) (q (q (w 0x64a00fc68706be 0x28c0fb87670082 0xaa633b82388533 0xf3c195833b0c45) (w 0x6ac11542b384ce 0xb7e04685c48457 0x8e2173c65305cd 0x3e41e342f981b2)) (q (w 0xa341054303874e 0x6f43a4840904b2 0x18242cc420b8366 0x1664426853e860b) (w 0x61422243118b1e 0x1634159859a8637 0x1b8442042b38b3e 0x64c11684c5068a))))) (q (q (q (q (w 0x112c2288421032a 0x11f41c2834907e2 0xc4415982cd0d4a 0x110421e84430b0a) (w 0x7dc04386610ab2 0x2ac05181f30fb2 0x204a051c1bd0dd2 0xace3a986cd01f6)) (q (w 0x42c424817b0551 0x6f43a48087027e 0x160a154c1b303e6 0xc7622683118846) (w 0x19407d80c50a95 0xbdc2d840658a4e 0xae415d8417065a 0x19415581930292))) (q (q (w 0xb1c07780f300c2 0x99c0d040618896 0xc74188806080cb 0x7dc04385850b16) (w 0x1ba405580170fb2 0x28c0de874907e2 0x18615481b303e6 0x42c2fa81b70d89)) (q (w 0x686397840107fe 0x17620dbc3a3036d 0x12840a380ef031e 0xe8c31084c50d22) (w 0x39407742a9836e 0x6dc08582a90557 0x56c17c42a9895e 0xf0c050810b074e)))) (q (q (q (w 0x1ce412e8289080a 0x11141548369095a 0x6ec0de80610342 0x5c0fb80870366) (w 0x1ba40f980a3004a 0x5e33980870bca 0x961ac8363015d 0x3142aa876d0aa1)) (q (w 0x184062854e80c3 0x11f40d7406181de 0x4fc0ce84ad0676 0x16140bd810b0143) (w 0x64c0d981f30ce6 0x28e0fb801702c2 0x1a3c33e86a3035d 0x66426283850d96))) (q (q (w 0x284085820b02fa 0x64c05187b70e06 0xc0fb81b30886 0x5c0b0858503e6) (w 0x21c3388673037a 0x5c00180af0882 0xc5c18340a18376 0x68422185948343)) (q (w 0x2841af84ab095a 0xc05781f3037a 0x2862ac81bb002e 0x110c3a3847300c1) (w 0x6f40d183390532 0x5840508003010e 0x19cc2ac80170882 0x64c09f820a815f)))))) (q (q (q (q (q (w 0x6f43a484290886 0x19cc0fb81f30366 0x2ba0d0c01702c2 0x68400b80af8e06) (w 0x110405141af8ab2 0x10c01e82b68147 0x940f084bb0146 0x67425684a902e2)) (q (w 0xc0dd81bd027e 0x7cc11783190ce6 0x15640d081af002e 0x5840fb80870c16) (w 0x182012c559002e 0x68c12784430882 0x11cc2ac81a1010e 0x28401281bd0ff6))) (q (q (w 0x15640d080af03e6 0x11a00bc661002e 0x5740c1402582ca 0x10e16882c2807b) (w 0x11e09c821d0215 0x7f2030c2130bd9 0x5dc03c40a1802e 0x5dc023407981be)) (q (w 0x1fcc32840478c92 0x1c06f807b00f2 0x7fc023873080f3 0x1742023c1bd03f6) (w 0x11c03e860d07da 0x6f4002807903fe 0x15f41aa858680f3 0x161a051c5830b02)))) (q (q (q (w 0x2be2c185810eda 0x7e206fc1090f11 0x48410880a18142 0x57602885308273) (w 0x121a0b2c48108d1 0xe4c319417184b6 0x29612b80a482ef 0x9a2098c2590261)) (q (w 0x96417341838546 0x963828024833b 0x1c6a03bc49700ed 0x96c0ce41a1841a) (w 0x47608e8558833b 0xd5a0d7c1930889 0x70423841e1849e 0x4dc34a41f38602))) (q (q (w 0x1614356858a826f 0x1c60e5807083f3 0x72e2d0847d0b71 0x5fe403817f0d35) (w 0x82e29286f50ad9 0x160210ec2cd0b09 0xb84159425b8656 0xb940ce4269901a)) (q (w 0x1b343dd863105b6 0x16042e985888533 0xe7c3d742a38b0a 0x116a154c75d0746) (w 0x5ec0be82f70c3a 0x1ac411c85728567 0xacc1e786d9017e 0xe9c1c2817502f6))))) (q (q (q (q (w 0x15d2159c2a90eba 0x1b6405f80c70472 0xe9c0ba82b30aa2 0xace3ae838502f6) (w 0x13e4297819901d5 0x16a42d885b70526 0xacc0bd817d0f42 0x1d7415485f50806)) (q (w 0x3ac378857c81d7 0x1e841cf85f5050a 0x3ae3ae817b02fa 0x6662a286af0ab5) (w 0x6641f2860306f9 0x94095857d0ab2 0xa14220829b0de2 0xa3c25185f507fe))) (q (q (w 0xfc407583d90982 0xe140ba81050212 0x1e841d1839f074e 0x3ae3ae817b02fa) (w 0x5f4095c7a10b0d 0x16f43ae419982f6 0xa3c3078544851f 0x129c239875d074e)) (q (w 0x13ec299428f81d6 0xa3c030875d074e 0x1d740cc85bd01d6 0x1d741c286bc80c3) (w 0x8d417b86d6851f 0xe9c0ba828f0a8e 0x1d7407584a708e6 0x15f40cc806102f6)))) (q (q (q (w 0x1c42382d480c3 0x1bac1d1829b0882 0x9bc13883a7070a 0x1e8403086f10bea) (w 0xe7c0ba817b02fa 0x124426040078eba 0x5ec3ae839f000e 0x1d7400c810902fa)) (q (w 0x2f40ee80b880c3 0x2f61d380ac8173 0x3ae02f86dd0301 0x15920bac4810c99) (w 0xb1c1e5418184ca 0x7760ba810a8333 0x9942c8881d0b61 0x986130858284df))) (q (q (w 0x7c41f7804d035d 0xa24140828b01e2 0xf6c36283690786 0x10cc0be871d036e) (w 0x5e411a8239017e 0x20ea0d7c24d098a 0x904075419d833a 0x9ba075c5590a82)) (q (w 0x17422f82fb0c3e 0x161422580f109da 0x1f4c07581850886 0x4140ce8009005e) (w 0x1084239822102d2 0x2fc11a81a30ec2 0x10cc38e81790472 0xb1c248824d098a))))))) (q (q (q (q (q (q (w 0x12fc0d786190786 0x1b6c3ab402f8212 0x12fc08481af005e 0x13140bc8239017e) (w 0x9414d402f849a 0x9340db843102be 0xda4003803c804b 0x36412681b7007e)) (q (w 0x11143f1815b0472 0xe9c12681090f02 0x76a01ec025005e 0x64c3e381f7004e) (w 0x2fc11a8385088a 0xc1c1cd82390082 0x5f40bc839f0ec2 0xbc1d38025007a))) (q (q (w 0x18c43854027849a 0x1b64373845e807b 0x11cc1c2824d05ee 0x164201fc57d005e) (w 0x8e405f86d90a36 0xe14126803f0bd2 0x962c3802f004a 0x9c012803d0be9)) (q (w 0xbb2012c02f036e 0x1c1cf85f505b2 0x94247843306d2 0x1e12681b7005e) (w 0x1cc403c8179037d 0x93400385db008a 0x1494345862a800f 0x143cb40258b0a)))) (q (q (q (w 0x53c02c84c8804f 0xf604a81a8805f 0xfe14e82a50825 0x10609a812f07c5) (w 0x201c27081750731 0xbfc1ad833480b3 0x4d62f384aa81d7 0x16120a7c7a30ac9)) (q (w 0x142c1fe415f8872 0x5e63c382c482eb 0x57a0acc4e502b1 0x5fc02c415f87e6) (w 0x160c149817882fb 0x6761f9884a82f3 0x11a0d4c0050f35 0x19443ff807f00f6))) (q (q (w 0xf5433f407b837a 0x6de178867c835f 0x176a0dfc21f0665 0x3ec14c41db849e) (w 0xe1c16584fc83e3 0x35c01083bb077e 0x3bc037838283ef 0x374010421f8196)) (q (w 0x37612f80428043 0x1182137c0c70a91 0x131c26f81a705ea 0x10b4269850d0a1e) (w 0x440b981330892 0x6340c3827b006a 0xf3c20c82a10f7a 0x63623a86de830f))))) (q (q (q (q (w 0x17da00cc0190b0d 0xe242fd41a7879e 0x1dc42c34271870e 0xa2e02885208503) (w 0x161a147c08d0a71 0xf3422c829988e2 0x13c4121429b85de 0x17bc2c3424389b6)) (q (w 0x14602886988543 0x161a152c4b90b0d 0x6342c24027804e 0x20fa0c6c58b0b06) (w 0xa1c2c242a98196 0x6e60dc8586850f 0x161a159c46b0b0d 0x115c18342b78bbe))) (q (q (w 0xb0e24085868577 0x161a172c2ff0b0d 0x6f42c342e788ca 0xbb62418586837b) (w 0x18620e0c1c10b0d 0x115c31b42f188ae 0xbe6328858685eb 0x161a17dc69b0b0d)) (q (w 0x1acc2c342ff8c8a 0x5c60b885868603 0x161a183c4570de1 0x1b0c2c343118766) (w 0xc8622b8708863b 0x161a198c5190b0d 0x115c1ba43338ebe 0xcf627485868673)))) (q (q (q (w 0x161a1a0c5ff0b0d 0x17842c343458f22 0xd3624a85868693 0x161a1a8c457091d) (w 0x197c2c343558faa 0xd6e2ed858686af 0x161a1aec4570e81 0x12242c343658fce)) (q (w 0xdc63ff858686d7 0x1c7a09dc4570275 0x115c13e437588ae 0x4c6098858684fb) (w 0xe7200ec4570039 0x115c16a437788ae 0x34e069858685ab 0x161a1c4c5930b0d))) (q (q (w 0x1142c3407d80fa 0x7d60fa8586808b 0x1cba0dac1b50b0d 0x19242c3438f88ae) (w 0x59e22b81668723 0x161a0b2c1650b0d 0x19c2c343998c02 0xe6e22b876480cf)) (q (w 0x161a0c1c1830b0d 0x115c051439d8e62 0x2be22b80ae8147 0x1c02023c0470b0d) (w 0x1e42c3439f88ae 0x37e22b80de80f3 0x161a0bfc17f0b0d 0x115c141405980b2)))))) (q (q (q (q (q (w 0x7860f085868507 0x161a0eec1dd0b0d 0x76c2c341f383e6 0x6a622b81a883b7) (w 0x161a0bec17d0b0d 0x115c0e340eb81d6 0x20622b8080838f 0x161a09ac1350b0d)) (q (w 0x1ec2c341af835e 0x4f62e0813c80f7 0xe862b6868d0b05 0x51a1d2c4d90575) (w 0x24c2c043a98056 0xcf423382388757 0xe4e1c9851a867b 0x6821d6c3cf0829))) (q (q (w 0x6ac0574107820e 0x212c2ae41a18aba 0x1ff21d8c5810b06 0xabc26243b381f6) (w 0x1622181c24f0606 0x14921dac3bb0686 0xb1c1678455033e 0x1562167c403077a)) (q (w 0x66e0ca819b0abe 0xd42171c2e30e59 0xb74205435184a2 0x203a16ec3af0d1e) (w 0x15fa1d7c2510866 0xebc3768433059e 0xd44167c7c5070a 0x209400c857c86a3)))) (q (q (q (w 0x13141c283a70afe 0x1624128843306a2 0x1fe42c04251859e 0xdbc0a48374859f) (w 0x160c12683cf0b06 0x4240f184390ada 0x93436484c486a3 0xd442b985a50a9e)) (q (w 0xd4612884330872 0x10e426084730341 0x78c063861b047e 0x9442a483510866) (w 0xcec09a40c78876 0xe14161879d0776 0x944137413582fe 0x156411485dc84df))) (q (q (w 0x9be1378229887a 0x1494188819f05b9 0x21143c2824d098a 0x10cc082856d0afe) (w 0x9bc06382510f3a 0x641da857c85bb 0x93409a857086a3 0x78c13782dd0256)) (q (w 0x5fa09ac0c70866 0xf94358426f80ce 0xfc400c82290afa 0xb6421e84550ab2) (w 0x10cc18082510876 0x1492114c0c7026a 0x8a40cf85810336 0xa3422a419b8876))))) (q (q (q (q (w 0x5ec16c84b30816 0xc04082819b098a 0x31c09a826f0866 0x5ee1bc856c820b) (w 0x60a0afc15f0935 0x68c1f8845500c2 0x127419d81e90936 0x160408a815f07ae)) (q (w 0x15b412684c108e6 0x5ec21d843d0ab2 0x10cc18082d9020a 0x1492082c0c7026a) (w 0x414313824109ee 0x10f42ac82510a92 0x162409a80c704de 0x416063813504de))) (q (q (w 0x1774206805302f1 0xfc4171845500c2 0x162424e849b0676 0x10ec21e855908e6) (w 0x130418f82d90bea 0x41411f812b098a 0x90a029c0c70866 0x13c2c485d5040a)) (q (w 0x73c31382410a4a 0x12bc21e855900a6 0x8fc063812b02d2 0xd42027c433020a) (w 0x1314027857f070a 0x10cc082823f0256 0xe3c2c0404f818e 0xfc409e804307be)))) (q (q (q (w 0x1564223868b08a2 0xbc2021c52505a2 0x13ac2d04053894a 0x31e0c6858880c3) (w 0x6a2082c0190789 0x65c2af40ab8156 0x4f615d8018826b 0x57e19d838502f9)) (q (w 0x42410680230141 0x42630683488047 0x8c09cc1390215 0xf1c10b82e88047) (w 0xe9c32582410606 0x3a407c808282f3 0x33c078408381ce 0x22406140e980ae))) (q (q (w 0x3cc06586f28187 0x7dc07480c301de 0x5ee2bf85390187 0x60e20686390831) (w 0x3d20c6c2db0d0d 0x4842ac82ff010e 0xd5409c810b0212 0x76c123824b1072)) (q (w 0x15f207ac0bf06b6 0xc403841098506 0x19a433d81ef0fda 0xf8413c84988243) (w 0x127c27a413987f2 0xb141be83830062 0xbdc1a3833f0522 0x66e4018270832f)))))))) (q (q (q (q (q (q (q (w 0xefc1dd82cb01d2 0x9c413c8792833f 0x83c2d641db8772 0x83e3f2874a840b) (w 0x85e08587c90f4d 0x8a607884411045 0x152121c3cf0b5d 0xf1a093c1270bf2)) (q (w 0xe42123c7bb0746 0x77c02940f581ea 0x4f609e878a80a7 0x83c1f8810d0f79) (w 0x1be430341df895a 0x5bc30f420f8c2e 0x5be149836f0826 0xc9437b849f052d))) (q (q (w 0x1442924095812a 0x1332125c5810b0a 0x61c1d642519006 0x3a4336819a84df) (w 0xbcc1a784f48337 0xeec1de829d006a 0xe3407886570d6a 0xb0414f83bc806b)) (q (w 0x50c1c742838592 0x22426741438246 0x17413582c48113 0x346068856c851b) (w 0x9e4138c4c704e1 0xdec15f82c10022 0x135a13cc0e90196 0xd2c2fd42918996)))) (q (q (q (w 0x67e0748803033e 0xf1400c83210ea5 0x1fc15d429d8c62 0xa7e1b3817c80ff) (w 0x1eea0c9c1930ab1 0x10bc17d429d853a 0xb060cf80ee857f 0x1062162c05d0191)) (q (w 0x156216cc0370072 0x34436c415b82b6 0x7bc0d1829a85bb 0x1dd214dc1150362) (w 0x27c02b80f10072 0x26424f82cb0d26 0x99c19583bb077e 0x10a165c32f013f))) (q (q (w 0x4342c2852501ba 0x10e2ac868b0316 0x17c06ec67b0ab9 0xbc604d806485c7) (w 0x402171c2e30af9 0x134428441018cd2 0x14428f42f387a6 0xef415c838085ef)) (q (w 0xbee336819e8573 0x131a180c80303b5 0x15942fd8293043e 0x904147430381d2) (w 0x5762b4815d063f 0xc96068865d0169 0xa5c164c2c906d9 0xc24077805d0192))))) (q (q (q (q (w 0x90429240c981e6 0x32604d80c88613 0x3ba195c825102d 0x1342162c0f3058a) (w 0xb1616280970122 0x157419fc28f0ccd 0x6a60d48558868f 0x4b203bc0ab00ed)) (q (w 0xdbc10f841300ba 0x104c32b82a70baa 0x434100820e825b 0x18a416a83770cb6) (w 0xd3c21540ab8156 0xb3423e86a50696 0xfc212844a841f 0xd261b0857c807f))) (q (q (w 0x5b407782510411 0x104c1d6803b0446 0x222104c1cf0082 0x5b407781030116) (w 0xeb4104803b0446 0xee0e780410826 0xeaa020c63904c1 0x15b4020812d0822)) (q (w 0x160c1928639088e 0x34411440418872 0x156403b855c8113 0x17c3c3866d033e) (w 0xfcc31c8583007e 0x3bc2c282870b02 0x1de31c80d101e2 0xc2c055828f0605)))) (q (q (q (w 0x98c28d85590482 0x17c3c3820b081e 0xfcc1f18015007e 0x3bc04380f10b02) (w 0x15fc31c858301a2 0x22431c828700ee 0x16242c580410b0a 0x124c2b64015864a)) (q (w 0x1f3c211803a807f 0x160c01f8585018e 0x16042b680890c72 0x5423a84af064a) (w 0x9e435240158b12 0x1c3201fc2cd0077 0x1061c586750676 0x9c203bc2b90ba9))) (q (q (w 0x1dc02b866d00de 0x17142ea800d081e 0x2242b680d10b12 0x2ae40285388117) (w 0x134428082fd011e 0x15c037830b070a 0x344105840f0a36 0x17142ea800d0b06)) (q (w 0x22c2bf808f8ada 0x65a00ac0150112 0x99c15480650132 0x122c12e40898e52) (w 0x26600c829e8117 0x15ba02ec05d1011 0x83405b412d84d6 0x9e0548026816f)))))) (q (q (q (q (q (w 0x65e15f835902f9 0x95439c827702cd 0xa5c04f419f866a 0x73e169830e813f) (w 0x912104c0410b59 0x13bc28a847f006a 0x55422e880303a6 0x6ac11583cf02da)) (q (w 0x3bc04b80910c36 0x3cc0088606806b 0x20d208cc0970232 0x6943084155869e) (w 0x3cc0f7805b035a 0x7bc03881ec82db 0xc6018811500b6 0xdc0b584cf02b1))) (q (q (w 0x25c07684c90a76 0xe43b940378122 0x3ca01cc05701e2 0x15ca018c0ef0062) (w 0x26c1a4405780ca 0x61c30a405b851e 0x1841a1863c80e3 0x1c43d640618656)) (q (w 0x76c26e826c80e3 0x27414d832c82b3 0x6c4017803d05e6 0xbe206811504ce) (w 0xf623e815f0779 0x2761a081c302c9 0x15620afc1630ab1 0x47c2ac4125824a)))) (q (q (q (w 0x5860b08558823f 0x15620b1c1910ab1 0x18342ac4187831e 0x6460c2863e831f) (w 0x15620d6c7990ab1 0x1dfc2ac41b1868a 0x74e3e885588387 0x15620f6c7e30ab1)) (q (w 0x61402441f583ea 0x18e03185588093 0xca2070c0e10ab1 0xe242ac4223830a) (w 0x7860f085588453 0x1562115c4670ab1 0x49c2ac4245867a 0x10e0c28042824f))) (q (q (w 0x22e1ff808b0955 0x12b425587110b29 0x65e00c8196830b 0x25410081850af9) (w 0x1a940f481ef0676 0x8740d5811508fa 0x15b42c0857f0b0a 0x15b40178580812b)) (q (w 0x175c04a81970afa 0xb4435f402f802a 0x7bc18f8524812b 0x16042c28115026a) (w 0x175c017856d0356 0xe641f882ce826b 0xa0406a83cd06d2 0xbc2eb81350586))))) (q (q (q (q (w 0x15fa017c01503c6 0x4d601780d583f2 0xd7c0f880950a49 0x61607d8268812b) (w 0x152404a857d0496 0x15b40d58135044e 0x54017858b0b0a 0x16c082857c832f)) (q (w 0x191c14e41058136 0x152402d857d0bd6 0x6d42e2847b0a72 0xbc1db858b05be) (w 0xbe2b68135032e 0xa3c08280fd0415 0x344020405b8ef2 0x15fc064858a820b))) (q (q (w 0x162c1c580768193 0x4d62bf807781a2 0xbe21f8439005d 0x22e1b1808b0959) (w 0xd20cbc0390589 0x16042bf858301a2 0xd62b684af005e 0x169209ac56d026a)) (q (w 0x166c2d785b3041e 0x7e612185a6836b 0x173a0a6c35f0299 0x19e4089847704c6) (w 0xbbc186814d0b12 0x11842398427084a 0x18e40d082610146 0x78c2c085850b06)))) (q (q (q (w 0xbc09a856d0356 0x5360d38582826b 0x6862c0858b0b0a 0xe8209ac0b50269) (w 0xbc09a856d0356 0x69e1b983c8826b 0x78c1a087a50139 0x540c78135005e)) (q (w 0x161410e803c841f 0x15fc09a8015007b 0xe5413f84fc844f 0x1a9439382c9032e) (w 0x160c2c2856d08fa 0xbc113857f0b16 0x15b40bb8548832f 0x5de017858b0b06))) (q (q (w 0xdcc0bb83b30415 0x5de0cb8015041e 0x5dc29c82df0ad9 0x5dc09a805a82ef) (w 0x4d627f805b832e 0x18e40a8811500e1 0xd92038c5830b02 0x75c0ea812b08a6)) (q (w 0xf5c01a8341013a 0x5402d802f03c6 0x4d201ac05b0876 0x15b4257802f00e2) (w 0xd040ec809c82a3 0x78c1eb815100ce 0xd400a805b005e 0x1eb201ac05b0876))))))) (q (q (q (q (q (q (w 0x18e403882250962 0x15b40d58583015e 0x15f2033c135005e 0x15fc2c581050192) (w 0x23a01ac56d006a 0x10ec01a8067005e 0x1dc2b6402f80b6 0xfd40e740358afe)) (q (w 0x1d643c5817c80b7 0xbe017855c80cf 0xcec12f83370af9 0x11f441085fd010e) (w 0x874038c05f0ef2 0x175c2c280778afe 0x49c0ef81c6813b 0x8429c82130d02))) (q (q (w 0x3c4043800d0352 0xcec00a80d101de 0x1bec01c80b50b02 0x2d431c83bf077a) (w 0x1c410e85830b0a 0xbc2c2857f043a 0xf401a4021813a 0x8601080150afe)) (q (w 0x9f201ac6a10ad5 0xddc12f810d0bae 0xbc1af8295066e 0xbd201ec021002a) (w 0x7c432983a50b2a 0x1c6010835f015a 0xaec0db80bd0d0d 0x21c05480710e72)))) (q (q (q (w 0x541af802f007a 0x4ec0fe403d8042 0x148c10982410bf2 0x15c02880870a6e) (w 0xe1405540578afa 0x8406882dd0c9e 0x14aa038c03d0afa 0x1c42eb80510a0a)) (q (w 0x15f4010802f00ae 0x16142c08015007a 0x4c400c818c802b 0x842eb808e805f) (w 0x20c405a8831002a 0x59200ac83109fe 0x3f40d3402180ce 0x1461108014807b))) (q (q (w 0x1a9415e80c1072d 0x60c2a482870cda 0x15742c2857f0c72 0x139c0ab40578b12) (w 0xa8c225839702e6 0xe40aa83f30d4a 0x160410e80570a92 0x1442c485850afe)) (q (w 0x1c60d9801480af 0x52047c1b90029 0x57c00a409d8492 0x2ae15b80148153) (w 0x52056c2330029 0x8d400a40bd845e 0x32611c80148183 0x52068c23b0029))))) (q (q (q (q (w 0x93c00a40fd846e 0x49e11e8014820b 0x52098c1bd0029 0x58400a413582b6) (w 0x5460e080148277 0x520abc1bb0029 0x93400a415b845a 0x586118801482bf)) (q (w 0x520b9c2f90029 0xa9400a417785fe 0x6363b080148307 0x187a0cbc3330029) (w 0x1f2400a41a780a2 0x6ae1ab80148353 0x520d9c7df0029 0x7b400a41b98fc2))) (q (q (w 0x6f618c80148377 0x52069c0d30029 0x7d400a4045808a 0x71e28e80148383) (w 0x520e7c3910029 0x88c00a40e181c2 0x75e1ce801483ab 0x52050c0a10029)) (q (w 0x11c00a4017802e 0x7661cf8014808f 0x5206fc0df0029 0x7cc00a4007800e) (w 0x6028800083bf 0x5203dc07b0029 0x78400a41ed8452 0x7ce115801483c3)))) (q (q (q (w 0x520fac2450029 0x5e400a40238046 0x3d607a801482f3 0x52090c0510241) (w 0x85c00a41418282 0x5603c801483fb 0xda03cc05102dd 0x144018403780a2)) (q (w 0x5ac10e844e8063 0x53c2304051884e 0x1b6048806d00de 0x1882028c051034d) (w 0x1be161834102b6 0x282048c15f03f9 0x16aa0a7c211023a 0xeac0da41298252))) (q (q (w 0x175c0a4816f895e 0x41402b81b483fb 0x12bc2eb81fd0192 0x15c2eb81a080af) (w 0x29e08280a680af 0x74401f80d70581 0x4160aa855d0b02 0xcec1a1867f0af9)) (q (w 0x3f43c682e708fa 0x2a409d80a703ea 0x3ba02bc0570b0a 0xe401f86a50602) (w 0x15c2dc85690396 0x15fc05484af036a 0x29e053858480af 0x15e2bf80570192)))))) (q (q (q (q (q (w 0x6c60ad86410361 0x35201ac7b90069 0x5bc0d0405780ae 0x18820b7c1490152) (w 0x29c0c680c10736 0x6842eb816f01be 0x12bc08240a78bae 0xe418040df8b0a)) (q (w 0x15a40e580ef0d4a 0x12bc0da858501be 0x15c05f85d7014e 0x1040cd8352814f) (w 0x1042df40df81de 0xd4030857d01be 0x15c05f85d7014e 0xec23e40578afe))) (q (q (w 0x1742b3403b859a 0xec0fc85af00f2 0x1862eb80cb019e 0x11f41c3833b033d) (w 0x3c419184970572 0x29e41b80ef010e 0x3a40fc80790b5d 0x1b400680c3014e)) (q (w 0x175c03080ef01e2 0x169c178856680c3 0x15f41658101007e 0x16201fc5d700c2) (w 0x161400c817f0d56 0xd040b2815100ce 0x15c2eb83d7007e 0xcd439c807e807f)))) (q (q (q (w 0x16610f807880af 0x1a9410f84c703b5 0x14f423e80e900ba 0xd42c286ad0b6a) (w 0x13fc2bf803f0bae 0x14f41e78058806b 0xfe07485ad0b6a 0x24c01c821f00a1)) (q (w 0x15400585850526 0xb341a1815880a3 0x14419782930d4a 0x162028c58502aa) (w 0x14409482930072 0x2e02a800b0b0a 0x1a9201cc4af036a 0xe400580519082))) (q (q (w 0x175c01a84ff0b0a 0xe614680788017 0xc14149821f01d2 0x2c02ac5990b36) (w 0x7b4320400b8bae 0x70c0138009008a 0x4c403d81ab063a 0xd42eb83d70016)) (q (w 0x3bc04380568017 0x4d401181f2808b 0x3bc05f812680b3 0x1d1a00bc087002e) (w 0x5040c9805700a6 0x49400e809101c2 0x5c16a80030046 0xe2eb814f00b2))))) (q (q (q (q (w 0x5e085815f0375 0xe0a781070006 0x19404f82a90ded 0x164416680d704ce) (w 0x2fc08440538b4a 0x502030c1bd00af 0x184004802300ae 0x175c0a7801700b2)) (q (w 0xfa001c003020e 0xb342fb879304d6 0x82200bc051079e 0x131a00bc0170076) (w 0x1e540ed821f0022 0xa4c3c980e90d4a 0x5c02982cd08fa 0x2c2eb85850006))) (q (q (w 0xf3c01c4003806a 0x13fc00140118526 0x5e07480108007 0xc02a4039843e) (w 0x15341bf40038bae 0x1640e780f5017e 0x1ec0b9802705de 0x4c42eb83d70682)) (q (w 0xe01a800b0006 0x2e27f813500dd 0xd72013c6410565 0xeac2c1403582b6) (w 0x1462eb8149007f 0x1a42c080170b05 0x14e2eb805103b2 0x152202ac1d30301)))) (q (q (q (w 0x77c2be855d0d82 0x6e202bc1f303c2 0x3942074061811e 0x12bc0ad829905de) (w 0x86c1d480fe80cf 0xd8420382470106 0x1a4412b82af056a 0x19c3c684c50166)) (q (w 0x19e00283d70032 0x1572037c24b0af9 0x1bc12083130d06 0x19c2be83710346) (w 0x15c08f80050276 0x42c00180a907ae 0x61c09a805300c2 0x26c02e812080af))) (q (q (w 0x18618e81b080bb 0x18202ac0550ad5 0x18609d81f50156 0xf0a033c15b004d) (w 0xa3c1b0874f0d9e 0x103a03cc0f3010e 0x51c10081eb01da 0xcfc052802d080e)) (q (w 0x47c054800300f2 0x70407e81a300aa 0x6bc17782e500ce 0x1840a480190b0a) (w 0x14c05483d700ae 0x51c0e28406805b 0x42c01582010626 0x68c047806f0d06)))))))))) (q (q (q (q (w 0x4d402e810d06e2 0x15f400280a907ae 0x184016858500aa 0xf5c0a480530006) (w 0x162a002c0a900ae 0x16142c4858105ae 0x15c00281950b06 0x3742be40058152)) (q (w 0x1627f80048057 0x160c1a386d10611 0x5ac0d3402d8b0a 0xa4c13282eb043e) (w 0x160c07481190846 0x15742c285810b16 0x162400185d7005a 0x13fc00281270346))) (q (q (w 0x160c0198010800b 0x1b42eb803f0b02 0x2fc2eb80ef01e2 0x2e41a64011800a) (w 0x1d3c07c801b02f2 0x3bc043828f06c2 0x77c06c81f30aba 0x6e056813b017e)) (q (w 0xb62be86690ab9 0xf5c00880030036 0x6e2eb8005017e 0xce14c82ef081d) (w 0xd842ae82070a71 0x11cc17383350676 0x57401980bd0986 0x3bc04380f10032)))) (q (q (w 0x9c0604033817e 0x15607c83c4804f 0x9d405d82190359 0x23c02a883b010a) (w 0xd843a780eb004e 0x134019855d051e 0xc07780f1010e 0x6400d8005017e)) (q (w 0x442eb83d703be 0x1600280bf005a 0x13414588010325 0x462ae828f01e6) (w 0x3bc078828f0515 0xdc02d005e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1992482575180009390086),(1,15436873774),(2,136354878373934),(3,139103321907373),(5,76473745623140571752054830),(8,55012618812075082412081198),(10,12282126450),(11,517972787932282898),(12,14832820338),(13,616566683599811938538557947930),(14,118207097659507),(15,9187514500331140153544),(16,9335174021863424802930),(17,136901479989383),(18,1080943083795603503),(19,76171477238712273909137522),(21,14362787854),(22,14362787866),(23,75264487744117670493167730),(24,513466986060439574),(26,5132063720527541229725601855004787),(27,3911173644627768205335),(28,517972787932512302),(29,7584096283),(30,1121520016233275537),(31,128658296430634),(32,118205889388570),(33,1080943083124023310),(34,5132066196407472388682938630168602),(35,100615649935474),(36,8633846428353745231919),(37,968356389431484490),(39,139104395567159),(40,126455313752110),(41,1035927980189048878),(44,1121496924006006830),(45,20771621605576233811004318953591480401),(49,7932924208294592069678),(50,63228831522838),(51,76171477238712274647343218),(54,8634112154473641205779),(56,12282405043),(57,28110587807869520008265734),(59,131956428644399),(61,124259176734834),(62,124255217016946),(64,950359589014364275),(68,66528171843671),(69,9335174024611533095065),(74,1121520016703070321),(76,1139547609352052850),(78,16980091061),(80,136901547188390),(81,1053968771004129330),(86,12013887643),(87,1053968764427460658),(88,117659959230615),(90,1892398),(91,1121514516997644435),(96,12617924778),(99,9298276037814301646908),(100,12617859226),(102,27179311110),(104,103366039781530),(105,9298276030114297864306),(106,16913400032),(114,12684591131),(122,100616723734642),(129,222104838832168),(131,9335174029561080242357),(132,128657222688794),(136,31131758528153741401669642),(137,544992186337779753),(142,100616656707630),(147,11946770586),(148,9150639029324633497699),(149,1139547610761625714),(150,56629815271431),(152,12282388594),(154,11611234350),(155,100617193595030),(156,544999333499256905),(157,11476754478),(158,121510263677074),(161,8523287576497140080755),(166,1053911039999877223),(167,136901479964718),(168,12013690994),(171,12282388627),(175,16980091053),(176,12684976283),(177,11476983854),(178,1139547610090717298),(179,8486475167988299923571),(182,284758549830665695489943715862),(184,9335133493865563725938),(186,15053083657681976754216),(187,100616455241842),(188,1139534411521564825),(189,1835160),(190,1139547609688113266),(191,1139547609687761010),(193,93468824330354),(194,136904298438801),(199,1859630),(200,8486326530504804843567),(201,792727004046802990),(203,136904365744242),(204,1013430876934242385),(206,36574249303445074409349167),(208,1135039063198056563),(212,100617327837352),(217,1040432681274671254),(219,1035946675981140177),(220,139100369076378),(223,75264635322574959376261330),(224,846769099258085422),(227,1135006074090520730),(231,100616723710066),(234,1053945678844493871),(235,103366375194738),(238,9335174016363585175666),(248,123709487816849),(249,94018043166766),(251,27381211161),(258,9298194904293009309783),(266,1121530463137374361),(288,139103321661585),(296,2029376059480614297610),(297,9335174029561348718773),(301,126449743486998),(306,7248633898),(311,307043890308155370335036063782),(318,1053968764359983142),(321,6510190606),(324,136903225057464),(328,25993897478173524536410118),(332,124258908258418),(336,1139547609016713330),(341,12684591126),(353,139104933027954),(362,8486470630299449475187),(364,58830448975883),(365,123709286916241),(369,14362787887),(371,134704335839346),(374,136905641074802),(379,5756032731473041350684),(381,544988886326501399),(387,972895731240714355),(392,124259646742642),(397,131957100691503),(398,124259109585010),(400,118211527385203),(403,7181221935),(408,1099002568255373426),(412,9298280537015010918515),(416,1139547610090455154),(433,136903761952921),(437,1139534962821079154),(457,68726657622042),(460,1139547610493419634),(469,126451555590186),(472,8634112154473641869359),(499,58830785011759),(574,7584096344),(612,463901001343385614),(615,222652312666118),(616,224851335921670),(635,3154354193),(639,1974318),(648,563013732679901276),(651,1121523315305160857),(666,117659959230487),(669,463901001410535438),(681,131951865233435),(739,1121514516997619865),(742,544999334170386520),(747,1925166),(753,118211527385238),(762,139103322218696),(766,62128917241870),(777,563016481593065532),(784,9335151511563211866284),(796,128658296430691),(797,9187577558973267247304),(814,385050),(818,101708516966422),(829,5838921742),(834,75264635363109005894017224),(835,1121520017039089872),(837,131951059410991),(840,130307229155533),(848,8389402704),(864,5838921757),(867,8389484573),(874,517959591913914374),(877,1237018),(878,237582),(881,118207567044691),(892,118207567044679),(895,4612231017211802509404),(925,1121530462131069129),(938,1013428677374443677),(940,119311374639250),(955,56630687957006),(956,385046),(957,3691372569),(963,15436791879),(970,7181303822),(975,9298172441827256565916),(984,517972787932479526),(990,517972787999858726),(1029,123314861323729655803740198),(1034,16912228440),(1039,98412129615927),(1040,5369282607),(1044,5838856217),(1047,136904768684089),(1053,10470252679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563551,get4 s2563551 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563551 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xce1908167036d 0x6dc01983170d09 0xc1a019c35f0642 0x1a1c12c8339050a) (w 0x7e1af8033003e 0xce03282050b49 0xb405f835f0089 0x14c05f80050006)) (q (w 0x11400f802c808b 0x140018053017e 0x60c09e404589fe 0x2c0b2817102fa) (w 0x2e0c785d709fe 0x1a12029c095038d 0xb9c02940558e76 0x161434381b700aa))) (q (q (w 0xbb431d40538032 0xcb202ac2db05c2 0x15e14c82ef0f0e 0x7ca02ec2f70aa5) (w 0x4fc05880110052 0x10240a280f904e6 0x138c08d805d0512 0x3c10080cd095a)) (q (w 0x7bc0f5810d025e 0x15402b81a302a2 0x1b0402683c50786 0xac01680ed0aba) (w 0x65c00580530afa 0x1402284ff031e 0x1994144400f8006 0xab402b82e90346)))) (q (q (q (w 0x14442a8401180aa 0x7aa014c5530aae 0x7040d18405105e 0xa43aa80e300ae) (w 0xcc423980110792 0x1b0400783850622 0xac01680ed0aba 0x65c27f80530afa)) (q (w 0x11400585d7031e 0x96a005c003000a 0xd7c1b9857d0a6a 0x20ec13a400f8676) (w 0x1a1c19b85e301f2 0x3bc00c8087078a 0x2c05f802d0036 0x1402284ff001e))) (q (q (w 0xe4c2c540058006 0x49a005c5830a92 0xd4098400f8352 0xfc03d401180e2) (w 0x6e4085811d00c6 0x175c00283d70022 0x4609d81350292 0x4c40eb831d00cd)) (q (w 0x175c1eb800500a2 0x21c15540118022 0x4dc00e81928037 0x28c08e801b05aa) (w 0x49c0d181570352 0xc25780070192 0x175c0028011039e 0x6c0d081ce8037))))) (q (q (q (q (w 0x4600285d70022 0xcc2c880170b1d 0x41c05b81fb010e 0x6a40348015041a) (w 0x175c09a80590216 0x3a00ac005029e 0x540e781a1000e 0x140018011029e)) (q (w 0xe2007c4ff0bae 0x462c085830526 0xe041bf82770da9 0x173200bc3850bea) (w 0x1a442d985a50676 0x6e210843704ca 0x5c078800d01dd 0x52405f801b098a))) (q (q (w 0x175c31084730b0a 0xc0078161026a 0x1ec0b18062801b 0x175c1eb8005001a) (w 0x3600780ad0276 0x144069807d0011 0x175c1eb8005001a 0x2627f800f0276)) (q (w 0x5da006c5d70021 0x47408540118db6 0x1c006836b0022 0x3c05f83d70006) (w 0x684006c5d7000a 0xc7401340118bae 0x1400680110262 0x2600485d707ae)))) (q (q (q (w 0x304006c09d0215 0x13fc0044011800e 0x4200ac0150013 0x2400a81a1029e) (w 0x462eb80050006 0x171c01780ff0f3d 0xc7407a807b06be 0x175c1eb80110682)) (q (w 0x5400280090006 0x1c00f81088023 0x175c00881310352 0x53c001800f017e) (w 0x2d427f80050012 0x1524062800a8007 0x2601b80f0800b 0x1de402f85810aba))) (q (q (w 0x2600480f28017 0xc005c40d0015 0x15740ce8582801f 0x3c2c285810b12) (w 0xd9c19b40118006 0x23404d85390afa 0x97c137816d010e 0x160c1d8827d07ee)) (q (w 0x16042ae8115001e 0x161400184af0022 0x16040a6858a8023 0xc00885850016) (w 0x7a2008c4390017 0x40a00ac1a50406 0x52c1e784cf0226 0x24036809702a6)))))) (q (q (q (q (q (w 0x45400a80f30992 0x54c268880a802b 0x132403680970266 0x4541f180f30a76) (w 0x5602f8014802f 0x4a42d9805f002d 0xc2c08447002a 0x12d41538072802b)) (q (w 0x1d400081cd0c26 0x45c00987b08003 0x3cc07882d90002 0x5a000c13908ba) (w 0x111c02f8009079e 0xbbc22d4009892e 0x4cc2688174802f 0x1ef40c5801304f6))) (q (q (w 0x43c12840138f62 0x62c079814b02a6 0x2400a401b8312 0xc2c080110016) (w 0x17c00140098aba 0x90401d857e8017 0x23429c85850023 0x3cc001868b01e2)) (q (w 0x34200ac0030316 0x145c040810b02be 0x127200ec367066a 0x162423b845f0dc6) (w 0x6c0a481c9003a 0x3c405f80870312 0x23429c809b0afa 0x44345401b81e6)))) (q (q (q (w 0x23429c85850036 0x79c0f280f10006 0x462c180f3002a 0xc00ac25f064d) (w 0x2c21d80108037 0x2421f855d0012 0x463bc80028017 0x35436e80950a91)) (q (w 0x3cc04d857d0b0a 0xcd41e88016803b 0x11d406683610a0e 0x162c2c4853901aa) (w 0x26c04b80f10afa 0xf740798087011a 0x24005801d081a 0x5e001805f0872))) (q (q (w 0x14e41b38015066d 0x19ec2be80030b06 0x5c0798087011a 0x32200ac00300be) (w 0x3dc00ec0e70092 0x8fc1c280db0a92 0x14e401280c70dfe 0x2fc2c485830b0a)) (q (w 0x3c4079808d0b16 0x2c00a805f0006 0x2421d80170006 0x21c37c40098aba) (w 0xb343bc847d1042 0x84409180a08017 0x1614005857e802b 0x7dc148400b8006))))) (q (q (q (q (w 0x5e03580cf09a2 0x10c36e81f10a91 0x2e005800300be 0x17c2bf85fd0af9) (w 0x7e00580030b0a 0x1ddc29c82c70079 0x17c2be80431052 0x10fc00580030b02)) (q (w 0x2242be401f803e 0x2c00f85810b12 0x1dc001400b887e 0x340ea401f8b0a) (w 0x1522006c0070352 0x942c181850d8e 0xc00a800d0b16 0x24005801f0b06))) (q (q (w 0x5600580030636 0x3400d81430365 0x21c2c1801f000e 0x2c00180090ef2) (w 0x152407d801c801b 0x1bfc11f838501b6 0x2fc006858b018e 0x160c2c4865d0086)) (q (w 0x7c005800300be 0x2c001831b002a 0x6000845a8017 0x94a005c00b0b09) (w 0x10ec005400d813a 0x284109817a802b 0x1ac16c8013021a 0x160431c87790cba)))) (q (q (q (w 0x5424b805f0b06 0x2400584470872 0x844050401b8006 0x4c038810b021a) (w 0x21c03582d90322 0x160431c87790cba 0x17c01184970b06 0x1c21c8447003b)) (q (w 0x2c004801b0006 0x68c0574007802a 0x43408881ff08f2 0x21c16c806b0026) (w 0x740b487790cba 0x160c2c086390b16 0x111c21c805f092e 0x2400a80070006))) (q (q (w 0xe2c02540078016 0x4e2c588150526 0xeac0a480e50191 0x10e42c1865d017e) (w 0x18e4000401b8006 0x6c23a84390b06 0x78c02f85810b12 0x54001800b0012)) (q (w 0x1dec2ae4001800e 0x2fc02340078a72 0xc3bc80f1010e 0x26001805f0002) (w 0x1e00480070005 0x1a82005c0370081 0x440a838b00b6 0x562c585830846))))))) (q (q (q (q (w 0xa00dc28305f5 0x4200ec0010062 0x72008c57d0136 0x8e2ae85810136) (w 0x8c2be800b0039 0x15742bf85810b16 0x10fc007400b8006 0x207c2be400f8012)) (q (w 0xc4418a81bf0542 0xe6410083ff04ba 0x4ac15883630116 0x854085817f02be) (w 0x4003800d0586 0x3621d800f01aa 0xd040a880990041 0x1602010c0070002))) (q (q (w 0x842bf8585002a 0x3c00683d7092e 0x5441b38758802b 0x13c1a0816503ba) (w 0x860008197000e 0x160400e80870025 0x54010857f0016 0x44006800f07ae)) (q (w 0x361f3857c8017 0x1de2005c00b0ab9 0x7a008c05f0036 0x442c440138876) (w 0x2e00580030afe 0x3cc149812d002d 0x1594191805f01e2 0x158c00680030ac6)))) (q (q (w 0xc00585610aca 0x2e0048013001e 0x3600380f902f1 0xc29284f70a91) (w 0x2c00680070482 0x1e5407c8198801b 0xd8402f8019000a 0x160c00580070002)) (w 0xc1718003001e 0x9001a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h32 h39 h55 h59 h61 h64 h79 h95 h96 h97 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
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
  have good : Claims4 f s2563551 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1394,Z2682,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z452 65),(R u98 Z1826 98),Z2992,(R u65 Z452 65)⟩,⟨(R (R Z826 u79 79) u96 96),Z2106,Z3706,(R (R Z826 u79 79) u96 96)⟩,⟨(R u82 Z1121 82),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R (R Z4073 u32 32) u96 96),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1447,Z2753,(R u65 Z127 65)⟩,⟨Z541,(R u34 Z1911 34),Z3111,Z541⟩,⟨Z951,(R u98 Z2163 98),Z3901,Z951⟩,⟨(R Z1230 u96 96),Z2368,Z4139,(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1510,(R u127 (R u119 Z2847 119) 127),(R u65 Z231 65)⟩,⟨(R u15 Z619 15),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R Z3225 u125 125) u128 128),(R u15 Z619 15)⟩,⟨(R u82 Z1010 82),Z2228,Z3938,(R u82 Z1010 82)⟩,⟨Z1280,Z2474,Z1280,Z1280⟩⟩,⟨⟨Z363,(R u39 Z1751 39),(R (R (R Z2938 u59 59) u61 61) u185 185),Z363⟩,⟨Z707,Z2055,Z3496,Z707⟩,⟨Z1063,Z2256,Z4041,Z1063⟩,⟨(R u82 Z1332 82),(R (R (R Z2615 u55 55) u59 59) u179 179),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1415 u32 32),(R Z2696 u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z513 15),(R u98 Z1836 98),Z2998,(R u15 Z513 15)⟩,⟨(R u82 Z910 82),(R u34 Z2119 34),Z3774,(R u82 Z910 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u45 Z2331 45),(R (R Z4077 u32 32) u96 96),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z139,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2767,Z139⟩,⟨Z554,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),Z554⟩,⟨Z963,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3909,Z963⟩,⟨Z1247,Z2374,Z4155,Z1247⟩⟩,⟨⟨Z275,Z1533,Z2872,Z275⟩,⟨(R u15 Z630 15),(R u39 Z2013 39),Z3318,(R u15 Z630 15)⟩,⟨Z1023,Z2233,(R (R Z3946 u32 32) u96 96),Z1023⟩,⟨Z1288,(R (R Z2486 u111 111) u128 128),Z1288,Z1288⟩⟩,⟨⟨Z406,(R u39 Z1764 39),(R (R Z2959 u123 123) u125 125),Z406⟩,⟨Z722,(R Z2060 u103 103),Z3559,Z722⟩,⟨Z1076,Z2261,Z4048,Z1076⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z2623,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1429,Z2710,(R u1 Z101 1)⟩,⟨(R u15 Z524 15),(R u45 (R u39 Z1854 39) 45),(R Z3015 u114 114),(R u15 Z524 15)⟩,⟨Z924,(R u34 Z2134 34),Z3817,Z924⟩,⟨(R u119 Z1168 119),(R u45 Z2337 45),Z4119,(R u119 Z1168 119)⟩⟩,⟨⟨(R u1 Z205 1),Z1481,Z2788,(R u1 Z205 1)⟩,⟨(R Z561 u79 79),(R u98 Z1948 98),Z3195,(R Z561 u79 79)⟩,⟨(R u18 Z981 18),Z2200,Z3916,(R u18 Z981 18)⟩,⟨(R Z1260 u17 17),(R Z2378 u109 109),Z4159,(R Z1260 u17 17)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1546,(R (R (R Z2884 u55 55) u64 64) u184 184),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u45 (R u15 Z634 15) 45),(R u39 Z2021 39),Z3327,(R u45 (R u15 Z634 15) 45)⟩,⟨Z1038,Z2241,Z3956,Z1038⟩,⟨(R u18 Z1303 18),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z423 1),Z1781,(R (R Z2964 u123 123) u125 125),(R u1 Z423 1)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z2067,Z3601,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1087 18),Z2267,Z4056,(R u18 Z1087 18)⟩,⟨Z1369,Z2647,Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1442 u96 96),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u65 Z117 65)⟩,⟨(R u15 Z530 15),Z1888,(R (R (R Z3092 u59 59) u64 64) u188 188),(R u15 Z530 15)⟩,⟨Z937,(R u98 Z2152 98),Z3854,Z937⟩,⟨Z1211,Z2343,Z4135,Z1211⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1497 u95 95) u125 125),(R u127 (R u119 Z2834 119) 127),(R u1 Z212 1)⟩,⟨Z613,(R u39 Z1962 39),(R (R (R Z3201 u61 61) u64 64) u190 190),Z613⟩,⟨(R u82 Z998 82),(R (R Z2222 u111 111) u123 123),(R (R Z3925 u32 32) u96 96),(R u82 Z998 82)⟩,⟨Z1268,Z2446,Z4163,Z1268⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z1736 98),Z2932,(R u39 Z316 39)⟩,⟨(R (R Z666 u79 79) u109 109),Z2051,Z3488,(R (R Z666 u79 79) u109 109)⟩,⟨(R Z1048 u17 17),Z2252,(R (R Z4019 u32 32) u96 96),(R Z1048 u17 17)⟩,⟨(R u82 Z1323 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1801 34),Z2972,(R u65 Z446 65)⟩,⟨Z816,Z2080,Z3635,Z816⟩,⟨(R u82 Z1109 82),(R u45 Z2283 45),Z4063,(R u82 Z1109 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2655,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1398,Z2690,(R u65 Z24 65)⟩,⟨(R Z509 u66 66),(R u98 Z1827 98),Z2994,(R Z509 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2111 u97 97) u109 109),Z3726,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1126,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R (R Z4074 u32 32) u96 96),Z1126⟩⟩,⟨⟨(R u65 Z128 65),Z1455,Z2755,(R u65 Z128 65)⟩,⟨Z546,(R u34 Z1916 34),Z3112,Z546⟩,⟨Z952,Z2170,Z3902,Z952⟩,⟨Z1235,Z2369,Z4140,Z1235⟩⟩,⟨⟨(R u65 Z233 65),(R Z1522 u32 32),(R u127 (R u119 Z2850 119) 127),(R u65 Z233 65)⟩,⟨(R u15 Z620 15),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R Z3226 u125 125) u128 128),(R u15 Z620 15)⟩,⟨(R u82 Z1011 82),Z2229,Z3939,(R u82 Z1011 82)⟩,⟨(R Z1282 u81 81),(R (R Z2482 u111 111) u128 128),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z400,(R u39 Z1752 39),Z2946,Z400⟩,⟨Z713,Z2056,Z3505,Z713⟩,⟨Z1064,Z2257,Z4044,Z1064⟩,⟨Z1341,(R (R (R Z2616 u55 55) u59 59) u179 179),Z1341,Z1341⟩⟩⟩,⟨⟨⟨Z88,Z1423,(R Z2697 u114 114),Z88⟩,⟨(R u15 Z517 15),(R u98 Z1837 98),Z3003,(R u15 Z517 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2122 34),Z3800,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u45 Z2332 45),(R (R Z4078 u32 32) u96 96),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z173,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2778 u50 50),Z173⟩,⟨Z558,(R u98 Z1938 98),(R (R Z3120 u123 123) u128 128),Z558⟩,⟨(R Z966 u81 81),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3913,(R Z966 u81 81)⟩,⟨Z1248,Z2375,Z4156,Z1248⟩⟩,⟨⟨Z287,Z1534,(R (R (R Z2880 u55 55) u64 64) u184 184),Z287⟩,⟨(R u45 (R u15 Z631 15) 45),(R u39 Z2016 39),Z3319,(R u45 (R u15 Z631 15) 45)⟩,⟨Z1027,Z2235,Z3950,Z1027⟩,⟨(R u18 Z1290 18),(R Z2487 u128 128),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z417 1),(R u39 Z1765 39),(R (R Z2960 u123 123) u125 125),(R u1 Z417 1)⟩,⟨Z723,(R Z2061 u103 103),Z3560,Z723⟩,⟨(R u18 Z1077 18),Z2262,Z4049,(R u18 Z1077 18)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R u119 Z2632 119),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1430,(R (R (R Z2721 u55 55) u61 61) u181 181),(R u1 Z103 1)⟩,⟨(R u15 Z525 15),(R u45 (R u39 Z1866 39) 45),(R Z3016 u114 114),(R u15 Z525 15)⟩,⟨Z926,(R u98 Z2145 98),Z3823,Z926⟩,⟨(R Z1176 u95 95),(R u45 Z2339 45),Z4120,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z206 1),Z1490,Z2794,(R u1 Z206 1)⟩,⟨(R Z563 u79 79),(R u98 Z1949 98),(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z563 u79 79)⟩,⟨(R u18 Z983 18),(R (R Z2217 u111 111) u123 123),Z3918,(R u18 Z983 18)⟩,⟨Z1262,(R Z2379 u109 109),Z4160,Z1262⟩⟩,⟨⟨(R u39 Z310 39),(R Z1552 u96 96),(R u119 Z2886 119),(R u39 Z310 39)⟩,⟨(R u45 Z637 45),Z2025,Z3328,(R u45 Z637 45)⟩,⟨Z1039,Z2242,Z3957,Z1039⟩,⟨(R u18 Z1306 18),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1793 u97 97) u103 103),Z2965,(R u1 Z424 1)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u45 Z2070 45),Z3613,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1089 18),Z2268,Z4059,(R u18 Z1089 18)⟩,⟨Z1370,Z2652,Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1443 u96 96),Z2733,(R u65 Z118 65)⟩,⟨(R u15 Z531 15),(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u15 Z531 15)⟩,⟨(R Z940 u17 17),(R u98 Z2154 98),Z3866,(R Z940 u17 17)⟩,⟨Z1212,Z2344,Z4136,Z1212⟩⟩,⟨⟨(R u1 Z213 1),(R Z1498 u125 125),(R u127 (R u119 Z2837 119) 127),(R u1 Z213 1)⟩,⟨Z615,(R u39 Z1965 39),Z3221,Z615⟩,⟨(R u82 Z1000 82),Z2223,Z3929,(R u82 Z1000 82)⟩,⟨Z1273,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z4164,Z1273⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z1739 98),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u15 Z317 15)⟩,⟨Z681,Z2052,Z3489,Z681⟩,⟨Z1051,Z2253,Z4034,Z1051⟩,⟨(R u82 Z1325 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1802 34),(R Z2989 u50 50),(R u65 Z447 65)⟩,⟨Z818,(R u45 Z2083 45),Z3639,Z818⟩,⟨(R u82 Z1113 82),(R u45 Z2285 45),Z4064,(R u82 Z1113 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2656,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1403,Z2693,(R u65 Z25 65)⟩,⟨(R Z510 u66 66),(R u98 Z1828 98),Z2995,(R Z510 u66 66)⟩,⟨(R u82 Z906 82),(R (R Z2112 u97 97) u109 109),Z3756,(R u82 Z906 82)⟩,⟨Z1129,Z2329,(R (R Z4075 u32 32) u96 96),Z1129⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2756,(R u65 Z129 65)⟩,⟨Z547,(R u34 Z1917 34),Z3113,Z547⟩,⟨Z960,Z2179,(R (R Z3903 u32 32) u96 96),Z960⟩,⟨Z1239,Z2370,Z4153,Z1239⟩⟩,⟨⟨(R u65 Z237 65),(R Z1526 u32 32),(R u119 (R Z2855 u103 103) 119),(R u65 Z237 65)⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R Z3227 u125 125) u128 128),(R u45 (R u15 Z622 15) 45)⟩,⟨(R u82 Z1012 82),Z2230,Z3944,(R u82 Z1012 82)⟩,⟨(R Z1285 u81 81),(R (R Z2484 u111 111) u128 128),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z404,Z1754,Z2948,Z404⟩,⟨Z718,Z2057,Z3524,Z718⟩,⟨Z1069,Z2258,Z4045,Z1069⟩,⟨Z1349,(R (R (R Z2619 u55 55) u59 59) u179 179),Z1349,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1424,Z2700,(R u1 Z99 1)⟩,⟨(R u15 Z518 15),(R u98 Z1839 98),Z3004,(R u15 Z518 15)⟩,⟨Z917,(R u34 Z2125 34),Z3810,Z917⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u45 Z2333 45),Z4115,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z175,Z1478,(R Z2779 u50 50),Z175⟩,⟨(R Z559 u79 79),(R u98 Z1942 98),(R (R Z3122 u123 123) u128 128),(R Z559 u79 79)⟩,⟨(R Z967 u81 81),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3914,(R Z967 u81 81)⟩,⟨Z1251,(R Z2376 u109 109),Z4157,Z1251⟩⟩,⟨⟨Z300,Z1535,(R (R (R Z2881 u55 55) u64 64) u184 184),Z300⟩,⟨(R u15 Z632 15),(R u39 Z2019 39),Z3323,(R u15 Z632 15)⟩,⟨Z1032,Z2236,Z3952,Z1032⟩,⟨(R u18 Z1293 18),Z2488,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1770 u33 33),(R (R Z2961 u123 123) u125 125),(R u1 Z420 1)⟩,⟨(R u15 Z735 15),(R Z2062 u103 103),Z3582,(R u15 Z735 15)⟩,⟨(R u18 Z1081 18),Z2265,(R (R Z4050 u32 32) u96 96),(R u18 Z1081 18)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R u119 Z2633 119),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1440,(R (R (R Z2722 u55 55) u61 61) u181 181),(R u1 Z104 1)⟩,⟨Z528,(R u45 (R u39 Z1867 39) 45),(R Z3017 u114 114),Z528⟩,⟨Z935,(R u98 Z2148 98),Z3842,Z935⟩,⟨Z1182,Z2341,Z4122,Z1182⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1495 u95 95) u125 125),Z2799,(R u1 Z207 1)⟩,⟨Z594,(R u98 Z1950 98),(R (R (R Z3199 u61 61) u64 64) u190 190),Z594⟩,⟨(R u18 Z985 18),(R (R Z2219 u111 111) u123 123),Z3923,(R u18 Z985 18)⟩,⟨Z1264,(R Z2380 u109 109),Z4161,Z1264⟩⟩,⟨⟨(R u15 Z314 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2911 u128 128),(R u15 Z314 15)⟩,⟨Z650,Z2028,Z3422,Z650⟩,⟨Z1043,Z2247,Z3958,Z1043⟩,⟨(R u82 Z1316 82),Z2525,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1795 u97 97) u103 103),Z2966,(R u1 Z426 1)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2074,Z3632,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1103 82),Z2269,Z4060,(R u82 Z1103 82)⟩,⟨Z1375,Z2653,Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1445 u96 96),(R u119 Z2739 119),(R u65 Z125 65)⟩,⟨Z532,(R u34 Z1906 34),(R (R (R Z3094 u59 59) u64 64) u188 188),Z532⟩,⟨Z948,(R u98 Z2157 98),Z3868,Z948⟩,⟨Z1214,Z2345,Z4137,Z1214⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1499 u95 95) u125 125),(R u127 (R u119 Z2841 119) 127),(R u65 Z221 65)⟩,⟨Z616,(R u39 Z1971 39),Z3222,Z616⟩,⟨(R u82 Z1007 82),Z2224,Z3931,(R u82 Z1007 82)⟩,⟨Z1274,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z4165,Z1274⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u39 (R u15 Z318 15) 39)⟩,⟨Z701,Z2053,Z3491,Z701⟩,⟨Z1057,Z2254,(R (R Z4035 u32 32) u96 96),Z1057⟩,⟨(R u82 Z1328 82),Z2594,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1810 34),(R Z2990 u50 50),(R u65 Z449 65)⟩,⟨Z821,(R Z2088 u33 33),Z3641,Z821⟩,⟨(R u82 Z1115 82),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),(R (R Z4068 u32 32) u96 96),(R u82 Z1115 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2673 u50 50),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1404,(R Z2694 u114 114),(R u65 Z28 65)⟩,⟨Z512,(R u98 Z1829 98),Z2997,Z512⟩,⟨(R u82 Z907 82),(R (R Z2115 u97 97) u109 109),Z3773,(R u82 Z907 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u45 Z2330 45),(R (R Z4076 u32 32) u96 96),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2757,(R u65 Z130 65)⟩,⟨Z548,(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128),Z548⟩,⟨Z961,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3907,Z961⟩,⟨Z1245,Z2371,Z4154,Z1245⟩⟩,⟨⟨(R u65 Z238 65),Z1532,Z2859,(R u65 Z238 65)⟩,⟨(R u45 Z628 45),Z2011,Z3317,(R u45 Z628 45)⟩,⟨Z1021,Z2231,Z3945,Z1021⟩,⟨(R Z1286 u81 81),(R (R Z2485 u111 111) u128 128),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z405,(R u39 Z1763 39),Z2958,Z405⟩,⟨Z721,(R Z2058 u103 103),Z3525,Z721⟩,⟨(R Z1072 u81 81),Z2259,Z4046,(R Z1072 u81 81)⟩,⟨Z1355,(R (R (R Z2620 u55 55) u59 59) u179 179),Z1355,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1428,Z2706,(R u1 Z100 1)⟩,⟨(R u15 Z519 15),Z1852,(R Z3013 u114 114),(R u15 Z519 15)⟩,⟨Z922,(R u34 Z2131 34),Z3813,Z922⟩,⟨(R u119 Z1159 119),(R u45 Z2335 45),Z4118,(R u119 Z1159 119)⟩⟩,⟨⟨Z194,Z1479,Z2787,Z194⟩,⟨(R Z560 u79 79),(R u98 Z1943 98),Z3177,(R Z560 u79 79)⟩,⟨(R u18 Z972 18),Z2198,Z3915,(R u18 Z972 18)⟩,⟨(R Z1256 u17 17),(R Z2377 u109 109),Z4158,(R Z1256 u17 17)⟩⟩,⟨⟨(R u15 Z308 15),Z1536,(R (R (R Z2883 u55 55) u64 64) u184 184),(R u15 Z308 15)⟩,⟨(R u45 (R u15 Z633 15) 45),(R u39 Z2020 39),Z3325,(R u45 (R u15 Z633 15) 45)⟩,⟨Z1037,Z2240,Z3955,Z1037⟩,⟨(R u18 Z1299 18),Z2499,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z421 1),Z1780,(R Z2962 u123 123),(R u1 Z421 1)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z2064,Z3598,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1083 18),Z2266,Z4054,(R u18 Z1083 18)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2644 u123 123),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1441 u96 96),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u65 Z116 65)⟩,⟨(R u15 Z529 15),(R u45 Z1872 45),Z3071,(R u15 Z529 15)⟩,⟨Z936,(R u98 Z2151 98),Z3848,Z936⟩,⟨Z1192,Z2342,Z4123,Z1192⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1496 u95 95) u125 125),(R Z2802 u114 114),(R u1 Z211 1)⟩,⟨Z597,Z1955,(R (R (R Z3200 u61 61) u64 64) u190 190),Z597⟩,⟨(R u82 Z997 82),(R (R Z2221 u111 111) u123 123),Z3924,(R u82 Z997 82)⟩,⟨Z1265,Z2435,Z4162,Z1265⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u98 Z1735 98),Z2912,(R u39 (R u15 Z315 15) 39)⟩,⟨Z652,Z2031,Z3424,Z652⟩,⟨(R Z1044 u17 17),Z2250,Z3960,(R Z1044 u17 17)⟩,⟨(R u82 Z1319 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z443 65),Z1799,Z2969,(R u65 Z443 65)⟩,⟨Z814,(R u45 Z2076 45),Z3633,Z814⟩,⟨(R u82 Z1107 82),Z2275,Z4061,(R u82 Z1107 82)⟩,⟨Z1381,Z2654,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1446 u96 96),(R Z2751 u125 125),(R u65 Z126 65)⟩,⟨Z536,(R u34 Z1910 34),(R (R (R Z3096 u59 59) u64 64) u188 188),Z536⟩,⟨Z949,(R u98 Z2160 98),Z3896,Z949⟩,⟨Z1224,Z2367,Z4138,Z1224⟩⟩,⟨⟨(R u65 Z225 65),Z1500,(R u127 (R u119 Z2843 119) 127),(R u65 Z225 65)⟩,⟨Z618,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R Z3224 u125 125) u128 128),Z618⟩,⟨(R u82 Z1009 82),Z2226,Z3934,(R u82 Z1009 82)⟩,⟨Z1277,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z4167,Z1277⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1746,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u39 (R u15 Z320 15) 39)⟩,⟨Z706,Z2054,Z3495,Z706⟩,⟨Z1058,Z2255,Z4039,Z1058⟩,⟨(R u82 Z1329 82),Z2604,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1813 34),(R Z2991 u50 50),(R u65 Z450 65)⟩,⟨(R (R Z824 u79 79) u96 96),Z2093,Z3642,(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1120 82),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R (R Z4070 u32 32) u96 96),(R u82 Z1120 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2681,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
