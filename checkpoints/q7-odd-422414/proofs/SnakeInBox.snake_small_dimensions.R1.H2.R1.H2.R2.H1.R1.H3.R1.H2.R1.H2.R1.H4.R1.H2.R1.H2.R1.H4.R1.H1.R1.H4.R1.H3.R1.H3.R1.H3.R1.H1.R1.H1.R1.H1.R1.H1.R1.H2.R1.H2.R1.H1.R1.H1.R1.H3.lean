import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2500204 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 129204361732267) (lf 123709085524113) (lf 2056415)) (node (lf 3154239499) (lf 3959873587) (lf 190221686226970) (lf 3195205)) (node (lf 5838659591) (lf 1126003273486450842) (lf 127008761233574) (lf 3228021)) (node (lf 53328528777241) (lf 129206375243915) (lf 13577380161132188991536) (lf 123157785346106))) (node (node (lf 11208351879) (lf 7315267629) (lf 14363033811) (lf 3416479)) (node (lf 1187857) (lf 7852236853) (lf 139103322218701) (lf 3408215)) (node (lf 10268893321) (lf 1135011022429913260) (lf 136904835670185) (lf 3473791)) (node (lf 1482925) (lf 15906513101) (lf 203417436569650) (lf 126457662455886))) (node (node (lf 5033287691) (lf 1360113478899417126) (lf 14967038163) (lf 3195173)) (node (lf 3422773267) (lf 100617260679318) (lf 1585337444088905808) (lf 3490145)) (node (lf 102814874558603) (lf 12027736550504451858438) (lf 138004481532075) (lf 102264782405656)) (node (lf 100617059360903) (lf 113813078204559) (lf 136355885252788) (lf 136354877866086))) (node (node (lf 95117487743115) (lf 62125695688721) (lf 15101239449) (lf 3473719)) (node (lf 99516339626131) (lf 33539064422427) (lf 1884387) (lf 3441003)) (node (lf 8117414157133615890572) (lf 13490512009) (lf 132507057873069) (lf 131951865233436)) (node (lf 11879653513) (lf 53331750363153) (lf 68727329366077) (lf 11879653513)))) (node (node (node (lf 9799024774) (lf 129205167055019) (lf 8855446076609906966672) (lf 8658067553)) (node (lf 5301985295) (lf 102816619602099) (lf 6510321741) (lf 3162439)) (node (lf 100615582834823) (lf 1548349) (lf 62129454243881) (lf 3252619)) (node (lf 88521223381137) (lf 128656686538890) (lf 132507057856689) (lf 136351925076026))) (node (node (lf 13356032135) (lf 15906218155) (lf 7852433491) (lf 3547567)) (node (lf 114908697059465) (lf 12685058197) (lf 139103053652125) (lf 3539287)) (node (lf 1269787) (lf 1745101) (lf 1117024664621220008) (lf 100065222246416)) (node (lf 56628003282983) (lf 15906480269) (lf 8389599349) (lf 138552290541646))) (node (node (lf 9597722763) (lf 97318524510375) (lf 14430036119) (lf 3326245)) (node (lf 10403094675) (lf 12282282134) (lf 1585337444088807456) (lf 3309923)) (node (lf 102264984453258) (lf 118211393151111) (lf 1126029664986939562) (lf 123155503644696)) (node (lf 819750800968704134) (lf 999913480378728590) (lf 13872528070710125199416) (lf 136355548954736))) (node (node (lf 112711552835723) (lf 97318524493969) (lf 16711950489) (lf 3309881)) (node (lf 117110136348821) (lf 1414163272302936090) (lf 57731273252903) (lf 3178861)) (node (lf 1812127759) (lf 1908937) (lf 139104396091565) (lf 1490998)) (node (lf 1400875) (lf 132505178595533) (lf 14020102025498824769596) (lf 1400875)))) (node (node (node (lf 4764852231) (lf 1053944579064430763) (lf 5839167571) (lf 3162371)) (node (lf 96216999387271) (lf 100067639189650) (lf 8389369933) (lf 3359055)) (node (lf 118209782145159) (lf 11658900734476825231388) (lf 136905372803303) (lf 3219847)) (node (lf 88521156264080) (lf 7315497035) (lf 132506990739632) (lf 1835104))) (node (node (lf 110511187435657) (lf 12684992653) (lf 2007253) (lf 3359007)) (node (lf 7674638247921714299016) (lf 1499191) (lf 1135030266232406172) (lf 3473755)) (node (lf 3959644179) (lf 56630151028807) (lf 1630362445917470794) (lf 117657408552976)) (node (lf 56628003266567) (lf 44535523106831) (lf 8389566517) (lf 138552827412566))) (node (node (lf 10403045515) (lf 792729753094504590) (lf 14430150809) (lf 3457327)) (node (lf 12013723795) (lf 31339772715033) (lf 15101321377) (lf 3457383)) (node (lf 103914386186389) (lf 1035941177416278150) (lf 62129722712141) (lf 100066027552796)) (node (lf 3825541159) (lf 53331750412365) (lf 16712106216) (lf 3825541159))) (node (node (lf 774704907479523466) (lf 132503030800529) (lf 1117010369560772760) (lf 3506491)) (node (lf 1677910035) (lf 138001394393267) (lf 1612345298024710182) (lf 3285391)) (node (lf 157231907782670) (lf 58829174317131) (lf 1080994218401956012) (lf 126456051843126)) (node (lf 32438747488267) (lf 114912858284177) (lf 139104664527037) (lf 32438747488267)))) (node (node (node (lf 9597689991) (lf 3288703019) (lf 712787) (lf 3260675)) (node (lf 113811198697607) (lf 4094074931) (lf 68725987057693) (lf 3490127)) (node (lf 963870386017198214) (lf 139100906021037) (lf 136904835915945) (lf 3359103)) (node (lf 1008894837687255184) (lf 14027432139) (lf 7852548147) (lf 2031736))) (node (node (lf 900812294652502150) (lf 1433647) (lf 188022327492678) (lf 3490079)) (node (lf 1204243) (lf 1396146674501828630) (lf 123160269340878) (lf 3244381)) (node (lf 483355) (lf 56630151012359) (lf 130307900334251) (lf 131951059927056)) (node (lf 96218610196615) (lf 1504246261309030414) (lf 136905641074869) (lf 136354475212896))) (node (node (lf 13624369291) (lf 96218677297294) (lf 16711868617) (lf 3277107)) (node (lf 14161436819) (lf 11511025036863824265240) (lf 1013431976714698912) (lf 3309929)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 13429788191944845393964) (lf 117658213859356)) (node (lf 7046897705) (lf 62128917192783) (lf 138555311341754) (lf 7046897705))) (node (node (lf 1140973579) (lf 1466419) (lf 6241738779) (lf 3309885)) (node (lf 47832447000599) (lf 138001260109979) (lf 127558852821190) (lf 3391859)) (node (lf 6509830173) (lf 7181262859) (lf 70926084186217) (lf 138550679928886)) (node (lf 10994520702001000833034) (lf 132506252353741) (lf 1139548161054572732) (lf 10994520702001000833034))))) (node (node (node (node (lf 1138823) (lf 102815948431499) (lf 132505178546321) (lf 2048222)) (node (lf 5301723147) (lf 3691405331) (lf 190221015138330) (lf 3227973)) (node (lf 5838921751) (lf 1126003273486385306) (lf 1908841) (lf 3277173)) (node (lf 53328528777233) (lf 129206509461643) (lf 13577380161132188794928) (lf 126456320278586))) (node (node (lf 13355835527) (lf 7315365933) (lf 14228807826) (lf 3449251)) (node (lf 79724190736521) (lf 12685058227) (lf 123709890863261) (lf 3424599)) (node (lf 10805780629) (lf 178126521466952) (lf 1117024664621465800) (lf 3506559)) (node (lf 12081004712) (lf 14027432077) (lf 203417436438578) (lf 128656685744206))) (node (node (lf 2885902347) (lf 1360113478899417102) (lf 14430134471) (lf 3227941)) (node (lf 5570256915) (lf 12282380454) (lf 1585320401323032608) (lf 3514795)) (node (lf 85772310036618) (lf 118211393167559) (lf 1126029664987136202) (lf 1245208)) (node (lf 127005875364007) (lf 122609439694991) (lf 138554908508340) (lf 138553901154406))) (node (node (lf 112709673787531) (lf 11216124826914660876304) (lf 16711852185) (lf 3506487)) (node (lf 117110136283283) (lf 32439015923739) (lf 1917155) (lf 3457387)) (node (lf 2214813719) (lf 1712329) (lf 139104127639757) (lf 138548935098396)) (node (lf 15637815465) (lf 62128917192721) (lf 68727329235005) (lf 15637815465)))) (node (node (node (lf 1105927) (lf 129204361715851) (lf 8855446076609906933904) (lf 8658034801)) (node (lf 81605370723237347941498886) (lf 100617462112403) (lf 8389402717) (lf 3342663)) (node (lf 118207768879239) (lf 68723570860085) (lf 66527500755017) (lf 3375481)) (node (lf 123705863938201) (lf 1679437) (lf 132507057660081) (lf 138550948364346))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 7852499029) (lf 3383707)) (node (lf 97317584773263) (lf 16443220149) (lf 1135030266232471756) (lf 3359067)) (node (lf 3959660571) (lf 14228750536) (lf 1925227) (lf 102264245534736)) (node (lf 56628540153895) (lf 8707854109071898132620) (lf 8121131093) (lf 123159664394326))) (node (node (lf 10403029131) (lf 97318524510351) (lf 999917328870719638) (lf 3211559)) (node (lf 12013707411) (lf 100617260679318) (lf 15101321437) (lf 3342691)) (node (lf 1286173) (lf 127007486173319) (lf 1126029114627145898) (lf 126454038577176)) (node (lf 1035923583082487942) (lf 999913480378695822) (lf 1693423836756607032) (lf 138554572243056))) (node (node (lf 95118293082253) (lf 132503030849705) (lf 16711753881) (lf 3391803)) (node (lf 954862087250813074) (lf 1414162721943142426) (lf 1612345848116297798) (lf 3244397)) (node (lf 157232310468630) (lf 1646729) (lf 132507057627309) (lf 113261912113206)) (node (lf 32438747504683) (lf 114912858316945) (lf 14020102025498287898684) (lf 32438747504683)))) (node (node (node (lf 2617434119) (lf 1053937981860438154) (lf 5839167571) (lf 3187075)) (node (lf 113809185431687) (lf 102266662445202) (lf 8389369885) (lf 3408207)) (node (lf 819738705199775878) (lf 103916399665309) (lf 132506789404873) (lf 3375485)) (node (lf 123156108116120) (lf 6241787981) (lf 132506990543024) (lf 1884262))) (node (node (lf 110512261177481) (lf 15906349229) (lf 1745045) (lf 3408159)) (node (lf 7674638256168252850316) (lf 31339772698647) (lf 15101321431) (lf 3490139)) (node (lf 221203) (lf 56630687899719) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 56628540137479) (lf 43435743043599) (lf 13724936103172250435636) (lf 126458870415456))) (node (node (lf 11476787339) (lf 96768768688294) (lf 15101255881) (lf 3506479)) (node (lf 14161207443) (lf 66524279136297) (lf 123710025113761) (lf 3506535)) (node (lf 121508719730843) (lf 1035945575462789254) (lf 62129722712109) (lf 102265050841116)) (node (lf 7046766631) (lf 53331750412361) (lf 16980599019) (lf 7046766631))) (node (node (lf 918828891648401546) (lf 797232803100295312) (lf 1117015867118911640) (lf 3522875)) (node (lf 1677910023) (lf 138001394393259) (lf 128108608643239) (lf 3375473)) (node (lf 1318945) (lf 7181295691) (lf 1135037413930401964) (lf 128655075131446)) (node (lf 58827831894059) (lf 132506252353743) (lf 139104664395965) (lf 58827831894059)))) (node (node (node (lf 11208302727) (lf 4094009387) (lf 5839151123) (lf 3293443)) (node (lf 783705509597364358) (lf 7852171315) (lf 105181121531399715324264476) (lf 3539279)) (node (lf 1253401) (lf 139100906021021) (lf 136905372803273) (lf 3383707)) (node (lf 160532187676712) (lf 14832738507) (lf 7852417075) (lf 2064508))) (node (node (lf 1138699) (lf 26941189349391) (lf 188022327492630) (lf 3522847)) (node (lf 1812127763) (lf 1396146674501730326) (lf 1843297) (lf 3318163)) (node (lf 3959644179) (lf 56630687883271) (lf 138004616011979) (lf 138548129792016)) (node (lf 127005338443943) (lf 1504245711217672206) (lf 139104664330421) (lf 138553498501216))) (node (node (lf 13624500363) (lf 1450033) (lf 14430052505) (lf 3359031)) (node (lf 7748434236364146507923) (lf 11511308765289616048152) (lf 1859683) (lf 3342697)) (node (lf 8117414157133615939732) (lf 14027399367) (lf 13429788193594314162220) (lf 123155772080156)) (node (lf 11879653543) (lf 53331750412305) (lf 2072701) (lf 11879653543))) (node (node (lf 3154255887) (lf 3691421747) (lf 5570650139) (lf 3350935)) (node (lf 3691175955) (lf 138001260044443) (lf 127558852821158) (lf 3424627)) (node (lf 2214797329) (lf 12175328513094859710474) (lf 62129722695729) (lf 1523770)) (node (lf 10994736881380184383498) (lf 123709085556881) (lf 1139548160517701820) (lf 10994736881380184383498))))) (node (node (node (node (lf 1204359) (lf 129205167038635) (lf 132506252353681) (lf 8658067577)) (node (lf 3154239495) (lf 3959840787) (lf 1810525) (lf 3293509)) (node (lf 100615582834835) (lf 9224218816401005428890) (lf 66528037642343) (lf 3309941)) (node (lf 53328528744465) (lf 113263389532298) (lf 13577380161131920359472) (lf 128655343566906))) (node (node (lf 11208417415) (lf 11879686315) (lf 1744981) (lf 3482023)) (node (lf 97316511015053) (lf 12148170901) (lf 139103322218653) (lf 3473751)) (node (lf 10268876937) (lf 1679561) (lf 1080992019110232232) (lf 3539327)) (node (lf 1368103) (lf 15906611405) (lf 203416228479026) (lf 131955220676686))) (node (node (lf 5033385995) (lf 1360113478899384334) (lf 14967038151) (lf 3260709)) (node (lf 5570453523) (lf 12282380438) (lf 1585337444088905760) (lf 3539297)) (node (lf 102265051635858) (lf 127007486189767) (lf 1126029664987136170) (lf 113259898847256)) (node (lf 127005338427527) (lf 999913480378728646) (lf 2039929) (lf 131957099724906))) (node (node (lf 95118293049483) (lf 97318524526737) (lf 16711950537) (lf 3522871)) (node (lf 99516339658901) (lf 1414163272303001642) (lf 1892455) (lf 3506539)) (node (lf 2214813711) (lf 15638077641) (lf 139104127639725) (lf 1425454)) (node (lf 15637749897) (lf 101553901283135817486237712) (lf 14020102025498824900700) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 129205167022219) (lf 8855446076609772716176) (lf 8658034785)) (node (lf 96216999387275) (lf 102816485367955) (lf 6510321693) (lf 3162443)) (node (lf 118209782161559) (lf 68723570860077) (lf 66527500754985) (lf 3449251)) (node (lf 123705863938193) (lf 5436448843) (lf 132506789224625) (lf 1687630))) (node (node (lf 84122371432583) (lf 11879686285) (lf 1745107) (lf 3162383)) (node (lf 6493974569610265067656) (lf 16443154581) (lf 1008927826794610844) (lf 3391835)) (node (lf 237595) (lf 1630279) (lf 59930565173291) (lf 1179664)) (node (lf 30239724199943) (lf 1695823) (lf 8121131061) (lf 126458199326806))) (node (node (lf 11476770955) (lf 97318524477583) (lf 15101255893) (lf 3309863)) (node (lf 14161191059) (lf 31339772813337) (lf 123710025212113) (lf 3408231)) (node (lf 51131384569883) (lf 127008023044231) (lf 1941613) (lf 128653061865496)) (node (lf 1035927981128999046) (lf 999912930287337614) (lf 1693423836756508728) (lf 138555109113976))) (node (node (lf 112710479126669) (lf 132503030849681) (lf 1117015867253227720) (lf 3440955)) (node (lf 954862087519248530) (lf 103916399648939) (lf 1612345848116297766) (lf 3309933)) (node (lf 157232310468622) (lf 1663051) (lf 139104127393965) (lf 117659958689846)) (node (lf 58827026571307) (lf 123709085573321) (lf 139105067180253) (lf 58827026571307)))) (node (node (node (lf 4764917767) (lf 1053944578930204810) (lf 696403) (lf 3195139)) (node (lf 113811198713999) (lf 1482805) (lf 68725987057749) (lf 3440975)) (node (lf 963853893275631750) (lf 139100906021045) (lf 132506789404841) (lf 3391869)) (node (lf 123156108116112) (lf 7315529805) (lf 132506722107568) (lf 1917034))) (node (node (lf 900803498022609030) (lf 15906218125) (lf 16443482325) (lf 3440927)) (node (lf 7674638256168252850312) (lf 30239992635415) (lf 15101321423) (lf 3539291)) (node (lf 3959644171) (lf 56630687948871) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 10847144907794660253702) (lf 1504246261309063238) (lf 139104933028053) (lf 128657893703776))) (node (node (lf 13624270987) (lf 96768768688270) (lf 16711950551) (lf 3522863)) (node (lf 12013756563) (lf 66524279136281) (lf 15101305041) (lf 3539303)) (node (lf 121508719763613) (lf 1646665) (lf 68726792478765) (lf 1277980)) (node (lf 3825606697) (lf 62127843434569) (lf 16980598971) (lf 3825606697))) (node (node (lf 918828892453707914) (lf 1080961229026328744) (lf 6241804363) (lf 3178813)) (node (lf 3691192343) (lf 102816351084699) (lf 128108608413863) (lf 3482023)) (node (lf 2214830105) (lf 5302214667) (lf 1135039063399170220) (lf 131953610063926)) (node (lf 58827026554891) (lf 123709085573265) (lf 1139548161054703836) (lf 58827026554891)))) (node (node (node (lf 13355786375) (lf 7315234859) (lf 5839151123) (lf 3326211)) (node (lf 927820697673220230) (lf 4094107701) (lf 139103322218709) (lf 3211601)) (node (lf 10268893333) (lf 139100905971869) (lf 136905372803241) (lf 3408255)) (node (lf 1417385) (lf 15906480331) (lf 6644457523) (lf 117661569302606))) (node (node (lf 1812062219) (lf 26941189316623) (lf 188022327394326) (lf 3277089)) (node (lf 3422740499) (lf 1396146124410372118) (lf 70925010313297) (lf 3375457)) (node (lf 3959644171) (lf 12027664488512367419398) (lf 138004616011947) (lf 85772107743256)) (node (lf 100616656707719) (lf 114912858300559) (lf 138555110105300) (lf 128658296356966))) (node (node (lf 7453250302387237781643) (lf 62125695688749) (lf 16711868569) (lf 3408183)) (node (lf 86321931657363) (lf 1531963) (lf 7181492323) (lf 3359083)) (node (lf 8117414157133615939724) (lf 1646791) (lf 139104396091627) (lf 126454307012636)) (node (lf 11342766217) (lf 62127843434513) (lf 70926889361469) (lf 11342766217))) (node (node (lf 5301739535) (lf 3959857203) (lf 190221686292554) (lf 3547567)) (node (lf 5838659603) (lf 846779546229620890) (lf 1044962122311188646) (lf 3506547)) (node (lf 6509830169) (lf 129206509478091) (lf 70926084186193) (lf 113262180548666)) (node (lf 102816082665643) (lf 132505178579089) (lf 1139544861982818492) (lf 102816082665643))))) (node (node (node (node (lf 1204363) (lf 102816082649227) (lf 8265082710607389065360) (lf 8658067569)) (node (lf 5301723143) (lf 11289668611578937106450) (lf 6510321749) (lf 3342661)) (node (lf 118207768879251) (lf 1126002723126591642) (lf 62129454243913) (lf 3342709)) (node (lf 10625756950164750401552) (lf 128656552321162) (lf 132507057856721) (lf 131953878499386))) (node (node (lf 13355901063) (lf 12684992683) (lf 6241820755) (lf 3514795)) (node (lf 114908697059469) (lf 16443154611) (lf 139103053717661) (lf 3490135)) (node (lf 720660063086346376) (lf 1745097) (lf 1117020816129196200) (lf 85771570872336)) (node (lf 30239724216359) (lf 14832738445) (lf 2007157) (lf 136353267253326))) (node (node (lf 5033517067) (lf 1360112928808026126) (lf 14967038103) (lf 3309861)) (node (lf 10134659219) (lf 100617260679318) (lf 12987084341976316379168) (lf 3228003)) (node (lf 102265051635850) (lf 127008023109831) (lf 1062978719843958954) (lf 117657945423896)) (node (lf 127005875298439) (lf 936862535504150670) (lf 1693423836756607080) (lf 138554169589866))) (node (node (lf 112710479093899) (lf 132503030849709) (lf 15101141145) (lf 3211577)) (node (lf 117108525703317) (lf 1414163272303001626) (lf 57731273482311) (lf 3539307)) (node (lf 2214780943) (lf 14027399305) (lf 139104396091597) (lf 102266795671606)) (node (lf 1044931881915957384) (lf 123709085573325) (lf 14020102025498824900668) (lf 1044931881915957384)))) (node (node (node (lf 2617368583) (lf 837765199746654346) (lf 1728595) (lf 8657969249)) (node (lf 113809185431691) (lf 102816619585683) (lf 8389369941) (lf 3342667)) (node (lf 118209782145171) (lf 68723570860061) (lf 13282196226605859799080) (lf 3187075)) (node (lf 123705863905425) (lf 6241755211) (lf 132506990739664) (lf 1753174))) (node (node (lf 92919001391241) (lf 15906250925) (lf 1810645) (lf 3244303)) (node (lf 7674566190327676371080) (lf 1098981675319574676) (lf 1135030266232471708) (lf 3440987)) (node (lf 3959660571) (lf 47834058006599) (lf 59930564976683) (lf 113259361976336)) (node (lf 56628540203047) (lf 44535523139599) (lf 8389566549) (lf 128657222615126))) (node (node (lf 13624254603) (lf 96218744414351) (lf 16711868629) (lf 3309867)) (node (lf 10403111059) (lf 66524279136309) (lf 15101321425) (lf 3424615)) (node (lf 121506840682651) (lf 963883583378350214) (lf 68727060930667) (lf 138548666662936)) (node (lf 1384489) (lf 1712209) (lf 16712114409) (lf 1384489))) (node (node (lf 112711552966797) (lf 132503030833297) (lf 1008923978503880856) (lf 3473723)) (node (lf 1237015) (lf 103916399648923) (lf 1612345848116068390) (lf 3342701)) (node (lf 157232310435854) (lf 5302231115) (lf 1135039063399415980) (lf 123157516910646)) (node (lf 58827831877675) (lf 132505178595529) (lf 139105067180221) (lf 58827831877675)))) (node (node (node (lf 4765048839) (lf 1417261) (lf 5704933395) (lf 3227907)) (node (lf 113811198697611) (lf 3825639475) (lf 68725987057741) (lf 3457359)) (node (lf 963870386017198226) (lf 103916399599773) (lf 136904835915977) (lf 3416479)) (node (lf 123156108083344) (lf 7315628109) (lf 1085497268139327664) (lf 1966192))) (node (node (lf 900812294115631238) (lf 8707709976289488486540) (lf 1761367) (lf 3473695)) (node (lf 7674638256168252833928) (lf 1396146674501828646) (lf 14967038159) (lf 3178845)) (node (lf 221195) (lf 47834057990151) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 100617059377319) (lf 1504246261309063182) (lf 139104933028021) (lf 131956428636256))) (node (node (lf 11476885643) (lf 96768768655502) (lf 15101255833) (lf 3244337)) (node (lf 14161240211) (lf 66524279021593) (lf 15101206689) (lf 3178857)) (node (lf 6936696433977169445004) (lf 5436416071) (lf 13429734148749316948012) (lf 113260167282716)) (node (lf 7046832169) (lf 44535523123217) (lf 16846250171) (lf 7046832169))) (node (node (lf 1171471) (lf 1080961228892078224) (lf 6241804315) (lf 3244349)) (node (lf 5838675991) (lf 138001260109995) (lf 127008828350631) (lf 3506545)) (node (lf 2214830097) (lf 58829174300683) (lf 1974385) (lf 136351656640566)) (node (lf 58827831861259) (lf 132505178595473) (lf 1139548161054703804) (lf 58827831861259)))) (node (node (node (lf 10134610055) (lf 4094042157) (lf 679955) (lf 3350935)) (node (lf 927837190347636870) (lf 7852204085) (lf 123709890928797) (lf 3359063)) (node (lf 10805780631) (lf 139100905906333) (lf 132506789159081) (lf 3441023)) (node (lf 1482921) (lf 14832771277) (lf 203417436569682) (lf 123159127523406))) (node (node (lf 2885804043) (lf 25841409253391) (lf 1540278906820018198) (lf 3178789)) (node (lf 5570224147) (lf 100617327796375) (lf 53332555735073) (lf 3408225)) (node (lf 102814874558611) (lf 12027736546106405347334) (lf 130307900137643) (lf 100065759117336)) (node (lf 127005875314855) (lf 114912858267791) (lf 138555110105268) (lf 131956831289446))) (node (node (lf 86321394720907) (lf 62125695688745) (lf 16711950549) (lf 3424567)) (node (lf 99516071190675) (lf 33539064487979) (lf 194620672491619) (lf 3391851)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 132507057873101) (lf 128653330300956)) (node (lf 15637749927) (lf 62128917192777) (lf 68727329366109) (lf 15637749927))) (node (node (lf 43433863553039) (lf 3557187603) (lf 190221686292506) (lf 3178821)) (node (lf 3691175943) (lf 1126003273486450858) (lf 127558852591782) (lf 3539315)) (node (lf 6509830161) (lf 113813212455051) (lf 13577380161132188991568) (lf 117660227125306)) (node (lf 96218878664843) (lf 132506252353737) (lf 3129472) (lf 96218878664843))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f3e39682610ec9 0xf223e8c3630655 0x18c23e9c3cd06b6 0x4e40b546318e36) (w 0x1f5e1f583c88fab 0x4e43c047d9812a 0x1f7622d832a8fb7 0x1af23efc5050b8d)) (q (w 0x1f8e0b787e18c62 0x1f9631587190bfd 0x1af23f3c71b0e15 0x1c6c38c47e98e36) (w 0x17fc3f6c6bd0fd7 0x1cd23f8c4c90fdf 0x1b423f9c7bf07c6 0x1fd627886d18c4a))) (q (q (w 0x17fc3f5c7eb0e15 0x196e3f3865a8fef 0x1f423f3c1df0a51 0x1fe61e587d18732) (w 0x1fee38c871b0de5 0xcaa3fec5ff0b0a 0x18ea3ffc3eb07e2 0x1c2437548018c52)) (q (w 0x156619185590d06 0x902401c20904b1 0x7a41814805835e 0x20260e082c8900f) (w 0x1c8c2ff480b8212 0x17fc3148724901b 0x1bd431b463b8c76 0x40c3ea480f8ca2)))) (q (q (q (w 0x204e08282c49023 0x5b240ac0ef0589 0x1fe41e648178272 0x20660f982428ff3) (w 0x149a40dc3f50795 0xf1240ec35f09ea 0xe842c8481f86fe 0x180440f48218b2a)) (q (w 0x208e407816c903f 0x20960be80f502dd 0x163a413c18b0f21 0x10b43e848298aba) (w 0x20b60e184fa9057 0x1dea417c55d0a85 0x10fa418c79b0636 0x175418048338832))) (q (q (w 0x1b0c36048358636 0x20e637a8696906f 0x1b0c34c483b8e42 0x197a329c6530d33) (w 0x1c6c355465f8c46 0x19aa41fc6bd107b 0x2106319866b8e2e 0x1924191861f0d0d)) (q (w 0x21161a383c49087 0x136238fc71f0bfd 0x118419584a107ce 0xcaa423c4b508ce) (w 0x1f7224ec4a1093a 0x189432847dd88a2 0x51c00381449093 0x51e1f3832a828b))))) (q (q (q (q (w 0x189c331484b8f1a 0x213638686a28cc7 0x214621e884f8c6a 0x18d234fc71b0d3d) (w 0xe842fa48538cbe 0x1c8242ac32b0b82 0x215e2ff86510dea 0x18a432a4859848a)) (q (w 0x216e42686948cab 0x1c5242ec1c30595 0x189c31c485f8e2e 0x218633f83228c4f) (w 0x187e0cd861f0c91 0x192631086f90b45 0x180a431c05104b1 0x15c17f48658baa))) (q (q (w 0x8242a448678602 0xa0417348698bae 0x21b625a860290d7 0x1a4635e871b0d21) (w 0x1ab2437c3ff0939 0x21ce35088718e2e 0x18143cc487588fe 0xd0e1a183ca90ef)) (q (w 0x11fa43cc59d09e1 0x182c3cc487b8832 0x21fe41c863690fb 0x220630486050f71) (w 0x220e3c8860d0f31 0x221627786d10d49 0x1944312863702dd 0xf1402a809a8ca3)))) (q (q (q (w 0xa8c161409b8796 0x2226428816e910f 0x96234ac70d0d29 0xd4c02d888b8386) (w 0x223604b83cb0792 0x1e72447c50509dd 0x1a8c34b843d0772 0x18d431b86230c4a)) (q (w 0x218c181462382de 0x1ed2312c601040e 0xa94076469789ba 0x1a8e096875a81db) (w 0x218e04b820704a9 0x1652328c6510489 0xd94293489183be 0xa4a449c5930b22))) (q (q (w 0x4ac3ae4895854e 0x1c8e3618722912f 0x18ec0b746398c72 0x41414782c49133) (w 0xd8c1b485949137 0x1642a484e2913b 0x1d6c24987ba913f 0x89c11985489143)) (q (w 0x22961d085749147 0x1b76385871b0db9 0x1bea38dc34b0795 0xe641c348a78e1a) (w 0x2b2454c3cb079a 0x17a2455c04d00a6 0x188438a88ad8b52 0x22be38585cc8c43)))))) (q (q (q (q (q (w 0x18fc458c70f0c21 0x7d4459c19b0002 0x1c5c37c48b583da 0x22de12d85928df3) (w 0x245cc1f3048d 0xd4a308c6130c22 0x16a42d1461386b6 0xaec32d85cc9177)) (q (w 0xf3430983c88cb7 0x22f611282148c27 0xcaa45fc2810571 0x6bc12348c187de) (w 0x18a631486729187 0x152a339c1af09e1 0x152a462c05700b2 0x1612463c05300aa))) (q (q (w 0x1512464c3e304c2 0xc242fc48cb8aba 0x15742fa48cd8b4e 0x234621885c0919f) (w 0x1b8a469c5a70bf1 0xaac2fa48d58dea 0x8ac12a48d78bf6 0x76c12a48d9844e)) (q (w 0x23760f9853491b7 0x197436fc7170dbd 0x6661fb819891bf 0x1b82470c58b0ae1) (w 0x14c437dc6fb0e1a 0x144c2c748e38b3e 0x239e21a85fa91cb 0x1ea2346c70f0d19)))) (q (q (q (w 0xb543cc48e98b52 0x112c1ae835091d7 0x23be2a7858291db 0xf32386c70d0d9d) (w 0xfb442548f1868e 0xc3c3aa484b8f1a 0x23d6217832a91e7 0x9da47bc39f06c6)) (q (w 0x78c29348f98342 0xcaa47dc58f0b26 0xdac19548fd8862 0x114c19548ff8862) (w 0xb243b44901889a 0xd24225490385aa 0x241e232832a920b 0x1dea484c54d116d))) (q (q (w 0x15243ca490b83e6 0x243e26e8794921b 0xfb40a349118f26 0x244e1f983c4828f) (w 0x17aa48ac5d70a85 0x19fa315c62b0e26 0x19fe19180011162 0x108a458c3ff0655)) (q (w 0x24662258917885a 0xca4238491b8046 0x210c0cd491d864a 0x247e1b184d89087) (w 0x1e6a490c4310be9 0xd741a749238c12 0x12bc19484b0924b 0x12c61f184c8895f))))) (q (q (q (q (w 0x1312493c6c30ded 0x24ae0b589298fc2 0xb12496c0f702d5 0x1c5c319492f8516) (w 0x17fc3f585ca9263 0x1fbc26247eb8b52 0x24ce438871c8fdf 0x122c49ac5ff08fa)) (q (w 0xdd433f49378c12 0xe942b9493986de 0x14dc17185a49277 0x11f431586aa927b) (w 0x1aae2d385c68c57 0x244a49fc54f0a61 0xd8401c4913896a 0x14442ca4039803a))) (q (q (w 0x1ab649886ac86c3 0x106c208c4110cfd 0x119c230832a9263 0x241e22f89069283) (w 0x24ea458c3f91161 0x250e2ca858f045e 0x11f437186f50d61 0x68a371c3730a6e)) (q (w 0x7140dd800903fe 0x16442b5832a8deb 0xaac17f4945913a 0x1f842644947854e) (w 0x4ac0b5494982da 0x12dc1a3844a9297 0x253e2458480929b 0x26a46dc8db04b1)))) (q (q (q (w 0xf2204dc3cb0042 0x5b24a8c05900a2 0x22431cc5ff0c72 0x187433d868e92a7) (w 0x150a347c00106f6 0x1b024aac37d0ac6 0x198c35346c1924e 0x214c15c46638572)) (q (w 0x10ec427816e90a7 0x255e24687ee924f 0x172428c85102d5 0x145427d495980be) (w 0xf4c264495b837e 0x257e0ed81ca92bb 0x1c8e2ff87230d4d 0x1c742ff4961887a))) (q (q (w 0x25960de82c892c7 0x1c724b3c48b0fdd 0x17fc38ac7150e2e 0x122c38ec5e50e2f) (w 0x1a1e343832292d3 0x13024b5c02d024d 0x1a9a38cc7190fd2 0x40c4b046a78d86)) (q (w 0x25b631487248fd3 0x19924b7c5ff05d6 0xae439286658cfa 0x8c1e2467d8bfe) (w 0x1c542f349718792 0xc3c17347158bfe 0xf144b8835292e7 0x12dc1a983c692eb))))))) (q (q (q (q (q (q (w 0x1fde3fb87de92ef 0xb0c16280250395 0x25ee081816a92f3 0x13aa3fdc7fb0bfd) (w 0x34c162497d8a0a 0x14640df84fa81a7 0x1a0e341832292ff 0x13e427d8029069d)) (q (w 0xd2e1a585009303 0x1f9e27c87e70a01 0xbaa4c1c0210795 0xdf44ba49858272) (w 0x51e1958147130f 0x12024c4c1df0a49 0x434239498b8272 0x1a14191498d8896))) (q (q (w 0x156611085588d0b 0x13ac27881d30a1d 0x1c6638c85fe83a7 0x1f41db8691098d) (w 0x1ace36186b28d23 0xae2361c96d0bfd 0x16c1c242b98206 0xb9a4b6c5450a86)) (q (w 0x1a5436742e78d86 0x17fc3f684c68d2b 0x11fa367c48b0d87 0x13623f6c5ff1266) (w 0xf3c2644933885e 0x2646288858e931f 0x5b241dc83b0bfd 0xcb41dc499380fa)))) (q (q (q (w 0xb1401282c2932b 0x3b606580ec932f 0x1f7a422c4b71089 0x12dc48247df8c16) (w 0x25960848964920b 0x2258c60f0961 0x1874000461b8c36 0x185630a80008c3b)) (q (w 0x230bc6170001 0x18fc0cd40018c32 0x18fe320819a8c33 0x66a320c6430335) (w 0x191c0cd46438c8a 0xc8e34083228337 0x17fa322c7250bfd 0x1c3c34445ff8e42))) (q (q (w 0x18b6387862c8c8f 0x18fa30ac7110c29 0x1c44191463f8e22 0x1a0638486c68647) (w 0x185a344c7090e01 0x1c2432046178e12 0x1a0e38486828c83 0x190a000c6f10001)) (q (w 0x1aec30d46438de2 0x1a1635d86848c37 0x207230ec67b0c39 0xe84470467b83be) (w 0x1b1e001888c8d77 0x259a378c057113d 0x182436747018c12 0x1c2619683c48d9f))))) (q (q (q (q (w 0x120c21f81690775 0x17fc438884d1072 0x1652387c9630e3e 0x15cc117819d0a4e) (w 0x25ca390c8fb0e23 0x6c0e54725825e 0x22361d28592903b 0x210e285850d1085)) (q (w 0xb223fdc7fb0b05 0x216c1dd489f834a 0x25ce096897a91c3 0x5b24ccc56711f5) (w 0x26761dd899b90fe 0x1541c3499f825a 0x268e1e583c51343 0x163c2ca822f0ae5))) (q (q (w 0x17e41198570934b 0xcdc197867e934f 0x26ae43889629353 0x128c1fd818d09b1) (w 0xf744cd83b6935b 0x4b4496499b80fa 0x174427982c2935f 0x1fee2a787fa9363)) (q (w 0x17ec28a822b04e5 0x26ce2b3858f0b26 0x43c4dac1110011 0x2034313816a936f) (w 0x26ee38b85e89373 0x10ea4dec41f1271 0x106407b847f10e6 0xcb4077843e937f)))) (q (q (q (w 0x270e356847e9383 0x15400183530795 0x25d44e3c387138b 0x1c942cd847e9393) (w 0x166c2f449cb8bd2 0x273620c87ec8b37 0x180a4e7c54d0a85 0x8400449d18966)) (q (w 0x275607b843a93a7 0x275e19b832f1271 0x1b6a4ecc6850db1 0x15744b649db8c3a) (w 0x18e6096863893bb 0x88c2ab86850dd9 0x14c446a86a48ddb 0xdcc19a84dd0872))) (q (q (w 0x1b7449f49df8832 0x1b762d484dd0fbe 0x17d24f0c17b1259 0x14444c049a7934e) (w 0x124c09789ca93c7 0x4b4249847e9397 0x34e06c80d293cb 0x17024f3c2ab0bf5)) (q (w 0x9e418049e98556 0x27b645386ae93d7 0x5840ae80c901d5 0x27c6011844a93df) (w 0x163a4f9c4230895 0xdcc49a49f58a06 0x17d44f485fa926b 0x27de1cd854293d3)))))) (q (q (q (q (q (w 0x14c24fcc3d90e31 0x187434549fb89ba 0x129c254832a93fb 0x1bba500c5fb13ff) (w 0x10bc49046ef8c3e 0x120a501c9e91243 0x281e20c8a058272 0x1792504c5a90e39)) (q (w 0x144c27c4a0b8a9e 0x283e043861c941b 0x1682508c2a70601 0x175c3014a1389b6) (w 0xd7c1ad858e942b 0x164c1b28590942f 0x286e0df82c89433 0x28761c9838f0769))) (q (q (w 0x15fc2c283970ab1 0xe3c29845598a0a 0x16a45054a1f872e 0x288601781e69417) (w 0x288e280835f09f5 0xa424fac9f509d5 0xc1c1818a258546 0xd8c1b48828944f)) (q (w 0x28ae0a083029453 0x3541624a2d841a 0x28c645884d8945f 0x165a502c3731409) (w 0xcd421c4a338a9a 0x24541028574946b 0x11345184a378a96 0x140c5194a398966)))) (q (q (q (w 0x187e30f87069467 0x174251dc1e905c9 0xa40e44a3d8b4e 0x10fa51fc4fb09f2) (w 0x150a20ec41d01fa 0x146c1954a418abe 0x1164227832a9487 0x291e28b84f8948b)) (q (w 0x292627c835d1301 0x292e23584630655 0x1742526c55f0b1d 0x186c3264a4f8b6e) (w 0x159418c85fa8c9b 0x294e18a85f894a3 0x3541484a558b6e 0x167a52bc2ff0606))) (q (q (w 0x137452cc71f114e 0x273e1b689ce94b7 0x13ba52ec28f0595 0xaac2e14a5f8a06) (w 0x159418f85fa94c3 0x174c3014a638ba6 0xf561ea893894cb 0x299e18e831f0345)) (q (w 0x28d24dec4151379 0x22c45264a698832 0x1c8e3918a68949b 0x165a535c8a70e3d) (w 0x8cc2fc4a6d84de 0x29c607a816a94df 0x17da539c06b0159 0xdb43844a758ad2))))) (q (q (q (q (w 0x272e18789ca8e13 0x20f421c870908f9 0x58c23f47098d3e 0x157c1954a778876) (w 0x29ee1a384f894f3 0x29f61e2835d12e9 0x83a53fc37d0655 0x13742754a818452)) (q (w 0x205a542c32d1507 0x2a261e48a8780ee 0x22545c13908fd 0x1a341bd4a8d811e) (w 0x13842a1437b90c2 0x169414d85b28d1b 0x9bc2c94a8f8b3e 0x2a4e36085829523))) (q (q (w 0x10ec21c8015067d 0x2a5609c8170867f 0xcac54bc56313d1 0x174c4674a998ba6) (w 0x2a7602983c89537 0x1574514892108d9 0x29061be8a40953f 0x13b2550c3270959)) (q (w 0x5ba0d5c50d0356 0x10643844aa38206 0x2a961b683c88e13 0x722553c32d09d5) (w 0xe6c47a4aa98042 0x2aae1c183c891eb 0x163a3ebc37d0fad 0x14444228aad873a)))) (q (q (q (w 0xdf41e24aaf87d2 0x23061f488c09563 0xcaa4c3c325130d 0x2ace2ae8a291242) (w 0xd1c42289a10795 0xc94194846c9343 0x1c461ce871088db 0x23ea55acaad1349)) (q (w 0x196414347118e22 0x196613c85a4850f 0xf2a55bc1c70695 0x245c4a64a87950e) (w 0x35c067894c9573 0x13e41b487e69577 0x2afe35386fc957b 0x27a2560ca4f0345))) (q (q (w 0x291a561c3290ace 0x76c0e44a47868a 0x2b1e1d0832a958b 0x1612564c3290ae1) (w 0x1b061f184b10d82 0x10e2565c4190875 0x14142c24acd8832 0x3dc20c89268b0b)) (q (w 0x11f4439843e924f 0x2ac04d4acf8832 0x2a6624e8a988137 0x268a568c35d1345) (w 0x2b4e192835d1452 0x127256ac8f70be9 0x1b9256bc4d908ca 0x18a41744ad98d32)))))))) (q (q (q (q (q (q (q (w 0xcac1d2858e95b7 0x2b7e28884f895bb 0x1c12570c3e7120d 0x173c2c747058c36) (w 0x2b962b385f515c7 0x188626286210d7d 0x17442e1c4310b85 0xf8c54984b08d7f)) (q (w 0x2b9e0f485329527 0xc0a574c12f08fd 0x8241834aeb840e 0xd2421687f895db) (w 0x16a43bb4aef920a 0x4c409a861c95e3 0x4cc09b861a95e7 0x128c24f832a95eb))) (q (q (w 0x2bde1be87d8893f 0x2be618182a3060d 0x2b16010824d1589 0x95257dc09104ad) (w 0x8241814afd84da 0x13842a54aff8bae 0x2c0e13382549603 0x962582c0970799)) (q (w 0x17e2583c8db039a 0x106443a4b098546 0x1043474875959a 0x95c45e82589617) (w 0x2c362ea85fa917b 0x241a444c0f71111 0x95a526c45f149a 0x6ec27d4b0f84da)))) (q (q (q (w 0x131441f847c9623 0xcd44708a68907f 0x120c439843891c3 0x15141ce83849627) (w 0xfd426c4b158a96 0x2c663538aca962f 0x4fc0ad4b1b901a 0x3240b04b1d81c2)) (q (w 0x77c0e640c982ba 0x2c860dd8252963f 0x2c8e18180d505fd 0x5b2592c22b0b25) (w 0x69412c4b27825a 0x2cae27185009653 0x13b24fac6d113e9 0x1c2596c6e10e1a))) (q (q (w 0x15342994071845a 0x2cc618485f6965f 0x224a599c2a70521 0x2cb259ac19d04ce) (w 0xe642034b2d834a 0x2ce60688008966f 0x22ca415c82b0795 0x81c5134b3b8436)) (q (w 0x2cfe0e182c8967b 0x13e428081df0391 0x2d0614082b68393 0x1cca5a1c42d1209) (w 0x2a042a14b4587ee 0xd1c2804a818a96 0x2d261a381c8968f 0x72c0cf82930589))))) (q (q (q (q (w 0x6a44594b4b8592 0xa042d14b4d8362 0x2d462708546969f 0x902206c39f0819) (w 0xe0c2714b538caa 0x23c4415894c96ab 0x110c3fc482b868e 0x17cc5304b57885a)) (q (w 0x8401185008be7 0x26941af83ca94c3 0x144427d4b5987de 0x2d7647a84d896b7) (w 0x17ea5afc5d50be9 0x2b8456b4b618ada 0x2d962718a3e96c7 0xe1a53cc89d14f1))) (q (q (w 0xd7c1a94b678736 0x2dae151829296d3 0x21b25b6c35d06a5 0x146c2c74b6f8ba6) (w 0x15141ce854a96e3 0x22403d872e96e7 0x2dd619a83b88e5f 0x10ea5bbc0891131)) (q (w 0x5fc3964b798206 0x12642624b7b8f22 0x2dfe2b0854496fb 0xeea5c0c3d9076d) (w 0x2e0e3d287bf066a 0x15fc5c2c3d90f19 0x2e26044878c970f 0x7e60fc861b0c9d)))) (q (q (q (w 0x954129805113a5 0x2e2e14882fc93a7 0x274a5c6c2070011 0x7f45c7c3031646) (w 0x17dc21a85c09723 0x68a5cac5fb1727 0x4241654b9783fa 0x16541d085729733)) (q (w 0x288c1a74b9b8b22 0x1e4c19a878e973b 0x174c5c98a50973f 0x295a528c3190aca) (w 0x239c2e04b938632 0x96410088bc91cf 0x2cd62b48b349743 0x8042b2c5650a89))) (q (q (w 0x23641814ba38ba6 0x239c2df4ba583fa 0x122c24687628b7f 0x239e438887a8ec7) (w 0x1d4a5d3c4e309f5 0x16425d4c781091a 0xdcc1da4bab8aba 0x2ebe1b983b6975b)) (q (w 0x2c525d8c1c10595 0x3445c54bb38bae 0x13743b84bb585fa 0x2ee61d28570976f) (w 0x2eca5ddc3a700e5 0x8242a54bb38412 0x1d8e3b188a0977b 0x17dc450cbb90bf1)))))) (q (q (q (q (q (w 0x94c1048b9a9773 0x6e60dc8afa977f 0xcaa57dc5d7174d 0x95a1fdc3fb0802) (w 0x2ce45d3c01f004a 0xe7c24e84ac9783 0x2dfa5e1c43513fe 0xda44c44b7f8402)) (q (w 0x2f162e189898ba2 0x102620483250815 0x852205c3d9098d 0x16025e3c25700a6) (w 0x216c1da4bc98a0a 0x279c4674bcb8872 0x2f0c2fd48cf8aba 0x14442c849e78bee))) (q (q (w 0x203434c83b69787 0x228a5e7c373179b 0xc542fb48a386da 0x17da5e8c5d50b6e) (w 0xdcc2404bd38aba 0x2f5e201832a97ab 0x14ca5ecc3690a51 0x146427d4bdb83e6)) (q (w 0x157c289832a97bb 0x2f7e24285fa8a27 0xf225f0c0590291 0x2f8e25a83f5012a) (w 0x22043dd860d0f99 0x248e49187909103 0x12344d787e10985 0x27fc18f85fc8fc3)))) (q (q (q (w 0x13743fa85fe97cb 0x14942c682548feb 0x1064241436586ca 0x2fa61b987c697cf) (w 0x15fa5f5c2a70585 0x14c1294bed8de6 0xb0c068829297df 0x2fbc12b4bf18592)) (q (w 0x12c1d4807297df 0x2fce0ad81610bf6 0x29e25fac3251281 0x29e65cd85d10862) (w 0x2fde5f882f10585 0x10645658abf0b49 0x78c0ef8256957f 0x2da41b283ca97f3))) (q (q (w 0x2d661928b5886cb 0x2fee19283870fa5 0x29c25fec51d1735 0xf643b54bff82ea) (w 0x2243b54c018eea 0x301607b873e9807 0x11ba603c5bb0655 0x1aea604c3250652)) (q (w 0x10d42f946bb845e 0x29562ea8a548be7 0x28b2478c4b711e1 0x181c4774a2d8bae) (w 0x2c761898b1c91df 0x22b2605c3ef16e1 0x174c46748ad8c0a 0x2ec60888bb0919f))))) (q (q (q (q (w 0x2b4a4d7c175135d 0x180448c4ad386c6 0x102e307840a9233 0x2a7a528c1a114a1) (w 0x12dc4d04a9f8ba6 0x2ace2e98ab29343 0x20aa51bc5d7146d 0x5d43f0482b896e)) (q (w 0x2ff60ce8bfc8fc3 0x1faa3fbc60b0fed 0x12d40a347eb8c0a 0x27e630789f8828f) (w 0x2e1a549c60f1525 0x1408c4b878c1e 0x182c5054117822e 0x282e0038b3c8233))) (q (q (w 0x2bba220c44116ad 0x236c1b24aef896e 0x1566305855886cb 0x22a59ec2290ae1) (w 0x27c25abc6170c5e 0x1a7c56649f1803e 0x303e26e84ec981b 0x304601484f5163d)) (q (w 0x304e39383db0ead 0x16c60ac2290429 0x2fbc60a453f8a7e 0x69412b4c1584a6) (w 0x140e54c1780ee 0xa8c1624c198526 0x30761df85009837 0x307e0e181b71125)))) (q (q (q (w 0x30863cd854f0a65 0x184a611cbfb06a5 0x3445b54c2580b6 0x2c4a5b5c2c90586) (w 0x309e1e4832d06da 0x2b32614c05713a5 0x288c2944c2b909a 0x199c16c4a2389f6)) (q (w 0x6fc5f842d98c7e 0x150c02d820e8c7f 0x176430146678a8a 0x21d63b18874985b) (w 0xb12617c2ab0ba1 0x15d2618c5d1054e 0x14022bac54516e6 0xdcc4864b9d973a))) (q (q (w 0xe0c309490d86da 0x303435e4c338006 0x30d656587aa981b 0x1ec261bc3730905) (w 0xdcc29b4c398b52 0x163c1d489a49877 0x30f60028142934b 0x94a61fc0cf0285)) (q (w 0x17542fc4c418402 0x31161d480749887 0x150a623c0950161 0x11ba1dec593077a) (w 0x72c1604c49888e 0xb12160c005019e 0x17545ca4c4b821a 0x31362b485fa972b))))))) (q (q (q (q (q (q (w 0x313e2b485bf14e9 0x2b2a628c2890345 0x13744be4c5381ee 0x175c1048b8e98ab) (w 0x3166079861c98af 0x314262dc3e3098d 0x31761838303062e 0x317e189828905f9)) (q (w 0xb22630c09104b1 0x31441624c63804e 0x21a643484e298cb 0x16fc633c5d50bed) (w 0x31a61ee88ee8b7f 0x22862ea88a118cd 0x17542df8ac90b81 0x7c16448a19142))) (q (q (w 0x11a408a4ac98042 0x962636c45518d7 0x50462f4c6f8382 0x31c606782c498bf) (w 0x200a639c28f05fa 0x8bc2a24c75918e 0x43c1624c778aea 0x31ee0e182c298f3)) (q (w 0xb1416481bf18a1 0x31fe0df8b9c98fb 0x1c5e30287171159 0x196a640c51d0d7d) (w 0xc0232dc2d501f2 0xeea641c5d5062a 0xb22642c80d0d32 0x18ec40b4c87836e)))) (q (q (q (w 0xb0a645c07d1913 0x40c6024c8d8516 0x2f6c37d85a0980b 0x174c46546fb89ba) (w 0x1bee14086fa9197 0x28f2647c511147d 0x229c31a4a3d8a06 0xdcc3cf4c918b42)) (q (w 0x2f6c46f82b69927 0x237e14084dd035e 0x143c1c8842913b1 0x16942d0835903ae) (w 0x90427684f10a6e 0x212426e81f311be 0x1be433088d50da2 0x6bc14082b70cba))) (q (q (w 0x40c07a87468cc3 0x1d9c0f987728e8f 0x276630686c291bf 0x1e0464ac60d0fdd) (w 0x56c0258072992f 0x18343f84c9982c2 0x29c609c8a709937 0x4e464ec12d0ea5)) (q (w 0x1d0407b877e993f 0x1cfc07b876c8eff 0x203c40b473f8e8e 0x6bc32847478486) (w 0x90c32983b68ca3 0x1d1e03d87468edb 0x18d2407cb530c89 0xfdc2ca4b539856))))) (q (q (q (q (w 0x102c04487e29857 0x328e30385fe9943 0xcd4652c0890775 0x32a608182ba994f) (w 0x220a2b2c2050ac9 0x1e7a655c9230b6e 0x22454a4cad8112 0x55c03684aa952b)) (q (w 0x20430d4caf82b6 0x2d3e20c8b4e9963 0xde1b380a9006d 0xedc19a83730f79) (w 0x1f3c3cb43678772 0x1dcc0d787bc9967 0x9d265ac2451032 0x9d605980af03c2))) (q (q (w 0x32de09c807b02d9 0x179a3a3c1f30e8d 0x16a43fb4cb98b52 0x32f610b85749977) (w 0x125624b84950d0d 0x125e0e381090591 0x288a1a5c1c50695 0x225fcc4fb17f2)) (q (w 0x17c0ab4cbf827e 0x17862f085a09983 0x1c6a661c13f0601 0x1dc552471b8126) (w 0x33161058254954b 0x2762663cc8d17e1 0x23542994cc9891a 0x333624584c69997)))) (q (q (q (w 0xd02667ca611739 0x334e30e8cd18d16 0x174266ac1350c21 0x6ec5ee4cd78a22) (w 0x3366077889897bb 0x336e5e182291735 0x328e2a78ccb1945 0x191266ec4050b25)) (q (w 0x99c0d14adb95b6 0x942670c26b19bf 0x21040b84ce3834a 0x181c1f18ccc9083) (w 0x339607f8610999b 0x2eaa1f3c3e71281 0x8458f4ce78a2a 0x2ba62468ae8963f))) (q (q (w 0x292a214c4290b65 0x117c5184ce98ace 0x33b62d38a9a99d7 0xfee26c846107f5) (w 0xf22677c28105cd 0x1f52206c7d3081a 0x12343614cf19002 0x33d607f816e99e7)) (q (w 0x13b427883590a1d 0x22741d2832a99ef 0x69c15b4cf98b26 0x5a415e4cfb85a6) (w 0xad40b84cfd848e 0x4c466a42b5848e 0x339607d8ce499ab 0x241a67fc48b0e2d)))))) (q (q (q (q (q (w 0x340626c84a38946 0x1692681c5b51181 0x137c214c5a10852 0x96c1224d058e0e) (w 0x32c60428cb09a0f 0x164a682c6cb1a09 0x29ac2d04d098aba 0x342e672861894d7)) (q (w 0x5c267cc42f19f1 0xfcc2ca4d0d8c76 0x34460f58d0a9a1f 0x344e112822f0a91) (w 0x164c2ca856b1485 0x2f5e1fe8bd69487 0x7cc1724d159486 0x346603580b29a2f))) (q (q (w 0x2cfc1618bef1781 0x13746514bc18386 0x346e03d87309947 0x34764c482a71789) (w 0x279a68fc4dd0b49 0xc242fe4d219432 0x12143f74d23890a 0x33c667886449a4b)) (q (w 0x293c693c3690a49 0x1bbc2ad4d29833e 0x34ae1b683c68ddf 0x1ff2696c36313cd) (w 0x1b7c29b4d2f8a0a 0x34ce26e8d3192c6 0x33da69ac1b717e1 0x22440b4d378db6)))) (q (q (q (w 0x34ee242898a9a73 0x237269ec1a117e1 0x1541c248dd86e6 0xfee0c783fa9a7f) (w 0x16426a0c0551a25 0x1c043cd4a7994f2 0x351620c88ba9a87 0x1da26a3c48b0f99)) (q (w 0xc5c0d14d499546 0x122c2624d4b8626 0x353e0b98d429a9b 0x13226a8c4190b45) (w 0x81c51547e38fc6 0x2b2a6a9c6011457 0x50462e4d5581de 0x356628a8c2a9aaf))) (q (q (w 0xc0a6adc0771131 0x357e1198d5d8452 0x1d926a7cd4f0f21 0x358e11e8d6184ae) (w 0x359612d8077034a 0x18ca6b3c32d078d 0x25c46d48e791ce 0x31861048c609ad3)) (q (w 0x239e09688e712e5 0x35ae119822b1785 0x22626b6c11f0589 0x9626b7c7651712) (w 0x14b42d04d718132 0x24ae096892a8a5b 0x219a091c123055d 0x146427f48678c02))))) (q (q (q (q (w 0x5540a783009ae7 0x181c3db414f8c02 0x10bc1b4846e82ab 0x122c4dd4d758ba2) (w 0x147413885949377 0x99412a4d7787ee 0x1d0a6bdc1fd1af3 0x2240b748eb91d6)) (q (w 0x6dc12b4d7d81ee 0x1be46a84d7f84d2 0x36062d38d5192c6 0x18d46c1c84d1595) (w 0x1cb403d8aa31b0b 0x361e08181730312 0x24a64b9848d1251 0x5cc3b48d870eaa))) (q (q (w 0x292a6c3c7910eca 0x8a41098d898ac6 0x53c17f88670bf6 0x24526c5c6010636) (w 0x302c5004a7f94fe 0x280618d86010ad2 0x1954396807b0489 0x28043b28cb30c8a)) (q (w 0x77c6c085d09403 0xb240d28a0118a2 0x353c13c8189023e 0x219c0044a019b0e) (w 0x353c18d8a01132e 0x164a500cd871136 0x1a3a6c6c26f0ad2 0x15b4256438f871e)))) (q (q (q (w 0x35442d38c670bf2 0x36044c44d8f8c02 0x9e46288c7d1aee 0xc646c74d818592) (w 0x353c08f84631b02 0x361c500819504f2 0x360618c81a29403 0x28066c38a011ad9)) (q (w 0x292c4ff88c115c9 0x183c3cb846b08c6 0x353c3c88d878c02 0x1da46c68c509b1f) (w 0x12341fb8d7711ce 0x1e4430787550f2e 0x353c0b98d8f032a 0x5ac40a876891cf))) (q (q (w 0x11fc35a880112e6 0x1d54246812d0832 0xc6418a81a29b1b 0x362c6c687909b1f) (w 0x5cc6a78a0111ce 0x21660d7885891cf 0x1e3a500c1db147d 0x16fa473c4b711ce)) (q (w 0x1da251fcc67054e 0x168a494c7551252 0x1fbc453848511a6 0xc6c30084190e3e) (w 0xcb456648d382e6 0x36364ab87549b17 0x353c13c88d302e6 0x1e5a469c8e71106))))))))) (q (q (q (q (q (q (q (q (w 0x1574659872d1526 0x219c2a682290426 0x53c18d85fb05fe 0x24a40b986010312) (w 0x353c473888302e6 0x2054565414f91a6 0x24a6246892a90cf 0x26e435384770875)) (q (w 0x3bc495c80d0fde 0x234c0a78173058a 0x1e3c3c888e71106 0x9c42c8414f896e) (w 0xf643f848d38a3a 0x2a4e0a784b891cf 0xc646ae4d4f886e 0x34845214d5d8c02))) (q (q (w 0xc0c53a82250b6a 0x348630083191aba 0x18046aec3191899 0x364e67488d29b23) (w 0x1d5a6cac60114ad 0x122c39d4d9792ae 0x357e3008d5e9b33 0x1ba26cdc80102d9)) (q (w 0xc4c5084d9d8c22 0x1a8c4a94a118c02 0x1e444918d8c9b3f 0x2a4e22e8a929b43) (w 0x1e6439683db13b1 0x11e45e64da38f1a 0xf6c322880102da 0x1cbc3c68da30e5a)))) (q (q (q (w 0x53c549876502e6 0x2f3622e878e9527 0x1e446a78a931106 0x365e0b98d969527) (w 0x12b62c983fd0959 0x29d42b4826f0b6a 0x368e18c86011b22 0x220c0c48d970f3d)) (q (w 0x364421a84ac9b2f 0x9bc3008a750ad2 0x367c4418d8c886b 0x6245e688831b2e) (w 0x53c0b987651526 0x117425c414f9a9e 0x9c444882c8895b 0x20440818d849123))) (q (q (w 0x1dec3b4817314eb 0x25ba549c14f0f1e 0xc7c6264d4f83e6 0x36460f18272989b) (w 0x32da6cbc1f315b5 0x18ee0b9872d0c76 0x5cc31d81891b19 0x53c3bd87910eca)) (q (w 0x1e446c381948c77 0x199a0cac8831246 0x34244c8826f09c2 0x2ba26c3c6010aba) (w 0xbac33886b30832 0x1d546c3879503e6 0x4e40ca818907ee 0x53c3bd878f0eca))))) (q (q (q (q (w 0x1e5c6b682791246 0x18ec44187910c1e 0x2cda0cac4b91526 0x15742a48d091432) (w 0x1174441463b8c02 0x2e2440b8627101a 0x1d940ca84b70ef6 0x19fa0a7c173029e)) (q (w 0xe5437641958266 0x295a2f4c5e50bd2 0x1bb630081a3040a 0x292a549c26f1a31) (w 0xc4c0ad8157074e 0xe342404b3781ca 0x12244b186c310e2 0x35dc54981a29a33))) (q (q (w 0x50465f4d6d87ee 0x361e035815c997f 0x320a61ec0031879 0x5726cfc1a318a2) (w 0xfdc5494d259a4a 0x369e38087789b4b 0x361a6d4c1390ecd 0x3245f04d87863e)) (q (w 0x3544094dab8756 0x164c6c8858e9027 0x36b607381589b23 0x2d826d7c0e5024d) (w 0x36c618f86010952 0xd026d9c5150b29 0x193c34581fb1186 0x4cc09b8af50c3a)))) (q (q (q (w 0x215e42b82469187 0x227e0f4889f048d 0x330a6acc2711ab1 0xa244bc4cc3851e) (w 0xdac4ff4db5833e 0x15344fd4db7824e 0x36e61fe87dc93f7 0x1ac1028561046d)) (q (w 0x4346dc88909b77 0x640a0809e9123 0x164c05b80b31abe 0x36ac0ae4d5f80d6) (w 0x12044de847e9b57 0x2c563008b149b73 0x28fa6c4cd8917a1 0xf4c2604a3f8c02))) (q (q (w 0x36fe18e81a29b7b 0x16926e0c3d30fe1 0x37161408dc38832 0x371e12d80770165) (w 0x20726e4c4870d0d 0x8cc5cd481d83ba 0x122c3e34dcb8b22 0xc8411881589b9b)) (q (w 0x151411386668463 0x18c0564dcf8c02 0x17ea6e8c1211496 0x28ea6e9c5430736) (w 0x1f444f385490612 0x180456a85b506c6 0x18046e78dd29477 0x157456a88289b9f)))))) (q (q (q (q (q (w 0x1d526e9c6010a22 0x12342fc8dd59062 0x375e2ed8601090a 0x28ea6ecc5a914b1) (w 0x28ee2ae89910502 0x1bb60d183190dd9 0x1a9c6edc41916f1 0x27ec2c94ddd901a)) (q (w 0xedc12d8797079e 0x2e241b988591702 0x37743c784b70f1a 0x17fc46a880d0d32) (w 0x27ee3c987950eca 0x29063008a411495 0x29fa6efc6010ac9 0x37743b44a7f8ac6))) (q (q (w 0xdb45c087969bc3 0x378e300854b1196 0x379625b878d09c2 0x262c1e983391185) (w 0x122c4a783b70776 0x230c1b68b009187 0x7a410c8de50f36 0x1e345c48859048e)) (q (w 0x19546f0878f096e 0x203432286990d66 0x1e4c0d787910c02 0x1e444fd852b0ed2) (w 0x1cb2461c7690eca 0xf3c1ed859304de 0x2c06256888293f7 0x1bf42768a3d0b3d)))) (q (q (q (w 0x106426e8b190da6 0x12dc3c78103035e 0x1e4c3ca8b010ed2 0x2c044614a3d9106) (w 0x379611281a29bc3 0x37846f3c4e11481 0x220c3078797147a 0x230e3b287911186)) (q (w 0x6c0d28d070169 0x7260e4850114c2 0xf6c196872d09c6 0x19541db83bb079e) (w 0xdcc40686450d32 0x1cb251ec7650f2a 0xcb41e783db0392 0x1e440a78a3c8393))) (q (q (w 0x1d945c4878d1186 0xeec0e483b6947b 0x37743c741c98eca 0x28f4683c769096e) (w 0x1da46ed878e947b 0x7244e78b869bb7 0x1f9434c86550de6 0x1e34300880d0c8a)) (q (w 0x2e1e6ef81a2939f 0x2dec27f832d0c45 0x20a46c981db079e 0x362428886ed1756) (w 0x66c10f8cb88c47 0x10940d18685052a 0x157428985150f36 0xee43cb83d107a6))))) (q (q (q (q (w 0x1404281832d139e 0x91c0d281a709f6 0x7a42a682290486 0x7241b6854b0a86) (w 0x1e343b487650c02 0x191432a880d0d32 0x2cc20e4c7e50e26 0x4e42d08cef0b4e)) (q (w 0x168210fc6010502 0x169c09481e9056a 0x28fc2fb8c8305fe 0x255a15ac601062a) (w 0x20c4138875516f6 0xad40d185bf19ce 0x180410f877b14a2 0x195440686270f22))) (q (q (w 0x176c38f88a70c8a 0x16b4688421f8aba 0x33ec2d082eb02e2 0x27aa15ac2810272) (w 0x11ec3aa85a51062 0x35bc0b881790252 0x189c3b28b890c02 0x1dec38f88a7101a)) (q (w 0xd643558dd68a27 0x187434583411b7a 0xad428980fb01fe 0x1e441ba84b9086e) (w 0x189c3b28b890f1a 0x18a4332880d106e 0x229c3f2870b0c8a 0x2e041dc85db0e3e)))) (q (q (q (w 0x1e4410f879707b2 0x1d945c4878d09ca 0x87e40686990f32 0x4a40b880ff1b71) (w 0x26ec6de83090602 0x1acc31386010916 0x1dec2d4880d106e 0x16a42d082790502)) (q (w 0x72426d821f0f36 0x1da43c8871f114e 0x1e643b28b890f1a 0x28f4461814f095a) (w 0x87e58d878e8393 0x2f0a0e4cd070391 0x323c27d8ce903b6 0x18a451d42b58a22))) (q (q (w 0x136c14085a10dfe 0xd066e985a7056a 0x11743c781030c45 0x23045c483410ef6) (w 0x138c6e988290b6a 0x183c3cb8511056a 0x230c0e489231106 0x7263b287910ed2)) (q (w 0x104215ac9db0a1d 0xddc1b883d30362 0x2dd420e87f50872 0x17fc41c8335194e) (w 0x31921a0c71f109a 0x1cb43bd89fb1122 0xf6c3cb81f30a9a 0x2f3c5c085370a62))))))) (q (q (q (q (q (q (w 0xd043c7810d06e6 0x2e242ff883911aa 0x1e443c6876509ba 0xd063ca87930392) (w 0x17444bc851d1311 0x9e443343718586 0x137420c84118b4a 0x1e4c38f88a7109a)) (q (w 0x1e541a084b70f1e 0x2e243b243418392 0x1e5c2af8a4a886f 0xee41b683d90a86) (w 0x20ec19a8601194e 0x2f343b2878d0f22 0x13841a08793086e 0x1e343918792886f))) (q (q (w 0x15342d489688a1f 0x18046f185450f36 0x227c289c80d0d32 0x4345c486450caa) (w 0x10dc3cc850f0f1e 0x1d940e4879109c2 0x107221bc78d0682 0x12241bd868f0666)) (q (w 0x106423f8483090e 0x16fc0b48aca8b7f 0x21342958081010a 0x188e4b188710e3e) (w 0xdb42df803b1501 0x4e40b884830202 0x1064295860105ba 0xc941948a7e8b7f)))) (q (q (q (w 0x290468e46859496 0x2c6c07782c50592 0x188c2df877b0d0a 0x258c438880d0c4e) (w 0x13843b2871f109a 0x1e4c1d684b70f1e 0x17340ea82d88b7f 0x91c27385ad0432)) (q (w 0x6942d285a3048a 0xac416282c904f2 0x1e645668acb01de 0x213445386230b7e) (w 0x17fc38f870b1092 0x1d9408d84190fca 0x1e4c25b878f075a 0x16fe0bc875489cf))) (q (q (w 0x1e441a084e7086d 0x10de58083418392 0x35dc67488c11b21 0xdc44bc85b5033a) (w 0x139e0f9898486e3 0x35dc6b68da318a1 0x188e03b807b0e5a 0x159c1f488b70489)) (q (w 0x3bc1648a4b034a 0x1dec6da8623157e 0x1bfc32a862909ce 0x1e4c26e84190b4a) (w 0x53c22e878f0eca 0x1e5c21b837104f2 0x248c44187910c1e 0x379c3ca81c90682))))) (q (q (q (q (w 0x220c3078797086e 0x1d521a0c7910682 0x9e44d84371891a 0x13e221bc5a50b4e) (w 0xb22311c5111b16 0x306a347c5011382 0x6842db8bb91aaa 0x5e44ab46ab8c02)) (q (w 0x36c4448c7550ddb 0x188c52586ab0346 0x138c4bf871f109a 0x68a311c45d0f1e) (w 0x2cdc62e80090406 0x4a409c877b1136 0x21c44f2847f0eaa 0x138c20c897f12c6))) (q (q (w 0x122c3c784970c02 0x11743c886230f36 0x188e0a781c90682 0x2304355c5671321) (w 0x1e5c66b85b51496 0x227e3c889230c1e 0x1a1452585631b9d 0x296445384368d0b)) (q (w 0x106434284db0e3e 0x1fba21bc45d0f1e 0x21c40b1c47f02c6 0x10642458b1b12c6) (w 0x188c21b879b0f1e 0x1e4422e84ad113e 0x10d221bc3410392 0x1dec63e83191abe)))) (q (q (q (w 0x1e5c12284e704b6 0xf6432a86290e5a 0x2f3c32283cf07b6 0x1d945c4878d0f22) (w 0x312c13c82c9034a 0x10dc4418341029e 0x1e5425c81c9021a 0x171c2818a48829f)) (q (w 0x1c2c1a084e30b52 0x10dc44187990fca 0x91a21ac14f0f36 0x195438e88a70a5a) (w 0x1e6432285a90e3e 0x312c1648279034a 0x10d45c4848b021a 0x10dc44181c90f22))) (q (q (w 0x1e540a7879b0eca 0x169c6eb8162829f 0x140c13c85c709ce 0xcb407784f9058a) (w 0x138c20c8acd1596 0x1c7c42687e50e16 0x1e544b188710cd6 0x10d620c8a7682c7)) (q (w 0x58c3cd848b0e02 0x21c438f884d0f22 0x58e25b878f12c6 0x12b609b83790905) (w 0x7243b28163029d 0x10dc3cc88830682 0x27a447a8548829f 0x1f74228845b0ac6)))))) (q (q (q (q (q (w 0x136c2d085a90f36 0x69412381e90a26 0x180462582c904f2 0x1e643228655021a) (w 0x12e45c4871f114e 0x220c0e487650f22 0x58e3c6814f086e 0x32c42418047048d)) (q (w 0x137c3648af50c36 0x3f416282790b4a 0x2b2c0d2801501de 0x21c432a868f159a) (w 0x258c322884d114e 0x1d9420c84e50e3e 0x144e25b878f0a56 0x106442688a70821))) (q (q (w 0x1e3c28984db0e3e 0x53c0b18883096e 0x53e21b81c90682 0x303a0b1c1e31bc9) (w 0x29a43de41c9835e 0x30ea208c7a30683 0x4ac0b6443789ba 0xdcc096899a8a27)) (q (w 0x5e40bf87268a5b 0x183c30487ca8c47 0x1a3e0ed82c88d0b 0x1ccc296c1770a59) (w 0x227e0bb875a8e4f 0x24aa45bc17d0e85 0x24ae3c788c381ee 0x8e40a78743116e)))) (q (q (q (w 0x201a4abc4b70976 0x205c123877b1062 0x3bc09482c9034a 0x1954400816f02da) (w 0x2e242ed86450c02 0x8e40a78957116e 0x18e43aa48078976 0x53c5c488b7100e)) (q (w 0x201e4ab84bb0472 0x1e6a4abcc7d1a39 0x53c40388b712ce 0x1e3a403c4bb0472) (w 0x1ab45ea4967896e 0x5f4461496982da 0x199e2ae866682fb 0x1382461c8c71865))) (q (q (w 0x1724c2c19f0c7e 0x4e43c549898736 0x26c661886be9337 0x2af23d2cb770f49) (w 0x67c31f49bb868e 0x2241ec87e28c7f 0xa2469386be8fc7 0x22be3f288ae9383)) (q (w 0xd1c3fc49cf8a0a 0x1f942ef8bec93b7 0xf6428287f713f2 0x27ee28a8b9a93d7) (w 0x21142c9839d1345 0x9740cd4a3b868e 0x9c2248924947b 0x28fe0ec82d8924b))))) (q (q (q (q (w 0x2322497c105125d 0xa40e548c98a0a 0x25e460c8bf09483 0x1b0613086c094a3) (w 0x29de0df81e309f5 0x3112411c8230485 0x6401b4235846a 0x29fe11c8cb2806f)) (q (w 0x31d2540c2b11809 0x182c5e44abd8bae 0x2cc63068dbc9603 0x199a59bc26f1b75) (w 0x12dc4ed46678ba6 0x232630588c893b7 0xb025e4c1a1189d 0x18344ae42c181aa))) (q (q (w 0x2cde18b8b3692bb 0x34523fdc6070ff5 0x5e44944bed84de 0x47e08f8dd09253) (w 0x30662c0854f0e6d 0x1ed2622c2290345 0x3dc4a54c4b8a9e 0x24ce49984709297)) (q (w 0x28c2627c4930e2d 0x2b444994c6588c2 0x8cc2ba491d923a 0x2b4614780088aeb) (w 0xa1a63ac1c31445 0x2f043b242878002 0x188c44f87329967 0x227e04b8c328c47)))) (q (q (q (w 0xf2265ccd5b04a1 0x34d2674cb510496 0x12742fd4cfb833e 0x344603483aa9a0f) (w 0x31d25e3cbc704a5 0xa3c63c4d1599f6 0x356e0bf84b09a4f 0x64a662c08d1989)) (q (w 0x64e05a80b100be 0x1e6a6afc1dd0395 0x2e241234cbb9976 0x1e4c65d87969adb) (w 0x25461183ca9977 0x359e1e78d669847 0x2d441e4822f1149 0x82c1c1809704aa))) (q (q (w 0x3626565878e914b 0x367a619c08f1865 0x36462ea83030632 0x17541838c83172d) (w 0x28ac6618008972f 0x652515c5d50636 0x16ac24483df010a 0x1fbc64d88991372)) (q (w 0xec07787650fee 0x43c49545ab8012 0x16ae3a187930b56 0x257c6af808f0325) (w 0x326c481878d079e 0x1cb425d89cf11ce 0x1d0c3c985050d82 0x16ae2d580090eca)))))))) (q (q (q (q (q (q (q (w 0x24aa481c1411121 0x22dc3a185ab1a4e 0x62402f8d248b57 0x2437687550636) (w 0x1e4c28286c10e5a 0xc0418d88908d83 0x1d942ea86c1051e 0x2409f88908d83)) (q (w 0x367a360c6c11206 0x2282376cd910406 0xa240048a2d0406 0xc6c1818301051e) (w 0x22462ea81790eaa 0x240e0bc8cbf0ea9 0x32ec2d586c11122 0x1b0656883008b57))) (q (q (w 0x1dea2d5c5ab0f2d 0x16ac448c0ef19e2 0x18741ef8dc89257 0x2d2a4e7c4c9098a) (w 0x23c5554cc3800e 0xc44ff8d869557 0x330a692c0af04ea 0x3622495c5ab1256)) (q (w 0xcaa661c0ef021a 0xfc41f589ff1b5a 0xfc602f808f1a4a 0xdcc26084870ab1) (w 0xf641dc8b810662 0x1d541f88b890f1a 0x232439688b702f2 0x203435e86f30d32)))) (q (q (q (w 0x1d942ed87930fca 0xfc665d892b02e6 0x205c0428081139d 0x203468c86bd0c4e) (w 0x1d94260c1390fca 0x156600480b90ef6 0x27fc6c38dbf02b5 0x49c495c02f0062)) (q (w 0x5e43aa89cf81ba 0x5cc45b8b7b020a 0x32ec25d80090ab2 0x49a1f8c3f10b56) (w 0x1e522acc0dd0312 0x1e3455583c7150a 0x141464d88e7079e 0x1cb4542c71f0e1a))) (q (q (w 0x1d943f286f31192 0x349602c80510f26 0x349400480b90981 0x2d2a260c77b0eca) (w 0x22dc40686a71986 0xb02661c4c1000e 0x22dc0a28559005e 0x1bcc464872d019e)) (q (w 0x130466180090fca 0x2c2160c7650f26 0x22260c95f1abe 0xb041f848c9819e) (w 0x3322160c7970b56 0x68c6b4878d07b2 0xc5418c82070eaa 0x175410383030636))))) (q (q (q (q (w 0x121c316886087e3 0x1fbc258808b07be 0x1f9435e88e71936 0x205c09c800d1a32) (w 0x2034313877b19e2 0x32ec1f882390076 0x12c439643f18582 0x1e4c3f286bd150a)) (q (w 0xfc61f8805900a2 0x1e3439680951afd 0xa3c5cb88e70962 0x16ae3f286bd0012) (w 0x6945d08c8d0345 0x35fc1e5832d111e 0xf3c3c6872d012a 0x1af464d88e70962))) (q (q (w 0x2438f870d0fca 0x2a160c481568c5b 0x1e4a5cbc0d918f1 0xb0465d85ab0c5a) (w 0xa3c18345ab87e2 0x1af44c74ba18412 0x120c196883d0796 0x263e309836d1626)) (q (w 0xfc4004813f1b19 0x10644c74c8d8b56 0x239c3f987a1012a 0x1eb42d581291936) (w 0xb041f88c8d0c5a 0xfc400480d518f2 0x28ac2df43f18b56 0x5cc66085be8b57)))) (q (q (q (w 0x18b614982a3054a 0x1e3c25d8b7b10ce 0xb123d6c80d0d4e 0x16ac3d6810d0c5a) (w 0x2425d8b7b116e 0x175418d86c08b57 0x1fce49585588f5b 0x16fc25d89cf16f5)) (q (w 0x16ac0b988b7020a 0xb061f882c11976 0x35522d5c1410b7d 0x219e3c7880d0d4e) (w 0x582495c5d30a95 0xa4c15182a51b6e 0x22dc0038173058a 0x1e32433c8670b7e))) (q (q (w 0x103c4c7c795186e 0x136c22583cd1256 0x69427784ed065a 0x219c45b810d0592) (w 0x203438f86b30e1a 0x15c2d587930a0a 0x4a402c804b00a2 0x219e06a8c708b57)) (q (w 0x32ec16085ab0012 0x1dc66c42c187e2 0x37041f0808a87e3 0x187430b86870c5e) (w 0x1e5a1f0c00d01fa 0x2fc24142c18582 0x24ae1b68be68b57 0x19fa160c2c10f31)))))) (q (q (q (q (q (w 0x2b3408080fd0666 0x273e35383339596 0x67c5ca81e9165d 0x1754376831b0606) (w 0x1e4c3ca879b09ba 0x2a7602d8a9c9457 0x258c36f87011455 0x23457e4a2b9b1a)) (q (w 0x28ae50a8a2a965f 0x347a646c419107d 0x1eb46a14cbb8832 0x22515ca2b1b1a) (w 0x1e6a5d0c5d71742 0x1fd43ca4cc18fd6 0x2a943c64cc38f26 0x137469c88170a6e))) (q (q (w 0x2a963bd879503e6 0x332600388911695 0x2a9465b83f70e59 0x28ac6644aa58ef6) (w 0x332648b88ec996f 0x20321f0c3e1102d 0x1fbc2448487139e 0xf843c149cf8076)) (q (w 0x121c2448acb139e 0x1fbc64d86270d4e 0x1e3c11c803b101a 0xf2c1968cc287c3) (w 0x33241648097034a 0x1c64d83cf1122 0xf8665b8a2b07c2 0xf8410588cb1a85)))) (q (q (q (w 0xf8616084e1196e 0xcca4ccc9990655 0x273e20c8411095a 0xf3c566832d150d) (w 0x13243598627139e 0x1af42628489090e 0x2034353878f0fca 0x120a4e7ca2b0ef6)) (q (w 0x184419f813d06ee 0x541ab88610c8e 0x1ef405c8acb159a 0x1e3c4e780090832) (w 0x1dec40686b30d4e 0x122424384c907c2 0x28ac3f286bd098a 0x23b455287928173))) (q (q (w 0x2e4004810f01a6 0x258c36f880d0c4e 0x28ac3b282c107c2 0x232c1138bc886ef) (w 0x350c3dec5d30cce 0xb041bb8a2b09c2 0xc941ce88fa86ef 0x95a4e7c9a3078a)) (q (w 0xe1413581b7077a 0x150c4678ac30346 0x32321dec5d30aba 0x150c1b683bd090a) (w 0x350c59a85d30aba 0xddc1f0878f0172 0x1e2a05cc4e10582 0x2ab41c343bd8e02))))) (q (q (q (q (w 0x1dc45e83c90cf6 0x19ee53289cf102e 0x43c33d8b9711d9 0x20343f88627079e) (w 0xb040048d430ef6 0x28ac1f083770172 0xca41f489988173 0xa9c15185fc86ef)) (q (w 0x6dc12943e18526 0x89c333467b84d6 0x2bac3604a2b9196 0x2a961538b08950f) (w 0xf12556cb9f0f19 0x21946a14aeb9182 0x120c1b987a09613 0x184c20c84110666))) (q (q (w 0x2f84094878f090e 0x2e40a480510076 0xe4c40686b30d4e 0xcce58487ef0fe2) (w 0x2f841e488911991 0xf3c05c814900a2 0xcce1998b090fe2 0xcca1c9c31d0bf9)) (q (w 0x350c53280b910ce 0x16402886128173 0x1e6c24584348667 0x219e5b689ce8823) (w 0x2dec3c7850f07ee 0x224605c82c10976 0x36c584c42d0841 0x374082828f166b)))) (q (q (q (w 0x21344388410972f 0x1ef4208c71f12c6 0x143c6198009172e 0x138416088910f1e) (w 0x16fc25d8b7b116e 0x18b416348918172 0x130401781a318be 0x2a740478da5015e)) (q (w 0x24664805f07ee 0x16fc25d8b7b02e6 0x1e6a163c8b7021a 0x5cc657830919fe) (w 0x13062df84bb16f6 0x18b606e810d0fe5 0xb1c06e84510982 0x22dc5bd85bf1122))) (q (q (w 0x2e40b982c10976 0xfdc3de8866858f 0x13843c7850f0822 0x104648184bb16f6) (w 0x2466483f712a1 0x22dc08684bb16f6 0x22dc208810d145e 0xb1e05c82c1058e)) (q (w 0x1e32208c3f71555 0x219e3ca87f3886e 0x2cc1fb89630dbe 0x17c0468cc503d2) (w 0x1e4c2df8173165e 0x224625d8b7b04da 0x1e543cd84dd1bb1 0xa3c3d680db081e))))))) (q (q (q (q (q (q (w 0x37408287931742 0x240e2df88b70012 0xc341c888430b8d 0x1c5c4a7871d0616) (w 0x1e6c212848b0b52 0x1c2c3bd81390982 0x13064b188710fca 0x143c54f83f71845)) (q (w 0x2dec0b9862d0f1e 0x16fc45b80090976 0x22dc00480dd0982 0x1e4c44889030b7e) (w 0x130616080b9058e 0xd4a316cc290011 0xfdc1e580b50062 0x5cc3c7850f012a))) (q (q (w 0x12ec5bd826d116e 0x9b431680d518f2 0x2e425d84c116f6 0x1e6405cc2c1058e) (w 0x70404c88bc858f 0x1421189048983 0x1448d450f9686 0x113422989988c5b)) (q (w 0x64238ec3f308aa 0xdf4480484382be 0x23ec2af89009123 0x240e2298891108a) (w 0x2922482c003070d 0x76c5fe491b8a22 0x323c28884fb145f 0x2aae1038b06953f)))) (q (q (q (w 0x1da2512ca25060d 0x30542c94b4391d6 0x1e4c3288768972f 0x1ab454546519712) (w 0x9b43964be18faa 0x1d540ba874297fb 0x215e0d78856982b 0xe6c689839f1119)) (q (w 0x308e3038796911b 0x24fa625cc4b0f6d 0x21f43cb4c5f86e6 0x32362df879090fb) (w 0x2a8265bc55d1431 0x2340044aa1864a 0x33663078796998b 0x1e6a689c4530939))) (q (q (w 0x27943ab487790ee 0x1e4c42b87689a3f 0xf6c3484d259712 0x27ee0ce89fa8d23) (w 0x34e602f806b0425 0x35ca6aac3d90f89 0x7142804d5f8376 0xdcc6aa4d73869a)) (q (w 0x1eea6aac3bb0772 0x5fc3484c4b9896 0x1a46611879a82ff 0x1eea6c6c72f0485) (w 0x1baa0aac68502aa 0x279c47d46818d02 0x1c9c3db46858aba 0x163a393c75b0f6a))))) (q (q (q (q (w 0x23a43d34d918a3a 0x2ec4087800891d3 0x15a42e14bb18596 0x2fba6c9cbc319ae) (w 0x7c12c4d9f83c6 0x368e14782bf0012 0x271a637c01f18dd 0xfcc2c98975073a)) (q (w 0x36b657289069b4b 0x1d92428c0f710a1 0x1dc03f8db584aa 0x198e331843a9b6f) (w 0x318a442c8850871 0x5ec3964c638052 0x213e427843e9b77 0x732331c0f90cc5))) (q (q (w 0x161c4b640218042 0x2c7c12a4dbd87f2 0x106468f4b1f84a6 0x1eba68fc79d0f52) (w 0xd9e1db837306ce 0x32760b587d51939 0x5ba6dfc3351065 0x7c3164dc180fa)) (q (w 0x37260fe82368c5b 0x5625c9c5d51725 0x7cc3b64dcf80be 0x28bc57d476d86e6) (w 0x1aaa517c5110bae 0x21a45ce46ab87f2 0x222c6378da300aa 0xb0c5f88225045e)))) (q (q (q (w 0x21a60e18b3f1782 0xee26e8c28b18f1 0x15ac6884dd38112 0xf4424484c69a23) (w 0xc5c0358dc887a3 0x2fae5f58cd69b93 0x375e00180070229 0x30e21380c30cfd)) (q (w 0x2cea33fc1d10481 0x2ec021801303a2 0x5bc0b682450486 0x2cee14e88010caa) (w 0x28826eec5691649 0xd82510c1bf0a2a 0x2f0a117c991045e 0x183438c4ddf8ac2))) (q (q (w 0x378647b81588e33 0x15226f1c8f7016d 0x1c6144de78742 0x56409280b69853) (w 0x15226f5c06d1bd3 0x37b62e9837d0ac6 0x226f7c1c11005 0x1d0a6f8cd71012e)) (q (w 0x13743c94df382f6 0x37de03e872c9beb 0x31441298d4104b1 0x35062eb8207057e) (w 0x37e62d289ed0905 0xb2416281c115a1 0x37f62d4879a9bf7 0x29a2576c5d715d9)))))) (q (q (q (q (q (w 0x140242dcb7510b6 0xfcc1174dff8386 0x201e40387909c03 0x18044b684a10bf5) (w 0x213c0b84e03896a 0x157465b8d06909f 0x164c2708dbc9a0f 0x12d43008bc30b22)) (q (w 0x68c1338a509b7b 0x164c4c8858f0a3a 0x18046964e058b6e 0xb3416886ee9c0f) (w 0x219c3c94e098e86 0x336447b8e0490cf 0x18042fb85fb0f22 0x2e1a702c8831246))) (q (q (w 0x381c4c88d9109c2 0x2e1e30085f70b6e 0x11fc3c6841912cd 0x168437e86b317aa) (w 0x348417f812904f2 0x147426e81a3044a 0x164c4c8858f0f26 0x12142fb85b70b4e)) (q (w 0x2e1c3ca86010bf6 0x248c3c88cd91c0a 0x248c3008d2d1106 0x198470486fa92cf) (w 0x1d940a787950ef6 0x894133888d14ae 0xcac0d1838b042e 0x163c5b887930a3a)))) (q (q (q (w 0x1da470385931322 0x169c2db85b512ce 0x171430085f70bf6 0x183c49185db1106) (w 0x1c12330c79119b2 0x10a40d9841f06f2 0x229c2768ae90902 0x19c433686d10d66)) (q (w 0xa0443584dd0cde 0x176c44185c50f2a 0xa543c983090f22 0x248c18e8755025e) (w 0x235c24288f50d1a 0x3774281851d0346 0x18044c8858f16e2 0x1e4466c89231106))) (q (q (w 0x23dc46b466d8cc2 0x3d4328466f8c02 0x11bc0c2844509fe 0x53c1b188c10e86) (w 0x76c13585b50eca 0x164456a872d04b6 0x220c300851d11a6 0x1da43c88cd91246)) (q (w 0x18a4095886a830b 0x1e5426e85a10dfe 0x2f5c460863b0502 0x248c44185a70b6a) (w 0x180456a879119b2 0x1dec11582270612 0x33646b587930632 0xc7c3aa88830f22))))) (q (q (q (q (w 0x2b52222c9230cc2 0x2eba328c9230c02 0x137427686d30d32 0x18ec0d28db70f2a) (w 0x23045f8872d0f1a 0x1da432885b517ae 0x16443c98503088a 0x89c11583191ad6)) (q (w 0x19bc1e7879119b2 0x111644189230cc2 0xd8c164814f1891 0x2b540ed826b0b6a) (w 0x68c28e81850b22 0x220c300866f088a 0x6163c88cd91246 0x93422389770971))) (q (q (w 0x221c4cb8979058a 0x1dec33688f50ed2 0x68c18a82a311ae 0x163c5b88ddd0a3a) (w 0x19840c285931322 0x220c300879119b2 0x14742e841859246 0x18ee6c186ae888b)) (q (w 0x2ba435a88011295 0x1dec3aa81810832 0x35d42fc8a55063a 0x2914525878f0e86) (w 0x159c44186011956 0x1e44491818519b2 0xcb427c8b9e8303 0x10cc4188c988ca3)))) (q (q (q (w 0x1f542618755090a 0x22dc0cb80f7135e 0x2eb43c68d771182 0x159c2ed8883079e) (w 0x6040d1855d0f2a 0x6144918cd90ad2 0x20e435488010236 0x2b3434f86bd0d4a)) (q (w 0x13ec6fa44c38f22 0x16542d381db0b3e 0x1a8437c84c3088a 0x68c28e8795159a) (w 0x138c44185690302 0x248c0c28cd90aba 0x236a222c7910832 0x1a943b288d515ce))) (q (q (w 0x249c565807700f6 0x137445b872d01ee 0x13e43c687931aee 0x138c222832d0ca2) (w 0x15743ca854d0236 0x15a40c081a30a3a 0x220c66c81851246 0x1d0c52287910f1e)) (q (w 0x1e4466c85671496 0x6064418923030a 0x180426584cf1b59 0x6140cf8c80830b) (w 0x36143c744458302 0x263a261c1810966 0x17e42b188310272 0x60425a86010bea)))))))))) (q (q (q (q (q (w 0x20c409c82e88cc3 0x2dcc70181e90612 0x1e4c26e87950ac6 0x173c2cf84db1492) (w 0x21c437c86610b4e 0x2b2c35486a10c52 0x130c4d787550832 0x1a4461184cb120e)) (q (w 0x1e3c30080f7088a 0x11160c084b50966 0x1114330c4690e85 0xcb46e944458302) (w 0xcb427f8aac8cdb 0x4e40968dd48cdf 0x5ec33788888ce3 0x1d94396874300fe))) (q (q (w 0x76c13582711282 0x1e3c2c785950ace 0x21dc25a878d0966 0x604267844510fa) (w 0x15344ef879480ff 0x78c3c988fb1a12 0x133c03f85150a3e 0x1e3c222887710fa)) (q (w 0x60425a878d0966 0x19c431d8be680ff 0x1d0c21880f70bf2 0x159c1b989410656) (w 0x180468485930f2a 0x12d43c684b30f1e 0x176c0c084cf0996 0x235c6ee81a2888b)))) (q (q (q (w 0x180422285890bf6 0x60426784cb00fe 0x2ff43b2444586d2 0xdb44708ca700fa) (w 0x1e542af8dbd0a86 0x20e436884eb09ba 0x2ab427084390d4a 0x144448384190f26)) (q (w 0x1e3c300844510ee 0x140c25a878d0966 0x26bc3aa44458302 0x3dc0d184c3063a) (w 0x17d42fc87430ada 0x1a442e78469120e 0x1804265844510fa 0x1fc0c084b30f1e))) (q (q (w 0x263c4518482888b 0x264c20c863310e2 0x10143aa872d02ee 0x19c40d18ddd063e) (w 0x1e3c30085fb11ae 0x60425a878d0966 0x198228fc5db00fe 0x11fc35a8801135e)) (q (w 0x1e6c43b84930832 0x18ee0c084b30f1e 0x6042c784cd0a3d 0x2cfc3b444cd888a) (w 0x3bc08187930eca 0xeec56784dd1712 0x235429884db0ca2 0x121424086b11072))))) (q (q (q (q (w 0x153422284b30f1e 0x13342ae879506e6 0x12d43c687550c76 0x21cc4c7451f8302) (w 0x138c20c8651087e 0x1e3c16280ef0cc3 0x60425a878d0966 0x147c552855d088a)) (q (w 0x1fc26685690346 0x147e30087550c76 0x1e3425986610f1d 0x19862228181096a) (w 0x157428f87690206 0x604259878f099a 0x26ba28fc7550c76 0x11a43a180f70986))) (q (q (w 0x1e3c3aa851f10fa 0x68a261c1810966 0x174448385b71b62 0x130c0c0844500fe) (w 0x40c16287688a3f 0x2a94330863b81de 0x13342ae85690346 0x1804252851f10fa)) (q (w 0x1fc0c084b30f1e 0x26940b044cd8986 0x29342e182ab055a 0x174426884cb099e) (w 0x1334155c69110ee 0x130e22281810986 0x4b43aa84450555 0x3112155c1810986)))) (q (w 0x17ec2fc83031422 0x1d5415584a514ce 0x4a409c812d0ef6 0x604300807f0986) (w 0x606135876480ff 0x155c6ad0905 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(16,1035927981128999055),(27,114910240563337),(28,109412682498185),(56,797222905616375946),(63,1826945),(77,4503209977636230425253699359350927),(92,614087780911355058662230925409),(97,28110587807869520008265734),(100,8117414157133615882380),(105,14161469587),(118,116560246309013),(139,117659959230615),(140,14020088512500718198876),(143,75262126214058377735159947),(145,9002857884217955852441),(162,12483526811),(163,71032878418060948539039944),(167,123160269013145),(170,138554573062273),(177,128105185681579),(190,70375254450201),(191,4722803382616337235985),(192,132503030800430),(194,1139547611097473247),(201,554660008236408864685138469000),(202,3099395317539115450374),(204,72846045714492562034884760),(205,222104838832168),(213,13208413748962376736809),(220,792729753027223687),(228,13208350699117684908079),(233,891425031574052344718489616454),(252,17531121683048928624328710),(271,14362345494),(279,1121528813870252205),(280,5111711970866114490478215791067284),(282,130302598029450),(314,594274089419844137426158207116),(323,17531416866987303042629638),(341,157785422118938),(346,297139463225581012236298698758),(348,1396163716999209010),(352,614090803521227667738425557089),(355,74961887318280646809354337),(364,2103172047373022330904),(371,576493741612089370),(401,216059672625224),(409,69521425946094034700296326),(415,103375185313601849316196424),(416,12618626915181089448015),(417,8191322757010028044430),(421,1040455772629491847),(432,1121528813870252208),(434,4726370957172189611122971573862534),(435,100953940049993599566864398),(440,10469777501),(443,76473708761179823164465352),(445,32039633624114613744893962),(455,32039965665507386935296006),(457,9335151509363249029277),(478,1135009367188783136),(488,12987084341975443939360),(490,34155253821952662949740550),(496,9335115471767855325330),(499,123709085573273),(504,83022725513248),(509,1013431976714248337),(516,1080987069898670224),(517,12987016787981905813536),(518,594278926894230729243063615630),(520,8892389111500119351435),(526,188022327394323),(532,112443752373287389384572978),(538,1558433493733269537),(539,1630361895893065770),(544,118211661652110),(566,136354475983053),(586,1837537373954220104),(587,127005875183751),(590,139103322218696),(591,123709890822301),(593,136904298963101),(598,190222692925451),(599,138553499295900),(600,1585329197751205905),(608,70729798237272470224715911),(627,1414189110826254383),(647,118211392749703),(649,1288061931168702478),(662,508965587066789905),(671,130305752514731),(684,5792966772361025167496),(690,9335178530411660140717),(698,623997346519062210572633743530),(706,111225898316026437949849648),(717,114852675792873177769017395),(725,1558286154745438227),(735,10469777441),(752,13651153624428450390066),(756,63140926257732844179407098236942032968),(761,16443482301),(767,3473536),(776,213856219643910),(777,69521425946094037854437510),(778,216055242899462),(779,218254266155014),(780,213308745809960),(781,222652312666118),(782,224851335921670),(783,205062408601640),(784,38690238458675448378785824),(785,123155772473377),(786,8228094636420488282251),(787,3514655),(788,3547451),(789,38690238400125903772926012),(790,122060220260487),(792,3383583),(796,70370891898894),(797,11946090519),(799,127006076756137),(800,218256548134952),(801,220455571390504),(802,3539072),(803,3187015),(804,229255959691314),(806,162179173138438),(808,1044959372725837895),(809,2744623),(810,3547439),(812,203421664428114),(813,38690090808156164995727385),(815,3449143),(817,3210102794784923336729),(818,3547447),(819,76473450479738993033724076),(821,3416379),(822,1504311682318065711),(824,12684591131),(825,13208332681418425950255),(829,1085468127255675049),(830,576491542320398358),(831,11142090152090762821673),(832,2990435),(833,218258695880776),(834,626473226892798890700562825404),(835,224306009833544),(836,3252597),(838,1126029664987168970),(839,100617193595030),(840,16913399937),(842,2941263),(843,1053965465020031072),(844,3514703),(847,3383639),(849,123155772080155),(851,3514711),(853,9335174030110903509197),(857,3514715),(861,130307833077937),(863,138555177107636),(864,75564800543959784178663558),(865,576514084792041504),(867,549710062648836114465542234251),(871,68725986951200),(872,3481959),(878,4612231016111888195658),(879,3416427),(881,3948044635120364806186),(886,9334894775043940892811),(887,37480832969660159670714408),(888,1126029664449683595),(890,8523206506205483950226),(892,3416435),(896,8389402656),(898,205060126621702),(900,15238010518364467462231),(902,3449191),(903,4722758341122505392198),(904,623996742093032377856596467912),(906,576529479565672508),(907,68727597662268),(908,66526963794000),(909,8523395675534191108231),(910,9335137995266167857359),(911,3440768),(912,623996742093032377856596476104),(913,70375657103439),(914,1414199006430904349),(915,72544183261996334654947407),(919,113259361722383),(927,117659959230487),(931,3947868970543292350481),(945,138553498763357),(950,32341717509559933328547854),(959,963872585039691799),(978,72543149811958446926594070),(982,76471457997153916479946886),(990,76473708761182573218447534),(999,95667176218673),(1000,14228791499),(1001,999912930287362190),(1002,157234122457110),(1003,8670969627573977489550),(1004,8191286726563405881489),(1005,123157785346075),(1006,14430077081),(1007,1693419988130340967),(1008,436896997979693081),(1009,38689795628721389667876886),(1010,3383424),(1011,9150666051479267770566),(1012,70374583222327),(1013,8389599288),(1014,70374918864922),(1015,70375254491168),(1016,70375254392864),(1017,1630416321987272746),(1018,576519583088295974),(1019,66528239034471),(1020,999915679401951374),(1021,563012083009585200),(1022,576522881690370096),(1023,116562259992721),(1024,3547423),(1025,1058448728514674830),(1026,11142297321521979711530),(1027,1008928924359458863),(1028,100617059221639),(1029,100617059246215),(1030,3506304),(1031,576487143736950822),(1032,1288077326143643680),(1033,100615717068947),(1034,12282380311),(1035,157234122457102),(1036,11142315338119512449038),(1037,8302034746099316695182),(1038,126455515504777),(1039,9261202387537900388491),(1040,132506722082992),(1041,1771099123350495248398),(1042,1288082823433101326),(1043,88521223381088),(1044,1139543212648366288),(1045,1040449725315334286),(1046,1044962122311065775),(1047,9335178533710799323338),(1049,188022327394326),(1050,1139513522008596634),(1051,3514721),(1052,3481935),(1053,2744448),(1054,3383643),(1055,4722803382616538562592),(1056,173174826385422),(1057,544750442739634438176733528204),(1058,1040449725382910154),(1059,1139534414675706009),(1060,3481903),(1061,123709286916174),(1062,3449175),(1063,3210102802479558344718),(1064,391851652635901977),(1065,1292563883072307222),(1066,626473226892704302462595039412),(1067,4722830383870988599310),(1068,4722830383871055749134),(1069,463918595744325646),(1070,1040432131183337622),(1071,3416445),(1072,213310893555784),(1073,932347939015483531),(1074,16980361403),(1075,1630431723405295658),(1076,69823362217050523160666285),(1077,1414163272303042586),(1078,16779059407),(1079,1139543211977187537),(1080,3416411),(1082,9298167905233891016730),(1083,16913465473),(1084,13208332673172088709158),(1085,190221686333466),(1086,16644964481),(1087,2744607),(1088,138555109933185),(1089,16644833409),(1090,3837386685927465205798),(1091,103916131229862),(1092,391851652635893774),(1093,1040432130981970062),(1094,9224457533572421099693),(1095,13208413754460270542886),(1096,1058469621920293067),(1097,9150670557827942449320),(1098,134702658117778),(1099,1035913683047768091),(1100,70370891841550),(1101,102816619372691),(1102,16174882992),(1103,71032878404550149321121931),(1104,626472622134709627167821955244),(1106,623994324020014200917109104779),(1107,3449203),(1108,8634076139426088599690),(1109,6494024117452704669832),(1110,1711436585998450748),(1111,70376865202232),(1112,132506252378321),(1113,1918659564040838266886),(1114,32340684347767820887670790),(1115,10201341985),(1116,11142315338119445266446),(1117,1666400589724663858),(1118,8633913992245169733770),(1119,1396148323836420118),(1120,132505379938511),(1121,619041052521112706395909251211),(1122,1126029114626760843),(1123,1126029114626662539),(1124,85222285721734),(1125,1139543212648317098),(1126,1139548159443116093),(1127,1139543212648267957),(1128,16645005492),(1130,3481963),(1131,1139548160517701813),(1132,103915594293390),(1133,96218677321870),(1134,13355929156954645553199),(1135,8633913996085943459883),(1136,463918595677175822),(1137,4280131072690821414986),(1138,1085497268072218825),(1139,576522881220599840),(1140,1135043459364593742),(1141,136349642858551),(1142,69521425950599287017750662),(1143,13577366650333239574576),(1144,1040449725315760270),(1145,85770296074299),(1146,14832722120),(1147,1810641),(1148,1080963428250878096),(1149,9150670557827942711496),(1150,16443343048),(1151,16443342985),(1152,15101255884),(1153,74962293205220158755963087),(1154,128656552321159),(1155,16711950540),(1156,132505110683697),(1157,102261762416683),(1158,1126029660623855691),(1159,15704318051),(1160,15705358435),(1161,1085491219147604166),(1162,1062978719843958971),(1163,1728658),(1164,1130521717258764434),(1165,9187564043226314358990),(1166,5030617005654268494683872586629272),(1167,1013431976714641568),(1168,139105000063189),(1169,16913268865),(1170,13826056343),(1171,47830903496718),(1172,70375253975062),(1173,190229135417370),(1174,1288077324331466777),(1175,100617461899411),(1176,3210107309380807507974),(1177,614086269754220192650973413528),(1178,576519582350196815),(1179,68725986967626),(1180,3099408829990284967942),(1181,1135037413930541228),(1182,916185040805901156987932467227),(1183,13356005721448725102666),(1184,15101165721),(1185,9298244509318241820880),(1186,1085495067773632685),(1187,1126034609567867050),(1188,4722803376016112959502),(1189,10551929455767185498137),(1190,1040449725517127830),(1191,1558314197057093658),(1192,999913480378343563),(1193,576504186167099418),(1194,9335178530411660304589),(1195,5111783786802234149630074586194070),(1196,61057026490673648194666635),(1197,1085494518957400233),(1198,12987052816778052313120),(1199,1035925232752582790),(1200,70374583222294),(1201,3408000),(1202,100616656593031),(1204,3948017606372419125262),(1205,5903647236803349586055),(1206,9224435015574619799756),(1207,576493191252230170),(1208,999913480378728583),(1209,1288077325875019805),(1210,69521425946094587946287304),(1212,1035928531555958952),(1213,1288077325875019802),(1214,13208413754460270772294),(1215,1121523315976364201),(1216,8560329705974331457736),(1217,8191291231262276378759),(1218,124807053500585),(1219,71032878404550149388493005),(1220,66800715464475091397607563),(1221,190221686227003),(1222,5030592245946530158944270576828599),(1223,1558374127755739162),(1224,1121528814205984976),(1225,1288072926284955665),(1226,1504311682318065678),(1228,76473708761179823500034248),(1229,138550948364315),(1230,2914918868503589240846),(1231,2914918868503589265422),(1232,8634116676221453066444),(1233,8634076139976448901318),(1235,76473782561672416254984396),(1236,26297235985448724523532298),(1237,2842752),(1238,1013431975707648145),(1239,157236001480729),(1240,1135044010865778838),(1241,5132068672589819325845846715908240),(1242,968374535333232778),(1243,118209782145162),(1244,70370891874326),(1245,9150666051479267893455),(1246,373842204814802950),(1247,50583373561881),(1248,623997044287575755326783643816),(1249,157786093273114),(1250,569519521350406864456052703371),(1251,4746653366775841286068112920764616),(1252,579425459811504063240736440520),(1253,114860719424489438734409757),(1254,70374918905882),(1255,614091105900292574227858055366),(1256,16779059415),(1257,792729753094414482),(1258,188022327492633),(1259,3210111814629904146450),(1260,544988887400448032),(1261,1040449725651345550),(1262,76473782548158868056817868),(1263,486447590541025359),(1264,1288077323928805393),(1265,75264524642109967228846280),(1266,190223900885021),(1267,9335178530960275210428),(1268,9335178537559157080276),(1269,38690238458684245210308687),(1270,3039579),(1271,544757697290793403921059741836),(1272,999917328870269063),(1273,8191322759208446902418),(1274,128457260727661745998151750),(1275,9224435015574619922637),(1276,62128917282895),(1277,9298244509318174343337),(1278,179771359182854),(1279,139103053611165),(1280,70126220951324129169359015),(1281,1139548161323139292),(1282,1558304300445851707),(1283,190221350682683),(1284,576529479901216860),(1285,9224214310052397531275),(1286,1085494518957547718),(1287,1842015679511912458),(1289,203424885801010),(1290,15772401851),(1291,132506990485703),(1292,132506990485680),(1293,127005875314838),(1294,1504253408134668358),(1295,1630361895557636173),(1296,72846303851798961763590289),(1297,9150666051479267508390),(1298,75564837437447382915825810),(1299,9224214310052061986962),(1300,139104396075209),(1301,76473450479738993235148974),(1302,1058449279075721355),(1303,76171588022775454071480489),(1304,8892344075504718610592),(1305,1085481871217631337),(1306,1540287703248683087),(1307,76171182131347189529133243),(1308,1085491220020125856),(1309,596757829619396427690647609520),(1310,14905478146905801613352),(1311,3874072990348069928984),(1312,1035937327380496551),(1313,9187564032779745624237),(1314,16711868620),(1315,1121523315976560841),(1316,1044962122311319758),(1317,16711778457),(1318,1121528814138884321),(1319,139104932921525),(1320,8486340044054479618216),(1321,9335178535359059812533),(1322,1139547609687875765),(1323,9224218816401273946282),(1324,70376529608786),(1325,576524531159326802),(1326,842273746773524627),(1327,1612416766616059942),(1328,127008760782983),(1329,1139539913106366621),(1330,16980467934),(1331,139100905865373),(1332,188023401275471),(1333,70376529608754),(1334,8892393620597372199057),(1335,9335178535360200933549),(1336,1288061932712230937),(1337,53199119357155448965939336),(1338,47832715681824),(1339,1040455771018895529),(1340,9298280541963551113388),(1341,1044962122311327951),(1342,8486502190685374505162),(1343,131951059410991),(1344,83568722632727),(1345,1612347497450889286),(1346,56825306493165181198278796),(1347,75564800543959785588080774),(1348,86446387393677248535420960),(1349,190221686292539),(1350,932325396946477190),(1351,112443752373287389384835154),(1352,1085497266528428177),(1353,72845455256526777952116878),(1354,1288072928097067030),(1355,76473782579684065045807309),(1356,9335169523212338495688),(1357,1139544862318485724),(1358,999913480378474635),(1359,623997044324487282064853745838),(1360,123160135016604),(1361,1288077325875019790),(1362,1139548159443640499),(1363,1612398074985767010),(1364,819750800968704143),(1365,69520134529876093897367686),(1366,126458200178759),(1367,9187564043225576104141),(1368,8670969628123868012742),(1369,139104396075212),(1370,9298244509318241714379),(1371,1040455772629557383),(1372,1040449725315334290),(1373,1040449725315375251),(1374,8670987630975357599883),(1375,53881908641814),(1376,1139547610493059240),(1377,9335178537559492624589),(1378,100067437764751),(1379,130306356682952),(1380,12282093703),(1381,22951944214),(1382,22951944262),(1384,842273747645841542),(1385,1139543211775746249),(1386,1139548161054703825),(1387,9335174021314206367904),(1388,2974031),(1389,576493741612023834),(1390,8892375600151817486536),(1391,1121528813870399686),(1392,136904298864847),(1393,1121531013564825808),(1394,76473782584190963208028365),(1396,1558298802887548957),(1397,8892330559207405863110),(1398,1058448728716075162),(1399,968387729405624455),(1400,1116992771535577142),(1401,224854087524358),(1402,27179311110),(1403,8670969627573977735313),(1404,1126002723327918234),(1405,1130531065322496166),(1406,1085463728873414798),(1407,1058449279075868826),(1408,13577348635934797389872),(1409,1085463729074946190),(1410,8191286724913870004363),(1411,8486322025257252274310),(1412,1753299),(1413,32039412254177976394047494),(1414,1139540462862303419),(1415,1085463728604979342),(1416,1044962122311000233),(1417,391858252524601370),(1418,8670987650768647307402),(1419,8302034753246746378385),(1420,28790415382),(1421,8590647318),(1422,8117409665079062012051),(1423,8597218666330316988586),(1424,1040428282691272873),(1425,1126003273486385299),(1426,1085497266528559277),(1427,157232310493198),(1428,96218677100583),(1429,128658364219558),(1430,1634898480936575074),(1431,1085463728873414795),(1432,12987052816778924777545),(1433,134702389682322),(1434,7896008188953822920851),(1435,8892389092256384262289),(1436,98416425255046),(1437,130868470732792170920804366),(1438,1080994218401956011),(1439,127005875363990),(1440,1396148323836420134),(1441,136351656902713),(1442,8892339564757392293904),(1443,1040455773166624934),(1444,69823804979453883109982342),(1445,69520097640890996886749318),(1446,31131758528153741401669642),(1447,1666395639640449079),(1448,1062978720112394410),(1449,19260956742),(1450,124808462950539),(1451,23575750664013640577925126),(1452,76171219020329538498928782),(1453,1121528813870399654),(1454,8302034746649408503968),(1455,1139544861982818491),(1456,9335178522163913654445),(1457,9335174021314206359712),(1458,8634121188615428358312),(1459,128657693171850),(1460,1049465171377447046),(1461,103916332572838),(1462,126458200121478),(1463,139103993340111),(1465,1126029114627170474),(1466,12322888959833724805134),(1467,576504186167099414),(1468,188022327492663),(1469,15033565217),(1470,12987084357369814319133),(1471,9224457533572756398253),(1472,12322934001327489499150),(1473,827016490278240978391219650574),(1474,113257281757265),(1476,13824811023),(1477,56826413423925238221193362),(1478,842269349062525062),(1479,9224218816400871252138),(1480,9224218816400871252141),(1481,9334894774494990540970),(1482,9335169523759611076788),(1483,72846414644858892733243558),(1484,824256599484997767),(1485,9298244509318241452204),(1486,8523413693231168536710),(1488,71031291808897980798419078),(1489,1139539913509036205),(1490,9224214306203972616334),(1491,96768768532615),(1492,1008908581582118970),(1493,1139543212648366256),(1494,1504261104783188038),(1496,7932924208295196278922),(1497,8670987641421523443850),(1498,56826413423925238221193367),(1499,1035927977034801206),(1500,76473782561672416254722220),(1501,995390085313699978),(1502,9224430507025579335855),(1503,623994626140594960057253593254),(1504,127005875372207),(1505,1121528814205984944),(1506,9298280541413661114535),(1507,8633913992795529773222),(1508,9335178537559492362413),(1509,3210102807980673679430),(1510,16711360598),(1511,576519581544865806),(1512,1139547610761617589),(1513,9335178535360469491900),(1514,1558304301116940314),(1515,132505379938449),(1516,136355549880488),(1517,13355929156955920621615),(1518,1121523315976298665),(1519,1139548160517439581),(1520,414376249654509590),(1521,1013423729169260689),(1522,9335151509361906786461),(1523,190221350682650),(1524,1135035757279961163),(1525,9187564043223428407462),(1526,1121528812594897041),(1527,96768768655499),(1528,102266863780006),(1529,5132068666241372136679530912972944),(1530,15101141145),(1531,1130507422601216166),(1532,74962256293718159898493070),(1533,8634076139426289926282),(1535,1288059731944095769),(1536,8855364996965891448886),(1537,927841582420713487),(1538,100065759387671),(1539,1139545409590984885),(1540,123159665287320),(1541,1121528814205788361),(1542,23690141766),(1543,1612347497450889254),(1544,128106460790951),(1545,7600761199081552486428),(1546,10470228001),(1547,96768767614991),(1548,7464506133608252709602844006023184),(1549,103916131229846),(1550,8523413690482456576143),(1551,74962293209700666021634215),(1552,13356577678601401155626),(1554,569519521350402341061121892486),(1555,549708249223177143685061689370),(1556,96768768565387),(1557,1085495067438088337),(1558,138554170392762),(1559,136904768463029),(1560,1121523862846480534),(1561,71032878404550149320876171),(1562,1540354232225103894),(1563,1558304300445851674),(1564,1135024761962668118),(1565,1630361895557521450),(1566,10470252679),(1567,85772310077578),(1568,1058442681200779430),(1569,1139544860908814523),(1570,130304208887976),(1571,62871780364736984255660168),(1573,9298240005718076661856),(1574,9335178533709792256157),(1575,68727597400093),(1576,842273747646120104),(1577,22951944217),(1578,13208413754460539248710),(1579,1058449279075877039),(1580,1841985993033531402),(1581,106390195001530327400448017),(1582,75564763632450092364177562),(1583,13356005721448725102671),(1584,8670811983992216232071),(1585,13356163207),(1586,8892344075504718184601),(1587,1139544861982556347),(1588,111225787599529898527817745),(1589,9187491976281393873030),(1590,1121520012408012934),(1591,824254950485975175),(1592,100617260589203),(1593,846779546565165203),(1594,74962256293718160435437736),(1595,76171551088751611135533226),(1596,118209782366355),(1597,127005875388591),(1598,1040434330542112918),(1599,69823804974949733793865862),(1600,1135044011469734057),(1601,1139513522210095258),(1602,576504187979350030),(1603,100617059377302),(1604,70372703862798),(1605,576504186972405777),(1606,15033663521),(1607,75264524642109965081100456),(1608,157787704016946),(1609,1008919573410086987),(1610,66526963793952),(1611,8264979081079198007328),(1613,66526963695648),(1614,1288131758478589974),(1615,12483526683),(1616,34155733486838173420224534),(1617,563012083009773610),(1618,1504245711217672239),(1620,1396163716999208998),(1621,134705208270977),(1622,1008919572671488015),(1623,5111721881337825933207185560600721),(1624,222654258888719),(1625,127005875372078),(1626,747786514375139103323181146126),(1627,1139543212648112304),(1628,53199193189172686738423830),(1629,1666390692912095282),(1630,76171551088751611135475757),(1631,102814874558598),(1632,16912425016),(1633,1053968765232398374),(1634,788210208870621318),(1635,102266863665299),(1636,69521425950597084236365958),(1637,1914089222441812010),(1638,12987070839973862440977),(1639,8523413693231168536719),(1640,15053002578592818323462),(1641,30830781564451929039388678),(1642,213858971246598),(1643,136905574195431),(1644,16107184225),(1645,623997044324487282614945054891),(1646,1085497267669303441),(1647,1085466478122492072),(1648,132503232192687),(1649,792729753094307879),(1650,213858702778378),(1651,9335137998015349260457),(1652,4787230567801684267853193982386351),(1653,9187564039927511089312),(1654,1139543212648267893),(1655,576493741612130330),(1656,70372703862806),(1657,576514083986341917),(1658,1288059732145324039),(1659,891425031574052344718489354278),(1660,132505983910064),(1661,102266863739049),(1662,767614100285683728870908674075),(1663,68727597703228),(1664,9187491980683265704093),(1665,9335174032310597722319),(1666,1010270902270517678032560750642),(1667,76473782548158867989561520),(1668,1139543212648169648),(1669,2029376059480614297610),(1670,70370489188366),(1671,1085495068646301872),(1672,72845898136035275971076235),(1673,139103322218711),(1674,74962256293718160636829871),(1675,11585037196439035723823),(1676,576514083785015322),(1677,963849490866233359),(1678,9298280541413661106343),(1679,12766281923774676959310),(1681,1139544861981777981),(1682,8486430115493780512810),(1683,118210050842771),(1684,1139547611030405301),(1685,936862535235256395),(1687,4722911480553876881456),(1688,576519582752784426),(1689,576519583088328746),(1690,837770148085883049),(1691,1010267275345448851108805279782),(1692,8633859946850014077069),(1693,190230343270459),(1694,102266863722662),(1695,113263389532303),(1696,581888342498510284646044065931),(1697,16912228384),(1698,1666400589724704818),(1699,1135043453593067613),(1700,1288129554824822798),(1701,103916399558813),(1702,1585337445967994912),(1703,4722848400468722704410),(1704,70376529518642),(1705,8228094636420488208523),(1706,100954161428872561093558286),(1707,75564763632450092364177547),(1708,1085494517682217105),(1709,193521630584849),(1710,9335178533709792370861),(1711,1121523314097250473),(1712,96768164479022),(1713,6494001589552519897103),(1714,3288653839),(1715,932356183070220359),(1716,932341341543014539),(1717,1121528813870096557),(1718,1360200340318011430),(1719,927837189340135446),(1720,932341341542989959),(1721,1040455773166362759),(1723,1121528812259319953),(1724,788225053955334286),(1725,842269349196734606),(1726,10551929466763308433433),(1727,824254950418817166),(1728,1139514622124392616),(1729,28253544470),(1730,19260956694),(1731,76472675437228434505547921),(1732,22952984598),(1733,22952861783),(1734,11142761241211866308650),(1735,139100906021032),(1736,1121528814205796521),(1737,9187564043223227039917),(1738,8228094636420958159018),(1739,4722848401019082498074),(1740,1134986277444886544),(1741,238046415110158),(1742,200662080110598),(1743,1049434931787513995),(1744,138553498763296),(1745,56524034381555443589898378),(1746,4888640139939974792731066107494576),(1747,1135007168165494816),(1748,102266795638811),(1749,4787193422950786419182440184782988),(1751,6678442016945168629896),(1752,1139533315029967005),(1753,1085494517749383337),(1754,96768432914478),(1756,12765561273608269152262),(1757,9663946777),(1759,1540287703248658454),(1760,1288072926284922897),(1761,203416228519986),(1762,1666385744035799095),(1763,7674566190327541407759),(1764,71333523232276441975726225),(1765,9298244509318241558704),(1766,1135035756072149085),(1767,66496823744058005491163275),(1768,118209782390931),(1769,1504246261309030447),(1771,117657945956491),(1772,576529479901134930),(1773,22952984758),(1774,1139543210836074669),(1775,9187564045425672847533),(1776,7711459685072970612876),(1777,8154253602084701175944),(1778,98967926169768),(1779,9224430497679931949226),(1780,4462645149058349939759838223540364),(1781,4462645157823652441288706662539409),(1782,1139539912234213546),(1783,8670811988390866698375),(1784,7637740269920173834383),(1785,10200817681),(1787,9664323599),(1788,441397848425512986),(1789,842273747377504394),(1790,16912425077),(1791,1040455772025577647),(1792,9187564043226247192749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b2222c5111499 0x138c52444c39b0a 0xcb403b8888899b 0x36742ad451f8792) (w 0x1d540c68df68b87 0x11f4242849309b2 0x10641fc807f11c2 0x1e3453486a110e2)) (q (w 0x1e4c232845f028e 0x1a443cd8a4d0a22 0x21dc22a878f120e 0x177417446619246) (w 0x1dec0f481391516 0x19841b6891516a2 0x1aa4350862910e2 0x13840a3878d14d2))) (q (q (w 0x157c28884190f26 0x1e3c22f8465149a 0x1a4443b890708aa 0x1e4a0a3c79b1246) (w 0xcb428185111506 0x1e341e483cb156a 0x1cb44938dc100ee 0x1d5468089ad02e6)) (q (w 0x1a9440086d1135e 0x1fc07b8acb0d52 0x11a43a184550f1e 0x1a4443b890707f2) (w 0x51e0a387951246 0xe122eec9ad0e59 0x4bc3aa46618736 0x1a4612287648cdf)))) (q (q (q (w 0x1e4a356c07f0c05 0x1bee196833515be 0x1e52418c37f00b9 0x21ce5bd872d0e8e) (w 0x2a2243bccd90f21 0xb4430f48a38736 0x86c14e84150b66 0xbac2d285a1117e)) (q (w 0x19ac37c865f10d6 0x137414086330c6a 0x1da407a81390faa 0x2ce2168c1470bb6) (w 0x112c40f82c313e2 0x13b419681a50ff2 0xf8440a45b389d6 0x1b5440088a30faa))) (q (q (w 0x68c6e884230b66 0x21cc26e876504ce 0x140c12d82dd00fe 0x1e4c2c782d10a3a) (w 0x23040a38593155e 0x1d0c5228877089e 0x11545bd879508ba 0x377413942d18b8a)) (q (w 0x1fc168860287c3 0x21dc0a38a450ace 0x360463342d188aa 0x9ca2d9c14717a2) (w 0x174c1be888d19d2 0x16cc3bd82d11536 0x164c2c785cf0a3a 0x29144608567155e))))) (q (q (q (q (w 0x1fc22a844f10ee 0x93459542d1828e 0x1b5646885fc8c3f 0x207e13981a11bba) (w 0x164c2c785150c3e 0xd1c4ed89030ace 0x114c4cc849d0656 0x220c43e83f3089a)) (q (w 0x21da168c14705a2 0x25c612461f9096 0x212e10882150006 0x1644439c51d0b65) (w 0x15a411385fc9147 0xcac4c8898691a7 0x1d92481cc0b1182 0x7cc0d2891584a6))) (q (q (w 0x18a436882e909da 0x4bc57486b50d62 0x1e443aa841909ba 0x159c28d89c89247) (w 0x34242c983610b2a 0x25de18c830292cf 0x261e43e846510ed 0x265e0a3807f15a6)) (q (w 0x1d924d2cb7b02d9 0x22243a149c984b2 0x26cc4a088898f1e 0x5cc03b82d1012e) (w 0x265c0a3849d09b2 0x26ce44183f300fe 0xeac0c580710b25 0x127419584710ace)))) (q (q (q (w 0x1c4230888880e3 0xcb416889751366 0x5cc1e480771226 0x265c0a3849d09b2) (w 0x1c644183f300fe 0x1e3c3bd8b53102d 0x13640b980710baa 0xf24196849d00ee)) (q (w 0x1fc44183f31226 0x1c64cb82d1028e 0x117c4ba86ab0655 0x10c466b488987e6) (w 0x26442b3832b1367 0x265c038897513e3 0x284603f814705a2 0x248a4d9c9b31181))) (q (q (w 0x8ac3bd85910a06 0x17f45f285b30612 0x51c0ce856911a6 0x10c4168878f132e) (w 0x248a541c7930f2a 0xc2418e877b1096 0x16340d185fd0b66 0x1744281851d0b0e)) (q (w 0x1e543c7814700fe 0x23dc541884b8f26 0x230421883e91566 0x265c4448a111366) (w 0x1c403f814705a2 0x22261d6861e80e3 0x1bf637e86a718a5 0x1e3c3a1851f0789)))))) (q (q (q (q (q (w 0x2b5c0b9846905a2 0x117c03f81471112 0x1c6038887710fa 0x1dea28fc077124d) (w 0x169c2fa85d50e8e 0x106426e86fd0b3e 0x13643a1839d02e6 0x29fc2348ae1120e)) (q (w 0x1e3c0a3807f10ee 0x1c447a872d05a2 0xf842fe46fd932e 0x259c2c785cf0a3a) (w 0x51c03f83e90ace 0x241c42543e185a2 0xb4403f8387138a 0x23d41f0832b0862))) (q (q (w 0x57c18f8071132e 0x1fc199804f028e 0x10cc1c3800305a2 0x23d411c83e10656) (w 0x1d523a3c071132e 0x1e441e787470fc2 0xe1c4838743138a 0x1fc37e83e11496)) (q (w 0x23d43c982d10f1e 0x14ac11c899700e2 0xddc1f989c687c3 0xf841bbc88310fa) (w 0xb440a3807f0a56 0x21da1f0c071132e 0x2acc195887d08be 0x1c44cb814706fa)))) (q (q (q (w 0x13ac2bc85308dfb 0x22a436888d5065a 0x249c21d80770d4a 0x5cc20c84dd01ee) (w 0x2b8426c8743138a 0x1fc43b879708d2 0x1e4c168878f06da 0x1e544cb807111ea)) (q (w 0x173c1c945798dfa 0x9ac2c781a30322 0x13646d2856704ce 0x1fc1f98469120e) (w 0x1c447a82d1028e 0x1e541f08765132e 0x2f821c9c5790dfa 0x1d5424681830c76))) (q (q (w 0x1dec18e82a30832 0x159c6558a550bfa 0x99c13583870346 0x51c03f8967138a) (w 0x23d439682d10f1e 0xf843b2899700e2 0x1e442bc86fd0f2a 0x5643aa41838726)) (q (w 0x1d0c3c881970fc2 0xe1c001804f0666 0x1f441f4843308c6 0x15e41c98183079e) (w 0x23d4168878f00fe 0xddc37e899700e2 0xb440a3807f0dfa 0x6420c1c071132e))))) (q (q (q (q (w 0xfcc30f4377863a 0x106409c8b128727 0x21dc4d989f087c3 0x60c4cb81471106) (w 0x68c4ad8a248867 0x17d42fc8569062a 0x15e643e81470baa 0x15e43c783e10ef5)) (q (w 0xfcc1e5832d09c6 0x1c02d805500b2 0x117c37e838710fa 0x1fc1948431085e) (w 0x60c038836d05a2 0x207c2c9461f8866 0x21f42c78515028e 0x22a412685008e8f))) (q (q (w 0x106409c8b13065a 0x17543c7877b09c6 0x1d1c13381a311ae 0xdfc2c9858f0a2a) (w 0x250447a86fd073a 0x1fc43e847107e6 0xdb44cb82d1028e 0x187c219818300e2)) (q (w 0x68c18f81908dfb 0x173c28c85fd06ee 0x138c23483c109f2 0x1c4483839d0ba6) (w 0x51c37e81830866 0x1fe419683e08307 0x1c41b6877b0306 0x51c2ea878f0c3e)))) (q (q (q (w 0x10cc03f84d905a2 0x10cc1d683928307 0x60c43642d18c3e 0x1c421982d111ea) (w 0x147c3fc4071932e 0x4b43c78851065a 0x115422f87550e86 0x13640c7818d02e6)) (q (w 0x276a0c1c07f00e2 0x159c2c984710156 0x1d0a168c3250652 0x4e44d1832d10a2) (w 0x130a1bbc78f0ef6 0x6343aa812d02e6 0x1c40c7874301ee 0x21da1c9c4550f1e))) (q (q (w 0xf0603883f707ea 0xf040a3839315ad 0xe4e43b887d00fe 0x29144b38589149d) (w 0xf042b485670346 0x220c6bb814700fe 0x29f21f0c39300e2 0x268c5228b6d120a)) (q (w 0x1dc19687f88867 0x19543868cb509d6 0xf22261c6e70dc2 0x14dc1b683ab014a) (w 0x25e421983290986 0x17f426e81f30546 0x173c3c981a30eca 0x96c137826d0a06))))))) (q (q (q (q (q (q (w 0xf842c9858f1322 0x220c3bd87951aee 0x51c2e985d500e2 0xe4c03f83c10d5a) (w 0x1aa44008c9c814b 0x9c164873f087a 0xf2c1968b6d1482 0x3694138826d0156)) (q (w 0x174c2ea871d0f1e 0x1ab41fd814715a6 0x13640c681730726 0x1c405283c100fe) (w 0xb444d0837687c3 0x13640b983e10306 0x175403880a507f6 0xf0435681470ba6))) (q (q (w 0x208a052c39300fe 0x4e40f9845d182a 0x14443b28b6900ee 0xf24441877b0f2a) (w 0x96c1368aeb12e2 0x23d424e89ff0b1e 0x2942f6842f19f2 0x17542e9839315a6)) (q (w 0x1fc03883c10d5a 0x1acc5ea4071828e 0x60e038878c814b 0x29a42a689f50d49) (w 0xb4626e833513be 0x12f434183d70e65 0xb8c5ea8483084e 0x1a240d182950852)))) (q (q (q (w 0x1d94375826d04ce 0x30ec0f781f30ab6 0x1acc36f86f9175a 0x13ac36986cd0d32) (w 0x220c2e281470bb6 0x60c1b988770aee 0xa146fc42e389ba 0x7bc2e14377883e)) (q (w 0x348c5ea439383ee 0x18a435983c185d2 0xe4c61d86e70dca 0xf5e1b985db06ee) (w 0x1b8c453842b0b3d 0x218461d84150dc2 0x4f409d86110726 0xb8c198833907ae))) (q (q (w 0x21dc2bb81470bb6 0x238a171c4dd0306 0x229c23b8a8f0856 0xf021ebc5310dc2) (w 0xdda09ec13d03ee 0xf5c23e413b8276 0x1c1c34384150906 0xcc409e813b0c3a)) (q (w 0x1acc27684eb002e 0x1b8437286290e1a 0x147417185310dce 0x164c2c785030b9e) (w 0x1e3c522838b0ace 0x51c2ed84dd05a2 0xdcc44185c510ee 0x4ee3c987950306))))) (q (q (q (q (w 0x1574572839b0d19 0x51c09d85d31566 0x16ca09dc8771106 0x15744148d910b9e) (w 0x4f643b8883028e 0x220c2c785cf10e5 0x277c0c142e390ee 0x159c52283778f1e)) (q (w 0x4f43ca82e30a9a 0x51c3c9813b0ef6 0x133209dc8771106 0x26444148567148a) (w 0x1c40a3813b0a22 0x1cba09dc8771106 0x1db43ca413d80e2 0xb8e0c181470ba6))) (q (q (w 0xf060a3807f10c9 0xf043bd82e30c05 0x4ec12d83cf00fe 0x2f0c42d879285c7) (w 0xf3c0c188771106 0xddc48d87928783 0x1a4c36f853109b6 0x60c0388373076e)) (q (w 0xff45598795079e 0x1e3c1e0854d028e 0xb8c4418bd7089e 0x20821bbc13b10ee) (w 0x14da1e0c5fd0b9e 0xdcc0f983b715b2 0x1dec515879509ba 0x8e40c18877028e)))) (q (q (q (w 0xc1c09489a487af 0x14dc2d081e904f2 0x1a4c40086df0df2 0x13741b983b70d36) (w 0x169c2e78bab0f2a 0xf041eb85d50bea 0xe845e1879309c2 0x51c1718377080e)) (q (w 0x60c43b888300e2 0x4ec1b188f7079e 0x106437d8bca85c7 0x220c227878f079e) (w 0x2acc3ca8bd706e6 0x21dc0a3813b07fa 0xff455984e30306 0x51c171813d06ef))) (q (q (w 0x51a09ec13b10ee 0xb8e43b813b06ee 0x337a1bbca6509c5 0x14445e18bdd149e) (w 0xf5e43b8883028e 0x1634133826b1581 0xf8643b8883028e 0x6941db869509d9)) (q (w 0x236421ec25300ee 0x10f412a447791a6 0x30ec5968bee887b 0x11dc21e81e9042a) (w 0x228c3ca84dd06e6 0x164428185cf1536 0xf5c3c983e10782 0xb8c20383a106ee)))))) (q (q (q (q (q (w 0x23dc1b1813d0eca 0x21dc0c1813b079e 0x1c40a3807f1106 0x13b460b83b68277) (w 0x1b84372870d0d32 0x4f61b984dd1876 0x137409e81e90879 0x51c2e9879506e6)) (q (w 0x28c209ec183079e 0x13540a3807f1242 0x198a171c13b09ae 0x1da43a18b430502) (w 0x2f2c1968501183e 0x24044a0878f0832 0x1e4c288877b06e6 0x174c09e84e30f2a))) (q (q (w 0x140c0c182e30baa 0xfe41e781470b22 0xcd43c9413d8276 0x10641b98a491796) (w 0x24043ca878f09c6 0x51c3c681a3119e 0xfe426a83cf00e2 0x1634133826b0276)) (q (w 0x1c4266413d827a 0x51c2ae89010b0e 0xb8e09d83f9027a 0xb8c3c989df0f1d) (w 0x15740c187951202 0xfe40a3813d0a9a 0x29243c9413d8276 0x1c42a6858713be)))) (q (q (q (w 0x2acc3ca81830f1e 0xb8e09d83f9028e 0x1cbc1db8653048d 0x14043bd81a503e6) (w 0xcd450187930baa 0x10645e5832d05c6 0x1e5427183730f1e 0x113422f81831566)) (q (w 0x13541e78071028e 0x4f43b2840507f2 0x22c409d413d8276 0x141a7413d827a) (w 0x16540ed857909fa 0x68c3c981e90a2a 0x15a418a89df0a6a 0x175450185f90a9a))) (q (q (w 0x120c09481390ef6 0x1a9435088d510e2 0xdcc09e8431064e 0x106427187950306) (w 0xca4559844d0f1e 0x117c0a38071085e 0x242446e42e38276 0x1ac432a88d50482)) (q (w 0x4e40f984830d6a 0x1d9435685d50ef6 0xcb428081a50386 0x2b2c5668793180a) (w 0x138c20c82e314d2 0x2acc3c7879506e6 0xca422684610306 0xb8e09e813b028e))))) (q (q (q (q (w 0x1e340f980891045 0x1e542ea877b00e2 0x1fc26c81730ba6 0x51c2c9825b0276) (w 0x52c24d434f827a 0x1a0c22b86b90322 0x105420c83570f1e 0x21c441c8483076e)) (q (w 0x18cc31b899d12d2 0x51c2ed899300fa 0x5cc1b9813b0976 0x88c10e82e886ef) (w 0x1c41bb878c8783 0x2394195838b0f2a 0x164c136872d05c6 0x4ec09e807f09b2))) (q (q (w 0x51c2e9834f0eca 0x24041b48a48869f 0x4e41a743778656 0x1c41bb84a10ace) (w 0x17543bd82e30276 0xb443c7434f828e 0xd3c4cc84530f26 0x51c2e9879509c6)) (q (w 0x1e3409d82e3027a 0x121423e434f80e2 0x1a842a688711406 0xdcc53489df0832) (w 0x51c48087930f1e 0x1e54038878d0276 0xf5e2508ac28717 0x2acc1c584e306ed)))) (q (q (q (w 0x1c40a3834f07ae 0x241c171c13b05c6 0x1284572434f8276 0xb8c09e8147069e) (w 0x21ac3b943778276 0x4bc0d28629110e 0x1e143af88850d52 0xc24168841914d2)) (q (w 0x1e340a3831d066a 0x37743c981a300e2 0x140c0f185cf0bfa 0x12842b385930b1e) (w 0x1e3c271834f1236 0x11541bb85d50ba6 0x4ec038814705c6 0x299c621413d827a))) (q (q (w 0x26bc3ea87550ef6 0x11a43a184550f1e 0x21f422f832b0942 0x51c09d813d130e) (w 0x4e43bd42d182e6 0xe842fa85d505c7 0x29242e782d109b2 0x1154038807f17ba)) (q (w 0x21f422f832b0942 0x51c09d813d130e 0x1c45568bca85a3 0x4ec43e84550f1e) (w 0x7e21a7c373027a 0x24f410e800f0182 0x13c401e8abf0a6e 0x2e0c26e833513be)))))))) (q (q (q (q (q (q (q (w 0x235436888390f7e 0x21c424186f90d4a 0xdcc20c843b0d42 0x15f44ef8792807b) (w 0x120c168834f007a 0x1aa4350880110e2 0x138c11c80710876 0x1e3c1b984190a56)) (q (w 0x4f409d887d08aa 0x1d0c22a878f01ee 0x4f409d887d08d2 0x11a407b8742807b) (w 0x4ec43e84550f1e 0x14642e842d1827a 0xc642d181a30b4e 0x1be4183830304f2))) (q (q (w 0x11543c7843b0d42 0x128452a85d50252 0x261c43e845f0656 0x1dec0a3813b027a) (w 0xf43b281e903e6 0x10ec35088710906 0x11543c7841905a2 0xdcc09e813b10fa)) (q (w 0x15f45c483b6869f 0xd3c29a879700e2 0x10ec352883911aa 0x11543c7841905a2) (w 0xdcc09d813d10fa 0x2382168c03d0eca 0x11543c780710e5e 0x1d941b9813b10fa)))) (q (q (q (w 0x4f41688793007a 0x30545c4899e869f 0x1fc1a789ad0eaa 0x117c195846900e2) (w 0xf43b28373130e 0x1e3c1688793066a 0x4f409d887d08aa 0x27842ee8754807b)) (q (w 0x2b2c3548801135e 0x158c2fd80f70ce2 0x60c01e87950ba6 0x1e3c3a1832b0942) (w 0x261c22a846908be 0x1fc09d813d10fa 0x1d9201ec1470bb6 0x27b423f40719006))) (q (q (w 0x4ee45b879080ff 0x15a45f285b517d9 0x4e41558816827b 0x60e01e8898828f) (w 0x25b2155c55d13cd 0x2e42168c5430732 0x89c2fd434f84ce 0xdde2b488cb111a)) (q (w 0x13e21c5c4b50f19 0xcfa1adc98106b6 0xf44b7433f8832 0x101e01e896287c3) (w 0xf4406443b90e2 0x117e1008d78887b 0x2d8223bc6a7087d 0xf452c44bd8632))))) (q (q (q (q (w 0x1336353843c8987 0x135e20c843b0905 0x68419389070b81 0x15b447e85f889e3) (w 0x147e18c86010bf6 0x65229bc64912c5 0x12442478483095a 0x24d419b832f10e2)) (q (w 0x10641b9870f12c6 0x15b60448170832b 0x120c0b883b3087d 0x15e659f87648767) (w 0x164a2bec4e11765 0xb405a458787ee 0x127c63245a38122 0xdcc0bf45b397ea))) (q (q (w 0x1b41fe80b682ff 0x17760a7846e8b87 0x181e2a786070e29 0x78c03b899509fd) (w 0x187e0dd8b2104b2 0x8612a802104a5 0x127231bc0d90521 0x194e1fd864988ce)) (q (w 0x1f92264c3d90991 0x16742414663807a 0x1a360e28d708d13 0x2ee2349c0771b35) (w 0x13f234ac1a10b6e 0x13f612b8595077e 0x175418a894718cd 0x1a8610488ca8d37)))) (q (q (q (w 0x17fc46a83730a69 0x16ce0c585b28a6b 0x1882352cac50795 0x1de43bb876f0932) (w 0x263a24cc8810ea2 0x106461b46218832 0x2de2354c76b0ee6 0x1ab620c86af109a)) (q (w 0x22ca357c97d0f25 0xba401f800d03de 0x203431389b902da 0x2582174c9630cd6) (w 0xd7447a46b1866a 0x9da35cc3c90796 0x1b365f78259011a 0xafc12c80511b45))) (q (q (w 0x1b864928d5e8da7 0x12d41fa80950d71 0x1b8e25a83f509b2 0x1b963e384930ebd) (w 0xfd425a846716b9 0x1c5c59d87ea8dcf 0xf4322879b0f32 0x1bec21a878e8df7)) (q (w 0x258c40688710d4e 0x96c4238485007a 0x12d41fd846908ae 0xf24371876500ee) (w 0x1b8e37383f5096a 0x694373c1030579 0x1bf613387648df7 0x1c1e0ce85691125)))))) (q (q (q (q (q (w 0x2c8238ac28112dd 0x4ac420471d84d6 0x174c1c347258e4a 0x1d1e2af89028e67) (w 0xe0e1c1820b0a95 0x33c23b6c1dd0159 0x76c40147d181ea 0x36523eac20904aa)) (q (w 0x15f23f0c5f9128e 0x9a404a808d1642 0x55a2bec7d50412 0x119c54c481f827e) (w 0x23dc67c482388c2 0xa246cf86be9083 0xf41f8484b857e 0x94a428c08d16f6))) (q (q (w 0x94e144867b19be 0x68c4e0845510d1 0xafc10382530512 0x212e04b88511096) (w 0x1772428c4dd14d5 0x26e2223c44718d6 0x29fc6c645dd807a 0x21a601e8b7690b7)) (q (w 0x3bc10fc03d043d 0x21de568811110e7 0x241a34bc6970f65 0x175425e487d935a) (w 0xe646f344bd8942 0x220e2348c149103 0xf44dc8885991a 0x67437681290282)))) (q (q (q (w 0x22c40c28ad69113 0x1cd20c2c17316f6 0x60c03d873710a2 0x61601e8271030a) (w 0xd42b383fd0b2d 0x79c1b5812111fe 0x9ac0c28764806b 0x174421885a7006a)) (q (w 0x9e444481a30a3a 0xc15f80ef0512 0x81c129403590ee 0x138c5ad8034830b) (w 0xe045594035857e 0xd4106855d0a92 0x45201ac8770baa 0x180a0f3ca451496))) (q (q (w 0xa3c0f38329088e 0x146c15f81850006 0x21dc14480350d7e 0x111e0a7860286d7) (w 0x344444c837f0e5d 0x12bc5f682370b1a 0xca4034856b191a 0x3bc14781e718da)) (q (w 0x68c101803d0006 0xd43b286bf0a3a 0xdac5fb8877030a 0x1cba034c289057e) (w 0x2dec44c80771062 0x31b40f3832917da 0x19401e800301de 0x1d941b582f900d2))))) (q (q (q (q (w 0x1afc28e81a30406 0x614144828f006a 0x1c9a01ac2bf10ee 0xc6c3c6803d11ce) (w 0x68c0f182690d7e 0xa2401a87970456 0xafc43b820704a2 0x81c15f825880cb)) (q (w 0x1dc0c1406990ee 0x115409d80ef00d2 0xa3c43b8003022a 0x189443240698eca) (w 0x6163b28877057e 0x222c12881e31381 0xafc14486bf1096 0x8de43b8207006a))) (q (q (w 0x1920c2c765030a 0x1bb437084e1157a 0xafc43b823705de 0x15402483aa80cb) (w 0x79c2f985f100ca 0x78c13485d10812 0x1bb401a8003051e 0xc6c646887705de)) (q (w 0x32e43b28237030a 0x3bc0c2831b191a 0x21dc103803d057e 0x1a42348765046e) (w 0xc0c1d48b3c80cb 0x12940a08b0d02ba 0x21dc2ea8883145a 0x79a034c173006a)))) (q (q (q (w 0x50424f815d00ce 0x14840c2c8830006 0x145c0c2425182e6 0x1a435f82511382) (w 0xd443b8289051e 0x4740ab406982e6 0x32345bd814100be 0x21dc0b980690276)) (q (w 0x1e34077886880d3 0x15220c2c06900ca 0x24a43b042518702 0x1f8c3c8436b8f6e) (w 0x24a43cf4381807a 0xf41b583810eae 0xd403280ef191a 0x122c650878c86d7))) (q (q (w 0x1e9443487a90f3e 0x111c09d4381807a 0x3bc1b5831b0702 0x19411c818505e2) (w 0x21dc0018c6d006a 0x5046e74065851e 0x6160b98c8d16f6 0x17c0f281e30159)) (q (w 0x32345bd814118ba 0x2b45bd436b82e6 0x12d45b1438182e6 0xc1478c6c8813) (w 0x23c1b5444790ee 0xa2435f844716f6 0xbc4176806510ee 0xc6c442436b80d2))))))) (q (q (q (q (q (q (w 0x23c2034c06906d6 0x31b21b5cb4716aa 0x12dc08a44478006 0xc3128521829e) (w 0x21dc032844710ca 0x21922b5c28f057e 0xbbc3768d690a42 0x111c001856b05da)) (q (w 0xbbe147887700ca 0xfc601e806907e1 0x31b40f383eb0325 0x4520c9c10d0006) (w 0x4560018193023e 0x1ec39d8c190e71 0x1bcc08a8a7f1132 0x27040f181e50fca))) (q (q (w 0x1a443b80ef051e 0xa2435f8503007a 0x8dc0328a150eca 0xd61f8803505de) (w 0x226435388331a35 0x79a08ac03d087a 0x454030805d06fe 0x68c17b82f9065a)) (q (w 0x14641b586030a02 0x285427183f1006a 0xc15f80ef051e 0x1afc034806510ee) (w 0xbbc11b87650512 0xd41c58520806b 0x1941d682ef046e 0xd614788770006)))) (q (q (q (w 0x32044ab80618592 0xd601a82890346 0x19637b88371999 0x1d92034c48b02fd) (w 0xf741dc411584ca 0xe2c1fa8d00823f 0x11ba0bfc3ad031a 0xd84218889d1162)) (q (w 0x222c199419399ae 0x11245b641e780ae 0xf341cc83ca846f 0x72c5208982857f) (w 0x1364569849c8397 0x18416142ef87e6 0xcce1fa872c80c3 0x1e543c98cbb0f1d))) (q (q (w 0xe6638f88a706d7 0xf43ca88510f25 0x10c60d08b9287e3 0x1cb2223c51d0b29) (w 0x2f4a0bbc75502ee 0x175c5de446f8ba6 0x147608d813a8a33 0x2df20bac1751295)) (q (w 0x9c451045218c12 0x17c63078c5a8ad7 0x15922f9c6091a99 0xf440345658bae) (w 0x132630784c88c13 0x28ba05cc60d0171 0x63c371460d8baa 0xbbe25a82ee831f))))) (q (q (q (q (w 0x2772312c9c512e9 0xf416346e18ba6 0xbd617a86d2858f 0x79a369c4691045) (w 0x182c69741e780a2 0x1b8e0c48dea8c17 0x28ea376c60f13d5 0x9c11b46f7896e)) (q (w 0x2e62e280b8846f 0x330a1bbc5d306ed 0x6846c94727807a 0x18163028a088e73) (w 0x239a0f3c00303cd 0x174c342460f8c1e 0xaae2e982aa8d0b 0x1f8239dc5d31a0d))) (q (q (w 0xf46b747578baa 0x1e9601e8d248ec3 0xf223dbc4b51b49 0x98a3e9c7d3158e) (w 0x1d92131c6410cae 0x6dc3b246579606 0x1f8e01e87f08fc3 0x68a403c8c70fa9)) (q (w 0x201c5d94823954a 0x164c0b1858e900f 0x58e5b9855f05a2 0x582168c06b02bd) (w 0x20c60a481450096 0x2c82118c23102b5 0x1d92419cb1103c6 0x29bc2fa484b9af6)))) (q (q (q (w 0x214602881488beb 0x2721c4c0550711 0x14d243bc005000e 0x5543cf87b51896) (w 0x53c0868c8682ab 0x57464648898966 0x58c370488d82e6 0x6e613481b882c7)) (q (w 0x1dea449c1070ab1 0xf43c6872d1916 0x164c0f1858e9147 0x238e08380da91a7) (w 0x962418c83102b5 0x2ce410582599be2 0x2cfc63d81c3020a 0x239e1f98a9c91cb))) (q (q (w 0x23fe497880b0011 0x240e21788f715b9 0x111a482cb850f2d 0x82c366444784d6) (w 0x242618d8c148d9b 0x181a490c1e90a69 0x119c47a46078b52 0x248e25a8be307f6)) (q (w 0x29ca493c0dd103d 0x2402494c091005a 0x2b8c2fe494b935a 0x250a4b4c56712af) (w 0x240a4b6c58f0bda 0x8ac5e449798a22 0x1ca429687729307 0x1e62296c7750ea2)))))) (q (q (q (q (q (w 0xf43cb87930b0a 0x261e01e89348b0b 0x273221dc43b08f9 0xf742c24993807a) (w 0x26563cb872d0f1a 0x31524cbc9ab17a9 0x270c0b5499d866a 0x1d646be873c933f)) (q (w 0x177239ec089164e 0x327c259878f01ee 0x18824d0c743182a 0x1acc64f84b50da6) (w 0x1e3c4d0803d101a 0x1acc31049a18966 0x36d2310c03d101a 0x2d3a4d2c0770112))) (q (q (w 0x1be4335886b119a 0x26ae313843c919b 0x20c40ad8c710ed1 0x68c18e85f9055a) (w 0x298c31048239046 0x1cb46bf8764935f 0x208c03b87691712 0x5c44f08173135e)) (q (w 0x18044d5813902d6 0x12cc3c784cb096a 0x2962411c7431342 0x10ac39189af89be) (w 0x186c35b86c90936 0x2a2c1b783750c22 0x10f43598a050906 0x1d1401e81390832)))) (q (q (q (w 0x208c08080f701fa 0x52c25a84bb0bb6 0x126e259878f1342 0x2a0435bc03d1635) (w 0x1dec259878f0936 0x2fcc03689408937 0x62c30084cb02c2 0xd9a411c9a10936)) (q (w 0x23442fc43679076 0x25024d9c6010996 0x234e24d88d30ace 0xd9a466c1391199) (w 0x18fc0ed8163134a 0x1da40f48b6b130a 0x180409c88cd15b6 0x1dec3c7803d0612))) (q (q (w 0x26cc26584b50f1a 0x234a1b3c4b3080e 0xc7c0d18367079e 0x126a1b3c9a11366) (w 0xb1435446d38da6 0x562466c0ef0206 0x234e14980d50196 0xb140818da91199)) (q (w 0xea44698b1b01de 0x12d42e089e9134e 0x126c0c586010996 0x21c41b3803d1342) (w 0x1b4c259878f080e 0x208a1b3c49b08c2 0x126c0d0831d01ca 0x11a424d46d39342))))) (q (q (q (q (w 0x2c621b3c6d306ce 0x184406878f0e7e 0x1c8c3a5449b83be 0x1a9c6c4878f01ee) (w 0x12cc01e8469101a 0x241c2b184e28da7 0x119425a86d31302 0xd9c01e84690936)) (q (w 0x6fc030449b8966 0x6dc39e87648da7 0x1a9c6c4873f00c2 0xc6c484880d0c4e) (w 0x132c259849b0bf6 0x11a41b3803d0c02 0x132c52a81a30716 0x9ac67341b786ce))) (q (q (w 0x1e5c08f872c8937 0x203427f8699065a 0x6ec590803d03c6 0x201c3ea84e100ee) (w 0x1cf630082090afa 0x158c4a08dd718f9 0x154463854909c2 0x1cf43008ac9013e)) (q (w 0x12cc25a83670716 0x9e46e1878e900f 0x12cc20386f90586 0x12d463f84db037e) (w 0x134405741bf8966 0x29fc4ca40338066 0x208e01e87e50de6 0x9d2019c4010065)))) (q (q (q (w 0x2ab41da440189a2 0x13c4118401079e 0x138458a854b06da 0x10f434c8601037e) (w 0x12d41c5873d0eca 0x68c40384b3036e 0x19b427f41bf86ce 0x19b601e857f0a06)) (q (w 0x2c405a818d00e9 0x2c46e187308163 0x9c162868f04f2 0xf3c00184b3003a) (w 0x16040588a7e8e63 0x13fc28181e303ca 0x19b41e783dd0e62 0x18041c285490a9a))) (q (q (w 0x101c37c803d0716 0x136c0de843d0d32 0x12d40018b1509c2 0xc941948a9883cb) (w 0x1d9440381bf03ca 0xd9c1c581a30e7a 0xf43f286f3096a 0x30f451341bf836e)) (q (w 0x5dc0b641e5800a 0x96c3b643858e5e 0xf3c26985830cda 0x13842a683850802) (w 0x12c02888c50de2 0x189c51381290286 0x1f94379843d0d32 0x6fc3ab831b007a))))))))) (q (q (q (q (q (q (q (q (w 0x68c39e87650c02 0x12d41b3838b0996 0x1d426784008097 0x1d61b3831b0652) (w 0x27a454c82350065 0x132c094838500ea 0x1d9421e86270c02 0xc6c0db838b0e7a)) (q (w 0xce25a800706ce 0xcc18382791b85 0x1c58a809f09b6 0x1d5c18d81e50096) (w 0x1be430081bf0f1e 0x132c0d1873d080e 0x12cc25a83670716 0xf3c05840338f2e))) (q (q (w 0x2e74336801d03c6 0x12d43f38981199e 0x1a643f286f30716 0x76259803d101a) (w 0x32941dc81b107a9 0x2e243288793083a 0x69400e85230f1e 0x1a9c34c838b1ada)) (q (w 0x191432a885b101a 0x1e5c25a84b3007a 0x14e42e08327084a 0x17ec2fc854d0ac6) (w 0x1cf43b2820d0c02 0xd9c1c584cb0346 0x12d40db803303d2 0x19c431d8170803b)))) (q (q (q (w 0x74176878f1712 0xf440687650c4e 0xe2c0d1873d0bb6 0xcc25a83670966) (w 0x288c16187a4803b 0x1d9432a8d6d034a 0x82429c803d0c8a 0x2a9418a82ff03d2)) (q (w 0x12d400e819f11ae 0x6dc1b386010996 0x14d41a087ae803b 0x260401e880d0d4e) (w 0x67c19281e90a52 0x22842a68571128e 0x138c30085fb0bf2 0x12e46689b88067))) (q (q (w 0x1d601e85350f29 0x21c401e86710095 0x14404f404b880e 0x7a413481e5060e) (w 0x1d405780b7058a 0x2c6c2a683a901de 0xbc2678a031282 0x12c0b98c1502ee)) (q (w 0x68c30085db0f1e 0xd9c019831b062a 0xe2c00e803d0996 0x12e25a84b3036e) (w 0x1d60178873024d 0x321c50d88230ec9 0x1e3c07781030a5a 0x11c40768075043e))))) (q (q (q (q (w 0x280c2b883250652 0xc540d1860109a2 0x132c1b380330636 0x12cc0db838b003a) (w 0x1e3a00ec04b096a 0x2b0c4a040338c42 0x6dc00e86010996 0xd9c4a388d08097)) (q (w 0x6dc30084cb0bf2 0x1ebc629874c80eb 0x153449080748163 0x180426580b10bf6) (w 0xf440686a70096 0x314c3a240758966 0x1a9c02580750f3a 0x12cc25a803d101a))) (q (q (w 0x12d433886208097 0x176c02584b30f1e 0x1e346be87428097 0x12c2ae8a0280eb) (w 0x6dc30084cb003a 0x17fc46a8530803b 0x12e01e879506e6 0x2c65938aa30ea1)) (q (w 0x132c1b3851f0039 0x742fa84bd09e2 0x7630084cb06ce 0x29fc63440ed90ca) (w 0x1fba0a1c7970e5a 0x6fe24681b7807a 0x1fbc3f8848d1825 0xe341ca853083cb)))) (q (q (q (w 0x7640e884ec846b 0x2f0c1d0836085db 0x5cc5188b7a864f 0xd9e19487468683) (w 0xe163c284dd0f05 0x20121c5cbb70ee5 0xf4322438d83e6 0xf5632781fa872b)) (q (w 0x174c2ae89f70dc1 0x2f0c0ed8c8e8803 0x16cc6f941db96b6 0xaac414441d8e5a) (w 0x12f6408877a884b 0x379447f817d0e85 0x7046b882571afe 0x12d430487910eca))) (q (q (w 0x1fc2265c093007a 0x1e4401e81090276 0x361c6288300899f 0xdc40de877b0312) (w 0x4a409c8671090a 0xb4241847d0056 0x1e6c3a186b30e66 0x106449b817d101a)) (q (w 0x133c3c8836d007a 0xf2c1e783f50126 0x132c04982bf079a 0x1e3c0048c630012) (w 0x24e2818aa68057 0x18220dec36d140d 0x37cc44c44cb896a 0x133e01e80ef0212)))))) (q (q (q (q (q (w 0xbac3a182791731 0x7a4400862913c2 0x1dec396803d0c8a 0x4e400481c11ae2) (w 0x318c1e644d18ef6 0x1acc20c848306da 0x4e4265803d101a 0x134456487650ef6)) (q (w 0x132c50a44d18012 0x1e3c01584d10eca 0x132c04c8dee8997 0x1e3c01584d10012) (w 0x30407e81708997 0xa6c03d84ad050e 0x13741b5841914b2 0x1acc37c8ab70f26))) (q (q (w 0x138c21e89630c4e 0x2c01e82b10eca 0x134416e872d0012 0x132c3ca878f0056) (w 0x177c5af879a89a7 0x3042a689cd090a 0xde446a82870a66 0x2adc3c98d330bfe)) (q (w 0xf415884e30b32 0x1e5416e800b0f1e 0x35c40f4829b0b4e 0x2adc1cc429b8382) (w 0xa6e01e829b09c6 0x138c55b8a5b0f25 0x106414d8795007a 0x134426584d30f1e)))) (q (q (q (w 0xa6e3c780090056 0x5da1ccc5a90fbd 0xa6a20ecb7b083a 0x1812268c003000a) (w 0xf40be44d38916 0xc4db850e82fb 0x1e5a287c4d109e3 0x12c63c8872d0962)) (q (w 0x2aaa260c0030981 0x305228fc003012e 0x1fa291cc8d08ae 0x9e414788bb193e) (w 0x36c44d814480ff 0x2dc20c812500fe 0x11a41d384210f32 0x1e3c0b9894108c2))) (q (q (w 0x63c08283f50a46 0x305464686530f36 0x30541fd848502ee 0x17203fc177191a) (w 0x25441bf8063153a 0x18c4a0405d811e 0xac047818f0166 0x32340b983f500fe)) (q (w 0xae2918177182a 0x23e2031c01d0ca5 0x7145fc407f833e 0x15d42a2414594c2) (w 0xf9e1f384d8874f 0x29ec5a3858d0d49 0x945774461868e 0x14a65a38b491552))))) (q (q (q (q (w 0xafe1a382bf0655 0x24e436485af135d 0x14b61ba83730c36 0x89e1138d6b163d) (w 0x2d1c1a3824f1151 0x1ed44cb879e8a67 0xe9c63b8c568a73 0x214a1d3c5d70412)) (q (w 0xb5607a8bff05aa 0x1fc424383d30d0d 0x203441b83d10fde 0x15c667c84d88a93) (w 0x12d41fd818f1081 0x4cc2d589b88aeb 0x37a22d5c80d0d66 0x9ac27e45af8312))) (q (q (w 0x200a135c5150376 0x295a00fc025003e 0x12d435c40258bae 0xaae65b82aa89fb) (w 0x14560ce81df178d 0xece20d80fd0765 0x180412a83c30a95 0xf3402d88a884ab)) (q (w 0x18862888cda8837 0x7060e081c30171 0x18ee12b8c110795 0x1652155c2ab1a11) (w 0xefc27c463b8c76 0x31821dfc3610a22 0x11545ec4651838a 0xfcc69f85468ca7)))) (q (q (q (w 0x16442c984f307f2 0x70c1298c7a87f3 0x16a4030879889e7 0x9e44b186f90b42) (w 0x176c1d384db18f6 0x82427981c3007a 0x370443f861e8cdb 0xc6c396817707ba)) (q (w 0x2bfc0468d410f36 0x3bc17a80090cda 0x9643c68b3f1592 0x1e5c0e18803051e) (w 0xbd663d820909e6 0x22ba279c0511191 0x1f4267461f807a 0x1862267c26d0e5a))) (q (q (w 0x33542c082e50446 0x19144b786f30c52 0xb5c26787970fca 0x13fc0f485030c3e) (w 0x9c637878d04b6 0x132c14a800b174e 0xf414982c90012 0x31ec13c877b0386)) (q (w 0xa2c5f842d785ea 0x132e63d82f50386 0x132c1648dd705ad 0xb9216bc11b0386) (w 0x1be468285810bc2 0x258c57986f30c52 0x136c4b787e50c8a 0x13fc28081e90a06))))))) (q (q (q (q (q (q (w 0x24005802718de 0x2f043cb86cd04b6 0x67c0d0829517d6 0x1e6426582930592) (w 0x70c272803d05ae 0x31ec13c877b0a56 0x132c3b2402785ea 0x20040b98dc085af)) (q (w 0x16843aa86ff02ae 0x1e6c26d85a90e4a 0x13cc024872d0f32 0x11bc3c68b9d00ee) (w 0x2394445826d17d6 0xa94077820b0d9a 0xb2400481a10546 0x33ec16b88950526))) (q (q (w 0x31ec13c877b0386 0xbd401387431016 0x9e3b28bc10eca 0x1b3402a85890a8d) (w 0x34f40d1828b0012 0x31ec0e1882d1ae6 0x12644582f519f6 0x1e6c0b785a91921)) (q (w 0x11bc396817b0f32 0x1b34046874317d6 0x2b240778b39021a 0x68c15382a30592) (w 0x1dc63d82790386 0x222c02484db1a7a 0x12617a8cfb0386 0x379414589b50591)))) (q (q (q (w 0x70c67d80490416 0x9c5e08c7b05ea 0x24946ff40278eca 0x2d1c4b0878e8093) (w 0x37fc196803d0092 0x1d940e1802709c6 0x1d940e182c901de 0x9fc20b85a4804f)) (q (w 0x1ba437586110d06 0x75c2bd855b0dde 0xd6402080110442 0x19546078247101e) (w 0x1be42ff86d10c8a 0x1374698839112c6 0x5ee24986048093 0x317a110c83b1759))) (q (q (w 0x153c0bd427f89ba 0xed425f848082f7 0x121c24488608517 0x1ca403e876a85af) (w 0x1d2407c8c3480fb 0xb5609c82d481f3 0x319217acd131471 0x1d0a1dacbf5093a)) (q (w 0xfcc1e4441781ea 0xd7c1f789ce88df 0x280427d435f8a4e 0x12fe22a8d8887df) (w 0x9a265c9ab12f5 0x177c52c44cf8472 0x17fc46a8531126a 0x68a279c03d06e6))))) (q (q (q (q (w 0x175c57c87d5174a 0x24466245278412 0x55c5dd8b1c8a8f 0x68409f831301c2) (w 0x1e5a2adc17302ee 0x15ee3cd87950c0e 0xb9c3f687130b35 0x4ac249803d0fca)) (q (w 0x5dc031879b061e 0x4ae3aa8c8d182a 0x68a187c03d12a5 0x1d922c0c26504d2) (w 0x4ac3bd4589811a 0x166e01e87fc8257 0x922efc97b0d51 0x10646ec4025840a))) (q (q (w 0xdd42414205807a 0x4cc1d94375826e 0x136e26d82048767 0xeda2f0c6af0f2d) (w 0x99c620464593ae 0x1a0e04689588cdb 0x1312352c5d316c9 0xf42e544c5807a)) (q (w 0x173601e85cc8b97 0x17222e3c03d0b8d 0xf42c145c9807a 0x15fe01e857e8b07) (w 0x17aa2f2c03d0bc9 0xf42f345eb807a 0x131e01e84c68bcf 0x19f2315c03d0c55)))) (q (q (q (w 0xf43f4467d807a 0x1abe01e870e8d53 0x17fa370c03d0e3d 0xf44e545ff807a) (w 0x1bae01e87228dd3 0x1fd2378c03d179d 0xf436146ff807a 0x196e01e865a8d87)) (q (w 0x3212173c03d05cd 0xf4679470f807a 0x1c8e01e8d328e3f 0x2162392c03d101d) (w 0xf42f4472f807a 0x1cc601e8d188bd3 0x33ba399c03d15b5 0xf4644473d807a))) (q (q (w 0xb0601e82c08e8f 0x20fa3a6c03d19e1 0xf442b4751807a 0x1db601e87ec8eaf) (w 0x1c521e8c03d07a1 0xf41744715807a 0x1e7601e87d085d3 0x652358c03d0d61)) (q (w 0xf431c4195807a 0x1ebe01e8d308c73 0x343229ac03d0a69 0xf44b047d1807a) (w 0x14de01e85368fcb 0x1a23f4c03d1291 0xf40f24069807a 0x1fb601e8d4e83cb)))))) (q (q (q (q (q (w 0x14e23f7c03d1b2d 0xf46a84539807a 0x152601e85488fe3 0x16aa296c03d0a59) (w 0xf402445ab807a 0xf601e82208093 0x1e52110c7cf0d21 0x1b82273c77b09ce)) (q (w 0x1fcc3c946918cbe 0x124c052843c8f9f 0x1a4634882bc814b 0x17ec2fc8567180d) (w 0x17fc26e8cca8bf3 0x1fd6070815e8fe7 0x18823fec53d0f29 0x1e32310cb5b0492))) (q (q (w 0x1ff40f4854d0a6a 0x3a6074815e8ffb 0x1d72401c2810dcd 0x18e43af475d964e) (w 0x1b443ae84eb09ba 0x1d761ca85ff1002 0x111c62287f50ab6 0x1dc19683a91276)) (q (w 0xbcc17d8009012a 0x92c5cd850312e2 0x2a7410a82130792 0xca41ce8aeb07d2) (w 0x1ff411485730c02 0x2d0c30f44478a7a 0xd043ae815f01ba 0xd4c5d884470f32)))) (q (q (q (w 0xcb41d483251276 0x25403b832915d6 0xbec4b88009049e 0x140c10a82f705e6) (w 0xe741e4824b1736 0x15cc1f48a9d0426 0x8a429e87fd0c02 0x3bc42e80b08683)) (q (w 0x2c6593816f0eb2 0x1ec461c84930bc9 0x217c4268acd0eb2 0x156c05886330c6a) (w 0x27ec3cc8c450fea 0x138c1a085330c42 0x2417d82f305ee 0xcb403b80950496))) (q (q (w 0xf244b882150426 0xe741d48a9d15d6 0x24ec2b9832907d2 0x8a429e854d0c02) (w 0x303426240b18ffa 0x188c3aa8791091a 0x23c437a878f01d2 0x15c00385ed0bde)) (q (w 0xfdc3e988e7009a 0x14fc02983cd065a 0x180454e86bb17de 0x175410882150ffa) (w 0x1c9c29e82290162 0x1aec1968bef034a 0x14fc0298a9d079a 0x2c42ea82150422))))) (q (q (q (q (w 0x1ff4114853d0c02 0x175454e82148163 0x2c459e856f0742 0x180429e82290ffa) (w 0x345c15085368163 0x8461ca862904fa 0x326064814902b9 0x14520a4c505181d)) (q (w 0x23dc2fe41e383c6 0x8a62668acc842b 0x138c2808341865a 0x1492223c78f0ba6) (w 0x174c2ea836903c6 0x10641c284c283c7 0x1fc4140838a870b 0x16dc1c28bf10986))) (q (q (w 0x10642e985d50b4e 0x1a9c5bc838a870b 0x1e3c20c85d3087a 0x154c1bc8b4c899b) (w 0x9f46078bdb0e46 0x1dd43b888df050a 0x13346e285a50ee6 0x17fc46a870d0832)) (q (w 0x1e3c2e986e1114e 0x7243b344cd8baa 0x1c3426687850f06 0x1d940cf8bf10dc2) (w 0x140c1b481e30a4a 0x174c22383850ba2 0xfc21c2c5d50f1e 0x1da2223c7690502)))) (q (q (q (w 0x2ea40db44cd8392 0x34a45f845158f02 0x111c3bd45338baa 0x174c29985d50b4e) (w 0x1e4c26687948a7b 0x140c0f18765099b 0x1b84386853d0ba2 0x1df20f1c5330ba6)) (q (w 0x14ce3c387810c1e 0x14cc3a4879d0edd 0x1f8a299c5d50276 0x4ec299853d920a) (w 0x14045a389250592 0xe1422e845503c6 0x1fb20f1c5d309c6 0x21c0b843858502))) (q (q (w 0x20dc5988db882e3 0x11b2299c43d0d66 0x494057453f8942 0xc8611583208ab7) (w 0xf1a2b7c8390bfd 0x161c6088573073a 0x25412b83f71856 0x1e045d486c2878f)) (q (w 0x161e1e787188ae7 0x3572201c40314d9 0x9bc5bd45e58baa 0x188c1fe8a908bdb) (w 0x6842e0832b17ca 0xa0429b43fd8ad2 0x2f244b685fc8bdf 0x2f9418f836906c6)))))))) (q (q (q (q (q (q (w 0x188e0d088d10ad2 0xda44b689830b2d 0x23dc217853f0656 0x140c30f43698ad2) (w 0xda42fe822b0b22 0x15a40d088d10f32 0x68418c8b9486d3 0xda65328368885f)) (q (w 0x2f2429fc31f1919 0xda61b48601003a 0x14fe0b982f50a7d 0x165e1b4817305e9) (w 0x323230fc1a10da9 0x28641fe861f094e 0x165c1fec5690bda 0xff21b4c3690a7e))) (q (q (w 0x1ada1fec17305ea 0x165e3c7853f8206 0xdc42c343fd87fa 0xed43cc8791164a) (w 0x23ac18f81730ad2 0x32321b4c3fd06d2 0xff418f8369003a 0x33ac4378ad686d3)) (q (w 0x146c20143fd82e6 0x32345bd8569027a 0x741fe413d86d2 0x255a09ec369027a) (w 0x12942fe85b51162 0x1eca1b4c31f0ad2 0x19543c087b5071a 0x1d9435283950fc6)))) (q (q (q (w 0x25141e7825b04ce 0x67415885cf12ae 0x17942fe85b5027a 0x99c64743fd8ad2) (w 0xff2201c19d1786 0xda418f8c4d14c6 0x6dc42680f887fb 0x2914525878f0dc2)) (q (w 0xda41fe84850952 0x174c31140f9827a 0x3e607c831f1792 0x1dea1b4ca171419) (w 0x1ec39743fd8bde 0x161e09c83848a37 0x29d42f2c4570f1d 0x17b62ea877b027a))) (q (q (w 0x99c2c983cf0fc5 0x1e443ca85870eca 0x4f42b4877b0bda 0xe122f6c5d30baa) (w 0x1d943aa877b025e 0xcb401e45ef84ce 0x64230fc1a50a02 0x187c5a0857319ba)) (q (w 0x19941588b4309c6 0x6620c8c3cf072a 0x164c0c8878d07e6 0x4f42b485ef0e0e) (w 0x17b42e985d501f2 0x1d0a0c8c5d30f2a 0xa043cc875505aa 0xbd43c7419981f2))))) (q (q (q (q (w 0x140c2b9861f0cb6 0x1c1c2c98591079e 0x138c2b4877d0bde 0x3e42e987950322) (w 0x6643a08789027a 0x2ea464b42d58baa 0x6643c482d505de 0x6442ea80f9027a)) (q (w 0xb562ea877a8333 0x1d541da871f0f21 0x64407c813d0c02 0x161c3b2413d8332) (w 0xf3c09e419184ce 0x15a416a81910b26 0x1e5209ec5d30f2a 0x173c10a41918ba6))) (q (q (w 0x164c158813d044e 0x7220ccc5690b22 0xe1437088970e1a 0x164428181990eca) (w 0x138c09e840301f2 0x64415885690ba6 0x8560d787248333 0x1d941c281f3112e)) (q (w 0x3e40cc825b04ce 0x174c271813d0806 0x1dec0c882b10ad2 0x7f4010413d8baa) (w 0xddc5594021833a 0x140c47b858e8323 0x2c341a78765099a 0xac40c8877b0632)))) (q (q (q (w 0x1c34270813d0ad2 0x169c22341918dc2 0x7a418488cb0bee 0xac409787150e7a) (w 0x644270813d0ad2 0x100a097c0f90eaa 0x17dc5e485a71426 0x19bc43541918ad2)) (q (w 0xac414081910612 0x18a4097813d01f2 0x64637088a7072a 0x10942fd83ff1541) (w 0x14444c88d6b09c6 0x1dea0ccc5690806 0x4bc0cc842f0322 0x4f407c85690562))) (q (q (w 0x1a9c359843481f3 0xcac22d878f087a 0x12a425384850276 0x129409d412f991a) (w 0x4a40ab413d982a 0x4f6324813c8323 0x13fc3c94199991a 0x140c110811f09d2)) (q (w 0x10f42cd86550d32 0x1d942bb8a7f072a 0x130a110c72d07ba 0x47a113c4130856) (w 0x16ac308411f865a 0x2cc02f800885ab 0xc6613682f58b46 0x9a1a7cda70edd)))))) (q (q (q (q (q (w 0x194400443778c12 0xed66a387b8870b 0x16f2201c4770879 0x313c3aa44138652) (w 0x15ec3cc44258f36 0x137c34085568857 0x111e479879a885f 0x1cf44c985e30a6d)) (q (w 0x1ada23bc2810832 0x8e452844e981ee 0x155e26080b88a6f 0x146a2b9c1111011) (w 0x2a345bd426184c2 0x15ee07781828a37 0x5622c3cdbb0e85 0x373a02cc04f00b2))) (q (q (w 0x111c3bd458f8312 0x5cc02c8c8c888f 0x164667d827680b3 0x1961f1806511dd) (w 0xf8e033898902b9 0x37222cdc0e502ad 0x19141dc45e384ca 0x164c1ce87dc8bdb)) (q (w 0x2abc522439d908a 0x2acc5578a028bdf 0x1b442ff45f78aba 0x187e47b88448c13) (w 0x1fe2311ca2d0d81 0x113625a8347089a 0x13602b804d1509 0x18ce041813702d9)))) (q (q (q (w 0x283a322c0f118b1 0x19140b581830266 0x4ec2a4c5490c66 0xe5440087910e86) (w 0x19462eb84e28c93 0x196e29589110f5d 0x19be3a480f50bb9 0x1e3a340c22b04ed)) (q (w 0x1a9619683470d52 0x1fc235dc0ef1055 0x188a360c2990542 0x142c2e346238bae) (w 0x100620088ce8a17 0x13b236ac5d512ed 0x339416b46f58c12 0x6dc31383d30c66))) (q (q (w 0x68a383c43d0fc6 0x10040b147199afe 0x100622e89ba82c7 0x922b7c56f1ba5) (w 0x15f443b4025862e 0x96c05b457d8faa 0x119c24f40b7879e 0x1eb2233c18b07ce)) (q (w 0x1c7e0038005027e 0x252a3a0c4b5162d 0x128426c47598966 0x20ba250c01d1202) (w 0x12d41f3475d8ba6 0x118625b846087cf 0x58a012c1a10049 0x5e40df41638ba6))))) (w 0x1d544d5851282f3 0x112461841bf8ef6 0x144e39e87688893 0x75f8ef6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(14,16980386015),(15,1058448728514551943),(16,8486344547104082747565),(18,1058448728984494237),(19,15503646766),(21,999912929011925025),(25,128657223434266),(26,9298280512273448853676),(27,114910240563337),(28,109412682498185),(30,58829241442374),(36,307042076919425948391274004518),(37,128650109009999),(38,56825823015510043947835531),(44,8265132248550264102945),(46,8191291231262745960587),(48,136901748514982),(49,139103321661585),(50,37783101309056309732311057),(52,563008783803605009),(56,1058448727910498350),(58,10552465435253824413728),(62,927841588460568591),(63,131953543487632),(73,1612416773058781282),(77,4503209977636230425253699359350927),(82,563008782595235866),(88,16846266539),(91,5903611202507966652465),(92,8486502173637977514081),(97,28110587807869520008265734),(100,66497856892333821558620298),(105,14161469587),(116,66498779238556251163148428),(118,16980385979),(124,139104395567159),(138,97318390079534),(139,117659959230615),(140,14020088512500718198876),(143,12323321319691535917070),(145,9002857884217955852441),(149,12483526689),(151,139103255109665),(157,15033630753),(158,139103322218529),(161,111230030490288337657126959),(162,9150666051479267565703),(163,369335855334293518),(164,13208413754460539248678),(167,123160269013145),(170,76171182126842490523484202),(177,1139543212648317134),(184,1288072925882269703),(186,1288077326143430681),(187,10470162465),(188,794653),(189,563016481458970653),(190,6510272537),(191,1121520016166199441),(192,132503030800430),(193,2147663886),(194,8265132239754171080737),(199,1013423727491358865),(200,6936696433976766726171),(201,9187564043225508741272),(202,68726658097231),(204,139103053250593),(205,222104838832168),(213,13208413748962376736809),(219,6510313504),(220,96218610016391),(222,190229135417403),(223,102265050628110),(224,8191178623677325320289),(228,13208350699117684908079),(229,69521425919072438211379367),(233,891425031574052344718489616454),(237,75264524664630714949877934),(241,1139548711146094758),(242,927827294809759776),(243,67103279127421206809239691),(252,17531121683048928624328710),(258,68727597711447),(264,481930244065239087),(266,463901001410535466),(271,1753110),(272,59848248285538505636569102),(275,53882311598165),(276,712774),(279,1121528813870252205),(280,623988277582909994478114914452),(282,1630361895557537869),(283,15436669079),(296,9224435015573210218635),(297,72844680538322124993282214),(298,71032730835097308901007530),(300,932341341542989970),(304,508963386433069073),(305,4132304886632550826000),(309,8892371099300633370793),(314,594274089419844137426158207116),(319,13356005721448725143631),(323,17531416866987303042629638),(325,856755456070445147123125329946),(333,963884131992879242),(341,1139543212648005808),(346,297139463225581012236298698758),(348,1396163716999209010),(351,69823657405504043890573454),(352,74962256289212361784475745),(355,9150621010532305518689),(360,66497856833785376934101137),(362,1751940939124916230),(363,213311766110280),(364,2103172047373022330904),(369,1523739),(371,32989308665882),(372,264937304471315608136763785234),(374,1612345298024603689),(375,1139543211977072800),(378,4219177005349784175430670144905358),(391,43433863675930),(396,4888575750432803563758522981294222),(400,1135011022429913265),(401,216059672625224),(403,1121528813870227632),(409,123709085573136),(415,12619041175976788213832),(416,1630295),(417,8191322757010028044430),(421,1040455772629491847),(423,1135030263613931552),(429,8560329705974331482318),(431,614091105900306089425726202024),(432,1121528813870252208),(434,4726370957172189611122971573862534),(435,75264524660122166715080909),(436,1085497268072366281),(437,1666460520424325170),(440,10469777501),(442,190221015179275),(443,127008627220663),(445,32039633624114613744893962),(448,8264934056631018258465),(449,9224430507025914781835),(450,71032915140390865211629706),(452,128656686538895),(453,1053968768856514614),(454,91277847448039477437923375),(455,32039965665507386935296006),(457,2515296122368783587787465577086982),(458,432),(460,1693422187489140839),(462,72846303995931744575815833),(467,9298240006267967332527),(473,12766687287315572318227),(474,1135043460572577885),(478,1135009367188783136),(479,75264524642109966758838415),(480,1414190210337841178),(483,5111763977948954719381432126767249),(488,1585320400450592800),(490,14905446625006609326090),(491,9335178537559492665549),(496,32438948806682),(497,507612241893141447603477659787),(499,1013430876330262681),(503,8560329705972183736494),(504,128658296438834),(508,4888645093211510583189242364878991),(509,1013431976714248337),(510,102262366683191),(512,8855477611153751400601),(513,47834259308566),(515,416),(516,1139547610023583904),(517,12987016787981905813536),(518,594278926894230729243063615630),(520,8892389111500119351435),(521,138555110105293),(523,10200997911),(525,8634076139426088837262),(526,132506050494497),(530,138548935073852),(532,112443752373287389384572978),(533,1135043461647253564),(535,33853944816855327812714540),(536,1139513522277163178),(537,75264266383187136241852620),(538,1558433493733269537),(539,1630361895893065770),(541,6174687306),(542,428),(544,118211661652110),(546,1121528814138876129),(547,138550948626493),(548,9187523502031762809013),(550,1040455223410811022),(559,1058442131310518414),(560,72846304045475188767637681),(563,1013431975841865881),(566,136354475983053),(567,8892344075503846113422),(571,562997786136993818),(586,1837537373954220104),(587,127005875183751),(588,623996741465608851477984886816),(589,9335137998015349252265),(590,139103322218696),(591,123709890822301),(592,1139534415212970144),(593,136904298963101),(598,190222692925451),(599,138553499295900),(600,1585399025263312928),(606,1288131753848266784),(607,188033200300054),(608,8634008573885799587975),(609,7785431122),(610,193520556802080),(611,1585320401323032608),(612,1585329197751590944),(613,47832447057946),(614,13208922725544895512623),(615,15503646895),(616,117661637206151),(617,68727597793377),(619,5839077402),(621,124802959351895),(627,1414258938337443887),(628,712729),(632,118211393020039),(633,563008783870738511),(638,1013431426153570446),(645,1693419988130259017),(647,13893034119),(649,100059585142810),(650,1008908581581832224),(652,1058470170803527855),(653,8265073670418691309601),(654,15032655897),(655,8486434621845811880075),(656,1585335794820972573),(657,14429683745),(659,1058448728514576526),(660,69823804979453883109982376),(662,309515840455367095464182824966),(665,4464548965584403120134),(666,59380809195562),(667,8486340044054479568943),(668,8634085146068742012954),(670,131955220553760),(671,712759),(675,96217066512527),(676,1288082825043771417),(683,4746653366775582932558693098528865),(684,5792966772361025167496),(685,62870046267196970477142156),(690,1139539913509134509),(693,8892371075658583056529),(694,1288072927291588630),(695,43985767284783),(696,8892344075503913009312),(697,118209782341767),(698,1085491219147202705),(700,127005875159086),(701,10133700622),(702,8670897558982810214547),(703,1657386792527921232),(704,98967926202513),(705,1657386792527724592),(706,13577920662914648899632),(707,10201727009),(708,79724190720046),(711,66496713050082214595928203),(712,72542412189929220768891024),(715,1753143),(717,56826191963904516446953612),(721,62870636662092568835793031),(725,4966318099),(727,544756487922148345432622899340),(729,1085491220153868441),(735,10469777441),(737,72845344589573134576918664),(739,206716307144808),(740,1693419988130267192),(741,206716307144760),(742,206716307046456),(750,2147696662),(751,856740954015589664296890794010),(752,13208949747138566045766),(753,8707705472140105195665),(754,15100747862),(755,1711436585663037500),(756,7707625169460437423097580949741640),(757,1711436585126035516),(758,100948516049636716015927310),(759,1121528813870309583),(760,12987016787981905428497),(761,193522435891232),(762,1139548161054572717),(763,626473226634517449871170658511),(764,76473782548150619974631605),(767,424),(770,68727597793372),(771,563016481458970684),(772,359),(773,544997684231667760),(774,9261387053816064991401),(775,62128917176352),(776,213856219643910),(777,69521425946094037854437510),(778,216055242899462),(779,218254266155014),(780,213308745809960),(781,222652312666118),(782,224851335921670),(783,1040453024387555530),(784,623997044324487282064853688491),(785,71031328720404924974973062),(786,69521425946094587946270859),(787,3514655),(788,3547451),(789,4612172457770182328380),(790,122060220260487),(792,3383583),(793,157235464634379),(795,116010692018355),(796,2147721230),(797,596754201993319784273983955086),(799,127006076756137),(800,218256548134952),(801,220455571390504),(802,224851805790218),(803,3187015),(804,15033630799),(806,162179173138438),(808,16846184635),(809,1080992018774810792),(810,3547439),(811,1085462629361762350),(812,203421664428114),(813,126451018448938),(815,3449143),(816,121509860958346),(817,413),(818,3547447),(819,76473450479738993033724076),(821,3416379),(822,1085496714558021798),(823,8264825944945488822298),(824,12684591131),(825,13208332681418425950255),(829,1085468127255675049),(830,30790016974870),(831,11142090152090762821673),(832,1080967826297389200),(833,61057211016662830317445259),(834,76473708761182573486997692),(835,224306009833544),(836,1558299901862240282),(838,1040445325121503367),(839,100617193595030),(840,30239925518358),(841,238053864243226),(842,76473782584190414391574709),(843,1053968771675086944),(844,3514703),(845,1139540460647653546),(847,3383639),(848,9335137998015013806255),(849,123155772080155),(850,127007486173239),(851,3514711),(852,5839044663),(853,9335174030110903509197),(854,23287488567),(855,391858252860178502),(856,56630687948822),(857,3514715),(859,712726),(860,999920627271458958),(861,1040449725315268631),(863,138555177107636),(864,5838970933),(865,53332488618016),(867,549710062648836114465542234251),(870,72544219934816898037104779),(871,68725986951200),(872,3481959),(873,1121523313359118505),(874,1139513521673158810),(878,4612231016111888195658),(879,3416427),(880,420),(881,544756488992145071750031548561),(882,1135035759427666013),(883,1396163716932059174),(884,14021083914122044071965),(885,6912925775),(886,4612231016111619711055),(887,37480832969660159670714408),(888,58829241442318),(890,57181517660198),(891,72846414748457629229113520),(892,3416435),(893,1396207699544694834),(894,132503030833198),(895,58830784872486),(896,8389402656),(898,205060126621702),(899,436892598255484951),(900,15238010518364467462231),(902,3449191),(903,43435675926542),(904,623996742093032377856596467912),(906,32439284351002),(907,68727597662268),(908,6752319075129433923726),(909,8523395675534191108231),(910,1085494515534741673),(911,1139513522344140947),(912,623996742093032377856596476104),(913,58830784905258),(914,26391433527334),(915,128658296061990),(919,463901001410535438),(920,53331481591834),(921,32989308600346),(924,1121528813869990061),(925,9335137998014946705584),(926,32989308706842),(927,117659959230487),(928,1013430876330262673),(931,3959685134),(934,3959685142),(936,436899746893348896),(939,463901001343385614),(940,123709487816849),(942,1139543212648317130),(943,102266795687962),(944,113261374865430),(945,138553498763357),(950,6174687258),(959,963872585039691799),(978,1035941176207073322),(983,58830449360938),(987,596757829582516449792287637680),(990,76473708761182573218447534),(999,1630429522770616362),(1000,1745010702),(1002,1058448728514699406),(1003,8670969627573977489550),(1004,8191286726563405881489),(1005,123157785346075),(1006,14430077081),(1007,1693419988130340967),(1008,100616656707630),(1009,6510215200),(1010,5839044630),(1011,9150666051479267770566),(1012,436893146467745806),(1013,8389599288),(1014,481917599077490714),(1015,481918149437284378),(1017,59380809392170),(1018,66497856869814173953056908),(1019,66528239034471),(1020,999915679401951374),(1021,563012083009585200),(1023,116562259992721),(1024,3547423),(1025,1396163717200535590),(1028,100617059221639),(1029,100617059246215),(1033,100615717068947),(1034,12282380311),(1035,157234122457102),(1036,11142315338119512449038),(1037,8302034746099316695182),(1038,126455515504777),(1039,56826413324833400558870668),(1040,132506722082992),(1042,1288082823433101326),(1043,88521223381088),(1044,1139543212648366288),(1045,1040449725315334286),(1046,1044962122311065775),(1048,66497856892333821558685842),(1049,1040455770481967273),(1050,1139513522008596634),(1051,3514721),(1052,3481935),(1054,3383643),(1056,16175046832),(1057,544750442739634438176733528204),(1059,1139534414675706009),(1060,3481903),(1061,842268247806033966),(1062,3449175),(1063,3210102802479558344718),(1064,102264984453263),(1066,626473226892704302462595039412),(1070,1040432131183337622),(1071,3416445),(1072,213310893555784),(1073,932347939015483531),(1074,16980361403),(1075,1630431723405295658),(1076,43433863675926),(1078,16779059407),(1080,3416411),(1082,9298167905233891016730),(1083,113259563843727),(1084,13208332673172088709158),(1085,190221686333466),(1086,1121520017172832401),(1088,1126029113486319786),(1089,136904298430497),(1090,16711385121),(1091,103916131229862),(1092,1004420926685913241),(1093,1040432130981970062),(1094,8265132240304329556001),(1095,13208413754460270542886),(1096,1058469621920293067),(1097,7932807100959110078600),(1101,102816619372691),(1102,16174882992),(1103,71032878404550149321121931),(1105,113262181089312),(1106,623994324020014200917109104779),(1107,3449203),(1108,8634076139426088599690),(1109,6494024117452704669832),(1110,1711436585998450748),(1113,1918659564040838266886),(1114,32340684347767820887670790),(1115,10201341985),(1116,11142315338119445266446),(1117,1666400589724663858),(1118,8633913992245169733770),(1119,1396148323836420118),(1120,132505379938511),(1121,619041052521112706395909251211),(1122,1126029114626760843),(1123,1126029114626662539),(1125,1139543212648317098),(1127,1139543212648267957),(1128,16645005492),(1130,3481963),(1131,1139548160517701813),(1132,103915594293390),(1133,96218677321870),(1134,13355929156954645553199),(1136,463918595677175822),(1137,64987511238522682488291475),(1138,71032915230467257751773318),(1140,1135043459364593742),(1142,69521425950599287017750662),(1143,13577366650333239574576),(1146,14832722120),(1147,1810641),(1149,9150670557827942711496),(1150,16443343048),(1151,824258249356419210),(1152,15101255884),(1153,132506722214088),(1154,131955220553809),(1155,16711950540),(1157,102261762416683),(1158,1126029660623855691),(1159,15704318051),(1160,15705358435),(1161,1085491219147604166),(1162,96768433111086),(1163,1728658),(1164,1130521717258764434),(1165,9187564043226314358990),(1166,5030617005654268494683872586629272),(1167,1013431976714641568),(1169,1013423727357141137),(1170,13826056343),(1171,56826413324833400894414988),(1172,435807790716356108556700885127),(1173,190229135417370),(1174,1288077324331466777),(1175,100617461899411),(1176,3210107309380807507974),(1177,614086269754220192650973413528),(1179,68725986967626),(1182,916185040805901156987932467227),(1183,13356005721448725102666),(1185,9298244509318241820880),(1190,1040449725517127830),(1191,1558314197057093658),(1192,999913480378343563),(1194,9335178530411660304589),(1197,1085494518957400233),(1198,12987052816778052313120),(1199,1035925232752582790),(1202,100616656593031),(1203,626472924403003990072066957488),(1204,76473745654662473092538556),(1205,5903647236803349586055),(1209,1288077325875019805),(1210,69521425946094587946287304),(1212,1121528813870358728),(1213,1288077325875019802),(1214,13208413754460270772294),(1215,1121523315976364201),(1219,58830046773327),(1221,190221686227003),(1222,5030592245946530158944270576828599),(1223,1558374127755739162),(1225,6174728218),(1228,76473708761179823500034248),(1229,138550948364315),(1230,108203325476540737525571663),(1231,414376247842521110),(1233,8634076139976448901318),(1236,26297235985448724523532298),(1238,1013431975707648145),(1240,1135044010865778838),(1245,9150666051479267893455),(1246,373842204814802950),(1247,50583373561881),(1252,93469629595694),(1255,614091105900292574227858055366),(1256,16779059415),(1257,792729753094414482),(1258,188022327492633),(1260,544988887400448032),(1265,75264524642109967228846280),(1266,190223900885021),(1270,3039579),(1271,544757697290793403921059741836),(1273,8191322759208446902418),(1276,62128917282895),(1277,9298244509318174343337),(1278,179771359182854),(1279,139103053611165),(1282,1558304300445851707),(1285,9224214310052397531275),(1290,15772401851),(1291,132506990485703),(1294,1504253408134668358),(1295,1630361895557636173),(1297,9150666051479267508390),(1299,9224214310052061986962),(1300,139104396075209),(1301,76473450479738993235148974),(1304,8892344075504718610592),(1305,1085481871217631337),(1306,1540287703248683087),(1307,76171182131347189529133243),(1310,14905478146905801613352),(1311,3874072990348069928984),(1313,9187564032779745624237),(1314,16711868620),(1315,1121523315976560841),(1316,1044962122311319758),(1317,16711778457),(1318,1121528814138884321),(1319,139104932921525),(1321,9335178535359059812533),(1322,1139547609687875765),(1323,9224218816401273946282),(1326,842273746773524627),(1327,1612416766616059942),(1328,127008760782983),(1329,1139539913106366621),(1330,16980467934),(1331,139100905865373),(1336,1288061932712230937),(1339,1040455771018895529),(1340,9298280541963551113388),(1341,1044962122311327951),(1342,8486502190685374505162),(1343,131951059410991),(1346,56825306493165181198278796),(1347,75564800543959785588080774),(1349,190221686292539),(1351,112443752373287389384835154),(1353,72845455256526777952116878),(1354,1288072928097067030),(1355,76473782579684065045807309),(1358,999913480378474635),(1359,623997044324487282064853745838),(1361,1288077325875019790),(1362,1139548159443640499),(1366,126458200178759),(1368,8670969628123868012742),(1369,139104396075212),(1370,9298244509318241714379),(1372,1040449725315334290),(1373,1040449725315375251),(1376,1139547610493059240),(1378,100067437764751),(1381,22951944214),(1382,22951944262),(1384,842273747645841542),(1385,1139543211775746249),(1386,1139548161054703825),(1391,1121528813870399686),(1392,136904298864847),(1398,1058448728716075162),(1399,968387729405624455),(1400,1116992771535577142),(1402,27179311110),(1403,8670969627573977735313),(1404,1126002723327918234),(1405,1130531065322496166),(1406,1085463728873414798),(1407,1058449279075868826),(1408,13577348635934797389872),(1410,8191286724913870004363),(1411,8486322025257252274310),(1412,1753299),(1413,32039412254177976394047494),(1414,1139540462862303419),(1415,1085463728604979342),(1416,1044962122311000233),(1423,8597218666330316988586),(1424,1040428282691272873),(1425,1126003273486385299),(1426,1085497266528559277),(1428,96218677100583),(1431,1085463728873414795),(1433,134702389682322),(1434,7896008188953822920851),(1435,8892389092256384262289),(1436,98416425255046),(1439,127005875363990),(1441,136351656902713),(1442,8892339564757392293904),(1443,1040455773166624934),(1445,69520097640890996886749318),(1446,31131758528153741401669642),(1451,23575750664013640577925126),(1452,76171219020329538498928782),(1453,1121528813870399654),(1459,128657693171850),(1460,1049465171377447046),(1461,103916332572838),(1462,126458200121478),(1463,139103993340111),(1466,12322888959833724805134),(1468,188022327492663),(1469,15033565217),(1471,9224457533572756398253),(1472,12322934001327489499150),(1476,13824811023),(1477,56826413423925238221193362),(1478,842269349062525062),(1479,9224218816400871252138),(1483,72846414644858892733243558),(1485,9298244509318241452204),(1486,8523413693231168536710),(1488,71031291808897980798419078),(1489,1139539913509036205),(1496,7932924208295196278922),(1497,8670987641421523443850),(1498,56826413423925238221193367),(1503,623994626140594960057253593254),(1506,9298280541413661114535),(1510,16711360598),(1512,1139547610761617589),(1514,1558304301116940314),(1515,132505379938449),(1517,13355929156955920621615),(1518,1121523315976298665),(1519,1139548160517439581),(1523,190221350682650),(1524,1135035757279961163),(1525,9187564043223428407462),(1526,1121528812594897041),(1528,102266863780006),(1533,8634076139426289926282),(1536,8855364996965891448886),(1537,927841582420713487),(1540,123159665287320),(1541,1121528814205788361),(1543,1612347497450889254),(1546,10470228001),(1549,103916131229846),(1550,8523413690482456576143),(1552,13356577678601401155626),(1555,549708249223177143685061689370),(1556,96768768565387),(1557,1085495067438088337),(1558,138554170392762),(1559,136904768463029),(1561,71032878404550149320876171),(1565,1630361895557521450),(1566,10470252679),(1567,85772310077578),(1570,130304208887976),(1571,62871780364736984255660168),(1574,9335178533709792256157),(1576,842273747646120104),(1585,13356163207),(1587,1139544861982556347),(1593,846779546565165203),(1594,74962256293718160435437736),(1595,76171551088751611135533226),(1596,118209782366355),(1597,127005875388591),(1598,1040434330542112918),(1601,1139513522210095258),(1606,15033663521),(1609,1008919573410086987),(1610,66526963793952),(1613,66526963695648),(1615,12483526683),(1617,563012083009773610),(1618,1504245711217672239),(1620,1396163716999208998),(1622,1008919572671488015),(1623,5111721881337825933207185560600721),(1624,222654258888719),(1625,127005875372078),(1629,1666390692912095282),(1630,76171551088751611135475757),(1631,102814874558598),(1632,16912425016),(1635,102266863665299),(1636,69521425950597084236365958),(1638,12987070839973862440977),(1640,15053002578592818323462),(1641,30830781564451929039388678),(1642,213858971246598),(1643,136905574195431),(1648,132503232192687),(1649,792729753094307879),(1650,213858702778378),(1652,4787230567801684267853193982386351),(1653,9187564039927511089312),(1654,1139543212648267893),(1658,1288059732145324039),(1659,891425031574052344718489354278),(1661,102266863739049),(1662,767614100285683728870908674075),(1663,68727597703228),(1665,9335174032310597722319),(1669,2029376059480614297610),(1671,1085495068646301872),(1674,74962256293718160636829871),(1678,9298280541413661106343),(1679,12766281923774676959310),(1683,118210050842771),(1684,1139547611030405301),(1685,936862535235256395),(1690,837770148085883049),(1691,1010267275345448851108805279782),(1692,8633859946850014077069),(1693,190230343270459),(1697,16912228384),(1698,1666400589724704818),(1700,1288129554824822798),(1701,103916399558813),(1705,8228094636420488208523),(1706,100954161428872561093558286),(1707,75564763632450092364177547),(1708,1085494517682217105),(1709,193521630584849),(1711,1121523314097250473),(1712,96768164479022),(1713,6494001589552519897103),(1714,3288653839),(1715,932356183070220359),(1717,1121528813870096557),(1718,1360200340318011430),(1721,1040455773166362759),(1723,1121528812259319953),(1729,28253544470),(1733,22952861783),(1735,139100906021032),(1740,1134986277444886544),(1744,138553498763296),(1749,4787193422950786419182440184782988),(1751,6678442016945168629896),(1752,1139533315029967005),(1753,1085494517749383337),(1754,96768432914478),(1759,1540287703248658454),(1760,1288072926284922897),(1762,1666385744035799095),(1763,7674566190327541407759),(1765,9298244509318241558704),(1766,1135035756072149085),(1768,118209782390931),(1771,117657945956491),(1773,22952984758),(1775,9187564045425672847533),(1776,7711459685072970612876),(1777,8154253602084701175944),(1782,1139539912234213546),(1789,842273747377504394),(1790,16912425077),(1791,1040455772025577647),(1792,9187564043226247192749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32340bb89231829 0x1df614182bc8ecf 0x30ec298821d03f1 0x70c5f5478386e6) (w 0x18263048c0e8f0f 0x2c3a3c4c1a50dfd 0x2e5a3cec1c3012a 0x1e4a3d6c1c304da)) (q (w 0x8e43b047b18d62 0x2460488b0e8ec3 0xa6c3c680270f61 0x8e43c780050006) (w 0xa6e404811101de 0x17aa088c11115dd 0xf92186c30d0782 0x184434e80790106))) (q (q (w 0x121c24482d70646 0xc8e485879480f3 0x5821f2c26d0f2d 0xbd218fc06b063e) (w 0x151c2df88b702e6 0x2f5c17ac4bb16f6 0x14d2244c4bb16f6 0x1243f945358a9e)) (q (w 0x151e0778dbe8093 0x2b2a2a7c47b0cb1 0xc9c522416782ce 0x144439c8a78864f) (w 0x123441b84c48b7f 0x17ae25b878c891b 0x17ac21e86270a91 0x19661388db28a93)))) (q (q (q (w 0x334234ec6d30c7d 0x186a322c0f30c8a 0xce41dd40f181e2 0x11743a143bb810e) (w 0x2239cc5490da7 0x16bc2d1808d1026 0x62403582650166 0x18042fa87631b32)) (q (w 0x23440d18485029e 0x36640c488308b47 0xa8c1528aa50ec6 0x168c49782c50512) (w 0x6dc1e783db090a 0x180408688890fc6 0x1d0c39c85eb0966 0x1f72151c7690a92))) (q (q (w 0x1e40db454980da 0x60c2ee80870266 0x1f8c1e983d90e0e 0x12cc3c882a30bd6) (w 0xa8e259879080f3 0x207a132c26516f5 0x32345bd80dd0a92 0x168e259807902e6)) (q (w 0x16040dc89290345 0x5cc6468b7b0012 0x42c4b541b9829e 0x2dec646800901ca) (w 0x12cc03c81730372 0x354c64645a38b46 0x12cc0a780790b46 0x20c44868d3a8b47))))) (q (q (q (q (w 0x1e6a026c007009a 0x24344a7898b17be 0x23fc3b4871503d2 0x1acc2c1854d009a) (w 0x4e4331843d0de6 0x16043cb80e507b2 0x5cc300825b04da 0x2dec64684b70f1a)) (q (w 0xa8c259814f0ef6 0x322026c0790b46 0x5cc24285af8a92 0x1e46468b7b0b46) (w 0x5cc2d745eb8966 0x1e46468b7b0b46 0x27e43cb45a38966 0x17ac2d188410b5f))) (q (q (w 0x13425b82a30f1a 0xc4073832a8b47 0xe040ab888d073e 0x17c0468c2905ea) (w 0x2dec02685a3000e 0xa8c03c8173191a 0x12ba026c4b3029e 0xc642d741998332)) (q (w 0x1e345bd808d11ee 0x5cc25b84850332 0x12cc0a782a300f2 0x9b42444199800e) (w 0x160442a82f48633 0x27e4245879b063a 0x114422d83190f2e 0x1340a7860108ba)))) (q (q (q (w 0x1e341518199000e 0x12cc5bd8c8d096e 0x33fc3cc419980f2 0xc2418e845d0f36) (w 0x1e4151804d191a 0x2c942d742f58966 0x8cc3cd80370916 0x1f740d18db111b2)) (q (w 0xbd40dc8893005e 0x32343c68199029e 0x12dc151804d16f6 0x4ea01bc0790966) (w 0xde03c80370966 0x33943e8404d8c5a 0x37418f81a280f3 0x186466a80788333))) (q (q (w 0x7c40f581a7035a 0xe5432a8243048a 0x69e2d485c680f3 0x6b623f89ed1175) (w 0x2b605a83a30159 0x5cc016804d015d 0x2dec64687dd00da 0x1d642c3404d88ae)) (q (w 0x6e609d80b5982a 0x115c5bd404d809a 0x30520f8c58703d7 0xb4121c13b0eb2) (w 0x115c05a42a383e2 0x1d945c4872e816b 0x1da407281a304d2 0x4ec0b98c63024e)))))) (q (q (q (q (q (w 0x1e4c12d8b7b191a 0x8c1a680ad0456 0x1f7408582a302e6 0x2dec09d84510ffe) (w 0x112a011c04d016a 0xdc05a813b0216 0xa8e3768790815b 0x1401189170159)) (q (w 0x1e4c1a689f28047 0x14586879b0546 0xe8422e87990216 0x1e3401b8bd70f2e) (w 0x8c5bd84510ffe 0x4ec02687dd11ee 0xff43b44005816a 0x13fc05681c7081e))) (q (q (w 0x171c3c98503069a 0x1e6c38585a90546 0x1446885fd0cc6 0x1e5c011816101ca) (w 0x1ffc1d183a10f1a 0x11443ee879917ae 0x32345bd88f708ba 0x5cc02680b50276)) (q (w 0x5740728320800b 0x912011c05f0b1e 0x1a6432a83b9016e 0x4aa026c43d072a) (w 0x115c2c340ad8eb2 0x39c2c740ad815a 0x42e01b844a816f 0xd443af856f004d)))) (q (q (q (w 0x1e341e78005065a 0x584184845b05c6 0x5cc3ee83a311ee 0x2b4646813b01ba) (w 0x71c4c6875e838f 0x5840ac830901ae 0x11743ee88f70746 0x5cc01b80dd08b6)) (q (w 0x2b41718c8d0276 0x17f407285c0838f 0x1d7c3cd83091062 0x245c4fc898d0916) (w 0x1e446468173006e 0x4ec22e845b05c6 0x71c3c68bd70f2e 0x1f741d088f716f6))) (q (q (w 0x2202151c0ad0276 0x1d943cd820b0ba6 0xf42b7848b0f2a 0x1f74151832d13f2) (w 0x1e443c6813b079e 0x245bd8bd70f2e 0x71e00280ad038e 0x2b40e384510275)) (q (w 0x2dec1f587dc815b 0x5da0e3c0ad0276 0x71c1fa858708ce 0x1d92056c037015a) (w 0x2e43c841c7812a 0x115c3cc8005006e 0x140c41087968547 0x1cbc44784ef04b6))))) (q (q (q (q (w 0x1f5c5588077065a 0xbd60d786e10e1a 0x1e541c68dc71171 0xa8c3b481af05ea) (w 0xdc3b283950caa 0x1b43c9877b02e6 0x7c422d84510656 0x115c3cc8c8d015a)) (q (w 0x1e6c36e87968547 0x99406481a3063a 0x1e541b6802f04da 0x1f6405780b30d72) (w 0x174151809515ee 0x1e643c98173006e 0x116c228832b00da 0x115c64680ad03e2))) (q (q (w 0x1e420f8c1f10486 0x23ec3cb424389a6 0x90c2a6845b0fee 0x6e4056879b0b52) (w 0xa8e05a87930f32 0xeac0a483891651 0x26644ff806d0f2e 0x1d94228845b0fba)) (q (w 0x14c40f481f30a9a 0x1e5426e8373086e 0x1e645bd8c8d0ba6 0x1b8438684070dbe) (w 0x2ca17ac78d0f26 0xeac18e83890b02 0x7cc2a687651b56 0x13741b984370a62)))) (q (q (q (w 0x1e343bd81730f2a 0x2a5c6468b7b00da 0x114422d87dd13fe 0x101c36f82a305ea) (w 0x2d4646877b0f26 0x7c60dc81f1015a 0x7c422a845d0275 0xa8e4fc879083e3)) (q (w 0xa8c3cb826d1081 0xa8e30f878d090a 0x2e242e38079147d 0x96c111830b0e16) (w 0x1fac30287170cc6 0xa8c3b2809f0166 0x187c22e87990b52 0x1dec3cd806d0736))) (q (q (w 0x5cc24f89ff0656 0x1c08d80ad000a 0x1e624281f108a2 0x27c3cd856704e9) (w 0x1cf43b4885d0486 0x140b9854d0466 0xa2c65642f58612 0x10f438786990d66)) (q (w 0x1d9442e85128517 0xbd41d5836d0516 0x1e64225878d065a 0x35455d83090ef6) (w 0x115c22e812901ae 0x1e4036815902c2 0x2b40b9845b0656 0x7c42288107000e))))))) (q (q (q (q (q (q (w 0x148c0f580dd006e 0x35e597876480f3 0x156a083c26d0ec9 0x5cc446816110a2) (w 0x17a20accb7b191a 0x1e442b783d907a6 0x1db41b9885f082a 0x4a43b2828b080e)) (q (w 0x112c0ab82a3065a 0x5cc01b8121024a 0x187c3c6848516f6 0x27fc3cd85a911ea) (w 0x11743cc8c8d08b6 0x4c026412188ae 0x1e44171856d0a66 0x10f42258627065a))) (q (q (w 0x21443b28157023a 0x4840578077011a 0x23d430f878d0846 0x5cc01b8159090a) (w 0x116c22881f1015a 0x2402f845d0f32 0x2dec646800500f2 0x22b43cd401388ae)) (q (w 0x136646848513fe 0x15342b188dd0f29 0x1341d586e30046 0x5cc20386df10be) (w 0x2dec646805f0ef6 0x21443c680238eca 0x2b428d8055011a 0x1e64228845b0656)))) (q (q (q (w 0x1403c800908ba 0x4c184845716f6 0x1562a68242809b 0x323402f80590755) (w 0xa8c011405996f6 0x15402c88f502a6 0xbc0928a670f36 0x13415f80af0f1a)) (q (w 0x1e6402f80130612 0x32345bd80090656 0x115c228845b08ba 0x140b9803700f2) (w 0x4e0dc81f1015a 0x8e072831302ad 0x1e3403b83730e1d 0x23dc02e83e3065a))) (q (q (w 0x188c25589190f2a 0x2e2c6ab86d5021a 0x80c0ae815701ce 0xc5c49380090282) (w 0xdc0d0819d00d6 0x4ec009800502e6 0x378a026cb7b191a 0x5745c5810d0d1e)) (q (w 0xbc0b980130046 0x1e613885c280b3 0x1e542eb805504a1 0x1e6403c87970c0e) (w 0xbc0b9845d0fba 0x2dec09d804d0346 0x4c18d879b0612 0x122c3c84055991a))))) (q (q (q (q (w 0x2dec02a805880f3 0x50401181a3000e 0x5cc009813b191a 0x1fec3cd4055809a) (w 0xcac1cf888d0636 0x37843cb80e706c6 0x2bc12d8271079e 0x83402988ab0f2a)) (q (w 0x8c0d1802f00aa 0x4ec00981730282 0x14e0268b7b191a 0x8c0d1802f1125) (w 0x5cc0298009027e 0x323409d8013000a 0x2dec2a4804d16f6 0x1605a813b191a))) (q (q (w 0x4e01b84410895 0x3742ac80cf1bc1 0x136383874c805f 0x1bfa029c5d514a5) (w 0x1eba02ac00f0022 0x19fa02cc043008a 0x7f43b2408d83aa 0x2be01b878e815b)) (q (w 0x1d9205ac0370971 0x357c3b240cf8faa 0x4761718992821b 0x37fa057c4e9015d) (w 0x5143b24121865a 0x5162938764824b 0x1d0a0a9c7010e9d 0x1f540d140af815e)))) (q (q (q (w 0xb5a0acc5190786 0x2b341ab833f0c8e 0x10f40db87e30d4e 0x5b402288e0833b) (w 0xf4c51a89310106 0x20044268839143a 0x17fc0db87e30202 0xcd435883950dc2)) (q (w 0x7ae0778b3e8373 0x6d20f8c19d0f21 0x2c2c0b641fd8c9a 0x1acc313873117ce) (w 0x40c3b44203887a 0x20c09a87d0841b 0xb4c0da864b0c2a 0x199414088bf057a))) (q (q (w 0xddc3b441b5872a 0x1a9c01b878f16f2 0xdc3c78419087a 0x9c6096899e84a3) (w 0x9565d18c7704a9 0x68a145cd350345 0x952151c009125e 0xa2a100c6010402)) (q (w 0xe0c05788ff02b2 0x6743c741598c02 0x86133802084ab 0x99e3d0860f0f7d) (w 0x2d40ac8b7f0401 0x1384057814f0c02 0x205435b40af84a2 0x1e543c98cbb04f2)))))) (q (q (q (q (q (w 0x94420386f9015e 0x1a9c6ed80370f1e 0x882057c037087a 0x1a643cb872d023e) (w 0x29fc12281a5087a 0x2d61ca86550eca 0x26a208fc1950ee5 0x14b423e8491091e)) (q (w 0x8a41ba8337065e 0x1a9c31384190766 0xdc3c7843d0d66 0x2bc00e879b09ca) (w 0x743758792803b 0x12d43c680370f1e 0x6743b7401d815e 0x1ca201bc78f0a7e))) (q (q (w 0xebc240406580ca 0x5b43c883710d86 0x101c21e88710c4e 0x1caa057cc9f191a) (w 0xf41e783db0f5a 0xf63ed81390f0a 0xf20a7c1eb0bb9 0x7453284e30242)) (q (w 0x53c3ed8139077a 0x313446b81a2807b 0x4842548ab28243 0x5662e9855d0936) (w 0x1e442ee87070ed1 0x10ba01ec03d05c6 0x1e6c12182050782 0x120c3ca836f02b2)))) (q (q (q (w 0x1e6420c8139140a 0xf4002878f0ef6 0x19ac057857709ca 0xc3a01ec40710e2) (w 0x2be01e876505c6 0x8142618ced0f35 0x1e5430e86cb09be 0x28141ba8101090a)) (q (w 0x10641d98a951516 0x143c7877b0f32 0x101c43884e5015e 0x1d9421e86a70c4e) (w 0xdcc16a403d807a 0x189c319877310c2 0x7453240af887a 0x228c031841682b3))) (q (q (w 0x3bc3b28b3f0ed2 0xf41d6874d061e 0x15c20f5c77b0272 0x105c2028447104e) (w 0x1da4451875f07ca 0xc3c0778765167e 0x1dec09c81eb0e9a 0xf425d83ad0aee)) (q (w 0x121421a41eb803a 0x10f426c88710d4e 0x1e3c20e8405080e 0xf40f58173000a) (w 0x1dc35d403d803a 0x3f41c78be683d7 0x214415878f1326 0x1acc07780770102))))) (q (q (q (q (w 0x4e421e874d0e8e 0x8861eb8ab28403 0x1e3a121c03d0f19 0x94619682298452) (w 0xa2e0e18dff168e 0xdb40ce8b450791 0x1ec415878f17ce 0x1d1c43880ef00ee)) (q (w 0x4e427284070e9a 0xf40cec77b003a 0x138c121828b0eca 0x26c37b42d582b2) (w 0xfcc2268b47068e 0xdb4237409b803a 0x1d1c438807717ce 0x4e404d878f080e))) (q (q (w 0xa2c16a82ef0ef6 0x740ac84e30486 0x28a447a861e8137 0xda145c5d30bee) (w 0x174c3c6828b0442 0x88604d803d09ca 0x1f8c3ed87dd0cdd 0x1da437b83cf07d2)) (q (w 0x138c272803708c2 0x164c5628500806f 0x1a944d183cb0ace 0x1e3401b83f30ed2) (w 0xf404d822109c6 0x8043bd4037803a 0xf429584cf0eca 0x1c043ed409b8486)))) (q (q (q (w 0x1d92100c14f1336 0x90c01e8201033a 0x26c2ec886d006e 0x1d1a01bc0370486) (w 0x376c3bd874d03d6 0xdc21e86a70f1a 0x362c1e24037807a 0x18d41b683cf109a)) (q (w 0x4e440b81470fd2 0xf2a04dc01d0832 0x4820a3c01d184e 0x322090c55d0ba6) (w 0x6641848daf0146 0x146c04787ef020a 0x4bc0908795028e 0x5cc1778d590276))) (q (q (w 0x1e743b283f70e36 0x1dec002878f0832 0xc3451f40a3803a 0x9f431485cb0b8e) (w 0x6b435a870b0e26 0x1e44245887b0e12 0x143c784190a3a 0x26fa090c01d0b52)) (q (w 0x16cc26c8743090a 0x1e64051879b0242 0x1e3c0b982e30ef6 0xac420e83f7000a) (w 0xdc01e878d0056 0xcb442740a3803a 0xdb41e483c500ee 0x106417186ad17ce)))))))) (q (q (q (q (q (q (q (w 0x107401e878d07ee 0x1e3c05187690206 0xde00e8037000a 0x2541368a93078d) (w 0x53c3b2403d87ee 0x20ac12a40a3861e 0x1d1c3a680ef00ee 0x180a090c3ad09ca)) (q (w 0x6343a04147803a 0x1dc3a3414f894a 0xf24495878e8333 0x1d1c3598077089a) (w 0x67600e8139087a 0x2fc45b582a51061 0x1e420d6ccc70586 0x1343a1878f08ae))) (q (q (w 0x20043b48a710206 0x1e341ca874d0146 0x1e42026c77b05c6 0x134051c77b0242) (w 0x67403d83328243 0x6763bd80270e8e 0x1dc081844d0f1d 0x6743b487470e9a)) (q (w 0x1363bd804d0242 0xf640b384870bd9 0x17b2090c0050f1e 0x61c26f83dd044e) (w 0x430d863d0d92 0xdd40448a950202 0x20041d981210832 0x143c786b3072a)))) (q (q (q (w 0x621e86990d4e 0x1da408181710369 0xecc4ea8001004e 0x47440086a70d66) (w 0xcc2958395087a 0x1dec17184e50f1a 0x52c002878f0832 0xba000c04d0256)) (q (w 0xf1428d80a9014e 0x143c566832d079a 0x143c7817316f6 0x1d0c1b683e7003a) (w 0x1acc07b848517ce 0x10f435b811d0d4e 0x1e3c095817305c6 0x1e5c000804d000a))) (q (q (w 0x87a000c799006e 0x43b48103000a 0x602680050f1e 0x17c6eb88870b35) (w 0x222c59f858100ae 0x2540e18257117a 0xbe68a8764804f 0x2201bc3db0fc5)) (q (w 0x15e0e1804d998e 0x161a053c3090fdd 0x740b984670e82 0x4862b980b88153) (w 0x1ebc29885ab0725 0xe5c3a68747001a 0x155a0b8c5311316 0x338c3b24187803a))))) (q (q (q (q (w 0x48600e8120836b 0x15cc47680d31991 0x3f410140d3803a 0x8062e9895483d7) (w 0xec1b685ab16ad 0xeb411c88a9079a 0x1e3a01dc01d00ee 0x22f43b241b98372)) (q (w 0x285c1e586608407 0x1a142fd824b07fe 0x82c2e9855d0e76 0x15442bf421f803a) (w 0x742d94221846a 0x157469d85fa844f 0x90e3ae836d0ba6 0x95618482e30e65))) (q (q (w 0x138446581e90486 0x421e86b30ef6 0x484496878e8487 0x2f6c3f9876505c2) (w 0x95c11186ee84af 0x1d0c5a18c95143e 0x10f431387990ef6 0x1c3417684070dbe)) (q (w 0xa7400087930dc2 0x177468582d884af 0x1fcc02382e10436 0x1b8438682ed0a62) (w 0xe5c4ec426d853a 0x9b411186ef046a 0x1dec14e82570236 0xbb420386df0f32)))) (q (q (q (w 0x43c986e10e1a 0x4840dc878c8237 0x1fba0c3c793030e 0x2d0c0c3876505c6) (w 0x1e543cc877b0002 0x1d7c40580b8830f 0x1dec5ed876505c6 0x1e5448884070dbe)) (q (w 0xb8c1e04235803a 0x9f41f842578ef6 0x287c12b86ef0b5a 0x46c0c38235036e) (w 0x90c488879505da 0x1e6c3c987990ef6 0x18a4370870d0aee 0x420386df072a))) (q (q (w 0x7a412a821e8237 0x13843de88cb0eba 0x3c20c3c77b0002 0x86c2ee819b01e6) (w 0x1fcc136804705c2 0x1b8438682ed0a62 0xe444c540f1853a 0x3c411186ef072e)) (q (w 0x1b7c21e86b3053a 0x1b8438682ed080e 0x2f413e82e881e3 0xb8c079c5dd05ce) (w 0x24443ca82ed01e2 0x1dec08d8791030e 0x1c342bb879b0f26 0x1732078c0010dc2)))))) (q (q (q (q (q (w 0x2fc30d819b0a1a 0xfc42d2800d0b5a 0x86c16f85dd02da 0x14c43f9804705c2) (w 0x198c38587930ef6 0x1b84453843d0c4e 0x1e5448884070dbe 0x130c23a8170808f)) (q (w 0x6dc24285fd0b4e 0x1dec18480470a9a 0x10f4359879b0aee 0x1e5448884070dbe) (w 0x2e40778808808f 0x1d94171875f0bba 0x101c36f877b17b6 0x46e00e87951222))) (q (q (w 0x5b400682850725 0xb8c2ee873305ce 0x11c08d81b7143e 0x189c2bb87990ef6) (w 0x3c420386df087a 0x90c3ca80011222 0x12c3c640478f36 0xb840b6807708de)) (q (w 0x1e4c29887f306da 0x101c36f843d0c4e 0x3c600e87951222 0xdb4297846f0f9d) (w 0xb8c0b6807702e2 0x189c2bb877b01e2 0x101c36f843d0d66 0x90c3ca80011222)))) (q (q (q (w 0x7402387910f36 0x14345948608808f 0x3cc3b281e900ee 0xb8c3f7873302da) (w 0x189c1218795008e 0x1e4c3cc877b087a 0xf2a023c79b0002 0x326a078c01d0332)) (q (w 0x178419680f1079e 0x1e44370870d0f32 0x1a241f040f38f1a 0x15141b681e905c6) (w 0x10f4359877b0a86 0x223c6b2816c8237 0xf3c078832d05c6 0x46c2a68b010afe))) (q (q (w 0x1e44307878d01e6 0x1e5c282877b09c2 0x198c37987930f32 0x1b84386843d0c4e) (w 0x1e6c2e98001008e 0x1cb40c681be81e7 0x2ab41ee83b10942 0x1dec19680f10f1a)) (q (w 0x11c3cb80010f36 0x358a078c3cf01e6 0x10f4313816d00ee 0x223c17181a504b6) (w 0x1414580857f01e2 0x1bcc3c987990f2e 0x11c370870d0cc6 0x26f41bd40f18002))))) (q (q (q (q (w 0xd5420a80410722 0x121424e876d1316 0x10f4359879b0bf6 0x7a42a2411b8a9a) (w 0x3408d83090e66 0x153417185dd02da 0x14ac2e980f301e2 0x189c3cd877b09c2)) (q (w 0x1da2078c001087a 0x2ab438387650242 0x2d5a079c78d1712 0x16ac0f981f71ab6) (w 0x46e33186bd0cb6 0x46c090c36d0799 0x1e543bd80f3075a 0x24442768017065a))) (q (q (w 0x1b8438687930a0a 0x196a079c01d00ee 0x46e00e80770242 0x1c343cb80f30bc1) (w 0xb8c0b685dd0dc2 0x3ce21e86271222 0x109c0698417015d 0xcc45ea876500c6)) (q (w 0x2e2455688a3131e 0x1b7c11086b30f1a 0x5c33186f3080e 0x1c343c9850509da) (w 0x10f4313816d0dc2 0x1e5417185dd01de 0x7cc4e440179222 0xcb400b811b03d2)))) (q (q (q (w 0x189c171816d00ee 0x141427681a5087a 0x1e4c48886e10e1a 0x3cc3c887950ef6) (w 0x1c3407889110bc2 0x1e6c02387970dc2 0x1c0400bc0010f32 0xfcc44883c8808f)) (q (w 0x24b43c787591146 0x1ba43aa85b30e86 0x1acc33187130ef6 0x5b403b83950c52) (w 0xb8c00e843d0c4e 0x11e00b80470f22 0x1e4c02387f70f2d 0x43cc80170b52))) (q (q (w 0x742ed8c2c808f 0x1d5200bc017008e 0xf2a023c743044e 0xcaa057c01d1182) (w 0x34e00e87ff0686 0x11ba078c4c10ec9 0xfcc5ac801d0e22 0x15d420e40f3803a)) (q (w 0x1bac3c7411b803a 0xb1a0b8c0050243 0x61e00e87910a1e 0x61c3b481031b05) (w 0x1e4c37081710f1a 0x5c002878f0002 0x1e34090879282e3 0x4860008017000a))))))) (q (q (q (q (q (q (w 0x2a20dfc9110bc1 0x4ac3c7811d090a 0x5c002812102e2 0x2b542da8bd6802f) (w 0x4862ae85d31052 0x144411786591581 0x2f5c227835a82e3 0x33d20b8c51102e2)) (q (w 0x117c38c421f810e 0x8d612d85be8443 0xaaa121c5030c11 0x28ac4658667044a) (w 0x4842718170844b 0x7440fe41218a22 0x11740a9874882e3 0x4c40b882bc82a7))) (q (q (w 0xafa098c281117e 0x11ca0b8c01d089e 0x253421688c1073a 0x20643ca41d1913a) (w 0x95619687e483fb 0x264a12bc01d08cd 0x19e2136c485193e 0x1c043e1428b8c36)) (q (w 0x6ac1da81b6853b 0x3394150861902a6 0x137410d81f70b42 0x1c3439e82810e2a) (w 0x177407a86e1114e 0x102c2f8808a82a7 0x185c30e862f092a 0x19d424683108117)))) (q (q (q (w 0x7dc2d08ce50542 0xa0438a84dd0436 0x10f437088a70e7a 0x25431d41f78bba) (w 0xcf204ac01d07ee 0x40c07f80fb13fa 0xa0c13d88b48437 0x60c15e80850543)) (q (w 0xf52155c6e10cbe 0x1cbc02182190c36 0x3ec07f81690eae 0x5b40228b808087) (w 0x40c2f240458106 0x11ec1754083882e 0xe54314827d0422 0xafe36787788423))) (q (q (w 0xf2a16ac45902e1 0x7426c42d9803a 0xb8600e83cc85bf 0x1b1a173c01d0791) (w 0x744a842e9803a 0xbbe00e897485d7 0x219217ac01d1359 0x74312430b803a)) (q (w 0xc6600e891e861b 0x29f218ec01d1461 0x74569431f803a 0xcc600e8ab0865f) (w 0x2bda199c01d1345 0x7450a4337803a 0xd0e00e8b58867f 0xd921a6c01d17f5))))) (q (q (q (q (w 0x743094351803a 0xd6e00e871a86ab 0x10321b2c01d0fad 0x741fd436f803a) (w 0xdd600e88c286e3 0x24721bbc01d1265 0x74674437b803a 0x2e600e80b88713)) (q (w 0x273a160c01d0581 0x74582438d803a 0xe4600e88a4871f 0x227a163c01d058d) (w 0x7454e4393803a 0xe7600e8c328737 0x259a1d0c01d0821 0x7421943a3803a))) (q (q (w 0xebe00e88a88757 0x72a0f3c01d03cd 0x7443e41cb803a 0xd9e00e83668763) (w 0x172015c01d0055 0x74675405d803a 0xd7e00e835e8767 0x15c21dac01d0835)) (q (w 0x7423743b9803a 0x70600e81c08783 0x10721e1c01d0ff1 0x7440d43c5803a) (w 0xf1e1b38906803b 0x1d921e4c2570ea9 0x8243b2420b8416 0x26604c87648413)))) (q (q (q (w 0x83a0e2c1c50ec9 0x8e4109420f8472 0x9ce11c82728427 0x1d92103c2070ec9) (w 0x93c3b241c38386 0x9361268764849f 0x1d9204fc239013d 0x92c3b24097812e)) (q (w 0x6ee0dd87648497 0x1d92134c2690ec9 0x7fc3b242498492 0xf2e431876483ff) (w 0x1d92174c2e90ec9 0x236c3b243cd91b2 0xcde19b876487a7 0x2d2a1eacb070ec9))) (q (q (w 0x282c3b243d98472 0xf76590876487b7 0x1d921f0cb8f0ec9 0x274c3b243e3977e) (w 0xf9e5d9876487cb 0x1d921fdcb7f0ec9 0x311c3b243fd95fa 0x102e445876487ff)) (q (w 0x1d921a8c3510ec9 0x8e413a440d905a 0x104663a876484eb 0x1d921c4c3890ec9) (w 0x19ec3b2438f871e 0xe461c887648837 0x89220eca870ec9 0xe4c3b242258472)))))) (q (q (q (q (q (w 0x108e5d087648727 0x2072213c23912bd 0x8e454f442d8472 0x10ce5ee8764885f) (w 0x34e2220cd730ec9 0x2ec43b244478472 0x113658f87648897 0x1d92228cdfb0ec9)) (q (w 0x2bb43b2445b95fe 0x119e350876488bf 0x1d921c1c3830ec9 0x1a343b2446f8e3a) (w 0x11d6588876488e7 0x1d920f3c1e70ec9 0x94c3b2447b98f6 0x72e11c81ca84a7))) (q (q (w 0x1d9223fc8e50ec9 0x1b343b2425984b2 0x122667087648903 0x76a246c8330ec9) (w 0x8e429441db8472 0x9ae1358764891f 0x1d92248c80b0ec9 0xe9c3b2449b8a3e)) (q (w 0x7e00f8764874f 0x1d921f7c23907dd 0x19b43b2449d8d06 0x7060e087648943) (w 0x1d92252cb8d0ec9 0x843b2434b8696 0xe161c287648043 0x1d92255c6210ec9)))) (q (q (q (w 0x15f43b244af8bc6 0x12d62c887648967 0x1d9225bc7670ec9 0x8e405a44b98f0e) (w 0x8e61328764816b 0x1d92048c0910ec9 0x2543b242658536 0x8861108764812b)) (q (w 0x1d9214dccfb0ec9 0x15c3b2403b8076 0xf601e876480af 0x1e3a013c0270ec9) (w 0x17640a344bb800a 0x133e27e82de8983 0x241c2c382f51829 0x3d436942f588d2))) (q (q (w 0x200425e878f0e9a 0x12f63bd8017072a 0x1e443cd89050d9d 0x12ec09c847689a7) (w 0x12f40ac877b0f36 0x128e25180a888ef 0x12ec25ec1030d61 0x137e1008ab289b3)) (q (w 0xfa41be83890b25 0xdb417043898abe 0x11f403b832d05c3 0x1a7c41e816f087e) (w 0x10fe36286bd1002 0x15141b6854d0c55 0x41c04a447d8a96 0xf1e00283c6812b))))) (q (q (q (q (w 0x472274cd430f21 0x36d227ec7910916 0x128c09544ff838e 0x144e25184b68257) (w 0x1e443ca82e303ed 0x1dec2ed84770f26 0x1e540a9836a83ef 0x229c3c9879105c6)) (q (w 0x1dec14084770dc2 0x13746e2415383ee 0x12ec3ca87930ef6 0x11dc37088a702a6) (w 0x1f1430787a282a7 0x11543c7436b8f6a 0x1e4c3ca80171976 0x54c23b86e1114e))) (q (q (w 0x1e520a9c77b0502 0x1e6c3cb878d04fe 0x144c00b45198f26 0x600081528a3b) (w 0x5c60b881c70961 0x25ec09a800f0261 0x1e3c40181031546 0x13945238171001f)) (q (w 0x199440086630d7a 0x13243c64131872a 0x198c35e87910262 0x400784550f2e) (w 0x1dec0a984e509c6 0x11dc1ca86651002 0x3e29f84ba8003 0xa0427340018002)))) (q (q (q (w 0x41ca86290ef6 0xd14195400188ee 0x292c52281928263 0x14440ed83ef0ace) (w 0x335a0a9c4e3026b 0x10cc0b8c1a30b6e 0x11dc0fb80f909c6 0x7da0c9c0170002)) (q (w 0x11dc158819302a6 0x5c20a9c0170002 0xac4271813508ea 0x5c28880f908ee) (w 0x20c0a941358002 0x1dec1ca8665117e 0x1fcc11182e48107 0xbb4381864303de))) (q (q (w 0x1e4c488829f0852 0xe54314879507e2 0x5c637088a70e1a 0x11dc3bd82810106) (w 0x20e00b85c50bb6 0x54c04186ab120d 0xae2000c0170002 0x425d83950cca)) (q (w 0xa040b8877b0502 0x5c2e285db0ef6 0xfc2000c13508ee 0x290a041c7991bfa) (w 0x297c55a41358dfa 0x230405782e7065a 0x101408383b8815f 0x11dc00084c082a7))))))))) (q (q (q (q (q (q (q (q (w 0x2ad456282e68003 0x246a0b8c51106c2 0x1da20c9c4e308aa 0x5641de41db8002) (w 0x43c0ac89b083df 0x1164292850f0012 0xd52087c1590722 0x664087878f037a)) (q (w 0x143c203887103de 0x1e440ed80170536 0x12b43828a8e837b 0x6dc20c80fd090e) (w 0x7be3a686e1114e 0x65c3ff811507fd 0xca4037803913de 0x2914009845d13fe))) (q (q (w 0x7bc1e6878f08b2 0x3bc00680770eaa 0x68c3a6874702f2 0x1dec3ca87911222) (w 0x34a42ed829b0b8a 0x5c21e86b303b6 0x24f45f34013837a 0x1b84453843d0d66)) (q (w 0xe620c84070dbe 0x4e0de80130981 0x1e543cd8911127d 0x51a0dec797022b) (w 0x76c0e1801703c6 0x82c02b41e38026 0x25c02b41ef8816 0x76c28781ef00af)))) (q (q (q (w 0x1ffa009c01303df 0xe6c6eb84b508c6 0x102c1018d6103fe 0x70c2718b470af2) (w 0x78c00984c083ef 0x71c49782208027 0x143c5bd813b0012 0x1da400281e38726)) (q (w 0xe20ffc0010026 0x71c26e835506da 0x143c0028b7b0f26 0x7fc01cc7950976) (w 0x400987690ef6 0x143c23f813a83ff 0x2dec0138c8c8407 0x1da4101800502e6))) (q (q (w 0x4e00981ff0002 0x43c1aa837d120d 0x76c009829b04ca 0x95c3a94027802e) (w 0x60c31c84550efe 0x5c01380770332 0x9e009851d0026 0x241c192845506a5)) (q (w 0x3c40098ae105b2 0x11543bf410f804e 0x18e40c187530316 0x1dc00987470812) (w 0x17640ed8017021e 0x9e013801310da 0x43e1d7834d06a5 0x4e009851d004d))))) (q (q (q (q (w 0x138c017402783de 0xbe013801303b6 0x9c078805703ed 0x4e009802f03b6) (w 0x1dfa013c36d0ea1 0xf3c263843f1496 0x122c013402f8f1e 0xbc18f81590f16)) (q (w 0x122c522878f0832 0xe240ac87810f16 0x1742013c013002e 0x14ec1a88c0b11fa) (w 0x143c52283550a82 0x1e3a017c1470712 0x1dc1c48a450136 0x4c0ed8017005e))) (q (q (w 0xe244838791004e 0x25a2013c013002e 0x14541d58a6713fe 0x9c3c087e3079e) (w 0x76c00b832f0536 0xd44560402f8026 0xd54087805b0cae 0x2202bc01301e2)) (q (w 0xb9c0d1837f1ba2 0x291422783e9026a 0x15e078801300ae 0x15c03b8747005d) (w 0x76c01380170536 0xc34126804c805f 0xfcc22a80570746 0x9c078832f005e)))) (q (q (q (w 0x76c00b829b0026 0x9e01381470bb2 0x68c27186fd1bbd 0x12e414d802f96b6) (w 0x9c0e18013002e 0xfcc267402783b6 0x141e381e2809b 0x1dec289803880af)) (q (w 0x1da400b801300ae 0xba013c001004e 0xa6c01381c30972 0x43b48013002e) (w 0x161c0a78c148027 0x1e3a013c173108e 0x341008a4503d6 0x1e442ee874709d2))) (q (q (w 0x14ac00b83ad05c6 0x28c006c77b09c2 0xbc1008906805f 0x1d5201cc4e1002e) (w 0x21c4374872d02fe 0x101c389862900f6 0x1e6c33183950e8e 0xe43bd8013002e)) (q (w 0x6740ed4039805e 0x16e01c802f00af 0x2db43ff83310655 0x4142ac84630062) (w 0x14287839d0012 0xc609d8b7b191a 0xfac02e8a63041d 0x4c52584a91bda)))))) (q (q (q (q (q (w 0x13f425d409b802e 0x2dec04d80f18f36 0x4ac02d813b191a 0xa2a02dc01700b6) (w 0x154c1428311010a 0x8440bc874706f2 0x1ebc3f987ef0fda 0xc8c3c8891105c6)) (q (w 0x1dec3cb87930f2a 0x13a42ed801300b6 0x32c412f819a8137 0x4d65a688b90482) (w 0x1ada04dc0a30135 0x17409840a382d2 0x4d2098c7ff05b2 0x84432a855301fa))) (q (q (w 0xe543f9878f0bba 0x1e4c22a82e306f2 0x1dec00b809b0cb6 0x4c02d83230f2a) (w 0x15e3cb809b00ae 0x20432081a9048d 0x9f418881350cee 0xb8c3f687ef050a)) (q (w 0x154c2ed83950caa 0x1e4c00981f30fe6 0x1e540ed802b0296 0x15c3cb805b0ef6) (w 0x4e405380c88137 0x27fc1f5806d00ba 0x5c04d8a471496 0x76c01581730026)))) (q (q (q (w 0x1e543bd8b7b0276 0x3c402b805b09c6 0x76c01584a300ae 0xb9a02bc057002e) (w 0xdb40b683cf00ee 0x1e4432d82e30fc6 0x10f431387950646 0x2aca006c00d0026)) (q (w 0x340c2fe405b86ce 0x68c2b4822f1ad6 0x240c02d84e312fe 0x17bc2888a4f065e) (w 0x96c615872c80b7 0xc8c45c872500f6 0xe5432a80130f2a 0x1dec2718b5b034a))) (q (q (w 0x3401780170a22 0x2ad4173400d80ae 0x1760558272805f 0xdb40b680770781) (w 0x1e54191865b05c6 0x3421e86270026 0xeca01cc03900ae 0x138c53b83c100ba)) (q (w 0xd8402d8ab51286 0xe42888e01088a 0xfcc00b801303b6 0xbba006c057001a) (w 0x1c8c2a6836d1816 0x1e540f980398fe6 0xfdc00287930062 0x30bc0b0403196f6))))) (q (q (q (q (w 0x292c0d182ad00da 0x8bc2358cd71206 0xfdc6bb80310a22 0x4ec6468b7b0ef6) (w 0x5c02b801303b6 0x34095800d02e6 0xcb416c400d802e 0x1e44006853c8027)) (q (w 0xc422a80168063 0x12141b8874280af 0xc4171811d125a 0x15c1ca88010f1e) (w 0xb12018c00d1146 0x82c4e48d1d0a8e 0x56425d87930b12 0x331c4978bc480af))) (q (q (w 0x1e340ac80570012 0x1244006843d0d4e 0x4ec0008769002e 0x3bc35840578062) (w 0x1e5437f81a50592 0x1e4c3c6833500ae 0xc43b4800d0976 0x151c1ec40578002)) (q (w 0x343c680010ed2 0x12ec3c9843d0d4e 0x25946d7853680b7 0x1da40b98109005a) (w 0x10b42ac402d8002 0xb402d8cc7020a 0x43b4813b191a 0x220a016c0570062)))) (q (q (q (w 0x5c01680578762 0x11a42c3402d8062 0xc402dc01716f6 0x2424084e280bb) (w 0x2e7411c8269020a 0x70c65985790922 0x1740168005001a 0x401887690276)) (q (w 0x23dc02882748137 0x306c072815702c2 0x5cc16282930342 0x17c00080310ed2) (w 0x3454a878c80a3 0x2402880ef0ef6 0x125c21e8627191a 0xb400087690276))) (q (q (w 0x146018809b00ba 0x8c41cf83210165 0x354195806b150a 0x118c162846b0346) (w 0x41406e892f013e 0x340ac8051000e 0x125c04d8c8d02e6 0x4ec02e802d0c7e)) (q (w 0x5c00080310ed2 0x17c0c887ec80a3 0x331c072800904f2 0x6945b58bf10586) (w 0x1443ca81f31ada 0x1740168173092e 0x1da409d877b191a 0x17fc424809b0002))))))) (q (q (q (q (q (q (w 0x17402b8031001a 0x242016c031002e 0x6e2018c0b90382 0x1e343c8879308ba) (w 0x15ec1644051801a 0x5c234805080af 0x343c6864900a3 0x24600b845500bb)) (q (w 0x37043aa83b10e59 0x2443c780f702ea 0x17400b83951002 0x1443a1878d0ef6) (w 0x3403a4051801a 0x68a02ec43d0c4e 0x70c14d84e30942 0x43b4840d0972))) (q (q (w 0x1e3203ac02d0a22 0x484396800d006e 0x1440068791005a 0x2463c88d43002e) (w 0x1e3a04dc01708aa 0x11a403a809b00ba 0x14600b80510122 0x5640d687890f29)) (q (w 0x43b48173025e 0x1e3419a80f1191a 0x54c3c984bb001a 0xb402883c502e6) (w 0x96c51984ea8003 0x1e540fe84dd17b6 0x3c202ec77b005a 0x2dd41e7805d044a)))) (q (q (q (w 0x1a642708793066a 0x1b4420386df087a 0x12ec1ca86550bfe 0xb4028878d0112) (w 0x9b2000c00d0002 0xf1400083b30762 0x12ec0b98017005a 0x1b40b0400180a2)) (q (w 0x25e45258c2f01ca 0x4ec646846b0d7e 0x484288805102e6 0x5c0168001001a) (w 0x3448d84e3149a 0x5c2888051000a 0x14402d802d0002 0x1e8c01b87368003))) (q (q (w 0x5e16e8000801b 0x1f243e08ca30f99 0xde1448000805b 0x2028c28d0001) (w 0xc4c000405b862a 0x1d62eb800080bb 0x2048c2090001 0x504000409b85f2)) (q (w 0x29e17d8000813f 0x2055c13f0001 0xc0c00040b385fe 0x35618280008193) (w 0x2078c3010001 0xc6c00040fd8baa 0x47618380008213 0x7ea090c2fd0001))))) (q (q (q (q (w 0xbcc000412b802e 0x2b60568000826b 0x209cc2070001 0xa3c000413f85ee) (w 0x52e17880008283 0x20a7c3170001 0xf2c00041619136 0x5e6185800082eb)) (q (w 0x20bfca550001 0x2c8c0004191867e 0x67651b80008333 0x7e20d4c3db0001) (w 0xf8400041ad802e 0x7061f180008373 0x20edcbb50001 0xf9c00041e39716))) (q (q (w 0x1c6038800083d7 0x20f7cbd10001 0x2bec00041f394ba 0x7e6628800083ef) (w 0x20fdcc670001 0x320c00041fd98fa 0x80e639800083ff 0x2103cd8f0001)) (q (w 0x2cdc00042099096 0x83e65f80008417 0x2108cd270001 0x108c0004221883a) (w 0x89622880008447 0x2118ca570001 0x117c000423988b6 0x99630680008483)))) (q (q (q (w 0x2136c69b0001 0x119c00042739a96 0x33e067800084eb 0x20c2c1850001) (w 0x15940004035806a 0x186030800084fb 0x2129c2530001 0x10c40004281944e)) (q (w 0x3b60768000850b 0xa1a144c49b0001 0xe9c0004287802e 0x7e00f80008517) (w 0x2146caf90001 0x84000428f894a 0xa4e1c280008043 0x214dc4af0001))) (q (q (w 0x1944000429f95a2 0x5160a280008573 0x2012c0250001 0x1c7c00042c38966) (w 0xb7600b87828593 0x2171c8350001 0x14c00040238046 0x6493800080a7)) (q (w 0x68a00bc0170085 0x24142c1404387a6 0x198c37985530432 0x2fc1c585a485cb) (w 0x6b205ec0fb017a 0x1dc0da40bf85ca 0x20040818aa3057a 0x26408841b58cca)))))) (q (q (q (q (q (w 0x1a4c1ca411189a2 0xbbe3f0806085cb 0x167a178cd1d00c1 0xbce1c5877915e2) (w 0x1de217bc1810345 0x146217cc7711946 0x1e4a17dc5ff11aa 0x1c2c3cb879b0732)) (q (w 0x5e417ec6630f32 0xc060e382e685ff 0x55215fcc01057d 0x51a0aac1e90122) (w 0x23140f540a7814e 0x8340c1430380ea 0x135c3c7420d80ee 0x1dc12a83ae860b))) (q (q (w 0xe5440081031546 0xc0c0d481ea84ab 0xc1e22e874e8353 0xe5440088250e02) (w 0x2d5c23c85f08617 0x1f1c26e80550f5e 0xaf2186c6630d7a 0xdb40d9893710f2)) (q (w 0xf3c1ef82e70116 0xf540f4830d0d9e 0x5a41d7832d0692 0xa241d6830b00ee) (w 0x198c35e83950cca 0x138414585ff0da2 0x1ca2045c1370266 0x33341b683cf0602)))) (q (q (q (w 0xe2c3bc893f0d9e 0x1af414e808b0ee6 0xa2c2ff88d50cc6 0x1b5c0e9408b89c2) (w 0x1f2a099cce50436 0xc1a045c08b0e02 0x5ac380877901ea 0x22e1ca88010116)) (q (w 0x22c3c78255069d 0xbfc270828b0512 0x7c107408b82f2 0x16ac16e401f987e) (w 0x2fa426e8045043e 0x1f2c3e187c70f52 0xe5440084e10516 0x17fc46a843d0d32))) (q (q (w 0x198c15f86bd0be6 0x292a045c1790116 0x13643c6416b866e 0x1e4c09d8b7b02d6) (w 0x5ae045876905fe 0x71c1d7832d0d51 0x2dec26c878d0512 0x12ec3b4816b0f26)) (q (w 0x6a2045c7910116 0x2e6a0b5c07509c2 0x350a010c021089a 0x2dec0d4c79102f2) (w 0x6b2045c08b012a 0x18cc10f85ab043a 0x24441b9804b086e 0x1da43c687930f2a))))) (q (q (q (q (w 0x17fc46a83951002 0xb72025c1910116 0x18cc10f84f3083e 0x1e6c3c689110f2a) (w 0x17fc46a83951002 0x12f43c640958ed2 0x12c25d87690f26 0x444163404b8116)) (q (w 0x7ac00182c68117 0x1dc06740038116 0x138414582070c72 0x11f420c87aa819f) (w 0x9d43dd876318f2 0x32343ad8309019e 0xa7c004820f0166 0x12c08883830446))) (q (q (w 0x2ce270809100ea 0x7ac18188c70289 0x12c27080030166 0x22c3c8400380ea) (w 0x16ac05f408b8096 0x1e341b98437008a 0x10f434c83951002 0x2c3cb85ff11aa)) (q (w 0x1161b582670582 0x1e4c3c6899d0f31 0x1e5c02284bb0f2a 0x261a022c5ff0da2) (w 0x184434382d7082a 0x18cc4ae85ab0c3a 0x343c6837307a2 0x198c35e83951002)))) (q (q (q (w 0x2dec05c80310016 0x12c02287990062 0x1c3a005c08b0006 0x18cc16e80870672) (w 0x1e7c37584bb0b56 0x1ecc3da86971926 0x17fc40088d50016 0xe001808b072a)) (q (w 0xea005c1910f29 0x1bfc0c1832d00aa 0x18416281a501de 0x2840e3820903f2) (w 0x3334396400d85de 0x3433186bd0f36 0xd44617400d82f2 0x7e409c81e70242))) (q (q (w 0x71c10481a3021e 0x1e5a018c50f05de 0x1e4c0058191001a 0xee0e38208801b) (w 0x116002803116f5 0x25c0c1829f1029 0x93c030408780ee 0x5e46e681b68117)) (q (w 0xc0c880450167 0x24c16c40bf8096 0xfa4522402f805e 0x21e28780868127) (w 0xa74017c4dd005d 0x17fc3688093010e 0x21e00681790322 0x69412682431b95)))))))) (q (q (q (q (q (q (w 0x3bc09482cb0242 0xe54400818302da 0x7a404b829f00ee 0x1f8c1e78039005e) (w 0x340bc850f0322 0xa7404385ff0da2 0x64402280bf02f2 0xe3c8804b0006)) (q (w 0x360bc87010f51 0xdcc26e83bb05b9 0xdcc2d5829d0073 0x200400686330166) (w 0x235421e8699072a 0xc0bc81910bfe 0x10641b986ae801b 0x1e543c9878d066a))) (q (q (w 0x18cc01c40458976 0x17fc313869911aa 0x324c3cf843d0b56 0x11400687b30f6a) (w 0x343a001c1910006 0x2dbc1458489089a 0x1d4048816b051a 0xf5c480400d89c2)) (q (w 0xcb40df404581fa 0xb42ff86d1076a 0x105a016c1e90f2a 0x1dc0b786390792) (w 0x189c3ca82f9005a 0x7a40018797087a 0xb6001800d02f2 0x164c5b480b113a1)))) (q (q (q (w 0x264127824b0382 0xb41f980f3071a 0x5e40568003001a 0x23540f48866805b) (w 0xc006802d0bfe 0x12e13c8082805b 0x10ac18480838242 0xc006802d01da)) (q (w 0x115c5a18cc0810f 0xfcc1af8ab5063e 0x5e40108181012a 0x340168799010e) (w 0x35243c7400d8006 0x32010c43d0c4e 0xa44e4402d814e 0xa614483d5075e))) (q (q (w 0x34094819105ca 0x3b40014087805a 0x21c0b582fa8127 0x89c61e40958126) (w 0x1f40c08417039a 0x1dc1fe89c91b6a 0x4a400185dd02da 0x21c04a843d0c4e)) (q (w 0x2452006c00d005a 0x1da2016c1e103ba 0x6c038407d92f6 0x189c03e40198032) (w 0x161a00dc78f087a 0x53c0d1812704d2 0x1c60b9805d02a2 0x1e5c3c98ca30f35))))) (q (q (q (q (w 0x13203ec1e90f2a 0x1f41f983b90496 0x340c8802702e6 0x95c2c3404d8006) (w 0xa40e3817700fb 0x644001800d009a 0x95c26a837a8053 0x13600281730152)) (q (w 0x21e0b981530789 0xa40c8817905f5 0x36001800d010e 0xa014c0770041) (w 0x28c00d409588aa 0x3422a878f0042 0xc00682f50006 0x2f9c1b986e4801b))) (q (q (w 0x2943cd40219326 0x2663ca878d0eaa 0x28e07e81090441 0xa3a052c3090855) (w 0x2a600681110422 0x93c0b780ef03e5 0xa3c054810f00ee 0x64421e86270272)) (q (w 0x294041800d0222 0x64400681110146 0x28e43680028107 0x18e403b8211021d) (w 0x6440888139051e 0x20e00680830eaa 0x29607e80a50241 0x28c07e80830096)))) (q (q (q (w 0x1154087404b8322 0x44400181390116 0x3bc1124083801a 0x444087807702de) (w 0xc22a843d0c4e 0x22e006804b0322 0x484045868102e9 0x1154018808305de)) (q (w 0x3402581910006 0x50468e82588063 0x12c0bc80830062 0xaa018c00d0322) (w 0xc0188513009a 0x3ca015c00d0322 0xc2258045049e 0x340888139053e))) (q (q (w 0x2da412585948063 0x44409c8031021e 0xc1f9838d001a 0x93411b82ca8063) (w 0x7e408e80fd01e6 0x106c1af85950dfa 0xfcc006838d0062 0x93403040318006)) (q (w 0x44408784650f6e 0xba2022c00d0006 0x25402280970686 0xac1f9803102f2) (w 0xae0c8800d0006 0x644015809305f5 0x18cc2d580388063 0x1e4c3ca878d06e6)))))) (q (q (q (q (q (w 0x235421e86990c4e 0x21c0c8802b0bfe 0x29c015c0030062 0xbac1e785848063) (w 0x4441f2825b0012 0x10ac1848203001a 0x198c37980930056 0xe6018800d0322)) (q (w 0x11609488150bb9 0x136006804b8056 0x235404980390a31 0x12a01cc1910bfe) (w 0xc0068039010e 0x50424483e48097 0xc401c804b006e 0xca018c02b001a))) (q (q (w 0xc02680050a26 0xc401581290322 0xe407682f08073 0xc600680310006) (w 0x21c0a3809b0089 0x34001802b0062 0xed412785008007 0x138c4dd8229065a)) (q (w 0x1e52006c0030482 0x5e4215402b9842 0x1e6a018c2410612 0xe63ca878d0a6a) (w 0x1e5c01880f101fa 0x36120800d03d2 0x90400680a50239 0x3409f8146801b)))) (q (q (q (w 0x11609385868063 0x26ec3c781030d21 0x288c0d2876909c6 0x3413c8003091a) (w 0x12e0c884e30062 0x3f4142828d0345 0xadc22b8b42809b 0x199413c84d30ed2)) (q (w 0xc51181a5072a 0x183c3c8408389c6 0x1e3c37387688117 0x13451181a50106) (w 0x138c00682790006 0x12c1ca86650062 0x9a443b40838322 0x6ec1ee82911392))) (q (q (w 0xc0258083033e 0x1092025c031001a 0xa3418481a3004a 0x13403a87990472) (w 0x199437d8a228107 0xc04184e3072a 0x12ec018800d04f2 0x112041c04b0ed2)) (q (w 0xa4413480cb01a2 0x20c0cf83dd005a 0x34001804b02e6 0x1af4290400d8062) (w 0x18c43cd87550f22 0x93c1da402d9546 0xc60488347168e 0x2446b084f50769))))) (q (q (w 0x1141278c1c808b 0x2b40488b9b0b26 0x133c0918470808b 0xe1c19485bd08da) (w 0x9240fb858d05ce 0xda401880450496 0x7fc0a380b1026a 0x2b413581a30272)) (w 0xc006809109c6 0x68c1a5828f00a2 0x2b4006800304d6 0x22c09109c6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6936696433977102327948),(1,1884206),(2,1761313),(5,106),(6,1117024661198290990),(7,450593),(9,114363101986887),(11,3911173644627768205335),(12,129201811284014),(13,117659958247450),(14,1013423728900579470),(15,1058431134717788206),(16,104581381609606653776879642),(17,6678442016945235763340),(18,129204831494301),(19,139103322103841),(20,117659959156768),(21,13356577745122257289258),(22,76170591479676034202468366),(23,7261726632733512488302100442079335),(24,8523413693780991500334),(25,128657223434266),(26,1135044007577411756),(27,12282405043),(28,1135035762783166506),(29,113811064496174),(30,5111763977948954719372634825564206),(33,810742502336348206),(34,9150517405749838299182),(35,132506250870808),(36,37480648475195075696345126),(38,1139510772692746394),(40,12148170899),(41,139104597278901),(42,58830784421895),(43,100616454275086),(44,58830448975883),(45,16980091061),(46,12685058205),(48,16711606438),(49,139103321661585),(50,3691755112379019515733880816926752),(52,563008783803605009),(56,467994835610367470812390604833),(58,2056427),(60,15033409629),(62,1013423726149107745),(63,131953543487632),(67,132506251018273),(69,123152886259744),(70,1360118426701742121),(72,15771983918),(75,113809051181102),(76,1135035762783518746),(79,10537361547),(83,1400987),(85,10537361555),(86,11611234350),(87,7261726632733512506316498951528486),(88,16846266539),(90,1080943080708104206),(91,66498779098929819039178891),(92,1035928528602734689),(94,13651644583313924087827),(97,28110587807869520008265734),(100,137451571331226),(105,7933054828629254611086),(106,1126003272882405530),(107,1085460978416574510),(116,66498779238556251163148428),(118,2072801),(121,623996742093032377857737351310),(124,139104395567159),(126,2072827),(131,132503030603822),(132,16980091037),(133,118211594469526),(134,1121523314097201198),(138,13356577745130109149258),(139,117659959230615),(140,14020088512500718198876),(141,1085491219147202593),(142,137450900242586),(143,8633895950353567440950),(144,103366039781530),(146,9150666051479267237934),(149,1342130966025822218),(151,139103255109665),(152,8523350638984000815243),(153,59485386977857125768589656700469043210),(154,16845873323),(156,11476754478),(157,15033630753),(158,139103322218529),(161,111230030490288337657126959),(162,129202952192046),(163,250),(164,13208413754460539248678),(165,16845873331),(167,12684992669),(170,76171182081796596296319022),(172,2072811),(176,12282175635),(177,1139543212648317134),(179,188022327091215),(184,5111783787106199814665387959042215),(186,113811265773614),(187,10470162465),(188,253),(189,563016481458970653),(190,6510272537),(191,139104932823221),(192,132503030800430),(193,2147663886),(194,1008927272743297057),(195,1117019166459158711),(199,1013423727491358865),(200,235),(201,9187564044875917435086),(202,68726658097231),(204,137451571331219),(205,222104838832168),(206,9298240006267967471818),(211,206716575621224),(212,1835040),(213,13208413748962376736809),(218,1072109273029487190215083016224),(220,1126003272748187694),(222,13356577748428913426506),(225,127005875298350),(226,127004801294382),(227,113809185431598),(228,13208350699117684908079),(229,8486439136439615938607),(232,614091105789585084339478462614),(237,6936795525814429106327),(241,6936795525814429106322),(242,927827294809759776),(247,139104932954293),(248,1008862397463117856),(251,138004280434854),(252,100617327837352),(253,139104597409980),(254,127005875339414),(255,139100369076378),(256,1139539913509298381),(258,68727597711447),(261,1085496714423672977),(262,100065155407904),(263,10537361542),(264,14429905043),(265,1053936882281431087),(266,463901001410535466),(269,2878016373708214689802),(275,132506251927705),(276,1753158),(279,1121528813870252205),(280,1126003273150922922),(282,1135044011470151729),(283,15436669079),(284,129205233991726),(288,129204562903086),(292,97318256042030),(293,97318255845422),(296,1753287),(297,8892154900677513232430),(299,123708950945945),(300,932338592495321134),(304,508963386433069073),(305,4132304886632550826000),(306,1130540411842781353),(310,139104060088490),(312,414376247842545686),(313,12684951709),(318,139103993348269),(319,13356005721448725143631),(320,1125999973810520210),(322,139100436144298),(323,1992482575180009390086),(325,1135039063265132590),(326,137451101569178),(327,94018043166766),(329,8671010126431492587566),(333,1062944630352519214),(335,100617327558790),(336,32340795046248860879224838),(337,6752283042482849136774),(341,264935792871278699685022531606),(346,297139463225581012236298698758),(348,2056419),(351,76171182000718603897716768),(353,1058459173472329774),(355,1117019163707097185),(356,139100503122067),(360,66497856833785376934101137),(362,1121523315238363278),(364,114363102445710),(367,123709823778976),(368,113812742193227),(369,139100167577754),(371,114363102478478),(373,114363102093451),(374,1612345298024603689),(377,916151800548456154392152391734),(378,16711950369),(379,1085466478122467374),(382,138555110064358),(383,16644964582),(386,14361903130),(391,43433863675930),(396,123709823721632),(398,1085491220020101280),(403,1121528813870309552),(409,1053956675907190982),(416,1630295),(421,1040455772629164078),(429,1040445877024596103),(434,1058459725644046478),(436,1085497268072366281),(439,72543814313632103021019278),(442,75566534731581140380541067),(443,74961702814824861019668632),(448,8264934056631018258465),(453,1053968768856514614),(454,74962293200719307437891782),(455,932356186828791854),(458,432),(464,1085496716705276043),(471,1053956125546889354),(472,136904298438801),(479,75264524642109966758838415),(481,116562125701262),(482,16174415905),(486,103915459821614),(498,792727003308638254),(504,128658296438834),(508,4888645093211510583189242364878991),(509,9224457533572756381742),(512,8855477611153751400601),(513,47834259308566),(515,416),(520,74962256293718160435380270),(521,138555110105293),(523,10200997911),(530,138548935073852),(531,1035925232282550319),(533,1135043461647253564),(534,126455045496879),(535,623997044324487282064853745711),(537,1121523315976249390),(538,1558433493733269537),(541,6174687306),(542,428),(544,1040455773166034990),(547,8633846428353745231919),(548,9187523502031762809013),(560,72846304045475188767637681),(567,1085494515199189038),(569,1040445324785672238),(573,127005875388462),(580,132503232192558),(582,1040455770146414638),(583,69823804979453883109933103),(586,1837537373954220104),(588,623996741465608851477984886816),(590,61057026490673648194641966),(591,123709890822301),(592,1085496714423746606),(593,1121520016166199329),(597,623997044324487282064853655598),(603,113809922834465),(605,704545),(607,188033200300054),(609,7785431122),(610,193520556802080),(613,47832447057946),(614,13208922725544895512623),(616,117661637206151),(621,124802959351895),(623,1139543212648317135),(628,16913268768),(632,118211393020039),(639,932341891298631726),(645,1693419988130259017),(647,13893034119),(649,1121520016165290017),(653,8265073670418691309601),(668,8634085146068742012954),(679,1666430274995052571),(693,8892371075658583056529),(703,1657386792527921232),(715,1753143),(725,4966318099),(740,1693419988130267192),(750,2147696662),(751,856740954015589664296890794010),(755,1711436585663037500),(759,1121528813870309583),(764,76473782548150619974631605),(767,424),(772,58830852251686),(773,544997684231667760),(781,222652312666118),(782,224851335921670),(787,3514655),(793,157235464634379),(795,116010692018355),(796,2147721230),(802,30830781564451929509257226),(804,15033630799),(809,1080992018774810792),(810,3547439),(811,1085462629361762350),(815,3449143),(817,413),(818,3547447),(824,12684591131),(825,13208332681418425950255),(830,30790016974870),(840,30239925518358),(842,76473782584190414391574709),(843,1053968771675086944),(844,3514703),(846,136904701305001),(849,123155772080155),(851,3514711),(852,5839044663),(857,3514715),(863,138555177107636),(864,5838970933),(872,3481959),(873,16711868440),(879,3416427),(880,420),(883,1396163716932059174),(888,58829241442318),(890,57181517660198),(891,72846414748457629229113520),(892,3416435),(894,132503030833198),(895,58830784872486),(902,3449191),(907,68727597662268),(912,623996742093032377856596476104),(914,26391433527334),(915,128658296061990),(919,463901001410535438),(927,117659959230487),(928,1013430876330262673),(939,463901001343385614),(940,123709487816849),(944,113252852039702),(945,138553498763357),(950,6174687258),(958,1396146123604934675),(978,1035941176207073322),(983,58830449360938),(999,1630429522770616362),(1000,1745010702),(1007,1693419988130340967),(1011,9150666051479267770566),(1013,8389599288),(1017,59380809392170),(1018,66497856869814173953056908),(1024,3547423),(1042,1288082823433101326),(1051,3514721),(1056,16175046832),(1057,544750442739634438176733528204),(1059,1139534414675706009),(1060,3481903),(1076,43433863675926),(1078,16779059407),(1082,9298167905233891016730),(1089,136904298430497),(1090,16711385121),(1107,3449203),(1113,1918659564040838266886),(1114,32340684347767820887670790),(1117,1666400589724663858),(1127,1139543212648267957),(1130,3481963),(1137,64987511238522682488291475),(1140,1135043459364593742),(1143,13577366650333239574576),(1146,14832722120),(1149,9150670557827942711496),(1159,15704318051),(1160,15705358435),(1161,1085491219147604166),(1162,96768433111086),(1164,1130521717258764434),(1165,9187564043226314358990),(1170,13826056343),(1173,190229135417370),(1179,68725986967626),(1190,1040449725517127830),(1197,1085494518957400233),(1209,1288077325875019805),(1213,1288077325875019802),(1214,13208413754460270772294),(1245,9150666051479267893455),(1252,93469629595694),(1258,188022327492633),(1265,75264524642109967228846280),(1266,190223900885021),(1277,9298244509318174343337),(1310,14905478146905801613352),(1314,16711868620),(1315,1121523315976560841),(1316,1044962122311319758),(1328,127008760782983),(1339,1040455771018895529),(1341,1044962122311327951),(1343,131951059410991),(1361,1288077325875019790),(1362,1139548159443640499),(1372,1040449725315334290),(1373,1040449725315375251),(1391,1121528813870399686),(1400,1116992771535577142),(1402,27179311110),(1412,1753299),(1433,134702389682322),(1434,7896008188953822920851),(1436,98416425255046),(1441,136351656902713),(1443,1040455773166624934),(1446,31131758528153741401669642),(1453,1121528813870399654),(1459,128657693171850),(1462,126458200121478),(1469,15033565217),(1476,13824811023),(1485,9298244509318241452204),(1486,8523413693231168536710),(1510,16711360598),(1523,190221350682650),(1524,1135035757279961163),(1526,1121528812594897041),(1537,927841582420713487),(1540,123159665287320),(1546,10470228001),(1559,136904768463029),(1570,130304208887976),(1606,15033663521),(1617,563012083009773610),(1618,1504245711217672239),(1620,1396163716999208998),(1623,5111721881337825933207185560600721),(1624,222654258888719),(1625,127005875372078),(1629,1666390692912095282),(1630,76171551088751611135475757),(1641,30830781564451929039388678),(1643,136905574195431),(1650,213858702778378),(1659,891425031574052344718489354278),(1662,767614100285683728870908674075),(1679,12766281923774676959310),(1685,936862535235256395),(1691,1010267275345448851108805279782),(1698,1666400589724704818),(1706,100954161428872561093558286),(1712,96768164479022),(1715,932356183070220359),(1723,1121528812259319953),(1744,138553498763296),(1754,96768432914478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1daa025c18113f5 0x1ca041c779023e 0x127c3fa82af0826 0x238a039c0e10eb2) (w 0xdcc3248937081e 0x1e543cd87910f1a 0x68c09c80e100e6 0x2b402281790096)) (q (w 0x340588369026a 0xc220828f028e 0x262039c09109c6 0x1cc049c755025a) (w 0x1ce048804502f2 0x1e5404ac1950f19 0x28e3c7809b8f36 0x114048817900e6))) (q (q (w 0xa3c22080a280e7 0x138c02581a300a2 0x1cc0568003001a 0x116048804502f2) (w 0x323424c802d0f1d 0x15841fc84f70216 0x122401284a107f6 0x36406883090346)) (q (w 0x8e4146828100ee 0x13403a81450482 0x114001800d08de 0xc241398424805b) (w 0x12e001846f0f32 0x1d5420c849304e1 0x1ce3b481030f36 0x11bc026804b0241)))) (q (q (q (w 0x12e0228003001a 0x5d41f98b3903a1 0xc22084610dee 0x27442082d0814b) (w 0x122400380cb0cae 0xc23782910346 0x1e340348790813b 0x35c3ca879b0e5a)) (q (w 0x2d0c20b867c80d3 0x2403482270ed2 0x11bc026809d00a2 0x294220814b04f2) (w 0x12c0018045028e 0x24c006802d09c6 0x138c237804d014a 0x34022802d0096))) (q (q (w 0xa432b40698006 0x276001846f0346 0x197437c8d450f35 0x6943b48103057a) (w 0x9e404e805104b2 0x1e3c04d87990f1e 0x11bc026804b00d2 0xb40228003001a)) (q (w 0x1e6c01e80948097 0x21c3ca8c8d16f6 0xb402581730976 0xc022846f009a) (w 0xb6053800d801a 0x2ac04f84730011 0x1dcc0bd8778807b 0x5e43aa84cb0eea))))) (q (q (q (q (w 0x1e644dd878f007a 0xb400681290006 0x26201ec19109c6 0x177c3c78441041e) (w 0x138c00681290006 0xf421e86b30c4e 0x68a01ec1790322 0x11607e81b900b6)) (q (w 0x6642c582eb0011 0x11417b805b04da 0x11cc23780fd050a 0x1cc3c740458006) (w 0xf941078abb0097 0xf4022800308e6 0x12a026c00d005a 0x1140268461041e))) (q (q (w 0xb401e800d08e6 0xf60c884e30006 0x27c00484410065 0xf40bc80990156) (w 0x4a4001819109c6 0x63c27f4033801a 0x83c6468c1502ee 0xb4006800308e6)) (q (w 0x1c4118403d8066 0xa4c00f801900fe 0x2ac04f820f07ca 0x1e6200cc0750006) (w 0x18c145879b09b6 0x646468c1502ee 0xcc25d802d001a 0xc092820e8033)))) (q (q (q (w 0x860108d1e803f 0x1acc25d80050252 0x5e4271801f087a 0x3400c8033007a) (w 0x7e0438b7a8033 0x323408380ab07c9 0xcc00c8087003e 0x32ca006c02d001a)) (q (w 0x51a00cc41114ee 0x3400c801f8572 0x7e423d40198006 0x24405684e312b6) (w 0xb6001800d0032 0x70c016825308f5 0x36001800d0032 0xc409c8251075d))) (q (q (w 0x6604884e30006 0xabc06d85b90841 0x1cfc06f802d80a2 0x6403b818301de) (w 0x68c0a381350062 0xc04884e30866 0xaba00cc00d015a 0x14408585cf019a)) (q (w 0x1a9c25f8c088063 0x37c21e832b0e7e 0x145c018802d01c6 0x138c21981a309f2) (w 0x51c09a80ad0122 0x36a016c003001a 0x17441568a490886 0x68c028802d09ea)))))) (q (q (q (q (q (w 0x3404884e30866 0x13e2016c0ad0006 0xc04884e30b9e 0x31c1578925001a) (w 0x51c09a8051005a 0xc27184330346 0x24400c800d015a 0x20946aa8744805b)) (q (w 0x5543138699057e 0x11743298091087a 0x35845ce832d00ee 0x6401684fb0a02) (w 0x68c147805103fe 0x3404884e30866 0x140200cc0ad0006 0x244271824904a2))) (q (q (w 0x64125800d05aa 0xe43cb40198006 0xa3c02881ff0032 0x138c21981a303d2) (w 0x2b4001800d0122 0xcb435480828033 0xd2c22085010f1e 0x138c0018179038a)) (q (w 0x16e4157402d8122 0x2dec070805d195e 0x340bc8513191a 0xe4018c17300a2) (w 0xb414780190f2e 0x10cc0d181e902f2 0xc006809109c6 0x44a00cc0a7015a)))) (q (q (q (w 0x22016cab90802 0x78c0d183cd012e 0x6414082b9091a 0x23d407440338006) (w 0x13d41c783c3009e 0x9cc0908b330ba2 0xa0415c8a47091a 0x2402580971392)) (q (w 0xa0415c802d0066 0x64001800d02f2 0x76c31b894c8067 0x4340d1814f0242) (w 0x6d43b44039868e 0x1943b7403d872a 0x40c3ba87730ef2 0x2d9c1b780770306))) (q (q (w 0xf412d822d02be 0x48413c803b02f2 0x644271848d04e6 0x694348403d8f1e) (w 0x1cfc0af822d122a 0xf412b8769093e 0x9cc09082790196 0x138c2468a470346)) (q (w 0xc00680390322 0xe601980070032 0x340bc84551b41 0x1161a083ae807b) (w 0x112025c0291b69 0x64401e878f0052 0xa601980070072 0x8a4196820d0785))))) (q (q (q (q (w 0x2c2406d811708c6 0x174154803d0f1e 0xcc01480510242 0x68a014c019001a) (w 0x1d401282810586 0xce13981e2804b 0x57c1d2829b032d 0x291422a806f02ae)) (q (w 0xe60a7800d08ba 0x199401ec6e70105 0x1e3c5ce81a5072a 0x48413c80cb0072) (w 0x123401981a3029e 0xc0bc802509c6 0x14e2012c0290032 0x5e43b184c50d46))) (q (q (w 0x64421e8837004a 0x9600684550052 0x68c090822b0095 0x644271848d004a) (w 0xf2019c0190006 0x694019803984f2 0x94332878f173a 0x5e40c884e3072a)) (q (w 0x9da012c0290006 0x13d447a8915093a 0x44c033891902be 0x145c004845d148a) (w 0xce001800d0ba2 0x1e3c5ce81a50079 0xa9c1ca86650066 0x48413c8051054a)))) (q (q (q (w 0x67c001817900ba 0xa3403a82b90342 0xce0148019004a 0xa3403a81790125) (w 0x6401480250066 0x6c55d802c804b 0x4a4001819109c6 0x83c049401b804a)) (q (w 0x9400d81790322 0x272400f8a608037 0x71c021401f838a 0x144c5bd40258076) (w 0x482012c00d004a 0x19940d282730072 0x2e7404984bb072a 0x644271848d004a))) (q (q (w 0x7c00d800502f2 0x82014c0030032 0x9421e86b3041e 0x5e401481290322) (w 0x7c00d84bb000a 0x8a010c0030032 0x2409d8b7b00be 0x5cc0188513096e)) (q (w 0x12ec0bc809b001a 0x6400f801b0042 0x2212010c1910006 0x7c00d8021041e) (w 0x66001800d0032 0xd8c1df832713c5 0x68c11786fd0cae 0x5e427184ab04ca))))))) (q (q (q (q (q (q (w 0x6e0018191028e 0x1e3a00fc2a719ad 0x17bc0b883f310ea 0x1d8c0f285388043) (w 0x83c010819316f6 0x41c00f81210252 0x6c0d08c2f1736 0x7dc255832d038a)) (q (w 0x6440a384e315be 0x340bc80190a22 0x70c03040198006 0xe001800d0032) (w 0x360b981571919 0x5b2007c00f0ed1 0xf3c16c4017802e 0x1dc277857f065a))) (q (q (w 0x1da43ab8505035e 0x198c37987930f32 0x15343cb85ff0da2 0x5e00b81828033) (w 0xaf437a85990fbd 0x1e6408181af0a0a 0x197c331870b0f26 0x12ec00dc0030dc2)) (q (w 0xb6a00fc7970ed2 0x19a413d879102fa 0x2bd415e81cf0762 0x40c65481a30eaa) (w 0x1e3c13e897312f6 0x2e240428365148a 0x1384295801700ee 0x10f431382ff0b8a)))) (q (q (q (w 0x1e4c0d786e10cbe 0x1d0a010c0030ed2 0x3d40818023979a 0x1c9c28480490556) (w 0x1cb40108795099a 0x1e4c3b48261035e 0x17fc36885db05fe 0xc12010c7970006)) (q (w 0xadc67e82cd0da6 0x97c12e819b04f6 0x197c2ff88490e4a 0x4aa012c1af0dc2) (w 0x193c01281e9197a 0x6741b685ab1962 0x1dc5c4808106ca 0x1e4c13080170e5a))) (q (q (w 0x189c03a852b09c2 0xa63b48025887a 0x7d4155827f0435 0x328c37f85070a12) (w 0x1e6c3ca84cd035e 0xb62ff86d10f26 0xa420386df0ed2 0xbfc00180210f2e)) (q (w 0x7a40b387568043 0x40c15e827901aa 0x197c21e86a70976 0x1e4c0d780fd0dc2) (w 0x1da417a8c8d0212 0x2346588a3c8053 0x17fc42487570e4a 0x7a408e4031835e))))) (q (q (q (q (w 0x9e4141827b0062 0x1e4c0d78ca9057a 0x40c03a86e10cbe 0x1e5c00187690976) (w 0xaf419d82a08063 0x6bc65186ff0a12 0x1e4c3cd8795099a 0x12ec00180338206)) (q (w 0x197c2ff86d10ed2 0xc01480310dc2 0x8617f80210f2e 0x22d413d85ad07e1) (w 0x12415580bd01fe 0x13340d7850d0dfe 0x1e4c3cc87690f2a 0x1b8445385ff0da2))) (q (q (w 0xc2ed81590053 0xee26f81628073 0x7d467b8ce50dad 0x68c02481cf0556) (w 0x24440d780f90ce6 0x15dc3c987690f2a 0xec2ff86d10bb6 0x138400180390b8a)) (q (w 0x189c00b40398042 0xb3c15b4017887a 0x6ac0cd403b84f6 0x7d40f684dd0c36) (w 0x1d5c00b80bd01fe 0x229c2ff86d10306 0x1b8432f81af0076 0x7d430e8d36807b)))) (q (q (q (w 0x1d5c05e80ff03ae 0x1b8445381830e5e 0x17fc36881af09da 0x11615987ea8087) (w 0x22d416981d70b91 0x11401d8245048e 0x4e1fb80128077 0x1ec5c4872d0e4e)) (q (w 0x6bc01e804580ee 0xf600187930f32 0x1542aa80411165 0x1063ab87f30f5e) (w 0x1c5c2f383970185 0x12e06282870532 0x12c0d880150dfd 0x189c0c1816d00b2))) (q (q (w 0x229c2d08713087a 0x198c385850b0dc2 0xa6424a87168097 0x3cc143861d0ede) (w 0x1dc04280811806 0x168428580c50096 0xe2c3bb8af10ee6 0xf43b882f30ef2)) (q (w 0x198c370870b114e 0xe401080030322 0x13e522878e809b 0x6bc15e80518206) (w 0x15600186e10cbe 0xd6419e81d91951 0x6bc33984ed19ee 0x13e201804e80bb)))))) (q (q (q (q (q (w 0x1ec3d08d770e69 0x137402140638112 0x4c0274043802e 0x17426e859d0e6e) (w 0x32c430e86d90d16 0xca402880550506 0x1b442e28577015e 0x6bc370865f0bfe)) (q (w 0x204044808500ee 0x102009c00300f6 0xa5c1768041916a 0x177415d82bd0182) (w 0x72437f83590266 0x4c3d187a909ba 0x10c04280890102 0x1b442e28577035e))) (q (q (w 0x4e370865f0bfe 0x11743a540438006 0x60c55180f50f1e 0x13e021843d0c4e) (w 0x31140f18007070d 0xb9c2c983290466 0x68c1fb826f17da 0x1ec03187a10e6a)) (q (w 0x10c02780770112 0x13401c81910006 0x75c15a40078042 0x1824122801506b2) (w 0xfdc01740158dfe 0x1e0038768805f 0x1d5c0ea821904c5 0x15dc1e280a10e5e)))) (q (q (q (w 0xaf413d80450073 0x1da408181af0576 0xc370865f0976 0x84021c1910f26) (w 0x640fd4007800e 0x1e9410080d30b76 0x16c0018a7f0476 0x7a4146401980ee)) (q (w 0x1d427080190e4a 0x14ac00b81af000e 0x6c3cb40178006 0x5e3c980170f1e) (w 0x1e4c02a827903fd 0x1c00b81ef0ac6 0xbf40128796802f 0x5e3b48003002e))) (q (q (w 0xa200cc3590435 0x176c07e805b0d2a 0x17fc46a802c8037 0x1eba00dc01b0f2e) (w 0x8fc19683cf1a56 0x1b440a4897d0c16 0x1da2010c0770bfe 0x1c00180170036)) (q (w 0x6e07d877c802f 0x1a2c36d890f00b9 0x6c04280890c3a 0xfc2e281af0aee) (w 0x1e54017872c804b 0x1ec016c0771712 0x5c009803c805f 0x4e00187930322))))) (q (q (q (q (w 0x85439780250051 0x1b8432f85ff0da2 0x21040bf40258bb6 0x176c012802904b6) (w 0x5c00387930026 0x4e3b480030322 0x594359892b0a95 0x854397843d03d2)) (q (w 0x12ec27080030f26 0x5e009876900ea 0x1e4c050802d0e5d 0xc2ff86d1078a) (w 0x5e0098769002e 0x1e6c01c80110081 0x75448887270f2a 0x1e4c0d78ca90036))) (q (q (w 0xc370865f0976 0x1c14a80170322 0x4ba008c0130ed2 0x6141094017827a) (w 0x17e406a82ad0632 0x5c4678aa500a6 0xc00880fd00b6 0x4c0b980070342)) (q (w 0x4401880128023 0x17fc3688032802f 0x1da425d86e10cbe 0x1e5c00180170026) (w 0x1a5400f401b8022 0x5c00d80fd00b6 0x1e00380130022 0x460e480190dfd)))) (q (q (q (w 0x1e52009c0490dfd 0x6bc2ff86d10022 0xc3c0b680810f26 0xe5440081290bba) (w 0x1da40c880070006 0x189c55180228023 0x2e240c180f5087a 0x111c0f140178006)) (q (w 0x56c0ae80e501ba 0x12140a687550312 0x50c21581190612 0x1e643ca87970e86) (w 0x1c4c379879b0252 0x5b40c180f50cc6 0x1e34001843d0c4e 0xc0bc80171712))) (q (q (w 0xd5c66940178322 0x2fa465283b70c66 0xc551869909ca 0x189c0c180ff01f6) (w 0x16a401d4019887a 0x1c2c33287990f2a 0x3ec1ca86550cc6 0xc217801901fe)) (q (w 0x1e9a00cc4e30306 0x1e8c3d488e90076 0x60c07d80ff0032 0x1c2c1ca86650caa) (w 0xc271842f0cc6 0x5e400880171712 0x123a00bc1910006 0x165c5a38a7b03be)))))))) (q (q (q (q (q (q (w 0x4400b819109c6 0x1e32008c7690006 0x28a00bc7970116 0x64400b80ed08aa) (w 0x6e07680168033 0x6340ae806b03f9 0xc24242814d0eaa 0x6c3cd842b0232)) (q (w 0x198c07781290e26 0x1e64434830f016a 0xc3c68b890f2a 0x4400c80170322) (w 0x130a00bc01905fe 0x5c3cb40198096 0x246c22486be802f 0x138c0bc851115be))) (q (q (w 0x6e00b80110322 0x16400a81a500c1 0x21a418786550176 0x1e543c98911072a) (w 0x15dc2e2878d1712 0x44001801b0322 0xd5c322401b802e 0x89c34c8ca50e86)) (q (w 0xc3c1b986f1026e 0x26c0498761087a 0x2240bc84e50f2a 0x5c0d481910006) (w 0x19c4064401f8f1a 0x4a436f87cf03d2 0x58c3ca830f080e 0xc270879b01fa)))) (q (q (q (w 0x244400c40238f1a 0x8c2d481910f2a 0xac45c487930f32 0x7c00180170022) (w 0x8f400940178036 0x115427440138476 0x1d5412b84e88033 0x60c07b87430c72)) (q (w 0x7c200cc0190f1e 0x10644f287550762 0x139421e86b3075a 0x1e3c001807b0e5a) (w 0x6400dc07705aa 0x153c16240198f36 0x189c0c1816d01de 0x7e37088a7087a))) (q (q (w 0x8ec3938d6711dd 0x328c00f8077047e 0x6f43c9891106da 0x1bcc00187970032) (w 0x1e6c20386df0cc6 0x8d412240198f2a 0xc5ad801b034a 0x6e3cd83950caa)) (q (w 0xfc410b85b11699 0xb1400a8279006a 0x5b407780bb026e 0x10f431385c50306) (w 0x1e543cd83950caa 0x6c3c9802f0f26 0x138c00180190aee 0x5c370870d0322))))) (q (q (q (q (w 0xa1a00ac1790022 0x1e6c21588bb0d82 0x1d0c3aa818b108e 0x3dc31c8419026e) (w 0x1e643c781f10202 0x189c0b680bb075a 0x1b844538183087a 0x5a45f340198562)) (q (w 0xb9c196836d0806 0x1cb420c83f5003a 0x1acc1d6878f03e2 0x6403d8077087a) (w 0x13940c884e31376 0x5400880170006 0x15c00980208033 0x1e640a481a50bb6))) (q (q (w 0x1b8438687970f2a 0xac11f801e8027 0x24440a48013022a 0x1e643ca87930f2e) (w 0x101c36f86e10e1a 0x5400c81910006 0x1e6a009c011002e 0x29ec2818799034e)) (q (w 0x1c2c0c884e302f2 0x275402340198cc6 0x1e3c0f8841913ca 0x5e427283ad0f36) (w 0x6421e86b30d4e 0x6600b8013002a 0x210a00dc2c70f21 0xdc0a5808f01d6)))) (q (q (q (w 0x115c09482c50012 0xea40b6831d046e 0x23ec03b8329074a 0x114c0a38721071a) (w 0x5e400d83f301e6 0x189c009821109e2 0x5c00a8019087a 0x6a00ec1910022)) (q (w 0x2db41c6401b89a2 0x74268801b07e6 0x4400980190322 0x2a008c015002e) (w 0x1e340bc879b032a 0xb82005c0110976 0x1acc3e8848300ee 0x3c0084013887a))) (q (q (w 0x27c073800c802b 0x146c004813100be 0x143c34e816104e6 0x32345bd800b002a) (w 0x2da006c0110276 0x24098809f094e 0x32345bd82c90a36 0x46200bc50f0276)) (q (w 0x1e5400b879b00f2 0x198c389800f0322 0x4400687990f2e 0x128c441400d8016) (w 0x4b4249876c801f 0x12ec3cd87550832 0x5e008800b004e 0x6600883410975)))))) (q (q (q (q (w 0x2c006807510d9 0xc941f683328037 0x6c27180190fce 0x44005800d001e) (w 0x100c1968012801b 0x146c02f83808027 0x4a00cc42d084e 0x1da400381030252)) (q (w 0x12ec20c800d0016 0x6400440078022 0x1c287806102c2 0x2dec006800b0006) (w 0x1e008813b191a 0x3400581870029 0x12143a04007800e 0x1acc3538173086a))) (q (q (w 0x5c03e84bb087a 0x1e008800b000e 0x323410583a10545 0x1a9c21c400d8276) (w 0x1b40004013887a 0xb6419982730a36 0x32340b98013065a 0x12ec20c835b0276)) (q (w 0xd6c00a856b001a 0x1c00583c507ee 0x10c000c0110276 0x182006c0070022) (w 0x4e1fb8d770396 0xa7c08280dd1669 0x138403a83750012 0xb8c3cd4009841e)))) (q (q (w 0x1a5c65d820504f2 0x2e410780090f2a 0x1b8445380130f32 0x43c9800d0a1e) (w 0x140018c8d0276 0x1c1e2800b0976 0xdb421d40018022 0x12141ae89130832)) (q (w 0x46c00782df06ee 0x5cc1e283f70002 0x1c00884bb000a 0x16) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h108 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1053,Z2055,(R u127 Z3255 127)⟩,⟨(R u15 Z314 15),(R u57 Z1248 57),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3633⟩,⟨(R u15 Z530 15),(R Z1496 u95 95),(R (R Z2646 u119 119) u123 123),Z3845⟩,⟨Z790,Z1888,(R Z2881 u55 55),Z4056⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1089 18),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3331⟩,⟨Z353,(R u18 Z1306 18),Z2369,Z3718⟩,⟨(R u108 Z600 108),(R Z1548 u96 96),Z2693,Z3884⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4108⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1151 u31 31) u55 55),(R u108 Z2197 108),Z3489⟩,⟨(R u1 Z423 1),(R (R Z1388 u92 92) u95 95),(R (R Z2456 u44 44) u47 47),Z3762⟩,⟨Z652,(R Z1770 u33 33),Z2746,Z3924⟩,⟨Z960,Z1997,(R (R Z3015 u114 114) u121 121),Z4156⟩⟩,⟨⟨Z276,Z1192,(R u108 Z2262 108),Z3577⟩,⟨Z491,Z1455,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3805⟩,⟨Z723,(R u98 Z1829 98),Z2783,Z3957⟩,⟨(R u82 Z1008 82),Z2029,Z3195,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1064,Z2061,(R u63 Z3267 63)⟩,⟨(R u15 Z320 15),Z1262,(R u45 Z2331 45),Z3642⟩,⟨Z546,Z1500,Z2654,Z3854⟩,⟨Z814,(R (R Z1904 u97 97) u109 109),Z2898,Z4063⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1109 82),(R u34 Z2125 34),Z3339⟩,⟨Z386,(R u82 Z1331 82),Z2375,Z3724⟩,⟨Z618,(R u98 Z1739 98),(R Z2699 u114 114),Z3901⟩,⟨Z924,(R u98 Z1950 98),(R u57 Z2966 57),Z4113⟩⟩,⟨⟨(R u65 Z221 65),Z1156,(R u108 Z2205 108),Z3496⟩,⟨(R u65 Z437 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2460 u44 44) u47 47),Z3773⟩,⟨(R (R Z670 u79 79) u109 109),Z1790,(R Z2750 u119 119),Z3931⟩,⟨(R Z964 u81 81),(R Z2008 u119 119),(R Z3093 u59 59),Z4163⟩⟩,⟨⟨Z283,Z1214,(R u108 Z2268 108),Z3586⟩,⟨Z504,(R (R Z1471 u31 31) u61 61),Z2604,Z3810⟩,⟨(R u15 Z735 15),(R u108 (R u98 Z1839 98) 108),Z2794,(R (R Z4035 u32 32) u96 96)⟩,⟨Z1023,Z2040,(R Z3200 u61 61),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1071 u81 81),(R u45 Z2065 45),Z3317⟩,⟨Z332,(R (R Z1285 u81 81) u121 121),(R u45 Z2337 45),Z3680⟩,⟨Z558,(R Z1526 u32 32),Z2678,Z3868⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z185,(R u82 Z1119 82),(R u108 (R u98 Z2157 98) 108),Z3460⟩,⟨Z402,Z1341,(R Z2379 u109 109),Z3738⟩,⟨(R u15 Z630 15),Z1752,(R (R Z2721 u55 55) u61 61),Z3907⟩,⟨Z936,Z1965,(R u57 Z2972 57),Z4123⟩⟩,⟨⟨(R u65 Z231 65),(R Z1176 u95 95),(R u108 Z2253 108),Z3540⟩,⟨(R u65 Z446 65),Z1402,(R u108 Z2468 108),Z3789⟩,⟨Z703,(R Z1795 u97 97),Z2756,Z3944⟩,⟨(R u18 Z972 18),Z2013,(R (R (R Z3119 u92 92) u123 123) u128 128),(R u18 Z972 18)⟩⟩,⟨⟨(R Z294 u66 66),Z1227,(R u108 Z2273 108),Z3595⟩,⟨(R u15 Z513 15),Z1480,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1855,(R Z2802 u114 114),Z4044⟩,⟨Z1037,Z2044,Z3221,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1077 18),(R u57 (R u45 Z2076 45) 57),Z3323⟩,⟨Z345,(R u18 Z1293 18),Z2345,Z3686⟩,⟨(R Z563 u79 79),Z1535,Z2682,Z3880⟩,⟨(R Z829 u96 96),(R u98 Z1932 98),(R u57 Z2921 57),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R Z191 u66 66),Z1129,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3465⟩,⟨Z406,(R (R Z1364 u31 31) u59 59),(R (R Z2430 u79 79) u109 109),Z3745⟩,⟨(R u45 (R u15 Z634 15) 45),Z1765,Z2733,Z3914⟩,⟨Z949,(R (R Z1983 u47 47) u55 55),Z3007,Z4139⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1181 u95 95) u119 119),(R u108 Z2257 108),Z3559⟩,⟨(R u65 Z452 65),(R Z1415 u32 32),(R Z2485 u128 128),Z3799⟩,⟨Z719,(R u34 Z1802 34),(R Z2778 u50 50),Z3950⟩,⟨(R u18 Z985 18),Z2019,(R (R Z3175 u109 109) u121 121),(R u18 Z985 18)⟩⟩,⟨⟨(R u15 Z302 15),Z1235,(R u45 Z2285 45),Z3603⟩,⟨Z522,Z1492,(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨(R u15 Z781 15),(R u45 Z1872 45),Z2870,Z4049⟩,⟨(R Z1044 u17 17),Z2051,(R Z3226 u128 128),(R Z1044 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1057,Z2056,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u15 Z315 15),(R u57 Z1251 57),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3635⟩,⟨(R u15 Z531 15),(R Z1497 u95 95),Z2647,Z3847⟩,⟨Z792,Z1894,(R Z2883 u55 55),Z4059⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1094 18),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3333⟩,⟨Z380,(R u82 Z1319 82),Z2370,Z3719⟩,⟨(R u108 Z604 108),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2694 u114 114),Z3885⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1944 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4109⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1153 u31 31) u55 55),(R u108 Z2198 108),Z3491⟩,⟨(R u1 Z424 1),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2457 u44 44) u47 47),Z3763⟩,⟨(R (R Z666 u79 79) u109 109),Z1777,(R Z2747 u119 119),(R (R Z3925 u32 32) u96 96)⟩,⟨Z961,Z1999,(R (R Z3016 u114 114) u121 121),Z4157⟩⟩,⟨⟨Z277,(R Z1208 u32 32),(R u108 Z2265 108),Z3578⟩,⟨Z495,Z1464,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3806⟩,⟨(R u15 Z725 15),(R u108 (R u98 Z1836 98) 108),Z2787,Z3960⟩,⟨(R u82 Z1009 82),Z2031,Z3196,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨Z88,Z1065,Z2062,(R u63 Z3269 63)⟩,⟨Z323,Z1264,(R u45 Z2332 45),Z3651⟩,⟨Z547,Z1507,Z2655,Z3858⟩,⟨Z816,Z1905,Z2901,Z4064⟩⟩,⟨⟨Z139,(R u82 Z1113 82),(R u34 Z2134 34),Z3341⟩,⟨Z387,(R u82 Z1332 82),(R Z2376 u109 109),Z3733⟩,⟨(R u15 Z621 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700,Z3902⟩,⟨Z926,Z1955,(R u57 Z2968 57),Z4115⟩⟩,⟨⟨(R u65 Z225 65),Z1158,(R Z2222 u123 123),Z3500⟩,⟨(R u65 Z440 65),(R (R Z1393 u95 95) u123 123),(R u108 Z2462 108),Z3774⟩,⟨Z671,Z1791,(R Z2752 u119 119),Z3934⟩,⟨(R Z966 u81 81),(R Z2009 u119 119),(R (R Z3094 u44 44) u59 59),Z4164⟩⟩,⟨⟨Z287,Z1215,(R u108 Z2269 108),Z3591⟩,⟨(R Z509 u66 66),(R (R Z1473 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u108 (R u98 Z1840 98) 108),Z2795,Z4038⟩,⟨Z1025,Z2041,(R Z3201 u61 61),Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1072 u81 81),(R u57 Z2067 57),Z3318⟩,⟨Z333,(R (R Z1286 u81 81) u121 121),(R u45 Z2339 45),Z3682⟩,⟨(R Z559 u79 79),Z1532,Z2679,Z3873⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨Z186,(R u82 Z1120 82),(R u108 (R u98 Z2158 98) 108),Z3462⟩,⟨Z403,Z1349,(R u127 Z2414 127),Z3739⟩,⟨(R u45 (R u15 Z631 15) 45),Z1754,(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨Z937,Z1971,(R Z2991 u50 50),Z4135⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1177 u95 95) u119 119),(R u108 Z2254 108),Z3542⟩,⟨(R u65 Z447 65),Z1403,Z2470,Z3791⟩,⟨Z707,(R Z1796 u97 97),Z2757,Z3945⟩,⟨(R u18 Z974 18),Z2016,(R u127 Z3152 127),(R u18 Z974 18)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1229 u96 96),(R u108 Z2275 108),Z3596⟩,⟨(R u15 Z517 15),Z1482,Z2624,Z3826⟩,⟨Z777,(R u45 Z1866 45),(R Z2804 u114 114),Z4045⟩,⟨Z1038,Z2045,Z3222,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1081 18),(R u45 Z2077 45),Z3325⟩,⟨(R Z347 u79 79),(R u18 Z1297 18),Z2355,Z3688⟩,⟨Z565,Z1536,Z2690,Z3881⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1936 98),(R u57 Z2922 57),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z194,Z1132,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3467⟩,⟨(R u1 Z417 1),(R (R Z1366 u31 31) u59 59),Z2435,Z3756⟩,⟨(R u45 Z637 45),Z1766,Z2734,Z3917⟩,⟨Z950,(R (R Z1984 u47 47) u55 55),Z3010,Z4140⟩⟩,⟨⟨(R u65 Z239 65),Z1182,(R u108 Z2258 108),Z3572⟩,⟨Z455,(R Z1420 u32 32),Z2488,Z3800⟩,⟨Z720,(R u98 Z1826 98),(R Z2779 u50 50),Z3952⟩,⟨(R u82 Z997 82),Z2020,Z3177,(R u82 Z997 82)⟩⟩,⟨⟨(R u15 Z308 15),(R u57 Z1239 57),(R u45 Z2294 45),Z3613⟩,⟨(R u15 Z524 15),Z1493,(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨(R u15 Z782 15),(R Z1875 u33 33),Z2872,(R (R Z4050 u32 32) u96 96)⟩,⟨(R Z1048 u17 17),Z2052,(R Z3227 u128 128),(R Z1048 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1058,Z2057,(R u63 Z3265 63)⟩,⟨(R u15 Z317 15),(R u57 Z1254 57),Z2329,Z3639⟩,⟨Z541,Z1498,Z2652,Z3848⟩,⟨Z795,(R (R Z1900 u97 97) u109 109),(R Z2884 u55 55),Z4060⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1103 82),Z2117,Z3335⟩,⟨Z382,(R u82 Z1322 82),Z2371,Z3721⟩,⟨(R u108 Z606 108),(R u98 Z1735 98),(R Z2696 u114 114),Z3886⟩,⟨Z917,(R u98 Z1948 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4110⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1154 u31 31) u55 55),(R u108 Z2201 108),Z3493⟩,⟨(R u1 Z426 1),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2458 u44 44) u47 47),Z3764⟩,⟨(R (R Z667 u79 79) u109 109),Z1778,(R Z2748 u119 119),Z3928⟩,⟨Z962,(R Z2005 u119 119),Z3071,Z4158⟩⟩,⟨⟨Z281,Z1211,(R u108 Z2266 108),Z3579⟩,⟨Z497,(R (R Z1469 u31 31) u61 61),Z2594,Z3808⟩,⟨(R u15 Z726 15),(R u98 Z1837 98),Z2788,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u82 Z1012 82),Z2034,(R Z3198 u61 61),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1069,Z2063,(R u63 Z3270 63)⟩,⟨Z329,Z1267,(R u45 Z2333 45),Z3661⟩,⟨Z548,Z1509,Z2656,Z3861⟩,⟨Z818,(R u34 Z1906 34),Z2904,(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨Z172,(R u82 Z1114 82),(R u108 (R u98 Z2145 98) 108),Z3382⟩,⟨Z400,(R u82 Z1334 82),(R Z2377 u109 109),Z3735⟩,⟨(R u45 (R u15 Z622 15) 45),Z1746,Z2707,(R (R Z3903 u32 32) u96 96)⟩,⟨Z934,Z1958,(R u57 Z2969 57),Z4118⟩⟩,⟨⟨(R u65 Z226 65),Z1161,(R u108 Z2250 108),Z3505⟩,⟨(R u65 Z441 65),Z1397,Z2463,Z3786⟩,⟨Z681,Z1792,Z2753,Z3935⟩,⟨(R Z967 u81 81),(R Z2010 u119 119),(R (R Z3096 u44 44) u59 59),Z4167⟩⟩,⟨⟨Z288,Z1218,(R u108 Z2270 108),Z3593⟩,⟨(R Z510 u66 66),Z1478,(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1852,Z2799,Z4039⟩,⟨Z1027,Z2042,Z3211,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1074 u81 81),(R u57 (R u45 Z2070 45) 57),Z3319⟩,⟨Z336,Z1288,Z2341,Z3683⟩,⟨(R Z560 u79 79),Z1533,Z2680,Z3874⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128),(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1121 82),(R u98 Z2160 98),Z3463⟩,⟨Z404,Z1355,(R u127 Z2416 127),Z3741⟩,⟨(R u15 Z632 15),Z1763,(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R Z940 u17 17),(R (R Z1979 u47 47) u55 55),Z3003,Z4136⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1179 u95 95) u119 119),(R u108 Z2255 108),Z3543⟩,⟨(R u65 Z449 65),Z1404,(R u108 Z2472 108),Z3792⟩,⟨Z713,Z1799,Z2762,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u18 Z981 18),Z2017,(R u127 Z3154 127),(R u18 Z981 18)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1230 u96 96),(R u45 Z2281 45),Z3598⟩,⟨(R u15 Z518 15),Z1490,Z2630,Z3830⟩,⟨(R u15 Z778 15),(R u45 Z1867 45),(R Z2805 u114 114),Z4046⟩,⟨Z1039,Z2046,(R Z3224 u128 128),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1083 18),(R u57 Z2080 57),Z3327⟩,⟨(R Z348 u79 79),(R u18 Z1299 18),Z2367,Z3690⟩,⟨(R u108 Z595 108),Z1545,Z2691,Z3882⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R u57 Z2932 57),Z4103⟩⟩,⟨⟨(R u1 Z205 1),Z1135,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3472⟩,⟨(R u1 Z420 1),(R (R Z1367 u31 31) u59 59),Z2449,Z3758⟩,⟨(R u45 Z638 45),(R Z1768 u33 33),Z2735,Z3918⟩,⟨Z951,Z1988,(R (R Z3012 u114 114) u121 121),Z4153⟩⟩,⟨⟨Z244,Z1186,(R u108 Z2259 108),Z3574⟩,⟨Z486,Z1447,(R u57 Z2499 57),Z3801⟩,⟨Z721,(R u108 (R u98 Z1827 98) 108),Z2781,Z3955⟩,⟨(R u82 Z999 82),Z2021,Z3193,(R u82 Z999 82)⟩⟩,⟨⟨(R u15 Z309 15),(R u57 Z1242 57),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3620⟩,⟨(R u15 Z525 15),(R Z1494 u95 95),(R Z2643 u119 119),Z3840⟩,⟨(R u15 Z784 15),Z1881,Z2873,Z4053⟩,⟨Z1051,Z2053,(R Z3229 u128 128),Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1063,Z2059,(R u63 Z3266 63)⟩,⟨(R u15 Z318 15),(R Z1256 u17 17),(R u45 Z2330 45),Z3641⟩,⟨Z542,(R Z1499 u95 95),Z2653,Z3849⟩,⟨(R Z803 u32 32),(R (R Z1903 u97 97) u109 109),Z2897,Z4061⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1107 82),(R u34 Z2122 34),Z3337⟩,⟨Z383,(R u82 Z1323 82),Z2374,Z3722⟩,⟨(R Z612 u92 92),(R u98 Z1736 98),(R Z2697 u114 114),Z3896⟩,⟨Z922,(R u98 Z1949 98),Z2965,Z4112⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1155 u31 31) u55 55),(R u108 Z2203 108),Z3495⟩,⟨(R u65 Z434 65),(R (R Z1391 u92 92) u123 123),(R Z2459 u47 47),Z3769⟩,⟨(R (R Z668 u79 79) u109 109),Z1789,(R Z2749 u119 119),Z3929⟩,⟨Z963,(R Z2007 u119 119),(R (R Z3092 u44 44) u59 59),Z4161⟩⟩,⟨⟨Z282,Z1212,(R u108 Z2267 108),Z3582⟩,⟨Z498,(R (R Z1470 u31 31) u61 61),Z2597,Z3809⟩,⟨(R u15 Z729 15),(R u98 Z1838 98),Z2793,Z4034⟩,⟨(R Z1021 u92 92),Z2039,(R Z3199 u61 61),(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1070 u81 81),Z2064,(R u63 Z3272 63)⟩,⟨Z330,Z1273,(R u45 Z2335 45),Z3670⟩,⟨Z554,Z1510,(R Z2673 u50 50),Z3866⟩,⟨Z821,(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨Z184,(R u82 Z1115 82),(R u108 (R u98 Z2154 98) 108),Z3385⟩,⟨Z401,(R Z1337 u92 92),(R Z2378 u109 109),Z3737⟩,⟨(R u45 Z628 45),Z1751,Z2710,Z3906⟩,⟨Z935,Z1962,(R u57 Z2971 57),Z4119⟩⟩,⟨⟨(R u65 Z227 65),Z1167,(R u108 Z2252 108),Z3524⟩,⟨(R u65 Z443 65),Z1398,(R u108 Z2466 108),Z3787⟩,⟨Z701,(R Z1794 u97 97),Z2755,Z3939⟩,⟨Z970,Z2011,(R u108 Z3111 108),Z970⟩⟩,⟨⟨Z293,Z1224,(R u108 Z2271 108),Z3594⟩,⟨Z512,Z1479,(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u45 Z1854 45),(R Z2801 u114 114),Z4041⟩,⟨Z1032,Z2043,Z3212,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1076,(R u57 Z2074 57),Z3321⟩,⟨Z342,(R u18 Z1290 18),Z2343,Z3684⟩,⟨(R Z561 u79 79),Z1534,Z2681,Z3875⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1922 34),(R Z2911 u128 128),(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨(R Z190 u66 66),Z1126,Z2170,Z3464⟩,⟨Z405,(R (R Z1363 u31 31) u59 59),(R u127 Z2425 127),Z3742⟩,⟨(R u45 (R u15 Z633 15) 45),Z1764,(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨Z948,(R (R Z1982 u47 47) u55 55),Z3004,Z4137⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1180 u95 95) u119 119),(R u108 Z2256 108),Z3547⟩,⟨(R u65 Z450 65),Z1414,(R u108 Z2479 108),Z3793⟩,⟨Z718,(R u34 Z1800 34),(R Z2776 u50 50),Z3949⟩,⟨(R u18 Z983 18),Z2018,(R u127 Z3165 127),(R u18 Z983 18)⟩⟩,⟨⟨Z300,(R Z1234 u96 96),(R u45 Z2283 45),Z3601⟩,⟨(R u15 Z519 15),Z1491,Z2636,Z3831⟩,⟨(R u15 Z779 15),Z1868,Z2859,Z4048⟩,⟨Z1043,Z2047,(R Z3225 u128 128),Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1087 18),(R u57 (R u45 Z2083 45) 57),Z3328⟩,⟨(R Z352 u79 79),(R u18 Z1303 18),Z2368,Z3716⟩,⟨(R u108 Z598 108),Z1546,Z2692,Z3883⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4105⟩⟩,⟨⟨(R u1 Z206 1),Z1141,(R (R Z2196 u47 47) u59 59),Z3488⟩,⟨(R u1 Z421 1),Z1381,Z2450,Z3759⟩,⟨Z650,(R Z1769 u33 33),Z2736,Z3923⟩,⟨Z952,Z1991,(R (R Z3013 u114 114) u121 121),Z4154⟩⟩,⟨⟨Z275,Z1189,(R u108 Z2261 108),Z3575⟩,⟨Z488,Z1452,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3803⟩,⟨Z722,(R u98 Z1828 98),Z2782,Z3956⟩,⟨(R u82 Z1000 82),Z2028,Z3194,(R u82 Z1000 82)⟩⟩,⟨⟨Z310,(R u57 Z1245 57),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3632⟩,⟨(R u15 Z529 15),(R Z1495 u95 95),(R (R Z2645 u119 119) u123 123),Z3841⟩,⟨(R u15 Z786 15),Z1882,(R Z2880 u55 55),Z4054⟩,⟨Z1052,Z2054,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
