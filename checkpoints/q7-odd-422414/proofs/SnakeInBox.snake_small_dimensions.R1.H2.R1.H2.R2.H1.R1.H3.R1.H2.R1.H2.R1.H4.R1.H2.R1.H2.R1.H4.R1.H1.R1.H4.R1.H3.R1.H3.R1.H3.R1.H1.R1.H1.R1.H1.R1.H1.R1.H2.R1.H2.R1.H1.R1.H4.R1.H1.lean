import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2500068 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 12214255651) (lf 548871) (lf 548871)) (lf 127005875298439) (lf 5436448781) (lf 132507057660081)) (node (node (lf 3154255887) (lf 117661569302606) (lf 3154255887) (lf 3154255887)) (lf 1360112928808026126) (lf 5973385299) (lf 3482023)) (node (lf 3691175943) (lf 8120639543) (lf 9150593986187843240136) (lf 3342663)) (node (lf 2214813719) (lf 811075) (lf 1876195) (lf 3539321))) (node (node (node (lf 4764917767) (lf 16643981347) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957384) (lf 44535523139599) (lf 139104933028021)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 1080961229026328720) (lf 14832803989) (lf 3178789)) (node (lf 88520954929301) (lf 1414163272302936090) (lf 8389402717) (lf 3539287)) (node (lf 270353) (lf 98530627489893313900199942) (lf 13282128667113555558440) (lf 9663963152))) (node (node (node (lf 900803498022609030) (lf 138550143057966) (lf 900803498022609030) (lf 900803498022609030)) (lf 129205167055019) (lf 123709085573325) (lf 136905574121688)) (node (node (lf 3422740499) (lf 16912449637) (lf 3422740499) (lf 3422740499)) (lf 837768498751226002) (lf 118761685827734) (lf 3522863)) (node (lf 1946378259) (lf 33539064504349) (lf 139103322218653) (lf 3408231)) (node (lf 417827) (lf 7047094345) (lf 1630362445917274154) (lf 10200834072))) (node (node (node (lf 11476885643) (lf 123157785346106) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 8855378520966094717072) (lf 8658067577)) (node (lf 86321931657363) (lf 31339772796967) (lf 123709622509781) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 1135011022027194524) (lf 123709890961569) (lf 3309933)) (node (lf 1026919682631073954) (lf 5302214667) (lf 1974507) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 13825064995) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 14832738507) (lf 6644457523)) (node (node (lf 5301723147) (lf 126457662455886) (lf 5301723147) (lf 5301723147)) (lf 3288719405) (lf 7852466261) (lf 3244303)) (node (lf 84023517546404981246148614) (lf 3825541145) (lf 9150593986187843141784) (lf 3408207)) (node (lf 157232310468630) (lf 1876169) (lf 1892455) (lf 3391869))) (node (node (node (lf 11208351879) (lf 100067235512366) (lf 11208351879) (lf 11208351879)) (lf 58827831877675) (lf 1504246261309063182) (lf 1135041811574325428)) (node (node (lf 114908697059469) (lf 128657893703776) (lf 114908697059469) (lf 114908697059469)) (lf 3691421747) (lf 48934106587159) (lf 3309861)) (node (lf 119307280507017) (lf 103916399583387) (lf 8389369933) (lf 3473755)) (node (lf 53328528777241) (lf 113812943986823) (lf 136904835915945) (lf 102264245534736))) (node (node (node (lf 1812062219) (lf 117659958689846) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 132506252353743) (lf 14020102025498824900668)) (node (node (lf 5570453523) (lf 136354877866086) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 66526426882133) (lf 3277107)) (node (lf 3959644171) (lf 8389107765) (lf 1135030266232471708) (lf 3539303)) (node (lf 1466531) (lf 15638012103) (lf 68726792478797) (lf 10201096216))) (node (node (node (lf 112709673787531) (lf 128655343566906) (lf 112709673787531) (lf 112709673787531)) (lf 12684992653) (lf 5839167571) (lf 1056889)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 136904298930391) (lf 3408193)) (node (lf 103914386186389) (lf 8657543201) (lf 123709823778976) (lf 3391859)) (node (lf 56628540153895) (lf 129206509478091) (lf 1925351) (lf 10469531676)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 7046832169) (lf 15906513101) (lf 203416228479026)) (node (node (lf 43433863536647) (lf 138552290541646) (lf 43433863536647) (lf 43433863536647)) (lf 3288670225) (lf 14564368595) (lf 3375389)) (node (lf 118207768879239) (lf 1531963) (lf 5570650139) (lf 3539279)) (node (lf 1318945) (lf 125358554317000) (lf 1612345848116068390) (lf 3383707))) (node (node (node (lf 13356032135) (lf 117659421818926) (lf 13356032135) (lf 13356032135)) (lf 58827831861259) (lf 936862535504150670) (lf 13872528070710125199448)) (node (node (lf 7674566190327676371080) (lf 15435874405) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959873587) (lf 1540279456911474710) (lf 3309863)) (node (lf 972865490711134356) (lf 103366643826842) (lf 68725987057741) (lf 3244381)) (node (lf 88521223381137) (lf 963883583378350214) (lf 136904835670185) (lf 9664503824))) (node (node (node (lf 5033385995) (lf 126456051843126) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 123709085556881) (lf 139104664527037)) (node (node (lf 14161191059) (lf 138554169589866) (lf 14161191059) (lf 14161191059)) (lf 4094074901) (lf 53332287348761) (lf 3424567)) (node (lf 3959644171) (lf 103916399665309) (lf 53332555800657) (lf 3342697)) (node (lf 1384611) (lf 14027399305) (lf 139104396091627) (lf 10201374744))) (node (node (node (lf 112710479126669) (lf 13825065027) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 712787) (lf 3195139)) (node (lf 1677910035) (lf 100617260679318) (lf 136903762043033) (lf 3547567)) (node (lf 121508719730843) (lf 1441184869865881632) (lf 106993846205060452603936802) (lf 3539315)) (node (lf 88858040197222780681601030) (lf 113263389532298) (lf 1892527) (lf 10469810204)))) (node (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 15906480269) (lf 8121131061)) (node (node (lf 113809185431691) (lf 126458199326806) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849705) (lf 14832836821) (lf 3440927)) (node (lf 963853893275631750) (lf 32439015923739) (lf 190221015138330) (lf 3408215)) (node (lf 6509830173) (lf 56630687899719) (lf 1044962122311188646) (lf 3506559))) (node (node (node (lf 110511187370119) (lf 126455514972206) (lf 110511187370119) (lf 110511187370119)) (lf 102816082665643) (lf 53331750412305) (lf 136905641238745)) (node (node (lf 7674638256168252833928) (lf 1966181) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619602099) (lf 118761685926086) (lf 3359023)) (node (lf 1269787) (lf 4094124085) (lf 139103322218709) (lf 3490145)) (node (lf 88521156264080) (lf 5436416071) (lf 59930565173323) (lf 16107307024))) (node (node (node (lf 13624254603) (lf 138550679928886) (lf 13624254603) (lf 13624254603)) (lf 7315234829) (lf 132505178546321) (lf 139104597278908)) (node (lf 12013756563) (lf 16443154611) (lf 53332287332377) (lf 3359035)) (node (lf 102265051635858) (lf 139100906021021) (lf 12987084341976316444704) (lf 3506539)) (node (lf 1876137) (lf 1663051) (lf 139104396091565) (lf 16107372568))) (node (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 25841409253391) (lf 118211795902611) (lf 3326211)) (node (lf 47832447000599) (lf 100617260679318) (lf 136904298930377) (lf 3293509)) (node (lf 8117414157133615939732) (lf 1441222253261226016) (lf 827491) (lf 3252619)) (node (lf 100616656707719) (lf 6241755211) (lf 16175177905) (lf 16107405340))))) (node (node (node (node (node (lf 548883) (lf 12215148598) (lf 548883) (lf 548883)) (lf 8486285992611741450374) (lf 7315628109) (lf 1085497268139327664)) (node (node (lf 5301739535) (lf 123159127523406) (lf 5301739535) (lf 5301739535)) (lf 11879702699) (lf 6241820755) (lf 3514795)) (node (lf 5838659591) (lf 66524279136297) (lf 8265118743802991411352) (lf 3162443)) (node (lf 2214813711) (lf 11953940565911115726914) (lf 1908965) (lf 3187075))) (node (node (node (lf 10134560903) (lf 16644333688) (lf 10134560903) (lf 10134560903)) (lf 1400875) (lf 44535523106831) (lf 1135043461982748884)) (node (node (lf 44533509398543) (lf 15033213024) (lf 44533509398543) (lf 44533509398543)) (lf 1080961229026295952) (lf 16443416725) (lf 3195173)) (node (lf 84122774184073) (lf 1414162721943142426) (lf 6510321693) (lf 3359067)) (node (lf 6509830161) (lf 98531217785703672605851654) (lf 13282196222757233557544) (lf 10939924496))) (node (node (node (lf 900812294115631238) (lf 102266795671606) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167022219) (lf 114912858316945) (lf 16712007896)) (node (node (lf 5570224147) (lf 16913309820) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 118211594469526) (lf 3211569)) (node (lf 3959660571) (lf 68723570860077) (lf 139103053717661) (lf 3424615)) (node (lf 811043) (lf 7047159881) (lf 1630361895557480490) (lf 95667712540696))) (node (node (node (lf 13624369291) (lf 12483076154) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 8855446076609906966672) (lf 8658067553)) (node (lf 117108257235091) (lf 31339772796951) (lf 136903762043093) (lf 3277117)) (node (lf 85837127663781805736280076) (lf 4094107697) (lf 123709890896033) (lf 3342701)) (node (lf 1368103) (lf 58829174300683) (lf 1974503) (lf 95667980976156)))) (node (node (node (node (lf 1335431) (lf 13825761358) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 15906480331) (lf 203417436569682)) (node (node (lf 43433863536651) (lf 128656685744206) (lf 43433863536651) (lf 43433863536651)) (lf 3288719401) (lf 5973385237) (lf 3162391)) (node (lf 100615582834835) (lf 8120639529) (lf 9150593986187708924056) (lf 3440975)) (node (lf 157232310468622) (lf 1745101) (lf 57731273482311) (lf 3416479))) (node (node (node (lf 13355835527) (lf 102266258800686) (lf 13355835527) (lf 13355835527)) (lf 32438747488267) (lf 1504246261309030414) (lf 2039929)) (node (node (lf 114910844559503) (lf 16107962464) (lf 114910844559503) (lf 114910844559503)) (lf 3959857203) (lf 48934106488855) (lf 3326245)) (node (lf 119307280490633) (lf 102816351084699) (lf 8389369885) (lf 3490139)) (node (lf 2214830097) (lf 127008023060679) (lf 136905372803273) (lf 113259361976336))) (node (node (node (lf 2885804043) (lf 123157516910646) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 123709085573265) (lf 14020102025498824769596)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 4094107701) (lf 48934106603545) (lf 3309875)) (node (lf 221195) (lf 8389107757) (lf 1135030266232406172) (lf 3178857)) (node (lf 1859747) (lf 13490512009) (lf 68726792478765) (lf 113259898847256))) (node (node (node (lf 112710479093899) (lf 16107651130) (lf 112710479093899) (lf 112710479093899)) (lf 15906349229) (lf 5839167571) (lf 1056865)) (node (lf 954862087250813074) (lf 1396146674501730326) (lf 123709622509721) (lf 3473729)) (node (lf 121506572230805) (lf 3825606689) (lf 123709555343520) (lf 3424627)) (node (lf 30239724199943) (lf 113813212455051) (lf 1925327) (lf 113260167282716)))) (node (node (node (node (lf 89070240874630) (lf 15033720928) (lf 89070240874630) (lf 89070240874630)) (lf 7046897705) (lf 14027432077) (lf 2007157)) (node (node (lf 5301985295) (lf 123159664394326) (lf 5301985295) (lf 5301985295)) (lf 11215841098488869093392) (lf 14832804051) (lf 3490077)) (node (lf 118209782161559) (lf 33539064487979) (lf 190221686292554) (lf 3244369)) (node (lf 2214830105) (lf 1630279) (lf 1612345298024710182) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 123156980039726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90067113590792198824411146) (lf 1712209) (lf 13872528070710125199416)) (node (node (lf 7674638247921714299016) (lf 15436914790) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405331) (lf 1540279456911376406) (lf 3162411)) (node (lf 972861642219094152) (lf 103366643761306) (lf 53332555702301) (lf 3318163)) (node (lf 123705863938201) (lf 1035941177416278150) (lf 8855486620552901755048) (lf 15369109520))) (node (node (node (lf 9597722763) (lf 128655075131446) (lf 9597722763) (lf 9597722763)) (lf 3288702989) (lf 132505178579089) (lf 139104664395965)) (node (node (lf 10403111059) (lf 16644964472) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 66526426882121) (lf 3506487)) (node (lf 102814874558611) (lf 139100906021045) (lf 53332555800609) (lf 3391851)) (node (lf 1417379) (lf 15638143177) (lf 139104127639757) (lf 15369175064))) (node (node (node (lf 918820095555379338) (lf 14362001475) (lf 918820095555379338) (lf 918820095555379338)) (lf 26941189349415) (lf 5839151123) (lf 3227907)) (node (lf 1677910023) (lf 12282380454) (lf 136904298930389) (lf 3178821)) (node (lf 121506572181645) (lf 1441222253529727024) (lf 126459139874978) (lf 3277173)) (node (lf 88859811084653856798556166) (lf 128656552321162) (lf 1695919) (lf 15369207836)))) (node (node (node (node (lf 2617368583) (lf 15704342563) (lf 2617368583) (lf 2617368583)) (lf 11879653513) (lf 8707854109071898132620) (lf 8389566517)) (node (node (lf 96216999387271) (lf 128657222615126) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833297) (lf 16443449557) (lf 3473695)) (node (lf 963870385950048390) (lf 11584825526706189451290) (lf 1810525) (lf 3424599)) (node (lf 2214797329) (lf 56630687948871) (lf 1908841) (lf 3539327))) (node (node (node (lf 92919001391241) (lf 128654538260526) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431499) (lf 53331750395921) (lf 136905574121688)) (node (node (lf 1204243) (lf 1966309) (lf 1204243) (lf 1204243)) (lf 102816485367955) (lf 972895731106496662) (lf 3408175)) (node (lf 1946378251) (lf 4094124077) (lf 123709890928797) (lf 3514795)) (node (lf 123156108116120) (lf 5973286983) (lf 58830516477995) (lf 136349106503696))) (node (node (node (lf 10403045515) (lf 12482797626) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 132506252353681) (lf 139104060407996)) (node (lf 14161240211) (lf 16443220149) (lf 66526963769417) (lf 3391803)) (node (lf 102265051635850) (lf 139100905971869) (lf 12987084341976316379168) (lf 3539307)) (node (lf 1482925) (lf 5302231115) (lf 132507057627309) (lf 136349643374616))) (node (node (node (lf 1140973579) (lf 15704342595) (lf 1140973579) (lf 1140973579)) (lf 1360113478899417126) (lf 14363033811) (lf 3350935)) (node (lf 3691175955) (lf 3825655861) (lf 123709622395033) (lf 3342661)) (node (lf 8117414157133615939724) (lf 581699) (lf 860261) (lf 3375481)) (node (lf 127005875314855) (lf 7315497035) (lf 16175145169) (lf 136349911810076))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12482723875) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 7315496973) (lf 7852548179)) (node (node (lf 43433863553039) (lf 13825253454) (lf 43433863553039) (lf 43433863553039)) (lf 792729753094504590) (lf 7852433491) (lf 3547567)) (node (lf 5838921751) (lf 3825639449) (lf 9150593986187843240088) (lf 3342667)) (node (lf 2214780943) (lf 1679561) (lf 1941733) (lf 3219847))) (node (node (node (lf 11208302727) (lf 16912449571) (lf 11208302727) (lf 11208302727)) (lf 32438747504683) (lf 43435743043599) (lf 1135043461982748852)) (node (node (lf 79724190736521) (lf 15369764960) (lf 79724190736521) (lf 79724190736521)) (lf 1466419) (lf 1761367) (lf 3227941)) (node (lf 119307280507029) (lf 103916399648939) (lf 8389369941) (lf 3391835)) (node (lf 794657) (lf 98531217821732469624815622) (lf 136905372803303) (lf 95667175669776))) (node (node (node (lf 900812294652502150) (lf 12214362166) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633859947400709554314) (lf 123709085573321) (lf 2072701)) (node (node (lf 3422773267) (lf 128658296356966) (lf 3422773267) (lf 3422773267)) (lf 3825639475) (lf 1777753) (lf 3244337)) (node (lf 3959644179) (lf 68723570860061) (lf 139103053652125) (lf 3457383)) (node (lf 1368227) (lf 14027399367) (lf 1062978719843958954) (lf 100065759117336))) (node (node (node (lf 7453250302387237781643) (lf 15369453626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686285) (lf 8855446076609906933904) (lf 1056893)) (node (lf 99516339626131) (lf 31339772698647) (lf 119311441764505) (lf 3350935)) (node (lf 121506840682651) (lf 4094107681) (lf 123709823844560) (lf 3285391)) (node (lf 30239724216359) (lf 7181262859) (lf 1974479) (lf 100066027552796)))) (node (node (node (node (lf 1204363) (lf 14362001443) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 13758980237) (lf 203417436569650)) (node (node (lf 3154239495) (lf 16107814990) (lf 3154239495) (lf 3154239495)) (lf 3288719377) (lf 7852499029) (lf 3211543)) (node (lf 118207768879251) (lf 8120639513) (lf 6241804363) (lf 3457359)) (node (lf 157232310435854) (lf 1876173) (lf 1612345848116297798) (lf 3539325))) (node (node (node (lf 11208417415) (lf 11677491246) (lf 11208417415) (lf 11208417415)) (lf 58827831894059) (lf 1504245711217672206) (lf 66528306077753)) (node (node (lf 114908697043081) (lf 136354475212896) (lf 114908697043081) (lf 114908697043081)) (lf 3557187603) (lf 47834326425623) (lf 3162407)) (node (lf 720660063086346376) (lf 846779546229620890) (lf 68725987057749) (lf 3539291)) (node (lf 6509830173) (lf 127008023109831) (lf 136905372803241) (lf 117657408552976))) (node (node (node (lf 5033287691) (lf 12214640694) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 132505178595473) (lf 14020102025498287898684)) (node (node (lf 10403094675) (lf 16108044394) (lf 10403094675) (lf 10403094675)) (lf 3825639445) (lf 53332287348809) (lf 3326259)) (node (lf 483355) (lf 8389107741) (lf 1135028616360984732) (lf 3211625)) (node (lf 827445) (lf 14564335817) (lf 13429720636300764741676) (lf 117657945423896))) (node (node (node (lf 112711552835723) (lf 136351925076026) (lf 112711552835723) (lf 112711552835723)) (lf 15906218125) (lf 696403) (lf 3162371)) (node (lf 954862087519248530) (lf 1396146124410372118) (lf 136903762043081) (lf 3506497)) (node (lf 103914386186381) (lf 8657510449) (lf 1013430876934635680) (lf 3473779)) (node (lf 56628540203047) (lf 129206375243915) (lf 1925295) (lf 117658213859356)))) (node (node (node (node (lf 1105927) (lf 1876003) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 15906611405) (lf 8389599349)) (node (node (lf 81605370723237347941498886) (lf 14362124374) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524526737) (lf 16443416787) (lf 3359007)) (node (lf 118209782145171) (lf 33539064487963) (lf 190221686292506) (lf 3260753)) (node (lf 2214830097) (lf 47834058006599) (lf 128108608413863) (lf 3441023))) (node (node (node (lf 84122371432583) (lf 11677769774) (lf 84122371432583) (lf 84122371432583)) (lf 90068884478223274941366282) (lf 53331750412365) (lf 13872528070710125068344)) (node (node (lf 7674638256168252850316) (lf 15704342629) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959840787) (lf 1540278906820018198) (lf 3244331)) (node (lf 972865490711134344) (lf 102816283967642) (lf 68725987057693) (lf 3375457)) (node (lf 123705863938193) (lf 1035945575462789254) (lf 9150634525732254580904) (lf 126453501706256))) (node (node (node (lf 10403029131) (lf 16107618358) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 132506252353737) (lf 139104597410012)) (node (node (lf 12013723795) (lf 16913399932) (lf 12013723795) (lf 12013723795)) (lf 12685058227) (lf 66526426882073) (lf 3522871)) (node (lf 102814874558603) (lf 103916399599773) (lf 53332555735073) (lf 3441003)) (node (lf 1417385) (lf 14564270217) (lf 139104127639725) (lf 126454038577176))) (node (node (node (lf 918828891648401546) (lf 15033172035) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189349391) (lf 5839151123) (lf 3260675)) (node (lf 3691192343) (lf 12282380438) (lf 123709622493337) (lf 3195205)) (node (lf 6936696433977169445004) (lf 1441222253529727008) (lf 128658163130530) (lf 3309941)) (node (lf 88859811120682653817520134) (lf 1679437) (lf 1080992568866095278) (lf 126454307012636)))) (node (node (node (node (lf 4764852231) (lf 1966115) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 1695823) (lf 112434676557187076642734132)) (node (node (lf 113809185431687) (lf 16107880534) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 14564368533) (lf 3490079)) (node (lf 84628054252200188107210772) (lf 1414163272303001642) (lf 6510321749) (lf 3473751)) (node (lf 270361) (lf 47834057990151) (lf 66527500755017) (lf 83572547584016))) (node (node (node (lf 110511187435657) (lf 16107552814) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 53331750363153) (lf 16712106216)) (node (node (lf 1812111379) (lf 16643981413) (lf 1812111379) (lf 1812111379)) (lf 102816619585683) (lf 118761685926038) (lf 3457327)) (node (lf 3959660571) (lf 4094124061) (lf 139103322218701) (lf 3539297)) (node (lf 319523) (lf 7047028807) (lf 1630362445917470794) (lf 138548129792016))) (node (node (node (lf 11476787339) (lf 113262180548666) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 8855446076609906966728) (lf 1139544861982818492)) (node (lf 14161436819) (lf 16443154581) (lf 53332287234073) (lf 3473723)) (node (lf 102264984453258) (lf 139100905906333) (lf 12987084341976047943712) (lf 3178861)) (node (lf 1876141) (lf 58829174317131) (lf 139104127393965) (lf 138548666662936))) (node (node (node (lf 1140973575) (lf 1966147) (lf 1140973575) (lf 1140973575)) (lf 1360113478899417102) (lf 14228807826) (lf 3416479)) (node (lf 5838659603) (lf 3825655849) (lf 136904298930329) (lf 3162439)) (node (lf 8117414155484147122316) (lf 614467) (lf 893029) (lf 3424633)) (node (lf 100617059360903) (lf 6241787981) (lf 16175145137) (lf 138548935098396))))) (node (node (node (node (node (lf 1138823) (lf 12483584058) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 14027432139) (lf 7852417075)) (node (node (lf 3154239499) (lf 15369617486) (lf 3154239499) (lf 3154239499)) (lf 1450033) (lf 6241853525) (lf 3383707)) (node (lf 47832446984199) (lf 8120639541) (lf 9150562459341049888920) (lf 3359055)) (node (lf 1812127759) (lf 1745097) (lf 2007269) (lf 3375485))) (node (node (node (lf 10134610055) (lf 16912769148) (lf 10134610055) (lf 10134610055)) (lf 58827026571307) (lf 1504246261309063238) (lf 1117027413064843444)) (node (node (lf 97316511015053) (lf 126458870415456) (lf 97316511015053) (lf 97316511015053)) (lf 32439284441139) (lf 48934106587207) (lf 3260709)) (node (lf 119307817394327) (lf 103916399648923) (lf 6241820701) (lf 3440987)) (node (lf 2214830105) (lf 118211393167559) (lf 136904835915977) (lf 100065222246416))) (node (node (node (lf 1138699) (lf 113261912113206) (lf 1138699) (lf 1138699)) (lf 8633913991695749628042) (lf 114912858284177) (lf 14020102025498824900700)) (node (node (lf 5570256915) (lf 16108011622) (lf 5570256915) (lf 5570256915)) (lf 4094074931) (lf 53332287348821) (lf 3162419)) (node (lf 221203) (lf 4094074909) (lf 1008927826794610844) (lf 3506535)) (node (lf 1400995) (lf 14564270279) (lf 1941613) (lf 102264782405656))) (node (node (node (lf 86321394720907) (lf 126456320278586) (lf 86321394720907) (lf 86321394720907)) (lf 15906250925) (lf 1728595) (lf 8658034785)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 123709622509769) (lf 3375425)) (node (lf 86322065875085) (lf 8657543225) (lf 123709823844512) (lf 3482023)) (node (lf 56628003282983) (lf 99740291179273090748661770) (lf 1974447) (lf 102265050841116)))) (node (node (node (node (lf 1335435) (lf 14362632278) (lf 1335435) (lf 1335435)) (lf 3288670217) (lf 14832771277) (lf 203417436438578)) (node (node (lf 5301723143) (lf 136353267253326) (lf 5301723143) (lf 5301723143)) (lf 3288702993) (lf 7852433429) (lf 3490073)) (node (lf 100615582834823) (lf 94300641405253634983526424) (lf 6241804315) (lf 3490127)) (node (lf 157231907782670) (lf 1876181) (lf 1612345848116297766) (lf 3359103))) (node (node (node (lf 13355901063) (lf 113261375242286) (lf 13355901063) (lf 13355901063)) (lf 58827026554891) (lf 14027448523) (lf 66528305946681)) (node (node (lf 6493974569610265067656) (lf 138553498501216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32439284424723) (lf 1540279456911474758) (lf 3260711)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 53332555767837) (lf 3178845)) (node (lf 6509830169) (lf 118211393151111) (lf 132506789159081) (lf 123154966773776))) (node (node (node (lf 2885902347) (lf 15369420854) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 132506252353741) (lf 139104664527069)) (node (node (lf 12013707411) (lf 136355146301546) (lf 12013707411) (lf 12013707411)) (lf 7852204085) (lf 66526963769431) (lf 3408183)) (node (lf 3959644179) (lf 95509714816837451367415836) (lf 1843297) (lf 3260777)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 13429788191944442740780) (lf 123155503644696))) (node (node (node (lf 95118293082253) (lf 138550948364346) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 5704933395) (lf 3187075)) (node (lf 1237015) (lf 100617327796375) (lf 119311441666201) (lf 3522881)) (node (lf 121506572230797) (lf 8657510433) (lf 7181492323) (lf 3506547)) (node (lf 56628003266567) (lf 128656686547147) (lf 1892559) (lf 123155772080156)))) (node (node (node (node (lf 1006706695) (lf 15435874339) (lf 1006706695) (lf 1006706695)) (lf 11342766217) (lf 14832738445) (lf 8121131093)) (node (node (lf 96216999387275) (lf 15369683030) (lf 96216999387275) (lf 96216999387275)) (lf 97318524493969) (lf 14295916693) (lf 3408159)) (node (lf 118209782145159) (lf 33539064422427) (lf 190221686226970) (lf 3359063)) (node (lf 270365) (lf 56630151028807) (lf 15503777959) (lf 3473791))) (node (node (node (lf 92919001325703) (lf 15369355310) (lf 92919001325703) (lf 92919001325703)) (lf 90068884532266470469812234) (lf 53331750412361) (lf 13872528070709319761976)) (node (node (lf 7674638256168252850312) (lf 15705350250) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92484965266054652776169490) (lf 119311441649815) (lf 3309867)) (node (lf 972865490711117960) (lf 1548349) (lf 105181121531399715324264476) (lf 3408225)) (node (lf 123705863905425) (lf 1646665) (lf 1925227) (lf 128652524994576))) (node (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 123709085524113) (lf 139104597409980)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 12148170901) (lf 66526963769429) (lf 3211577)) (node (lf 85772310036618) (lf 139100906021037) (lf 12987084341976316444752) (lf 3457387)) (node (lf 1482921) (lf 8560262142083443769480) (lf 139104396091597) (lf 128653061865496))) (node (node (node (lf 918828892453707914) (lf 1876035) (lf 918828892453707914) (lf 918828892453707914)) (lf 26941189316623) (lf 679955) (lf 3293443)) (node (lf 5838675991) (lf 12282282134) (lf 136903762026649) (lf 3227973)) (node (lf 8117288054694580748428) (lf 1441222253529661472) (lf 1876069) (lf 3342709)) (node (lf 100617059377319) (lf 5436448843) (lf 16175177937) (lf 128653330300956)))) (node (node (node (node (lf 2617434119) (lf 1966243) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 44535523139655) (lf 139104933028053)) (node (node (lf 927837190347636870) (lf 136353804124246) (lf 927837190347636870) (lf 927837190347636870)) (lf 1080961229026328744) (lf 16443482325) (lf 3522847)) (node (lf 84628054252200188107210760) (lf 1414163272303001626) (lf 6510321741) (lf 3490135)) (node (lf 6509830169) (lf 56630151012359) (lf 66527500754985) (lf 85771570872336))) (node (node (node (lf 110512261177481) (lf 136351119769646) (lf 110512261177481) (lf 110512261177481)) (lf 102816082649227) (lf 12396576851988690042896) (lf 16712106200)) (node (node (lf 1812127763) (lf 16644874360) (lf 1812127763) (lf 1812127763)) (lf 819754100241744018) (lf 972895731106496662) (lf 3506479)) (node (lf 237595) (lf 8389107771) (lf 123709890863261) (lf 3162467)) (node (lf 352291) (lf 5973352521) (lf 1630362445917470762) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 117660227125306) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 8265082710607389065360) (lf 3129472)) (node (lf 7748434236364146507923) (lf 1499191) (lf 66526963769369) (lf 3506491)) (node (lf 1286173) (lf 1135011022429913260) (lf 123709890961617) (lf 3244397)) (node (lf 1876149) (lf 7181295691) (lf 8855504637150434525356) (lf 10469269532))) (node (node (node (lf 43431850270727) (lf 16912449603) (lf 43431850270727) (lf 43431850270727)) (lf 1360113478899384334) (lf 1744981) (lf 3449251)) (node (lf 47832446984211) (lf 3825655833) (lf 136903761928345) (lf 3211591)) (node (lf 8117414157133615890572) (lf 680003) (lf 958565) (lf 3449251)) (node (lf 127005875364007) (lf 7315529805) (lf 132507057856721) (lf 11677319203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23661bd83810b19 0x236e0de81c30b1d 0x1a5246ec3cd0721 0x137c3ea46958f22) (w 0x23863c886e691bf 0x234c45584df0fb1 0x23960a6818891c7 0x1bba473c86d034a)) (q (w 0x23a61bc86ef8d0a 0x237e46488df114d 0x1df2475c1390661 0x53443048ed8efe) (w 0x23c6277839091df 0x157235cc7910d71 0x53443348f3834a 0x23de34a873491eb))) (q (q (w 0x1a1e343878f0cbd 0x1df633f877d0c69 0x1cd447cc7910f1d 0x157447ec65f11f7) (w 0x1b663c886d891ff 0x164c480c6810e89 0x23e647c877a9207 0x1a7a482c40711b9)) (q (w 0x7b413d49078d0a 0x242e0fe82f69213 0x1fe2486c1390665 0x1e6432f490f8a46) (w 0x197c342879a9223 0x239234fc69f1227 0xcf43fc4915820a 0x246607782f4922f)))) (q (q (q (w 0x69448dc14d0315 0x247e116827c923b 0x24860d281a10f5d 0xb9a363c7830d8d) (w 0xcfc1b949238602 0xf141e684c0924b 0x23ae19b88ea924f 0x24a612e82610cad)) (q (w 0x190a495c6d90dcd 0x1e2c39b492d89e2 0x11c425a492f8f12 0x24ce1ac83309263) (w 0x1ce249ac80f0025 0x1bb637687398e76 0x1e5c386c7670e19 0x24e622a856a926f))) (q (q (w 0x1afc387c73b0e1d 0x19fe33f86d08d7f 0x1ba2368c8f70ab5 0x1c8a49dc7890f16) (w 0x24f639a87238f22 0x1b6a49fc6830dbd 0x24fc39546db8f16 0x25063358860927f)) (q (w 0x1e1a4a1c665115d 0x209c00949458e46 0x204e4098012928f 0x1bea403c8070025) (w 0x252635583830cf6 0x14f429c84450721 0x197a4a5c5670ad6 0x11042b447958f2a))))) (q (q (q (q (w 0x13ec27a83910a7a 0x244c36a494d9296 0x14f429c83909227 0x23c627288f0929f) (w 0x1af2376c6ed06ed 0x1bac13f89518d02 0x56c00681588dd7 0x56e220839082b3)) (q (w 0x1952369c6830da5 0x1c6a4a9c5850b0e 0x255634c871b8efe 0x1e4438b49578966) (w 0x256633f86988e2f 0x1e5a401c8030025 0x197c35e895b8ece 0x1b024afc27f12bb))) (q (q (w 0x258613f86c18d0a 0x227a4b1c71b0e15 0xbe24b2c8490602 0x133c42b496783fe) (w 0x1e224b4c84b1092 0x1a0c34e496b8f16 0x212c18088ac8d07 0x1b5c3c286a292db)) (q (w 0x253442c46d7839e 0x7824b7c84f108e 0xe0a407c897101e 0x161c32b49718de6) (w 0x209c0f049738b0a 0x19ec35548279186 0xb3437d867b839e 0x1da430742cd8706)))) (q (q (q (w 0x1b6c36746ab8cfa 0x25d6158831e8d9f 0x1cd4383c7910e0d 0x25de22a894e8f23) (w 0x1c644bcc78b0e49 0xe44227856492f7 0x190c30f85ab129e 0x19a444f497d8c7e)) (q (w 0x2606386869a92ff 0x169444c49838856 0x19a44564985913a 0x1a6c0c649878cd6) (w 0x632340c6bd0d02 0x1dfc38546bd92ae 0xcfc19e87fc8e17 0xddc470878e92af))) (q (q (w 0x23861a6878f8cbe 0x2626433833d0fe9 0x262e3f1834d1081 0xc3e45e86d7061d) (w 0x22a236bc80b0025 0xb5c076480b8ade 0x263e09f87ee931b 0x12f2340c68104fd)) (q (w 0x80a4c8c4e508f2 0xb641604203838a 0x265609e87f49327 0x1a743ccc73b0f31) (w 0x265e34f818c8d3b 0x26662c185870c79 0x42c4cdc2bd05e9 0x20c4267883e933b)))))) (q (q (q (q (q (w 0x1fbc29588ae933f 0x268e14683789343 0x2ba4d2c77f0ed5 0x192a4d3c05700ba) (w 0x24ec1ba49a98c2a 0x1dec31b493b8c96 0x26b637383749357 0x1a844d7c7830cd9)) (q (w 0x8bc4d8c1cf000a 0x1e2c3b449b3844e 0x26de1168280936b 0x1d063b4878b0e81) (w 0x19b6337866d0009 0x170a337c6150c1d 0x1e2c35d49b98ade 0x26f615882e89377))) (q (q (w 0x1f6a4dfc33706e9 0x20fa4e0c2ff0602 0x20a24e1c86d045a 0x1a1437049c58602) (w 0x1b860f685928d0b 0x15ce0e585810ae5 0xde24e3c6d90f0d 0xcdc32c49c98602)) (q (w 0x1b3c17349cb8c26 0x27362e886548d9f 0x1da24e7c49b0c4d 0x1d9c3ab47699376) (w 0x196c16d86549377 0x195416d862693a3 0x8b42e049d38cb6 0x275e3c5875293ab)))) (q (q (q (w 0x1d524ecc6010bbd 0x16f43b5c76b0efe 0x1a1418e49db8c16 0x19f43a989b893bb) (w 0x1d4e24f865a8cfb 0x2242381c7830e05 0x11242b249b98c2a 0x278614687b893bf)) (q (w 0xf1c1d949e3907a 0x11f24f2c4c3097a 0x1dfc3a149e78012 0xb401884c28eff) (w 0x27ae24c839093d3 0x27b601480310861 0xe424f7c49b0721 0xfca4f8c49b07aa))) (q (q (w 0x139c1c849f380c6 0xebc26149f589c2 0x27e627c839093ef 0x15ca4fdc2a505f1) (w 0x18d22b9c5c50bd2 0x75415045c589aa 0x166c32142a18546 0x27f6249847c8547)) (q (w 0x9f20adc44502b5 0x26bc37949ff92a2 0x26c2379c383000a 0x159a153c2a7055e) (w 0x4a4d7c4bd0926 0x36c23e41d183a2 0x280e22a83909403 0x1304502c49108f9))))) (q (q (q (q (w 0x28260158a078986 0x282e2b5840f0acd 0x24162b489050acd 0x159a4a4c949039d) (w 0x1952506c569079a 0x17dc1c88a0f8936 0x16c431d4a11889e 0x76401f83909427)) (q (w 0xec61e383b0807f 0x152a376c6ed0ab1 0x1e9a2a4c5490716 0x2ca2a5c8290102) (w 0x252250ac40f082e 0xc2c247840504b2 0x58c325864d060e 0x1a443c3837502c2))) (q (q (w 0x23dc2ac42598dce 0x3dc0c444058312 0x1a463c58696891f 0x23e632f88f90c69) (w 0x23f42ac4a178c2a 0x286e4bc87929433 0x148450ec65f0a26 0xf843794a1f8cc6)) (q (w 0x4fc12c4a2187b6 0x9663348197069a 0x1182511c4e90979 0xe1c2b28567036a) (w 0xc643084a258716 0x1a4439243198b86 0x11a623486f28d23 0x13d41c8472588e6)))) (q (q (q (w 0x13cc4fc4a2789f6 0x280e2278a0293f3 0x28a61ef813f0a2d 0x144c3ab87670e51) (w 0x1d9e1ef87578b86 0x28ae16c82db065d 0x62c47bc8f70ab9 0x28be09e8188945b)) (q (w 0x145a1d6c3ad0985 0x24f42ac4a318a42 0x1a740c5493d8a2a 0x28ce049869d8cbe) (w 0x1cac305873b0edd 0x19e43728704946b 0x1c7a382c00507ce 0xba2369c2e90da6))) (q (q (w 0x6324acc18912b2 0x62251bc4b112aa 0x10dc2ae48f791ee 0x197c3cc871e9473) (w 0x197a259c4b30f33 0x14d450c4a3b8f26 0x28fe1ac87e2947b 0x290629085231082)) (q (w 0x1e4a521c5211431 0x1e2632f87890f16 0x1bec1c1478b8c8e 0x1e4e09887c28df7) (w 0x1d1632f895b0e89 0x18ea4adc1130f85 0x1cec38f45ff8bfe 0x2916342879a8e3f))))))) (q (q (q (q (q (q (w 0x1b52523c65f0646 0xba43cd86d58de2 0xbc25e46f18cbe 0xecc25c4a498972) (w 0x13a431f4a4b9492 0x293e2748564949b 0xbcc17a802d0405 0x294e082818894a3)) (q (w 0x295620a84110ac9 0x27e452bc4950c7d 0x35c17a4a598722 0x29762d4864294b7) (w 0x18ea37bc6f70705 0x5341914a5f892a 0x86610c85b294c3 0xe0a531c14d0a2d))) (q (q (w 0x82c2d146f98df2 0x292a532c58d0b26 0x28fc4154a6789d2 0x1caa51fc14d027e) (w 0x291432f472b8e76 0xba608282e8948b 0x256a522ca45063d 0x1d0a4adc9c5061a)) (q (w 0x1954420470b8e16 0x156a3a1c51b0a42 0x148447dc65f11f6 0x197c50d8514938b) (w 0x29a61cd84269437 0x197a4e3c9c70c95 0x20c0c54937926e 0xbd401682f294d7)))) (q (q (q (w 0x20c4c1818a94db 0x10ac04187a494df 0x2632538c43308b6 0x72416040cf819e) (w 0x188e2c386228583 0x18a2313c5870c4d 0x72c2ba46298b0e 0xafe0e482be8397)) (q (w 0x1892122c1c70489 0x71c12345758b0e 0x177e2c285de848f 0x16d22d9c5830b65) (w 0x7244c945b58b06 0x26362c389f08c4b 0x8d24c9c587139d 0x15ec2d04235837e))) (q (q (w 0x23ce33588f28b43 0xf9a1d2c37b0749 0x6fc11b43e786fa 0x168e2bd85a2846f) (w 0xada30ec57f0c39 0x6f40f842b78382 0x173e2be85ce83e3 0x8ca2e6c57d0b99)) (q (w 0x6f40fa4233837e 0x7ce0de81f283eb 0xe821d1c37b0745 0x70c2b843a186f6) (w 0x264608689908ae3 0xc3a4e7c58513b1 0x14ec512430f9042 0x1c161be870493b3))))) (q (q (q (q (w 0x28824d9c1bf1365 0x157c50849f186fa 0x1bb633586ec9423 0x25f2392c37f0e49) (w 0x1994470497d9332 0x19de33b800491c3 0x1233cc6790009 0x19cc00246718ce2)) (q (w 0x1633a80048ce7 0x73a33ac6a1039d 0x1a940e746a18d46 0x1a9635381ce8d47) (w 0xe0a0e7c6a9039d 0x1e6c32f43838dea 0x197e3cb865e8d4f 0x1a4a347c73b0d1d))) (q (q (w 0x1e0c39f46938e76 0x1bd63c186fc8d53 0x1ab2345c7830d15 0x1e0c35946ad8f06) (w 0x19c63c286708d67 0xe0a350c7850d41 0x1de433943838f0a 0x1a8e3bc86a28ce7)) (q (w 0x1aba37bc7790ded 0x1d9438a46af8eca 0x1c563b2874e8dfb 0x1a92002c7650009) (w 0x1ccc33b46a58eca 0x1be639986f88cef 0x19e2366c6e50d99 0x71400946798dca)))) (q (q (q (w 0x71e0e38012838b 0x4a0e4c1c90025 0x206400941d383a6 0x1cce40f80128dcb) (w 0x4a39dc7e10025 0x1e8c009473f9046 0x2e00581e08027 0x782007c00f03c1)) (q (w 0xe042b840118022 0x16040e541e18af2 0x15c620889ce8397 0x28423a7c6651249) (w 0x198c521476588aa 0x1e0e33189c48ef3 0x146425a81870859 0x197c4bc871b0e1a))) (q (q (w 0x29a23c2ca3b0f2a 0x10cc224882f07be 0x9601282028f2f 0x1e6e007800b0391) (w 0x20f23d1c33d06e9 0x167c4a447e1889e 0x18412248198b3a 0xcc412e8244903f)) (q (w 0x97600680db066a 0x1452411c6870dcd 0x1e1c4bc864b11d6 0x62a475c6871476) (w 0x4fc52949258d22 0x273e4c0818a938b 0x1cac5144a11885a 0x9ac2ef4a219222)))))) (q (q (q (q (q (w 0x19e2521c659144b 0x29a60c6810301fa 0x28ea539c34b0cf5 0x14ac5144a7592f2) (w 0x29e6411837894ef 0x114453dc1b50ad1 0x84433d4a7d8a7e 0x2a06143837694ff)) (q (w 0x28fc04189cf0851 0x28fe09f848e939f 0x123a541c21505e5 0x1a0c0c44a858d3e) (w 0x1e243254a879222 0x185429d851b1316 0x20dc1c885391082 0x1fc1cf842a9317))) (q (q (w 0x2a2623b89f080ff 0x20fa545ca211075 0x1e5c41d498b9316 0x20e452588310bc2) (w 0x251428a47978892 0x11c409f8a1a928b 0x127c24c863e951b 0x262e4c588370722)) (q (w 0x2a163e1813f1509 0x1634289872b0e8d 0xdd23a3c3df0736 0x251432548239046) (w 0x191a1a2c3450286 0x25ac289860b0b72 0x2516386842c8b73 0x183a547c6070c95)))) (q (q (q (w 0x28ec47589b5054a 0x2a12548c82b11d7 0x2a160c88461036e 0x12ba549c4711435) (w 0x40c21289f109a6 0x1a0c543818b01fa 0x25e428c89110e3e 0x1f8c09f8a959476)) (q (w 0x25661588958952f 0x1e4a54cc0ef150d 0x159a3c9c95b061a 0xa9448c495b9316) (w 0x2a6e1868a169233 0x3dc488871f0961 0x13d454ec7c3098a 0x2a7e270883108e2))) (q (q (w 0x208a550c0f70961 0x27c2551c659066e 0x28da552c39d072a 0x2a9e26a80f70336) (w 0x182a554c6790ea1 0x2a8c4204aab936a 0xe4454f895a9547 0x6cc54b495b906e)) (q (w 0x20d426a87c3152f 0x2a5a54fc1910ffe 0x2a5e0c887ff106a 0x1dec1ba89cb0c69) (w 0x2a8439087170dde 0x1f0c1868a9b1082 0x6442388a9f152e 0x1a7254bc9df105e))))) (q (q (q (q (w 0x1f8c041869d827e 0x1d8254fc1910366 0x95e12b85cd0df2 0x262c4ef85e31495) (w 0x11fc54b883108ce 0x1d8641b83911316 0x1e944ef8a9f105d 0x29c254bc56508b6)) (q (w 0x1854319860b0b16 0x182c2b7883a94e3 0x196432d86130ba2 0xdd419b8a711082) (w 0x1b9c3bd89b50e1e 0x6443438a3b1222 0x2a7e2f1883894e3 0x2a5c3e1830d14e2))) (q (q (w 0x277c41785650ec2 0x26ec38e47619316 0xe6c2b784af0b7a 0x2a8a538c47107be) (w 0x2a5e3e1830d1536 0x1d8426284f50936 0xe4441e895b0322 0x1d8641f898b106e)) (q (w 0x29aa550c083154d 0x14ac1a24aa38d3e 0x2a9e152860c868b 0x190a556c6130c7d) (w 0x17842304aaf8b4a 0x11c45554ab18aca 0x299c3cb88310e12 0x18ec2b78613092a)))) (q (q (q (w 0x11842f185fb1072 0x20dc1c884f30aca 0x297e2fd8a5e8f2f 0x1f8c5338a851061) (w 0x17842f481b514b2 0x262c2b2895b1562 0x1d8441b839109e6 0x299e30f863e94b3)) (q (w 0x6d43958a770fc5 0x1d844c587971222 0x28923cbc82f12b6 0x187c32a86590bfe) (w 0x262c2b287971082 0x20dc1c8876109e6 0xe8a2ffca591076 0x20f23cbc6790e02))) (q (q (w 0x13cc4c585ff13be 0x17fe41b83910ec2 0x187c3b0ca430ca9 0x262e23384bc92b7) (w 0x1bc2512c33f0f1d 0x14ac28a4a438562 0x37452d4a59827e 0x20f42f08a8a94b7)) (q (w 0x17fc28d853f0fc6 0xb6c32d4a85905e 0x1f863f085fe9517 0x6cc3d28aa10f85) (w 0x149c28a4aa1836a 0x4fc51d8a9512f2 0x2a5616d86268a4f 0x11c455085270fc5)))))))) (q (q (q (q (q (q (q (w 0x1f842b245279062 0xa941984a85950a 0x26943934aa18272 0x28d651a85129563) (w 0x5fc0bd80cd01d5 0x18541a28a909567 0xd1629f87e30a36 0x2a462758a9b0f85)) (q (w 0x13141a284711062 0xd143f08568868b 0x28721a2c83f0bfe 0x2a5432d47e187be) (w 0x10442b44a1d8caa 0x20dc4e985ff0a7a 0x21042ff853d0716 0x173a1a2ca85068a))) (q (q (w 0x170c54ac5bd049e 0x146c520865a9537 0x144c20f85569483 0x1c6c4bc8739095e) (w 0x2ad63ca8a3b1222 0x2a7a1d2c01d0749 0xf7c2e385bd0ade 0x168255bc5d11076)) (q (w 0x2ae647c86310426 0x1e54476856f0c0a 0x1bdc3a6875f1536 0xf7c3f0846d0706) (w 0x16f254dca3b13ae 0x2af61ef8abb8ade 0x2afe2e385d11076 0xdd255ac4711569)))) (q (q (q (w 0x196c25183370f26 0x146c41f8743143a 0x150c2a283908e87 0x10a40c1855a8a87) (w 0x25e438787390a2e 0x60e1ef8a3b1222 0x283a3c9c67b0ec5 0x2b0650e8a0f8932)) (q (w 0xe92561c3190a31 0xe0c21484270dfe 0x14621c1c4db0aa2 0x2b1623883a5829a) (w 0x155c21b84351535 0x2b1e0d783749537 0x11f2564c6150f15 0x35e26084b901ae))) (q (q (w 0x20ec565c5e11079 0x17363af85cc959b 0x52c216808f0cf1 0x1ffc41684b90726) (w 0x1cac1ef85170e1e 0x1f8423b84671222 0x2b340c184350df6 0x13144cf84db09ae)) (q (w 0x60e41f882d106a 0xb2c10985cb039d 0x1be431886470c96 0x2a6c2368615142e) (w 0x10d42f0883b0fc2 0x25ac0c18557086e 0x1e5451d873911da 0x1ffc41688351222))))) (q (q (q (q (w 0xe0a0c1c83d107e 0x174455f883b07be 0x147428f882d106a 0xe0e26785211082) (w 0x20ac3d280831239 0x21043a18a410362 0x131429187e30a42 0x137c3e18553133e)) (q (w 0x1bbc4eb8383107e 0x1a9c51d86830e1e 0x20f40c1883f1222 0x154e55b88408707) (w 0xe1c50784951495 0x154c2f189d30caa 0x154e420841d106e 0x11c4257839b153d))) (q (q (w 0x1c7c4eb85531062 0x148428d89111476 0x60e1c1883d0306 0x109a1c1c1130981) (w 0xada2a9c3fd07f2 0xfe42de455785c6 0x24bc2ac47438806 0xd5c122492f8c96)) (q (w 0xb5415f4245866a 0x6224cfc3350666 0x5541994a9b8da2 0x15a255bc243153f) (w 0xf7c1d24abf9406 0x28ec4bc8471159f 0x20ac4188acb1076 0x2b4e2e3860295a3)))) (q (q (q (w 0x23841b182870c92 0x23e40d9859b0fc6 0x64426285070c62 0x185441b8abf0aca) (w 0x17fc227838b107e 0x28ec4b5879511da 0x146c23887e08a0f 0x20cc2f0883b0a0e)) (q (w 0x2a5a283c8310306 0x15940c884c509f6 0xe1c41f8837157e 0x2a5e0c1883308aa) (w 0x11c454b851b11d5 0x188c41f86151062 0x21045688507070e 0x188e1cd84ae8a0f))) (q (q (w 0x962475c62f0c95 0x37412e42598a56 0x141e283883c84bb 0x14ae55f84e10acd) (w 0x17fa548c4c51521 0x20f42b28455089e 0x60c41985071522 0x35a22ac83f1082)) (q (w 0x24e2548c387078a 0x35a54bc34509ce 0x2b4a568c3870756 0x191c1438ad38b36) (w 0x23b44b583790c66 0x1a9c3ca8a3b0dde 0x15340d987c3061a 0x158c5428385070e)))))) (q (q (q (q (q (w 0x107454b81910ac2 0x18540c188330a0e 0x141e28d883f1082 0x20f22a6ca910ad5) (w 0x262a22ac4550a0e 0x119c307450781de 0xd12542c2a50ac7 0x139c2a64345941a)) (q (w 0x15043f18a8d1062 0x20dc1a2851b129e 0x60c4198455083a 0x20dc2eb89d2868b) (w 0x17fc41e838b08aa 0x149a2a6c1831066 0x60c41987ff106a 0xd161a28191107e))) (q (q (w 0xd142738a910ac9 0xd160c188330a9a 0x15043f1851b1441 0x11540c18833068a) (w 0x32c0764183959a 0xdd2065c135026e 0x8d21a2c8f91396 0x195222ac6a30d6a)) (q (w 0x131431f45278bae 0x11d407e84b48a9b 0x13b4271839088eb 0x13fc27b83908fc7) (w 0x126420788dc89ef 0x274e2d586429397 0x18fa510c5a70c85 0xcfc1ba4a8d8c52)))) (q (q (q (w 0x13042ca82f6952f 0x17541ab865a959b 0x18841a9865895ab 0xccc06c82be95af) (w 0x26943054ad9865e 0x2b762b78adb8f2a 0x2b7e08a82bd05f1 0x18a2570caaf0305)) (q (w 0xd7432d42db85b6 0x2b8441e4ae38baa 0x2b962d6864295c3 0x17fa573c03b0269) (w 0x18a2574c3870716 0x18fa575c5b303ae 0x190c0c14aed8c42 0x13c2e486f295df))) (q (q (w 0x170c2de839f072e 0x169441c856f0b1a 0x1dfc4eb8a31107a 0x28ec23684770e56) (w 0x20d43f089110f2a 0xf7c0c187ff105a 0x2bbc2cd85211076 0x2bc656588331082)) (q (w 0x2bce0c185a51079 0x2b0c11884770cf1 0x147452086fb1056 0x1ffc41688350a3e) (w 0x20ae2de85c70b86 0x19dc35b814d0465 0x1f8428b8477009e 0xe7c1cb824f1056))))) (q (q (q (q (w 0x15bc2c685c30b7a 0x26944eb8af31072 0x1e5451d872b0efe 0xf7c3ff882d1222) (w 0x2bc44198acb1076 0x20c23ffcaef0b36 0x20d61c9839b01ae 0x20d4151c2a30b19)) (q (w 0x20e42b787950efe 0x60c565883b15c2 0x2a223ffc7ff15d2 0x6bc3bc483588da) (w 0x2ad441884f10f86 0x14843ff84c50306 0x2a262f1883c9483 0x1562520ca411065))) (q (q (w 0x11c43114ab5835e 0x1cd455a88329587 0x20c427887c30d0e 0x20e4488871f1586) (w 0x60c3ff84c51512 0xe7c1cb882a956b 0x20aa570c56f07be 0x10b42c984370036)) (q (w 0x210455a8ae1084e 0x20ec1ef856f1482 0x1dfc4d289d71596 0x1e5451d870f0e56) (w 0x20cc54488391222 0x11c427e8a9c9057 0x60c41584e91062 0x1e6456141838ffe)))) (q (q (q (w 0x1ffe4d287948f33 0x1962415c29b0c05 0x176432b4a4184d6 0x12c40c085149513) (w 0x2ad62b7858c953b 0x20bc565c5e51079 0x53428a41838306 0xa4c35086c295c3)) (q (w 0x2ba624a83908d87 0xf9a577ca6701ad 0x18721f3c9710e06 0x1c0e30586110592) (w 0xe8a4adc95b0721 0xe8e25884af0042 0x2bc61c885d31439 0x2bce1c383a701ad))) (q (q (w 0x151a06fc0e301bd 0x7a42c740e3870e 0x4140c641e98b3e 0x2bde20489ea95eb) (w 0x2be6488872b0a2d 0x2bee1c2838b0a01 0x184257ec6c9056d 0x1be43ba4aff854a)) (q (w 0x36c06983ac9603 0x2c0e38f876e875b 0x2c161c585d71439 0xe42381cb010e05) (w 0xe2c2ef4b018822 0x2c2623884b0960f 0x28da585c471095d 0xc8251bc0f708e2))))))) (q (q (q (q (q (q (w 0x253c5784b0d927e 0xadc36686fa95e3 0x18f2588c2c9161f 0x19ac4194b138936) (w 0x2c5633281829067 0x15ac2b484f9129d 0x2c66327863a962f 0x1d6258dc669107d)) (q (w 0x249453b47598e1e 0x2aac38c4925827e 0x1954561856f0c26 0x17842eb88391076) (w 0x20c4238883d0bc6 0x2c5c4fc84e90ac2 0x131458a8841106e 0x158458d81828ac3))) (q (q (w 0x158641781831066 0x21042b0897d1079 0x2c6c0c18833162a 0x1a1419045618306) (w 0x20dc3b2883c9073 0xbaa555cb151082 0x6444e74b1b8daa 0x1e9432d83df0ace)) (q (w 0x116c2fb883b0a72 0x2aac41e85e11406 0x15842198b151082 0x60c41b882f1066) (w 0x11044fc41839596 0x1e9613386568ac3 0x18f4419c49b0c51 0x20ee0a18514906f)))) (q (q (q (w 0x1632420c3af0981 0xd643f246058c0a 0x273e290852310b2 0xb32555c23f0665) (w 0x83412984010916 0x215a0b0c16302c2 0x185442b4163861a 0x5140a4867884a7)) (q (w 0xc1c1a48374859b 0xdd4167864a8803 0xa2c33a42cf8692 0x52c33b448b8512) (w 0x14ec1c84acb828e 0xffc2e74b158a7e 0xce41828374963b 0xa2414581ce963f))) (q (q (w 0xccc16a83349643 0x44007880285ab 0x1c12401c00b109e 0x3dc35e4b23809a) (w 0x14141c385088d7b 0x142642788028a0b 0x2c22401c44b0ad1 0x29f45134b258e3e)) (q (w 0x2ca60a98178964f 0x2ca2595c66b1221 0x3340bf40e581ca 0x3641974b2982f6) (w 0x1c5c5844b2d8666 0x4fc0c547178e6a 0x2cc60f1827e965f 0x2bae3218aeb0c7d))))) (q (q (q (q (w 0x1902599c5c70b7d 0x1b0459846418c26 0x2cd616c82be9663 0x7223a0c7410c19) (w 0x172c3244b3781aa 0x2cee12689b09673 0xb9a59ec1ff05ed 0x8b413d4b3f8562)) (q (w 0x2d0e07081309683 0xebc4fb84910981 0x1b3e367831e875f 0x80c0eb82c105e9) (w 0x79c4d84b4585ee 0xac430741e783de 0x2d26360827a968f 0x2d2e1c085791361))) (q (q (w 0x2d3617382730639 0xcc216dc65305b5 0x14ec0ad4245848a 0x2bdc2b44b4f8ad6) (w 0x2d4e2ee865a96a3 0x27ea5aac561162d 0xf241da49fb83c6 0x2d661e383b496af)) (q (w 0x1eaa5adc56f0c19 0x10aa5aec0930102 0x24c4cb4b5f8736 0x2d8e08284b096c3) (w 0x2d9642e813d0fd5 0x2d9e435813d0ff1 0x10b25b4c13f0ff1 0x2dae44688c70736)))) (q (q (q (w 0xcfc4eec9dd0d4d 0x8cc33b86b696db 0xcb615f832c96df 0x196c32b849f0c4d) (w 0x2dce1ab8ad896e3 0x4ba3a9c7530c4d 0x17a40e540398072 0xe1c23e4b758b32)) (q (w 0x15d25bbc4c10766 0x10e444645758ea6 0x148429187fc8ea7 0x2dde5028b7696f3) (w 0x109a5bdc5f113c9 0xf7c2144b7d87be 0x15a4209817e96ff 0x25143944b818a7e))) (q (q (w 0xcd24a2c5130726 0x11f425e4b83966e 0x2e1e1cd8846970b 0xcca5c4c56f10a1) (w 0xf6c3924b8b84b6 0x10542ef43e187c2 0x26865bc89a0971b 0x2e3632b8b8d0cb1)) (q (w 0xe425c7c4c50acd 0x151a5c8c45108ae 0x127c2a1840f129e 0x18fc1e982188a8f) (w 0x8643214b938c7a 0x2e4c314849b070e 0x118c1c28464972b 0x119601e812e88c7)))))) (q (q (q (q (q (w 0x155e16280c10aad 0x17462e88a8b1399 0x196a545c5ab0c05 0x16d22a3c6570a8e) (w 0x195a2dac6030bc6 0x15925cbc62106a6 0xf7c28b4b999406 0x2e7622c83909737)) (q (w 0x16325cfc28711d1 0x241d9470b8e16 0x16fa5d0c47d01ae 0x1afc13f4ba3845a) (w 0x2e962d383908d7f 0x19724a1c66b1285 0x16ca5d3c54306ba 0x197a5d4c5e50bde))) (q (q (w 0x2be2481c56f1206 0x13543e74af98286 0x13444564bab899e 0x1f325d5cbab0fb6) (w 0x11825d6c89309be 0x14625d7c3870716 0x2eb444f4bb188e2 0xf245254bab9756)) (q (w 0x125423e4bad8972 0xbcc06a82c09767 0x177c32e4bb585ee 0x10a5dbc38b0a72) (w 0x106403a404387a2 0x5e40bf865b00aa 0xe1451389389773 0x112422d8b5c9777)))) (q (q (q (w 0x2c245818610977b 0xf243214b0388e2 0x2e065c08a26977f 0x15aa03bc05900ed) (w 0x39c09b4bc193ea 0x2f1604988469787 0x2f1e37d80870cf1 0x15c25e4c4f71785)) (q (w 0x127c16d457184ce 0x27f606d89fc85b7 0x39210cc5830431 0x443cd40e586a2) (w 0x26a633089a88f37 0x28fa548c3cd1521 0x19842004a3f8326 0x2d2e0e18b4a8803))) (q (q (w 0xf9a563c66b158d 0x6fc5b743e786fa 0x2e4e4cc8b9296df 0x2f225d3c1dd174d) (w 0x198450b4bc983be 0x24ee332893a942f 0x79a167c665059d 0x15ec40c41e7837a)) (q (w 0x2dee2f98b7a9033 0x2db2512c6651449 0x9842ef4b6d8cca 0x19cc34480948bbf) (w 0x2f362b7858e9797 0x27925e7c39b0b21 0x241014bd188ce 0xe6c46542c18582))))) (q (q (q (q (w 0x11842b24bd39122 0x2f561c3838b0926 0x1cfa5ebc0e702fd 0x22fc005800f0022) (w 0x2f6658488928e7f 0x22825edc3df0a31 0xf7c2e14bdd8c2a 0x2f8624a84bc97bf)) (q (w 0x2f325f1c00902ad 0x20dc3214be58b36 0x2f9e0698330906f 0x196a5f4c11305e9) (w 0x11c43054beb8bb2 0x17642ba8a8897db 0x2a2622786028aeb 0xcba5f7c07304dd))) (q (q (w 0x1e6a5f8c5bf0446 0x12543144bf38572 0x2fde30a88d497eb 0x55a371c6a50dc5) (w 0x2fe6596833300c6 0x2baa5fdc0f71611 0x3cc33c4bfd893e 0xccc1aa8bf297ff)) (q (w 0x2fcc17a4c01866a 0x27aa601c02d03f2 0x27ae25e84c3078e 0x2e345b88b070c4d) (w 0xa401382f6960f 0xf3c1e68642980b 0x301e1d48430879f 0x302627484fd0231)))) (q (q (q (w 0x163a605c2b90c51 0x34c17a47418e82 0x2c1c1338b70981b 0x1d1e2388746981f) (w 0xbca608c11505e9 0x7ec5f94c1383fe 0x2c1a60ac2f505ee 0x1e244d44c178572)) (q (w 0xd4c19847898cc2 0x2444387842c9833 0x307634f891a9837 0x71a60fc2391659) (w 0x1b5a610c0110016 0x221c008800f0016 0x22240f688468daf 0x2e8c3b5860c9847))) (q (q (w 0x3096158876b8ade 0x1da6306876904f5 0x220a48fc6c1123d 0x179c0c14c2787be) (w 0x91e1238bee9853 0x2fbe08280f50f99 0x30ae421822d10a5 0x1cee39d85231025)) (q (w 0x3c008800b1025 0x5e402a8074985b 0x199c47f407582fe 0x53409f87e6985f) (w 0x1f1407b88489863 0x2dfc4234c3397de 0x3c0094c3590a6 0x30b64528c2c8027))))))))) (q (q (q (q (q (q (q (q (w 0x3c008800b0dc9 0x7b459f4c379166 0x1a060f686809873 0x1a9a61dc2a514a1) (w 0x7b44644b499692 0x24c2164c3d90ae 0xbaa620c39b187f 0x12c59d4c43820a)) (q (w 0xbb2622c27f04f6 0x18844c342af855e 0x24c4414c479286 0x312e1e185a09893) (w 0x19da626c19d0f9d 0x11c45a34c4f810e 0x1536309854c968f 0x31462c385830c75))) (q (q (w 0x10a41cd83df1189 0x19a44694c538856 0x2c410d829e98ab 0x6743ea4c57816a) (w 0x316e1808a7898b3 0x2562586cb0d0a2d 0x62a62ec8491866 0x14b437c4c5f8102)) (q (w 0x318e1868ac698c3 0x1bea539c34914e5 0x28e2632c5310a5a 0x14c46304a3989b6) (w 0x319e08782f698c3 0xaec1984c698402 0x31b60a9893498d7 0x16fa637c96506f1)))) (q (q (q (w 0x23ac50c4c719376 0x1a1c4d686870f0e 0x26b60a4866c91d7 0x1732639c4fd0c7d) (w 0x3bc4cb45cd8d46 0x20e641c86a698eb 0x15aa63bc1a51045 0x5345224c798896)) (q (w 0xac419f866518f7 0x2c9c63c4c7d9092 0x159c29d8b90964f 0x29f45138c7f8ad6) (w 0x320e3d687ed1903 0x1bc4373818106e9 0x224a642c687148a 0x6940d081971906))) (q (q (w 0x6743e688970322 0x321e0f182849907 0x289a644c1010cd9 0x29ac4404c8b8882) (w 0x4dc070811a991b 0x175c4fc4c8f826a 0x324e291883a9923 0x2272242c4850c39)) (q (w 0xac442f4c958bce 0x184c2b14c979092 0x31760a68c5c8ac7 0x13f430f8b910ad9) (w 0x2afc27985669933 0x32760a88a469937 0x2e4264fc49d02fd 0x32862b3856909ea))))) (q (q (q (q (w 0x2392651c2b11489 0x4040c64ca5920e 0x217c63e88a0994f 0x164c1de85a298fb) (w 0x7941734ca98b1e 0x5144d643038606 0x3222655c675135b 0x14843254c8981f6)) (q (w 0x277611689dc995b 0x15a42b5853f13f1 0x1a9c36a8c388a7f 0x32be2f0889c9873) (w 0x32ce4ee8cb19136 0x2124449866b0562 0x32d664a883110be 0x121630684850c21))) (q (q (w 0x19ec354877703c2 0x32de17e82fb0cea 0x327261cc66b1871 0x184406186770456) (w 0x291a64eca3b136a 0x32740f0822d135a 0x7ac0e786750d52 0x1bc436a8b3f0606)) (q (w 0x21cc61c82b10d4e 0x20c4424880d112a 0xcec449866b192a 0x227c42f8cb50672) (w 0x123449e430392ca 0x30c307861d0912 0x8ac18b80190cee 0x19ec13d827f0eee)))) (q (q (q (w 0xbf41b28363039e 0x1b541588b3f05da 0x28ec35389b50d82 0x203444a887303da) (w 0xcec449866b0c8a 0x32da244c62b0672 0xcec17383631682 0x53c33b461d8562)) (q (w 0x7841168a4702a2 0x19ec3548777090a 0x7ac0f281cf0cea 0x26d436086d50c3a) (w 0x12241588a3b0d4e 0x1914406889510e6 0xce419d88930cd6 0x217c65a83030c56))) (q (q (w 0x31f464a88311092 0x12260468c4e8607 0x19da30ec22504f5 0x244c491493d8292) (w 0x19a464b8cb29227 0x217c64a8831113e 0x1ffe3ff860c9683 0x29ea61ccc890ce9)) (q (w 0x19a44894a7b88b6 0x291c05f893c9227 0x73c40688730de2 0x8b448981eb03ca) (w 0xcec19c8c971962 0x22544b286691682 0x20c4424885f101a 0x63a489c89f192a)))))) (q (q (q (q (q (w 0x178444d469f8d3e 0x24f636d8323045a 0x1a7c11582251871 0x203444a8873148e) (w 0x32125a0c8810126 0x7945a04c398562 0x1a9c36a8b3f029a 0xac444b81b3129a)) (q (w 0x313c61986f0989f 0x30e419e83390fda 0x226261cc8490562 0x53436781ed0bc6) (w 0x3172367c89d0562 0x15b2627c7cd033a 0x15040d9818b177a 0xda449e87ed0d2e))) (q (q (w 0x13f40a686cf067a 0xac461c889d189e 0xcf452243699092 0x2d044a681b30fda) (w 0x53442482b1112e 0x122411281ce8d9f 0x62c17280fb04f6 0x1b7c4a886830312)) (q (w 0xd9c1b689750dba 0x1f340a686cf06de 0xda417e82fb05fe 0x217c406889510e6) (w 0x31f464a88311092 0x159a112c9130606 0x19ac63b4303929e 0xda62298b9c86cf)))) (q (q (q (w 0xdb614e829b101d 0xdbe5c982d91729 0x2a1a367c56f0c21 0x42c49a46dd9232) (w 0x244e65286a68dbf 0x173a3c9c7930b9d 0x1d8c2e7491987f6 0x2e8c2e1867b07f6)) (q (w 0x2d0619b878e927b 0x2e7651d89d70b85 0x19ec61cc7511951 0x3176049891a989f) (w 0xbda63bc4891641 0xf7c4ea4c7d81de 0x1b7636e8c7a93ab 0x31f263dc9f90acd))) (q (q (w 0x196a63ec18d03c6 0x19f434b4c858a82 0x220444c83df18ba 0x226c2f285e3045a) (w 0x32544188caf113a 0x6dc650467d90be 0x19f6641867c992f 0x235a64ec3010fc9)) (q (w 0x14842ac4ca18a42 0x272614689c8994b 0x2a7a657c4710c1d 0x5546004a9f847e) (w 0x32ce03c89969963 0x2ca65ac6771641 0x26842ac4a819502 0x16b442a48fd91fa))))) (q (q (q (q (w 0xa441bc4cb78a12 0xd3e371834e9973 0xd3a371c4c51611 0x25ac6564cbb858e) (w 0x1b8265ec3770dd2 0xbec33a4cbf8736 0x330e2d886429983 0x1ee2662c4cf1431)) (q (w 0x4fc2024cc78ea6 0x127e24f8c0a880b 0x1f12664c2db0c7d 0x6320b1c9c102c6) (w 0x332e07b89c18126 0x32ba610c00f1841 0x333651d8caf936a 0x2c22657c613195d))) (q (q (w 0x1452667c6990e36 0x106a668c72b0952 0x2043dc4cd38866 0xe442eb865a99ab) (w 0x7b44af4cd78a86 0xfdc0468bc692bf 0x145c59784770902 0x25e41df89070a2a)) (q (w 0x28ec47d86a71432 0x1fb45e3c13f0a46 0xa6c14e879a99b3 0x21ec40d8bc699b7) (w 0x2a1a66ec7f7116a 0x334650c891119a2 0x12c2202c5230809 0x2864543871f0a1e)))) (q (q (q (w 0xd5c5f54cdf9222 0x7160e282f299c3 0x33606684a301d9 0x55a067c4a3019d) (w 0x19b43ae40ed80b6 0x33964e9854299c7 0x14be299852f0df5 0x14ce1998b2d02ad)) (q (w 0x224a673c3470cf5 0x2cc417b4ce98cd6 0x33ae4838b2e9663 0x2d7a668c14d19a1) (w 0x2a1a35fc1ed0d7e 0x2cc2676cb6116ca 0x265c3538b3181de 0x2fae1ae8bea99df))) (q (q (w 0x33be146808119dd 0x246a678c22d1071 0x289441c868304ea 0x33ce0a6833f1222) (w 0x33d62bf857b0c61 0xc1c185833b039d 0xc5c13e4cf78df2 0x33e62198428862f)) (q (w 0x95a67dc1470de5 0x95e323864b07fe 0x23ec4bc83f70a2d 0xcca323c51f1476) (w 0x203466c4cfd8476 0x31b266cc873112a 0x10cc0584c6d82aa 0x3406037817a99ff))))))) (q (q (q (q (q (q (w 0x30625f1c00717c5 0x319260cc00f17e6 0x440094d0394e6 0x33c09b40138016) (w 0x34163bc8858819f 0x5da683c14d1085 0xd746804d0980e2 0x7160e481c49a03)) (q (w 0x95a4e1c9c3119d 0x16b449642578c2a 0x22e443e8cb49a17 0x1a3634681089a1b) (w 0xa024aec95d0501 0x4c2687c1bf037a 0xdf45084d1181ce 0x19946794d1386f6))) (q (q (w 0x345603380b099e7 0x20d628b88350a29 0x232a5e7c1ed179d 0xe6c2c94d178a42) (w 0x346e02586769a33 0x203a68ec9cb02ed 0x32743fd4d1f86a2 0x211c180888e993b)) (q (w 0x1424180873e9a43 0x349607481309a47 0x23fa693c75f0b9d 0x1cca694c4cd086e) (w 0x34ae007800b0022 0x34b615884710c21 0x207445c887d1291 0x9610b80249293)))) (q (q (q (w 0x2d3210bc52111a1 0x1a40574b4d8562 0x2ba034c12909ee 0x185456d4d2f84ce) (w 0x10dc0f784689a63 0x240c25783e307ba 0x133c6208b5f08ea 0x1c6c32f870d0736)) (q (w 0x191c37d43dd8f2a 0x2340c281870cf2 0x8b45304469810e 0x29860cc8bc688eb) (w 0x2a72699c5231451 0xf9428c4a9d88e2 0x96c6104d358296 0x21a469987e69a6f))) (q (q (w 0x34ee0f68bcc9a73 0x34f64458ac31189 0x1f9269fc56f17bd 0x211c429885914ee) (w 0x350609e818a94ef 0x34cc0cc8ceb0e59 0x6640d1879e99d7 0x350e33188d48347)) (q (w 0x3516435822d1199 0xbda6a3c09310b9 0x53441c4d49842a 0x353659787e69a97) (w 0x1de20cac1950fdd 0x3dc66f4d4f8332 0x6643df4cdf89a2 0x22ec6954d51833e))))) (q (q (q (q (w 0x354e1cd88c69a57 0x35563e584df111d 0x21b26abcc5d10d5 0x31f413f4d5989be) (w 0x4a63ec6c1120e 0x351c6a640138f66 0x35666ac87c69a9b 0x356e3ee84d11141)) (q (w 0x1faa62fcc5f0f59 0x2f743254d5d827e 0x2e6a6afc8a1113e 0x3aa348c18b0d22) (w 0x12860ba817b0942 0x279266fc19f19bd 0x358617b84c30062 0x21ba6b1c5ad0441))) (q (q (w 0xe2c2854d65829a 0x35a62d288369acf 0x23426b5ca1711a9 0x22326b6c86f045a) (w 0x13c0c54d6f96c2 0xc45a24d718502 0x234a6b9ca5b05ee 0xf4c5464d759ad6)) (q (w 0xae441b85b3070e 0x26ae34389aa8b67 0x351a546c14d1531 0x351e0c68189029a) (w 0x142a3d2c7a51719 0xf1e25e84c3078e 0x142e4c98be10c4d 0x2ed2018c0310405)))) (q (q (q (w 0x2d6a160ca510582 0x2f1a5f0c8cd17ee 0x35443e487c10fa2 0x79c5a44d778f7e) (w 0x22e45e387f89af3 0x22725e3c87d103a 0x27ca6bdc7d909a2 0xb7406649f38812)) (q (w 0x2f9e06a8be6819b 0x2f522bac1db0ae9 0x15f42e64bd58922 0x2c9e0d88b268b9b) (w 0x1e4a640c1b11901 0x70415347938afa 0x2e564cc8b94854f 0x2eea1b7c99906dd))) (q (q (w 0x199c51c4bbb8712 0x32b63318cac9473 0x316a4e4c6691391 0x6642024c5b8cd2) (w 0x1a60938068880b 0x231a6bec4390851 0x21ca5f0c8d317c2 0x17126bfc37b1616)) (q (w 0x1f64469889d17ee 0x25e44da85b88b8b 0x15cc2f583f08b73 0x360e26a88f89b03) (w 0x14ee29d8c9f0acd 0x2afe2b384f5157d 0x72264fc5f10305 0x133c43041c9857a)))))) (q (q (q (q (q (w 0x1457e485f90be 0x2f4c04186bc95fb 0x22843de87dd1122 0x68c0ca87ae8d7b) (w 0x15ac0218136832b 0x22bc26788a08087 0x64e0c987ee8347 0xa125eacbd508f9)) (q (w 0x8541604d859966 0x4f418f4d87976a 0x2e444fa89ae9b13 0x24c4b049af88a2) (w 0x262e262898a92c3 0x22aa541ca8314a1 0x362e469889d099e 0x20626c6c85f10d9))) (q (q (w 0x27ec2c94d8f8c32 0x130423383930c22 0xaf460849fb897a 0x36462b789fa9823) (w 0x6ea6b5c8e31ad5 0x364e05b80b300ce 0x1f1a6cac30d0fb1 0x36546b541af835e)) (q (w 0x6943bc4d6b8a9e 0x2a1417a4d9791aa 0x2fdc6c58113097a 0x35ac2a78a3b136a) (w 0x3642542cd97098a 0x14844974d6b8226 0xccc1ab8c18925f 0x365c11d8c189b2f)))) (q (q (q (w 0x22c453087f49833 0x305a530c81710f2 0xccc19882430476 0x42c0e38b82982f) (w 0xcc415e81c69707 0x44c36f41c78666 0x365e10182f68dbf 0x305e5e38359182d)) (q (w 0x60a1eec09307b9 0x2f1a60bca85182e 0x60c60b81c706b2 0x5545e34c17950a) (w 0x54c5e34d998306 0x60c60b8d990e66 0x6c40964bc7834a 0x12f433e4c1781c2))) (q (q (w 0x35e26ccc4c5099e 0xb1c060833b1a1a 0x23346a284750642 0x1a1445c887d103a) (w 0x3436435814d0d4e 0x2474446808d0bd6 0x21ac0c18d571226 0x2f1c4888683008e)) (q (w 0x119c6cc4d79918e 0x1fe44878c931432 0x18c41dc86049927 0x11a46cc859d185e) (w 0x298c28c851d08ce 0x191c68685b70e0a 0x534077808d010e 0x20746ab8913123a))))) (q (q (q (q (w 0x2ec43588b910fa 0x1cac34186870ef6 0x1ccc3ca877f1222 0x231c5e381831af2) (w 0x23946ac4469834a 0x712302c0ef0226 0x1a2c08447059822 0x2cbc54389710032)) (q (w 0x1a0c44a87ed0c8e 0xd640e341099222 0x298e06c8c0c8d17 0x2f1e2a78d8b1431) (w 0xbdc606c07918e9 0x7dc3c78287050a 0x8fc1998c19066e 0x2a36546886a98eb))) (q (q (w 0x21ac488872b1925 0x34a421e80949927 0x19e433986fb0d12 0x206204ac01901fa) (w 0x318c58f89ab0676 0x1a2634386e7061a 0x10f43c78cf706f1 0x28e34386e70146)) (q (w 0x2d407382971a55 0x19c0d881771a02 0x1a243ec80a30f72 0x30bc28d851d0866) (w 0x22e443e881d1432 0x16ec2c64cf780f2 0xcec19c82351032 0x3041c98a450646)))) (q (q (q (w 0x1adc33c84c10a32 0x366437c86fb08ce 0x131426b84db1b16 0x646498cf71a1b) (w 0x244c0a6891d0c8e 0x21f440e82710a9e 0x1cac34180471172 0x1dfc35386851222)) (q (w 0x22ec63a886b0f2a 0x231c45d8c75151a 0x1f645c182f0951b 0xd9c695830d03ee) (w 0xaf419b835306ae 0x1ccc2348a85038e 0x34ac01d8c1685e3 0x6c4680817906b6))) (q (q (w 0x28c3ec87b901c2 0x247428e80ef0d12 0x21f440e890f1226 0x146c48886831172) (w 0x2e0e50c8c2f07fa 0x644f8804d07cd 0x53448e86470a32 0x27ec233856f1226)) (q (w 0x238c6c586df1b32 0x131426784d709b6 0x1cac4da877f1706 0x244451d87950d06) (w 0x2ec45c881d0a9e 0x2a34178886b0e66 0xbc64638469150a 0x1dfc07784c51b21)))))))) (q (q (q (q (q (q (q (w 0x2a1c50c88cd136a 0x2f1c2f68a3b0f2a 0x231c2348155121e 0x2f5a1f3c2f10272) (w 0xa543c7800f066e 0x2c405a803b050e 0x28c3ec87b90362 0x146c28e84330d12)) (q (w 0x21f440e8a19185e 0x6468688bb1172 0x1a143bf80ef123a 0x2a1c32386830e56) (w 0x153c48886a70f2a 0x22e443e881d04e2 0x4e40ac886b008e 0x11a41f3805b00aa))) (q (q (w 0x362a051c2f1118e 0x28621f3c4c5097a 0x2ec236fc153121e 0x227404a88e3809a) (w 0x22e443e881d04e2 0x62c3958647150e 0x1f645f489110d06 0x2864617851d0d12)) (q (w 0x4e443e881d0c8e 0xf9c36f886b01b2 0x1ccc2a780d301b6 0x11a446382f10146) (w 0x73c00c8d1a812b 0x2560d280948147 0x1452178c0c30a31 0x24443958a191316)))) (q (q (q (w 0x11a604789f087cf 0xf9a04ac09511a5 0x19e21f3ca8701de 0x5f2344c6fb11c6) (w 0x243e31386df8946 0x1f7c1ee85e50fd5 0x23b42918d7f19ea 0x33742678a190e3e)) (q (w 0x3364488879514c2 0x1fcc63a43dd8306 0x68a48ec52316f2 0x22543f6825918ea) (w 0x136c4068873112e 0x1a1c48e8a19099e 0x9662f083dd0a9e 0xf760e081c30c21))) (q (q (w 0x3f41cc86fb0cf2 0x11c45848b0b0206 0x33d44d2871f1317 0x147c28e879511da) (w 0x2a1648887390ab2 0x40c07e83b90de5 0x2a1440b8b091616 0x23b467a8c2f0e3e)) (q (w 0x156428f851d0f2a 0x2cca542c9110e72 0xccc32d8a8d8446 0x226c450856f06b2) (w 0x35fc28d8a851132 0x1ce438f85590ef2 0x2a1651d89d71222 0x183423b83ff161d))))) (q (q (q (q (w 0x2f741a485b90f16 0x269451d8d5f0346 0x21cc34387870f2a 0x2a345b845b9912a) (w 0x30641ac833303ae 0x14842dc87828f17 0x226c2b7878b0346 0x135c26d8899112e)) (q (w 0x28ec4eb8a85099e 0x11c188854f05be 0x2a360d880b4950b 0x25412c85e11509) (w 0x171c56089fa84b3 0xf7c5b085bd01de 0x2de42b785e50fd6 0x35da542c51b0a46))) (q (q (w 0x286426284df1ad6 0x1dfc4d289d7150a 0x1e5451d8a6119ba 0x35ac3fb4a618306) (w 0x137c09f87bf0fea 0x247450c83e7098a 0x17843ca877f134a 0x96404a85e114c2)) (q (w 0x24762b7878a87cf 0x349a3c5c9530f15 0x16f42e186f7044e 0x179444883df1472) (w 0x1ce42b7878b10fe 0x1e2e51d89d71222 0x19c0eb890f0cb1 0x1edc43fcc1906b2)))) (q (q (q (w 0x243e28d88b7042e 0x22cc465887f0f69 0x147c677890f0f16 0x1de467a851b0a3a) (w 0x60c3ca88ed1432 0x2d842f28d548f17 0x15bc4fd80ef0226 0x13143ca89a50efe)) (q (w 0x234412b88fa90ff 0x21fc45a887b042e 0x136c26b86870f0e 0xd644b9891c84af) (w 0x1edc54687d690ff 0x2dc42fb85f910fe 0xcc402b805d0572 0x275c12b83590666))) (q (q (w 0x95e67784df1476 0x125c1aa849302f9 0x12f45738bf308fa 0x19c08981b105ea) (w 0x95c45988df0f6a 0x60c3c584c519de 0x96400680950a9e 0x179c04a425787ce)) (q (w 0x2542f0825704b3 0x2d846ae8a8684af 0x226c2b785b887cf 0x133c26b84db1132) (w 0x153c4d08a1911f6 0x1cec66289348f17 0x9143c5473b8a9e 0xc4416f873b057a)))))) (q (q (q (q (q (w 0xee430c8b0e8e77 0x12bc05d8adb0c22 0x232c4a3856f08e2 0x147428f82171142) (w 0x30bc3bc8d7f19ea 0x23b4488871f1432 0x23ea3c5c795134a 0x226c290856f0b72)) (q (w 0x135c26d81a31132 0x153c16f878b099e 0x16e623886ce8347 0xc4439d868b0345) (w 0x2542f082570e0a 0x351c0c141a384b2 0x3bc2f289110d06 0x95e04a800d168a))) (q (q (w 0x2ddc4f2468b8346 0x1c161858cb88d9f 0x2c42345c2590d15 0x2c2c3088adb0772) (w 0x2694488871f08e2 0x17944f2473b8f2a 0x19f43c5c11514b6 0x157428e851f0e76)) (q (w 0x1a1c39a82df0ab2 0x15bc05d885b10c6 0x1cee04a886710d2 0x13146c6860513f5) (w 0x2444341854f0e76 0x201c3ca89a50efe 0x153e43388690ade 0x11c469e8d351315)))) (q (q (q (w 0x1e544d2872b0bca 0x147c28e877b19ea 0x19f434387350ab2 0x254488871f1afe) (w 0xf8c28c473b8346 0x1bd433683a302a2 0x2c2c01083b912e2 0x11c446280bb1612)) (q (w 0x35fc39d88170dca 0x2444395871f0cfa 0x33d42ae868b0a9e 0x156428f851d0ef6) (w 0x5460d186870e6a 0x1a2c0a8878b0389 0x35cc6cc4151812a 0x133c33e86050982))) (q (q (w 0x24443418151098a 0x179c04a85e10346 0x8c41904151812a 0x1a1c37383448347) (w 0x71e55581c6868b 0xf5a1f1c4330c05 0x1fd201fc5af007e 0x148c6bf87ed1316)) (q (w 0x2694488871f0a3a 0x286447f83fd0f2a 0x2a642f286ce8a9f 0x1dec67a854f0c0b) (w 0x4e402381550d0e 0x298c0a88095038a 0x30c28a454f82a2 0x4242918a870e56))))) (q (q (q (q (w 0x42643987ed1222 0xb7c0e281550c0a 0x133c04a81510272 0x153c26d84d709be) (w 0x54c25e8108838b 0xb7c0e280d301b6 0x133c26281510272 0x153c26d84d709be)) (q (w 0x2542f3825681a7 0x298c069815102ba 0x2e7c39e40d382a2 0x5462388adc8213) (w 0x223a069c1a501a5 0x95e5b081c58bca 0x233c44783df1881 0x1c3c44f85e10bca))) (q (q (w 0x270226fc8c91222 0x179444786cf01de 0x1a0c0d2809509be 0x34c41f80d31222) (w 0x266a26fc0950bce 0x137c04a825701de 0x95e069883f034a 0x95c4368c5d0389)) (q (w 0x69404a89110d06 0x95e12c80d3107e 0x27da12cc19d0f95 0xebe1d7800908fa) (w 0x91226fc0091411 0x13a4628454f857a 0x1a2e2738af28c0b 0x12e2372c3cf08c1)))) (q (q (q (w 0xe9c4a7473b892a 0x1e2e5fe863e874f 0x248a403c1ed1245 0x6442b5483f8552) (w 0x215440388c690ff 0xe4c06b4807907a 0x243e1e284b891bf 0x235248ec8bb0721)) (q (w 0x9c26049478cc2 0x1984469402b8056 0x6840cb879e9317 0x27de0d288829343) (w 0x1efa4fdc1a51151 0x7b44ae4a09833a 0x10e43688a6a92bb 0x251e4a388d68da3))) (q (q (w 0x15aa504c1971411 0x1eaa52dc457036e 0x19a44474a618342 0x50c19e8b0c94c7) (w 0x22a43f78c27045a 0x6940cb87ee950b 0x384086812e951b 0x38e1c280e29533)) (q (w 0xde2555c4e7129d 0x19a446b4add82c6 0x262c4a34b0d8cca 0x262e52c87ea928f) (w 0x12f426084671289 0x2966275856a928b 0x2c3e21683df1199 0x292a588c66511a9))))))) (q (q (q (q (q (q (w 0x29aa599c4930932 0x7b442a4b458342 0x350c4554b77918e 0xb4e169834e96f3) (w 0x26825c1c1a51159 0x2e7e0c8856b08b6 0x2cce5258b331741 0x180a4dcc9b9111d)) (q (w 0x2f1e5018b991922 0x12c25ebc6651141 0x199446546d38da6 0x310633288c297fb) (w 0x1c2e1cd870b0859 0x234263ac6651121 0x255425a4c918cca 0x324e1cd84b492ab))) (q (q (w 0x20ea65cc9f90c85 0x262a49fc321127e 0x226a4c5c89108e2 0x314e21483df18a6) (w 0x11f2662ccc90ac9 0x1a0444c4a5794ae 0x78c65446819092 0x24c61cd89309993)) (q (w 0x137a66cc0830319 0x19c0bb44df804e 0x136426e86fa99bb 0x29741d8859889b3) (w 0x1bc0dd43b18b52 0x45c42044dd8166 0x18fc2d58ae89083 0x24c2154ae98c86)))) (q (q (q (w 0x10d428f855a99df 0x106420a817e99eb 0x49e2818391024e 0x33de24180c70de5) (w 0x2cea680c20904f5 0x2fc027801f0412 0x6340c5827f04fa 0x2cee16589070d82)) (q (w 0x2fc00f804f0cf1 0x27040c5827f04fa 0x1ae604986950d72 0xdda26ec4dd016d) (w 0x343637783791676 0x3c408e80bd0311 0xf2410c82f6817b 0x86627884c10c86))) (q (q (w 0x59c68dc3690161 0x3a468d4d2781d2 0x10442b94d1b8246 0x345604c8d149a53) (w 0x1c40bb812b0171 0x350e513856c9a7b 0x14626aacbf90ae5 0x2b0a6abc6111562)) (q (w 0x27ca4b1cb5f12c6 0x25d24f9c4310bd6 0x1c3c5bf4d59827a 0x357e31e89869abb) (w 0x233a6b5c71f1615 0x2b5c4074d778ade 0xf409a4d798cfa 0x3bc3ec87b9036e))))) (q (q (q (q (w 0x35fe0c48a3f14d6 0x24740db84510ad9 0x35fc3ec87b9129e 0x114645d8a3f14d6) (w 0x67407b8ccf091d 0x333e26284fd0fba 0x13a426285e30d79 0x29f40c885e509fa)) (q (w 0x2c344fc844f0a7e 0x1af64a18b111882 0x13a45eb813f199d 0x250c58686bd0ffa) (w 0x333e67185ce8d7b 0x190c35ec6650d79 0x17945884ce3961a 0xfc620483f09aff))) (q (q (w 0x17ec2b2851b0e8d 0x32442b78ce30b36 0x31d42f185e117fa 0x250c5888bd71afe) (w 0x297c2b247478d7a 0x178c5258b331732 0x260c66c4a5f8bca 0x274c52f49838106)) (q (w 0x2c3462086bd0e8e 0x30b235ec9431622 0x19ac45547478cd6 0x15941d380d69287) (w 0x3154628894302b6 0x1af252fc6bd0bca 0x2c362f28c5514ce 0x7743a34a5f94be)))) (q (q (q (w 0x1d1a588c1df03b2 0x1af45cb865706ae 0x2ff62f2894297af 0x315252fca5f09d2) (w 0x297e52f8c418bca 0x247263ac66910d9 0x250c222844114ce 0x50c49f4c918d7a)) (q (w 0x19ac3f78471067a 0x2f5e2d68bd6927f 0x3242671c66b114d 0x2272648cc410bca) (w 0x7c5544d7f88e2 0x1c7c2c98a65096a 0x1db43b783e51202 0x231c2b7860b0eae))) (q (q (w 0x207443e88b9119a 0x5042188393113a 0x1cac13e851500f2 0x182c3b8876f0d82) (w 0x1d5c1ec863f0c26 0x1fe446383b70ade 0x18ac6bf891d119a 0x14e42a0851b0446)) (q (w 0x1af44a185650a7a 0x60c4f085f30306 0x310464885e50be6 0x5062f585ef14be) (w 0x18ea1dbc66b1151 0x19ac42543e5988e 0x1645ab84308eaf 0x91c2f7800700a6)))))) (q (q (q (q (q (w 0x3314321864f04de 0x15942a0853d0c7e 0x9bc02a8072848f 0xd5c199863f0c9e) (w 0x50452f82a1048e 0x250c2b285410a7a 0x17cc35e8c410bca 0x2ac441d40738bd6)) (q (w 0x330c4a74141968e 0x31040398d2b03b2 0x17944a185650d7a 0x1ce35e8c4115da) (w 0x11142208b0d1239 0x1ce2f2894300e6 0x250a123c2b110d5 0x233a222cc5509f2))) (q (q (w 0x19a439f476f8cd2 0x1cc2f284448e7f 0x2aa6490818a9077 0x2aee34b89d71575) (w 0x2472586c6690fb5 0x21525abc9430882 0x18440f682a505ea 0x1c6448089b50b26)) (q (w 0x2d64585802f0e3a 0x11c446384c50726 0x1e451b4c91913a 0x60c2b78c910862) (w 0x17ac46385f3119a 0x64444e87d90bde 0x2d5c48e838d162e 0x31544a184f309fa)))) (q (q (q (w 0x131452f86bd0bca 0x1e4a5abc83b00e6 0x170c1848305044e 0x1db437789bb06e2) (w 0x15bc4ed860b0ee2 0x1f6446388cd08e2 0x184c19b889d103a 0x2c5c32a865b0322)) (q (w 0xe341fa840b0812 0x278427984fd123a 0x10bc0c18c551286 0x19142f985e50bd6) (w 0x20ec0398a5f0d7a 0x1fea039cb5707b2 0x17bc039442f8cd2 0x1c6c6bf84b080e7))) (q (q (w 0x4fc07b848f0d32 0x17943fc87d9113a 0x6d40db8c4109d2 0x15942b484c50322) (w 0x250a41dcbfd00e6 0x2d5e039844d0896 0x1a5c4bc8d7f0a29 0x146c44e848f1883)) (q (w 0x64409f8a5f0fb2 0xe242228b1714b6 0x179462a891d0ff2 0x2ff429c853d0a82) (w 0x2d5c03986bd1076 0x15143358a8480e7 0x261c03986bd0fc6 0x220a222c51b1622))))) (q (q (q (q (w 0x355a41dc0730cd6 0x173a48ec477056a 0x8a46674a5f8eba 0x19ac4514a858462) (w 0x53e0a7891c96af 0x33a441d84c514e1 0x2ff62eb87e3123b 0x338c4c384ed1239)) (q (w 0x250c2f083b70bc6 0x1f8c22285269923 0x2c444c386bd123a 0x17841db85e319c6) (w 0x25044a185e70306 0xa945418756923b 0x175c612876b0c06 0x184c30f86390722))) (q (q (w 0x261c35e8941123a 0xedc2f18ce31622 0x250c2f381830bc2 0xe5c379476b9922) (w 0x9fc2c9822f0122 0x11b4360877f04f6 0x16f44ed875b0eaa 0x19ac43a856f07be)) (q (w 0x2d5c41d81c10566 0xa1c1fa85e1076e 0x60c2f18ce303da 0x16f21cbc9430bce) (w 0x26ec13f8593084a 0x1dc43b686c11202 0x1d5c0f683970c1a 0x179c0c1883b1506)))) (q (q (q (w 0xedc2f18ce30ade 0xe5e14389430bc2 0x26ec3aac3df0b79 0xe5c152860d0eda) (w 0xe442eb856f0c06 0x1af4309861f0c72 0x338c41d8b11130e 0x250c2f083b70bc6)) (q (w 0x17f46af43979922 0x2f5c301475b9286 0x2ff443ac943130e 0x1af43b583970eb6) (w 0x178c6718b11130e 0xe5e4a185e1076e 0x8b4222893f19d1 0xe4428d85451282))) (q (q (w 0x18e41e9865510ea 0xedc58889870c06 0x250c2f381830bc2 0x1af41cb85c7141e) (w 0x7b41588768888b 0x1da46c387568ed3 0xa1c0c18941045a 0x1eba3b4cce30ade)) (q (w 0x9f43b5c0850cd6 0x336c30687710d82 0x20ec5888943054a 0x275c5ef4875850e) (w 0x1d5c0f6827b0d76 0x60c41d88751506 0x188430982870bce 0x1af4222875b0ade)))))))))) (q (q (q (q (q (w 0xedc2f18ce3130e 0x33a235dc9430bc2 0xffc04887e30d7e 0xaa43c989b307ea) (w 0x182c306837f0192 0x2d5c41d8b110c8a 0x6fc671856f050e 0x8143ab8183044e)) (q (w 0x1aec1118b730e8e 0x17841db86130ed2 0x18844a185e30bce 0x261c1cb84450eb6) (w 0x1dac13f43978d7a 0xa741cb87710d82 0x1d5c5b981ed0e8e 0xa1c0c18ce31076))) (q (q (w 0x1af44c386210ed2 0xedc222875b0c26 0x250c2f185e70bc2 0x20ea1cbc6bb0446) (w 0x24844e046bb8ed6 0x9fc0f182f701de 0x1dc436089070d76 0x2a0c1528cdb0c1a)) (q (w 0x184c310856f072e 0x60c22282870eb6 0x17842f38ce3076e 0x250c4c386bd0bc6) (w 0x1d1a1cbc83b1622 0x258c67144458536 0x10cc41d89430bc6 0x261c1b484e319d2)))) (q (q (q (w 0xe5c4a184c51622 0x10a43ac85c28d7f 0xedc2b783df045a 0x20ec4a189410bc2) (w 0xcd409c8aa88eaf 0x170c3068223054a 0x1c2448389d7136a 0x15bc1ef84290e22)) (q (w 0x195430985e1076e 0x10442f18ce30eae 0x1cc35e86bf08be 0x272c219883b1286) (w 0x117e1cb83cd1622 0x283c4a185f7072d 0x1af4588839706d2 0x30a422f86bb1286))) (q (q (w 0x27e43b743979286 0x27e4531445f872e 0x232235dc39700e6 0x1afe1cb866913f2) (w 0xe5c35e838f0ec9 0x1d5e50183968e13 0x1d5a3adc9530d79 0xe5c2af875b0e12)) (q (w 0x29c42f186be8abf 0x1aec2628ac10b8e 0x1784270897f08be 0x1af424c838b071e) (w 0x144a1c7c39709e6 0x171c4bc8ac10a36 0x2b0c53884710e32 0x27d435f897f07be))))) (q (w 0x298c1cb84c50d7a 0x1cfa22fc76f00e6 0x13860ef81d903ba 0x117a35dc53d1609) (w 0x138435d85e10bc6 0x27e422fc3970d7a 0x6bf872e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(18,126455515504777),(21,118761685377159),(24,1035937327380496551),(28,65289410570967669760229511),(31,4888595568657767060404891605606545),(33,557138305871506982509401473158),(52,5050884557557899726109563908374667),(57,1695873),(58,544755279439118145865691332752),(59,918845935957803149),(63,12322888955985366491143),(74,74962256289190918019350625),(81,16616688715104353277841031299877453839),(94,86448526675474819022266387),(101,65289816489413132611166344),(102,134700644655253),(103,74054676251068184176828552),(105,74961887142613322904313953),(107,118761685942470),(111,64383048328715367900954771),(113,123160135016604),(114,8117409665079062012051),(118,85772310036623),(132,1589867983831236640),(147,322625571382726615346034586043228563366036),(160,35062243361592060141821981),(167,53881036300307),(168,576524531159326807),(172,12483526811),(173,1026944424327389391),(176,212523165492200682788326650029407069528578917757329434),(177,136351656902713),(193,1425454),(201,1008892084880678937),(202,123155772473377),(209,11585037196439035527179),(215,837753100084658209),(226,136355616063566),(227,6936818045462168944774),(228,842273747645841542),(229,1917155),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(240,194620672491619),(243,2089335797133173826439968242941962),(244,13208413748962376736809),(248,10846928735012546469894),(249,10847144907794660253702),(250,10847144912192706764806),(257,1035923583082487942),(267,1135035756072149085),(268,75264487744112170787610774),(274,117660227911766),(281,10994520702001000833034),(282,10994736874783114616842),(283,10994736881380184383498),(290,76473192009122789901680778),(291,131953878032435),(297,1116992771535577142),(299,9150620989088540393569),(300,113259898847265),(302,1053958323832209555),(336,131953275027600),(337,13208990271837423026246),(339,2028404386284037923462673126735878),(343,11437247068317056942099),(347,11289668611578937106450),(351,100067639189650),(352,8486340044054479618216),(358,15089733922307694616582),(359,14020966716625668972576),(361,2515308499047396165929477815418908),(362,102816485294234),(365,16443482301),(372,1396163716999209010),(376,1558286154745438227),(385,9335079445721628868768),(391,614054529363309102598229131288),(395,91276150149420264703877134),(396,916185040805901156987932467227),(406,56826413423925238221193362),(418,76472675234545006165819424),(423,2515266397298923014271456770277404),(435,6510051384),(436,1085492868750647441),(438,8892294512816187121750),(439,9298280541413661106343),(449,972895730301067417),(455,132505715515521),(459,15034163329),(464,12027664488512367419398),(465,846849518089030855946956030024),(466,190221015138363),(467,76472970819354333479035079),(470,1040449725315375251),(471,118211392749703),(472,616563963369094326632618180742),(475,128657893892202),(483,74961665925842512922214550),(487,16711819465),(494,24830951459),(496,247614305056168015007240699910),(497,1085497268139065425),(498,9187523506980705968257),(499,7600761190282103619606),(504,121509860958346),(512,1441220608355901472),(514,576514084523188246),(535,136349911883804),(546,72846045583871680636395649),(552,389325069461255743350476527205097836617754),(554,2150183021712667094620374800023562),(559,136355616858241),(561,1080987069898670224),(562,65289410570967669760229521),(564,247613398214211335395356065807),(570,1414189110826254383),(578,112443752373287389384572978),(580,14942159963120948363279),(581,14315123789751940145186),(583,1288077324331466777),(591,9298262516566905512115),(592,465519862336850895076083253388),(601,576509136654090262),(620,123314123386405014953541657),(622,554660008236503444125805297800),(623,14429577351),(624,16644874369),(635,1121521666105114777),(642,1117015867454570648),(643,118761684885527),(644,819754099772031030),(645,1117027412192166038),(659,1139544862318362829),(661,8892357587952868188320),(663,123314123386407213708361757),(665,846779545692635274),(669,8301994203254759858316),(671,9187505493131415257245),(673,1139536064882999453),(675,9335115476167445512380),(676,138553499295900),(677,819750799357165583),(678,16711065689),(679,626468388938756412872705859722),(681,1504253408134668358),(683,1378133375638200343),(687,132505715482753),(688,9187505493132019638479),(689,203426094538802),(696,130307833077937),(697,129758144315562),(698,1139547061341356205),(720,1621353597059530792),(721,1621361843598065704),(729,623997044287575755326783643816),(730,74962293209714411527602344),(732,1666390692912095282),(738,931007081019907730490600194104),(742,32947139636544433371283490),(743,1639378441399271468),(744,1139543212648267957),(751,1080994218401956011),(767,8301953677456122576942),(770,136904567431383),(782,11142099159290017587238),(785,12618036865563303231567),(786,134702658117778),(787,136355885252788),(788,138554908508340),(800,136904768684149),(803,576514083785015322),(815,3473536),(822,14351864145614343323654),(823,1666400589724663858),(824,14499438098204019736582),(825,14647012050793696149510),(826,14315123789751604543522),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,14362820694),(831,3449143),(832,4665484102185996188910452897660942),(833,3514655),(834,3547451),(835,3383424),(836,3858165046749624543627380540409872119138213894),(837,123709488226505),(838,118477903405421912725274630),(839,3514649),(840,3948017606372419125262),(841,3514653),(842,3383583),(846,70370891898894),(847,70370489188366),(848,14499591230488700059682),(849,14647165183078376472610),(850,14794739135668052885538),(851,3539072),(852,3187043),(853,229255959691314),(854,3186983),(855,3285287),(857,3186987),(860,1022662088029662530512739385376),(861,1139547061341659341),(862,2064513),(863,1085492869086150785),(864,3547439),(865,247603725700719154157431570448),(867,3186995),(870,3350835),(871,8486470661086043586694),(872,38689205310393031818690577),(873,26599578134316626766872598),(874,3547447),(875,927840490828922958),(876,3383611),(877,3416379),(878,6752084824719307833370),(879,74054823978158554413744268),(880,13208332681418425950255),(881,188031051685910),(882,9187559527530716823696),(885,1445681871819423758),(886,3579082729847909646368),(887,3547457),(888,576491542320398358),(889,2028448957264014187361744988487686),(890,3187015),(891,14647165200672710262850),(892,14942313105852063088706),(893,15052993570294320398402),(894,3285329),(897,61479310120979048118855463603131711554),(898,11806492734449621663761),(899,3383631),(901,31435871780660140250316814),(902,3481935),(903,3514703),(906,3285353),(907,194069708595222),(909,3449175),(911,3514711),(913,3383643),(914,247614305056154502556540813318),(917,3514715),(921,131951194357894),(924,3514721),(925,1103500670391722182),(928,4280113056093288415270),(929,1630361895557636173),(930,2941056),(931,1008905284121591937),(935,1441220604195176496),(937,1080977166776803345),(938,1630362445917470799),(940,2974031),(944,9335151511563212128460),(946,9335137994166656245969),(947,3948044635120364806186),(951,136355146375274),(956,68725987016736),(958,15532735037343984713784),(959,3449191),(961,68725986951200),(962,4722758341122505392198),(964,68727597662268),(965,76171514195260714602135752),(967,70372771102752),(968,2892111),(969,37480722140563735033741346),(970,3440768),(971,2068998919981883390543564107759622),(972,576517383058546767),(973,1026919683100868776),(977,11806492700365767835677),(978,9335151511563211866289),(1008,576519582350196815),(1009,1121521666105204940),(1023,70376529608754),(1025,1013430876330262673),(1027,93700606493217123155779634),(1029,1053965465020031072),(1031,963869287847886934),(1033,1008886590141939808),(1036,2454431560583041301546289728946210),(1039,1053937981860438171),(1041,70372771168288),(1043,1135006073687965820),(1045,8892393620597372199057),(1049,138554908549300),(1050,856684733725530249477381898246),(1051,138555177107636),(1052,576493741612023834),(1053,15033442382),(1055,1396182408629755942),(1056,972895730905047175),(1071,8265105217604838694970),(1087,123709555343393),(1132,196819561537603),(1133,196819561537571),(1134,1026940026280878284),(1135,118761685942343),(1136,68722698223645),(1137,1558293301570953227),(1138,157234122457110),(1139,10552654605132086648854),(1140,1950129011154092064),(1141,38690238458675448378785824),(1142,3449209),(1143,123157785346075),(1144,1026940026482163865),(1145,193520556769360),(1146,126456320278555),(1147,38689205292379183065022486),(1148,576527280542253112),(1149,576514084792041504),(1150,76170591479698577009868832),(1151,576514084523606048),(1152,3481959),(1153,576519583088295974),(1154,8412728728488221696160),(1155,3547423),(1156,11142297321521979711530),(1157,100617059221639),(1158,103366643761179),(1159,972895731106586825),(1160,3506304),(1161,70372703862806),(1162,1288077326143643680),(1163,131951864815675),(1164,1639378441399263276),(1165,157234122457102),(1167,15975362285431414972430),(1168,15033565217),(1169,1396182408629731366),(1170,4612167947020373565454),(1171,118211527385238),(1172,139104596893867),(1173,2629947),(1174,136904768675993),(1175,38690238436157449973497888),(1176,1540287703248658454),(1177,1139513522008596634),(1178,963850593868234838),(1179,2744448),(1180,1085491219751575712),(1181,4612208486565724749856),(1182,4036603678768488501333539082732380446903304226),(1184,123157785616442),(1185,16107962497),(1186,65289927034732197483986958),(1187,138555110064257),(1188,72538648572195291275821096),(1189,9335079445721628926112),(1190,9335079445721024561305),(1191,1139536065151606984),(1192,3481903),(1193,16980418780),(1194,1292580927314640918),(1195,138548934582331),(1196,2176968032515577298966),(1197,626472924366164552817562976456),(1198,4722830383870988599310),(1199,4722830383871055749134),(1200,1950102072582332454),(1202,1117010367546572857),(1203,1040432131183337622),(1204,9150593984536427307062),(1205,3416445),(1206,1117015865104793657),(1207,68008792688825782694953014),(1208,14315123807345938333762),(1209,16980418748),(1210,1414163272303042586),(1211,9335137994166656278737),(1212,3416411),(1213,2842967),(1214,1139547611097473240),(1215,136353804197974),(1216,2744607),(1217,2951834874649145163793),(1218,1121524414682021974),(1219,16644833409),(1220,1035930179346415677),(1221,12766281919373274439758),(1222,134704738697353),(1223,123155772080155),(1224,118211795427475),(1225,136355885293748),(1226,1035913683047768091),(1227,70370891841550),(1228,2040037),(1229,102816619348115),(1230,102816619372691),(1231,842273197286178962),(1232,10470162465),(1233,11806492698715896414225),(1234,3449203),(1235,6494024117452704669832),(1236,1711436585998450748),(1237,576527279736946744),(1238,14351864159359312551942),(1239,68917073721255861844885649),(1240,2028404384168011861222355525255174),(1241,2170465435547780508135207559380998),(1242,3416435),(1243,11142315338119445266446),(1244,1135043459364593742),(1245,3481963),(1246,1396148323836420118),(1247,1441255793197776928),(1248,1288072927291637782),(1249,9150639005139001606187),(1250,1288077325875019805),(1251,11622025295916583059516),(1252,11806461172968749006865),(1253,125359158403281),(1254,1139544862318485724),(1255,6973711533054597242934),(1256,139104060407989),(1257,136905372664009),(1258,13355929156954645553199),(1259,3416427),(1260,8855450584058294812829),(1262,4722848401019082522671),(1263,1085491220020134095),(1264,131951059410991),(1265,131953073455153),(1266,8486470663288824971398),(1267,14228807815),(1268,118211594215559),(1269,8412710711340798935190),(1270,936862535503896711),(1271,1103507267595632840),(1272,247613398214211335395356065798),(1273,8154397743114857177230),(1274,1026944424662982860),(1275,123159127375905),(1276,1121521666642092236),(1277,128657893703713),(1278,14832787611),(1279,1914056233065988110),(1280,14228807835),(1281,1085492869623087313),(1282,14564352146),(1283,118210788769938),(1284,10470228001),(1285,123709555318944),(1286,123709823721632),(1288,2914918868503589240846),(1289,1121530462131003561),(1290,8154384215269987958920),(1291,68727597629496),(1292,576514084792107040),(1293,70374918864922),(1294,1139547061006074068),(1295,68725986967626),(1296,136904701575369),(1297,1121520016703504534),(1298,68723436552224),(1299,1026944424662892697),(1300,1558304301116940317),(1301,134702725243050),(1302,38689205292379183065022478),(1303,1288061931168702486),(1304,1558314197057093658),(1305,576504186167099418),(1306,522471439019425866),(1307,396364598112100366),(1308,12987052816778052313120),(1309,3408000),(1310,4722929486155286315037),(1311,157236001480729),(1312,1139544862049927341),(1313,576493191654989846),(1314,576493741612089370),(1315,576493191252230170),(1316,118761685926023),(1317,8486475169637500305608),(1318,136905574064343),(1319,1121520017039089872),(1320,1035928531555958952),(1321,1288077325875019802),(1322,130307229155533),(1323,136903694901394),(1324,1013428127618302105),(1325,1013428676904296593),(1326,136904701575337),(1327,1747464832456163372),(1328,113259361976353),(1329,136353267327054),(1330,891425031574011810672575840326),(1331,139104932790485),(1332,1012721393541574235948188811274),(1333,1288072926284955665),(1334,12282380423),(1335,2951834874649145196561),(1336,3984978661712146915407),(1337,15089999657227509891106),(1338,2842752),(1339,104581381609634147943546934),(1340,70372502667296),(1341,1085491220019650705),(1342,123708816728209),(1343,123616539322239865447612450),(1344,6490886100053677720783442755944480),(1345,1035928531555983534),(1346,20605244982255134494965230216925036550),(1347,70370891874326),(1348,8892393620598513311920),(1349,9187564045973885362352),(1350,15033663521),(1351,114852675792873177769017395),(1352,14430118089),(1353,70374918905882),(1354,901329760961706433388141428779),(1355,11806492736649853075488),(1356,65289927079803932852248712),(1357,38689205310393581574504470),(1358,12766687180663011598369),(1359,846779546028187787),(1360,103366642786331),(1361,576504185160417297),(1362,247614305093061503154592694290),(1363,203421664575586),(1365,9335079445721964552407),(1366,16711876725),(1367,136905372786904),(1368,3039579),(1369,544757697290793403921059741836),(1370,1612347497450889286),(1371,1058449279075721355),(1372,931039717589282765552942252104),(1373,1292592473864724554),(1374,1630362445917511759),(1375,8892357587952867737753),(1377,1540287703315832911),(1378,190221350682683),(1379,1441205211099496473),(1380,576529479901216860),(1381,1823994135250690054),(1382,8597223188624259342486),(1383,1558304300445851707),(1384,127008090284233),(1385,1085481871217631337),(1386,1139539913106481325),(1387,1139547609687875765),(1388,846779546498138282),(1389,70376529608786),(1390,96723215973969597569564704),(1391,968376736504135827),(1392,190221686292539),(1393,1139539913106366621),(1394,136905372663977),(1395,7969754636150751019153),(1396,9187564041576375804108),(1397,76171514195260714266558664),(1398,139104932790453),(1399,1139547609419669702),(1400,76473708734157127096631496),(1401,118761685901513),(1402,1288077325875019790),(1403,1026942225639629000),(1404,576511334804840477),(1405,1117015867454570701),(1406,1338782651207984607975840436797446),(1407,203421664428114),(1408,1067478470241165512),(1409,441401147832811542),(1410,1139547061341618381),(1411,76473708756678421285077164),(1412,188022394642454),(1413,188022394642502),(1414,136349643448344),(1415,12323506033796712022030),(1416,15369764993),(1417,136904768692437),(1418,1026944424931295389),(1419,9335174022963675136160),(1420,9335174027911947329752),(1421,1950089428668301334),(1422,1639378441399312428),(1423,11806492700365566509081),(1424,14905419600110645796898),(1425,262466865186225991416331493382),(1426,235851150450710),(1427,8412728721337704718481),(1428,8117414157133615882380),(1429,3506273),(1430,103366643761299),(1431,157232310493198),(1432,15975704552955713871886),(1433,8486497688185728516296),(1434,134702389682322),(1435,98416425255046),(1436,114852675792886373519163437),(1437,71946493676245460195525294270208802830),(1438,127005875363990),(1439,1396148323836420134),(1440,103912439152672),(1441,7969714102104837243027),(1442,157235464585233),(1443,1666395639640449079),(1444,576487143736950822),(1445,29922832695026112912244742),(1446,777520038636113978410867761199),(1447,68917073748281311054004381),(1448,68917073730262514229903520),(1449,1139531665762648237),(1450,76473745596118427319787680),(1452,1035947225669755014),(1453,1666395640982986802),(1454,113259361722383),(1455,12322888959833724805134),(1456,576504186167099414),(1457,1540279456911474743),(1458,927843788289327131),(1459,131953878859803),(1460,16107405339),(1461,100954161410918086504693774),(1462,68723436568618),(1463,163425616307353245215308726278),(1464,1139547061005811892),(1465,9334894774494990540970),(1466,127558852591782),(1467,1080990366620311591),(1468,138554573062273),(1469,968389380350853254),(1470,1504261104783188038),(1471,1504261104783187982),(1472,564568667998220420936436490388),(1473,136354475212833),(1474,972895731240321170),(1475,7600878270131204579382),(1476,1035927977034801206),(1477,846779546162536602),(1478,9335151511563211866284),(1479,123709823385689),(1480,1026944424327389329),(1481,1121530463741853863),(1482,9298280541413661114535),(1483,1139547610761617589),(1484,8892357587952868196564),(1485,1558304301116940314),(1486,576519582752784426),(1487,1085491219751206945),(1488,69521204589671502350762184),(1489,13355929156955920621615),(1490,9187528014429429596364),(1491,9335151509361906786461),(1492,128106997809320),(1493,1117015867252736089),(1494,8597218685024632193230),(1495,1080981022584717456),(1496,190221350682650),(1497,16443400338),(1498,102266863780006),(1499,626471413208890032881357258924),(1500,626464157735231702525732356240),(1501,1085491218744606873),(1502,1085491219280551951),(1503,136903694819527),(1504,8412728725739174199456),(1505,7969808679346547925128),(1506,927841582420713487),(1507,5132066196709777684611588211507376),(1508,75263159357832243644145800),(1509,1582191371073917348503010435743750),(1510,1612347497450889254),(1511,108202698242195238399959087),(1512,8486470661086043488339),(1513,9298194954321929101383),(1514,8855450581309045489808),(1516,12618581870388051640342),(1517,1558304300445851674),(1518,1135024761962668118),(1519,1630361895557521450),(1520,111834936590391012962910258),(1521,10470252679),(1522,1612416766884765734),(1523,103366643605651),(1524,118209782366361),(1525,1139543211641249949),(1526,203417436569687),(1527,117657945169943),(1528,109414723493166649204105314),(1529,8412557571359201657000),(1530,138554908500148),(1531,138554572218485),(1532,914334090999971996),(1533,188022394642457),(1535,123615100178949695544115210),(1536,68915671624569631903293594),(1537,8412557571358731853959),(1538,12282093703),(1539,7674777890850203615367),(1540,9187491977930661314694),(1541,9298262511619103187123),(1542,83022725513248),(1543,76473708756678421285077169),(1544,118210050842771),(1545,127005875388591),(1546,8523422685585472848022),(1547,5792966772361025167496),(1548,76472970648196653763477643),(1549,576504187979350030),(1550,70372703862798),(1551,846779546028318867),(1552,1026919682631098536),(1553,8486430115490425069607),(1555,1008919573410086987),(1556,1974318),(1557,8633913996085943459883),(1558,1008905284121591904),(1559,544988887132012576),(1560,12483526683),(1561,117659959230487),(1562,100953939941889616323723278),(1563,1035926881885814886),(1564,123323642009937538569273382),(1565,1035928531287474227),(1566,9150620988537844391975),(1567,1504245711217672239),(1568,1292665048812716058),(1569,1396163716999208998),(1570,3367548648892260790728930442054176270729756678),(1571,134705208270977),(1572,1008919572671488015),(1573,1621353597059670056),(1574,123155503644705),(1575,59485386955573298366970991795922845730),(1576,16711983320),(1577,100953940049993599566864398),(1578,16644964481),(1579,594274089419844137426158207116),(1580,126454038577185),(1581,66524144861216),(1582,1288072928097067040),(1583,86446091957475162175307802),(1584,122408351372412926619615298),(1585,1441218407722090521),(1586,123315045737123898500644930),(1587,100616455266439),(1588,127005875183751),(1589,846779546430816403),(1590,7896048723000072126550),(1591,792356586439485671998656741408),(1592,1914089222441812010),(1593,136905574064281),(1594,136351925149754),(1595,247607957051781782249547120655),(1596,1013428677307007121),(1597,9187505493132220924064),(1598,15975704552955713945614),(1599,8412728726285708402833),(1600,1026944420635943057),(1601,14362001441),(1602,1139540463197847709),(1603,792729753094307879),(1604,14351864157160289263626),(1605,8412728726838752960665),(1606,86446092236698338065596433),(1607,534854781217969166509856063622),(1609,12618036865013211848726),(1610,14362730582),(1611,1026944424863801489),(1612,5132066197918555916760076021604497),(1613,9187564041576979857568),(1614,1116992773615460380),(1615,1892398),(1616,1135043453593067613),(1617,576493741612130330),(1618,12987084357369814777888),(1619,1288059732145324039),(1620,108816532174561988472799270),(1621,2028404386283927211470834052063238),(1622,1711436585662947388),(1623,229264616775730),(1624,68915671624569631903293579),(1625,78623671582742),(1626,2028404384168196360188290012364806),(1627,9187527987488173162550),(1628,1121523865866739916),(1629,2515266397298923009767857142906908),(1630,38690238436157448094351392),(1631,108202661326189092844003375),(1632,117269494108169190139822114),(1633,136903694819497),(1634,1121520016770597053),(1635,1080977169931051089),(1636,108816532386240517144068136),(1637,10551929466763308433433),(1638,70376529518642),(1640,4722803382616873984032),(1641,8707854107422428856401),(1642,131951059394575),(1643,76473450448206100000374941),(1644,1288072926284922897),(1646,66496823744058005491163275),(1647,70375254450201),(1648,1139543211641364653),(1649,126458870636646),(1650,76473745654666872011554973),(1651,123616354679154344234074141),(1652,123159664664662),(1653,481938491744428046),(1654,62266542601580736218923030),(1655,1504246261309030447),(1656,4722848401019082498074),(1657,68723436544032),(1658,12987084341975443939360),(1659,16617236416925606785221221818539524102),(1660,1504317179809054734),(1661,2028448957264014187361745592467462),(1662,846779545893945483),(1663,5903611203607747166289),(1664,11142090152090762821673),(1665,2535548817784198423396314847182882),(1666,9297978721614015414304),(1667,102266795638811),(1668,66498483964537087903039633),(1669,1121528812796190873),(1670,8782600301256811027701615930114062),(1671,166029410197518),(1672,7969808679346547925142),(1673,355821206349496334),(1674,62871780292669494613074056),(1675,1135033556780458077),(1676,13208332681419566997542),(1677,40047618158598491807209221849269518476),(1678,564566249851307184059699069068),(1679,64684505060910222651138134),(1680,1117005969499996217),(1681,9150404814659709632569),(1682,7969952794534623781014),(1683,40047618158598491881005205343362465928),(1684,1058460825156141226),(1685,131953476337832),(1686,1666385744035799095),(1687,71635238106271946609098888),(1688,576529479901134930),(1689,1558304301452484637),(1690,190222692925451),(1691,1026919682966642856),(1692,104580717310647218790326330),(1693,13208350699117684908079),(1694,36558171682014199202284711022618157201),(1695,1630361895893065770),(1696,1288061931168702478),(1697,68917073743773313178796185),(1698,1080992565912002603),(1699,10552465453942837608470),(1700,100617193595030),(1701,70372771192874),(1702,86445796998759650817335328),(1703,68725987016733),(1704,85772108308513),(1705,1080990360245231687),(1706,8707921652069984190620),(1708,1414163272303042589),(1709,9298122867041077305433),(1710,1932103069383385102),(1712,8486470663288825241750),(1713,9187564012985918996616),(1714,138550948364315),(1715,9150593986187239162008),(1716,1135044011470151860),(1717,235851150450758),(1718,9298212957725321977899),(1719,8855364967275721654294),(1720,91284451130204739908780043),(1721,69521020050158875686846614),(1722,1135043461646057528),(1723,1117021358502240355),(1724,76473745560083579966652502),(1725,1080981568514433113),(1726,12322861933837510909966),(1728,1062978718367301770),(1729,4722911482202070384665),(1730,53199193189172686738423830),(1732,1414163272303001629),(1733,1117024664017354841),(1734,9150593984536695742522),(1735,2454461271749148072789298374869026),(1737,554660008236408864685138469000),(1738,131951596871737),(1739,8486326528306989678726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500068,get4 s2500068 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500068 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22cc289897b1585 0x178c28d83df08e2 0x221c4a98897116e 0x131403986bd0d7e) (w 0x1afe1cb845f09d2 0x2144384c2ff06e1 0x1c24429473f8faa 0x2a0c39f856f0fae)) (q (w 0x26d4305860f054a 0xa1c39087190dde 0x3e417b88468c1f 0x3bc36b87cb042a) (w 0x3e417b88508e13 0x2b0c61b87d5042a 0x183c58480ef0e12 0x183e2f3807308e2))) (q (q (w 0xbfc0f686eb06e1 0xc1412787928dd7 0x26ec1b8827d0b7a 0x1dc43b686ef0d82) (w 0x212454182a50c1a 0x8142b780850dd6 0x1eb444d880d07be 0x35e43e6889906da)) (q (w 0x1af4322860f1102 0xa1c2f3818300e6 0x64419b8bc704c6 0x274432d86130c72) (w 0x14f42eb8527162e 0x1afc1c683f50bc6 0xe3c2af84c50d7a 0xe5c22f84fd09d2)))) (q (q (q (w 0xac4369427d8bc2 0xe3633488c886e3 0x93c00d80c516dd 0x12458185c30632) (w 0x15bc1cd8a710b26 0x1c3443e88c716d6 0x26d438e89bb1202 0x12c438c89790a32)) (q (w 0x1cc2f883df08e2 0x13a444e8271098a 0x3dc13e839718aa 0x13f43ec84e9113a) (w 0xc6613e839718aa 0x227427e80f70fb1 0x9f41cb8c5509d2 0x117e0ce8cca871f))) (q (q (w 0xe3c2588721120e 0x13a444e84c508e2 0x9f462a84fd0fb2 0xc6618c8183072e) (w 0x60a1c7c0731119 0x28dc049855f8bda 0x227426288cd033a 0x315427e87d909d2)) (q (w 0x9f41c78319072e 0x15040da856684fb 0x12c41f084288633 0xe741ca871b0e1a) (w 0x6344c186990d36 0x299c5c843978106 0x183e13e863e87c3 0x51c39885370a29))))) (q (q (q (q (w 0x10a41ed89f10dee 0x2d1a1edc9790e1a 0x17a446345159562 0x233406b889d0736) (w 0xe4c386842907be 0x20c5978a6f0d36 0x1ee45d787f916d2 0x22ec0398c970366)) (q (w 0x159c0c885650866 0xf6a35fc94304fa 0x1a5c34d84a70996 0x20c0af8cd9072e) (w 0x1af432281b901ee 0x22e443e881d0cd6 0x159c0c885650866 0x1afc3ec894304fa))) (q (q (w 0xf843dc8395073a 0x159445d8c550d7a 0x28fa1cbc94304fa 0x1fe423880f712aa) (w 0x250c13e86bd0632 0x1ee407b898287b7 0x1594219839707b6 0x250c13e85670322)) (q (w 0x21aa1cbc6bf0fb2 0x29bc0be814d06b2 0x11f406880db0372 0x249c25e84610826) (w 0x159c0c884330d7a 0x1ee41cb889d0d7e 0x250c2b28073175e 0x3bc4c140d184fa)))) (q (q (q (w 0x159421987b901a2 0x250c13e85670322 0x31541f086bc81a3 0x250c13e85651176) (w 0x2ebc46f80d087b7 0x1cc1cb889d07b6 0x3464a1827d0aca 0x2da40cb8c4108a1)) (q (w 0x14e428d827d113a 0x250c06885410ff2 0x2efc06b43978d7a 0x253c13e853907b7) (w 0x34462a88bb072e 0xc0a068c6bd1286 0x2e8423d43039272 0x27321f0c61f072f))) (q (q (w 0xf7c228c76f0e76 0x1a6c1c9870d0852 0x64409f8b2f14de 0x2e6404186bd0606) (w 0x9f42b2843309c2 0x6cc3fd898701a2 0xc0c0db86690f76 0x1af413e80d109c2)) (q (w 0x1a443b7447b930e 0x11ec28d85e1027e 0x19a43dd87fb0106 0xc0c0c881b3036e) (w 0x9f4068898709c2 0x4fc3fd447b8d7a 0x60c04986910cd2 0x15042f0876f0bce)))))) (q (q (q (q (q (w 0x138418181910a36 0x1af413e80d1130e 0xd642fb865a894f 0xf7c1c984508997) (w 0x1a6c38684290856 0x10cc5cc81911236 0x116c0dc84cb18ea 0x9f42b284e10606)) (q (w 0x3444c3847b094e 0x19a43dd44518d7a 0x11ec041845088f7 0x261c253856508b6) (w 0x10ba228c27d01a2 0x2cbc07b8b0d0366 0x11ee0c88987031a 0x1c345af85e30719))) (q (q (w 0xc0c219847b0d36 0x9f4068898709c2 0xe36228897f0d7a 0x10ba253c5e101a1) (w 0x25e4253876f1452 0x146c2a0847b0d2e 0x1384181838d0aca 0x1af413e80d1130e)) (q (w 0x30a21c6c45112fe 0xe36068838d0126 0x24c0c185e701a1 0x11465de8c28885f) (w 0x180a23dc0930305 0x9f457244cb9632 0x2e7a270c38d01a2 0x9f435e85670a82)))) (q (q (q (w 0x132a2fbc19101a2 0x16ac22c83e5088a 0x34413e86bd0a86 0x248458884e1071a) (w 0x1d1a222c5f7151a 0x2bb43a346bf97d6 0x17dc546844517d6 0xe34068827d0d7a)) (q (w 0x171c55d444589c2 0x250432e83df1236 0x174456b835b076e 0x2fac6718747188e) (w 0xe3406886bd0b4a 0x17de22284e1085e 0x17dc35f827d07c9 0x13841c680d10d7a))) (q (q (w 0x1d0c46d8a8487cb 0xe7c0a785bd0b86 0x28442b789d70efe 0x1a5c34c8d130d22) (w 0x25041ef891b029a 0x19142e88ad7076e 0x166c222842f0d7a 0xe3406885a519c6)) (q (w 0x292c1f08654829f 0xf7c2b7870b19d2 0x1d1c2ec85e1076e 0x16ac2d28ce3029e) (w 0x9f403986bd0b36 0x1384217838d01a2 0x1696335898e829f 0x146423880d719d1))))) (q (q (q (q (w 0x25e413e8a110726 0xf942d2818b0d2e 0xeda1f2c445085e 0x187c1f283df0bc2) (w 0x34413e86bd0c76 0xe320a7c14f071a 0x1a441db43e58c1e 0x3442a185a50bc2)) (q (w 0x146c5888445085e 0x132a2d2c6bd029e 0x11c46748a911716 0x178c671856f146a) (w 0x1d1c329861304fa 0x16942d584e10c42 0xe3435e83e501a2 0x5344a0813907be))) (q (q (w 0x111425383b70d22 0x53e217814f0a36 0x3440a7897d0719 0x1592068c6bd04fa) (w 0x1a6c28d870d19f2 0x53e1ef818b0d22 0x20ec13e897d0d79 0x3441c7807314c6)) (q (w 0x2b6a068c99700e7 0x1e8c3f7427d88e2 0x18321c6c07310c2 0x179c3ca89a51876) (w 0x22242f0888b0ade 0x2abc31f861315ca 0x18321c7c5e500e6 0x1e544d282b1155a)))) (q (q (q (w 0x1cc2f2838f108e 0xd5c57286d6876f 0x19445f843e58cb6 0x28ec4eb83e50b8e) (w 0xa9431083b710ba 0x1e544d286130c1a 0x32d21f2c5e500e6 0x9ec481801d009a)) (q (w 0x88c611895d0b86 0x194c2f38ad9105e 0x183415982a907ca 0x21c444286130c42) (w 0x1e544d288891012 0x197c4a88a3b13ae 0x2abc1c7884700e6 0x18fc2f283b710ba))) (q (q (w 0x2abc2f288890ade 0xedc2f0888a876f 0x11c41d143b78bca 0x253c01e80ca8747) (w 0x10be0398a3a87cb 0x26d4217444592f2 0x2442265c611094f 0x67424744e180e6)) (q (w 0x169638f84b4891f 0x2b6a2e8c35716a5 0x65c3f545f780e6 0x2e6c549889a8c1f) (w 0x1a463558a3a8ca7 0x149428c8d3519f5 0xe741ca89790a52 0xf7c3c28a3b0fc2))))))) (q (q (q (q (q (q (w 0x15fc2bc8ada872b 0x6fc0e185c2873b 0xe741bd83948a4b 0x275c29284710f0a) (w 0x12d21cac3df1476 0xe7628c818f084a 0x312a212c0730f1d 0x29cc50b86330ea2)) (q (w 0x203444a88a117ba 0x31b4635452580e6 0x2c5455f4529926a 0x43c09646ab9776) (w 0x16b44f146bd806e 0xa1c11080af050a 0x1b9c1ba837712ca 0xb401381890d2a))) (q (q (w 0xdc35e812d01de 0xca40b68073101e 0xcdc1aa835102d2 0x5a663681391906) (w 0x1c414384f718dd 0x22840bf8bb9016e 0x156465284330a36 0x13145c0889311ee)) (q (w 0x7540b48897026e 0x1b9c6368027006e 0x3bc0c486950e6a 0x19f40398c830272) (w 0xca62d7889c82db 0x15c430085ed0541 0xca6194822107ae 0x225c1948d271139)))) (q (q (q (w 0x1a02194cc6d006e 0x22044b2809314ba 0xa5c22383791062 0x1b9c05780b1050e) (w 0x320c09c81890d2a 0x301a223c16700e6 0x156c1ec88810866 0x22842908a310da2)) (q (w 0xca422387ad0cb6 0x9c016803702d2 0x1a5c4bc8c6d005e 0x3bc0c486950e6a) (w 0x5ac0398c830272 0xf64669402d824a 0x22842908a310ab6 0x1a5c4bc8c830cb6))) (q (q (w 0x35f2194c6950e6a 0x22842e9889b07be 0x220404186d10a42 0x102c05884310f5a) (w 0xb41c883290822 0x5ac09285671126 0x1cc0b680e902ce 0x9c01b8169112e)) (q (w 0x1a6c3868c6d005e 0x4e433e80ef0312 0x1aac44e402d9906 0x225c2628ca51126) (w 0x5b639a80731906 0x31b401b8695026a 0x2202194c02d0cfa 0x3232223c1830be6))))) (q (q (q (q (w 0x289c2b487ad0882 0x110664188971902 0xd2c1bb82550c99 0x25ac33b82cf039e) (w 0x1cf439b804d0dde 0x224c65285211462 0x13140b687230882 0x3ec096813502d6)) (q (w 0x1cc194818b0312 0x320c439880d112a 0x81442480150272 0x19f40168c6d006e) (w 0x22741b680b8859f 0x175c44e43298866 0x18d2220c89709ee 0x1106220889f12ca))) (q (q (w 0x1e40c5869911da 0x131403981391906 0x196c32c8613026a 0xdc016812d02d6) (w 0x5a416788a118da 0x1dec22045718cfa 0x111a220c4c500e6 0x110434a8c5f14d6)) (q (w 0x4d409c8c830f5a 0x5ac32c86130cb6 0x31b401b802d025a 0x19f416788a102d2) (w 0x2c41e68b008883 0x5ac32d85710882 0x4b409a80e902ce 0xdc01682cf1142)))) (q (q (q (w 0x19f40b48c6d112e 0x59c697880e805b 0x237405c403781ce 0x59c40782670bba) (w 0x1df2167c89701ce 0x13fc34c889f12ca 0x4b407781270312 0x225c309849b059e)) (q (w 0x131403981391906 0xa1c4b288e8824f 0x156405c84f70e7a 0x146c4e5816f0a8a) (w 0x320c44b81270cb2 0x1cc4498c6d006a 0xdc0964127898a 0x62c0c4807901de))) (q (q (w 0x49c450816d0d2a 0xb40b481391906 0x320433e8c6d006a 0x9c0974127912e) (w 0xd405c80b702ce 0x4dc0138036859f 0xd40168127026a 0x2a6a01bc67d18da)) (q (w 0x4d4077802719fe 0x5ac32d88a10a42 0xd409c8c8302ce 0x31b401a813718da) (w 0x22840b7865a824f 0x1a54219816d0162 0x3bc013818911ee 0xd40b481391906)))))) (q (q (q (q (q (w 0x3204449867d18da 0x131401b8073112e 0x322417e8674879b 0x28c4377804d06f2) (w 0x1cf41a4818b0312 0x329437686950e46 0x924450852102da 0x39c0b5880f0cb6)) (q (w 0x49c26283cd025a 0x320c439880d112a 0xb442481690272 0x224c33e8c6d006a) (w 0xdc03988971902 0x49e1b4889c805b 0x3a40b3816b8172 0xa1c6368035112e))) (q (q (w 0xd41e6812c82db 0x19f4016816d18da 0x148432d88a0879b 0x10cc0578a9b02de) (w 0x4bc16780ef004e 0xb4143816d079a 0x4e46418073006e 0x19f4636803502d2)) (q (w 0xb644b8c811126 0x320201bc3551a3d 0x6c40164169912e 0x2a60548d1c82db) (w 0x5be0d8803b191d 0x6c40b780270269 0x1ae437d416f8076 0xde431a86e7091a)))) (q (q (q (w 0x34f427b889f12ca 0x10d428d889d06da 0x15742ac8433086e 0x2254686873d0f02) (w 0x320c44b8873101a 0x75c0b488930362 0xb3e262816d00e6 0xf4c09680e90a01)) (q (w 0x358c01d81b10442 0x22041678287113a 0x27401380291062 0x1e401d81690136) (w 0x1c422980b88053 0x14c2f3809e879b 0xda2220c5e50172 0x11040d880a901d2))) (q (q (w 0x5b401d81b1112e 0x2a644e816f0052 0x744220c0e102ed 0x22042ac8d150a36) (w 0x20c468682cf0e7a 0xa1c14b80a70156 0x5bc26280290152 0x21cc406889500f2)) (q (w 0x5a444981b11906 0xa60b680730076 0x13dc0bc8965137d 0x1cc64188971396) (w 0x3a439e86ef026e 0x2dc219836911e6 0x225c44e836d079a 0x75c0b488930362))))) (q (q (q (q (w 0x29e014816d0076 0x131401d81b1026d 0x225c09340a9814e 0xf5a055c0a901d2) (w 0x4d40e88391005e 0x2c410e806700e2 0x3a407080ab016e 0xa405384c50152)) (q (w 0xa601d81b1112e 0x5d40708cfd1269 0x894014803700de 0x2da053c1b1005a) (w 0x13144e585590212 0x19c29440a98a36 0xb440780e702ea 0x89401480370362))) (q (q (w 0x259405440a7814e 0x2f2444f86671786 0x5d420b806f101e 0x224c641889702f2) (w 0xb41128029006e 0x29c01a81b102d2 0x1bc68d889c8153 0x225c05480e7101e)) (q (w 0x4d2054c1b10052 0x1bc0bd80b11396 0x6c444b80e7101e 0x29c01a80a9025a) (w 0xb41128029006e 0x7b4292402d8362 0xd3c36286450526 0xbac12882070d46)))) (q (q (q (w 0x227c4b2837906ea 0x203c1618bc900e6 0x5d420b806f014a 0x23b433f86e702f2) (w 0x46c34c869501c2 0x3bc013818d18da 0x284641880d112a 0x6c40af83111092)) (q (w 0x1e41128029006e 0x29409640a1805a 0xa401b81b102ea 0x286050802d044a) (w 0x1cf4686828702d5 0x26c41883290ab6 0x21cc4068895006a 0x26e03c8c83112e))) (q (q (w 0x26c49a805d0659 0x1bc0bd851b00e6 0x3a407080e7101e 0xdc016816d0142) (w 0x6c40b488930052 0xbfc3e68029844a 0x238453c802d8fda 0xafa01bc8491906)) (q (w 0x13ec52d409b81ba 0x29664b894f0143 0x3262053c0730d0d 0x2bb431f861f07ca) (w 0x184c5ad40a9836e 0x76c3108b8c8157 0xd4c51586568213 0x26ec1ef85c08237)))))))) (q (q (q (q (q (q (q (w 0x6cc35541278cbe 0x5a61708ca8825b 0xddc1bc834d0059 0x2b1a016c8491906) (w 0x1f3417f84d914e6 0x14c429a87ed0052 0x2124439880d112a 0x1fb4673852e82d7)) (q (w 0x2eac51c83750052 0x2284533889f12ca 0x2254145828902d6 0x20c46418873101a) (w 0x116c449889706d2 0x227a014c4c5113a 0xdc62d88a114ce 0x1cd437388490052))) (q (q (w 0x23ec44b83690d0e 0x116c44988ff098a 0x32542198c83113a 0x226c3a28d3a8053) (w 0x5ae2e38754806f 0x226c2b785e51102 0x197c4dd85e31132 0x1eb20b6c89d0bc2)) (q (w 0xa1c4af8085005a 0x2204450816d0c06 0x226401b859b0bca 0x1b9c42488310bc6) (w 0x325444e85e10d0e 0x1eb408d836c805b 0x257c13d80850446 0x179444082870bf2)))) (q (q (q (w 0x46e2f1889903da 0xb408d816b0c05 0x15bc2f28881044a 0x226401b859b1136) (w 0x1b0442488310bc6 0x178432f89bb0d4e 0x2dfa016cc95113a 0x10cc01487ad010a)) (q (w 0x2204488870f005a 0x22742f085e51136 0xa60398c951062 0xb6198881f065d) (w 0x2f6a01bc3690c05 0x46e423885308e2 0x12c00c82291361 0x1a0c543818b0642))) (q (q (w 0x5ae51d86db1222 0x5b626384cd0df5 0x5be26887170ab9 0x7460a1833d1071) (w 0x26c2112c39b0965 0x83c00b825105a2 0x47c1bc80bd023a 0x10f44b84017831a)) (q (w 0x13a459940bd8876 0x65c3d1411d949e 0x2cdc02d8284823f 0x2272107c10f05de) (w 0x1844233847116f6 0x23343ca856f134a 0xcbc15285ed00e6 0x9ee0fe81ff118e))))) (q (q (q (q (w 0x184c03981511139 0xcac4668b8d17d2 0x231c13d82410472 0x5460fe81c703fe) (w 0x30441868d831139 0x1ccc309807311a6 0x8fc3ec8b8d0212 0x54412082391842)) (q (w 0x7f40fb88bb04f6 0xd4c1ab8d2a82a3 0x5460fb815104f7 0xbd4152836f17c1) (w 0x1fe20fbc795134a 0x17b40fb4293832e 0x5460a881ff00e6 0x7de0a981550e65))) (q (q (w 0x2f820a8c15105ed 0xafe6078795134a 0xdd2167c3fb0f25 0x1a3c34186e7002e) (w 0x24443438a870092 0x207443e819d132e 0x2a1a00bc0731172 0x1fe4168c073032e)) (q (w 0xbcc0fe81f70653 0x54407783350272 0x1fe45b482d083ef 0x1e544d28be106b2) (w 0x1cc2f6815101de 0xb460fb82a50be2 0xccc09c8a9f0651 0xa1403982be8653)))) (q (q (q (w 0x17b41948b37004e 0xa9415c82ef0be2 0x54407782d1065e 0x13541868016857f) (w 0x45c00bc7d9113a 0x3bc1798b37021e 0xafc0a8823f11a6 0x42c608801685a3)) (q (w 0x3bc16881fd0e66 0xafc0a8823f11a6 0x1dfc26282a2802f 0xe6c2b78795044a) (w 0x17cc2f8888d118e 0x233400b815101de 0x45408b87328217 0xa8c085889c8547))) (q (q (w 0x42e2f6807302a2 0x23342b784a70c19 0xbcc15288c70bda 0x6844cb42a38c26) (w 0x1e404b87b900e6 0xa8c31e821d050a 0x8fc0a880ef0be2 0x32ca00bc0170216)) (q (w 0x1fe40398285032e 0x5c5f98c0104c6 0x54407788bb064e 0x5e179810b047e) (w 0x3bc00b823f0651 0x7da00bc10b02a2 0x544177810b047e 0x65c4704017802e)))))) (q (q (q (q (q (w 0x5460cb87f68217 0x2d420fbc30110d9 0xa8e63c844b09f6 0x6f43f487f11675) (w 0x29e459786c104fe 0x1cc35389070f1e 0xafc54e8c82857f 0x28ec48889790e3e)) (q (w 0x2c9c143851b00e6 0x325c63c84eb098a 0xafe2f9818300f2 0x10c42f7803516b1) (w 0x289c20b82bf0162 0x112c63c8c9709d6 0x53443542a38546 0xb4608282ec857f))) (q (q (w 0x21ea194c2b1148d 0xd4e1be83810b7a 0xbf419d8cab0315 0x1e3c483810105f6) (w 0x1cc353899714f2 0xc7c19c867486db 0x33021b7c1871912 0xdbc54386f1135a)) (q (w 0x1cc3538685054e 0xbf4044808f054f 0xddc1bc836d0676 0xdb603986870dce) (w 0x834173831306e9 0x244a1b7c073040e 0x6c423243d781ea 0x105e4ec845c87cb)))) (q (q (q (w 0x15a2223c1570665 0x3b2232c5410366 0x54c0ba40ed81b2 0x13d427d8af0894f) (w 0x13a4639811889a3 0x20dc2d6801689eb 0x17c42d944ff8572 0x1ffa27fc4ff0bce)) (q (w 0x5940dd45018ade 0x994199865b0162 0xd5c26e8d3704ce 0x1cc54341658572) (w 0x14960398b6089bb 0x222c44485b91101 0x14d60d28c4c8a53 0x220a2b8c80b114d))) (q (q (w 0x35ec65245af96c2 0x1cc0d289110e72 0x17746ad8b088bbb 0x177603987950e36) (w 0x17e60398d7b0ab9 0xcdc05989e106ed 0x2bac5d4865b043a 0x102c20685030c86)) (q (w 0xfcc1c2838b0812 0x17942fc84330862 0x1a9c37785250a52 0x244439c8795134a) (w 0x17ac6b745f980e6 0x17e603985f90bc2 0x331c0b285dd1309 0x43c60280ef0866))))) (q (q (q (q (w 0xae40058023022e 0x5bc44041659332 0x16a40b28b610f96 0x16242f18b750bde) (w 0x14d403980230bf2 0x301408b802f021e 0xa9407782ef0392 0x17ac2f7857082cb)) (q (w 0x2d844d288830c22 0x59444984710f2a 0x1cc08b80ef054a 0x5960e4810f0a6a) (w 0x5940c185e7002d 0x29f40da8c7a82cb 0x2824543416f962a 0xa84199813902de))) (q (q (w 0x34dc13185a70be2 0x3bc10e800b0b66 0x7240398999021e 0x177615c8165106e) (w 0x17e60c8853f1411 0x6d403bc40d00ed 0x2cc05b843103aa 0x1ee42f7844b0b66)) (q (w 0x265c5b08081111a 0x5c41e87d9033a 0x8c0878c0501de 0x7240398165005e) (w 0x252a2eec5dd0c03 0x1584533462196aa 0x14f41f9456182b6 0x1936143878e87e7)))) (q (q (q (w 0xd5c31c879b0442 0x102c32d8655066e 0x10c41f9856513f2 0x17d431081910ac2) (w 0x256a1f9c0731332 0x169c005894f0ba2 0x1742205cb750b52 0xa0c48645618a7a)) (q (w 0x18e40c88221150e 0x196c2088a55162e 0xa0e2b0853d171a 0xd641428a090c99) (w 0x1e6c1418337064a 0x111a141c0730ac2 0x331400585410472 0xe441e785b10aca))) (q (q (w 0xa0c4fc864314ce 0xaf42ee840b07e6 0x301417780ef0572 0x26640178023021e) (w 0x15ca141c1c902ca 0x2c32783f1047a 0xe441e785b10aca 0x27e431f864314ce)) (q (w 0x2a040dc400b9332 0x28242038905081a 0xc941ac86ef0ae6 0x174c32d86a7066e) (w 0x2664005838b0a7a 0x101c694400b80e6 0x16cc10e860087e3 0x17a42f5800b106e))))))) (q (q (q (q (q (q (w 0x301408780230506 0x2e15c81650392 0x10bc4da85250a51 0x17942fd81830bf2) (w 0x20dc6b489990bce 0x43c07782b9054a 0x2c2f081c9022e 0xa740dc402382ca)) (q (w 0x18e43cd83590c06 0x149c2b08b170cb6 0x27e43b2894f0bae 0x8c4cc897d09f2) (w 0x72408781650016 0x13f4021400b8572 0x2a1c0c88a8d1412 0x334137829b00e6))) (q (q (w 0x195c09c805502aa 0x17641ab823b1832 0x8e4cc800703aa 0x6444908a03162d) (w 0x1edc28087b482cb 0xa740b280d10102 0x114c301416580e6 0x4a44c680410bae)) (q (w 0x60a020c22107aa 0x184c020829902ca 0x16b4572863d0936 0xae415280230f36) (w 0x2c00382ef01de 0x8e2f085e31332 0x1063f184f70231 0xd5454688fd0b5d)))) (q (q (q (w 0x13140c1807301de 0x16b43cd883309ea 0x1c4cc85e70bca 0x8c41b82bd0016) (w 0x176c13741658572 0x10403685fd02ca 0x1e6c11d8007057a 0x266401188370b5a)) (q (w 0x15b2036c00b0572 0x5960c88a8d0bf6 0x6e603989df07cd 0x10bc4da85e50a51) (w 0x7260c180ef0a4a 0x2bc3db8b5b0f69 0x20409c833304d2 0x265c54389b500f2))) (q (q (w 0x1140dd8073085e 0x5940dc81c90226 0x60c2d685ab01de 0x17f431f86130bc2) (w 0x1b431f849f1962 0x1e6c11d8007054a 0x8c6b488370b5a 0x2c4cc85e70572)) (q (w 0x1b65ad87f68047 0x4fc3fa4165827e 0x10bc54389b502ca 0x1b7c605416580e6) (w 0x35ec45541b9893e 0x7260398b408377 0x2c11f8285050e 0x184c0b2422185de))))) (q (q (q (q (w 0xa6610e863d0507 0x16cc1eac2830f49 0xa141108a9f0532 0xbbc07782a50be2) (w 0xa66011800b047e 0x3bc14c807901a1 0x2eb214cc5ed0a6a 0x18fc3218bb30be2)) (q (w 0x1c08c829909d2 0xa660c182bd0016 0x71c10785f107a9 0xa6400380ef054a) (w 0x60c00585ed047e 0x2a7c54683d58046 0xf9e0c184ff0016 0x88402f80530835))) (q (q (w 0x118c02082db0ca2 0x87414b86430c7a 0x30640118007057a 0x2a340058999064e) (w 0x60c27f83e706b2 0xf9c1ac8a8d1b0a 0x8fc03982ef01de 0x14e0c184ff0016)) (q (w 0x17c42f6819102c9 0xa941ac82db0ace 0x184c0c184ff01de 0xa6402984fd18e6) (w 0x8740c880428443 0x29410780cd07aa 0x190c11081c7153e 0x13fc0298c7309fa)))) (q (q (q (w 0x1c14c8183047e 0x10a029c9990016 0x2824054863f019a 0x30642b081550082) (w 0x1c15c82bd0f36 0x10e0c889990016 0x187c321821f0195 0x6445048c7309fa)) (q (w 0xccc20c85de8153 0x15040aa865b02f6 0xae402180a9156e 0x10e0c880230016) (w 0x19c02086e50ad9 0x55458a817b00d6 0x13f4067406b800e 0x87c0358a0918e6))) (q (q (w 0x32e0c889990b62 0x13f4066c49f0acd 0x169c0358a0918e6 0x10c41b80cb0b66) (w 0x266400582b9057a 0x18fa021c1910046 0x5d4092842f195e 0x44c0aa8c8300ce)) (q (w 0x10c29a8a8d1242 0x10e00582a50322 0x12840928cc30a85 0x1ae4cc817502f6) (w 0x1372065c2431aa9 0x8ec13740cf81de 0x83e141863e838f 0x1492110c83309e9)))))) (q (q (q (q (q (w 0x14c11fc88d01de 0xcca021c0430046 0x32c42a4424380ae 0x15cc2fa85a91832) (w 0x10427a8409082a 0x1c16d863f0c7a 0x281452b426f9332 0x2a3465980648507)) (q (w 0x17d452e879b04d2 0x2de44cc80ef07de 0x9c40218327064a 0xae4005802300a6) (w 0xa6631f8c0b0716 0x17a42d981d506c1 0xae401180430532 0xe441f685728533))) (q (q (w 0xd8652e85b10bea 0xa6460c861f0ca2 0x9c44cc80230016 0x10c193832500a6) (w 0x1fe214cc6430c7e 0x131403988ab080a 0xa6601180ef0532 0x11721eac0731add)) (q (w 0x19c05c85f507e2 0x8741ea81911242 0x20dc2d885a9043e 0xae414c83591802) (w 0xc94193899901de 0x8c02982710086 0x6442b342998016 0x10c192832704de)))) (q (q (q (w 0x884011805304e2 0xae400580070532 0x8c029823f057a 0x9be2798a66847f) (w 0x190a1eac4f50c7d 0xf543288c0906c2 0xa6411f8c1904de 0x9c40218325064e)) (q (w 0x1c15e899900a6 0x30fa021c0230016 0x3372029c9c11302 0x644546892102aa) (w 0x87c10e80ae847f 0x24840aa8c0100ce 0x9be2c18191151a 0x2be0c880af1241))) (q (q (w 0x22ac10b8ab51a2d 0x85e1c987950efe 0x3361ea8c090199 0x20dc10f821d015e) (w 0x1740c88007057a 0x2c11d879b00ae 0x2a3202ec2b91332 0x17403580a98152)) (q (w 0xcac11d80570f36 0x266400582b9057a 0x1884546405d8322 0x1ae0c8833302aa) (w 0x2c00382bd0199 0x5d4092863e819b 0x24840aa80670372 0x1ac0668535151a))))) (q (q (q (q (w 0x2664021800b00ba 0x264137405d8322 0xae441b80cd1242 0xc940c880430016) (w 0x2a460c406b80ba 0x2c15c806b06b2 0x17602e83271332 0x16c41e489f31831)) (q (w 0x592035c999079e 0x17ac2f7806b0a86 0x18fc30986431332 0x15c0be816480d7) (w 0x1cc54381390666 0x2a607780eb00af 0x4840aa824302f5 0x1ac054805702ca))) (q (q (w 0xa9431f86130c3e 0x17bc2f5805d01de 0xaf400580430572 0x1ae25b83b480af) (w 0x1ac21884110a8d 0x15c020838507d6 0x10c4cc80070bde 0x10c202bc2bd0016)) (q (w 0xfac03580650826 0x83c0038041070a 0xd6407785eb0bde 0x15c19283271332) (w 0x2c021805d054a 0x1740778cb3057a 0x174606405780e6 0x1043c5406580e6)))) (q (q (q (w 0x110c6c9406b942a 0x10600382210082 0x22aa054c5651b25 0x10cc22582170ab6) (w 0x44c02084b90152 0x1ce441b859b1332 0x106141807309c2 0x128c09b81b102c9)) (q (w 0x1a431f8aeb0c26 0x3bc03580410232 0x265a020c999000e 0x16c410f804119aa) (w 0xaf415285b3043a 0x1cc02e800b01de 0x17ac0c182b9106e 0x8c02b84ff0086))) (q (q (w 0x2e02185ef00ca 0x4e40bb402385ee 0x10e2f782c08083 0x15e57086071959) (w 0x1b6c4bc896b063e 0x148448d814d0d2e 0x8e01182f280bb 0x29b40e98be705e9)) (q (w 0x186197833100c2 0x19646685b9118d 0x2dd2034c1db16e5 0x7ec1d88c15096e) (w 0x75452e85ef0b52 0x233401b87b680d7 0x7e40114037851a 0x3363328a968153))))))))) (q (q (q (q (q (q (q (q (w 0x24ba069c66701a5 0x342a741198cc6 0x5960db82a28243 0x11520bec6690e09) (w 0x320c62f41b9837e 0x83e27e84d083f7 0x28f210bc9470b89 0xe1c01f421d8cc6)) (q (w 0x87e1bf8cf6807f 0x105a110c1b11a79 0x19ac65e4243870e 0xa0e0df8a8484df) (w 0xda065cab70195 0x19ac4754037850e 0xa8e31c83e08533 0xdda15ec6690689))) (q (q (w 0x18ac069432580e6 0xc9e3308ac881a7 0x90a01fc459007d 0x44c10c42438716) (w 0xde45b80368433 0x324a195c3a90721 0x15ec2c74345820a 0xd0e1a18b3886c3)) (q (w 0x23fa1d4c1d71729 0x6bc43043b180e6 0x35440c987ce835f 0x56402a817e8327) (w 0xc34436415982ba 0x53442e43b58f8e 0xf86520865487ab 0x212c3e783d710c1)))) (q (q (q (w 0x57602d815c87af 0x2a321f3c13f0fc9 0x210a1f5c19102f6 0xc0446941f783ee) (w 0xc0406643ed90aa 0x16f43ac842887df 0xfce0868c1687e3 0x2232202c8f11531)) (q (w 0xd3443744078126 0x5e2204c9570fce 0x3b44f9415982b2 0xe9e1d384b88817) (w 0x2232206c6f50e95 0x41442844159aa6 0x12c42578b63170e 0x157421b8c64882f))) (q (q (w 0x92c0dc44438ab2 0x111e18f831d009e 0x5ba0b0c3bf02c1 0x129a1dfc53f08ae) (w 0x116c121445581c2 0x28344f744579722 0x115a22ec5410632 0x29f45e089f50896)) (q (w 0x118e4b5842e88af 0x15d224fc1131599 0x7fc5da44a184c6 0x98c133865a83ff) (w 0x12be03987e0894f 0x14f429c81dd1749 0x184c32b44b1894e 0x99c039847115b6))))) (q (q (q (q (w 0xccc43344d184c6 0x1cc5498139132a 0x96c13184d10ade 0x12c425385410a36) (w 0x13ce0398a9289a3 0x4e40a1833310d1 0x96c26887f709e6 0x129c28d82630a82)) (q (w 0xa940f1874089a3 0x15bc309832f0046 0x226444d80290cae 0x134406b859b0cfa) (w 0x774258894f0792 0x98c133853904b6 0x11c40a044b1894e 0x50642e87eb108e))) (q (q (w 0x1f94421807315f1 0x2f3c4b0874889a3 0x145428944f583da 0x134427a847110ce) (w 0xb0433e81830282 0x36042f580d70196 0x253c2d383c90bda 0x15cc32b83d90c26)) (q (w 0x76c143859b0962 0x146c12d81dd03aa 0x99c29e85390a82 0x50632184a704c6) (w 0x253a253ca751735 0x65c258c5410fe6 0x1fb466587be89a3 0x1faa27ac093165e)))) (q (q (q (w 0x29ac3d344ff867a 0x24440828683108e 0x1a0c2704501950e 0x14fe0398a428a2b) (w 0x34322a3c1a10f4d 0x1cc4f087b90342 0x152640e88b910fa 0xe141c386270ec1)) (q (w 0x49c666889a8a9f 0x15666668880824f 0x256c4fc83cf0ac9 0x176456a856103ba) (w 0x22721e7c3570cb6 0x90c5f1406580ca 0x1e544d280650bde 0x29427a424380e6))) (q (q (w 0x1942f78baf0ab2 0x1a0c21789b50bfe 0x49a27ac0731222 0x23c348847716de) (w 0x9c42f985590316 0x275c341835309ea 0x11c658842f1222 0x7740ea824303a6)) (q (w 0x158418880730492 0xa9459685c70c26 0x9841998139065e 0x196c2ec8ad50a9e) (w 0x6442b2862706ae 0xf841e789930ace 0x33c285412783b6 0x264c2b38191024e)))))) (q (q (q (q (q (w 0x4e41f081db079e 0xd5c32d82610666 0x2cc54981fa819f 0x3b44f9894f0796) (w 0x1cc0ee89110d06 0x4e413682670a36 0xccc19785f30306 0x33c2a0826106ae)) (q (w 0xe9c25b840a81db 0x15840ee80ed13d6 0xccc197853908fa 0x15041308357165a) (w 0x14e40ee815b019e 0x7744fc40ed819e 0xa944d28064824f 0x2ecc1d380610f2a))) (q (q (w 0x77403980cf1336 0x3b45b88657024e 0x15842f7835703b6 0x56c005806082b7) (w 0xd5c0ed80ed16e2 0x32c6c0400b8bd6 0xd5c2b085d5047a 0x27e40a081c680c3)) (q (w 0xd5c2b081dd00aa 0x307c11c833302ae 0xd5c0ed8b710bea 0x2c03080cf0a82) (w 0x10bc4bc865280ab 0xa141778d610197 0xcbc28d80730bea 0x14cc199805b0272)))) (q (q (q (w 0x98429c8b2d08fa 0x184005805504ce 0x16e1ab80cf0a82 0x2a1c44080ef13d5) (w 0x16c3f581971526 0x2cb4199847d0272 0x1cc0ee805504c2 0x150428d83570ac2)) (q (w 0x15600580cf0a72 0x156202dc9f515a1 0xcc449482a50c26 0x220454981390666) (w 0x15840ee894f00b6 0x1a42076c51b06ae 0x55e2388a931542 0x76c31389f91441))) (q (q (w 0x253c02a85390ac2 0x32a0adc0cf03ba 0x56c49483330272 0x154076851b06ae) (w 0x33c039800b00c2 0x18402d894e80c3 0x33c2b081dd00aa 0x253c5018a8a80ab)) (q (w 0x176409381410a72 0x77406780550aea 0xa8202ac3570ac2 0x22b202dc2650162) (w 0x6b43ed87bb014a 0x18645f81a70356 0xbf4245861d0ce9 0x22c4ae40cb85f6))))) (q (q (q (q (w 0x3fc15740cf8456 0xfdc1ff85bc81db 0x84c104858e81ff 0x21a42b78866824f) (w 0x56e5c488528283 0x1a9a0d3c22d1211 0x271c19041ab80e6 0x74e3a885a2838f)) (q (w 0x1bca0fdc6b7046d 0x11b45ef804f073e 0x10b407f83b908ee 0x2dfc3f0856f1736) (w 0x197c4dd870d07be 0x1ee2115c9110e56 0x1ecc096423d8342 0x6740d082438f3a))) (q (q (w 0xa340408d0c84cb 0x22ac6c58c2e84cf 0x1244097426d91a6 0xabe4f682f68543) (w 0x99a017c431005e 0x1ed443c88171162 0x15e45f6889485df 0x203413343538afe)) (q (w 0x60c3d68c8310e6 0x28ec4da83530d4e 0xaba1d3c0730be6 0x1eda013c02f004e) (w 0x684017c7b50b72 0x21ec40d8d0c855f 0xbbc01785b90102 0x60c1d38073055e)))) (q (q (q (w 0x26d41a986a713c6 0x17bc03985f31476 0xbc1528a6c805f 0x9944d0402f8bd6) (w 0x179401742af9242 0x9442468d8e805f 0x29e431a887d103a 0x1bbc186863718c6)) (q (w 0xff4343877b0d4e 0x227a177c8ff1432 0x1f6403982ef19be 0x231c5d585351156) (w 0x184c2f58b8c85df 0x85c31a83370016 0x1a1c3bd830d1046 0x1f6a005c07305de))) (q (q (w 0x1f6210bc89f17f6 0x138438f82170016 0x1f6426a889c8017 0x1f62005c00b11a6) (w 0x2e2f2800b033a 0x59402d81d9053d 0x6de22581b7016e 0xcc57d849d0655)) (q (w 0x76410a86bd15ce 0x43c05b805b053e 0xce04e8035036e 0x17940878d49053d) (w 0x96c5fc405b8016 0x1e3c19b802700b6 0x6c40c88073050e 0x2c01785e50066))))))) (q (q (q (q (q (q (w 0x9e03b802680b7 0x9c134825f0665 0x6c45f1805b0166 0x27401a85e50066) (w 0x22aa013c00b005e 0x10cc1368033834a 0xd42f281b7004e 0x17bc017809d0016)) (q (w 0x26d4032400b8be6 0x1cc2f585e51476 0x2c0548a51054a 0x9c1008022804f) (w 0x7f401140278016 0x1a9a013c00b004e 0xb64021402f84ce 0x179417a8b930087))) (q (q (w 0x43c633820103f2 0x18fa02dc5f3004e 0x17cc52880270086 0x2ea458940778bde) (w 0x10c31e409d8a06 0x294403b809d07a6 0x16c2f785f3004e 0x75c0fc8bb48087)) (q (w 0x1f62021c0270086 0x337a02dc2bf091e 0x43c17a407780e6 0x2760048c730c4a) (w 0x1794270868300b5 0x210202dc09d0cfa 0x9c02d809d89d2 0x26643f1405b813a)))) (q (q (q (w 0x2ce08b83ae813b 0xa82021c05b0086 0xc4260405b892e 0x12f424b847c8063) (w 0x30442f380250266 0x1fca087c11305ee 0x15ac4d78133832e 0x282427589a10322)) (q (w 0x282408981b7951a 0x15a4645856683af 0x7f6238837083f3 0x206a10ac90f1495) (w 0x85e0df81c317be 0x96e45484a71105 0x6340c4807d1359 0x97e0da845680fb))) (q (q (w 0x117429d806f176d 0x15042b48a7d1722 0x9a658f8caa84cf 0x23fc28e84370df5) (w 0x1ce467a84d91432 0xc2453c426d9222 0xbc4543429f8516 0xa86488872b028e)) (q (w 0x8e611c805500d1 0xb6623980fd0739 0x2862142c2230509 0x73c63086f909ae) (w 0x5f4147843d0876 0x5f634386e70802 0x208a147c9391629 0x26aa177c0730c5a))))) (q (q (q (q (w 0x11bc30842f180e6 0x1d7c33686f7055a 0x8442e787930eba 0xef4026801d04aa) (w 0x1b045e682811692 0x26d432f89010d4e 0x15bc5ce83fb1476 0x1f2c2f287d8855b)) (q (w 0xdc62f087d88657 0x2c121cec5e30fb1 0x13a44fa84e7129e 0x9fa1d3c7d30fb2) (w 0x2d8404981e306d6 0xa946b082f301de 0x15bc56d860d08ce 0x1e5447c86c1134a))) (q (q (w 0x1f5420e87c30d4e 0x1f6c3ee86610fae 0x58c47c42f38bce 0x1f6c3ee866105e6) (w 0x1f641ce832b098a 0x185427483a706e2 0x13a43ed83a70fba 0xcae30a87da85e7)) (q (w 0xddc1b8c28d0f39 0x159c2b2819108b6 0xdde179864b0a36 0x1f243e08191005d) (w 0xa3c295439d8fa2 0x1efc12f879d073a 0x1b9c3c38377069a 0xbcc3e987c30d0e)))) (q (q (q (w 0x1f6c330832b0bce 0x2ba410a428f8fba 0xbcc3e98a4f089e 0x274c599432b851e) (w 0x179414782f30656 0xa94609428f8bc6 0xdde49b8b7c8657 0x1f0c1ef819100a5)) (q (w 0xe4c18180ef0bce 0x17843eb80d70f96 0xbcc5cc894f15e6 0x2062029c28f0fa6) (w 0x3fc12782c90c2e 0x16342de86110fb6 0x26ec4d2863b16fa 0x1c9c309870d1202))) (q (q (w 0x144c51a87670e52 0xf7c02984bd08ce 0x1f2c2f087d70ade 0x35c57983930792) (w 0x146c3ea87c90f82 0x1f4c1798b99129e 0xd6432d4053851e 0x5342e387bf0f8e)) (q (w 0xf7c0a783f1027e 0x6442f087d70ade 0x1f5421987d30606 0x159422d879d0106) (w 0x14c29c89df0f96 0x14e2f182f3051e 0x1f620a7c5410acd 0x155428b405380a6)))))) (q (q (q (q (q (w 0x147c4b8428f884e 0x6943e742f38a3a 0x1e9c0418846873b 0x1eec041888e874f) (w 0x1f3c07c8bd8875f 0xc0c555852a8793 0xf3e07a80528797 0xc7a1f8cbdf0dad)) (q (w 0x2fba1a0c3410556 0x17cc0c143cf879e 0xffe2f388d287ef 0x21ac48b82930f1d) (w 0x1e1c547440b80e6 0x1cc3438a451436 0x10c60398a32885b 0x10c44488cf310b9))) (q (q (w 0x3e607c839c8877 0x9f21cec1a10f69 0x1cc676427d80e6 0x23341ca88d4889f) (w 0x294c08d445780e6 0x117612a85cc8237 0x11b60d0819d0f39 0x11be0a680731545)) (q (w 0x11ce03984711a61 0x11de0a6833f063d 0x10a216cc14705b1 0xbec2234491954a) (w 0xde2223c20d0562 0x1cc1b9437980e6 0x125e039855c86e7 0x18c2253c0730c6d)))) (q (q (q (w 0x1cc31944b780e6 0x139e039864889ab 0x192a27ac0730ab5 0x1cc1ba450380e6) (w 0x142e0398a1886eb 0x1e12295c0730de1 0x1cc47c453380e6 0x14ee0398ab88a73)) (q (w 0x197a2a7c0730f29 0x1cc3cc455580e6 0x156e03989028ab3 0x29122aec07311f5) (w 0x1cc60d456180e6 0x168e03989dc8ae7 0x33422d4c0731691 0x1cc4d145af80e6))) (q (q (w 0x16ce039895e8b63 0x20e22e2c0730c8d 0x1cc65145d180e6 0x176e0398c1c8bab) (w 0x244a04ac0730129 0x1cc12b45dd80e6 0x177e039895c84af 0x286a2fcc07315b9)) (q (w 0x1cc67a45fb80e6 0x17fe0398d0c8bfb 0x47a300c07314f1 0x1cc194411f80e6) (w 0x5ae039816a8653 0xe52112c0730449 0x1cc34e439580e6 0x18760398b9c8c0f))))) (q (q (q (q (w 0x12ca310c0730d3d 0x1cc36e44b380e6 0x18c603986908c4b 0x28b21a1c0730685) (w 0x1cc280463380e6 0x74603981d08a03 0x110a31ac0731045 0x1cc1eb444380e6)) (q (w 0x55e039815687af 0x33a31bc0731a95 0x1cc14f40cf80e6 0xbe039802e853f) (w 0x96a31dc07319e1 0x1cc115425b80e6 0x71e03981c68457 0x9b2323c0731999))) (q (q (w 0x1cc134426d80e6 0xa8603982a084d3 0xab20bec07302f9 0x1cc1bb42ad80e6) (w 0xc6c125832480e7 0xbec17186750676 0xc6e34286ef05fa 0x153a1bbc91710d5)) (q (w 0xa5400746498cfe 0x15bc6384295852e 0x222444582978aaa 0xb4615882d08c97) (w 0x1fda326c467159d 0x146c285464f8c0e 0x12fe4fe84be8ca7 0x2bea0d4c1a90a15)))) (q (q (q (w 0x6a4425453d8a7a 0x146c27884e90f8a 0x194a0d4c7e5098a 0x213c555884b098a) (w 0x2aac42581ad0ca7 0xd343c44655909e 0x6a442b865510b2 0x212a0d4c7e50a36)) (q (w 0x285c10e816309d6 0x87642b87e5098a 0x195626285230a15 0x1f940cb84eb1096) (w 0x19860b182bc8cbf 0x65c10e88590cbe 0x6a43f284c510ae 0x87632a87e48353))) (q (q (w 0x13a442584f10326 0x131428541938352 0x1f940cc821c8353 0x8761c28d668333) (w 0x13f451386bb10a9 0x30cc0cc884b109e 0x1314270871f1612 0x1b8a32ac1930052)) (q (w 0x64c01484e10e3e 0x13146a7884a8cbf 0x30ca331c8590fca 0x195432f866309fa) (w 0x2a2442a465f8326 0x42c27382870b8e 0x30cc513859b069a 0x12dc3c387e5109e)))))))) (q (q (q (q (q (q (w 0x64c12980a70ef6 0x195442c865f10ae 0x6644258b09098a 0xa426284e10e3e) (w 0x68c0f0410b8326 0x64e354866d135a 0xcfc0c9874b0a75 0x1b2438a853a8327)) (q (w 0x17dc2c58193056e 0x200425683bd0cde 0x1a142a789a5108a 0x29c3bd84b70356) (w 0x131450b83070c2a 0xa20c9c0fd0206 0x64c58441999616 0x1c7c27580290332))) (q (q (w 0x285c0b184c509c2 0x13820c9c4c50c56 0xa46198199964a 0x215c27484fd0347) (w 0x152a0c9c4c50326 0x5bc06883a70be6 0x66c08584f9109e 0x13e40b78c330f4e)) (q (w 0x1f14085884f09d2 0x68e26281a282df 0x215c2a084c50cc1 0x97c3d3819b02de) (w 0x64c42c884f0346 0x35720b7c7c50216 0x25bc42983a70866 0x2940fc846509c2)))) (q (q (q (w 0x15040b781b3041e 0x42c427819310b2 0x64e16b833082df 0x196c69a85d310a5) (w 0x146c17989cf0cda 0x1de428583b910b2 0x213427b81a511e6 0x131442788451002)) (q (w 0x29c39a816f1096 0x62a0cdc4e10e56 0xbcc336814b11c6 0x40c617850b0772) (w 0x1cac341819901fa 0x215c0d281a389c2 0x3f438f8b0b0336 0x11c40cc84e10206))) (q (q (w 0x2114400884d0052 0x66e0b7884b098a 0x5bc0f0c1a51095 0xd3609580b085af) (w 0x146c256cb0510a9 0xb5c3bc850b10b2 0x213c0cd88f109e2 0x66e0b7884b098a)) (q (w 0x8740388ad71565 0x196216bc3590716 0x5fc24e80eb05ba 0x3ae08583591652) (w 0x59e1ac81670325 0x4e426e80ef078d 0x394502816702f2 0x67c28280eb06b2))))) (q (q (q (q (w 0x42c0b7884b0f8a 0xd6432c849b1326 0x1f8a072c51b0216 0x213c28d80e505ae) (w 0x1f1403b80290216 0x1314285816f1096 0x5bc42587c5033e 0x2b5c20c8ab281cb)) (q (w 0x1f8c27185450cb6 0x76c03a40eb86b2 0x194c32c899305ba 0xd6407280eb043a) (w 0xa40cf810b109e 0x5bc42587c500ee 0x66c3e2819f1a0a 0x1d60b7884b098a))) (q (q (w 0x146c0b781a91095 0x3960b7884b034a 0x3ae114833b0c6d 0x10dc0b3c5e5108d) (w 0x214c075867b0df6 0x185442c8855139a 0xc1c18586130c2e 0x200442684a7096e)) (q (w 0x1dec42b8843108a 0x1314479850b07fa 0x212c0d280a70e6a 0x29fc30040eb82de) (w 0xbbc31686fb0676 0x56a0bcc6170c32 0x120c2c485f70bc2 0x19ec3a686fb0a76)))) (q (q (q (w 0x2114400884d0d42 0x64e053877b098a 0xcec19282891851 0xc1c18588550326) (w 0x3ac1e081790a72 0x694479850b07fa 0x215c05386e70e6a 0x13144228801109a)) (q (w 0x1d4421816f1096 0x107c2e140e581ca 0x166c0c1858d1856 0x21442f3885302b6) (w 0x21542f185e10c06 0x15544dd854f0efe 0x5bc42583b10866 0x6743e240eb898a))) (q (q (w 0xdcc05386e68327 0x67e0cb87e48337 0x67c4278c8103c1 0x6a6131835e833f) (w 0x2c5403880ad1a85 0x67c2a340ad807a 0x7863868554833f 0x64a131c14d0859)) (q (w 0x6d463f4193833e 0x159a0cfc84f02de 0x179c41442d7969e 0x2114400884d005e) (w 0x21540cf87a70326 0x1194208865a833f 0x116441542dd86b2 0x21b442f853885df)))))) (q (q (w 0x3bc1afc52b0562 0x3e40fe43c78262 0x6441e381af1756 0x38a07cc2df0052) (w 0xc0c07c40e386ba 0x287207cc19103ba 0xe1c2ec857501c6 0x114c14d85b481c7)) (w 0x189c1c88ba7032a 0x17640ee81d503b6 0x32b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,9150548944692199219335),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(11,131953946189999),(17,136901748514982),(18,126455515504777),(19,963884132261617799),(20,14362787926),(21,118761685377159),(22,8633923006042299809964),(23,3689646078158121992209),(24,69521204589650608743833750),(25,16107962401),(27,71335257478441286274261039),(28,65289410570967669760229511),(31,72845750544066088493457553),(32,8117288054694178029595),(33,136903090692231),(41,123709487775768),(42,1139534413333717165),(43,940939006552408592519751229491),(45,7859263322892843270280),(46,4612122900580551360526),(48,1139547053219913757),(50,13651671607113934356530),(52,1139513522277163178),(53,616563963442935335678563917958),(54,111834272093205015187308572),(57,58829241442374),(58,977383935691718710),(59,6510272537),(62,963203791195364248659031146513),(63,12322888955985366491143),(74,9150666050926625734753),(77,116010692018355),(78,136903762043084),(80,123708548259985),(81,16616688715104353277841031299877453839),(82,1139536065151049873),(83,413),(84,1121499123834757255),(85,1666466559482978354),(86,564568665895151981096003018889),(87,8264934056631018258465),(89,118211393020039),(94,117269494288329120636485649),(101,7870322672225898957079418149060642),(102,1441220604195176480),(103,3800385095994014294027),(104,2147663886),(105,1035928528602734689),(107,118761685942470),(111,64383048328715367900954771),(113,9335169526510806180013),(114,1117012016814620726),(117,584373289631422130699574362144),(118,11437373171306787553299),(124,2821381867769484301749561709134234279033102369),(127,1630361895557537869),(132,9335174029561348718773),(133,119309226704950),(135,72846267106951043732660377),(140,4612208489316382900256),(141,856740954015589664296890794010),(142,75264118786712700137881800),(143,175925820325917),(144,76473192009125538680750227),(147,1612345298024603689),(150,1085492869622636697),(153,15369207841),(160,1053968769124950074),(167,1139534415279685789),(168,128653330300961),(171,846779542068232279),(172,66497856892333821558685842),(173,1053968768856514614),(174,102264984453263),(176,25942769225122153660669548427196984680334556897306),(177,136351656902713),(178,8412728721339046895761),(179,132503365599286),(180,7302553858654304744000000899833896),(181,145657469730896578290034604044681839067154),(182,123314123386405015691821122),(183,123709622239286),(188,20106946738168114022759301738190356512),(190,20771641853318679663114797128268120081),(193,1425454),(201,12214255649),(202,626472622171558092513979244577),(204,5906292758),(205,4026990640),(207,123707273224246),(209,2454419179369407341816532271644704),(211,91277847448039477437923375),(212,1135011022429913265),(213,432),(219,118207970197537),(220,262473513392659557448776220682),(221,1080987070233772121),(226,136355616063566),(227,37783211921946417352228890),(228,12683968544),(229,1917155),(231,14905419600110310195234),(232,3959767069),(233,1837534625711849512),(235,118209782186017),(240,335),(243,2089335797133173826439968242941962),(244,13208413748962376736809),(248,10846928735012546469894),(249,10847144907794660253702),(250,10847144912192706764806),(251,1116994974383554617),(252,8412728728487885799577),(253,14905446625006609326090),(255,1040433780786364591),(257,1035923583082487942),(263,9335110972568892022937),(266,8486475169637500330190),(267,199027308748835),(268,9187559539076192723097),(270,1117015867454496920),(271,2028471242300489109506482273075206),(272,4462667441652123926058495919726737),(274,463919145969901590),(277,264950301936689644872428437518),(281,10994520702001000833034),(282,10994736874783114616842),(283,10994736881380184383498),(284,1139534413333651629),(286,16107307041),(287,8265132239754171080737),(289,8892344039765488893968),(290,76473192009122789901680778),(291,131953878032435),(297,1116992771535577142),(299,1117019163707097185),(300,113259898847265),(301,8634085146068742012954),(302,1053958323832209555),(303,1026944424528289937),(305,68725651243067),(306,1085491215791685665),(307,5132043911673302775957305420914833),(308,435578046347533668746836626380672511188998),(310,123314123386399516724035609),(311,4612208489314503753760),(317,1139542659805175976),(318,7785431127),(321,2515288694122941222529935329083398),(322,792729752825872427),(327,856755456070445147123125329946),(329,16107405345),(330,8412526042863006523531),(331,59380809392170),(332,4612231007314788188192),(335,25841274978329),(336,4966318099),(337,626472924550627491053938786504),(339,136123914096138964260731154650879536218118),(342,168798166894700920821188868643951332343842),(343,16174415905),(347,11289668611578937106450),(350,9335043359741414146080),(351,16107651099),(352,8486340044054479618216),(358,15089733922307694616582),(359,37480722136060135406370850),(360,1396163717200535590),(361,2515308499047396165929477815418908),(362,102816485294234),(363,8412728726288862544029),(364,12766687287315572318227),(365,16443482301),(366,76472860116363095112392857),(372,1396163716999209010),(375,8892393620596902437009),(376,66527433523256),(377,14315123814493904764994),(385,9335137994166656237728),(391,614054529363309102598229131288),(395,91276150149420264703877134),(396,1139534415279661201),(397,71952335094390630085134960507564015639),(402,175925887369248),(403,68727597793372),(404,32439284351002),(405,127005875363891),(406,56826413423925238221193362),(416,1414162722144362522),(417,14020088509751536082989),(418,12618036865013211848759),(422,537328847096122236276697055372),(423,2515266397298923014271456770277404),(425,24832032869),(431,614085967227491232437561122838),(432,1612345298226266150),(435,6510051384),(436,1085492868750647441),(438,247611886577249404253492232224),(439,792375319070627035314632597536),(440,684626311486234648),(441,175925887434800),(442,175925887434784),(443,131953878859837),(444,175925618933792),(449,972895730301067417),(454,96722330548270654896406560),(455,1121528812863414350),(458,68726658097231),(459,8486475167988299972808),(462,126453501706273),(464,12027664488512367419398),(465,103375185313602399407554632),(466,190221015138363),(467,927841588460568591),(468,9298280541413661024423),(470,1040449725315375251),(471,1117005966950203407),(472,53332220182560),(474,1116994972370288697),(475,1139547611097399374),(479,9187505493128194007185),(484,846818694612989590738297348151),(485,9335137994166656229536),(486,72845344589573134576918664),(487,123705259122711),(490,113262180548635),(491,8264979114618329497632),(493,1121515068901195977),(494,24830951459),(496,139104597278893),(497,1085497268139065425),(498,65289410557456870878118033),(499,100066027552795),(501,8265132240304329556001),(502,136355549462585),(503,11806479223651947700256),(504,896330854763928050466967797802),(505,7932807100959110078600),(507,1695790),(511,16644431992),(512,1441220608355901472),(514,564565645203929936007949082760),(515,131955220144143),(516,138550948626493),(517,131953878859824),(518,2957639),(522,1080990368231252039),(523,103371644007166285533864018),(530,4026925088),(534,563000534983204890),(535,416),(536,43433863675930),(541,9298086856930588098586),(544,66496823744058005826723980),(545,8276094665860160089353458796740640),(546,347),(547,6368939089060312379136007819632686),(551,7600896313664087523350),(552,132506252353551),(554,56826413324833400894414988),(555,1135039063196885071),(558,32947139636544433706827810),(559,1288077327485755417),(561,381),(562,1139534414742790297),(564,247613398214211335395356065807),(566,10201727009),(567,43434668982289),(569,68727597711447),(570,1414189110826254383),(571,172631714652210),(573,11677589519),(578,112443752373287389384572978),(580,14942159963120948363279),(581,14315123789751940145186),(583,157236001456153),(584,55497297280407560090479289735984594958),(587,1585320401054597152),(591,8597223188624259342489),(592,1139547061341266093),(598,9335169514964658864182),(599,58830046773327),(600,1139534415615557660),(601,48384350666774),(603,1693419988130267224),(607,8154433776309922652310),(613,6577340466),(616,1139534415615557665),(618,1693419988130267192),(620,123314123386405014953541657),(622,2147696662),(623,14429577351),(624,428),(627,1711436585663037500),(633,6174728218),(634,1585320401323032608),(635,1121521666105114777),(639,927827290380279867),(640,7600878292671192629274),(641,1711436585662906428),(643,118761684885527),(644,819754099772031030),(645,53332488683552),(650,287),(658,43433863675926),(659,1139544862318362829),(660,111834272426525270594928690),(661,30790016974870),(663,123314123386407213708361757),(665,391858252860178502),(666,15033630753),(668,66528238829624),(670,9335169515515220246733),(671,32439351566358),(673,1139536064882999453),(676,1950190589710819342),(678,16711065689),(679,420),(681,1504253408134668358),(682,424),(683,1378133375638200343),(684,56630755123279),(685,58830784872486),(686,53332488618016),(687,1925166),(688,32989308665882),(689,203426094538802),(696,1053968771675086944),(697,43435675926542),(698,1139547061341356205),(720,1621353597059530792),(721,481918149437308975),(722,1932092074401251350),(724,26391433527334),(727,436899747228770336),(728,1441182670238515217),(729,463901001410535438),(730,74962293209714411527602344),(732,1666390692912095282),(738,53331481591834),(742,32947139636544433371283490),(743,1639378441399271468),(744,32989308600346),(746,32989308706842),(749,3959685134),(750,3959685142),(751,463901001343385614),(763,7785431122),(764,11807033199947459985440),(765,6174687258),(766,1585320400450592800),(767,1072086299601816100144589045774),(768,3758489632),(770,136904567431383),(771,2147721230),(775,113260167282721),(782,58830449360938),(784,1745010702),(785,12618036865563303231567),(786,824191721117319194),(788,138554908508340),(792,7785300018),(793,3579064711049474424846),(794,4026990624),(797,481918149437284378),(800,136904768684149),(803,7785340978),(804,311),(805,8634112167667311427626),(806,1558361476728217659),(807,1053928081825464334),(822,14351864145614343323654),(823,1666400589724663858),(824,14499438098204019736582),(825,14647012050793696149510),(826,14315123789751604543522),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,14362820694),(831,3449143),(833,3514655),(834,3547451),(836,3858165046749624543627380540409872119138213894),(837,123709488226505),(838,118477903405421912725274630),(841,3514653),(848,14499591230488700059682),(850,14794739135668052885538),(854,3186983),(855,3285287),(857,3186987),(860,1022662088029662530512739385376),(864,3547439),(865,247603725700719154157431570448),(867,3186995),(870,3350835),(871,8486470661086043586694),(874,3547447),(875,927840490828922958),(876,3383611),(877,3416379),(880,13208332681418425950255),(887,3547457),(889,2028448957264014187361744988487686),(890,3187015),(891,14647165200672710262850),(892,14942313105852063088706),(893,15052993570294320398402),(894,3285329),(897,61479310120979048118855463603131711554),(899,3383631),(902,3481935),(903,3514703),(909,3449175),(911,3514711),(913,3383643),(914,247614305056154502556540813318),(917,3514715),(921,131951194357894),(924,3514721),(929,1630361895557636173),(935,1441220604195176496),(937,1080977166776803345),(946,9335137994166656245969),(956,68725987016736),(959,3449191),(961,68725986951200),(964,68727597662268),(968,2892111),(969,37480722140563735033741346),(971,2068998919981883390543564107759622),(973,1026919683100868776),(1009,1121521666105204940),(1025,1013430876330262673),(1027,93700606493217123155779634),(1031,963869287847886934),(1033,1008886590141939808),(1036,2454431560583041301546289728946210),(1043,1135006073687965820),(1050,856684733725530249477381898246),(1051,138555177107636),(1055,1396182408629755942),(1071,8265105217604838694970),(1087,123709555343393),(1132,196819561537603),(1137,1558293301570953227),(1138,157234122457110),(1139,10552654605132086648854),(1143,123157785346075),(1144,1026940026482163865),(1146,126456320278555),(1152,3481959),(1155,3547423),(1156,11142297321521979711530),(1157,100617059221639),(1162,1288077326143643680),(1163,131951864815675),(1164,1639378441399263276),(1165,157234122457102),(1167,15975362285431414972430),(1168,15033565217),(1169,1396182408629731366),(1170,4612167947020373565454),(1173,2629947),(1174,136904768675993),(1176,1540287703248658454),(1177,1139513522008596634),(1181,4612208486565724749856),(1182,4036603678768488501333539082732380446903304226),(1186,65289927034732197483986958),(1188,72538648572195291275821096),(1190,9335079445721024561305),(1191,1139536065151606984),(1192,3481903),(1193,16980418780),(1196,2176968032515577298966),(1203,1040432131183337622),(1204,9150593984536427307062),(1205,3416445),(1206,1117015865104793657),(1208,14315123807345938333762),(1209,16980418748),(1210,1414163272303042586),(1211,9335137994166656278737),(1212,3416411),(1214,1139547611097473240),(1220,1035930179346415677),(1221,12766281919373274439758),(1223,123155772080155),(1224,118211795427475),(1225,136355885293748),(1226,1035913683047768091),(1228,2040037),(1230,102816619372691),(1231,842273197286178962),(1232,10470162465),(1234,3449203),(1235,6494024117452704669832),(1236,1711436585998450748),(1238,14351864159359312551942),(1241,2170465435547780508135207559380998),(1242,3416435),(1243,11142315338119445266446),(1244,1135043459364593742),(1245,3481963),(1246,1396148323836420118),(1249,9150639005139001606187),(1250,1288077325875019805),(1252,11806461172968749006865),(1253,125359158403281),(1255,6973711533054597242934),(1257,136905372664009),(1258,13355929156954645553199),(1259,3416427),(1264,131951059410991),(1266,8486470663288824971398),(1267,14228807815),(1268,118211594215559),(1272,247613398214211335395356065798),(1274,1026944424662982860),(1275,123159127375905),(1276,1121521666642092236),(1277,128657893703713),(1279,1914056233065988110),(1280,14228807835),(1282,14564352146),(1283,118210788769938),(1284,10470228001),(1285,123709555318944),(1286,123709823721632),(1289,1121530462131003561),(1291,68727597629496),(1295,68725986967626),(1297,1121520016703504534),(1298,68723436552224),(1300,1558304301116940317),(1303,1288061931168702486),(1308,12987052816778052313120),(1316,118761685926023),(1317,8486475169637500305608),(1318,136905574064343),(1321,1288077325875019802),(1324,1013428127618302105),(1326,136904701575337),(1327,1747464832456163372),(1328,113259361976353),(1330,891425031574011810672575840326),(1331,139104932790485),(1332,1012721393541574235948188811274),(1333,1288072926284955665),(1337,15089999657227509891106),(1339,104581381609634147943546934),(1341,1085491220019650705),(1342,123708816728209),(1345,1035928531555983534),(1350,15033663521),(1352,14430118089),(1354,901329760961706433388141428779),(1356,65289927079803932852248712),(1363,203421664575586),(1374,1630362445917511759),(1378,190221350682683),(1381,1823994135250690054),(1383,1558304300445851707),(1384,127008090284233),(1385,1085481871217631337),(1387,1139547609687875765),(1388,846779546498138282),(1391,968376736504135827),(1393,1139539913106366621),(1394,136905372663977),(1395,7969754636150751019153),(1398,139104932790453),(1399,1139547609419669702),(1402,1288077325875019790),(1403,1026942225639629000),(1406,1338782651207984607975840436797446),(1407,203421664428114),(1411,76473708756678421285077164),(1413,188022394642502),(1415,12323506033796712022030),(1418,1026944424931295389),(1419,9335174022963675136160),(1421,1950089428668301334),(1422,1639378441399312428),(1424,14905419600110645796898),(1425,262466865186225991416331493382),(1429,3506273),(1430,103366643761299),(1432,15975704552955713871886),(1434,134702389682322),(1438,127005875363990),(1439,1396148323836420134),(1441,7969714102104837243027),(1442,157235464585233),(1445,29922832695026112912244742),(1446,777520038636113978410867761199),(1449,1139531665762648237),(1454,113259361722383),(1455,12322888959833724805134),(1458,927843788289327131),(1459,131953878859803),(1460,16107405339),(1461,100954161410918086504693774),(1462,68723436568618),(1463,163425616307353245215308726278),(1464,1139547061005811892),(1466,127558852591782),(1467,1080990366620311591),(1473,136354475212833),(1474,972895731240321170),(1478,9335151511563211866284),(1479,123709823385689),(1481,1121530463741853863),(1483,1139547610761617589),(1487,1085491219751206945),(1489,13355929156955920621615),(1491,9335151509361906786461),(1494,8597218685024632193230),(1495,1080981022584717456),(1496,190221350682650),(1497,16443400338),(1502,1085491219280551951),(1503,136903694819527),(1506,927841582420713487),(1509,1582191371073917348503010435743750),(1510,1612347497450889254),(1512,8486470661086043488339),(1513,9298194954321929101383),(1514,8855450581309045489808),(1519,1630361895557521450),(1520,111834936590391012962910258),(1521,10470252679),(1522,1612416766884765734),(1525,1139543211641249949),(1530,138554908500148),(1531,138554572218485),(1535,123615100178949695544115210),(1537,8412557571358731853959),(1544,118210050842771),(1545,127005875388591),(1546,8523422685585472848022),(1548,76472970648196653763477643),(1553,8486430115490425069607),(1555,1008919573410086987),(1556,1974318),(1557,8633913996085943459883),(1558,1008905284121591904),(1560,12483526683),(1561,117659959230487),(1562,100953939941889616323723278),(1563,1035926881885814886),(1564,123323642009937538569273382),(1566,9150620988537844391975),(1567,1504245711217672239),(1569,1396163716999208998),(1570,3367548648892260790728930442054176270729756678),(1572,1008919572671488015),(1575,59485386955573298366970991795922845730),(1576,16711983320),(1577,100953940049993599566864398),(1579,594274089419844137426158207116),(1580,126454038577185),(1581,66524144861216),(1582,1288072928097067040),(1584,122408351372412926619615298),(1585,1441218407722090521),(1588,127005875183751),(1593,136905574064281),(1595,247607957051781782249547120655),(1598,15975704552955713945614),(1600,1026944420635943057),(1601,14362001441),(1602,1139540463197847709),(1603,792729753094307879),(1604,14351864157160289263626),(1611,1026944424863801489),(1613,9187564041576979857568),(1614,1116992773615460380),(1615,1892398),(1616,1135043453593067613),(1619,1288059732145324039),(1620,108816532174561988472799270),(1622,1711436585662947388),(1624,68915671624569631903293579),(1627,9187527987488173162550),(1628,1121523865866739916),(1629,2515266397298923009767857142906908),(1631,108202661326189092844003375),(1636,108816532386240517144068136),(1637,10551929466763308433433),(1643,76473450448206100000374941),(1646,66496823744058005491163275),(1648,1139543211641364653),(1650,76473745654666872011554973),(1653,481938491744428046),(1655,1504246261309030447),(1657,68723436544032),(1664,11142090152090762821673),(1665,2535548817784198423396314847182882),(1667,102266795638811),(1668,66498483964537087903039633),(1669,1121528812796190873),(1671,166029410197518),(1672,7969808679346547925142),(1676,13208332681419566997542),(1680,1117005969499996217),(1681,9150404814659709632569),(1682,7969952794534623781014),(1685,131953476337832),(1686,1666385744035799095),(1689,1558304301452484637),(1690,190222692925451),(1692,104580717310647218790326330),(1693,13208350699117684908079),(1695,1630361895893065770),(1696,1288061931168702478),(1698,1080992565912002603),(1699,10552465453942837608470),(1700,100617193595030),(1702,86445796998759650817335328),(1708,1414163272303042589),(1714,138550948364315),(1717,235851150450758),(1718,9298212957725321977899),(1720,91284451130204739908780043),(1721,69521020050158875686846614),(1722,1135043461646057528),(1723,1117021358502240355),(1732,1414163272303001629),(1734,9150593984536695742522),(1738,131951596871737),(1739,8486326528306989678726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500068 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c2030c0610ff5 0xd7c42f84a90562 0x128c5d380610a72 0x176407c80e3032a) (w 0x77418182df0052 0x2e9c54640f98322 0x6440ee83030bb2 0xc0c07180f90c26)) (q (w 0x15d2071c19103ba 0x128430140f986ba 0x126429e839107a6 0xf842ec81dd1396) (w 0x38e0ed80e31326 0x6560ed835716e1 0x2a32071c5d901c6 0x6440ee83cb06ba))) (q (q (w 0x7f6258865c835f 0x38e07181af0ae9 0x38c1ae830100c1 0x25dc58b40618aea) (w 0xbba071c1911936 0x150c5f541af8b56 0x24842ec81dd035e 0x1840718061151a)) (q (w 0x1764642406183ba 0x77467240e386ba 0x1c6c1e441af97d6 0x13dc014854f0a16) (w 0x15140d784c50fc6 0xb7c0718beb0a36 0x38e07c806103ba 0x50c07cc33d0ba9)))) (q (q (q (w 0x6be0f685a88287 0x1dcc3a881690909 0xbec17e86a50cf6 0x2f7c13a822a82d3) (w 0x17942f3885d0306 0x18d419b865b0a36 0x201443481690c02 0x924322886310b6)) (q (w 0x26943bf80610bb2 0xa6e2aa89bb0a9e 0x7b4177c28b189d 0x179c0c181ed06c2) (w 0x153c3bf82490c02 0x5a417083608607 0x18340e082a90606 0xa6c1ab86570c26))) (q (q (w 0x1842ec82490c8a 0xa6e2a789a50efe 0x2eb2170c5e51115 0xdc2d586390546) (w 0x55c11180290b52 0x7b4170841d00d2 0x146c309861f0306 0xd5c32d86570bce)) (q (w 0xb7c14d856f0282 0xde2f0862b0bb2 0x6540fb83370c69 0x22220abc5d90aea) (w 0x146c51481958bca 0x23143fa83570cb6 0x55c2f0803710ce 0x176416f842f12f2))))) (q (q (q (q (w 0x1fd201bc0e300c2 0x356207cc99501f2 0x50c01b4157867a 0xa6e2b787f68287) (w 0x195c30985e100d9 0xa6c0b4406d8bb2 0xcdc31a85e10602 0x50c3ef87f100da)) (q (w 0x153c3bf89a501f2 0x92432280370562 0xe3201bc0e300c2 0x178c01b406192da) (w 0x65c09f8430806f 0x28242a0853480db 0x38c05084d081c7 0x1de2071ca8d1342))) (q (q (w 0x212c26280f98326 0x1dc014414382de 0x213c27b87c50fc6 0x17da03bc16f1096) (w 0x215214dc46b091a 0x68c58542a38bc6 0xf040bc82d28607 0xbc429c821104a2)) (q (w 0x1f140b185f918c6 0x215c181802911e2 0x1de428f871b0dce 0x153c05383b100ee) (w 0x200442684c50a16 0x57c4278193108a 0x1de0b7884b0216 0x87408581b101c9)))) (q (q (q (w 0x12b2072c07702de 0x58e03b810b0a8a 0x14744d2850d0e05 0x142c2a7861d087a) (w 0x2114426815b0762 0x30d20bcc8530326 0x10e404284970f22 0x30ac0bc85ef108e)) (q (w 0x2152042c8290326 0x18ac1fa80850bc2 0x142414e80ea810b 0x2fac2eb865b06b6) (w 0x42c2a2819310aa 0x56c30e40eb80ee 0xfa44298c2b0546 0x5e6414807707b2))) (q (q (w 0x174c4298c2b052d 0x17bc20d88510b8e 0x10cc075884702f2 0x131404287a700e2) (w 0x2164085854502c6 0x5bc42580771052 0x212c0c984c50762 0x335c42a408582de)) (q (w 0xd6442783850716 0x1dc42c810b010a 0x88c14b40858286 0x2b6442985c710a2) (w 0x2b5c2f6865b0be2 0x2162075c54506b2 0x131410e80eb01f2 0x1dc0b7884b0216)))))) (q (q (q (q (q (w 0x179442a40eb810a 0x13141d88439108e 0x1e9c0b7884b0326 0x1d408580eb0362) (w 0x8407e868880eb 0x176c28e814d0772 0x1c6c4bc8b0b0332 0x142c2a7842f0762)) (q (w 0x200442684c50052 0x5bc4258193108a 0x1d4421807707ea 0x182430e885280ef) (w 0x211c19185190bd6 0x534044804b009a 0x176c21789790db6 0x2f45e540eb8326))) (q (q (w 0x3ac33c866d04da 0x177428e80f301e2 0x213428583b10bb6 0x13140c988451002) (w 0x214138816f1096 0x13c43e280751086 0x17cc1d3407780ee 0x210c2ed808501ca)) (q (w 0x1d60c9807700ea 0x138203bc30106e9 0x12bc44340858b4a 0x22dc4a985f30a36) (w 0x7f446140bd8bda 0xe2419b833f067a 0x4a072c5850b0e 0xa1c146860308b6)))) (q (q (q (w 0x160c0ee81d903be 0x662075c8bb0b0a 0x1f4c262880f01ee 0x161c6398c510c0a) (w 0x3e60ef81dd03b2 0x22dc413856f08e5 0x7640ef85ed017a 0x365a05ec47103ba)) (q (w 0x221c005819901de 0x77461b880f0ab2 0x22ea005c1df03b2 0xdca085c8b70bc2) (w 0x230c3178657066e 0x42c2b784730bee 0x2f40c180eb0016 0x161c23880a70dce))) (q (q (w 0x30dc07c88bf0b0a 0x7640ef81dd101e 0x76413882c08017 0x17cc44340bd83be) (w 0x60c2f688b7159e 0x21942178979017a 0x77c0ee880f08e2 0x2a0a005c00b03b2)) (q (w 0x4c22d85b50bce 0xe242f28887168a 0x7740ef81d90b0a 0xa9427086831176) (w 0x21940a680e50ac2 0x3ac614401381f2 0x1f4c22d8a58817b 0x644099819d04ca))))) (q (q (q (q (w 0x1f4c275810e81cb 0x2f40728379061a 0x4c0d586ef1176 0x2e07c88bf0016) (w 0xe4c45b83df187d 0x9fc0f185990bd2 0x4e2c185810126 0x1c3400985ef110d)) (q (w 0x60c075855512a2 0x348a005c00b0be2 0x7740ec81df1332 0x2f40728c5a8027) (w 0x22ec4cc88bf109e 0x19246218897017b 0x4e005884f0026 0xe6c0f683f7110d))) (q (q (w 0x12d41c98599186e 0x7642c081df08e2 0x1c6c0f1858303ba 0x77c0ee880f020a) (w 0x2c427854f03b2 0x2e00580bd0026 0x12da009c14d0ba9 0x24c11540bd898a)) (q (w 0x20542bb85e5110e 0x2c452852110ee 0x77c0ee81d9104e 0x22da072c5e70306) (w 0x22ca072c0e50bc2 0xfc2072c0e50bc6 0x30dc2b7842f13ae 0x7640ef85e30bca)))) (q (q (q (w 0x178445b822d03ba 0xf8a075c5e70306 0x160c212855d050e 0x254c28d83370b0a) (w 0x25cc1ac87f3035a 0x229407280eb10ca 0x45c485400b8016 0x22ea075c09501cb)) (q (w 0x296052800b8016 0x26407cc1a51025 0x15ac29a410b9242 0x5da08bc191021f) (w 0x337202cc05900c6 0x16454640638362 0x2c12f40598322 0x50e00583908267))) (q (q (w 0x253a0b1c00b1299 0x2c478416f8016 0x6b6005876482f3 0x27e20ecc00b13e9) (w 0x2c00841dd8016 0x3e005800e8023 0x13da0efc00b1395 0x2c2a141fd8016)) (q (w 0x97e005879a843b 0x300a132c00b15ed 0x2c60a42a38016 0xb4e0058c968583) (w 0x3062181c00b1901 0x2c58a43238016 0xd7e005836886af 0x592096c00b0259))))))) (q (q (q (q (q (q (w 0x2c65841658016 0x1ae005806a86c3 0x32e2107c00b041d 0x2c1df43698016) (w 0x7e600581f886e7 0x326a133c00b04cd 0x2c14a43858016 0x2b600580ac852b)) (q (w 0x101216bc00b05ad 0x1244215400b8016 0xe3617286008713 0xdec270870f187d) (w 0xe921c8c18306fa 0x15521bec37f06fa 0x7b42c983a59202 0xe041bd85e7105a))) (q (q (w 0xe9e43e85e310f2 0x132a1bec44506f9 0x36221dfc37f0702 0xdf442d43c1867a) (w 0xf1e2f2887c86fb 0xe461e3839110e1 0x164c46c820b03e1 0xe9c000838106f6)) (q (w 0x21e2000c39104e2 0x1b2435780011826 0xa94164877f056e 0xe041df85f70a9e) (w 0xe9c422837f0006 0x61be83110722 0xb742b4812d08c1 0x150450680a502c6)))) (q (q (q (w 0x2240a5818a8007 0x40788bfe82c7 0x1f3c07a84dc83e3 0x1f2c24788808417) (w 0xb7600b886a8593 0xdee144828b0cf5 0xdf6504813308d9 0x11e406f437f8a6a)) (q (w 0x954145879281bf 0x234c1f7886a8703 0x18d21c8c8d510aa 0x21342ff43a787da) (w 0x24c13f81bd071a 0x15544a881ab0a4a 0x22c336438d8002 0x3222045c0010122))) (q (q (w 0xa040008431009e 0x304163848b0116 0xfb417582e718b6 0x207442a8b7711a6) (w 0x153c33f888d1172 0x22e1d3855512a2 0x2c8464484891ae1 0xbac06082c70916)) (q (w 0x19fc4a88683100e 0x155427083a718b6 0x22e41388b770a9e 0xfb44698855103a) (w 0x743cb40918002 0x2142668049028e 0x11c40cc80d109ba 0xeec25b43a78002))))) (q (q (q (q (w 0x1bca1dfc59d0b1a 0x144c28c80490aa6 0x134c26489f10ae6 0x205a024c00108e2) (w 0x70e0de81c31a32 0x10dc0b18c8905e5 0x13841d8850b0d06 0xeec03943c78002)) (q (w 0x1ce000855105e6 0x33ba1ddc3951195 0x6cc09841e183c2 0x18d21e4c0e109d6) (w 0x9d46a043cb86ee 0x102c2e8868307a7 0xddc3fc886b09c2 0x28c6a043e18526))) (q (q (w 0x1a0c155824b041a 0x15842e883cb0816 0x22e440e84e109ba 0xa4c1bb87f910d6) (w 0x1d442d040a38002 0x12cc21183b08797 0x1f6407b80d10376 0x3de45581a5113a)) (q (w 0x28a0ddc3ed1ae9 0x31dc2d440a396ce 0x42aa8951136e 0xfa62b788cc87c7) (w 0xd5a07bc0f71119 0x143431143ef89f6 0x1384387871f084e 0xfc644688c7082a)))) (q (q (q (w 0xe26270870f0711 0xe221fac5d510d5 0x2b405a43898866 0x2b62258165016e) (w 0x6cc16b83ef03f1 0x59628d84f2816f 0x256216bc10d0791 0x2f7a1f7c86b057e)) (q (w 0x10fa1fec3df152a 0x3224389816300f6 0x428e82f30dee 0x102e00089b2880b) (w 0x12208c0010ce5 0x433b40058002 0x10660008678882b 0x1be220ec00114d1))) (q (q (w 0x44b8441f8002 0x109e00086fa8847 0x19c221cc0010cd9 0x4565443d8002) (w 0xb3600082cc888b 0x79a229c00116dd 0x440c41e78002 0x11ae0008c6088b3)) (q (w 0x1222246c0011889 0x464444898002 0x124600089ac891f 0x17fa24bc0010a5d) (w 0x426c44998002 0xa0e00082828937 0x5aa24ec0010d71 0x4153416b8002)))))) (q (q (q (q (q (w 0xdb6000836c854f 0x2f2a0b6c00102d9 0x40b044a18002 0x110e000844282c3) (w 0x8aa017c001005d 0x4136422b8002 0x9a6000826884db 0x1f2251c00115f9)) (q (w 0x4156407d8002 0x5f6000817c855b 0xbca253c0011a05 0x40d142f38002) (w 0x2ddc58d81aa8003 0x11620d1c8550306 0x2a403544ad8696 0x62c18b832480d7))) (q (q (w 0x6ac34186ef0d82 0xacc17640a989c2 0x23040b588d0862f 0x69445744af904a) (w 0x16f412784528963 0x2f32229c3df17be 0xc2c33a43a5874a 0x100421286010696)) (q (w 0x1f1a259c0a70dce 0x191a25bc85d08be 0x145422f44c9854a 0xf8222fc8910fba) (w 0x123c33a43e196ce 0xc74027831e8997 0x22ac18187d8863f 0xa4c11e81a5033a)))) (q (q (q (w 0x38401a8732847b 0x4c60d88131026a 0xb8e2b082e309b9 0xcec48089a502d1) (w 0x15542a786010ade 0x233462d8a25084a 0xfba268c81d1172 0xa9a269c2ff01ea)) (q (w 0x1b9c36a823106de 0x29c0d583290bb6 0x22e446384d109b3 0xdb2271c8cd103a) (w 0x138c2f7888d09b2 0x1366466881d1172 0x40426c833b0c69 0xfbe43582bf07de))) (q (q (w 0x1ee21fac2bf07e9 0x13c4023807b0262 0x62433e80ef091e 0x145440e818b14a6) (w 0x22e440e8675057e 0x134c3ec413186ee 0x10e433a41318262 0x13de2ea819289b3)) (q (w 0xa5a09bc1fd026d 0x144457f41fd855a 0x13ee0a58418855b 0x14cc26684c713e1) (w 0xe6c2ac847105b2 0x1384395871f0d06 0x14261cd85728a0b 0x1da123c24710a9))))) (q (q (q (q (w 0x582286c9751256 0x15741b384250d26 0x58609f8b2b0a16 0x1062288c51b0579) (w 0x34426e808f028e 0x2004426826d03e2 0x1456270868302c6 0x10d421483f90ab9)) (q (w 0x20d2214c4e10e1e 0xdd228cc18b011e 0x147e15b8305058e 0x1462297c0f10829) (w 0x101626e818b080a 0x1a32299c43905e5 0x23940478539887a 0x108a29dc1631236))) (q (q (w 0x58c24783c709ae 0x101229ec4e10d06 0x1cac3418435086e 0x81c361440589c2) (w 0x316c49183390676 0x10c40c1454380ee 0x151e24c81aa8a8b 0x4d22a5c0f50a49)) (q (w 0x1e245c14551806a 0x10f621e86fe8ad3 0x2bb22bbca9106ad 0x44401c458189e2) (w 0x3a423e403989de 0x247c0d54583897a 0x11f22c2c8a910c2 0xac058405b80b6)))) (q (q (q (w 0x2482015c191006a 0x43c0c8802b0ad6 0x5cc01c402b8322 0x248201cc56d06ae) (w 0x45c08880390aa2 0x2a32015c1910056 0xae0c8802b0ad6 0x218201cc1a5114d)) (q (w 0x137c058410f834a 0x5e40388191006a 0xac2758921151a 0xd5c2b3402b86fe) (w 0x11b449089a109d6 0x45e01583d10322 0x14d40b9c1331411 0x4d201ac117006a))) (q (q (w 0x6441be811109d6 0x279c5244117806a 0xd4088812f01d2 0x45c0c88a8d0a6a) (w 0x13941af823c806b 0x14d401a802b1242 0x39c0d4402b822e 0xd6033806302f6)) (q (w 0x2c405a821b0089 0x7642bb8566808b 0x4c0cb87e680c7 0x4cc20481d70326) (w 0x1182009c173014a 0x2d627581911416 0xf141e8805b0975 0x16e2758191016a)))))))) (q (q (q (q (q (q (q (w 0x2d62ea83650a7d 0x1ea40a6805b01de 0x268416b812d0342 0x2e1202dc01308da) (w 0x2ebc02d81930226 0x268427582d7025a 0x11f2009c01308da 0xe2c20784130882)) (q (w 0x17c40f0818280b7 0xecc1c989f70866 0x44600983c50056 0x45e1ae835b001d) (w 0x130c02dca0100b5 0x5e42728a8d0322 0xa1c057412f8a6a 0xc0419b815d0336))) (q (q (w 0x4940c9815902ee 0x4bc0948113021a 0x2e0c0888a8d0322 0x5e420981df09e2) (w 0x2d2057c0130a6a 0x12e407784930082 0x35a020c1910982 0x102092c111015e)) (q (w 0x3e4033812501d2 0x43c4908a8d0056 0x44405783830326 0x50a020c0130a6a) (w 0x12ec01e847900b6 0x2bc020810d1532 0x2a3429a81910222 0xca009c0131242)))) (q (q (q (w 0xf60098921089a 0x112c23680b71341 0x21fc009c013007a 0x6440868b42807b) (w 0x16e2f2823c8083 0xdfc009819114b1 0x185419f84e6815f 0x49633d84268223)) (q (w 0x30a2094c0af0065 0x17844fd8d3f045a 0x27dc01c842f13ae 0x16c057810f0252) (w 0x1e42d9818280b7 0x2e40588287052a 0x2be03380e70246 0x12f40a180db1a11))) (q (q (w 0x48e08680e11322 0x2e0c094c33f0f11 0x43c258804109e2 0x10628d8357043a) (w 0x315a097c4ef07c9 0x44404f84b10bae 0x10bc0c9896b12ce 0x6442e3826b0baa)) (q (w 0x312204fc3370056 0x15cc387872b051e 0x259c27b415989c2 0x106c1ec81590306) (w 0x130c4fb8393013e 0xeb419b810f1706 0x13c409c80db01b2 0x48c0bb817f09d6))))) (q (q (q (q (w 0x4bc0a1804100e2 0x43400680130322 0x106070805b1322 0x43402083c91241) (w 0x13da020c10d036e 0x5342b48643093e 0x12c4087833f0a36 0x2a3402d8ad1043a)) (q (w 0x160c0bf409f807a 0x175405a833701de 0x43c0c9814d0322 0xac02080f900ce) (w 0xf404f8921151a 0x12f4692847c813f 0xf454681910226 0xd3201ec09f0082))) (q (q (w 0x6441f5817f02ba 0x4a204fc921151a 0x27c10e84b10a36 0x2e0c08784ef0026) (w 0x10407c806709e2 0x13ac4908a8d0056 0x26a4258409f807a 0x366546851b043a)) (q (w 0x171c2e989d513f5 0x36420d8221006a 0x64421789d712d6 0x24845468067021e) (w 0x5744fb80358306 0x4c085805f012e 0x2e0c27284ef0286 0xac02080f909e2)))) (q (q (q (w 0xcdc01e84eb1242 0x118c088405f813e 0x16420d40978b8e 0x1664908a8d00ce) (w 0x9940b885f10069 0x45c258809700b2 0x2c44fb803b0256 0x27c19b805f0bde)) (q (w 0x3e40a18b8300ce 0x13c45468921021e 0xf427584e509de 0x4c01581910082) (w 0x5d2009c37f00b6 0xcb201ac0e706a2 0x3e40aa823b06c2 0x754037835508aa))) (q (q (w 0x4c015819103b6 0xf64908a8d0a6a 0x2b9c6a481df0171 0xd40bd832d0226) (w 0x10601d81910026 0x166019829d0799 0x3c01d819102f2 0x2a344908535007a)) (q (w 0x14d401d805880b7 0x2a34490803d001e 0x44c57340598322 0x18a4074823e80bf) (w 0x2a341ac853505b6 0x4dc28d856880df 0x14d401d8191047e 0x2bc01c40979242)))))) (q (q (q (q (q (w 0x64c1e283ab15ce 0x17c04b80e90286 0xd6402d80590962 0xf40078041066e) (w 0x55401a8921001a 0x6440098535151a 0x1e2429088aa80bf 0x27c5098b82813f)) (q (w 0x3a40a1805f007e 0x16c02c806f012e 0x10419b83590962 0xd4007800d1242) (w 0x4c29a8a8d02aa 0xca006c03d0322 0xec00689a7053a 0x6440aa8035001e))) (q (q (w 0x248454685350026 0xec1f9400d807a 0x3e40a980350022 0x4c0158191001a) (w 0xf44908a8d0a6a 0x4415d80de801b 0x3841f2803b0286 0x5e40058153021a)) (q (w 0x34033807101f2 0x14d45468921007a 0x2e009802b0322 0xa4a006c3b3097d) (w 0x2c1bf84eb173e 0x13ac2b58a0b00c6 0x2e005819106fe 0x3e19f85210859)))) (q (q (q (w 0x4626e85070bf5 0x1cd42ee85fd0a79 0x23c1664013814e 0x6c00e855a8057) (w 0x13c028861c806b 0xf62228b208077 0x142a01fc20d1a01 0xf9c26e40418a22)) (q (w 0x46b54059833e 0x7425040019656 0xe8c37a82f2803b 0xec438f8b0b0772) (w 0x10e202dc4e10a16 0x144284405f9a6a 0x188c39280890316 0x1c6c3868553086e))) (q (q (w 0x142c1d88103120e 0x8940d5854f0aaa 0x3bc59e40638736 0x7cc20a86b080df) (w 0x2ec4591818a80e3 0x138439586830b8a 0x26f41b18446812f 0x2be0818418813f)) (q (w 0xe9c2e2816d01fa 0x1cac69a405b80b6 0x17a058c4e100b6 0x16bc17980fd0206) (w 0x239c467882108e2 0x19f426684cf1b1a 0x2e640e800080bf 0x19206cc6130991))))) (q (q (q (q (w 0x19621789b5048e 0x1ee206dc4390e95 0x126206fc2dd08de 0x3860d5818313c2) (w 0x15b2073c1051261 0x214262818102ca 0x138438f81911616 0x67c3f2408588e2)) (q (w 0x16c47185da81d3 0x1cac42588431a0e 0x10bc4da83dd09c2 0xe9c477405b88e2) (w 0xf7402d810514a6 0x10bc34189b506a6 0x16e014847109c2 0x3e62ae84210a2d))) (q (q (w 0x14f2085c06f09b9 0x218c43688431472 0x43627087390bfa 0x233c1e3848f00e5) (w 0x1a0c0b188bd10ae 0x193425e411189c2 0x22d208bc07510a6 0x48e3ae857907fa)) (q (w 0x10e2086c10d10c1 0x214c21183df0542 0x13843418163109a 0x4c24781228253) (w 0x44428e8a390252 0x85c39c85fd01f2 0x62c04784dd02c6 0x19f2088c4e10d06)))) (q (q (q (w 0x2941e741238266 0x11da094c857075e 0x239434b86db0656 0x4be19f850c8257) (w 0x2037c06f0255 0xa9a095c67d1b1a 0x40419d82070462 0x143462d8329167e)) (q (w 0x211c69085dd0bb6 0x21741ea888f1116 0x6ac36a88851012 0x7dc50b886e826f) (w 0x4b4307414390da 0x1f1a0a9c25913ee 0x60a0aac10f025a 0x17c42a2410b8216))) (q (q (w 0x10c20acc88d029a 0x10c4085415d829a 0x178c0ac886a8217 0x4c26d83c682b3) (w 0x5962f1886a8027 0x594446814d0215 0x5662f7815882cb 0x5660ac85e30479)) (q (w 0x177205ac1050169 0x14c427a40138026 0x126c2214171886a 0x5c4182867b02e7) (w 0x5de5ae80a882eb 0x5e65128c5b10b1 0x5ee11a84150d6d 0x1fea0bfc0a50f3d))))))) (q (q (q (q (q (q (w 0x55e436885702ae 0x28e421384d70885 0x8a418e419b82e2 0xcf4171811e8353) (w 0x47e05386e7027a 0xae068802b09b9 0xac08080fb0831 0x113c0998b5c8057)) (q (w 0x6de2708683031a 0x200416280c102d5 0x47c1e08a2f109a 0x109464e820d027a) (w 0x138434184090c6a 0x11b20eac1ab0d0a 0x75e0c880b71006 0x76642e8d3910c1))) (q (q (w 0x1d720edcc271761 0xff415080150872 0x17f41ef816301a6 0x218443488430282) (w 0x1cd4402885d10da 0x77e2708683014e 0x3174077890b0305 0x222c46785dd01a6)) (q (w 0x7ce27086831152 0x35ca10dc0e501a5 0x130425e82571216 0x88456788828443) (w 0x138439584bd08ce 0x28144f482f68443 0xa0a004c2570012 0x2f7c15085bd011e)))) (q (q (q (w 0x220c12d87430bb6 0x242b888ef184e 0x7cc47280ef0442 0x178427086830c8a) (w 0xee41ee85328013 0x176c5858471010e 0x153c4d284e10e3e 0x60c110c3b10a16)) (q (w 0x1a0c02f82571216 0x26941a984e10e56 0x3f408180ef0a9e 0x8960ac867d0bba) (w 0x7cc11288ef03b5 0x19f40ac84e10e56 0x10bc4eb80090bc2 0x341c088400982b2))) (q (q (w 0x77c004884b108e 0x1384217872b13ae 0x2632281590bc2 0x13fc0df87f10025) (w 0x55c4ba8329023e 0xb7c61881d900c2 0x138439580a70dce 0x32ea009c1ab0d0a)) (q (w 0x34fc0f4852b0496 0x5040868c5b00ee 0x21b443481f710ce 0xb7c431880510ba) (w 0x153c3bf80a70dce 0x57c0ac842f13ae 0x53408840138026 0x18616f84e10e56))))) (q (q (q (q (w 0x22b462e8a6b0a85 0x18447788111146 0xb7c00982b1026e 0x138434180a70dce) (w 0x10bc4eb854f0cfe 0x191400485e10027 0xa140c140098bca 0x176c23a832900f2)) (q (w 0x6ac34282b1029a 0x436643818280c3 0x21b440288630255 0x24435411190c2) (w 0xafc218888c8257 0xd4c26780b8826f 0x2e62a789a50cfa 0x60c05c821b10a9))) (q (q (w 0x56400488d3026e 0xca403c828482af 0xa1c0f182bf0316 0x60c4698c5b1246) (w 0x55c16f82b10116 0x19fc27086830012 0x2445581590a9e 0x60a045c12b0bd6)) (q (w 0x2e410d812b826e 0x2e6004815911a6 0x24322801310a9 0x442009c0b90116) (w 0x17c0cc80fd0442 0x2cc0c1867d06a6 0x1a0c04a80150be6 0x153c4d284e10e56)))) (q (q (q (w 0x4c0ac80090116 0xfb41f788548027 0x22ac004808b0026 0x117427340098012) (w 0x235c65082628027 0x124433a405f867e 0x25ac02b84768117 0x1b9c37486d90e46)) (q (w 0xc2c0dc4057867e 0x2134025824b0802 0x4bc0e380571276 0x534290805d04de) (w 0x15e679833f0c2a 0x34c07580b30255 0x133c33e805702b2 0x234c30a833f0232))) (q (q (w 0x16dc2f0886b11aa 0x15e2f088ab0012 0x15742e4817d087d 0x11ac0cd84b3064e) (w 0x1b2c36686c70dfa 0x3fc2ae40b98d92 0xd2c25384d708b2 0x1dc0f4814309aa)) (q (w 0x2e415b82df0602 0x10041df860d0192 0x1dec3bf89a513ae 0x153c21786ef0e72) (w 0x185427085f7014e 0x21bc43381410356 0x218c402886d10d2 0x1d7414485ce8173)))))) (q (q (q (q (q (w 0x10c404984910152 0x3ac2f2889081d7 0x35b45d1861d07f6 0x34c00a85e70306) (w 0x232c468856f104a 0x182075c42f13ae 0xc0459f828703c6 0x1b54075885902f2)) (q (w 0x2e446b88d10356 0x1860ac800900ae 0x51415581e707c5 0x270c31d85a30292) (w 0x233c41088bd0306 0x2e402f806081d7 0x17e0ac800900ae 0x14c4183830b0025))) (q (q (w 0x289414c86350f0e 0x4e40d833f014e 0x5240a281c109b1 0x179c0c1863b0b46) (w 0x139c2be82550026 0x18d43c383070616 0x34c00a80a7144a 0xefc0924111867e)) (q (w 0x56c428884d1002 0xc04183830b0686 0x1e1c3bf85310a5a 0xa6431a80130ef6) (w 0x185419f80a70a9e 0x18402f86150222 0x56400480570172 0x25242b783be8027)))) (q (q (q (w 0x14b412a88cd118e 0x100414c84e70a62 0x33410688d30c2a 0x1dfc46a833f144a) (w 0x153c373877b0f0e 0x56405c8013014e 0x492009c0570012 0xd0c10687430906)) (q (w 0x18d43c48401077e 0x1dec3c3877f13ae 0xcfc51285f70dce 0x1854053854f085e) (w 0x228c45688a7115e 0x15c445488611022 0x56400480570026 0x16fc48c861c8013))) (q (q (w 0x1d8c3bb84850626 0x269419c833b0cf6 0x9542df40138a9e 0x179c07540578452) (w 0x49c009842500ae 0x233c2b78821117a 0x17842a7877f1192 0x81c1d2405f90da)) (q (w 0x18d430080130422 0x275c02f80618ade 0x22f42f088cf085e 0x21b40ac88c91042) (w 0x64026841480bf 0xc4c26e818b0c3a 0x1ddc24282b5062a 0xce419d867b039e))))) (q (q (q (q (w 0x153c4d284e10d06 0x17e02f88d28173 0x4463fa812d0fa9 0x9a420a807b0315) (w 0x1b0c03e80f301e2 0x30a203dc1cf0cea 0x218c05287a9005e 0x48c6a6407d900a)) (q (w 0xbc3d485e5096e 0x1a0c03e85e70306 0x24402886309c2 0x4662f287ca80fb) (w 0x20408c846502fd 0x60c0548093177a 0x2418683630bce 0x8b449e4081867a))) (q (q (w 0x1f7c3f881198ade 0x462091c7f70fea 0x1edc3da87a10f62 0xa2c091854114f6) (w 0x18042f38183051a 0xcf419c833b0102 0x275c2f0805f0012 0x20603e8159085e)) (q (w 0xa2409183d303a1 0x138434185e70306 0x18d41858307084a 0x60c14682428233) (w 0x4642a08a7b0bce 0x20431a8425061a 0x56421789d700fa 0x1f62f0805f0012)))) (q (q (q (w 0xa7c5d182cf0b85 0x179c3ee81831ada 0x102419c833b025a 0x275c468882510de) (w 0xad42574081885e 0x4b43fe813d0782 0xc1c186830b0fba 0x6ac34280810c6a)) (q (w 0x21bc46588d10ade 0x240ac85e100fa 0x206435807d80be 0x46610781b3029d) (w 0x1ea091cd9506ee 0x22e43ec859f13c2 0x131426a8319103a 0x150432c82bd0c26))) (q (q (w 0x1dec37388c706ee 0xcdc2708683014e 0x496300833b0672 0x15040d98b8f0579) (w 0x48e091812506ee 0x12c00c82b502f5 0xf040df82750496 0x1a0c0e88a2f1a82)) (q (w 0x4960d5868509c2 0x365409281190ff1 0x16dc0918635084a 0x240ac807d00be) (w 0xfc427941198102 0x13ac33e82bf016e 0x11942b38433098a 0x2de1bb85410366))))))))) (q (q (q (q (q (q (q (q (w 0x99a091c30d0fb2 0xa4403d4125836a 0x1f6409289e10f72 0x1b9c1bb881d1172) (w 0xcdc2708683014e 0x48c300833b0672 0xad405140b7816e 0x6ac34287f90782)) (q (w 0x67c0a686248147 0x46405b80770146 0x1f402f80090102 0x23540ac80a70dce) (w 0xc1403d405f80fa 0xd04187407b841a 0x7543fd82df027a 0x9c403d87db025a))) (q (q (w 0x1a144eb805701d6 0x18d410686830dce 0x29c2b781ab085e 0x233c19f8a2509c2) (w 0x22f441088c910da 0x17c322800902b2 0x172c352407b8bc2 0xadc20486c909ce)) (q (w 0xed4180830b025a 0x1f640288630c8a 0x11642e48743064d 0x285c26a834b0902) (w 0x1834064807d0c6a 0x1e1c4d289d70802 0x10bc2fb86e70ef6 0x21a40a080a70a9e)))) (q (q (q (w 0x1f630a880510ce 0x19f41df829b084d 0x1f54029856f0cf6 0x29c3bd87d70f82) (w 0x2f2029c54f0efe 0x20630185650b36 0x5245af807f0a71 0x4443ef87eb0f3e)) (q (w 0x3446a0818b017e 0x1c3c341815908a2 0x116c224843309c2 0x9540298081025a) (w 0x139c2e3857d0806 0xc04183830d0a36 0x1dec3c38287041a 0x29c51286350f12))) (q (q (w 0x1ec03e833f0c2a 0x17c0ac80090bc2 0x83440e85cc8013 0x1e242018635060e) (w 0x29c3c384e704aa 0x28944698615067e 0xefc241894880a7 0x14c463856f0bee)) (q (w 0xc1c273840304aa 0x1dec3c3877f041a 0x153c51286350f12 0x21ac19f8615014e) (w 0x17c0ac800911a6 0x14e079852e8013 0x158406082ab02d5 0x444453405f89ba))))) (q (q (q (q (w 0x1f5405287b480f7 0x1314008407d914e 0x12ca03fc5210ef2 0x21c24484391642) (w 0x20605386e70802 0xb6449881030091 0x1c3c34185590736 0x126270872b0e3e)) (q (w 0x10e401a8103031d 0xa6c15a85370e5e 0x15c42dc8d3508e6 0x1244fb85eb1152) (w 0x1cac4d28bb107f2 0x13842a784f30d06 0x21840ac8039032e 0x69445188111706))) (q (q (w 0x240058c8308e2 0x28e00481a511de 0x6041ea893111e9 0x2c270871f1906) (w 0x121c0c28388816f 0x24c416c8559010a 0x2324447839b09e6 0x1c7c3418c831042)) (q (w 0x26941a984e10e56 0x316205ec00b0a9e 0x65c1ce87f50606 0x1240ac80090146) (w 0xd4c3bf8c830386 0x2f4005854f134a 0x56400480a3016e 0x2dc0a9888c816f)))) (q (q (q (w 0x55443540b78012 0x240a68c31033a 0x7e40eb8a08817b 0x320c279851b0322) (w 0x2405b80bd0016 0x23bc10540098146 0x343c24c40a38762 0x28c03a40b78d82)) (q (w 0x207445c84048147 0x215205ec2bf111a 0x22ac2f180bd02ca 0xe4c57740bd8bc6) (w 0x317434d870d0856 0x60c446809310d6 0x18ca075caed03fe 0x22ac26282bf080e))) (q (q (w 0x3ae07585f10306 0xf741ea80b1012d 0xec425584a919de 0x153c4d283530e1e) (w 0x1a0c6a380fd0206 0x327c455867d09c2 0xfba04bc58901d6 0xd8c695821d15c6)) (q (w 0xdb42c08a5d06ee 0x215426987d90baa 0x2234435881d1172 0x25c0048ad1057e) (w 0x2c600485e3017a 0x2c426284f10145 0x242f180bd012e 0x2b1423485da8147)))))) (q (q (q (q (q (w 0x1c7c341880105b2 0x21ac48a84e10e56 0x133426384e10d06 0xd4c02d88ab0762) (w 0x28c33e854f134a 0x162400480bd012e 0x11ec02e405b8bc6 0x2354435833f00de)) (q (w 0x175202ec8ab111a 0x23544358855067e 0x178c02d805d057e 0x1760478ca680b7) (w 0x10e4119839f187d 0xff4127875d0d66 0x275c2fe81630b7a 0x1cd4341870f0c3a))) (q (q (w 0x13841ef842f0542 0x21740a08869014e 0x19f2037c80510ce 0x17a047c90b17a2) (w 0x275c03081270026 0x153c217856f0efe 0x222444288091116 0x30a202fc0090c56)) (q (w 0x53402f80978862 0x28e32285e100de 0x10845258467143d 0x1e0c49880d10cfa) (w 0x1de426284e10e3e 0x11fc00a89f08163 0x13044a283970766 0x40c28240bd9496)))) (q (q (q (w 0x3bc0c380bd0cfa 0x14644e981470162 0x1a0c3958437098a 0x148427087830ef2) (w 0x2014433886f10ba 0x25c44840b190c6 0x53400780b1029a 0x16c00480a30162)) (q (w 0x21ac0ae855e801f 0x22d41364097911a 0x119c29d8419159e 0x85c36789e50176) (w 0x275c07780190112 0x17742ed86830e56 0xb7c25284e1085e 0x28e072888d10d6))) (q (q (w 0x28c0c1815d1119 0x3c02d809710d6 0x231c1cc8b0a812f 0x3f420c842702da) (w 0x171428e804d0032 0x16bc56285dd0bb6 0xd4c1ee886b029a 0x153c38f872b134a)) (q (w 0x25c33e847109c2 0x22aa007c00f00b6 0x2b3a04bc00f0bc2 0x3bc0c181db011e) (w 0x138426e84310e56 0x22a4477888310c2 0x3e02d800f012e 0xce419d836f0261))))) (q (q (q (q (w 0x21541fa836d0652 0x29c373881d1172 0x1784004854f0cfe 0x21ac2f0888d029a) (w 0x2c2047c00f0bc2 0x1be004806f0c8a 0x8d42bc8073078d 0xcec3bb86b7090a)) (q (w 0xac24784150672 0xac4194897501f6 0x31740b1821701f2 0x19f403f805f022e) (w 0x176c08d80ef0032 0x1a0c315814d0bba 0x153c4d284e10e56 0x10bc4eb81ab0d0a))) (q (q (w 0x138a015c06f0012 0x1cac08b89750676 0x5340d5868509c2 0x176c2ee801901de) (w 0x53408d867d111a 0x21ac270872b0d06 0x23c007805b0056 0x30b401b88ae8057)) (q (w 0xc6c5728d11019a 0x123c27888ab0362 0x2243f7867d0f5e 0x1b9c07781050106) (w 0x6ac2ee85db023e 0x23bc42583d7014e 0x218440888a31106 0x3e004800f0056)))) (q (q (q (w 0x18a015c4ed0c85 0x15c0b4405b82da 0x232a02bc56f00c2 0x2ac466405f96da) (w 0x1342031c8c70c7e 0x6f4038405780ae 0x26f40a282ed0412 0x6942c2406f8562)) (q (w 0x146c61884f280e3 0x20e5fa863e80e7 0xe82044c41d00b5 0x41408080fb087a) (w 0x92c20a81fa811f 0x61c2ef85b3009e 0x60a027c0fb0202 0x9c42fa40978482))) (q (q (w 0x2ae13882028147 0x912058c27104b9 0x9c401240bb84e2 0x2f61388120804b) (w 0x60a016c2710059 0x9c40184017802e 0x33611c81828063 0x68a072c3ff0305)) (q (w 0x9c407040eb84e2 0x37e06f818281c3 0x159a07cc00b1905 0x38e0c8814f01c6) (w 0x190c31f85631759 0x6fc083848c81fb 0x7b448482ed01da 0x15e430641178626))))))) (q (q (q (q (q (q (w 0x13c407e41198afe 0x3b4083843881fb 0xbfc3ec80fd0052 0x2cfc17680cb019e) (w 0x21ac5bb888d048e 0xb7c40e88b9118e 0x26940d586d50d82 0x242af85eb0a9e)) (q (w 0x6c0de808a819f 0x22e57a82d114a6 0x7742368a7d1411 0x1902071c0e309fa) (w 0x119c2c886310b36 0x3bc26084bd0726 0x1dfc0d586d505da 0xdca07ec4f10a9e))) (q (q (w 0x359405a411f836a 0x178406740b581f2 0xb2c17e8116819f 0x1b0421286011212) (w 0x217208bc1ab0daa 0x1d3a090c867197e 0x1bbc36a8685169a 0x7ac1764123867e)) (q (w 0x17a4067412b820e 0x4be1fb800e819f 0xe4087856f1a59 0x269409780f913f6) (w 0x231a097c0cf0a9e 0x275c3bf881d00ae 0x26941588119085e 0xfa446340578a9e)))) (q (q (q (w 0x2431580568263 0x33c4358645119a 0xe44274806280af 0x21ac158805700ca) (w 0x269405386e705be 0x15e09780cf0a9e 0x4bc031c0e30011 0xdcc3db406580ae)) (q (w 0xe540c881510342 0x14a400480f9016a 0x4bc03283f70562 0x2c435854f134a) (w 0x233202bc0cf00ae 0xd8c59f4065819e 0xac42d181ed034e 0x21ac03288c7016b))) (q (q (w 0x15c0d586d50d82 0x8b405a805e80af 0x56402b405f8562 0x52400d806e80af) (w 0xb440828af514a6 0x1962a08a7a8037 0x15a037c2a9069d 0x179400740e39852)) (q (w 0x944145806e825f 0x1b5431a860105ce 0xa24484406f8356 0xd1c1774137844e) (w 0x5a431a860100de 0x201431586450282 0x26943bf81ed10c6 0x6ac36081370a9e))))) (q (q (q (q (w 0x33c43488670012 0x4be0978056827b 0x15bc00981a902d1 0x275c3bf81ab0d0a) (w 0x26941588119085e 0xc7a009c2fd0a9e 0x3b408b843906c6 0x32c07e8029020e)) (q (w 0x2d4176881b0fae 0x1b5436082df03da 0xac408c81ab0d0a 0x2d617f854f134a) (w 0x38a07ec5e300ad 0x1944c44107827a 0x16c40f686350f6a 0x4bc02b8b3f01c6))) (q (q (w 0x6ac36a80a70dce 0x13a44be4117820e 0xcec04f8424827b 0x6c04581bd0026) (w 0x1b5448382d1020a 0xac408c81ab0d0a 0xbf417d854f134a 0x15c16f813d0052)) (q (w 0x18ac0838117025e 0x168a00dc6450012 0x2d44628111067a 0xac408b82ff0036) (w 0x2402b80cf020e 0x6e02b85e3025e 0x1b54174408b821e 0xac400d80f90356)))) (q (q (q (w 0x4c01c409f8116 0x27c1b2831d037e 0x6ac342808b0562 0x27ec004862b0c8a) (w 0x6c031801b019e 0xd24177401381fa 0x29c37383750c02 0x313a00dc54f0efe)) (q (w 0x6c17d806385fa 0x219c43781ed026e 0x201443188690282 0x153c3bf81ab0d82) (w 0x48a045c0cf0026 0x17c46888c5016a 0x2431580e30116 0x4c0d586c10daa))) (q (q (w 0x1794090408b819e 0x153c3bf80570282 0x22c07c80e3019e 0xc7c076843880af) (w 0x48c19f81ed0196 0x17c40d88d1118a 0x15c15881190256 0x2694071808b01f2)) (q (w 0x153c36086d50d0a 0x4e06780130356 0x4a02bca730795 0x35043df401381fa) (w 0x128c3ba848480bf 0x22e04680870912 0x18401f80b90641 0x35144668131057e)))))) (q (q (q (q (q (w 0x1b0440e88b9118e 0x10bc0d586db13ae 0xfdc2f580090c56 0x33cc435403f90d6) (w 0x8f42f783f7007e 0x3e007803f8bca 0x245a015c5a70055 0xafc06f8625023e)) (q (w 0x4c42a886b111a 0x186004803f001e 0x21ac01f89e102ed 0x47c1f0409f80c2) (w 0x184004800f013e 0x332c049805e80c3 0x18611e806080bf 0xc417b409f9852))) (q (q (w 0x3532018c4f11a16 0x2d6030812d007e 0x4b401f8b650875 0x241c05a8c5d00c2) (w 0x3c27e897d0356 0x2d60308009013e 0x2e6274838f00c1 0x18401f89d30239)) (q (w 0xf5416440cb89d2 0x317442340cf807e 0x4e01f80131086 0x2e40f084330195) (w 0xe4c27086830026 0xfc0db80ef0982 0x2400784e9013e 0x2a408f83708027)))) (q (q (q (w 0x1a0c049805f1996 0x1a0c25b80cf09c2 0x27c05a800909c2 0x4c33e800f007e) (w 0x2b4c2c6400f82b2 0x1c42b78ba3050e 0x1784087806113f6 0xe41cd8b5f0866)) (q (w 0x10bc4eb84e10e1e 0x24c07c85551202 0x27c030800f02a6 0x47c0394013807e) (w 0x1841578013070a 0x3c07c81910012 0xe02004c0610bc6 0x107c590400f860e))) (q (q (w 0x23445e9855a8027 0xc44004403f9196 0x18615c800880bf 0x22038c0970011) (w 0xccc0044073865e 0x27e1988008812f 0x22054c3590011 0x17c11b40b5866a)) (q (w 0x32e02f82b68173 0x22067c99d0011 0x2b5c00440b18162 0x38e4e7800881bf) (w 0x22076cb2d0011 0x17c2ab40bb8176 0x41e5cb800881fb 0x22087c2a30011))))) (q (q (q (q (w 0x17c1a741118582 0x4866088008822f 0x22091c3230011 0x2f4004412b95be) (w 0xb60168008817b 0x2200bc0170011 0x8c004406b80d6 0x4b64cf80088047)) (q (w 0x22034c0690011 0x17c251405580aa 0x4f66708008825f 0x22013c0270011) (w 0xb5400440cd819a 0xe00180088283 0x114a0a1c27b0011 0x24cc004414580be))) (q (q (w 0x52602f851e8013 0x1ba027c05f009d 0x17c045406f80be 0x30c0ad861080bf) (w 0x432045c0fb0182 0x41457a82ed00f2 0x223a03cc6d5120e 0x25a426788c9068a)) (q (w 0x182a086c029082e 0x5360ad885904a6 0x2e320a7cd771191 0x1dc42a4151966a) (w 0x135c07f84ac82ab 0x23543c182a909aa 0xfb45f081bb0262 0x2074463885517ee)))) (q (q (q (w 0x15544dd80a70ef6 0x23340aa854f134a 0x43207fc1ab0dde 0x3fc469410d88e2) (w 0x55419b809681ff 0x39607281ab0dde 0x21343f280e302c1 0xcdc05480771002)) (q (w 0x211a071c1ab0dde 0x22320abc8511a7e 0x56646688c71a7e 0x15544dd822300e2) (w 0x1ca0afc3f702bb 0x38c039c0ed02a2 0x157c0af88d300d2 0x38e126832480d3))) (q (q (w 0x1a62af806901fd 0x3e4270871f0219 0x22ac1fb80690016 0x24156861c80d3) (w 0x269444587eb0ade 0x25c44482230a9e 0x215207fc7eb0152 0x4c4466814500ba)) (q (w 0x51c0a5813f01fe 0x26ec0d589070abe 0x243f5410d8aaa 0x4425e85230136) (w 0x3bc3e584f10b02 0x260d589070312 0x4607a8515108d 0x58c09881451199)))))))) (q (q (q (q (q (q (w 0x22c00c80110012 0x157c08681890316 0x15544dd81ab120e 0x2152004c54f134a) (w 0x4fc07f88c701ce 0x1cac00480290236 0x6ac27089070e3e 0x2603483f70abe)) (q (w 0x6625e8a671401 0x1f043e884050f95 0x131403a84f10762 0x3bc01480110032) (w 0x241c09c81890236 0x157c270872b0356 0x26034800907ee 0x123c047874b14c9))) (q (q (w 0x233402e81448023 0x51c0a58131111a 0x6ac483855f00fe 0x7200cc5551376) (w 0x52c28984b50842 0x11c40828af5028e 0x6fc00c80290236 0x1e0c290875302b2)) (q (w 0x1c7c39589bb11aa 0x13842aa8855120e 0x241fb855f0356 0x2661488ab034a) (w 0x5a000c4cf0001 0x17da004c0091852 0x15bc23887790a9a 0x222444588811122)))) (q (q (q (w 0xb64057805a8033 0x58c462889b1262 0x16e1ca8898803b 0x3941fb8c2902b9) (w 0x4fc074405d9852 0x1a0c014818b15ea 0x67c53b406989c2 0x23e0ab885280ff)) (q (w 0xb4c0508be30019 0x1ee4006c4eb0266 0x46c014888d14d6 0x3bc270872b0d06) (w 0x4e426e808f079e 0xfdc61485551376 0x174004822300e2 0xcdc03b83ae80e3))) (q (q (w 0x1b9c19b81548137 0x13740c58129014e 0x1cc27086830012 0x17409c8009019a) (w 0x1ce1fb855f00e2 0x26c0768bd50979 0x3bc1e784eb001a 0x1fc26e818b0052)) (q (w 0x17409c80090236 0x1a0c05386e700e2 0xfdc2af84e10e56 0x1fa006cc2900e6) (w 0x13745298c33014a 0x138439586830a02 0x30a411e405d8052 0x11b2006c00d00e3))))) (q (q (q (q (w 0x64400180a9024a 0x2a441cb82148007 0x1cc5df811c80e7 0x26e2748a6701ae) (w 0x27e04f80d91719 0x27c05489c50ff1 0x88c047809b0052 0x1a0c21789d7001a)) (q (w 0x3341fb855f09c2 0x1e402c408f8012 0x1740348287030e 0xcdc5118029084a) (w 0x25c15280d501ba 0x34047812d016a 0xfdc2af81ab0012 0x1cc24a8a4c80b3))) (q (q (w 0xf6a034c4e9042a 0x13a4034811d070e 0x24c41dd88c480d3 0x25e403f8105111a) (w 0x1a401484e10e3e 0x2400683f700b2 0x17202cc55f085e 0x16409c83f700d2)) (q (w 0x30a400680090abe 0x3611180968013 0x9f2004c0710011 0x166444888b0ade) (w 0x2661480170011 0x2200bc3950f6d 0xfb46214009993e 0x24407c819316ee)))) (q (q (q (w 0x176004854f0cfe 0x13e068804f0315 0x1a602785eb080d 0x215440e84e10d06) (w 0x1c62db8009118e 0x22c08083470815 0x180407586350516 0x7f409b816900de)) (q (w 0x156c4da89511202 0x4c4466842f0aaa 0x21544638b7700e2 0x24322881d1172) (w 0xb9a037c05d0c56 0x1a2038c2a905f6 0x6a034c81d0b6e 0x4c4466813700c6))) (q (q (w 0x240433f807100d2 0x15542a7868312a2 0x231c46a8b7709c2 0x1bc40e88b910aa) (w 0x6e02e862b0012 0x18e2f0805d847a 0x1d2c30c85a109a9 0x1042478b4b09b6)) (q (w 0x16fc2e0807d00a2 0x62c2e3808b01ea 0x9dc1398b7101a2 0x316c46283370512) (w 0x79418089c900ee 0x6f461e81ed03d6 0x1dec37384e10d06 0x26942aa89bb014e)))))) (q (q (q (w 0x1222020c0090a9e 0x22d459089230566 0x2022034c81b119e 0x15ec0fe806f8bca) (w 0x1a42ad83a500e7 0x25442ef89090126 0x153c33f80710aaa 0xe942bd840a80d3)) (q (w 0x13c04581010516 0x138434180d10b66 0x153c33f8071134a 0x53c0b44079837e) (w 0x109462d824d117a 0x6fc03c82750c02 0x26942aa890100d2 0x122414040698a9e))) (q (q (w 0xacc59081010816 0x248c62d820505d6 0x23244628c370602 0x1c403488171162) (w 0x254432280370082 0x242a7867f0aaa 0x109400783748083 0x171c1fd8b71066e)) (w 0x1b9c32282970c3a 0x9cc05b400f814e 0x7d84f2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4464562479132601237536),(1,9335133493865563267105),(2,1805962143481282566),(4,46),(5,1761313),(6,12617728043),(7,344406965042992399906369004425968355655712),(8,487304289940056460223185721593068483960842),(9,247613398103517349160107237410),(11,8633724813567727362064),(12,5111783784990431979824896667140128),(13,131956831862816),(14,31608786724031636684626277323619576188872423653408),(17,16711606438),(18,126455045496879),(19,117661637206151),(20,14362787926),(21,136904701567177),(22,1053945678844493871),(23,450385803542265873),(24,616566985831221806749401137199),(25,16107962401),(26,58830784421895),(27,139104395567159),(28,126458870415393),(29,58830448975883),(30,30225064172451617707352070),(31,76170960747889306391732262),(32,5132063720829772909810890320568352),(33,136903090692231),(34,515043508537341656271311437958),(36,4464575991580751159330),(39,708133742805734307919906996238),(41,1823976542460633098),(42,139103321907373),(43,309516747887696143326615240738),(44,8634112167667848372302),(45,8486466112953309249615),(46,16108011702),(47,61479310120978442032488043369755459599),(48,12282405043),(49,15772467382),(50,1139543211976663185),(52,337600155725597331029601040787024170500128),(53,1121523315976364201),(54,5301985309),(55,16173875235),(56,170427993727014),(57,40045508656762349988576618985273245734),(58,14564114486),(59,1441218405239021600),(60,38884584281558935335720902078113251342),(61,8892366527523834789912),(62,15975330753636618002464),(64,2535600812170845502468570789044230),(65,1135044009792266420),(66,1013424271206694945),(68,389300143596480480023804098059995686486026),(69,13651644583313924087827),(74,9150666050926625734753),(75,12617859226),(78,136903762043084),(81,1080992568866095151),(83,413),(84,16980091037),(85,1035920284480225327),(86,68009715026031669142495374),(88,128657021624367),(89,118211393020039),(90,11946770586),(91,15975330754186642194446),(92,1342130966025822218),(93,9335106441476708581423),(94,9335106444225487724591),(101,1378131176279400466),(103,12282175635),(104,2147663886),(105,1035928528602734689),(107,118761685942470),(109,1625818158386462726),(111,139104932823221),(112,72540862289556782375501838),(113,1441178272057876512),(123,1080987070234214552),(124,704545),(126,168229104672791),(131,139104932954293),(132,9335174029561348718773),(133,1040432124538388506),(135,100616858034311),(136,127005875339414),(139,307039355139001662269479469084),(140,24831107122),(143,136904298438801),(144,14429905043),(145,1139511322314227851),(147,1612345298024603689),(149,118209782268051),(151,16322417255883433553510406),(152,131957100691555),(153,123709487816849),(155,11142315362309238022189),(158,139104395952301),(160,12148097178),(161,139104328589480),(164,96725355219765863794286610),(166,916151800548456154392152391734),(167,1117021365884354659),(169,132504976212001),(173,1053968768856514614),(179,132503365599286),(180,503677388511116228506872133475945861709858),(182,15052993577442018517068),(183,139103322218696),(184,12987070831176561827872),(185,8276094665860160089348510792810521),(186,479138343840596640478122039811007288967193),(201,12214255649),(202,132506587021390),(205,1010265462141227400649450840096),(213,432),(214,1139543211977154769),(215,463901001410535466),(226,136355616063566),(228,12683968544),(229,1917155),(231,14905419600110310195234),(233,1837534625711849512),(238,136904298930380),(240,43985767284783),(243,255045873156951779398740230154),(244,13208413748962376736809),(248,1841990940970115082),(250,10847144912192706764806),(254,2515283741154743727621145616498722),(268,9187559539076192723097),(270,139103053611165),(271,2028471242300489109506482273075206),(277,32342566154381060164829198),(286,1966113),(297,1116992771535577142),(300,113259898847265),(303,98968060395688),(310,15052993577441346977817),(329,16107405345),(331,59380809392170),(368,132506855489614),(376,66527433523256),(385,123705595469969),(395,1396146123604934675),(402,175925887369248),(425,24832032869),(435,6510051384),(436,136904768757964),(442,175925887434784),(444,175925618933792),(445,15089887040847741313058),(454,819698566112337952),(455,1121528812863414350),(458,68726658097231),(464,12027664488512367419398),(466,58830852251686),(468,9298280541413661024423),(472,53332220182560),(475,1139547611097399374),(479,113652235457531251960594505),(512,1441220608355901472),(515,131955220144143),(517,264949393471234821048244518918),(518,2957639),(520,1787947744971800582),(522,1823976541990764550),(524,1841990940500246534),(526,123623216985037856403734538),(530,4026925088),(532,436892599731879950),(535,416),(536,43433863675930),(540,1751918947952836614),(545,1010265462141132823407404638240),(546,222653386547206),(555,1135039063196885071),(559,9298086838244058259503),(569,68727597711447),(580,1823983689890152463),(581,14315123789751940145186),(583,1751930493898776586),(587,15052993577442286829597),(588,130869909538296972991266830),(589,15052993577442018426905),(590,124836680667673518697365536),(613,247604632505755320172889169930),(618,1693419988130267192),(620,247603725516224686323537100806),(622,2147696662),(624,428),(627,1711436585663037500),(637,1841990941104291846),(641,1711436585662906428),(645,53332488683552),(658,43433863675926),(659,1139544862318362829),(666,15033630753),(668,212942008510136900825406062598),(675,3689565013364829323278),(676,1950190589710819342),(677,355814610286411801),(679,420),(682,424),(684,56630755123279),(685,58830784872486),(698,1139547061341356205),(729,463901001410535438),(751,463901001343385614),(763,7785431122),(768,3758489632),(771,2147721230),(775,113260167282721),(782,58830449360938),(784,1745010702),(792,7785300018),(794,4026990624),(803,7785340978),(805,8634112167667311427626),(807,1053928081825464334),(823,1666400589724663858),(829,15089887040847405711394),(831,3449143),(833,3514655),(837,123709488226505),(848,14499591230488700059682),(854,3186983),(857,3186987),(864,3547439),(867,3186995),(871,8486470661086043586694),(874,3547447),(875,927840490828922958),(880,13208332681418425950255),(887,3547457),(899,3383631),(903,3514703),(911,3514711),(917,3514715),(921,131951194357894),(924,3514721),(959,3449191),(964,68727597662268),(1051,138555177107636),(1055,1396182408629755942),(1152,3481959),(1155,3547423),(1170,4612167947020373565454),(1174,136904768675993),(1176,1540287703248658454),(1192,3481903),(1221,12766281919373274439758),(1223,123155772080155),(1234,3449203),(1244,1135043459364593742),(1259,3416427),(1275,123159127375905),(1279,1914056233065988110),(1283,118210788769938),(1291,68727597629496),(1308,12987052816778052313120),(1327,1747464832456163372),(1328,113259361976353),(1337,15089999657227509891106),(1363,203421664575586),(1374,1630362445917511759),(1394,136905372663977),(1402,1288077325875019790),(1411,76473708756678421285077164),(1415,12323506033796712022030),(1422,1639378441399312428),(1424,14905419600110645796898),(1432,15975704552955713871886),(1445,29922832695026112912244742),(1449,1139531665762648237),(1454,113259361722383),(1460,16107405339),(1461,100954161410918086504693774),(1466,127558852591782),(1473,136354475212833),(1481,1121530463741853863),(1497,16443400338),(1506,927841582420713487),(1510,1612347497450889254),(1520,111834936590391012962910258),(1522,1612416766884765734),(1553,8486430115490425069607),(1563,1035926881885814886),(1564,123323642009937538569273382),(1567,1504245711217672239),(1569,1396163716999208998),(1572,1008919572671488015),(1577,100953940049993599566864398),(1581,66524144861216),(1588,127005875183751),(1598,15975704552955713945614),(1620,108816532174561988472799270),(1622,1711436585662947388),(1627,9187527987488173162550),(1636,108816532386240517144068136),(1653,481938491744428046),(1669,1121528812796190873),(1671,166029410197518),(1672,7969808679346547925142),(1680,1117005969499996217),(1685,131953476337832),(1689,1558304301452484637),(1693,13208350699117684908079),(1695,1630361895893065770),(1722,1135043461646057528),(1738,131951596871737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500068 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x186436481490c19 0x1620580050a72 0x211c04580210736 0x1b9c13a85e501a2) (w 0x20042a789a5014e 0x167c2c98853045e 0x6ac426807d0b1e 0x21442aa890102b6)) (q (w 0x1fc1c6816680ff 0x56c42b8853001e 0x24020880110a2 0x156a020c05d00c6) (w 0x24c1708d3b00e6 0x5a2039c1ed0bbe 0x15bc69d81370af6 0x24c13a82e10c02))) (q (q (w 0x7b403981bf00f2 0x155448089510c56 0xa2039c54f134a 0x152c08287d51a16) (w 0x30dc2f288890a4a 0xde322803700e6 0x7bc1fd843914bd 0x254414082970c3a)) (q (w 0xe7c06d40738aaa 0x1cc139855b1952 0x2fc01d828b0512 0x10c42928093071a) (w 0x1d40ad8853076e 0x191401b880110a2 0x17842aa89010c56 0xde02e80090082)))) (q (q (q (w 0x13843418d0f009d 0xbaa020c55512a2 0x1c462d848b091e 0x19fc69088851012) (w 0x13e04380930a9e 0x285c26a83c300ad 0xc04373877b00ee 0x7a42bd81ce80af)) (q (w 0x89c2b78d3b082a 0x1040458101045e 0x25440688d0f0bbe 0x20fc4d285551202) (w 0x1e62a7867f03da 0x84411784191871 0x16cc2ef808b0202 0x163c2a789a501a2))) (q (q (w 0x1fe2aa890103da 0x7b403c85e5009d 0x1fc04981c4809f 0x13c410814f119e) (w 0x316c1458056809f 0x22c446488cb0c2a 0x24053804f102e 0x172c02684d8809f)) (q (w 0x177c14b861d006a 0x139c201821e806b 0x32409782c70f12 0x7bc010855a809b) (w 0x3440c5803b009a 0x18343c384e10d06 0x24041df854f134a 0x136053877b0aaa))))) (q (q (q (q (w 0x13402bc5e51789 0x56c42b825310a6 0x2134428814d10b2 0x153c4d2804f1002) (w 0xdc02e800900c6 0xe841098c4280f3 0x1b842c78ca9077a 0x24c0ca408f83da)) (q (w 0x1042b7807e8123 0x1062aa89511a1e 0xb14093840b0069 0x137417582ed018a) (w 0x34ec2ad83bd0022 0x224444288090ade 0x24c04385e51116 0x18ac0f68041011a))) (q (q (w 0x153c33f85551202 0x20c25e40118012 0x3d401487d509e2 0x1a0c0688af501de) (w 0x44048801109c2 0x1e401b80630012 0x143c281401180ba 0x186c30685f7058e)) (q (w 0x1e1c426824903ce 0xd62a789a5014e 0xef4108841903a5 0x156c1d2827f0042) (w 0xd465b864280c7 0x62c045803b00c6 0x2164400862b01a2 0x2544270868300ea)))) (q (q (q (w 0x21442a789a50aaa 0x178402b885302b6 0x2401b80790022 0xdac2d9401180ba) (w 0x65c0ce807a806b 0x17940a94037834a 0x7b417580350126 0x19fc07c8193020a)) (q (w 0x17401b80090a9e 0x88c0a040118022 0x1d64ff8554806b 0xc5a03cc5e10035) (w 0xd40d7407b81f6 0x8bc0f284ca806b 0x1d413f80d1044e 0x1fe048855512a2))) (q (q (w 0x22c440b82c30012 0x1fd40d88d108107 0xa43ea813b09e2 0x62c07780f5091e) (w 0x138434180d115ea 0x1ec2444091902e 0x1ed4048809b84ee 0x20c0178b210916)) (q (w 0x6c00882c3009e 0x205c004854f0cfe 0x20e03c88c51162 0x22c440b82c300fd) (w 0x4ec08b807680ff 0x62c048848f1192 0xa243da809b01a2 0xbc590848b0516)))))) (q (q (q (q (q (w 0x2314041864500fe 0x4416188171162 0x1b9c27086830036 0x1e42a7867f014e) (w 0x38c05c40778012 0x1c043a8808f0ade 0x24c20884190d6a 0x18ac0f6807b011a)) (q (w 0x16cc025c04b037e 0x240405386e7035e 0x1dc2a7867f0aaa 0x6c03c804f0012) (w 0x1d2c037843880ff 0xa2c1448b4b1952 0x1040468093010e 0x155448082c300f6))) (q (q (w 0x1fc0f6854f0cfe 0x6c008804f0c56 0x13e004807700f2 0x6bc2d9804b00d1) (w 0x155448080a70dce 0x19140f6854f0cfe 0x9d42f2864a8097 0x41c02080930b8e)) (q (w 0x12c03480090c56 0x1dc0f6804f0c8a 0x2403c801b0022 0x89c04581e68083) (w 0x1d413f80d1045e 0x153c4d2855512a2 0x18c14481e68097 0x213440082c30c56)))) (q (q (q (w 0x534129804c809f 0x22c01d804f10ae 0x15c068818b0096 0x138434182c310b2) (w 0x153c4d2855512a2 0x56c428884d1002 0x15c025404f90a6 0x214c428884d0586)) (q (w 0x79c01085928097 0x62c045803b082a 0x2404270868301a2 0x15e2a789a50aaa) (w 0x9dc13a81fd0b25 0x12c1448b2100ae 0x56c429804f0c8a 0x104400884d10a2))) (q (q (w 0x6c03c85551202 0x6e00882c30012 0x64c0048035006d 0x310a008c0110036) (w 0x3e401b81ed06d6 0x44004854f0cfe 0x4602e801b0326 0x6a01ac1fd0ab5)) (q (w 0x178c00484070bde 0x22e459040418036 0x9fc117841500e2 0x40407d86d50502) (w 0x6ac3608d0f01a2 0xe4c587404b8012 0x13c417888d2809f 0x2dd4260859b098a))))) (q (q (q (q (w 0xb9444687d9009e 0x1384387804b03c6 0xa42f780f501de 0x178c46680d1020a) (w 0xb2014c01b0082 0x178c00d4041854a 0x6c2f4802910aa 0xa620582808037)) (q (w 0x24c0d58b310a49 0x234c200803c8097 0x149408588d50206 0x6ac40e86ef0096) (w 0x3cc27d826c807b 0x1f64068843101e2 0x2074203888d1156 0x6c2f482191172))) (q (q (w 0x29cc0b940578012 0x14e202ec17506ce 0x2fc0a5841904da 0x10c404a801500d3) (w 0x101c44688ab01a2 0x6c16f88b9103a 0x17a402b84a50012 0x10041bd819a80af)) (q (w 0x62c0998b6880df 0x6ac34184070a92 0x15e02b800909c2 0x10a40c580510111) (w 0x22ac44e88c716d6 0x207445c8407111a 0x2427086830e1e 0xbda028c0570bd2)))) (q (q (q (w 0x47c5b44071821e 0x101c2a4818b00eb 0x2427081ab0d06 0x124463405180a2) (w 0x22e444688d3113a 0x1442f48057103a 0x2ecc249865880a3 0x130a02bc4b901ae)) (q (w 0x454058812b0b2e 0xb40308b0680ef 0x8745a9809c80f3 0x34cc1c987f900ae) (w 0x2234388872d161e 0x98404b4057919a 0x62c10e81390cb6 0x15c67589070ff2))) (q (q (w 0x233444680770056 0x1ac0a181091a56 0xae0e580090146 0x31a406781230e65) (w 0xac08580f70272 0x72c00d80a300d6 0x2234004840700a2 0x13c503402b9156)) (q (w 0x138406880ef0e1e 0x444e404f911a 0x22ac40e88b9009e 0x10c409c80bd11a6) (w 0x101c0158009111a 0x602880090036 0x130449685950045 0x110c24d84c50fb2))))))) (q (q (q (q (q (q (w 0x1f62015c8ab1172 0x110c24d802b0226 0xae45581711172 0x29cc33d861b1959) (w 0x22e439e878d0056 0xa2445588d5103a 0x1112027c0090516 0x1cd43838b0f0042)) (q (w 0xd245398b210056 0x241c1ba818d0316 0x207445c804f0dde 0x2414588d5111a) (w 0x44c2ca84c0809f 0x63202bc4f1125a 0x2c8439e890700a6 0x15c3ec830502ea))) (q (q (w 0x4841008733008e 0xa24145804f0046 0x223440e88b90012 0x1f62023c8ab11aa) (w 0x29cc184802300ae 0x1274373832506f2 0x11c05b873d0056 0x223440e88b90012)) (q (w 0x115c44e402b91aa 0x7c40b94047911a 0x10c43ec87390076 0x864270842901a2) (w 0x22e4004802b0262 0x22ac46a888d103a 0x1ce4037402b919a 0x6ac27085470dde)))) (q (q (q (w 0x22ac023802b11a6 0x2074203888d11aa 0x2400d80011172 0x154088400180a2) (w 0x38403a84308057 0x223440e88b90012 0x13ac6ca8d74808f 0x13e46984bd098a)) (q (w 0x119c027803d1139 0x122c36380cb0cde 0x2fc01588d50802 0x10c437789a501de) (w 0x6ac2a7854701a2 0x2416f804711a6 0xae446881d1172 0x28a01ec04d0bed))) (q (q (w 0x6c00084070056 0x178c000c0510012 0x18c0f180228057 0x3cc03440478076) (w 0x22d445487d7009b 0x142c21b8496809f 0x1343ea40518762 0x9cc031404d914e)) (q (w 0x2fc2b7803b00e6 0x14e0d586c11a1e 0x13c02988b10099 0x18ac16f84a50062) (w 0x149407784310c8a 0x17840d586c11a1e 0x10a400e404d8126 0x1cac38f86831152))))) (q (q (q (q (w 0x1443fa401d89c2 0x25c20e80a902da 0x78c1408223045e 0x229c44c84290046) (w 0x1914315801d00a6 0x4e427086830a4a 0x6ac3608d0f0862 0x14c45a404f8126)) (q (w 0xa24026804f1162 0x18ac02585250862 0xac04986450bc2 0x136004801b0002) (w 0x184c32880410c19 0x16b414e863d0c06 0x146c09e80df0dae 0xec428587ab0866))) (q (q (w 0x13142b7802f134a 0x2024441888b0a9e 0x1341c78889110a 0x24000801b0bc2) (w 0x175c30140418056 0x16b45728369035a 0x3bc17a806104be 0x240258525050e)) (q (w 0x184c02c404d80aa 0x774440816f0a4e 0x1341c784e909f2 0x400d85e10082) (w 0x5c402e40418056 0x16a026c4e10e72 0x229c02687d50062 0x3bc45888cb118a)))) (q (q (q (w 0x12c14582890a4a 0x17840d586c11a1e 0x1343eb404f8126 0x4ba026c8d11152) (w 0x4643e8803b01e6 0x26942bc81cd116a 0x11a028c0bf0a9e 0x14402680478ade)) (q (w 0x149405f862b05be 0x12c14582890862 0x24c0d586c11a1e 0x20dc5f2801c809b) (w 0xa9403081e30232 0x13401882f50046 0x26940778d0f009e 0x153c29286c10efe))) (q (q (w 0x7604985e10356 0x122c35681f50051 0x10341d040298516 0x156c5e68ca9077a) (w 0xc62b7808d04ee 0x79c17c861b154d 0x2fc01d806303c6 0xc4068818b01de)) (q (w 0x1a0c2b782890516 0x1dfc0d586c109c2 0x3322018c54f134a 0x49c35080230e9a) (w 0x1094300834b0692 0x1362a7877f0c56 0x13401884a50031 0x220c44588910ade)))))) (q (q (q (q (q (w 0x7444488851012 0x1fd200cc5e10c56 0x23143da811f124a 0x2404985e11196) (w 0x1edc08f864e803b 0x7402380090126 0x1b0405f828d1a1e 0x6ac29284310096)) (q (w 0x242f080930c56 0x47c4c58030803b 0x15bc39587ab009a 0x222c44884e1005e) (w 0x7444488851012 0x178401580410032 0x400d80090c56 0xa042dd860c8033))) (q (q (w 0x8400f80cb187e 0x7624580290d8e 0x7200fc0b90501 0x153c4d284e10e1e) (w 0x24c0d586c11a1e 0x31c062866e803b 0x1374068808d0102 0x18c2014c54f134a)) (q (w 0x202018c0c10186 0x185c0094041811a 0x178400040138c32 0x12641448052808f) (w 0x149445e88cf1192 0x1b040498d0f0862 0x191c034404b8356 0xa9408c84990026)))) (q (q (q (w 0x28e400380150176 0x1ce416f80d30852 0x14942a789a509c2 0x6ac36080931a1e) (w 0x34fa003c4310272 0x229c4c780a9001a 0x10bc4eb80071152 0x1e02584310272)) (q (w 0x1b43da80650fe9 0x24c68788b1005e 0x1b3a006c1ab0d82 0x17da009c05500e2) (w 0x226c2b7822b0a1e 0x240498d0f0092 0x226a00ac1ab0d82 0x1d8c58e8049157a))) (q (q (w 0xa2c00a86190cf6 0x10bc4eb84990512 0x6ac36080931a1e 0x314c1a980090862) (w 0x2f4003800d0026 0x153c4d284e10e1e 0x4e429280ef0126 0x1e004804b0862)) (q (w 0x156c01f839f0009 0xa2c01d807304e6 0x234424c856f0512 0x12c00388cb1182) (w 0x14942188d0f017e 0x1b0437782df0126 0x242a789a50356 0x183430c840a800b))))) (q (q (q (q (w 0x2d42ad82a50042 0xa2c039822304e6 0x4e405f803b0512 0x6ac068818b0932) (w 0x153c4d284e10d06 0x9dc01a40078ade 0x1f45e6400d84ea 0x184306800f0c5a)) (q (w 0xcdc2ba802d054a 0x1c00684250c02 0x223c448888b0ade 0x1444488851012) (w 0x6ac2a7877f134a 0x24000801b008e 0x7a002c0190056 0xa2424581e70d66))) (q (q (w 0x52c3608d0f0932 0x100427086830316 0xa401881ab0dde 0x183407e8634801f) (w 0x105430d83490d96 0xa2403181ef03ce 0x23240a784990076 0x153c4d288bd119e)) (q (w 0x6ac36080931a1e 0x4e2928431017e 0x22c4462801d0931 0x6ac36080931a1e) (w 0x562928431017e 0x343c007856f0079 0x3e30a81ab0d82 0x2f3401d81ef025d)))) (q (q (q (w 0x15ec2bc88b50232 0x18542008015001e 0x10c468780bf0026 0x1b0437780930a4a) (w 0x153c4d2877f0356 0xa401880408027 0x202444789b9001e 0x17840098889110a)) (q (w 0x6401580050c8a 0x400d82df0012 0x2332002c5eb0003 0x31f414488c700a6) (w 0x6ac31580d10316 0x17da007c4e10d06 0x184c02f860d0192 0x18040118b930596))) (q (q (w 0x2334098800d084a 0x207400788b9118e 0x2432285e50bde 0x2694002862b05be) (w 0x1600d80010a9e 0x2aa007c5ef0001 0x10c00480230752 0x4002800f0bca)) (q (w 0x2cc01340058036 0x5602a80788027 0x6d403380ad0089 0x340e440198896) (w 0xa945f08645002a 0x181c26e80ef05ea 0x26400c87f916d2 0x231c46687b90e66)))))))) (q (q (q (q (w 0x22e401788ab0d16 0x20742a789a50242 0x662f580950012 0x2334469800d000d) (w 0x5419b8325118e 0x6ac40e86ef0c8a 0x4c423988d4800f 0x22ac00388d3113a)) (q (w 0x269404a801906a6 0x3c2f580090a9e 0x4c00d8001000a 0x42f2801b0002) (w 0x178c002c23d0003 0x310c08f8d20800f 0x24c6248c230c1e 0x6ac31086d516ba))) (q (q (w 0x3e40c98105034a 0x4409c80090002 0xa4c0004007800e 0xe2f48002801b) (w 0x3e07c83950fad 0x3e40078303002d 0x117c18187bc801f 0x68407c85e9001e)) (q (w 0xcc0068003033a 0x962001c0010012 0x340018a610606 0xe2f180010066) (w 0x131401180250269 0x24c42ac8b8301de 0xe44fb85350092 0xd4c270871f0322)))) (q (q (w 0x2c07c854f134a 0x1b042198d0f010a 0xe6c04981ab03c2 0xc002803702a6) (w 0x407c8009000e 0x50bca 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h31 h32 h45 h55 h56 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2500068 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3983,(R u1 Z11 1),(R u1 Z11 1)⟩,Z963,(R u34 Z1918 34),Z2901⟩,⟨⟨(R u15 Z308 15),Z4103,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),Z3335⟩,⟨(R u15 Z529 15),(R u32 Z1401 32),Z2270,Z3651⟩,⟨(R u15 Z725 15),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4013,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1021 u92 92),Z1962,Z3004⟩,⟨⟨Z353,Z4123,Z353,Z353⟩,(R Z1232 u96 96),(R u98 Z2161 98),Z3488⟩,⟨Z592,(R (R Z1471 u31 31) u61 61),(R u45 Z2332 45),Z3724⟩,⟨(R u32 (R u15 Z785 15) 32),Z1768,(R Z2670 u56 56),Z3898⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4033,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1064,Z2039,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨(R u1 Z420 1),Z4151,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1286 u121 121),(R (R Z2221 u111 111) u123 123),Z3543⟩,⟨(R u45 Z625 45),Z1506,Z2371,Z3786⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),(R (R Z2724 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4056,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),Z2060,(R u63 Z3265 63)⟩,⟨Z486,Z1343,Z2250,Z3596⟩,⟨Z694,(R Z1552 u96 96),Z2474,Z3816⟩,⟨(R u82 (R Z916 u66 66) 82),(R u45 Z1867 45),(R u127 (R u119 Z2834 119) 127),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),(R u98 Z1936 98),(R u57 Z2932 57)⟩,⟨⟨(R u15 Z315 15),Z4108,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u32 Z1184 32),(R u34 Z2131 34),Z3385⟩,⟨Z536,(R u32 Z1411 32),Z2274,Z3682⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1737 98),Z2594,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4017,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1032,(R (R Z1982 u47 47) u55 55),(R Z3016 u121 121)⟩,⟨⟨Z383,Z4136,Z383,Z383⟩,(R u57 Z1239 57),Z2174,Z3495⟩,⟨Z600,Z1481,(R u45 Z2337 45),Z3738⟩,⟨Z790,Z1779,Z2682,Z3902⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4039,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,Z2045,(R Z3199 u61 61)⟩,⟨⟨(R u1 Z426 1),Z4156,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),Z2226,Z3559⟩,⟨(R u15 Z632 15),(R u32 Z1513 32),(R Z2378 u109 109),Z3792⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2761,Z3926⟩⟩,⟨⟨⟨Z277,Z4060,Z277,Z277⟩,(R u82 Z1119 82),(R u45 Z2065 45),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),Z2255,Z3615⟩,⟨Z703,(R u32 Z1622 32),(R (R Z2485 u111 111) u128 128),Z3835⟩,⟨Z926,Z1881,(R u127 (R u119 Z2843 119) 127),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z983 18),(R u98 Z1943 98),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z319,Z4113,Z319,Z319⟩,(R u32 Z1199 32),(R u98 Z2145 98),Z3451⟩,⟨Z547,Z1447,(R u45 Z2294 45),Z3688⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2619 u55 55) u59 59),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4023,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1043,(R Z2006 u111 111),(R Z3092 u59 59)⟩,⟨⟨Z401,Z4141,Z401,Z401⟩,(R u57 Z1248 57),(R (R Z2193 u47 47) u59 59),Z3505⟩,⟨(R Z614 u92 92),(R (R Z1496 u95 95) u125 125),Z2343,Z3745⟩,⟨Z814,(R Z1794 u97 97),Z2693,Z3910⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4044,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),Z2052,Z3221⟩,⟨⟨(R u65 Z441 65),Z4161,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1305 18),Z2230,Z3575⟩,⟨(R u45 Z638 45),Z1532,Z2446,Z3800⟩,⟨(R u82 Z901 82),(R u98 Z1838 98),Z2781,Z3932⟩⟩,⟨⟨⟨Z288,Z4079,Z288,Z288⟩,Z1129,(R u57 (R u45 Z2076 45) 57),Z3319⟩,⟨(R u15 Z513 15),(R (R Z1388 u92 92) u95 95),Z2259,Z3620⟩,⟨Z707,(R u32 (R Z1627 u31 31) 32),Z2511,Z3841⟩,⟨Z938,(R (R Z1900 u97 97) u109 109),(R u127 (R u119 Z2850 119) 127),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R u57 Z2969 57)⟩,⟨⟨Z330,Z4118,Z330,Z330⟩,Z1215,(R u98 Z2154 98),Z3463⟩,⟨(R Z560 u79 79),Z1464,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3718⟩,⟨(R u15 Z781 15),Z1754,(R Z2644 u123 123),Z3885⟩⟩,⟨⟨⟨Z176,Z4028,Z176,Z176⟩,Z1051,Z2020,Z3111⟩,⟨⟨Z405,(R Z4145 u56 56),Z405,Z405⟩,Z1262,(R (R Z2217 u111 111) u123 123),Z3536⟩,⟨Z618,(R u32 Z1501 32),Z2367,Z3762⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1800 34),Z2706,(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4049,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1095 18),Z2056,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),Z2236,Z3589⟩,⟨(R (R Z667 u79 79) u109 109),Z1536,(R Z2458 u47 47),Z3808⟩,⟨(R u82 Z909 82),Z1852,Z2794,(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z300,Z4091,Z300,Z300⟩,Z1141,Z2094,Z3327⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),Z2266,Z3639⟩,⟨Z720,(R u32 (R Z1631 u31 31) 32),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z951,(R u34 Z1910 34),(R u119 Z2889 119),(R Z3957 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3984,(R u1 Z16 1),(R u1 Z16 1)⟩,Z966,(R u34 Z1922 34),(R Z2911 u128 128)⟩,⟨⟨(R u15 Z309 15),Z4105,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u119 Z1159 119),(R u34 Z2122 34),Z3337⟩,⟨(R u15 Z530 15),Z1403,Z2271,Z3661⟩,⟨(R u15 Z726 15),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,Z1965,(R Z3012 u121 121)⟩,⟨⟨Z363,Z4133,Z363,Z363⟩,(R Z1233 u96 96),(R u98 Z2163 98),Z3489⟩,⟨Z593,(R (R Z1473 u31 31) u61 61),(R u45 Z2333 45),Z3733⟩,⟨(R u15 Z786 15),Z1769,(R Z2673 u56 56),Z3899⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4034,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1069,Z2041,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4152,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,(R (R Z2222 u111 111) u123 123),Z3546⟩,⟨(R u45 Z628 45),Z1509,Z2374,Z3787⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4057,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),Z2061,(R u63 Z3267 63)⟩,⟨Z489,Z1344,Z2252,Z3602⟩,⟨Z695,(R u32 Z1617 32),Z2476,Z3817⟩,⟨Z917,Z1868,(R u127 (R u119 Z2837 119) 127),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),(R u98 Z1937 98),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z316,Z4109,Z316,Z316⟩,(R u32 Z1187 32),(R u34 Z2132 34),Z3422⟩,⟨Z541,(R u32 Z1412 32),Z2275,Z3683⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1739 98),Z2597,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1037,(R (R Z1983 u47 47) u55 55),Z3071⟩,⟨⟨Z389,(R Z4137 u56 56),Z389,Z389⟩,(R u57 Z1242 57),Z2179,Z3496⟩,⟨Z606,Z1490,(R u45 Z2339 45),Z3739⟩,⟨(R u32 Z791 32),Z1780,Z2690,Z3906⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4041,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),Z2046,(R Z3200 u61 61)⟩,⟨⟨(R u65 Z434 65),Z4157,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1299 18),Z2227,Z3560⟩,⟨(R u45 (R u15 Z633 15) 45),(R u32 Z1515 32),(R Z2379 u109 109),Z3793⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z2762,Z3928⟩⟩,⟨⟨⟨Z282,(R Z4061 u56 56),Z282,Z282⟩,(R u82 Z1120 82),(R u57 Z2067 57),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R Z509 u66 66),(R (R Z1366 u31 31) u59 59),Z2256,Z3617⟩,⟨Z704,(R u32 Z1623 32),(R (R Z2486 u111 111) u128 128),Z3837⟩,⟨Z934,Z1882,(R u127 (R u119 Z2846 119) 127),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4000,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z985 18),(R u98 Z1944 98),Z2965⟩,⟨⟨(R u15 Z320 15),Z4115,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1205 u56 56),(R u98 Z2148 98),Z3456⟩,⟨Z548,Z1452,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3691⟩,⟨(R u15 Z778 15),Z1746,(R (R Z2620 u55 55) u59 59),Z3882⟩⟩,⟨⟨⟨Z139,Z4025,Z139,Z139⟩,Z1044,Z2011,(R Z3093 u59 59)⟩,⟨⟨Z402,Z4142,Z402,Z402⟩,(R u57 Z1251 57),(R (R Z2195 u47 47) u59 59),Z3517⟩,⟨(R Z615 u92 92),(R (R Z1497 u95 95) u125 125),Z2344,Z3756⟩,⟨Z816,(R Z1795 u97 97),Z2696,Z3911⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4045,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1088 18),Z2053,Z3222⟩,⟨⟨(R u65 Z443 65),(R Z4163 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),Z2231,Z3578⟩,⟨Z650,Z1533,Z2448,Z3803⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),Z2787,Z3933⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4081,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1130,(R u45 Z2077 45),Z3321⟩,⟨(R u15 Z517 15),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2261,Z3632⟩,⟨Z715,(R u32 (R Z1628 u31 31) 32),(R (R Z2538 u97 97) u121 121),Z3847⟩,⟨Z940,(R (R Z1903 u97 97) u109 109),(R u127 (R u119 Z2852 119) 127),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1008 82),Z1955,(R u57 Z2972 57)⟩,⟨⟨Z332,Z4119,Z332,Z332⟩,Z1224,(R u98 Z2157 98),Z3464⟩,⟨(R Z564 u79 79),(R Z1468 u31 31),Z2329,Z3719⟩,⟨(R u15 Z782 15),Z1763,Z2647,Z3886⟩⟩,⟨⟨⟨Z184,Z4029,Z184,Z184⟩,Z1057,Z2026,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z406,(R Z4146 u56 56),Z406,Z406⟩,Z1267,(R Z2218 u111 111),Z3538⟩,⟨(R u15 Z620 15),(R u32 Z1502 32),Z2368,Z3763⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1801 34),Z2719,Z3916⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4051,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z2057,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z450 65),(R u82 Z1332 82),Z2240,Z3591⟩,⟨(R (R Z668 u79 79) u109 109),Z1545,(R Z2459 u47 47),Z3809⟩,⟨(R u82 Z910 82),(R u45 Z1854 45),Z2795,Z3938⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4093,(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z1151 u31 31) u55 55),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3328⟩,⟨(R u15 Z524 15),(R u32 Z1395 32),Z2267,Z3641⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z952,(R u34 Z1911 34),(R u119 Z2891 119),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3985,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u34 Z1924 34),(R u57 Z2920 57)⟩,⟨⟨Z310,Z4106,Z310,Z310⟩,(R Z1176 u95 95),(R u34 Z2125 34),Z3339⟩,⟨(R u15 Z531 15),(R u32 Z1406 32),Z2272,Z3670⟩,⟨(R u15 Z729 15),(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4015,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1025,Z1971,(R Z3013 u121 121)⟩,⟨⟨Z380,Z4134,Z380,Z380⟩,Z1235,Z2170,Z3491⟩,⟨Z595,Z1478,(R u45 Z2335 45),Z3735⟩,⟨(R u32 (R u15 Z787 15) 32),Z1770,Z2678,Z3900⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4036,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1072,Z2042,Z3177⟩,⟨⟨(R u1 Z423 1),Z4153,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1290 18),Z2223,Z3547⟩,⟨(R u15 Z630 15),Z1510,Z2375,Z3789⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),(R Z2751 u125 125),Z3923⟩⟩,⟨⟨⟨Z244,Z4058,Z244,Z244⟩,(R u82 Z1114 82),Z2062,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z491,Z1349,Z2253,Z3613⟩,⟨Z701,(R u32 Z1618 32),(R (R Z2482 u111 111) u128 128),Z3823⟩,⟨Z922,(R u45 Z1872 45),(R u127 (R u119 Z2840 119) 127),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3995,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),(R u98 Z1938 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u15 Z317 15),(R Z4110 u56 56),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u32 Z1190 32),(R u34 Z2134 34),Z3424⟩,⟨Z542,(R u32 Z1413 32),(R u45 Z2281 45),Z3684⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1740 98),(R (R Z2615 u55 55) u59 59),Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,(R (R Z1984 u47 47) u55 55),Z3086⟩,⟨⟨Z392,Z4139,Z392,Z392⟩,(R u57 Z1245 57),Z2185,Z3498⟩,⟨(R Z612 u92 92),(R Z1494 u95 95),Z2341,Z3741⟩,⟨(R u32 Z793 32),Z1789,Z2691,Z3907⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4042,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),Z2047,(R Z3201 u61 61)⟩,⟨⟨(R u65 Z437 65),(R Z4158 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1302 18),Z2228,Z3561⟩,⟨(R u45 (R u15 Z634 15) 45),(R u32 Z1516 32),(R Z2380 u109 109),Z3794⟩,⟨(R u18 Z898 18),(R u98 Z1836 98),(R Z2776 u56 56),Z3929⟩⟩,⟨⟨⟨Z283,Z4063,Z283,Z283⟩,(R u82 Z1121 82),(R u57 (R u45 Z2070 45) 57),Z3317⟩,⟨(R Z510 u66 66),(R (R Z1367 u31 31) u59 59),Z2257,Z3618⟩,⟨Z705,(R u32 Z1624 32),(R Z2487 u128 128),Z3839⟩,⟨Z935,Z1888,(R u127 (R u119 Z2847 119) 127),Z3950⟩⟩⟩,⟨⟨⟨⟨Z88,Z4002,Z88,Z88⟩,(R u82 Z997 82),(R u98 Z1948 98),(R u57 Z2966 57)⟩,⟨⟨Z323,Z4116,Z323,Z323⟩,Z1211,(R u98 Z2151 98),Z3460⟩,⟨Z554,Z1453,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3692⟩,⟨(R u15 Z779 15),Z1751,Z2630,Z3883⟩⟩,⟨⟨⟨Z172,Z4026,Z172,Z172⟩,Z1046,Z2013,(R Z3094 u59 59)⟩,⟨⟨Z403,Z4143,Z403,Z403⟩,(R u57 Z1254 57),(R (R Z2196 u47 47) u59 59),Z3521⟩,⟨(R Z616 u92 92),(R (R Z1499 u95 95) u125 125),Z2345,Z3758⟩,⟨Z818,(R Z1796 u97 97),Z2697,Z3912⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4046 u56 56),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),Z2054,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4164 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1319 82),Z2233,Z3579⟩,⟨Z652,Z1534,Z2450,Z3805⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),Z2788,Z3934⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4085,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1132,(R u57 Z2080 57),Z3323⟩,⟨(R u15 Z518 15),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2262,Z3633⟩,⟨Z718,(R u32 (R Z1629 u31 31) 32),(R (R Z2539 u97 97) u121 121),Z3848⟩,⟨Z941,Z1905,(R u119 Z2855 119),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4009 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),Z1958,Z2991⟩,⟨⟨Z333,(R Z4120 u56 56),Z333,Z333⟩,Z1227,(R u98 Z2158 98),Z3465⟩,⟨Z588,(R (R Z1469 u31 31) u61 61),(R u45 Z2330 45),Z3721⟩,⟨(R u32 (R u15 Z783 15) 32),Z1764,Z2655,Z3895⟩⟩,⟨⟨⟨Z185,(R Z4030 u56 56),Z185,Z185⟩,Z1058,Z2029,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4149,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1273,(R (R Z2219 u111 111) u123 123),Z3540⟩,⟨(R u15 Z621 15),(R u32 Z1503 32),Z2369,Z3764⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3917⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4053,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),Z2058,(R Z3229 u128 128)⟩,⟨(R u65 Z452 65),(R u82 Z1334 82),Z2241,Z3594⟩,⟨(R (R Z670 u79 79) u109 109),Z1546,(R Z2460 u47 47),Z3810⟩,⟨(R u82 Z912 82),Z1855,Z2799,Z3939⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z4095 u56 56),(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1153 u31 31) u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3331⟩,⟨(R u15 Z525 15),(R u32 Z1399 32),Z2268,Z3642⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨Z960,(R u34 Z1916 34),(R u119 Z2892 119),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3986,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),(R u98 Z1932 98),(R u57 Z2922 57)⟩,⟨⟨(R u15 Z314 15),Z4107,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1182,(R u34 Z2128 34),Z3341⟩,⟨Z532,(R u32 Z1407 32),Z2273,Z3680⟩,⟨(R u15 Z735 15),(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98),Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4016,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1027,(R (R Z1979 u47 47) u55 55),(R Z3015 u121 121)⟩,⟨⟨Z382,Z4135,Z382,Z382⟩,Z1236,Z2172,Z3493⟩,⟨Z598,Z1479,(R u45 Z2336 45),Z3737⟩,⟨(R u32 Z789 32),Z1777,Z2681,Z3901⟩⟩,⟨⟨⟨Z194,Z4038,Z194,Z194⟩,Z1075,Z2044,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z424 1),(R Z4154 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1293 18),Z2224,Z3553⟩,⟨(R u45 (R u15 Z631 15) 45),(R u32 Z1512 32),(R Z2377 u109 109),Z3791⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2753,Z3924⟩⟩,⟨⟨⟨Z275,Z4059,Z275,Z275⟩,(R u82 Z1115 82),Z2064,(R u63 Z3270 63)⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),Z2254,Z3614⟩,⟨Z702,(R u32 Z1619 32),(R (R Z2484 u111 111) u128 128),Z3830⟩,⟨Z924,Z1875,(R u127 (R u119 Z2841 119) 127),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3996,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z982 18),(R u98 Z1942 98),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R u15 Z318 15),Z4112,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u32 Z1196 32),(R u34 Z2137 34),Z3437⟩,⟨Z546,Z1418,(R u45 Z2283 45),Z3686⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1742 98),(R (R Z2616 u55 55) u59 59),Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4022,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1039,(R u119 Z1987 119),Z3087⟩,⟨⟨Z400,Z4140,Z400,Z400⟩,Z1247,(R (R Z2191 u47 47) u59 59),Z3503⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),Z2342,Z3742⟩,⟨(R u32 Z796 32),Z1790,Z2692,Z3909⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4043,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),Z2051,Z3220⟩,⟨⟨(R u65 Z440 65),Z4160,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1303 18),Z2229,Z3574⟩,⟨(R u45 Z637 45),Z1525,Z2435,Z3797⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R Z2779 u56 56),Z3931⟩⟩,⟨⟨⟨Z287,Z4064,Z287,Z287⟩,Z1126,(R u57 Z2074 57),Z3318⟩,⟨Z512,Z1381,Z2258,Z3619⟩,⟨Z706,(R u32 Z1625 32),(R u57 Z2499 57),Z3840⟩,⟨Z936,(R (R Z1899 u97 97) u109 109),(R u127 (R u119 Z2849 119) 127),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4005,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z999 82),(R u98 Z1949 98),(R u57 Z2968 57)⟩,⟨⟨Z329,Z4117,Z329,Z329⟩,Z1214,(R u98 Z2152 98),Z3462⟩,⟨Z558,Z1455,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3716⟩,⟨(R u32 (R u15 Z780 15) 32),Z1752,(R u119 Z2639 119),Z3884⟩⟩,⟨⟨⟨Z175,Z4027,Z175,Z175⟩,Z1048,Z2016,(R Z3096 u59 59)⟩,⟨⟨Z404,Z4144,Z404,Z404⟩,Z1256,Z2205,Z3524⟩,⟨(R Z617 u92 92),Z1500,Z2355,Z3759⟩,⟨Z821,Z1799,Z2700,Z3913⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),Z2055,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4167,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1322 82),Z2235,Z3582⟩,⟨(R (R Z666 u79 79) u109 109),Z1535,(R Z2456 u47 47),Z3806⟩,⟨(R u82 Z907 82),Z1850,Z2793,Z3935⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4088,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1135,(R u57 (R u45 Z2083 45) 57),Z3325⟩,⟨(R u15 Z519 15),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2265,Z3635⟩,⟨Z719,(R u32 (R Z1630 u31 31) 32),Z2541,Z3849⟩,⟨Z948,(R u34 Z1906 34),(R u119 Z2888 119),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4010 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1012 82),Z1959,Z3003⟩,⟨⟨(R Z352 u79 79),Z4122,(R Z352 u79 79),(R Z352 u79 79)⟩,(R Z1230 u96 96),(R u98 Z2160 98),Z3467⟩,⟨Z590,(R (R Z1470 u31 31) u61 61),(R u45 Z2331 45),Z3722⟩,⟨(R u15 Z784 15),Z1765,Z2656,Z3896⟩⟩,⟨⟨⟨Z186,Z4032,Z186,Z186⟩,Z1063,(R Z2034 u56 56),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4150,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1285 u121 121),(R Z2220 u123 123),Z3542⟩,⟨(R u45 (R u15 Z622 15) 45),(R u32 Z1504 32),Z2370,Z3765⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4054,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1108 82),Z2059,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z455,Z1341,Z2242,Z3595⟩,⟨Z671,(R Z1548 u96 96),Z2472,Z3813⟩,⟨(R u82 Z914 82),(R u45 Z1866 45),Z2802,Z3941⟩⟩,⟨⟨⟨Z307,Z4101,Z307,Z307⟩,(R (R Z1154 u31 31) u55 55),Z2117,Z3333⟩,⟨Z528,(R u32 Z1400 32),Z2269,Z3644⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z961,(R u34 Z1917 34),Z2897,Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
