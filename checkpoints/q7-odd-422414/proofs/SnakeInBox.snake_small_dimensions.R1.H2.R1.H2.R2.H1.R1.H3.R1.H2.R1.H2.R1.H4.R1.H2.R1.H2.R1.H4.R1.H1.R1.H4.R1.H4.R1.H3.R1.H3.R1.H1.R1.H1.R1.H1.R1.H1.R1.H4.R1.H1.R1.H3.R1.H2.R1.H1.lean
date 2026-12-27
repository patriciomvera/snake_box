import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 101717107957911) (lf 15906726093) (lf 141838208024582)) (node (lf 927837190347636870) (lf 178126521466952) (lf 136905574121688) (lf 927837190347636870)) (node (lf 3959660571) (lf 999912930287337614) (lf 128652524994576) (lf 3959660571)) (node (lf 1941675) (lf 16711885001) (lf 136354877866086) (lf 1941675))) (node (node (lf 13355901063) (lf 106115288719513) (lf 132506789224625) (lf 13355901063)) (node (lf 7674638256168252850312) (lf 15503777927) (lf 67077994807388) (lf 7674638256168252850312)) (node (lf 8117414157133615939724) (lf 1080978823360118928) (lf 102265050841116) (lf 8117414157133615939724)) (node (lf 97318524510351) (lf 753744) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 11476885643) (lf 103916399648939) (lf 138005018599635) (lf 11476885643)) (node (lf 1237015) (lf 8560262142083443769480) (lf 3277079) (lf 1237015)) (node (lf 19596214312) (lf 16443416787) (lf 131953610063926) (lf 19596214312)) (node (lf 16174686383) (lf 127008828350631) (lf 16174686383) (lf 16174686383))) (node (node (lf 43433863553039) (lf 106115557187741) (lf 8121147507) (lf 43433863553039)) (node (lf 101715094462613) (lf 14027432077) (lf 3211609) (lf 101715094462613)) (node (lf 1400875) (lf 14161600663) (lf 133053792796736) (lf 1400875)) (node (lf 133053122240658) (lf 58830516477995) (lf 133053122240658) (lf 133053122240658)))) (node (node (node (lf 9799024774) (lf 101167352135830) (lf 7584211047) (lf 9799024774)) (node (lf 114908697059465) (lf 14228750536) (lf 136904768684216) (lf 114908697059465)) (node (lf 102814874558611) (lf 7583965263) (lf 85772107743256) (lf 102814874558611)) (node (lf 1548429) (lf 136903761928345) (lf 133057014022256) (lf 1548429))) (node (node (lf 110510650499207) (lf 105565532897432) (lf 132506722107568) (lf 110510650499207)) (node (lf 10403094675) (lf 5973286983) (lf 1007735) (lf 10403094675)) (node (lf 213014) (lf 185823102918674) (lf 128653330300956) (lf 213014)) (node (lf 96768768688270) (lf 194620672491619) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 86321394720907) (lf 846779546229620890) (lf 1126034063570518226) (lf 86321394720907)) (node (lf 3691175955) (lf 129206509461643) (lf 3309861) (lf 3691175955)) (node (lf 10847144912192706764806) (lf 14564368533) (lf 113262180548666) (lf 10847144912192706764806)) (node (lf 16174817457) (lf 127008761233574) (lf 16174817457) (lf 16174817457))) (node (node (lf 5301985295) (lf 1581121) (lf 7986896951) (lf 5301985295)) (node (lf 101715631349909) (lf 1695823) (lf 3309941) (lf 101715631349909)) (node (lf 11745452171) (lf 118761350283414) (lf 128656685744206) (lf 11745452171)) (node (lf 7852204085) (lf 138004481728715) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 2582715319200744800263) (lf 1515577) (lf 7449960527) (lf 2582715319200744800263)) (node (lf 97317584773257) (lf 1468229558448218118) (lf 1007675) (lf 97317584773257)) (node (lf 102265051635850) (lf 114912858316945) (lf 113259898847256) (lf 102265051635850)) (node (lf 1433647) (lf 761933) (lf 1433647) (lf 1433647))) (node (node (lf 2885902347) (lf 1531963) (lf 4501537042520552914994) (lf 2885902347)) (node (lf 14161207443) (lf 15638012103) (lf 2056415) (lf 14161207443)) (node (lf 88521223381137) (lf 133055135768722) (lf 1425454) (lf 88521223381137)) (node (lf 35737416622121) (lf 16242229475) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 13758472331) (lf 1126002723126591642) (lf 1126033512673722546) (lf 13758472331)) (node (lf 10268893331) (lf 1679437) (lf 3162419) (lf 10268893331)) (node (lf 127005875298439) (lf 9003002018649834406036) (lf 131953878499386) (lf 127005875298439)) (node (lf 1466419) (lf 132506789404873) (lf 1466419) (lf 1466419))) (node (node (lf 113809185431687) (lf 106115557171377) (lf 66528440164409) (lf 113809185431687)) (node (lf 101715631349897) (lf 495439944778039310) (lf 83572547584016) (lf 101715631349897)) (node (lf 15771984011) (lf 8120901717) (lf 1884262) (lf 15771984011)) (node (lf 65424767508519) (lf 1126029664987136170) (lf 65424767508519) (lf 65424767508519)))) (node (node (node (lf 10134610055) (lf 66524279136281) (lf 7449731119) (lf 10134610055)) (node (lf 6493974569610265067656) (lf 13490512007) (lf 16846315755) (lf 6493974569610265067656)) (node (lf 121508719763613) (lf 132505178579089) (lf 131951596797976) (lf 121508719763613)) (node (lf 495422350444281870) (lf 14832730268) (lf 495422350444281870) (lf 495422350444281870))) (node (node (lf 13624254603) (lf 549472143847866410) (lf 138005152948403) (lf 13624254603)) (node (lf 86321931657363) (lf 14027399305) (lf 3227907) (lf 86321931657363)) (node (lf 88521156264080) (lf 6241853525) (lf 105565330604086) (lf 88521156264080)) (node (lf 62126769446953) (lf 4058752127208773959718) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 1171471) (lf 4094124061) (lf 136905641320661) (lf 1171471)) (node (lf 12282159251) (lf 15906480331) (lf 3293509) (lf 12282159251)) (node (lf 126456052375686) (lf 14967054487) (lf 1572928) (lf 126456052375686)) (node (lf 133603213631667) (lf 131957033582792) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 783705509597364358) (lf 106115490054320) (lf 136905641238745) (lf 783705509597364358)) (node (lf 7969822186296669536392) (lf 122609573945487) (lf 105562780467216) (lf 7969822186296669536392)) (node (lf 129205167022219) (lf 8120901657) (lf 2031736) (lf 129205167022219)) (node (lf 531455546046693398) (lf 1941613) (lf 531455546046693398) (lf 531455546046693398))))) (node (node (node (node (lf 1138823) (lf 101717107859607) (lf 16175177933) (lf 1138823)) (node (lf 1187857) (lf 1679561) (lf 136905574121656) (lf 1187857)) (node (lf 3959644179) (lf 1712209) (lf 131951059927056) (lf 3959644179)) (node (lf 1548465) (lf 14564270233) (lf 131957099724906) (lf 1548465))) (node (node (lf 13356032135) (lf 136902151184567) (lf 132506990739664) (lf 13356032135)) (node (lf 7674638256168252833928) (lf 1035941177416278150) (lf 67077994807356) (lf 7674638256168252833928)) (node (lf 8117414155484147122316) (lf 1080978823360086160) (lf 113260167282716) (lf 8117414155484147122316)) (node (lf 97318524477583) (lf 720976) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 13624369291) (lf 138001394393267) (lf 138005018599603) (lf 13624369291)) (node (lf 1677910035) (lf 1663051) (lf 3244315) (lf 1677910035)) (node (lf 1368103) (lf 14295916693) (lf 133053121708086) (lf 1368103)) (node (lf 106114751783057) (lf 127558852821190) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 5301723147) (lf 12685107357) (lf 8121147495) (lf 5301723147)) (node (lf 88520954929289) (lf 15906611405) (lf 3318163) (lf 88520954929289)) (node (lf 58827831894059) (lf 14966907031) (lf 136352327729216) (lf 58827831894059)) (node (lf 133053390676114) (lf 4501501009324950700074) (lf 133053390676114) (lf 133053390676114)))) (node (node (node (lf 1105927) (lf 828762948696850582) (lf 7584211023) (lf 1105927)) (node (lf 114909770817679) (lf 1630279) (lf 2056315) (lf 114909770817679)) (node (lf 102814874558603) (lf 5436465169) (lf 100065759117336) (lf 102814874558603)) (node (lf 1941693) (lf 1117012018828214424) (lf 136355548954736) (lf 1941693))) (node (node (lf 110511187435657) (lf 136352328261814) (lf 1085497268139327664) (lf 110511187435657)) (node (lf 12013707411) (lf 5973286921) (lf 1007727) (lf 12013707411)) (node (lf 213006) (lf 16309199059) (lf 131951865233436) (lf 213006)) (node (lf 96768768655502) (lf 194621209395299) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 9731940491) (lf 1126003273486450858) (lf 1126034063570518194) (lf 9731940491)) (node (lf 3691175943) (lf 113263389532298) (lf 3326245) (lf 3691175943)) (node (lf 100617059360903) (lf 16443482325) (lf 1523770) (lf 100617059360903)) (node (lf 16174686353) (lf 1908841) (lf 16174686353) (lf 16174686353))) (node (node (lf 96216999387275) (lf 4362567736) (lf 7986798647) (lf 96216999387275)) (node (lf 119307817394325) (lf 61028331806735) (lf 3252619) (lf 119307817394325)) (node (lf 15772016811) (lf 122060287819926) (lf 131955220676686) (lf 15772016811)) (node (lf 7852236853) (lf 138004481728683) (lf 7852236853) (lf 7852236853)))) (node (node (node (lf 9597689991) (lf 35737953558581) (lf 7449960495) (lf 9597689991)) (node (lf 114909770817673) (lf 13893181639) (lf 8255332459) (lf 114909770817673)) (node (lf 102264984453258) (lf 132505178595529) (lf 1245208) (lf 102264984453258)) (node (lf 26941189316623) (lf 761885) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 5033385995) (lf 33539064422427) (lf 4501537041969656250418) (lf 5033385995)) (node (lf 12013756563) (lf 13490512009) (lf 2048222) (lf 12013756563)) (node (lf 106113677893785) (lf 5973385299) (lf 126455514972206) (lf 106113677893785)) (node (lf 35737416622097) (lf 16242262243) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 10537279629) (lf 1548349) (lf 2007157) (lf 10537279629)) (node (lf 100615582834823) (lf 6241755211) (lf 3350935) (lf 100615582834823)) (node (lf 100067236438150) (lf 14967054547) (lf 133053390143546) (lf 100067236438150)) (node (lf 63225878470707) (lf 136904835915977) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 113811198713999) (lf 106115557171361) (lf 66528305946681) (lf 113811198713999)) (node (lf 119309428072601) (lf 495439394686681102) (lf 95667175669776) (lf 119309428072601)) (node (lf 102816082649227) (lf 5973385241) (lf 1917034) (lf 102816082649227)) (node (lf 65424767508503) (lf 1062978719843958954) (lf 65424767508503) (lf 65424767508503)))) (node (node (node (lf 11208351879) (lf 35737953542169) (lf 62129856716849) (lf 11208351879)) (node (lf 7674566190327676371080) (lf 15503843527) (lf 16846315707) (lf 7674566190327676371080)) (node (lf 6936696433977169445004) (lf 132505178546321) (lf 133051108442136) (lf 6936696433977169445004)) (node (lf 495422350444249102) (lf 1827023) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 10403045515) (lf 549472143847866394) (lf 134706483716307) (lf 10403045515)) (node (lf 117108525703317) (lf 15638143177) (lf 3293443) (lf 117108525703317)) (node (lf 105563922071704) (lf 7852466261) (lf 113261912113206) (lf 105563922071704)) (node (lf 62126769446929) (lf 4353927054535982366758) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1140973575) (lf 4362575925) (lf 16645005554) (lf 1140973575)) (node (lf 12282159239) (lf 13758980237) (lf 3342661) (lf 12282159239)) (node (lf 1035927981531652230) (lf 14564253847) (lf 126456722931776) (lf 1035927981531652230)) (node (lf 133602945163411) (lf 136355080093896) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 927820697673220230) (lf 106115490054304) (lf 136905641238713) (lf 927820697673220230)) (node (lf 7969822190145161576584) (lf 999913480378728646) (lf 113259361976336) (lf 7969822190145161576584)) (node (lf 1450155) (lf 12691900403601361141784) (lf 128658296356966) (lf 1450155)) (node (lf 531455546046595094) (lf 7584194667) (lf 531455546046595094) (lf 531455546046595094))))) (node (node (node (node (lf 1204359) (lf 100617327796375) (lf 131957302051020) (lf 1204359)) (node (lf 88520417992845) (lf 1745097) (lf 136905573990584) (lf 88520417992845)) (node (lf 3959644171) (lf 5436465229) (lf 133050571571216) (lf 3959644171)) (node (lf 1450125) (lf 16711884953) (lf 133056611369066) (lf 1450125))) (node (node (lf 7305658333200028598407) (lf 136901614297241) (lf 132506990739632) (lf 7305658333200028598407)) (node (lf 1812127763) (lf 1646665) (lf 67077994676284) (lf 1812127763)) (node (lf 8117414157133615890572) (lf 1080978823225868432) (lf 1277980) (lf 8117414157133615890572)) (node (lf 96218744414351) (lf 1859683) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 13624500363) (lf 138001260109979) (lf 138005018468531) (lf 13624500363)) (node (lf 1677910023) (lf 129206509478091) (lf 3178789) (lf 1677910023)) (node (lf 56628540203047) (lf 14832836821) (lf 136351656640566) (lf 56628540203047)) (node (lf 132504104607919) (lf 127558852821158) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 3154239495) (lf 12953559197) (lf 8121147447) (lf 3154239495)) (node (lf 101715631349911) (lf 14832738445) (lf 3342691) (lf 101715631349911)) (node (lf 58827026554891) (lf 122060287918278) (lf 1687630) (lf 58827026554891)) (node (lf 3825639475) (lf 4501501008774590709802) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 2617434119) (lf 101167352037526) (lf 7584210991) (lf 2617434119)) (node (lf 114909770817677) (lf 56630151028807) (lf 1007731) (lf 114909770817677)) (node (lf 85772310036618) (lf 7583965201) (lf 102264782405656) (lf 85772310036618)) (node (lf 1941645) (lf 1810525) (lf 136355683172466) (lf 1941645))) (node (node (lf 109960827576454) (lf 136351858475160) (lf 1990771) (lf 109960827576454)) (node (lf 10403111059) (lf 14027399367) (lf 974959) (lf 10403111059)) (node (lf 180238) (lf 14295916691) (lf 136349911810076) (lf 180238)) (node (lf 96218677297294) (lf 133606435250403) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 112709673787531) (lf 1126003273486450842) (lf 1126034063570387122) (lf 112709673787531)) (node (lf 10256632912558071889926) (lf 128656552321162) (lf 3309863) (lf 10256632912558071889926)) (node (lf 127005875364007) (lf 14832803989) (lf 126456320278586) (lf 127005875364007)) (node (lf 132504104607889) (lf 62129454243913) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 113809185431691) (lf 4362567728) (lf 2039929) (lf 113809185431691)) (node (lf 101715094446217) (lf 495439944778072134) (lf 3187075) (lf 101715094446217)) (node (lf 12550758539) (lf 122059885166742) (lf 133054732320846) (lf 12550758539)) (node (lf 1499191) (lf 138004481532075) (lf 1499191) (lf 1499191)))) (node (node (node (lf 11208302727) (lf 35737953558553) (lf 7449927759) (lf 11208302727)) (node (lf 114910844559497) (lf 127007486189767) (lf 8255332411) (lf 114910844559497)) (node (lf 121506840682651) (lf 114912858284177) (lf 126454038577176) (lf 121506840682651)) (node (lf 216198623455920142) (lf 14832795852) (lf 216198623455920142) (lf 216198623455920142))) (node (node (lf 9597722763) (lf 67623924949019) (lf 138005152948451) (lf 9597722763)) (node (lf 14161240211) (lf 14564335817) (lf 3162371) (lf 14161240211)) (node (lf 106113677893777) (lf 6241820755) (lf 128654538260526) (lf 106113677893777)) (node (lf 62126769446959) (lf 1892455) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 13758505101) (lf 35738222026805) (lf 8121131123) (lf 13758505101)) (node (lf 10268893319) (lf 14027432139) (lf 3178821) (lf 10268893319)) (node (lf 126456052433063) (lf 14564352151) (lf 136351925076026) (lf 126456052433063)) (node (lf 11289920813158069854226) (lf 136905372803273) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 113811198697611) (lf 106115288670369) (lf 545000433883349080) (lf 113811198697611)) (node (lf 7969714099905612644488) (lf 114912858300559) (lf 100065222246416) (lf 7969714099905612644488)) (node (lf 129205167055019) (lf 8120901705) (lf 1966192) (lf 129205167055019)) (node (lf 252231819058266134) (lf 1126029664986939562) (lf 252231819058266134) (lf 252231819058266134)))) (node (node (node (lf 13355835527) (lf 66524816023605) (lf 132507057856721) (lf 13355835527)) (node (lf 7674638247921714299016) (lf 13893165191) (lf 16846250171) (lf 7674638247921714299016)) (node (lf 8117288054694580748428) (lf 1080978823360118984) (lf 136349643374616) (lf 8117288054694580748428)) (node (lf 495421800352890894) (lf 6174736464) (lf 495421800352890894) (lf 495421800352890894))) (node (node (lf 11476787339) (lf 549472143847800858) (lf 134706483716275) (lf 11476787339)) (node (lf 116558434312338) (lf 14564270217) (lf 3326211) (lf 116558434312338)) (node (lf 105563922071696) (lf 14564368595) (lf 1490998) (lf 105563922071696)) (node (lf 12953460911) (lf 128108608643239) (lf 12953460911) (lf 12953460911))) (node (node (lf 3154255887) (lf 4362575901) (lf 16443654356) (lf 3154255887)) (node (lf 819738705199775878) (lf 14832771277) (lf 3342663) (lf 819738705199775878)) (node (lf 3825541159) (lf 14967005383) (lf 128655746220096) (lf 3825541159)) (node (lf 133603213598867) (lf 136355549880520) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 927837190414786698) (lf 106115489988768) (lf 136905641107641) (lf 927837190414786698)) (node (lf 7969822190145161560200) (lf 999913480378728590) (lf 1179664) (lf 7969822190145161560200)) (node (lf 1548459) (lf 16711885013) (lf 131956831289446) (lf 1548459)) (node (lf 531454995955236886) (lf 132507057873101) (lf 531454995955236886) (lf 531454995955236886))))) (node (node (node (node (lf 1204363) (lf 101167352135846) (lf 7584211051) (lf 1204363)) (node (lf 88520417992841) (lf 1745101) (lf 1121530463204868280) (lf 88520417992841)) (node (lf 10404224881745549475850) (lf 5436465225) (lf 136349106503696) (lf 10404224881745549475850)) (node (lf 1941681) (lf 136903762026649) (lf 136355146301546) (lf 1941681))) (node (node (lf 84122371432583) (lf 136902151184537) (lf 132506990543024) (lf 84122371432583)) (node (lf 3422773267) (lf 5436416071) (lf 67077457805372) (lf 3422773267)) (node (lf 1812127759) (lf 1728595) (lf 126454307012636) (lf 1812127759)) (node (lf 96768768688294) (lf 63229100089443) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 7453250302387237781643) (lf 138001260044443) (lf 133605898215603) (lf 7453250302387237781643)) (node (lf 3691192343) (lf 113813212455051) (lf 3260709) (lf 3691192343)) (node (lf 10846928735012546469894) (lf 16443449557) (lf 105565599039546) (lf 10846928735012546469894)) (node (lf 12953460881) (lf 127558852591782) (lf 12953460881) (lf 12953460881))) (node (node (lf 5301723143) (lf 105565801365660) (lf 7986896999) (lf 5301723143)) (node (lf 119307817394327) (lf 8707854109071898132620) (lf 3285391) (lf 119307817394327)) (node (lf 12550791339) (lf 122060287918230) (lf 126457662455886) (lf 12550791339)) (node (lf 4094107701) (lf 130307900334283) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 4764917767) (lf 100617260679318) (lf 7449960551) (lf 4764917767)) (node (lf 114910844559501) (lf 56630151012359) (lf 1007723) (lf 114910844559501)) (node (lf 102265051635858) (lf 132505178595533) (lf 105563317338136) (lf 102265051635858)) (node (lf 1062952877965000844) (lf 761941) (lf 1062952877965000844) (lf 1062952877965000844))) (node (node (lf 109961364447366) (lf 136352328261784) (lf 4501537042520553046066) (lf 109961364447366)) (node (lf 12013723795) (lf 14564270279) (lf 8188248174) (lf 12013723795)) (node (lf 1745010702) (lf 16309182611) (lf 105564793733166) (lf 1745010702)) (node (lf 1450033) (lf 15705358563) (lf 1450033) (lf 1450033))) (node (node (lf 10537246859) (lf 1126003273486385306) (lf 1099011914909499570) (lf 10537246859)) (node (lf 100615582834835) (lf 128656686538890) (lf 3326247) (lf 100615582834835)) (node (lf 127005338427527) (lf 16443416725) (lf 128655343566906) (lf 127005338427527)) (node (lf 1080969475564880016) (lf 136905372803303) (lf 1080969475564880016) (lf 1080969475564880016))) (node (node (lf 96216999387271) (lf 4362534960) (lf 66528440393785) (lf 96216999387271)) (node (lf 119309428007061) (lf 495439944778072078) (lf 3219847) (lf 119309428007061)) (node (lf 15772115115) (lf 1777753) (lf 136353267253326) (lf 15772115115)) (node (lf 31339772698647) (lf 1126029664987136202) (lf 31339772698647) (lf 31339772698647)))) (node (node (node (lf 13355786375) (lf 66524816023607) (lf 7449927727) (lf 13355786375)) (node (lf 114910844690577) (lf 15503794375) (lf 8255266875) (lf 114910844690577)) (node (lf 103914654638221) (lf 132505178595473) (lf 128653061865496) (lf 103914654638221)) (node (lf 495422350444281894) (lf 14832795804) (lf 495422350444281894) (lf 495422350444281894))) (node (node (lf 10403029131) (lf 67623924883483) (lf 138005152948435) (lf 10403029131)) (node (lf 14161436819) (lf 15638077641) (lf 3187075) (lf 14161436819)) (node (lf 106113677861009) (lf 7852433491) (lf 131953073193006) (lf 106113677861009)) (node (lf 62125695688721) (lf 4353927054535982596134) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13758603405) (lf 4362575931) (lf 13724918087124272185396) (lf 13758603405)) (node (lf 12282175639) (lf 14832738507) (lf 3195205) (lf 12282175639)) (node (lf 126455515504774) (lf 14967054535) (lf 113262583201856) (lf 126455515504774)) (node (lf 102816619585683) (lf 136355549880550) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 113811198697607) (lf 869298094524989600) (lf 545000433883217976) (lf 113811198697607)) (node (lf 7969822190145161576596) (lf 114912858267791) (lf 102264245534736) (lf 7969822190145161576596)) (node (lf 129204361715851) (lf 5973286937) (lf 1982578) (lf 129204361715851)) (node (lf 531455546046693414) (lf 1126029114627145898) (lf 531455546046693414) (lf 531455546046693414)))) (node (node (node (lf 11208417415) (lf 66524816023577) (lf 132507057660081) (lf 11208417415)) (node (lf 7674638256168252850316) (lf 127007486173319) (lf 138004951548090) (lf 7674638256168252850316)) (node (lf 8117414157133615939732) (lf 941365585509941392) (lf 100066027552796) (lf 8117414157133615939732)) (node (lf 97318524510375) (lf 753752) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 13624270987) (lf 549471593488007194) (lf 134706483585203) (lf 13624270987)) (node (lf 116558702747794) (lf 15638012041) (lf 3350935) (lf 116558702747794)) (node (lf 105563922038928) (lf 14832804051) (lf 126456051843126) (lf 105563922038928)) (node (lf 11879702673) (lf 128108608413863) (lf 11879702673) (lf 11879702673))) (node (node (lf 5301739535) (lf 12953559227) (lf 16645005524) (lf 5301739535)) (node (lf 1253401) (lf 15906513101) (lf 3342675) (lf 1253401)) (node (lf 3825606697) (lf 14967005335) (lf 131954281152576) (lf 3825606697)) (node (lf 102266796662930) (lf 1925227) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 927837190414786694) (lf 106115221553312) (lf 136904835801273) (lf 927837190414786694)) (node (lf 1269787) (lf 999913480378695822) (lf 126453501706256) (lf 1269787)) (node (lf 1400973) (lf 14564368537) (lf 133056342933606) (lf 1400973)) (node (lf 101717107957927) (lf 16175177963) (lf 101717107957927) (lf 101717107957927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14be0db81bb0a5d 0x14bc27981b509f1 0x14be20582ec89e7 0x163e204840b0acd) (w 0xbf22c8c2b50511 0x14ca2c9c301055a 0x14da299c57d081a 0x14ce2998409082e)) (q (w 0x16562c583790a31 0xe2a2cbc31105f9 0xeb41e14599856a 0xe0e1c182888b37) (w 0x16762be830d09fd 0x8222cfc409095d 0x6417f45a18422 0x169616a85908b47))) (q (q (w 0xc5414445a785fe 0xb9c14445a98622 0x16b60ba81ac8b57 0x8322d7c161049d) (w 0xe8a2d8c0d30296 0x5840cb45b38606 0x16d60da826e832f 0xe8a2dbc0c10411)) (q (w 0x3541b545b9861a 0x16f624b854a8b77 0x16fe203840f0af9 0x14fa2d3c5a70601) (w 0x16022e0c46308ca 0x17062e0854508d6 0x222e1c1630331 0x13b426845c583ba)))) (q (q (q (w 0x7560a081d5098a 0x134615883bf07b5 0x171e21482df0849 0x172615682b506d5) (w 0xab4151830f0511 0x15d40e084248b97 0xfd22e6c3f907f6 0x4b22e7c1a9007e)) (q (w 0x95c13545d1818e 0x17560a683c48ba7 0x9fa2ebc3850911 0xbea2ecc27b0306) (w 0xdfc1c145db8536 0x17760a681a68707 0x43e0888007021d 0x4462b784650a75))) (q (q (w 0x9f22efc1690351 0x53410745e1837a 0x17961c284848bc7 0xa022f3c48d0949) (w 0x12fc26544d589aa 0xec0d644bf8282 0x9e40bd824a8997 0x10412545e984be)) (q (w 0x5d41fa45eb849a 0x71413c45ed893a 0x17c61d683f08bdf 0x9f22f9c29305fd) (w 0xfc03c45f58392 0x15ca2fbc2ff05f6 0x5341e345bd8b7a 0x17ee0a681ac8bf3))))) (q (q (q (q (w 0x14a22fec48d095d 0x132c12745ff84ba 0x6a2265c4b102e6 0xd9a300c07502e6) (w 0x18161bf8603865a 0x109c21282b707b5 0x103c20485828c0f 0x182e21c81e28c13)) (q (w 0x183606781d70411 0x183e15a82bb0851 0xc0415a82d50649 0x104c29b461185fe) (w 0x101c29a46138b06 0xb0229ac613081a 0xfd2309c31307a2 0xc9230ac17d0316))) (q (q (w 0xbfa30bc285050e 0x9741354619853e 0x9640b1823c8c37 0x187e0e9823a8c3b) (w 0x18861c9825d0bcd 0x188e29e81450ae1 0xbfa23bc37908ed 0x58c0ce46258606)) (q (w 0x131427684b48c4f 0x66a276c1410002 0x12d40004629835e 0x86423b44b5896e) (w 0x12de1fd84a688ef 0x9aa315c4530945 0x6bc136462d84a6 0x18c60a181fa8c5f)))) (q (q (q (w 0x1472319c1af04dd 0x16ba31ac215042e 0xc4c14445af84a6 0x10402183f68c6f) (w 0xf401f83f68c73 0x18f60a2819a8c77 0x7da31fc21704dd 0x31c0fc464183a6)) (q (w 0x5f40c181a88c87 0xc9e19384328c8b 0x14de29b81b30a05 0x14da323c191036a) (w 0x8642b1453789e6 0x1926149836a8433 0xdb2325c29b0601 0xdaa326c01f0046))) (q (q (w 0x108a327c01f0046 0xa741b6465187b6 0x195619f82888ca7 0x120232bc45d0901) (w 0x55c107465987b2 0x13c132811a8cb7 0x197e0ec820e8cbb 0x93a330c1d904a1)) (q (w 0x60c13d466384be 0xe5c14383988ccb 0xe661c185ba872f 0x222ddc34b0891) (w 0x11da333c0d901b6 0x764228447788ca 0x118425746698936 0xadc15683c68cd7)))))) (q (q (q (q (q (w 0x102c18482ee8cdb 0x5c159802e8cdf 0x19c61e78428802f 0x108a339c13304f5) (w 0x2233ac429030e 0x19e60a7867782d2 0x183c21284030511 0x19f602f812a8cf7)) (q (w 0x12ca33fc1010251 0x4c01746818936 0xdb2341c0a3013e 0x17da342c39b0536) (w 0xbf2343c2ff0036 0x12ba344c0430076 0x764225468b88c6 0x1a3e22f84488d1b))) (q (q (w 0xe8a348c05f0259 0xc2c1d14693860e 0x1a5e0c083f68d2b 0x19ca34cc2a306d1) (w 0x136c140469b84c2 0x1a7624884ae89b7 0xe8234fc4990965 0x841b346a18606)) (q (w 0x7417d46a386ca 0x6418046a585fa 0x1a8c15183648d4f 0x82400f81568d47) (w 0x2c410446a9840e 0x1ab61ee83c28d57 0x4a2357c3cf0901 0xf6424446b1818e)))) (q (q (q (w 0x136626c82808d67 0x109a35ac45f0899 0x1ae61fa86b782f6 0xe7a35dc05f05dd) (w 0x1a8421346bd86de 0xfbc02282ca8d7f 0xa6c1b246c187e2 0x1b161cd84b28d87)) (q (w 0xbc2363c21f04d5 0x7c10346c98516 0x88c24246cb8412 0x1b3e05580be8d9b) (w 0x14da2edc39b0bb5 0x12642f8453784d2 0x181606886048be3 0x194a309c2950c25))) (q (q (w 0x124430e46538736 0x12ee25d80008c3b 0x225ec4bd0001 0x13140a040018972) (w 0x131626381408973 0xa020a0c4c90281 0x2140c4ef09ae 0x139c262400189d6)) (q (w 0x12ee27184ba898b 0x133a263c4e309b1 0x134c25e44c989a6 0x133e20784ae897b) (w 0x19440c383db0851 0x135e171842689a7 0x1366128817d0499 0x11ac25744e3816a))))) (q (q (q (q (w 0x13ae12b826c89cf 0x1142277c33f0b75 0xb322ddc44b0682 0xbfc17d86d1807e) (w 0x1b5622c86ae8da7 0x83236bc26504f9 0xf3c33a46d982a2 0xf3c31784288db7)) (q (w 0x1b7e150836c8dbb 0x12ba370c469095d 0x6c00446e38816 0x1b9e01f80088dcb) (w 0x9ba374c493095d 0x125425746eb8422 0x1bbe12f827c8ddb 0x119c25746f18392))) (q (q (w 0x1bd622984848de7 0x128237bc1d10499 0x2c419846f988aa 0xf0a37dc36b06ca) (w 0xf0a37ec29707a2 0xadc21246ff852e 0x7342144701884e 0x1c161d683ee8e07)) (q (w 0x12ca36fc0db0dbd 0x1b3c07c47078916 0xf2415883c48e13 0x1c3618483a28e17) (w 0xeb438282d70d81 0x1c46150836a8e1f 0x1c4e0bc810b049d 0x1c5606a80d10011)))) (q (q (q (w 0x129238bc49d0965 0x2dc271471988e6 0x1c6e0b7824e89c7 0xa5c37d471d84be) (w 0x304096471f850a 0x1c8e1c983a08e43 0x9fa392c21104d5 0x1a5c1f74727839a)) (q (w 0x1b7635086dc8e53 0x9e2395c3090741 0x734213472d8446 0xf0c01181528e5f) (w 0x78c1074731878a 0x1cd607f812a8e67 0xfba39bc33d0b49 0xf54144473987fa))) (q (q (w 0xe041be82888e77 0x1cfe1b783a28e7b 0x1bfa3a0c3d30785 0x36c38846ff87a6) (w 0xe241c382888e87 0x1d16113827e8713 0xf3c357834b0cad 0xd1416e85908e8f)) (q (w 0xa141ea86568b23 0x1d2e11384888e93 0x92c12780b303c1 0xa1415b86568e9b) (w 0x1d460eb820e8e9f 0x8341a083bf06d1 0x89406b8489090a 0x1d5618184268ea7))))))) (q (q (q (q (q (q (w 0x4a23abc3550411 0x34c36c47598182 0x1b660ec824c81a7 0x1aa23adc25f04f1) (w 0xeb437f475d83b2 0x1d8614d83c28ebf 0x168e14e85a306d5 0xa223b1c06d0601)) (q (w 0xf3c0ab47658682 0xffc0e584268ecf 0x122411287308ed3 0x1db624984ce8ed7) (w 0x176c2d186e705fd 0x2bc12646e78536 0x1b9c058836a8edf 0x1bea373c6c30536))) (q (q (w 0xbf23b8c2850526 0x123437c4773807a 0x1ce616287388df3 0x179a3bac0d90d09) (w 0x7940ea45e788aa 0x79600d815283ab 0x9ea3bbc13504f5 0x13a422b47798446)) (q (w 0x89c2ec4457898e 0x894332874489d3 0x7ac19d84568ccb 0xcee16482fc83d7) (w 0x115e19780d906cd 0x1dee19584590891 0x7ae25381eb0941 0x108a253c2c50b2d)))) (q (q (q (w 0xc3c1e785db05b2 0x1df616282fa8b2f 0x19d231bc30f0c6d 0xc4e144831307aa) (w 0xa6c2ed86d105fd 0x1dfe19586368da3 0x942149c2930da5 0xb5c32a478183ba)) (q (w 0xeb41e7876a8cab 0x1e0e24686f28ed7 0x1e160a8829f078d 0x1a123c3c33d0661) (w 0x12123c4c0b5015a 0xaec356478b8406 0xa543a0478d8786 0xa241718422852b))) (q (q (w 0x1d0600f80dc8847 0x9e23c7c3cf0785 0xd1c22e4791835e 0xf723cac4830f27) (w 0x1bd425247978576 0x1e661d686ac8deb 0x1e6e00f80b10011 0x15123cec29d06d5)) (q (w 0x1b241b5479f843e 0x1e8e1d683f68f43 0xc4618083110599 0xa741b5833d0b4d) (w 0x123c25b47a58ca6 0x1e9e31781a8896f 0x9b23d4c0690255 0x41425e47ab836a))))) (q (q (q (q (w 0x96c13547ad8206 0x6c425c47af843a 0x95410d826a8f63 0x1ed60d881408f67) (w 0x1ede00d81a302a5 0x1ee61a3833d0891 0x93a3ddc06f0355 0xeb43dc47bd82ea)) (q (w 0x1f060e081a88f7f 0x6b23e1c0750601 0x8c0d647c582b2 0x6ac0bd81ac8f8f) (w 0x1d561fc87548f93 0xb2a3e5c2d50599 0x1f361fb83f105b2 0x4923e7c1c70dad))) (q (q (w 0x1a0a3e8c1210152 0x1a5a3e9c0a3057e 0x92a34bc705075a 0x1942382c24f0166) (w 0x62408f465185c6 0x1c417f47d5823a 0x50c0cd47d7853a 0x1f6e1d283e48fb3)) (q (w 0x1e6e1b2879b06d5 0x6a2318c6310791 0x181a20fc41f0302 0xb5418f47dd8382) (w 0x1f863c3836a8fbf 0x11423f1c0af0011 0x1f2c17f47e583be 0xbfc39b836a8f97)))) (q (q (q (w 0x1f9e15782a28e6f 0x13aa3f4c36d06ce 0x53410641bb8376 0x11de22a84768fd7) (w 0x10923f6c14303f9 0x54c1e447ef8302 0x194c19e836a8fe3 0xa6c1e447f3853a)) (q (w 0x1fde14d87f08feb 0x13da3fcc7e106d9 0x1cdc34247fb836e 0xf1a39bc29b0c96) (w 0xac41b547fd8536 0x743f347ff8576 0xf223f3c36d06ce 0x672400c01b003a))) (q (q (w 0xe2c1b348038286 0xa0c2e48292900b 0x201e1e783c48527 0x9aa404c3bf02ad) (w 0xe9c21745a18b42 0xfc416c83f69017 0x1a402e84fa901b 0x2046034812c901f)) (q (w 0x4042914813818e 0xffc1f848158a92 0x148c30d8556902f 0xfc40c5824e9033) (w 0x20760be81a69037 0x6a40d3803b0dc9 0x92424d81e08dcb 0x1c14372481f849e)))))) (q (q (q (q (q (w 0x208e0b38821849e 0x117a412c1c10dc9 0x8aa413c44b0b76 0x1914127482983fe) (w 0xc342b5482b82ce 0xffc303482d8616 0x14b41bc8508905f 0x15e41bc85129063)) (q (w 0xf6e3ff83da9067 0x1fa23ffc3230b55 0x12743e64835865e 0xa1c1988804906f) (w 0xe4c29248058506 0x1fe241dc39f1073 0x2bc40f47f98936 0x5d441b483d8492))) (q (q (w 0x20fe0ba83f6906f 0xb7c15b841d0639 0x6400f81aa9083 0x81c422c7e31087) (w 0x12641d84847841a 0x205a424c3f507e6 0xaec1ec484b82d6 0x1aca426c483090a)) (q (w 0x213422e8347050a 0xc8414183228d67 0xc8e143831e8643 0x213e0c08187034d) (w 0x1092428c43d0761 0xef40d34853879e 0x215e18d828890ab 0x166a42cc47f0f2d)))) (q (q (q (w 0x44a157c2bb055e 0x88c3ad459b8086 0x2176111820690b7 0x181a42fc2b707b9) (w 0x88c24448618316 0x219605b81e290c7 0x21a61048867887e 0x1a8a435c2bf0139)) (q (w 0x69a436c3650562 0x2bc0f1486f807a 0x21ce106820710e3 0x6aa2e7c1770b9d) (w 0x90c103486f90de 0xb342c9487590e6 0xacc01645938506 0xace1b580fb0046))) (q (q (w 0x187243bc1010255 0x40411d48798202 0x104c2e1425984b2 0x1c7624e871c90f7) (w 0x192a3dfc4990f7d 0xe6c361464b8736 0x1c4e24e87128d87 0x1f5a3c0c49b0f01)) (q (w 0xe6c3f947d78736 0x21f60b587c08fe7 0x1dc22d1c39b0b45 0x12c43fc47718736) (w 0x1b461cd86d08ff3 0x1cda149c39b0525 0x126434b47378736 0x1d4e1be87528d2f))))) (q (q (q (q (w 0x12ba387c4990e1d 0x1194318487f880e 0x1f4001807e8c63 0x1fe1c0877080fb) (w 0x1e923b8c48d0cd5 0x123c43f47a58736 0x1db6233876c90ff 0x69a440c25d0949)) (q (w 0xfb40d448838302 0x221616a82ca87db 0x221e0f1800502ad 0x534303488990ea) (w 0x223600c820c9117 0x1142447c14d1099 0x223c1064891816a 0x225602086e49127))) (q (q (w 0xf7244bc3eb0765 0x120a385c3c50e16 0x2b40864899879e 0x22760b581a69137) (w 0x4e244fc2bf005d 0x72442d48a1862e 0x22961ac84b29147 0x92a453c0d70411)) (q (w 0x1408648a98936 0x22b60a6870a9157 0x1172457c1bd0eb5 0x10c08648b18682) (w 0x12f2459c705049e 0x98c12748b5818a 0x22a60ec88a8916f 0x22e613081090491)))) (q (q (q (w 0xfc2010c0210419 0x6c44648bb893a 0xadc15a8488911b 0x22fe0ec845c917b) (w 0x92c128803b0c89 0x230e0c1886e9183 0x231612880ad0411 0x822463c18707e1)) (q (w 0x53410348c981b2 0x1e563ca88629197 0x120c3c9c7930911 0x9f4045807a919b) (w 0x1c212818b083e 0x54c06e81c90852 0xf1c101801f0452 0xf3c1ac83630912))) (q (q (w 0x8a4242441f8736 0x126c271844c919f 0x234e1cd856491a3 0x23562b381450a75) (w 0x235e20b84130af5 0x4ac080c1010a49 0x236e1e7873091b3 0x21ba30fc4950c3d)) (q (w 0x153a46ec00902b2 0x15fa46fc4950926 0x11a40fc48e188d6 0x11a432041f983a6) (w 0x193e258864e8c83 0x58c471c05d0331 0xc5c21448e58826 0x23a61a3845e91cf)))))))) (q (q (q (q (q (q (q (w 0x66a475c21504d5 0xb2476c41900d2 0x63a044c2b90112 0x157a01ac03d006a) (w 0x15a201ec64709e6 0x77a279c4190826 0x70c13e4647800e 0x92c0ff81a68387)) (q (w 0x23c60ec844c91df 0x131a479c1c704f9 0x96c25f44c7871e 0xe441c784da91eb) (w 0xdd61ba869291ef 0x21ca263c391098d 0x5cc4604693885a 0x23e602c82fe9183))) (q (q (w 0x1a7230cc0710c31 0x1d40d4469d880e 0x23f603b87c891f7 0x1292237c46f04d5) (w 0x12d2237c46f0952 0x16cc21344a5820a 0x23fe0c08852896b 0x6aa480c2170ba5)) (q (w 0x1b54144490380b2 0x19c418c831b0712 0x241e2488258920b 0x46a484c05f0ba1) (w 0x6c0ac490b830a 0x11ac20b84ae921b 0x24460da84ea921f 0x1e8a489c2570e49)))) (q (q (q (w 0x73447347a38932 0x129608184a491cf 0x77a48ac0690339 0x11bc2574917816e) (w 0xa04270837a88df 0x5ec0c383f48503 0x10a4201873a86f7 0xc6442b44e1884e)) (q (w 0x75242bc4e10e77 0x29e11e8239014e 0x1fac103886f1089 0x21bc42341d5829a) (w 0x4ac00784a4908b 0xc6c214400f825a 0x1840cc43d187a2 0x16fc304857a80c3))) (q (q (w 0x182610b826a8b7f 0x15da423c48f0ae5 0x5407c4919891a 0x24760d9863e9237) (w 0x16be13685af0331 0x8340b081430329 0x94c07f80c1049e 0x12c4136812b025a)) (q (w 0x247e08588b6832b 0x1362490c17f0245 0x130c08344d98962 0x60412740018002) (w 0x6ac29841078316 0x6bc02c81430326 0x130e0d9826c8327 0x1b3a490c921049d))))) (q (q (q (q (w 0x248e24280f908b2 0x148a492c40107e9 0x60c429492784ba 0x20e41d049298316) (w 0x24b60e588569257 0x6b2492c16f1249 0x101c2ba492f80ee 0x1044203856a9263)) (q (w 0x14fc1e785409267 0x13ec18485028a83 0x5ec3314503905a 0x159a416c4b10eb6) (w 0x17aa49ac419082e 0xd2c45f45eb8962 0xe8c1858564926f 0x59c0df81a89273))) (q (q (w 0x21ae45e886a9277 0x142a45ec06b0351 0x143a3cfc6350f3e 0x22fa10cc6350432) (w 0xf3c44c8489068e 0x18d618584fc8a1f 0x18f249ec6a10139 0x64c096463d882e)) (q (w 0x140c1d141938c7e 0x250628183a0927f 0x1824a1c38d0d79 0x10342b540618366) (w 0x64c0fd49458832 0x251e407812a8327 0x215c1ec494981fe 0x248c22c802b0122)))) (q (q (q (w 0x12c4125870503c2 0xa8a015c4850262 0x138c040836910d6 0x5ec0bf810d000a) (w 0x4c4258802b0082 0x15d2015c5d7070a 0x215e2b284e38e56 0xae2eb802b079e)) (q (w 0x2a6054834f017d 0x3e4049842710ad 0x2a401581830316 0xae0988385090a) (w 0x14ac2af825d04d9 0x159443581af0e56 0x11643f8892d07b2 0x24e24281e1087a))) (q (q (w 0x24c2f581831279 0xd8c086804b0076 0xac06a80d101c6 0x20e42eb83850262) (w 0xe6c29889490262 0x14c401e81988057 0x2a636483688127 0xa1c22e843f0e2a)) (q (w 0xf542138303063e 0x58440788d30126 0x12141c2853109e6 0x6040b783850bae) (w 0x93c126817b02da 0xac1cd84b104c6 0xd3c3674093827a 0x41e258810681c7)))))) (q (q (q (q (q (w 0x234c27181cb0d7d 0x24c08381311072 0x2524298402b8056 0x109c16e831e8127) (w 0x5fc09189410e02 0x24c083824f02f6 0x2482049c2630962 0x24c1c6812b01fe)) (q (w 0x14c440782630962 0x4f401580e90736 0x93601d810c8127 0x11a295c0ff0f51) (w 0x9405b800902da 0xbc4161828b06d2 0xc0c046808b05de 0x72c429842702aa))) (q (q (w 0x1a43958575020e 0x206429584d90832 0x24c09888390a62 0x84407980e501e2) (w 0xe82015c39b0056 0x247429e408d8c6a 0x24e2ac84fd0af2 0x15e429282170c35)) (q (w 0x186e12e846e8a57 0x4c42ac852b0a79 0xae298802b0126 0x1d4c05d891b02ad) (w 0x89406b820d070a 0xe1409e8485117e 0x24e0158225114e 0x14ae1df833106d1)))) (q (q (q (w 0x3e401381570ea6 0x764242820d01c6 0x229c1c280d70bae 0x89430680930262) (w 0x1f6410640278056 0x9bc10881948127 0x5844014195901e 0x1afe454865f0c6b)) (q (w 0x14c40ca81b309f9 0x1afe06b86be832b 0x15641cd81950055 0x229c1298724832b) (w 0x149235fc1d90d7e 0x1afc48c84190c36 0x106441c80690af2 0x9c298861b91a6))) (q (q (w 0x15640ca81310056 0x4b40608092804f 0x7442db867e8057 0x12ba0cac525120e) (w 0x12943d845b78b7a 0x8cc0cc46bf8256 0x1d9c24442338256 0x82410386cb01ce)) (q (w 0x6cc27540e7844a 0x50c108820c8d93 0x13f2365c19b04de 0x9c298854b0d92) (w 0x1d4e20c88d28d93 0x152c46c806911a5 0x1b2409880270a62 0xf3c24440278ab2))))) (q (q (q (q (w 0x83431a824e8d93 0x12c42d7463581fe 0x15cc24985768b5f 0x206600188aa9007) (w 0x22da435c17b0131 0x46a455c4b102da 0x12c4131824f02fe 0x1c043ef8426916f)) (q (w 0xc00281128fbf 0x2476488856a9237 0x20442b782170325 0x24863a985308327) (w 0x16ba455c10b1155 0x23b22d7c12b01fe 0x16ba491c26f03e2 0xa4249ec53100d2))) (q (q (w 0xbcc1778145054e 0x13740b08033033a 0x97447a824f0002 0x3fc11884b104a6) (w 0x15c448285768003 0x13f4257846b08d2 0x6bc490853d0aea 0x234c49e81b3036a)) (q (w 0x1c6a148c5311242 0xc15142a78962 0xb5422382cb06d2 0x205c380842709b2) (w 0x12c4083817d0c2a 0x30407f82a70736 0x15cc3b5812d0256 0x1a41c2848f1232)))) (q (q (q (w 0x6d42ba8291035e 0x14c449088d3127a 0xd3c29581568523 0x3ec07b801503b2) (w 0x82430685d7090a 0xa4406b8225041a 0xa462bc8027070a 0x4aa153c4610ad9)) (q (w 0x64c06480cb0002 0x14c4034839b04d6 0x119431f81b10a7a 0x14c4469853d042e) (w 0x6490829108da 0x334260825b0989 0x93c0b0819d001a 0x6c409580ff014a))) (q (q (w 0x37c25885af1022 0x14c412981ed00d2 0x84431a812a8193 0x33606b84b104d6) (w 0x11b406682630c35 0x234c00080c900d2 0x649082910a62 0x204411980cb0d7d)) (q (w 0x152c298825500d2 0x1c942eb40c991a6 0x243c2ba8571079e 0x124429880c90f56) (w 0xda2064c54b0a7a 0x3ec43380151012 0x175c4538485041a 0xe1406480d7044a))))))) (q (q (q (q (q (q (w 0x401389210af2 0xc1c00782f0804f 0x1a420c846f11ee 0x6c410e87b1097e) (w 0x9ac469825704da 0xaa007c54b04ae 0x3c29840c98dd6 0x152a007c001004e)) (q (w 0x400780278922 0x3e39a81068003 0x1d9a066c8bf0909 0x12c43e640fb802a) (w 0x876258874c8327 0x12ba119c3fb0941 0xfec2b5425589e6 0x2514257425b8ad2))) (q (q (w 0xbce0c584248523 0x12c422489170895 0x6000855887f7 0x22237c4170d15) (w 0x119c29f448f83b6 0x23842a144c188d2 0x95429844c58982 0x1612262c4c509bb)) (q (w 0x14ae46f8553092e 0x13162bb848d0989 0x4cc13e817b0439 0x14ac26e458584c2) (w 0x114c119854089bb 0x1506234853c8467 0x1ba42b944dd89ba 0x183629885af89e6)))) (q (q (q (w 0x89c2f282330bad 0x183423084690a8a 0x15cc24983b51072 0x426284dd0b0a) (w 0x89c2eb42338aee 0x14a40348876876b 0x2362249c54f0ad2 0x13162a5856500d2)) (q (w 0x14f226ec32f06d1 0x954294c57908ca 0x183609b827c8b0b 0x186e1af835301ed) (w 0x24aa31ac5d90001 0x62c21386bf8606 0x72413e82650dd3 0x9e2392c0010e37))) (q (q (w 0x4cc11381c90dd2 0x1612374c0010e4a 0x161629886e90b7a 0x9ea274c4e90001) (w 0x1cd409046e984ca 0xf741418285072a 0x117c0ef844c87bb 0xf1c05d80b906ba)) (q (w 0x66c07f81430236 0xf742e084b10256 0x71c0c2880f04aa 0x1b5c0d786e904e2) (w 0x13a426285bd09e6 0x161411985310002 0x2ee281892a8173 0x2e408dc133026e))))) (q (q (q (q (w 0x205cc0010b0a 0x211c25742338de2 0xc0c007842684e3 0x72409988390742) (w 0x41198137101e 0x93a007c0b90a62 0x97c0e3817b1292 0x14c400084b10dde)) (q (w 0x4007811b0172 0x35c38488a6801f 0x24e06b80928173 0x3e2119c1370e4d) (w 0x35c1c2820d01f6 0x1c0418f82870d9e 0x39c0c58427084a 0x8cc13f813304f2))) (q (q (w 0x39e000800f0442 0xe8c143836f0171 0x34c181831f005a 0x62c30384270e02) (w 0x9fc13c813301ce 0x400782210466 0x203c279809281cf 0x8cc07381af0a62)) (q (w 0x24e000800f0442 0x1762073c0690a91 0x40078221026e 0xc7e09985d881f7) (w 0x1fec2a843dd8442 0x1c8410681430c4e 0x13cc407802b101e 0x3c11083dd0926)))) (q (q (q (w 0x14c404980fb0002 0x4dc12f827a81f7 0x119c2bd43dd8442 0x1a6c1ee80ba8927) (w 0x3c07d80930442 0x1f7c30a400f8002 0x1312049c4b107fe 0x431a85310266)) (q (w 0x205430f856c81f7 0x1a417743dd8a76 0x13a41ee854889d3 0x181c18182c3075a) (w 0x1da40be8615102e 0x89c25886d707fe 0x4dc0e6827d04a6 0x1244246855287bb))) (q (q (w 0x13a6049827c8923 0xc0c46c87230a41 0x4cc40783ff084e 0x3ec29883dd09d2) (w 0x40e48001001e 0x148a1eec5310ea6 0xa4429844e98e46 0xf7411380270a52)) (q (w 0x9f207dc00101f6 0x181a148c2610266 0xffc10e88b30f46 0x89c258825f02de) (w 0x3c0e482910eb6 0xdea1eec0fb0002 0x97c13c816f1166 0x3c2a9c4b10d36)))))) (q (q (q (q (q (w 0x234a2c2c0fb0002 0xa2c4a2850305da 0x35409280ed004a 0xb2c004815505ae) (w 0x8742f8807d0586 0x61c0e3837b0212 0xa4438e816f030a 0x97c25881330e26)) (q (w 0x14c407d83dd0b0a 0x2502076c001001e 0x20e41bd827d026e 0x3b4258816f1166) (w 0x3ec000800f04be 0x60c04940ed87ba 0x3c07682210466 0x46c13f40938002))) (q (q (w 0x3b411080930306 0x241c29140938002 0x203c0cd84190a92 0x229c10681d10286) (w 0x4dc339853101ae 0x24c13c81af04f6 0x154c00080ed0442 0x40768221001e)) (q (w 0x6542a540018736 0x142c2358514801f 0x3b60e381388127 0x205409440fb84f6) (w 0x14441bc856e8237 0x87609a88f2832b 0x13c2148c3790aa9 0x654185850706f2)))) (q (q (q (w 0x1432176c39f0742 0x87427e42918522 0x20cc41d88d30d2a 0x87611181910002) (w 0x203c0e489450055 0x9ec09a839b035e 0x9e4076821d04f2 0x644000821d04f6)) (q (w 0x13f42dc85748057 0xac132800e81db 0x876419883a801f 0x9ee13281910002) (w 0x20ea1eec8a1084d 0x97c007450b84ca 0x88c13d400f8056 0x1c82007c02b001e))) (q (q (w 0xc242ca402b901e 0x9ee1cf83a1032a 0x12cc007c00f0ab1 0x20442b2455384d2) (w 0x46e408811a8b0b 0xd9a30fc0ff0251 0x8c3f44627868e 0x9ea31ac20d06da)) (q (w 0x6dc43d4695871a 0xe041ec41b780ba 0x1b5e11186cd0906 0x99413c81850245) (w 0x9ea377c1390dd3 0x4d44a347099072 0x1c4e091812501fe 0x71c04e80530e11))))) (q (q (q (q (w 0x13f441989388e47 0x99413e81350e4b 0x99413a890a8e4f 0x6bc13282768e6b) (w 0x1c9409a856511da 0x1dda13bc2070286 0x37c392475384ca 0x11143ab86cc8ecf)) (q (w 0xef42274769886e 0x9943c8476b8906 0x176440781390336 0xd9423c83c28eef) (w 0xd6c1df88628f23 0x21743b584350f22 0xf223b5c7690412 0xdb23c8c20506b6))) (q (q (w 0x120c3c8820d077e 0x1dac22184390d9a 0x30408d47698ed2 0x37c10482770ed7) (w 0x1e46060858484ef 0xbce0e482f304f1 0x1c4e132804f0e25 0xd241a282f30e12)) (q (w 0x2414b83bf0716 0x1e44106836d06ce 0x9dc0ed84450dbe 0x9a400780df0ed2) (w 0xd841e442778aa6 0xefc2e346df8406 0x7241c5828906d6 0x1a5438945c78dfa)))) (q (q (q (w 0x83c0a880090b8e 0x110426280bd0dbe 0x3c06f832f0656 0x9dc111855304d2) (w 0xe2c1a3844e8b8f 0xdb41b382970782 0x3c06f85c7041e 0x88c2c280c104d2)) (q (w 0x1c9c41d434784ee 0x1c2c1b3836f0392 0xd1c221844503fe 0x9dc11185850182) (w 0x154c134800f01be 0xdbc285827884ef 0x10e436686d70392 0x154c0c882230d52))) (q (q (w 0x30431a434784ee 0x64435484450b0a 0x9dc2a98269001e 0x9f409a87668b8f) (w 0x131405e82650e6a 0x1448d864d0656 0x37c0c8820f0cb6 0x30413b8269001e)) (q (w 0x171e1a385c70b0a 0x1c8a269c5b309a5 0xa1c2698767063a 0x5c14c836f0716) (w 0xdb41b387e90fce 0x161406085c7088a 0x37c2a98277068e 0x120a13bc269001e))))))))) (q (q (q (q (q (q (q (q (w 0x62c1ee429990ce 0x724396827f04ca 0x1da435484390dae 0x9a400781910aa6) (w 0x161c0db8506868f 0x3b414883790b2a 0x19fc41844d381be 0xa4641c839f0522)) (q (w 0x99413c45078ea6 0x17427e45958392 0x1a5606085c7825a 0x1b442ed82d9084d) (w 0x1b5e18b81cd0da3 0x1a5406080df0a0d 0xd1e13b80df068e 0x141e25984450d09))) (q (q (w 0x55c32984450965 0x1b7e104820d0a0e 0x1b7a389c78d06d5 0x9a40078191068e) (w 0x3fc091434784ee 0x1c8e16e83948dbf 0x1f3a148c0df0521 0x1cd634a8727826a)) (q (w 0xd1c11180c10522 0x1dfc343820e8523 0x1a14283829b0dae 0x1dfc34345078d3e) (w 0x83c32d8653053a 0xdbc2d986748ecf 0x239c3b3844506ce 0x644259850707b6)))) (q (q (q (w 0xa4413b8269001e 0x1ab2283c3470446 0x1a1414d82930882 0x1552149c69f0966) (w 0xe2a220c54d08c6 0x1fcc038864f0b26 0x83c32d88270006 0x1c9c41d4593875e)) (q (w 0x11141b3836f0cb7 0xaf41b547678966 0x164a15ec02f002e 0x141c14984d30ece) (w 0x3c0c8869f0522 0x88c13b80df04d2 0x9a40078681068e 0xa461e7879484ef))) (q (q (w 0x1d4c3bb42938446 0x37c14989450236 0x46e0a1822304ee 0xf3c2cb873d10c5) (w 0x2f416e86e88527 0x176419286170272 0x176c325806d0076 0x1fc14980090592)) (q (w 0x9dc06f88c90236 0x88c0c886a910ba 0x1e3c1ad886280ff 0x1874291411b879e) (w 0x1fc24f85528527 0x30413b885d003e 0x1c2203fc27710e2 0x118c2bf43478e4e))))) (q (q (q (q (w 0x20cc32d44d388c2 0x1fc06080df0b8e 0x9fc13283dc80ff 0x17dc210841d04f2) (w 0x3c0c8829b0ec2 0x9dc1d980df04d2 0x127c259441d803e 0x15fe1d987f48a0f)) (q (w 0x22222c9c4670b19 0x1cb2148c2230522 0x64425982910392 0xdb2148c2230412) (w 0x1e540f183bf016e 0x82410682910d66 0x88c3ca42918446 0x9a400782908c3b))) (q (q (w 0x1c2605b86848523 0xbcc05b84d106d9 0xa44134800f03c6 0x1fc104820d04ee) (w 0x7241ff84b483c7 0x83c05b836706de 0x1fc134800f0e66 0xcf431b42f384ee)) (q (w 0x1a1414d868706d6 0x19343f983308ecf 0x1c943b38157000a 0xfc1f947778322) (w 0x109413983bd0132 0x12c0b883ff031e 0xcb41b64273839a 0x109418c84d10512)))) (q (q (q (w 0x9cc00483ff084e 0x7340a883d1057a 0xbcc3bb81cd105e 0x1fc1488269001e) (w 0x78e0f180df04ee 0x141a139c7e10c99 0x9dc134800f03c6 0xaf61a3872483c7)) (q (w 0xbce2aa89070a59 0xdbc41d872701d9 0x1ccc10780b706ce 0x9dc03f8269001e) (w 0x78c15e40ed83c6 0x37c13b807f0522 0xfa42cc85da857b 0xa6c1b5878d067a))) (q (q (w 0x3c25982bd0d0a 0x9dc03f829104d2 0x162218cc1e301be 0x1dc42b6432d8ee2) (w 0x140118272868f 0x644076831902ae 0x9dc03f8269001e 0xaf414d871281db)) (q (w 0x3b41d98269001e 0x9dc03f829103c6 0x15e426984ae84e7 0x14ac29a8273057b) (w 0x1fc14881e301da 0x1d8a03fc2770322 0x1c7c35640ed8592 0x8220f1c29b0f1a)))))) (q (q (q (q (q (w 0x46e111850f0236 0xecc08d865b0e49 0x9a400782770e2e 0x107208dc0df00fe) (w 0x9dc38b857f0406 0x9ce03f8269001e 0x1fd2148c7670419 0x46c36b82730ece)) (q (w 0x9dc38b83b30322 0x46e03f8269001e 0x9ce060865b0b8d 0xc6626985930b01) (w 0x9cc1ed81c90851 0x46c45183a30606 0x46e03f8269001e 0x20ea139c1c710b5))) (q (q (w 0x88c49f83d18ea6 0x75c3fc84b287d3 0x1874104820d077e 0xb8436f441d8446) (w 0x98409480bd05ba 0x1a1c09c8617064a 0x1fd406c83d10bb2 0x3041f482950536)) (q (w 0x88c38b83b3083a 0xa56134800f0322 0x162a170c3470add 0x2514170870d065a) (w 0x9dc03f811b052a 0xecc0f142e181be 0xa5417083258e2e 0x9dc06f8269001e)))) (q (q (q (w 0x1aca14ac11b00fe 0x200c15e82e18446 0x14cc134800f0e2e 0x9dc08d82950322) (w 0xa9c2b7411b80fe 0x159c233856c852b 0xcb63938724854f 0x1fc06f88a31065)) (q (w 0x42c09143478236 0x6141a5834f0272 0x216c22e8779038e 0x1d0c06c800904be) (w 0xdbc2428269001e 0xd3c37743d18446 0x91449b88bf0bb2 0xf4410484b304e6))) (q (q (w 0x9a40078223090a 0x3043d0427386de 0x1a4184881107a3 0x2514139858b032a) (w 0x9dc06f8269001e 0x46c1bc836f00fe 0xd0437d4195868e 0x88c242829b0d86)) (q (w 0xdaa139c269001e 0x9cc19243e98536 0x9dc134800f032a 0xd1c08d836f00fe) (w 0x163418c85fc80ff 0xd1c03f853305c2 0x46c1bc82770322 0x46e46b84ae80ff))))) (q (q (q (q (w 0x144a0cac29b0b4d 0x19cc41d427380fe 0x142213bc2730a16 0x6dc43c84f10ea6) (w 0xb8628685190a2e 0x1a72192c491095d 0x11141b3434788c2 0x144c1bcc0d7114e)) (q (w 0x9a400784b300fe 0xaca20ec27706de 0x4cc43982b381ae 0xa4426244d386de) (w 0x3c269819101ae 0x1fc289823304d2 0x1a7a20ec41d04ee 0x1992269c269001e))) (q (q (w 0x21941b34509826e 0x3c285c0d7114e 0x9dc139836f04d2 0xd0c36744d389a6) (w 0x35c453836701ee 0x3c3b484b28a1f 0xac07c452b84d2 0xd3c30b802d0d0e)) (q (w 0x21cc22e8151077e 0x12140c88269001e 0xdbc170886307a6 0x1fc269841d04ee) (w 0x1fc17085090a56 0x13c2015c4d3083a 0x143428c8517036e 0x4cc01680b8836f)))) (q (q (q (w 0xdac19582b3052e 0x35c3a18367041a 0xb82159c36f036e 0xb8603f841d09a6) (w 0x13c609b87530a1d 0x9a400782b305c2 0x107413b836f00fe 0x142c0db42b389a6)) (q (w 0xd1c28d41b786de 0x143428c85170a3a 0xac15981b709e2 0x9dc1b7841d09a6) (w 0xae03f8269001e 0x6de09b81c70e89 0xdb4106829d02ad 0x55a0e3c0d70c6a))) (q (q (w 0xdac10682778046 0x1aa444388728567 0xd1e18f827285c3 0x153420ec9070a4d) (w 0x71c433848489e3 0x9a400786a9070a 0x71e015819104e6 0x16f40e3868b05e5)) (q (w 0x74427884d311ae 0xac1a381910d52 0xac11085128057 0x19fc292402b80fe) (w 0x9e4407862880ff 0x90c09b829b0286 0x229c287836b041a 0x3c1cf836f01ae))))))) (q (q (q (q (q (q (w 0x88434d883904d2 0x71e2a9802b04e6 0x13cc11980d70521 0x64438b81c70a6a) (w 0x8840158269001e 0x35c15941c784e6 0x64441c839f06de 0x88434d8269001e)) (q (w 0xae0e3802b04e6 0x20020e3c3930bcd 0xba119c4b30886 0x9a604c809f0572) (w 0x222139c2650be9 0x126c47840898026 0xf60c8803c8523 0x2492159c49b0d19))) (q (q (w 0xe6c0ca42b9893a 0xd1e0ee88d0832b 0x206a030c41900c1 0xe6c0f14393893a) (w 0xeb424c844883c7 0xad615a874e89a7 0x22e2191c2850645 0x1c5c29a44f183ae)) (q (w 0x142e0eb80088a13 0x163c2be84150ad5 0x12740ba88208a1f 0x149634f85be8a37) (w 0x9f2295c2650bc1 0x14b60de814d103a 0x154e0e288610bdd 0x15b62a7840f0a99)))) (q (q (q (w 0x15fe2b8840f0ae5 0x6ac4218233041d 0x14c2119c1c5029a 0x200c15e45538aa6) (w 0x200c28484ae857b 0x142634087170632 0x1dc0044589915e 0xd22c9c6010b1f)) (q (w 0x80c402807b080a 0x13c42c981a70296 0x59c0d4827d0272 0xa8c1c586fa806b) (w 0x63c2028283050e 0xd4039808500de 0x6f413e81670352 0x1a04284858904be))) (q (q (w 0x16fc15e40358e2e 0x88445381d9057b 0x12ba01ac717006a 0xd42de84058b7e) (w 0x162618684fc8a13 0x15c22ccc02b0a61 0x15e428485e188c6 0x21240d082fc8a13)) (q (w 0xc6401a83248343 0x15c42048574806b 0x6a201ac03505fb 0x1a7c01a432582d6) (w 0x6f413c40358a12 0x15c22f3c2650a13 0x124418c84af0812 0xecc45685988beb))))) (q (q (q (q (w 0x21ca300c0350e2e 0xecc1f581a704ea 0x16640a684b3115a 0x1c2a1f5c0350c02) (w 0x18060a682070886 0x21bc2218667041d 0x5343008275115a 0xd41f585990966)) (q (w 0xfac296859887d7 0x3044084035806a 0xe843aa84a087d7 0x14b62bc857708aa) (w 0x14b2300c4110acd 0x12cc24581c51072 0x922296c0350b32 0x7fc2c9807b0216))) (q (q (w 0x69c0d484f10296 0x181c2968181026a 0x16640e2825f0bde 0x13c601a86f1006a) (w 0x16640e2882f0a0d 0x113a278c4f1006a 0x1724144832b0c4e 0x80c0ff83db0852)) (q (w 0xebc3ee84031106 0x644278869f0aa6 0xf6e01a8599038a 0x225c3fa880100f5) (w 0xcbc3ba44298966 0x10a4119800900f6 0x5f4213827d0116 0x69c0d5886f0302)))) (q (q (q (w 0x16640e283db029a 0x40411f4035806a 0x8fe02882e68467 0xf6e2a884090a99) (w 0x752214c1d71191 0x76c46444f1837a 0x6a40bf82688a0f 0x274024813a8a5b)) (q (w 0x45c04e45538142 0x87c2e941178142 0x1a0438b82bc8b27 0x172629984ae857b) (w 0xaf62ba82bd0be9 0x14942fac5e1095d 0xcea15ec2bd0e0e 0x11c42da433b80da))) (q (q (w 0x3643a84471895e 0xe8c20d826e8a4b 0x126c330441b895e 0xaf615e85788c3b) (w 0x48a313c8e9089d 0x4f407a4629869e 0x18d6022877281eb 0x156c2b0876d0ab9)) (q (w 0x19361ff87dc8ac3 0x11be2b8846f0a61 0x11bc2fa864d0afd 0x1aaa15ec707057a) (w 0x18042bd446f816e 0xbee31b82fa8af7 0x15ec20784150ad1 0x17d605988908af7)))))) (q (q (q (q (q (w 0xe5219dc3170675 0xaf42bc460189de 0x133e26785868cb7 0x6b2330c14b11f9) (w 0x974290466582ce 0xcc4329467f84ae 0x82a343c0050fe6 0x1fd422383c710b2)) (q (w 0x177e0de85de8417 0x76c346c32f08a1 0x1a7627585488d37 0xa8a05cc2250171) (w 0x6ec2a546ab8562 0x7e606381f88daf 0x14e236fc2290911 0x102c2c142198432))) (q (q (w 0x220c21345399266 0x1bc602c88d88ddf 0xdac22284d1041d 0x1562107c4b106ce) (w 0x89410744d18376 0x83e25880d706f2 0xde61c6808d0ac9 0x1c4e2b488e509f5)) (q (w 0x1b6c436833f1259 0x15e448085588e3f 0x12c433a871f0a7a 0x1a861c686a106f2) (w 0x15e42ac85930a25 0x12c438f820f0e4b 0x83e1bc86a10cea 0x1a8c06b86af0e49)))) (q (q (q (w 0xe5419f834b06ce 0x1a8410782dd0636 0xde439383790962 0xe34271420f872e) (w 0x152c107831b8aca 0x14a4257420f8936 0x83e4a1820e86f3 0x156427e816300c1)) (q (w 0x240429e40618ae6 0xa0c14283948d43 0x1c9627585568e3f 0x155c27d81b30e25) (w 0x10442b2406180c2 0x1c6413544fb8ae6 0xb8c3004713873e 0x1bd2300c70f075a))) (q (q (w 0x135a37ac26b0422 0x1bd42bc44d785ba 0xe342ac82570e26 0x15c237ac231004e) (w 0x1c8a387c565082a 0x194238cc6db0daa 0x1934298465185ba 0x2bc34c47238056)) (q (w 0x4cc1394733800a 0xe341cf88330e87 0x1d143e9474f872e 0xb740e681350856) (w 0x14f2172c2e505c6 0xb94046474588d6 0x2361d784ef072a 0x83c1c6874f0e32))))) (q (q (q (q (w 0x77a172c565072e 0xcfc1a5844d0e66 0x1c7c3918651072a 0x1bd410782e50c02) (w 0xfe439742e58462 0xc1c18581eb09fa 0xe841cf8303060a 0x1bd42b282e508da)) (q (w 0x8c4013842d071a 0x158c231855a83d7 0x24cc29c856885cb 0x159c235853a88c7) (w 0x159e11288a68a73 0x15d20f5c1eb0635 0x14aa37ac5650612 0x250c0f5452b8266))) (q (q (w 0x1c8e3a2857083d7 0x70a397c833073d 0x58c3ed4135826a 0x203c01e81988387) (w 0x128612d84a08e67 0x45408c8167049d 0x1d160a787ba8233 0x1c623a7c1090011)) (q (w 0x197a38cc6db0b22 0x1d3a3a8c15101b6 0x1d4e45486d90082 0x1d443a982530e25) (w 0x10442a5857906f2 0x15942ac87190ae6 0xe5c0f5820f071a 0x70426b4753908e)))) (q (q (q (w 0x15c434585788eab 0x92c0bd842a8d17 0xacc3ae826308f6 0x1d54273853d03b2) (w 0x1a2c1ca82dd05c6 0xebc277854b0ae2 0x7ac10787530af6 0x8b2159c847072e)) (q (w 0x9cc3ad81150db2 0x98425980010392 0x14ec2e8851085bb 0x71408c827c8857) (w 0x152c107826105ba 0x9861cb82b303d6 0x159413087190119 0xe5c107838d0566))) (q (q (w 0x9861af865e811b 0x118c2b4825b07c5 0xb7602c812a8567 0xf8e150814f0791) (w 0x22273c10b0e9d 0x23418d44ef82e6 0x6bc1298820811b 0xb5c2f6431b84d6)) (q (w 0xd1435145d185c6 0xb5c15c45ed867e 0xd2c14842b9872a 0xa4604682b9067e) (w 0x135c1fa81af032d 0x22da0cbc2d705c6 0x11340ee8119104a 0xe5419f834d0696)))))))) (q (q (q (q (q (q (q (w 0x233a08cc1750ba2 0xd2c32c42b98696 0xb5e38f83950e7a 0x45638e811504e5) (w 0x17b41ca865109c5 0x180438f8565071a 0x144a171c20f011a 0x74432680010c86)) (q (w 0xe5419f834b089a 0x1c7c294853d0ca2 0x85c17184e30c02 0x234107838d0ab2) (w 0xb8e2bc853d0aca 0xb8c08ac11509c5 0x15940468397071a 0x15d2171c1eb0a96))) (q (q (w 0x14c40a2872b032e 0x10542a5838d0ba2 0xae408c8000832f 0xe5439e85ed05ae) (w 0x1c7c3008571032e 0x15940468397041e 0xb8c29e81eb0a96 0x2341cb838d022a)) (q (w 0xa440f5854b0aca 0x9ba046c1eb0a96 0x204c28941158636 0x11a42c641198a7a) (w 0x11842a2419788ca 0x161a0cbc1970a86 0x220f5c56f0822 0xf3c3c9420f81b2)))) (q (q (q (w 0x230c26542919132 0xb5e33285308573 0x113a171c1a90a61 0x8c010431b8eae) (w 0xd2e0a281fc8043 0x152a1a6c3ff0d71 0x24340d4439591b2 0x22c43574415834e)) (q (w 0x126024811c88cb 0xdce1b9837709b5 0x75429843778f5a 0x150e10881af0997) (w 0x9aa2c6c0590259 0x150e13687ab0a86 0x1faa198c3410661 0x1b417f45d1845e))) (q (q (w 0x180606c86028bdb 0x180e04e80530275 0x190e1cd80db0f39 0x122424283d50ec9) (w 0x197e03482f08ca3 0xc7211fc403047d 0x30c25e466585aa 0x340ae84ec8d73)) (q (w 0x66c0cc80a50062 0x9b40f3812d0256 0x180c050400d84de 0x2961ff88528143) (w 0xe8a0aec39b07d1 0xac41ec419988e2 0xe14112836b0912 0x106425741e78002))))) (q (q (q (q (w 0x23e047812487d3 0x2252238c919095d 0x1ac49d44ed800e 0x1c6603a80088c07) (w 0x75c462471d925e 0x1f2c180471f8962 0x1f023a9c0230e9f 0x11a3aac1c10fde)) (q (w 0x1e7c10c4757858e 0x1d8e24584ae8433 0x152a3b2c5c70a61 0xb54360407f80fe) (w 0x70441143ef87de 0x1da60de81aa8ecf 0x109a014c0290145 0x126c36c40a3862e))) (q (q (w 0x1dc621088548db3 0x59c12f81bd1041 0x4560b381148ee7 0x146a3bac9290ecd) (w 0x78228dc18b030e 0x53c4974777816e 0x3fc37b81fc8ef3 0x1edc17f46f78252)) (q (w 0x1e3e20984ae8eff 0x64a3c8c17b04f9 0x3140964793875a 0x59c12f88ee8f2b) (w 0x1e7625888af037a 0xfda3cfc4670aed 0x1dba3d0c2c902ee 0x2cc126476f815a)))) (q (q (q (w 0x16d62da8574849b 0x21e07c808701ed 0x1f639d863700f9 0xdaa047c097011d) (w 0x16439040978002 0xa1415d80cc8f47 0x3360ec88cd07b2 0x142a15dc1c1034d)) (q (w 0x5cc15d47b181b6 0x1eee24e88168f6f 0x1404282880b09fd 0x3fc12781890132) (w 0x4b4094805900ba 0x156c31085268133 0x4ec04c879f0aee 0xf5406080d7005e))) (q (q (w 0x1eec40188a30a62 0x26624284530762 0x3fc1cd880f025d 0x72c0c1824f0966) (w 0x744452891f0132 0x23340b680030182 0x1edc0ec82910a62 0x26610287b10402)) (q (w 0x149c27f825d0985 0x1e7c238412f8ab6 0x15ca12ec1cb025e 0x11c62b885771016) (w 0xbc03683170139 0x4bc06b886d0096 0x22c412e84710f3e 0xc0e8848508a6)))))) (q (q (q (q (q (w 0x1eec46b880307aa 0x14c41d888cd02da 0x1edc0ec82911146 0x12c410287b10402) (w 0xb1c407412f8132 0x63c210823f025a 0x1442018397125a 0x304097873d050e)) (q (w 0x1edc29888cd02da 0x76404c88750f62 0x203a097c2050402 0x24b409680590eae) (w 0x304242873d050e 0x24dc31488be847f 0x4bc027823f04bb 0x14c404c824510ea))) (q (q (w 0x8043db81d902da 0x6b204cc2050f62 0x1e8c3d88173040a 0x12120b9c531025f) (w 0xe3449b823f8d7a 0xd2405e42458402 0x48c090848501d6 0xf2212ec1d704ba)) (q (w 0x138c250429186c6 0xd6c24284531072 0xd261d988030792 0xd24085804f04b9) (w 0x8140ec8245019a 0x33610080990f62 0x12740bc861f049d 0x3363d880c1019a)))) (q (q (q (w 0x9163c383310909 0x94c2ba87ab0ab1 0xac04c8173019a 0x1eac2ab40cd82e6) (w 0xadc33241738ad6 0x192c16483b284bb 0x1e7c2b843318fea 0xecc10284af0fea)) (q (w 0x1c5c29a81d91006 0xe6c04c812f019a 0x18e41c94099819a 0x9a2066c4b102f2) (w 0x1662025c0030096 0x5d445d412f8f3a 0x12c4362808c82f3 0x754110872e8693))) (q (q (w 0xe4e0de85e1071b 0x15d21c6c1bd0719 0x6f442786070b3e 0x209c2bb44718ae2) (w 0x19341fc83af0df2 0x7fc2cf85751116 0xe342b881bd0962 0x9e437886448943)) (q (w 0xe3423884a10bce 0xe4c0de80270a96 0x140a1c6c12f0af2 0x21da1c9c303084e) (w 0x11c62a5864500b2 0x16423888d90a41 0x88c39685e70c8a 0x20e2238c1bd025e))))) (q (q (q (q (w 0xcb441c44a18bce 0xe3425082210736 0x74412c422188e2 0xcb6110859884b3) (w 0x226a0cdc80f0335 0x14c21c6c5e31182 0xe1c1144471837e 0x24b422c86d51132)) (q (w 0x14c449d84f4870f 0x128602c806900be 0x12ca18dc4790635 0x1fac35984390442) (w 0xd411182091126 0x2174315888e89c7 0x94c34f825b04b2 0x9e438386b30a46))) (q (q (w 0x88c0de85e703aa 0x83a12cc549006a 0x9e4421864500ea 0x9640de80350446) (w 0xb5417f425989c6 0x9642cc425b8602 0xb5616e864484b3 0x18da271c2230069)) (q (w 0xe24366849f08b2 0xf7418782f51092 0x5f4322818b084e 0x17bc01a84b30bce) (w 0x714271827f03aa 0xcb412c85990aca 0xbd6457859884b3 0x96409780350446)))) (q (q (q (w 0x96604c820c825f 0xa6c19780d906d9 0x1b640be861c8713 0x81e12c820687bb) (w 0x1ef212cc5ed0bed 0x127441f44e3893a 0x13fe28d817889eb 0xd2a05cc3850171)) (q (w 0x2514399434b88d6 0x966001825888d7 0xc6a105c20b0d09 0xef41f9431b88fe) (w 0x1f0401f8849084a 0x7040b581a707fe 0xaf623682bc87e7 0x82a280c1bf0a59))) (q (q (w 0x35c0f3420b8536 0x3f609e80fc83cf 0x1f5a282c1af1205 0x1643a7451b8b52) (w 0x149e098886a8a43 0xa6c00181950f35 0x6563fb87f51002 0xd21b2c43b06c9)) (q (w 0x100c2134035865a 0x1a419285308a5b 0x191413e432580b2 0x22343e44535837a) (w 0x53446587eb0fc6 0x210a2cfc0350446 0x88c1068599037a 0x8340578009006a))))))) (q (q (q (q (q (q (w 0x17b601a822310ba 0x1acc21c820f0411 0x17b4426814b0966 0x1664110859f0446) (w 0x219c449420f806a 0x4bc17482090fd2 0x83c00180350446 0x17c01585310e42)) (q (w 0xbd419684fd025e 0x177a110c0350446 0x1664110820f00d6 0x88c2788598841f) (w 0x4e2107c20f006a 0x22c04483230172 0x179c322818b084e 0x9fc2f7812f05d2))) (q (q (w 0x88c0158531038a 0x13da015c20f006a 0x47407f823b0986 0x435481d1027e) (w 0xd6298802b001e 0x2f439d828909ae 0x12cc40b80010b7a 0x94c305885108b2)) (q (w 0x60c213818902fa 0xb840ed82670316 0x22601589290d52 0x12a097c3530891) (w 0x60c25a404b8076 0x224242836f0316 0xdbc1b4408987aa 0x26441c8245073a)))) (q (q (q (w 0x9dc131875d03ae 0xc0c0448929040e 0x1aa40c58183084e 0x62c0c184251252) (w 0x21241d7812e8113 0x11e40be89290b4a 0x60c21384b3084a 0x1ac24740998316)) (q (w 0x26419e8323089a 0x11e421384b305f2 0x2660c58183084a 0x69c0a589290fd1) (w 0x111438c818302fa 0xebc18d820503b6 0x24a404c84b10932 0x1f040d3814b084a))) (q (q (w 0x60c0c5808902fa 0x4be31b84268133 0x1142107c73b00f5 0x11641074221840a) (w 0xda2107c14b090a 0xd7c43442218442 0x1a8a110c4b10442 0x121411084b3086e)) (q (w 0x4bc10783f3075e 0x26424284590b96 0x69c0a587011252 0x224213817d0f82) (w 0x2204cc1830316 0x76424d871f1182 0x69c0a580990d02 0x226044818302fa))))) (q (q (q (q (w 0x203204cc13f0fa9 0x1d7c1d6828902d6 0x6a2097c4590962 0x5dc107c63b118e) (w 0xeb419783e30012 0x143a110c4b109a6 0x1064298839b0c9a 0x8ee258884a8447)) (q (w 0x13fc3c98647104d 0x8ec25888ad02d6 0xe6c111823b875a 0x882111c4190a62) (w 0x22141fa412f825e 0x5ac1f981c1084e 0x4bc287822187fe 0x14c41cd84b10446))) (q (q (w 0x4be1cd84fb0832 0x1ada111c16b0f25 0x9fe40683fd07de 0x4be1cd812f0ac9) (w 0x12c4170c3ff0d81 0x1b2a174c2870736 0x5c050803d101e 0x4298802b001e)) (q (w 0x18ec066823b03be 0xd8c1658187000e 0xba43568697063a 0x1dec2dd8285025e) (w 0xa1c1cd84b10d82 0xda43b58530802f 0x33415181a90246 0x64c001863b0c72)))) (q (q (q (w 0x6340c3818b0302 0xcac224834f0692 0x5c143839b0d82 0x5e25887b9050a) (w 0x8ee28980c70a79 0x1dec09788470d15 0x1c2a174c0170962 0x534004886f0382)) (q (w 0xf8c258877b0d36 0x21a17ac2e90002 0x21e3e4807b0456 0xbcc2ac867f0e25) (w 0x3dc01681311072 0x2bc043882901f2 0xf8c17a87e5000e 0x1ee4142839b0002))) (q (q (w 0xd3c3bd85bb03a2 0x211c258832b0892 0xde2043c2e9002e 0x12c417ac77b025e) (w 0x49217cc017108e 0x43e089810f006e 0xc6e29880690729 0xc6c00788810a45)) (q (w 0x174218ec39b0a62 0x1552148c14d0522 0x152a10fc50d043e 0xcb600785130b26) (w 0x15e419682910a61 0x12c43bd808705f2 0x211c17a408785d2 0x21c0158017802e)))))) (q (q (q (q (q (w 0x1641ca40878962 0xba621289408523 0x16ec04381d9002d 0x22ac10e40178962) (w 0x11e41b440878b8a 0x10fc242421d8892 0x8a417ac21d06a6 0x12c41e187f10ee6)) (q (w 0xbe60ee81d901ba 0x12e07f804b128d 0x1ea404d830309d1 0x3fc126804b039e) (w 0x4ec298816d049e 0x94c39581728097 0x14c42ba88390096 0x97c07d875a8097))) (q (q (w 0xefc23d82b90096 0x1b7a025c4b1079e 0x112402587310ee6 0x14417c835706ba) (w 0xbc2e282891156 0xe6c25880870dfe 0x3d2025c1d9002e 0x38c3018087805a)) (q (w 0x1d2c2e283631156 0xe1437f80010786 0x38c01680fc8137 0x445788ab0c06) (w 0x112404d847b0012 0x12c1c286ff03ba 0x1b3c043402d8962 0x17143b988ab0c06)))) (q (q (q (w 0x1bfc1c2802d06be 0x12c00080170962 0x20a430d868e805b 0x180c3b986cf027a) (w 0x5c25888ab0572 0xb402585c50002 0x44410882f4805b 0xe6c25881fd03ea)) (q (w 0x98c091404b83a2 0x204c025408780a6 0x50c1e181d9018e 0x144c0ec853d0792) (w 0x14c415083c9003e 0xb601683e30002 0x1a40f981150a61 0x156409581290942))) (q (q (w 0x112c23d85e90aca 0xd741e184d901fe 0x12bc1cd84b108a2 0x1e4a025c12f108e) (w 0x26e258863902de 0x11ec04d82090095 0xd741e184d908be 0xb4228844b06be)) (q (w 0xb600b839b0962 0x6fc0c3832105cd 0x1fc40b480370dca 0x12e48d859b0226) (w 0x26e27b84eb09f1 0x1522071c6bb0ac9 0x38c04d40f58e4a 0x6a40d781bf0a06))))) (q (q (q (q (w 0x38e161803f0bbe 0x15d427e84d10a95 0xb9c0c5827901f7 0x11c0d1806b0642) (w 0xc02887f101c6 0x1ea42b240518792 0x3f611d812c81c7 0xf8c33c80510011)) (q (w 0x11ec104804b025e 0x1bfc144835f0896 0xf241e183cf002e 0x12c4228832f06ba) (w 0x12e1cd8349005a 0x14c4028c1190ac9 0x11ec104804b0002 0xd741e1835f0896))) (q (q (w 0x209c1cd84b108a2 0x48c262404b8962 0x5c401c85f10316 0x4fa088c6970c72) (w 0x48c092803b013a 0x249c41c8712822b 0x4540e7c31b05e6 0xe6c0c3818d1082)) (q (w 0x14c400780010692 0x73a08ac5bd0056 0x16f4298800f0736 0x6bc3d4869c839f) (w 0x48c07f8041031e 0x3c1a4839b022a 0x4560e7804f0a62 0x109c39d806109ed)))) (q (q (q (w 0x9b40da81b30aea 0x45412981830316 0x4440078353090a 0x2400b80bd113e) (w 0x219c298815103fe 0xac1e4814d0002 0xd741e1832f03be 0xd24016804b03a2)) (q (w 0x832088c4b10736 0xf141e4847b06c6 0xd5c1df8488822b 0x93610e83c283eb) (w 0x45410281ff03ea 0x5c22f84b10892 0x12c408884490096 0x936258824c822b))) (q (q (w 0xbce32282650521 0x1ec0d28085031d 0x9c11c854a810b 0x48c119854a831f) (w 0x2140d4816102fe 0x2161cd80270692 0x6340d481230521 0xbcc13e80850302)) (q (w 0x54c1a48229037a 0x152c2e98558810b 0x844042874b02a7 0x2161ab83bf03ea) (w 0x63c2a582570ab1 0x22c0b0817d0f22 0x1540df82e7034e 0xd2442787c900f6)))))))))) (w 0x2ac39b059e 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14966702233),(6,495431696360267790),(7,122607827943471),(11,133605831205077),(16,109413756493959),(19,1523835),(20,62871559003799853403832455),(21,1581239),(22,1094501718212468923),(26,21011572869200756787402603565050541428309790507068),(30,1080969473349263407),(36,66496823744058005491163275),(37,1094501718212468914),(40,113261912719407),(42,40380047007997295962844212086499754034),(48,8634004073582088904751),(62,1085484072456011919),(63,12483526678),(66,22747329085961761437246266402615886607805225943090),(67,8117409651884519751825),(68,9187573055920643965111),(70,16309264590),(71,66498631664601462463430801),(73,1035927980054863896),(75,972886382841372822),(76,66498004335678723170926736),(77,864793392700588048),(80,62871226962402128585408648),(81,1085497266461343889),(82,1121528814138876080),(83,302091826185366836569732104232),(84,65289742567301356060270606),(92,9187433412444143427720),(93,131955221037200),(100,6752003762674056159246),(102,1058470172212813963),(105,1040432681274515591),(113,13824811034),(115,927843781712404495),(118,8670969627573507727499),(122,927847088837476400),(125,131954281758864),(126,12215058446),(128,10469466139),(131,130307094700186),(135,66497856892333821424468114),(136,1094501718212468947),(138,1094501718212468919),(139,62871116281940435107168392),(140,100065759322159),(141,1053968764830138415),(151,16309280879),(154,869298093920854161),(160,27112407080),(169,12886425656),(174,127008090218646),(185,8855365002462174347311),(188,1062978719843836079),(201,8670987650768647307402),(202,69823805010981830958432430),(203,136355683680375),(204,36876702119279263941664815),(205,7600707137191037755430),(208,4787230567801684267853193982386351),(219,136902150922385),(221,62126769528849),(225,68611041764138978644549679),(227,66528171491357),(231,614088989874081699178829021234),(234,1040432681274704047),(241,9150675063626660593871),(242,100067236438159),(243,9187559539074045165721),(245,1117021364273741935),(252,517946396499173401),(259,1121499123901980838),(261,601711403165244848336144744598),(263,9224430507023767257227),(268,1116998272919207993),(270,619045284241128230910615404694),(271,9150422813657874776121),(272,1126032413766041775),(273,73450914551757489147601034),(285,12215058455),(287,136905573728348),(290,1121529362283692178),(294,616567590331074663801366823062),(298,1053955570690605103),(300,8191291231262276436107),(301,999912930488664206),(302,1080992017700995275),(304,8966122038550773293222),(308,53198639705774138227523718),(312,15704440942),(313,132504104468637),(315,126457193283751),(317,1117024662808887388),(319,9224457533572756652237),(320,4427619444241717592088),(328,12483526799),(329,62265435576232444919406618),(330,1117025762320244814),(332,9187523499831867146419),(339,1089997567486255182),(343,1094503917571219657),(345,72544183180912846577451050),(346,136905439715529),(348,1004405532986228875),(349,132502896591014),(350,15436857465),(362,12685008922),(363,102815478431790),(366,1171482),(368,9224457533572756652236),(369,96768432914478),(370,1117019164310954048),(372,8707908151165968318556),(374,1117005967487271004),(377,106115557179567),(381,8892330559207405863110),(382,16108011631),(392,579423041480217957366827696266),(393,1121528812595175628),(396,136355684073591),(398,552177479324183725944586797148),(399,106115221397657),(400,131955422773392),(401,117112015798416),(402,129204428070927),(403,7785075503138874343474),(406,8228085627020666413103),(408,8929264576999940276363),(413,8892389111500119351435),(419,134156727574675),(420,16309280989),(421,463901001544753174),(422,1126032413766058186),(434,9039999095636601012422),(441,224306345377817),(442,8120819785),(443,3283862751129385508870),(445,137454725710001),(449,14564294809),(451,75264598474125005643235473),(452,8966158073396448387219),(454,619039842008679422451862700187),(457,1062962773569437777),(458,12483526670),(459,1810588),(460,999911280751091847),(474,136904768495769),(488,67103352477491706500145166),(493,1080990366889271354),(494,133603213631642),(500,67078128787503),(501,10134085679),(502,9261323982526869790862),(503,9224435015574619824334),(509,9003105606939492958390),(514,1080992568865407094),(522,1035927981665935530),(525,4501537040869473394744),(526,1035913683047768114),(527,9187564043226112524439),(529,8892375600151817486536),(532,102816686727315),(533,927841588997636110),(544,1117019163908300858),(555,1094496769738727571),(561,131957100494959),(562,9187568552323835429075),(565,8855365002466603425834),(567,116010826260627),(568,11879456814),(571,66528171450393),(584,16241868923),(585,1053968764628787306),(594,213858971246598),(595,8670969627573977489550),(603,62129588371516),(604,26038665256),(605,222652312666118),(606,224851335921670),(607,27447951400),(608,126456051982451),(611,27179851848),(612,3350823),(613,1040432681274703918),(615,9150638969951005622375),(618,213310893555784),(620,122608097312922),(621,224306009833544),(622,1094493469995614355),(624,1121528812595183792),(625,1058449279075868826),(627,102814874558598),(629,4362559536),(630,96768768565387),(631,842269349062525062),(633,128656685785135),(634,1058470170803527855),(637,15705161839),(639,129207784399023),(640,6457081085311338004614),(641,131955220938833),(642,96218407903247),(643,133603012305043),(644,106115490054319),(645,842273747645841542),(653,116562125267079),(656,8634076139426088566799),(658,102816619479187),(659,51687371755295009129201800),(660,16644489335),(661,106114617417881),(662,132505111470256),(663,508950743660183622),(665,131956831797359),(666,106114617442446),(667,1080959577744744497),(668,1035941176207663182),(672,12214788211),(673,1040432126820360252),(681,515041091275998237371667669128),(688,1089999768120721472),(691,136901480038553),(694,1053968769125048378),(701,128658297176175),(703,15705358447),(706,13824811030),(708,9664602193),(710,1171478),(711,932341339932188810),(712,14832836817),(714,132504104665245),(715,1121528813870244045),(718,1080990364070625361),(720,824256598410534972),(721,118761216139399),(722,119311240405195),(723,8191331766408306016398),(724,116562259992721),(725,71334740879533037279838348),(726,1058448728514674830),(727,1053955570422145071),(728,828762948495417479),(729,1712216),(730,131945757868079),(731,128655343665262),(732,7584022545),(734,15704998011),(735,131957100691567),(736,136354878374007),(737,4058765613815044628494),(739,9664061462),(740,1080990366084055158),(742,127555093766251),(743,9224435015571264102539),(745,4362559544),(746,1044962122311065775),(747,136904768422041),(748,12953518240),(749,127007553347786),(750,1040432131049119914),(751,106114617294987),(752,15436030071),(753,1040432131183337622),(754,136905573728409),(756,1126006022265569458),(757,1004406083547447435),(759,1085473625686343855),(761,999913480378720398),(762,1126033512673271955),(764,1044962120432017583),(765,1040432130981970062),(766,7919788142),(767,1053928081825734717),(768,999917878827737235),(769,102816082436235),(770,122060086124691),(771,1117025214578606256),(772,66524816048183),(774,869298093987930257),(775,132505715417264),(776,72543740508641409404895374),(777,8892371093803075444872),(778,137454725710013),(779,131955691233424),(780,8523395675534191108231),(782,1094477526070542490),(783,1269782),(785,126456051392551),(786,999912930018443345),(787,9150679559528766914738),(790,12684107832),(791,11878801468),(792,69823804902845401987997718),(793,11878801464),(794,999913480378474635),(795,132505379938511),(796,1126029114626760843),(797,1126029114626662539),(798,463901001410535438),(799,66524816007216),(800,517946396499173414),(801,118761148833927),(802,12685009038),(804,999917878425231510),(805,127007486197902),(807,138003206168711),(808,9187564034978970435768),(809,115462613680263),(810,121510196502728),(811,1121529363693240532),(812,9187577558973267247304),(813,16644882654),(814,7121163874714264961163),(815,495439944778039343),(816,113811735830663),(817,1126006022265454746),(819,12282159242),(820,1094498968359362743),(821,67078330409070),(822,127007620407462),(823,62127709175822),(824,1121528813870252208),(825,869298094524833945),(826,16175136976),(827,96218744242310),(829,1085495068109471920),(830,5301813265),(832,16309272763),(833,62871522110311706454532236),(834,127007687565462),(835,133054799724679),(836,999913480378343563),(838,1126033512673460371),(839,9224489063168194805970),(840,5301780497),(841,837770698042949747),(842,10134618159),(843,133606435250378),(844,69521204567150204940370054),(845,1126033512673501331),(847,16309379294),(848,100063678832699),(849,8486502191785020342472),(850,999913480378728583),(851,8191286724913869807751),(853,1049465170840576134),(855,1121530463808970968),(856,3691200537),(858,9224489063167255265458),(860,1841985993033465862),(862,1777756),(863,1712284),(864,9224435015574619799756),(865,127008090243279),(866,2048207),(867,66524816048153),(868,1121528813870317752),(869,55313890766023093968560142),(872,8892384612848361922736),(873,8634076139976448901318),(874,9187573055923462799573),(875,102262165217297),(877,136905372786896),(878,9187564043217320550460),(879,9187523502581048852632),(880,67077927714871),(881,67078129066063),(882,792729753094414482),(883,1040453574210486479),(884,8117436688325892325524),(885,12415672368),(886,64878904459323),(887,1085481871218172070),(889,67077927714919),(890,16107814993),(891,75564800543924043406163990),(893,1089993170111594694),(894,132506655146185),(895,136904701657289),(897,1085495067505336465),(898,1126003273486385299),(899,1818747),(900,1040445325389774995),(901,1117024664487215270),(902,7584022607),(903,15436726383),(904,1040453574210011271),(905,549505681167228988),(906,10268893322),(907,15772401851),(909,16174817440),(910,7637740269920173834383),(913,15436529783),(915,12953297041),(916,137454725906634),(919,16644243548),(920,1044962122311057582),(921,72543150100206419492331562),(922,106113409409071),(923,127007485771918),(924,9224457533572756660429),(925,132505379938449),(926,16711885004),(927,1777744),(928,819746951604134034),(929,132504104444057),(930,1040428282691068039),(931,9187568552323835470040),(932,1121529364297220297),(934,9224462011331243327658),(935,8634076139426088599690),(936,1094501715594895495),(937,70730351734161475378430087),(938,132506721837198),(940,1237018),(944,127558852821199),(945,16845291630),(946,11678122006),(947,1126032410611769519),(948,106114617491598),(950,7718396007),(951,1126003273486229651),(952,72846377854976078946623658),(953,137451907014831),(954,9224493565668645888175),(955,133055068422323),(956,1040445325121503367),(958,8670969628123868012742),(959,67103057766500569101770919),(960,1094477525197996179),(961,7718420583),(962,1044962121035997319),(963,133055471313042),(964,127007485812883),(965,9187577545775973195927),(966,9150666051479267909830),(967,67078129016879),(969,73450914551757489147560074),(970,1677836295),(971,136355549880537),(972,74962367014719950362837190),(973,999917877820973194),(975,16241320039),(976,9224430507025914781835),(978,113809520967815),(979,788223402808188988),(980,5301985306),(981,62126769537071),(982,224854087524358),(983,8120705077),(985,35738087759897),(986,1819489987075645487),(988,1126033512673779925),(991,1094503917571219669),(992,132502896590990),(993,8191286724913870004363),(994,8486322025257252274310),(995,896312544523829383),(996,11745411214),(997,70730351734181270345859210),(1000,8117414157133615882380),(1002,990879889489084564),(1003,114363102011527),(1004,752161614132011022),(1006,1117025214578606255),(1009,98416425255046),(1010,75566829861463123251609746),(1013,1040432681274695830),(1014,752166012648308758),(1017,117111881121927),(1018,127008761307302),(1019,8523413689381267292294),(1022,127558852665510),(1023,4868362679073686027381537489682572),(1024,127008760782983),(1027,1121528813870399654),(1031,113259361722383),(1032,5301985302),(1036,10470252679),(1039,6936818044912077586578),(1041,1126003273486434479),(1045,1126002722925133966),(1046,1004408832326566042),(1049,16644243545),(1050,73450730043775005798588550),(1051,8670987641421523443850),(1052,1278045),(1053,1278040),(1054,6936818044912077586583),(1058,828762948562706598),(1059,1917051),(1060,1062978720112394410),(1063,15906234534),(1065,1121528814205984944),(1067,16107815004),(1068,131957033476281),(1071,136355549880529),(1075,134704335896755),(1079,96768768655499),(1086,132506923163790),(1087,7919771755),(1089,130303940485286),(1090,114912791191690),(1097,75264635363083714307678358),(1100,1121530463808970936),(1101,85772310077578),(1102,129204428857510),(1103,128103306305670),(1108,1094478076094898346),(1109,122608097140875),(1110,9150666051479267631279),(1112,16443654355),(1114,1841985993033531402),(1115,8228090117976245878932),(1118,792729753094332555),(1120,1126002723126632587),(1123,1126029114626941098),(1125,1040432681274720431),(1126,136905439903928),(1129,1826894),(1130,8486430115490425069607),(1131,128658296397871),(1133,9187564043226314096814),(1134,8486322025807343665286),(1137,495422350444281873),(1139,1085495067438227601),(1140,16645005529),(1141,35738154885145),(1146,224854490456104),(1147,27381178440),(1148,999913480378695695),(1149,932341891634380939),(1151,1121528813869990059),(1156,43434400489489),(1160,62126769528879),(1161,12415672379),(1162,495439392874512422),(1164,1982587),(1165,12483518599),(1166,8855364939789139140655),(1169,4390680909651254837295),(1171,927827290380312637),(1172,136905372786877),(1173,1278032),(1174,136905372631185),(1175,932341341542989959),(1176,16107036779),(1178,126457662529583),(1181,102816082436238),(1184,131955220938844),(1186,131955220668463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5403482930ad1 0x63e1cd854b0202 0x45c181865f02e5 0x48c09f82530306) (w 0x63c02b811d0dd2 0x42988081005e 0x4bc1a4839b00aa 0xbc050873280ab)) (q (w 0x4298808104f2 0x9740b0817b02fa 0x15434b87930446 0x2141e283cf08f6) (w 0x1bfc144824d0516 0x17d405580af0d1e 0x4543f28005000e 0x12c0e881110892))) (q (q (w 0x4bc1cd84b1005a 0xe6c215402d802e 0x12e0b58414805f 0x12c258817b118d) (w 0x19bc0174055805a 0x15e0348564805f 0x41cd8575005e 0x12c439482c30a62)) (q (w 0x5bc0c9402f80aa 0x1a0c2354055819a 0xfbc360813b0506 0x5fc0c081130246) (w 0x5840bd817d02e2 0x2f401585310692 0x12c434d80550002 0x1561cd8017005e)))) (q (q (q (w 0x62c091883910ad 0xfdc1f886390072 0x405e80550326 0x1a6c00b83490736) (w 0x64a017c02f0962 0x12c4017816b041e 0x774228402f8736 0x9fc1704039865e)) (q (w 0xbe1cd84b1005e 0x156034891d01cd 0x3a042c2610cd1 0x7400440a18b6a) (w 0x284298886f0356 0x1124347847d06d2 0x844258869b002e 0x2641ca40cd841a))) (q (q (w 0x24089805900de 0xac1a4886f0356 0x26405085308133 0x1a6c00b8225017a) (w 0x21410682110962 0x28616085aa8133 0x5fc00980e78642 0x220c167800900de)) (q (w 0x443781ab034e 0xd7404c822f07ae 0xd241cd80cd06a6 0xac017802d002e) (w 0x26610684b10d36 0x8bc30388830001 0x4460918394819b 0x44c02c817d02fe))))) (q (q (q (q (w 0x45643781ab034e 0x4fc40787d50729 0x45e01583490736 0xe543ea862d021d) (w 0x3c496813f101e 0x89405e81150a62 0xd241cd8099019a 0x12c434d802d002e)) (q (w 0x83410880850056 0x33609283948133 0x456298826f001d 0x6fc02c813f0199) (w 0xd2405e8115035a 0x60c0c281af0056 0xec08940cd82f6 0x4840748122822b))) (q (q (w 0x6b402c8115072a 0x60c0bd80cd0002 0x8341088099030a 0x12c434d80170692) (w 0x16142984099810a 0x44c0208115035a 0x44c3ea40cd8246 0x13e029804f027e)) (q (w 0xd43f1858d0aa5 0x5f41ec81a7056e 0x33412980890306 0xb41a4839b009e) (w 0x214015802f108e 0x227c34d80bd0182 0xd6422882010912 0x12c400b835f0d1e)))) (q (q (q (w 0x1fc04c80db01ae 0xd604280990182 0x12c4102835f08a1 0x2261378558810b) (w 0x240b481a9035e 0x84418e802b0296 0x211c225820908a6 0xd404284b10d36)) (q (w 0xbc1ca80591072 0x52c28082ec8133 0xd4c4338485039e 0xac09d88390736) (w 0x7fc0e8839500b2 0x5c62758558819b 0x19dc0d4854b035e 0x1520c7c02b0296))) (q (q (w 0x14c4007880f125a 0x264066868f031e 0x5c1cd839500b2 0xd4258869b005e) (w 0xafc21f86988133 0x2e42b383850bae 0x5c1cd845f044a 0x40a58085005a)) (q (w 0x5a445e40b9806a 0x3dc07c813d0122 0x112400481ff06a6 0x40a580b90896) (w 0xac00b80bf0132 0xd404284b10d36 0x178443f85748123 0x2663e085790ae6)))))) (q (q (q (q (q (w 0x9ac05cc4730945 0x173418582570746 0x15e42a584fd0ab2 0xfe405c40bf8aca) (w 0x95c3ee83a304d6 0x13f42ac83d70616 0x2fc2b285790a96 0x5a404c806b0ae6)) (q (w 0x112c00481ff0bca 0xbc423802d0736 0x52c01584b10d36 0xda204cc0350002) (w 0xe142eb843f0d56 0x26422f82250ace 0x5c1cd80010296 0x21601a8085005a))) (q (q (w 0x4943ea81150c89 0x48c0b481128133 0x2205cc6450352 0x6fc05c40bf80d6) (w 0x26409f80bf009e 0x266015804f0296 0x94c066c7ab0ae9 0x246c08b892d0246)) (q (w 0x2642988157001e 0xac0168349009e 0x21405e8091006a 0x3de258869b002e) (w 0x60c0c586070199 0x3c48d812304a6 0x13c04c853102ae 0x21405e80f70056)))) (q (q (q (w 0xb400b83490122 0x13e01a84b10d36 0x58429889150ac9 0x98c00488a90296) (w 0x55a042c1431156 0x21408688191182 0xd402781d907ba 0x4bc1cd84b10d36)) (q (w 0x8440444035805a 0x1cf41b4843f090a 0xf5c1a982c0809f 0xb9c144804f0d1e) (w 0x6140c3824b0642 0x59c49d8767035e 0xe6c25887731046 0x39a042c6450692))) (q (q (w 0x2260c28187037e 0xc0c19085271255 0x10540c0817f0142 0x24aa048c6df0112) (w 0xc0c19080910e4e 0x10540c0817f0142 0xd241cd87550112 0x2f405c80ba8113)) (q (w 0x10540bf809d0692 0xd4c04483d9056e 0x117c00284b10fca 0xb3c00f808507f6) (w 0x554011839b0006 0x5400d8017005e 0x246016803502b2 0xe8c19c83910501))))) (q (q (q (q (w 0x26606f85030742 0x10540bf809d0122 0xf6415b82a508da 0x12c43f283530112) (w 0x2141fd845f000a 0xe6c00182cf003e 0x56400a801b0046 0xb4017803502aa)) (q (w 0xe6c04c4091802e 0xd41fd845f08da 0x2ea04cc2a5002e 0x6fc04c80bd0246) (w 0xd241ec8091030a 0x1f941a980891236 0xfec22f80050962 0xe6c00182cf010a))) (q (q (w 0xbc00f80150046 0x56400d8645002e 0x246016803502aa 0xd2405e80b91255) (w 0xc0c3e0817f000a 0x117c04881c109c2 0xc167808507f6 0x5400d80230736)) (q (w 0xbc0aa8159003e 0x27600b8035005a 0x15c41dd82a90501 0xe8439183a30672) (w 0x27406f80b98796 0x194427082d10606 0x22423d80910382 0x1f9422f835308da)))) (q (q (q (w 0x8c167808507f6 0x1400f80150036 0x50c0aa81590006 0x5c097839b0962) (w 0x5601a802f005a 0x21fa011c46d0171 0x2162b985750e46 0x226016809907b1)) (q (w 0x15d428b809310fd 0x1c54197821c8123 0x6fc035806f11ba 0x24400080890f92) (w 0xbc01683d90562 0xfec22f84b1002a 0x174a035c017006a 0x14f42a5855903de))) (q (q (w 0x1f242984089825a 0x24e02c880f0123 0x165416880890045 0xa241d088390126) (w 0xe6c03583d5125a 0x11ec00a802d025e 0x5c01a83fb08be 0x1ae04980fc8047)) (q (w 0x8c06f8085125a 0x54017802d0736 0x5c01a83fb08be 0x2162fa81148047) (w 0x117c108822702a5 0x22600b803507f6 0xe5402c80550121 0x24c1ca40558ab2))))))) (q (q (q (q (q (q (w 0x541cd8055125a 0x5c01a83fb08be 0x69c0be827880ab 0x24e0008227037a) (w 0x1da402bc0570a61 0xe6c02a839500b2 0xe6c0354055802a 0x117c04980550e4e)) (q (w 0x5400b803507f6 0x14003807a80d7 0x4fc3ea80bd0133 0x48c0558450813b) (w 0x69c05f817d065e 0xd240df805300de 0x8a037c4b1010a 0x70404485d70a06))) (q (q (w 0x27401a83fb08be 0x1f24258808500de 0x5c02a806b002a 0x140a044c39b0692) (w 0x175c01183030dde 0x5fc090812301d2 0x27404481a702fa 0x12c43e4808500de)) (q (w 0x117c00a83490736 0x15400b803507f6 0x2ac346406f80d6 0xe4c0114085817a) (w 0xd4c0c1818b0dbe 0x1f542fa87e5021e 0x117c1a4839b027e 0x1ac02a803507f6)))) (q (q (q (w 0x5c0378001010a 0xc242b240898962 0xd4c36f85750046 0x1ac1cd85f50fca) (w 0x117c496806f0002 0x12c401a801707f6 0x1cfc36f409d8112 0x15d40b983090046)) (q (w 0x14c04e812304a6 0x14c40428089125a 0x154035806f0002 0xe6c25883fb08be) (w 0x8e01a80170692 0x15609f80870275 0x14e428880c70ded 0xe84184853b11aa))) (q (q (w 0x20e409c892d0aea 0x5fc11685310246 0x198c12f882d02ce 0xb41a4839b00aa) (w 0x5c0428023006a 0xa414440558962 0xc0c21382e70a06 0x5b400482cf0742)) (q (w 0x20e440f817b02fe 0x27c02c842a8053 0x109c2ba85030612 0x60c0c483a10606) (w 0x15445b88390052 0xbc1a4839b020e 0x2140118039006a 0xb5a014c4b1002e))))) (q (q (q (q (w 0x15a01cc059101e 0x4ac02c80391276 0x3fc01180150736 0x1ac428840298052) (w 0x13c1eb40398a76 0xc8417383830142 0x64009801d0496 0x60c0df81c100f6)) (q (w 0x6b40d781bd030a 0xae40b382cf082a 0x8c0148001109e 0xd241cd84b1002a) (w 0xd4017802d002e 0x563d480388027 0x6fc2b2867d09f9 0x93c07f839b1046))) (q (q (w 0xb6c16540178962 0x760c680371092 0x4298839b0029 0x76412780ff002e) (w 0x20cc1d140178962 0x8e42984270606 0x211c1cd81190565 0xebc00085310046)) (q (w 0x5bc0b3818102f6 0x7641d2801702c2 0x8fc13d40178026 0x8e41c839b0452) (w 0x6c00486031281 0x8c0008645034e 0x9040ec81dd0736 0x98c21e88390306)))) (q (q (q (w 0x6e009801704be 0x10943b880010e5d 0xebc00d8853084e 0x20e40c581830482) (w 0x6e009801704c6 0xf62011c60704f5 0xdf41c085a5084e 0x8a401184850906)) (q (w 0xeb430a804b0002 0x60c0c588390036 0x76400b825f04c6 0x4c1cd84b1087a) (w 0x140c1778172802f 0x12c3418531101e 0x11f41c282090276 0x1134151845f06d2))) (q (q (w 0xcbc2138283050e 0x2444282cb1136 0x185440c82c30086 0x97c13181830316) (w 0xeb4125801d04a6 0x4bc1cd84b102de 0x6e009801709b2 0x1cca00ec7a902e5)) (q (w 0x5840bf817b04d2 0x94c2f5824b0102 0x4298813b003a 0x3fc097839b0962) (w 0x7600b84d91032 0x740b382d50495 0x5c26c80ff0962 0x5ec33d86de803b)))))) (q (q (q (q (q (w 0x1dd412583230002 0x24a41e786db070e 0x1d641b440238962 0xb9a014c4850876) (w 0xa41b7873d0b66 0x6040bf80010452 0xb3c12582a102ce 0x74455826309ce)) (q (w 0x3fc1cd84b10046 0xebc1a4801709b2 0x113200ec0130036 0x8e258847d06a6) (w 0xcac1e987270ffd 0xd1c2268481021a 0xb3c1d784d90692 0x5fc0c0839b0bd6))) (q (q (w 0x17a4011825f0496 0x1dbc3a040298962 0xb62588369078e 0xa2427386bf05cd) (w 0x11ec01682970542 0x8c014843b08b2 0x6040bf817b10a6 0x42f5824b059e)) (q (w 0x743b985e904be 0x5c26c839b0962 0x4c00d83af0692 0x11344748368803b) (w 0x226c0d3832f0782 0x92c1318183021a 0x4c25881671182 0x54298402989b2)))) (q (q (q (w 0xe6c00e80290002 0xebc00b84d901fe 0x15aa00ac0130036 0x1b1c25b856f0dba) (w 0x1ea42b48511124e 0xe340008531001e 0x543a884e71072 0x136407f839b0962)) (q (w 0x4c00d83af002e 0xda4060807e801f 0x1d141e08009065e 0x8c09c87690bbe) (w 0x142413e8059045a 0x3c01582f3072a 0x5600983af037a 0x24c11383bd0911))) (q (q (w 0x4dc1744017870a 0x6f428485d90316 0x39426e401b9072 0xa4429a85df0012) (w 0xef41e0814f0036 0x4c1d7800f0736 0x7614881aa8037 0x12c41a9837f0d69)) (q (w 0x3c00d801c8047 0x5400b8023037a 0x144a00ac013075e 0x159429e84fd1212) (w 0x5413281350a56 0x12a00ac02b0736 0x6f400a8017875a 0x14200ac02b0026))))) (q (q (q (q (w 0x400dc5310056 0x561cd8015003b 0x1da41e086bd06d1 0x6f400b83af0522) (w 0x77c0578013088e 0x20e400a802b001e 0x6a00ec39b003a 0x4cc13a817f0352)) (q (w 0x47c09186e90132 0x2ac00e82650e4e 0xe6c00a81df0166 0x56015800f0692) (w 0x156404d86d70ae9 0x6e0d781c1037e 0x15d442986090af1 0x156427e81bb04ae))) (q (q (w 0x2200ec53d0a96 0x14c3e8812109da 0x109c37a40298262 0x20e400d83a10606) (w 0xebc00e87450052 0xa41ca401d8036 0x6c00e884f029e 0x41d7839b0692)) (q (w 0x14a42db402980b2 0x3a40758489005b 0x1b941ca81230242 0xef402c80290132) (w 0x6040c6884f0352 0x6c1d78349003a 0x4c00780150002 0x1f5200ec39b025e)))) (q (q (q (w 0x34407280e10dca 0x175c240843b06d2 0x40098349070a 0x69c1de83c1005a) (w 0x6c00e817d04ce 0x3c009812f075e 0x15d200ec001002a 0x17c04d40298cde)) (q (w 0xdec16180f50052 0x5c11081af037e 0xe6c2588001003a 0x5e00a800f0026) (w 0x144400ec25711d5 0xa629d85490aae 0x1564289801d0a79 0x3c00b80150a96))) (q (q (w 0xc9423884fc802f 0xebc095867d00d2 0x12ea016c39b0aca 0x6bc0a083250f2a) (w 0x1ecc2e984eb02be 0x15640168103020a 0xebc28985650a96 0x9c257402d8736)) (q (w 0x6c4898844805f 0xdf436a4035829a 0x24440308575125a 0x15e42ac80350a62) (w 0xd61d6854b0736 0x14c201bc01b03a9 0x11b41178037065a 0x442016c02d006a)))))))) (q (q (q (q (q (q (q (w 0x5f4150836901de 0x21bc0d3800902fe 0x76c02c81150036 0x178c3f587c9088e) (w 0x35c0008349029a 0x8c14286988037 0x76c226856708be 0x35c1cd84b1065e)) (q (w 0x5400b802d0036 0x1682011c013001e 0xbc42b2403581ae 0x111c1b4828b0a06) (w 0x173c2008383006a 0x1640118009017e 0x4bc0d381a90296 0x12c41cd822101ae))) (q (q (w 0x400d83af02d6 0x4c00a8017005a 0x224a011c62f001e 0x42b38225087a) (w 0x95c011403581ae 0xde172802e8047 0xdc0118441005d 0xebc1108035025e)) (q (w 0x12c41cd80010036 0x5c0078015005a 0x1a42b5400f8026 0x56087811e8027) (w 0x6b200bc49b0d89 0x33c3f181770e3a 0x6e3f588cb029a 0x8e1a285910845)))) (q (q (q (w 0xe7c1d1830711ed 0x141c23e844e805b 0x189c258845703b6 0xcbc1c483af08a2) (w 0xd6007845703b6 0x8e1e780230e8d 0xde2a884070a9d 0x20d201cc1010a95)) (q (w 0x1d22027c005001e 0x3c2594051885a 0x19c202ac49b00a7 0xd9a02bc85305be) (w 0x186007832b06fe 0x2462035c00f0d3d 0xabc144406f801e 0xf3c3c2407b8f7e))) (q (q (w 0x1c4410586868103 0x544001839b0cce 0x4741ca40818102 0x1e1c340891b017a) (w 0x195402c813f05b6 0x1a9439e83850702 0x194c3f987a50fae 0x141cd864301b6)) (q (w 0x1cf432140858056 0x190a042c085061e 0x2142ce83a306de 0xf6414c40878102) (w 0x14dc37540898412 0x194c1c08089010a 0x1e7c00b864301b6 0x21c0c880850102))))) (q (q (q (q (w 0xe6c38385c8810f 0x2040428191010e 0x21e06d87a48103 0xbfa040c08100e2) (w 0xa743088025012a 0x6ac1cd864301b6 0x9604280770296 0x9601280810a61)) (q (w 0xdbc28d85b909f1 0x157c32180db0fe6 0x96042802b004a 0x15601380551231) (w 0x11a040c277012d 0x1a24163804d0c6a 0x165c39e404780da 0xab41b286fc809b))) (q (q (w 0x1abc00786750512 0xf3c02b873d0daa 0x236c21a84b2810b 0x1572044c6af0382) (w 0xa403489230b86 0x14c411881ed095a 0xe140d783ad0392 0x3c0428089009a)) (q (w 0x1cc40f684690aee 0x2140e081ed079e 0x1dfa014c4690aee 0xa6c3b087f50842) (w 0xa40f68528809b 0x22600f87a48053 0x24e3fa87f703ca 0xd3204ac25b0511)))) (q (q (q (w 0x25e1878499058a 0xa141be832b0d45 0xa4391409b801e 0x7b4391402983da) (w 0x14e0298576813b 0xcac04ac29b0129 0x105204fc00f0d86 0x5342c040a182ce)) (q (w 0x1292057c40f034e 0x16e096812900b6 0x2ce00f80190b59 0x1d3a05cc49d0e99) (w 0xdca05dc301008a 0x68c3fa40bf8d72 0xac2ac40cd8e6e 0x3460e081d4819f))) (q (q (w 0x36e02f83d10d21 0x15da072c69f0aed 0x1a042bb40e78936 0x3ae433836681d3) (w 0x28a077c3cb11cd 0x1ac2bb40f5839a 0x2402187c280d7 0x3de3c4839b0536)) (q (w 0xa7403b81750175 0x22449740f98736 0x22648d807701f2 0x15dc3b687170b0d) (w 0x3dc2c0839b0d02 0x1de407b40f9800a 0x1db427a858681ef 0x10c34085770762)))))) (q (q (q (q (q (w 0x22400440fd8b02 0x1e9a044c0f701fa 0x163412f856304a6 0x161c43e858a81ef) (w 0x17ec2c0840f0812 0x92207ec055095e 0x1dc00480f903ae 0x3f607b80fd00ea)) (q (w 0x15142c687ed0359 0x3dc12481d101fa 0x1dc3a9892e81ef 0x3de30f80f681fb) (w 0x406245849d099d 0x33430286370da1 0x3dc06080c70a3a 0x15143b184070b16))) (q (q (w 0x161c25882431196 0x3e43c0849d0766 0x1c22066c1010b02 0x160406682490fc6) (w 0x3e400380050202 0x3de3428414819b 0x1f8c05b822b037a 0x406003800503ae)) (q (w 0x8ac0c180af0ec5 0x334080824904be 0x2be24e858701f2 0x1f8c05b818301ed) (w 0x2bc382825103ae 0x16002800701f2 0x60c32288fb0b1d 0x222057c005049e)))) (q (q (q (w 0x2bc00280898736 0x33607e8008815f 0x217a07bc76d0b01 0xa6c1e182ff0842) (w 0x33403a88fb01ee 0x12742bb85870766 0x1405784b10936 0x18742fd8318800b)) (q (w 0x65c24d882a815f 0x3360028075015e 0x65c3bc87810011 0x3de06680050b82) (w 0x1dc0a685250011 0x3dc30e80af0632 0x222002c005019a 0x15da002c00501f2))) (q (q (w 0x70444e404f809e 0x2be22685768113 0x15da066c44f0aed 0xeb42bb40f78932) (w 0x3f6216845c81f3 0x15da080c42d0765 0x10b40f041078886 0x43e1958576821b)) (q (w 0x127a088c32f0aed 0x10b422d4115885a 0x46622c8576822f 0xec208ec1db0aed) (w 0x10b432b411f885a 0x48e21686fa8243 0x15da092c42d0569 0x1ee42bb412f8f32))))) (q (q (q (q (w 0x4e61578576826f 0x78a09dc42d0631 0x10b4153413d885a 0x54621682948297) (w 0x15820a9c42d0921 0x10b43434155885a 0x5b6216819682af 0x1192046c08d0aed)) (q (w 0x10b44584173885a 0x5f6216891882eb 0x9120bfc42d1199 0x10b43c34183885a) (w 0x61e2168330830b 0x15da0c4c3890aed 0x3c2bb4017802e 0xd601a8576801f))) (q (q (w 0x15da011c42d0045 0x10b405c407b80f6 0x27e04f85768173 0x1dda030c0610aed) (w 0x2142bb418d885a 0x25e04b8576810b 0x3aa04dc09b0aed 0x17942b380d7070a)) (q (w 0x23fa075c4b1044a 0x14c20c7c807033e 0x24c42b941938826 0x67e02c8624832f) (w 0x23ea0d1c16d0119 0x30436541a582d2 0x14e07380528377 0x61a0dfc2250bad)))) (q (q (q (w 0xc020e6c6590f16 0x73e060858d0736 0x27e0c3866d013d 0x3a4087863701f5) (w 0x1542b884af08ce 0x17ec17f802b0736 0xd543218009008a 0x73c34a85310162)) (q (w 0x194432d40e98736 0x17ec10180e90b7e 0x241648045035a 0x73c12d86950a62) (w 0x2c41cd83550c86 0x22022c0c10b1a 0x3a605883550c86 0x27c1a086590cb5))) (q (q (w 0xbfc2d48317062a 0x1b410183550736 0x196a04fc0e9008a 0x4f2074c3d9090e) (w 0xd541cd80e9039a 0xc5408781010682 0xe6c17f85a9062e 0xb24022806d013e)) (q (w 0x23e40964045839e 0x190c0228008813f 0x122022c0b106aa 0xd8402240498262) (w 0x152c02d84d4808b 0xe8c19c84fd0722 0x7141f6405b8742 0x1f5403f40e98966))))))) (q (q (q (q (q (q (w 0x2cc08980e9027e 0x37400c80030182 0x1a5429840b38162 0x168c18086170166) (w 0x2c402280dd0032 0x1ac091833f0686 0x661cd835506c2 0x24164858d0601)) (q (w 0x30400c80d50736 0x152a00cc3610162 0xe8c1c8851306ee 0x2c06081290742) (w 0x643eb83030e2e 0x2c4022871501ba 0xe6c00c80ed0736 0x2ec47d400b86c2))) (q (q (w 0xe6c3fb804d00ea 0x2ec3e240198202 0x640ad80750167 0x56a00cc39b0f36) (w 0x1fc00f86030fee 0x1b418080430092 0x37436980190c2e 0x114060879b003e)) (q (w 0xa1c00581010162 0xd84091833f0686 0x6b200cc39b06aa 0x14c200fc0750176) (w 0xd84423801f0236 0x643fa84c10736 0x66022800b0202 0xb34004839b0d4d)))) (q (q (q (w 0x48c14380b10032 0x2c1cd835506c2 0x27a00bc0170033 0x14c200fc39b0182) (w 0x4b402c85c70166 0xa9402d40438006 0x16a40218075012a 0x1d941cd810f0606)) (q (w 0x30400b801f0b52 0xd8400c810f0016 0x14840964017808a 0x2c1b0839b0182) (w 0x5a43e2400b802e 0x2c001802b0d86 0xdfc2d3401780ea 0x5c00cc39b06b6))) (q (q (w 0xebc066401780ea 0x1cd4298401f81ee 0xac00180dd002e 0x374099865c802f) (w 0xc7a021c02b0006 0xc06e804301c2 0x17f404640438056 0x4cc33980e1002a)) (q (w 0x5c021810b04ca 0x116015800301ba 0x251429881bd0351 0x10c01d8041008a) (w 0x68c00a403b802e 0x42c09980e1044e 0x37400b804304ca 0x19cc01d802b0006))))) (q (q (q (q (w 0xac00180dd04ca 0xc06e813304e6 0x72429640158056 0xa601484ae802f) (w 0xe0a00fc01f015d 0x1b9c2ed842705b2 0x1b0c005815c8077 0x165c020c73d0017)) (q (w 0x1160e280a48087 0x3dc07c873900f5 0x682024c00b02fa 0x4dc0ca405b8736) (w 0xe6c07b80f90016 0x2be03b87a4813f 0x2c613785050259 0x402059c0c31169))) (q (q (w 0x12fa061c0e7093a 0x70427040cd8362 0x3863e5864a81ab 0x4f2073c29b0f19) (w 0x2e2074c00b070a 0x29a05cc26302de 0x29e136826b02be 0x160a076c21503f1)) (q (w 0x742a840fb874e 0x44e08a84b28217 0x20aa00ac0070029 0xe6c0c44123893a) (w 0x1361cd804c8263 0x1a12099c411095d 0x16ca09bc00b030a 0x5f41f4415b86de)))) (q (q (q (w 0x5a602a84ae82bb 0x5be02b873d0d5d 0x6162b2840b0ae9 0x13ea0c3c4190ac9) (w 0x6140c385310442 0x14c20c4c39b0962 0x61c29841958382 0x68e0b385dc8343)) (q (w 0x12ba0a5c14b095d 0x199a037c18900de 0x3c10686930572 0xbbc16983a08393) (w 0x1ed426541cd860a 0x6d400641cf835e 0x6240b980a883ab 0x2a6181800f11a6))) (q (q (w 0x100c0bd83f50201 0x1cf42d2867b0786 0x107c054837d06ae 0x1a400784b10db6) (w 0x8442da88d30a62 0x11842bc80df02fe 0x14f42338571019e 0x14c4007806f08d2)) (q (w 0xf3c0ea85748153 0x62429880690152 0x33c230857911a6 0x11a429e84670ae2) (w 0x152a054c00f00de 0x18cc06781a30ba6 0x2a40a681c90422 0x14f42338571019e)))))) (q (q (q (q (q (w 0x2a6007806f08d2 0x3c0a682070d25 0x14c206fc001044a 0x37c289417b8bf2) (w 0x1e0c28a40df8152 0xda423781828347 0x16c42eb83850d56 0x68c00080d7044a)) (q (w 0x6241cd800f01be 0x1bd417840018152 0x37e23085788153 0x6000800f00de) (w 0x40378541001d 0x3e23485fc8003 0x105c28b809f0a29 0x12ca037c5310326))) (q (q (w 0x6400541838002 0x27425740198e6e 0x68e23184ae8313 0xdb20e4c36f0015) (w 0x46400f41d78002 0x10340ea401f821e 0x186414f831083ab 0xcc1f240038006)) (q (w 0x1dcc29840318062 0x59e0b385308067 0x12a091c1230a61 0x1f0429841d98382) (w 0xac0de804a83b7 0x160420785868097 0x2860e080a0837b 0x15b20e0c78f0ae5)))) (q (q (q (w 0x29a0ecc3db03b2 0x12f427241dd82c6 0x1ac27941df8756 0x14c20f1c53103c3) (w 0x5343e441c18382 0x14f426381ce83cb 0x1c4c1ba87af0422 0x13ac12b826b0c12)) (q (w 0x152c2ac8579004e 0x7be3358554839f 0x144a0fac14d0111 0x2a0fcc5790d8e) (w 0x3e407b873900f6 0x1d405d85fa80f7 0x21bc08e80088177 0x9bc06081af0bc6))) (q (q (w 0x344108814d0162 0x2ec00440b18cc2 0x44a05dc0010cc2 0x1df2068c00103ea) (w 0x641c1837f00fa 0x4005829b03f2 0x3440e0854b04ae 0x1f602a857908c2)) (q (w 0x2ee14d81310175 0x2c62b2807d0161 0x2c4068c1dd0a61 0x95c03e807b0ae6) (w 0x73c2b281ed00aa 0x15e435085590a96 0x66203dc54b0ab2 0x19ac2bc407d928a))))) (q (q (q (q (w 0x2c60be807b030a 0x84410f80d30035 0xdc29881c90836 0x11842a881ef081a) (w 0x2c40be807b0aaa 0xde0e4841a8037 0x34e2ba82570a85 0xda00dc07b0036)) (q (w 0x15e42ba853d042e 0x5b4058817d00f6 0x1b4004401b8036 0x6e00d8558806f) (w 0x12ca036c07b0ae9 0x2c62f1870b020e 0x2c207bc58d03c9 0x14c40a680f70182))) (q (q (w 0x15e429486f500fa 0x16f203ec0010952 0x1f400d86e300d6 0x159403d801b00da) (w 0x1f6073800a80db 0xbfc27e80710011 0x664181830d04b2 0x3e405d80010a62)) (q (w 0x2c14d81310f1a 0x1ec25685790aea 0x1c603680550036 0x1ac058c197095d) (w 0x1ec03880550036 0x38400380dc80ab 0x1cc00187370032 0x15429440038002)))) (q (q (q (w 0x15607c807c8033 0x6402a85bd0161 0x156400d807b00da 0xc141c883a08033) (w 0x1561b9802c8037 0x1b600d821b097e 0x41d1836f01b5 0x1ce0a984ae80e3)) (q (w 0x1c203dc06903a9 0xdc401640718616 0x2c600d837509b6 0xaf206dc14d0d25) (w 0x129425c40e18002 0x15e400c80e081cf 0x41e17e84ae81ef 0xa2208ec0e50b79))) (q (q (w 0x4c600085a90be6 0xa220a9c4170ae1 0x66603083830c92 0x482070c0e10379) (w 0x1b6c18183230e7e 0x2920dec0f7079e 0xd3c03f8929011e 0x5cc1b386af0182)) (q (w 0x49439d802306fa 0x6f400080f70db6 0x3da011c0010226 0x18cc042408f8db6) (w 0x3dc01186c90422 0x8e04783030e7e 0x14f2047c0d30a95 0x8c013808f0dc2))))))))) (q (q (q (q (q (q (q (w 0x23e011808e81a7 0xaa415580670021 0x84c0f8828101ce 0xe8c12b85d311d6) (w 0xe841c8838f0252 0x11b4371826d0372 0x95c2ba80f7004e 0x7cc13540118a96)) (q (w 0x44035857310fe 0x152c12b85750a7a 0x8c06986f50aca 0x1e0c2b84011811e) (w 0x352047c0110047 0x13a069c4fd0e76 0x1f5401c404f81b2 0x4fc05e812b01fe))) (q (q (w 0x3ac069808300be 0x34400080f70966 0x9c046809b009e 0x152c12b856503da) (w 0x44047806b0ae6 0xf841dc404f81ee 0xa340a3852f014e 0x12ec26a84cd079a)) (q (w 0x9b40dc807b094a 0x2a203dc103020a 0xa8a033c067051e 0xa0411282a50042) (w 0xdbc05f836b0a26 0x30409580630e1a 0xe3c033807b0252 0x11b412b83a10722)))) (q (q (q (w 0x15942ba854b03da 0x15cc01385710dea 0x23c00080f700d6 0x12ba010c011009e) (w 0x8400880270e46 0x1cf40ba83668023 0x86000805702de 0x4d2027c38100a1)) (q (w 0x17c03f84fd04ca 0x15944088531025a 0x1c40db84fc80a3 0x8ea02bc02b0476) (w 0x15c2b2405f870a 0xac294405180a2 0x474257405180a2 0x146007800100a2))) (q (q (w 0x14402bc02b0a79 0x4b40cf83a280a3 0x2a031c29b0002 0xdf404a405f80be) (w 0x15a033c0010016 0x70c298400f801e 0xfc00480af1002 0x15cc2ed81110586)) (q (w 0x1ac18187370d0a 0x3c03183a30182 0xfe028800b06de 0x211c0248139025d) (w 0x3c01f829b0016 0x17a007c54b00a2 0x4b4028800f0056 0x3c020825b00b2))))) (q (q (q (q (w 0x3e00080510536 0x12b425583270d09 0x1e5c3f687fc807f 0xe940e9803f0182) (w 0xac005813d0a7a 0xfe2a5800f095a 0x3c03e80f9032d 0x16cc368403f807e)) (q (w 0xdbc080804d0093 0x3d2028c02b0016 0x1fdc03c82fb07ce 0x4dc0ab833d000e) (w 0x2c01587370d0a 0x144a003c0010536 0x1c5402fc57908ee 0x1c060807f002a))) (q (q (w 0xfc015853d00a2 0x18dc01d838a800f 0x2c3078685067a 0x14ac02f40158002) (w 0x71400a80c100fe 0xac29e803f000e 0x64c04f8572800f 0x394024403b8056)) (q (w 0x2c1b7803b038a 0x4007803f000e 0x1c0d0800e800f 0x17c295883a8077) (w 0xe841758564807f 0x14ac01c88390256 0x15c007803f1066 0xe201dc03b000e)))) (q (q (q (w 0x39427d40398a56 0x400780070076 0xee0008112800f 0x1df201fc197001d) (w 0xa6c020836f0b66 0x4003803f0016 0x10c01fc00f030a 0xed42884049800e)) (q (w 0x106429d8585018e 0x11408a40518056 0x12402885310966 0x1c007803f079e) (w 0x71404240458002 0x11401f804903c6 0x15ca003c00f000e 0x1304376400f892e))) (q (q (w 0xc043e387c4807f 0xcdc19440458002 0x15a024c433085e 0x3c00385bf0312) (w 0x12e003804b001f 0x1c02585330311 0x17e253813080a3 0x14601580510a79)) (q (w 0x18e09386230339 0x8dc031834b0ae1 0x17c27e4063846a 0x38c095805900ba) (w 0x1254060823b00c2 0x14c4299805100c6 0xac003800f0096 0xac03181290002)))))) (q (q (q (q (q (w 0x1c02585330a62 0x3e015853d00a2 0xe601580390475 0x7ec10886450bdd) (w 0x4b402c81ab0286 0xe4003809d038a 0x11fc3034039801e 0x94c0ac85ef0c9e)) (q (w 0x5840c0823d084a 0x1640d481ab0966 0x1c0e2802b0256 0x15c00780390002) (w 0x1c04e878e8073 0x1c0c4404b8a62 0xe4025853c80a3 0xe7a025c02b0ae6))) (q (q (w 0x10c41948333066a 0x19040af814103d2 0x1241d481450c7a 0x1eb425d84e509be) (w 0x4140e980cb024e 0x188c0fe40498206 0xf7c024809d0a62 0x1260e9809d0a62)) (q (w 0x105c28a87430839 0x14c406381d30dc2 0x4a40038039001e 0xe4025802b0092) (w 0x6640374049800e 0x31c0288935012e 0x14c4003802b0182 0x3bc1db40518002)))) (q (q (q (w 0x15c42b2862309fa 0x4b4032805d03be 0x20441ef80070056 0x14c4082810302a6) (w 0x1240288007013a 0x4a4007804b0072 0x12c024803900a2 0x105c01f400f801e)) (q (w 0x3c07285310a7e 0x12c01580070072 0x152c00087070002 0x3e2348072800f) (w 0xdaa01cc0270311 0x41b3403f8002 0x12e00086048093 0x1c5a028c0010731))) (q (q (w 0x419d40578002 0x17e000860080bb 0x14c2000c001008d 0x5ac298404782ee) (w 0x18e03b853080c3 0x14c2032c14f0a61 0x714298406f834e 0x1ce0d6853080e3)) (q (w 0x14c203bc14d0a61 0x1b94298407580ea 0x1ee41b853080f3 0x14c203ec5d50a61) (w 0x16c298407f915a 0x20e43e853080b7 0x14c2046c19103cd 0x5e4298408f89c6))))) (q (q (q (q (w 0x25e3d08530812b 0x24a04dc2bb0a61 0x64404040938322 0x27e27f85308103) (w 0x14c2002c0050a61 0x13bc29840898112 0x2a62958530814f 0x14c2050c0a10a61)) (q (w 0x63c29840af834a 0x2fe0ec8530817b 0x14c2001c0030a61 0x11429840c781b6) (w 0x2ee05d8530808b 0x41a065c00701ed 0x14204ec027013a 0x11c0224051853a))) (q (q (w 0x109a022c2c900ea 0xff418782c500b6 0x105c0f680be808f 0x144a02dc0390a9a) (w 0x14400440bf81da 0x1c2ac404b8096 0xa2402580bf00a3 0x274023805b009e)) (q (w 0x54c0f680450196 0x1b82022c06b0072 0x1ac02280270e1e 0x660038019008b) (w 0x3a025c0450082 0x12e025800f830a 0x114005815b0bb5 0x15d2025c04b058a)))) (q (q (q (w 0x10c025405b881a 0x3c025c0450032 0x22641c28228801f 0x72c191812101fa) (w 0x3c1e786db014a 0x640f680070096 0x15f2007c06b008a 0x118c008401981f6)) (q (w 0xe140054045800e 0x29600785b68097 0x118c025801d0a2d 0x14404e80a5080e) (w 0x76007854b0196 0x118c04e804b0195 0x1462052c00f014a 0x14405280bf8216))) (q (q (w 0x16241d1401d803a 0xa6c005800306de 0x14400780070022 0x740f684ad013a) (w 0x12e02580be8007 0x7425680030022 0x1440658007013a 0x144488854a8007)) (q (w 0x12c06540038006 0x274001804500a2 0x1382001c00f00a2 0x15fc01c401d832a) (w 0xa42a34039801e 0x3c2de8003000e 0x1c02180108053 0x32c01c80030052))))))) (q (q (q (q (q (q (w 0xc02180ca8053 0xa400784fb0072 0x15c2007c53d0007 0xbf4017402988ce) (w 0x11603580398052 0x6bc2a5800702e1 0x12e01a8009015e 0x32c01c8045004a)) (q (w 0x18cc0374039801e 0x844067807700c2 0xec01c800f018e 0x1041418066808b) (w 0x3c03580ba8083 0x20c01cc0450072 0x1cf402f8288808b 0x1d4004804f809e))) (q (q (w 0x32c0238025008a 0xee01d800f0072 0x32c012806b0095 0x1b6a01dc00f0076) (w 0xf3c0bd809105ee 0x3c01d80770196 0x152c48880398072 0x10201dc57500a2)) (q (w 0x1bcc2ad404580b2 0xff40274047800e 0x13f402e80a30012 0x9427581af0366) (w 0x32c01d8039001e 0xe42a58153008e 0x235c0174027804e 0x10c0148039004e)))) (q (q (q (w 0x1ac013c0cb0076 0x43c10080488053 0x1cf408c8485003e 0x6bc471401f8626) (w 0x58c00084e109fa 0xc3c14385730012 0x235c2a58035003e 0x32c00780250052)) (q (w 0x10c013803b0072 0x42000c0cb0076 0x144003c001000e 0x460008185001f) (w 0x8941c280810419 0x1443878006803f 0x22408040278002 0xc29e807d00ee))) (q (q (w 0x152001c011079e 0x61c00340298036 0x32c000800300a2 0x6540084003804e) (w 0x3a003c011010a 0x4001800703c2 0x1274000c0270196 0x1e12380008007)) (q (w 0x2007c1090001 0x92400040118496 0xbe0b38000804f 0x201ac25f0001) (w 0x14c000403984c6 0x11e02b80008077 0x2024c83d0001 0x10a4000404b80f6))))) (q (q (q (q (w 0x14e047800080a3 0x202bc0950001 0x81c00040338066 0x17604f800080b3) (w 0x2002c0050001 0x284000405f814e 0x1ae285800080cf 0x203dc0c30001)) (q (w 0x2e4000407d8246 0x18e03180868003 0x12a02ec05d0809 0x172040c0030c72) (w 0xec260817d023e 0x62c008405d80ce 0x174031809700d6 0x47c02b80610006))) (q (q (w 0x20431d807c8023 0xc08f80110096 0x38413840118076 0x4601d813b0022) (w 0x12e02385bf0045 0x13c143830f0039 0x17c03a81da803b 0x12c012801d0012)) (q (w 0x8a004c05d0022 0xec02380090af6 0x1e00381828013 0x22008c16d04e1) (w 0x4200ec101027a 0x11c00e401188c6 0xec008c0470022 0x8e3048558803b)))) (q (q (q (w 0x12e2a281c70a3d 0x14f2027c1eb095d 0x4cc49340578046 0x8c025405d8bfe) (w 0x14c01982530002 0x18c2000c0030af2 0x541c180c10432 0x1b4429e8035061e)) (q (w 0x1414d800b009a 0x15a001c0090202 0x5b4001804f04a6 0x740138035091a) (w 0xa22000c001005e 0xd443098637002e 0x183407983970132 0x45c11680f10152))) (q (q (w 0xb8c13c80b70156 0x1c6c038810d006a 0xe0178009003a 0x6bc0fb814300dd) (w 0x14f42bc82170c7e 0xc0e8816d0ab2 0x601d802f0002 0x2d40eb4003800e)) (q (w 0xb741714005815a 0x134000800301fe 0x11c08080090022 0x1c6c0458702800f) (w 0x156402e8022802b 0x123400283bf002a 0x1e400782e300de 0x15e404c853d0012)))))) (q (q (q (q (q (w 0xc00082e300f2 0x1c023801102da 0x156431f85788003 0x40d780710a7a) (w 0x60a000c03b0022 0x403f800380f6 0xbc04d40058012 0x24000800500ee)) (q (w 0x162a081a28003 0x3a406e4007891a 0x634342400f826e 0x2401c80270092) (w 0x20e435e4011805e 0x1c00880090016 0x1e240074007808e 0x1c00480470202))) (q (q (w 0x1c0238004800f 0xc400400582fa 0xbc002806500e6 0x1e2001c03b0012) (w 0x6540108049015a 0xec08080bd1252 0x40018009008e 0x84413780ce8007)) (q (w 0x164017806f035e 0xc00480770002 0x4023811a8003 0x2001c17d0982) (w 0x11c246846904aa 0x11c0808092800b 0x14f400180050002 0x1a40dd88108007)))) (q (q (q (w 0x3340584005836a 0x1e2c5800d0f5e 0x15944a28005019d 0x162002c0010006) (w 0xfc11281bf077e 0xb41b9836f0a32 0x2406b85188013 0x23d400d802d06e6)) (q (w 0x157c0d8856b04d6 0xfa004c0010056 0xe140df80d7077e 0x3c0368518801f) (w 0x6c4004821100b2 0xac2af856b0002 0x157c0008945001a 0x2cc02a40098056))) (q (q (w 0x4b43d485190062 0x2400c808d039a 0x15ac2468001128a 0x15ac2af80070b06) (w 0xc01580050026 0x160238001128a 0x840d781cb0335 0x201c0a1817f0406)) (q (w 0x11c2798101079e 0x1600080050006 0x672003c02b02a9 0x1324059814902ca) (w 0x20440d88029018a 0x7c28a80c900d2 0x17f4249846707d6 0x52c02381ed00d2))))) (q (q (q (w 0x11c279848d000e 0x160018001000a 0x1406f815d0001 0x402385ae800f) (w 0x16003800502a2 0x1e00087d90fe9 0x216401e8051006d 0x2c0208761000e)) (q (w 0x404012802b0002 0xc0028047008a 0x119c2b880050086 0x16c000400382d2) (w 0x54c00280430006 0x5a2001c0010006 0x11d2003c00301be 0x2c22a83cb06de))) (w 0x40446b85870ec2 0x12b40018005008e 0xec00080070826 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h45 h48 h79 h84 h86 h95 h107 h109 h112 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u62 := (R (R (R Z4132 u45 45) u109 109) u126 126)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u131 := (R Z3343 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1370,(R u86 Z2789 86),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z352 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3118 u123 123) u128 128),(R Z352 u79 79)⟩,⟨(R u15 Z621 15),(R Z2010 u119 119),Z3913,(R u15 Z621 15)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u107 Z2257 107),Z4156,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u65 Z129 65),Z1426,Z2904,(R u65 Z129 65)⟩,⟨Z404,(R u107 Z1792 107),(R (R (R u62 Z3198 62) u64 64) u190 190),Z404⟩,⟨Z721,(R Z2061 u112 112),Z3945,Z721⟩,⟨Z1158,(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z1158,Z1158⟩⟩,⟨⟨(R u65 Z237 65),Z1478,Z2955,(R u65 Z237 65)⟩,⟨Z512,Z1850,Z3427,Z512⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u98 Z2151 98),Z4046,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R u86 Z1212 86),Z2636,(R u86 Z1212 86),(R u86 Z1212 86)⟩⟩,⟨⟨Z310,Z1529,(R u63 Z3019 63),Z310⟩,⟨Z594,(R u98 Z1944 98),Z3726,Z594⟩,⟨Z1023,(R u107 Z2211 107),Z4076,Z1023⟩,⟨(R (R Z1285 u81 81) u90 90),Z2719,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1390 u95 95) u123 123),(R u63 Z2811 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z386,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3122 u123 123) u128 128),Z386⟩,⟨Z650,(R u48 Z2019 48),Z3918,Z650⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2269,Z4162,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z174,(R (R Z1441 u84 84) u90 90),(R (R Z2910 u119 119) u128 128),Z174⟩,⟨(R u65 Z437 65),(R u34 Z1801 34),(R u63 Z3237 63),(R u65 Z437 65)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z2086 u33 33) u43 43) u45 45),Z3956,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z275,(R Z1494 u95 95),(R Z2959 u123 123),Z275⟩,⟨(R u15 Z524 15),Z1894,Z3495,(R u15 Z524 15)⟩,⟨(R Z941 u17 17),(R u98 Z2158 98),Z4053,(R Z941 u17 17)⟩,⟨(R u86 Z1223 86),(R (R Z2646 u119 119) u123 123),(R u86 Z1223 86),(R u86 Z1223 86)⟩⟩,⟨⟨(R u15 Z320 15),Z1606,(R u63 Z3031 63),(R u15 Z320 15)⟩,⟨Z603,Z1958,Z3848,Z603⟩,⟨(R u86 Z1052 86),(R (R u107 Z2220 107) u123 123),Z4109,(R u86 Z1052 86)⟩,⟨(R u18 Z1303 18),Z2743,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),Z1394,(R u63 Z2820 63),(R Z113 u131 131)⟩,⟨Z396,(R (R Z1770 u33 33) u43 43),(R u63 (R u62 Z3128 62) 63),Z396⟩,⟨(R (R Z668 u79 79) u109 109),Z2041,Z3928,(R (R Z668 u79 79) u109 109)⟩,⟨Z1129,(R u62 (R u48 Z2343 48) 62),Z1129,Z1129⟩⟩,⟨⟨(R u1 Z211 1),Z1447,(R Z2935 u185 185),(R u1 Z211 1)⟩,⟨(R u65 Z447 65),(R u98 Z1828 98),(R u127 Z3255 127),(R u65 Z447 65)⟩,⟨Z814,(R (R Z2115 u97 97) u109 109),(R (R Z4024 u45 45) u109 109),Z814⟩,⟨Z1187,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1187,Z1187⟩⟩,⟨⟨(R u86 Z283 86),(R Z1499 u95 95),(R Z2964 u123 123),(R u86 Z283 86)⟩,⟨(R u107 Z542 107),Z1905,Z3553,(R u107 Z542 107)⟩,⟨Z963,Z2166,Z4061,Z963⟩,⟨Z1235,Z2679,Z1235,Z1235⟩⟩,⟨⟨Z333,Z1643,Z3081,Z333⟩,⟨Z608,(R (R Z1983 u47 47) u167 167),Z3895,Z608⟩,⟨(R u86 Z1059 86),(R u48 Z2235 48),(R (R Z4127 u45 45) u109 109),(R u86 Z1059 86)⟩,⟨Z1350,(R Z2748 u119 119),Z1350,Z1350⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1404,(R u63 Z2826 63),(R u65 Z125 65)⟩,⟨Z400,(R u107 Z1781 107),(R u127 Z3161 127),Z400⟩,⟨Z713,Z2053,Z3936,Z713⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R (R Z2379 u109 109) u112 112) u126 126),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1469 u31 31) u157 157),Z2945,(R u65 Z227 65)⟩,⟨Z486,(R u98 Z1838 98),Z3321,Z486⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z2128 34),Z4035,(R (R Z825 u79 79) u112 112)⟩,⟨Z1200,(R Z2617 u179 179),Z1200,Z1200⟩⟩,⟨⟨Z300,(R u62 Z1510 62),Z2994,Z300⟩,⟨(R u107 Z554 107),(R u98 Z1937 98),Z3639,(R u107 Z554 107)⟩,⟨(R (R Z967 u81 81) u84 84),(R u107 Z2203 107),(R (R Z4069 u45 45) u109 109),(R (R Z967 u81 81) u84 84)⟩,⟨Z1274,(R (R Z2696 u84 84) u114 114),Z1274,Z1274⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1654 u95 95) u128 128),Z3111,(R Z347 u79 79)⟩,⟨Z615,Z1993,Z3903,Z615⟩,⟨Z1069,(R u48 Z2242 48),(R (R Z4131 u45 45) u109 109),Z1069⟩,⟨(R (R Z1364 u31 31) u155 155),Z2753,(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1375,(R u86 Z2795 86),(R u65 Z24 65)⟩,⟨Z353,(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),Z353⟩,⟨(R u15 Z630 15),Z2011,Z3914,(R u15 Z630 15)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u107 Z2258 107),Z4158,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u65 Z130 65),Z1427,(R (R Z2906 u119 119) u128 128),(R u65 Z130 65)⟩,⟨Z405,(R Z1795 u97 97),(R (R (R u62 Z3199 62) u64 64) u190 190),Z405⟩,⟨Z722,(R Z2062 u112 112),Z3949,Z722⟩,⟨Z1161,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z1161,Z1161⟩⟩,⟨⟨(R u65 Z238 65),Z1480,Z2956,(R u65 Z238 65)⟩,⟨(R u15 Z513 15),Z1852,Z3445,(R u15 Z513 15)⟩,⟨Z917,(R u98 Z2152 98),Z4047,Z917⟩,⟨Z1216,(R (R Z2641 u119 119) u123 123),Z1216,Z1216⟩⟩,⟨⟨(R u15 Z315 15),(R u86 Z1534 86),(R u63 Z3023 63),(R u15 Z315 15)⟩,⟨Z596,(R u98 Z1948 98),Z3756,Z596⟩,⟨Z1038,(R u107 Z2214 107),Z4077,Z1038⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2722 u181 181),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R Z1391 u123 123),(R u63 Z2814 63),Z88⟩,⟨Z388,Z1746,Z3124,Z388⟩,⟨Z652,(R u48 Z2020 48),Z3923,Z652⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z2275 u112 112),Z4163,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z185,(R (R Z1442 u84 84) u90 90),(R Z2911 u128 128),Z185⟩,⟨(R u65 Z440 65),(R u34 Z1814 34),(R u63 Z3238 63),(R u65 Z440 65)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u107 Z2093 107),Z3957,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u86 Z276 86),(R Z1495 u95 95),(R Z2960 u123 123),(R u86 Z276 86)⟩,⟨(R u15 Z529 15),(R (R Z1900 u97 97) u109 109),Z3496,(R u15 Z529 15)⟩,⟨Z960,(R u98 Z2160 98),(R (R Z4055 u45 45) u109 109),Z960⟩,⟨(R u86 Z1224 86),Z2647,(R u86 Z1224 86),(R u86 Z1224 86)⟩⟩,⟨⟨Z329,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R u63 Z3036 63),Z329⟩,⟨Z604,Z1968,Z3854,Z604⟩,⟨(R u86 Z1053 86),(R (R u107 Z2221 107) u123 123),Z4110,(R u86 Z1053 86)⟩,⟨(R u18 Z1306 18),Z2744,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1395,(R u63 Z2821 63),(R u65 Z115 65)⟩,⟨Z397,(R u107 Z1777 107),(R u63 Z3135 63),Z397⟩,⟨(R (R Z670 u79 79) u109 109),Z2043,(R (R Z3930 u45 45) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨Z1135,(R u62 (R u48 Z2345 48) 62),Z1135,Z1135⟩⟩,⟨⟨(R u1 Z212 1),Z1455,(R Z2938 u185 185),(R u1 Z212 1)⟩,⟨(R u65 Z449 65),(R u98 Z1829 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u65 Z449 65)⟩,⟨Z815,(R u34 Z2119 34),Z4028,Z815⟩,⟨Z1190,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1190,Z1190⟩⟩,⟨⟨(R u86 Z287 86),Z1500,Z2965,(R u86 Z287 86)⟩,⟨Z546,(R u34 Z1910 34),Z3613,Z546⟩,⟨(R (R Z964 u81 81) u84 84),(R u107 Z2197 107),Z4062,(R (R Z964 u81 81) u84 84)⟩,⟨Z1248,Z2681,Z1248,Z1248⟩⟩,⟨⟨Z336,Z1644,Z3087,Z336⟩,⟨Z610,(R (R Z1984 u47 47) u167 167),Z3900,Z610⟩,⟨Z1063,(R u48 Z2236 48),(R (R Z4128 u45 45) u109 109),Z1063⟩,⟨Z1351,(R Z2749 u119 119),Z1351,Z1351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1406,Z2869,(R u65 Z126 65)⟩,⟨Z401,(R u107 Z1789 107),(R u127 Z3163 127),Z401⟩,⟨Z718,Z2056,Z3937,Z718⟩,⟨(R (R Z1154 u31 31) u151 151),(R u127 (R u107 Z2425 107) 127),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1470 u31 31) u157 157),Z2946,(R u65 Z231 65)⟩,⟨Z498,(R u98 Z1839 98),Z3325,Z498⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z2131 34),Z4038,(R (R Z826 u79 79) u112 112)⟩,⟨Z1202,(R Z2619 u179 179),Z1202,Z1202⟩⟩,⟨⟨(R u15 Z305 15),(R u62 Z1513 62),(R (R (R Z3013 u90 90) u114 114) u126 126),(R u15 Z305 15)⟩,⟨(R u107 Z558 107),(R u98 Z1938 98),Z3641,(R u107 Z558 107)⟩,⟨(R Z969 u81 81),(R u107 Z2205 107),Z4073,(R Z969 u81 81)⟩,⟨Z1277,(R (R Z2697 u84 84) u114 114),Z1277,Z1277⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1655 u95 95) u128 128),Z3112,(R Z348 u79 79)⟩,⟨Z616,(R Z2005 u119 119),Z3906,Z616⟩,⟨(R u86 (R u82 Z1103 82) 86),(R Z2247 u43 43),Z4153,(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1366 u31 31) u155 155),(R u62 Z2755 62),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1381,(R (R Z2800 u114 114) u126 126),(R u65 Z25 65)⟩,⟨Z381,(R u98 Z1736 98),(R (R Z3120 u123 123) u128 128),Z381⟩,⟨(R u15 Z632 15),(R u48 Z2013 48),Z3915,(R u15 Z632 15)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u107 Z2259 107),Z4159,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z139,Z1430,(R (R Z2907 u119 119) u128 128),Z139⟩,⟨(R u1 Z417 1),Z1799,(R (R (R u62 Z3200 62) u64 64) u190 190),(R u1 Z417 1)⟩,⟨Z723,(R Z2063 u112 112),(R (R Z3951 u45 45) u109 109),Z723⟩,⟨Z1167,Z2488,Z1167,Z1167⟩⟩,⟨⟨(R u65 Z239 65),Z1492,Z2957,(R u65 Z239 65)⟩,⟨(R u15 Z517 15),Z1881,Z3488,(R u15 Z517 15)⟩,⟨Z935,(R u98 Z2154 98),Z4048,Z935⟩,⟨Z1217,(R (R Z2642 u119 119) u123 123),Z1217,Z1217⟩⟩,⟨⟨(R u15 Z317 15),(R u86 Z1540 86),(R u63 Z3025 63),(R u15 Z317 15)⟩,⟨Z597,(R u98 Z1949 98),Z3774,Z597⟩,⟨Z1039,(R (R u107 Z2217 107) u123 123),(R (R Z4104 u45 45) u109 109),Z1039⟩,⟨(R u18 Z1290 18),(R Z2726 u181 181),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1392 u95 95) u123 123),(R u63 Z2815 63),(R u1 Z102 1)⟩,⟨Z394,Z1752,(R u63 (R u62 Z3125 62) 63),Z394⟩,⟨(R (R Z666 u79 79) u109 109),(R u48 Z2031 48),Z3924,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2329,Z4165,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1444 u84 84) u90 90),Z2912,(R (R Z190 u66 66) u84 84)⟩,⟨(R u65 Z443 65),(R u98 Z1826 98),(R u63 Z3241 63),(R u65 Z443 65)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u107 Z2094 107),Z3959,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2525,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z277,(R Z1496 u95 95),(R Z2961 u123 123),Z277⟩,⟨(R Z536 u43 43),(R (R Z1903 u97 97) u109 109),Z3505,(R Z536 u43 43)⟩,⟨Z961,(R u98 Z2161 98),Z4059,Z961⟩,⟨Z1228,Z2653,Z1228,Z1228⟩⟩,⟨⟨Z330,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z3071,Z330⟩,⟨Z605,(R (R Z1979 u47 47) u167 167),Z3866,Z605⟩,⟨(R u86 Z1057 86),(R (R u107 Z2222 107) u123 123),Z4111,(R u86 Z1057 86)⟩,⟨Z1341,Z2746,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1400,(R u63 Z2823 63),(R u65 Z117 65)⟩,⟨Z398,Z1778,(R u63 Z3137 63),Z398⟩,⟨Z701,Z2044,Z3934,Z701⟩,⟨(R (R Z1150 u31 31) u151 151),(R (R (R Z2376 u109 109) u112 112) u126 126),(R (R Z1150 u31 31) u151 151),(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z221 65),Z1466,Z2943,(R u65 Z221 65)⟩,⟨(R u65 Z450 65),(R u98 Z1836 98),Z3317,(R u65 Z450 65)⟩,⟨Z817,(R u34 Z2122 34),Z4029,Z817⟩,⟨Z1191,Z2594,Z1191,Z1191⟩⟩,⟨⟨(R u86 Z289 86),Z1501,(R u62 Z2966 62),(R u86 Z289 86)⟩,⟨(R u107 Z547 107),(R u98 Z1932 98),Z3632,(R u107 Z547 107)⟩,⟨(R (R Z965 u81 81) u84 84),(R u107 Z2200 107),Z4063,(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1259 u17 17),Z2690,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z342,Z1649,(R (R Z3092 u64 64) u188 188),Z342⟩,⟨Z613,Z1988,Z3901,Z613⟩,⟨Z1064,(R u48 Z2240 48),(R (R Z4129 u45 45) u109 109),Z1064⟩,⟨(R (R Z1362 u31 31) u155 155),(R Z2750 u119 119),(R (R Z1362 u31 31) u155 155),(R (R Z1362 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1407,Z2897,(R u65 Z127 65)⟩,⟨Z402,(R u107 Z1790 107),(R u127 Z3165 127),Z402⟩,⟨Z719,(R Z2058 u112 112),Z3938,Z719⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1471 u31 31) u157 157),Z2947,(R u65 Z232 65)⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1840 98),Z3327,(R (R Z509 u66 66) u90 90)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z2145 98),(R (R Z4040 u45 45) u109 109),(R (R Z827 u79 79) u112 112)⟩,⟨(R u86 Z1210 86),Z2624,(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩,⟨⟨(R u15 Z308 15),(R u62 Z1516 62),(R (R (R Z3016 u90 90) u114 114) u126 126),(R u15 Z308 15)⟩,⟨(R Z559 u79 79),(R u98 Z1942 98),Z3651,(R Z559 u79 79)⟩,⟨(R u18 Z972 18),(R u107 Z2207 107),Z4074,(R u18 Z972 18)⟩,⟨Z1280,(R (R Z2699 u84 84) u114 114),Z1280,Z1280⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z1656 u95 95) u128 128),Z3113,(R Z350 u79 79)⟩,⟨Z617,(R Z2008 u119 119),(R (R Z3908 u45 45) u109 109),Z617⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u107 Z2252 107),Z4154,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z1367 u31 31) u155 155),Z2782,(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1389 u95 95) u123 123),(R u63 Z2808 63),(R u65 Z28 65)⟩,⟨Z384,(R u98 Z1739 98),(R Z3121 u123 123),Z384⟩,⟨(R Z643 u45 45),(R u48 Z2016 48),Z3916,(R Z643 u45 45)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2265,Z4160,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z172,Z1439,(R (R Z2909 u119 119) u128 128),Z172⟩,⟨(R u1 Z423 1),(R u34 Z1800 34),(R (R (R u62 Z3201 62) u64 64) u190 190),(R u1 Z423 1)⟩,⟨(R u15 Z735 15),Z2064,Z3955,(R u15 Z735 15)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2499,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z244,Z1493,Z2958,Z244⟩,⟨(R u15 Z518 15),Z1882,Z3493,(R u15 Z518 15)⟩,⟨(R Z938 u17 17),(R u98 Z2157 98),Z4050,(R Z938 u17 17)⟩,⟨(R u86 Z1222 86),(R (R Z2645 u119 119) u123 123),(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1549 u90 90) u126 126),(R u63 Z3029 63),(R u15 Z318 15)⟩,⟨Z598,Z1955,Z3823,Z598⟩,⟨(R u86 Z1051 86),(R (R u107 Z2219 107) u123 123),Z4108,(R u86 Z1051 86)⟩,⟨(R u18 Z1299 18),Z2732,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1393 u95 95) u123 123),(R u63 Z2817 63),(R u1 Z103 1)⟩,⟨Z395,Z1765,(R u63 (R u62 Z3126 62) 63),Z395⟩,⟨(R (R Z667 u79 79) u109 109),Z2040,Z3925,(R (R Z667 u79 79) u109 109)⟩,⟨(R u86 Z1126 86),(R u62 (R u48 Z2341 48) 62),(R u86 Z1126 86),(R u86 Z1126 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1446 u84 84) u90 90),(R Z2934 u185 185),(R (R Z191 u66 66) u84 84)⟩,⟨(R u65 Z446 65),(R u98 Z1827 98),(R (R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64) u191 191),(R u65 Z446 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u107 Z2106 107),Z4019,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1182,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1182,Z1182⟩⟩,⟨⟨(R u86 Z281 86),(R Z1497 u95 95),(R Z2962 u123 123),(R u86 Z281 86)⟩,⟨Z541,(R (R Z1904 u97 97) u109 109),Z3506,Z541⟩,⟨Z962,(R u98 Z2163 98),Z4060,Z962⟩,⟨(R Z1233 u84 84),Z2678,(R Z1233 u84 84),(R Z1233 u84 84)⟩⟩,⟨⟨Z332,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z3075,Z332⟩,⟨Z607,(R (R Z1982 u47 47) u167 167),Z3868,Z607⟩,⟨(R u86 Z1058 86),Z2223,Z4112,(R u86 Z1058 86)⟩,⟨Z1349,(R Z2747 u119 119),Z1349,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1401,(R u63 Z2824 63),(R u65 Z118 65)⟩,⟨Z399,(R u107 Z1780 107),(R u63 Z3139 63),Z399⟩,⟨Z711,Z2047,Z3935,Z711⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R (R Z2378 u109 109) u112 112) u126 126),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z225 65),Z1467,Z2944,(R u65 Z225 65)⟩,⟨(R u65 Z452 65),(R u98 Z1837 98),Z3318,(R u65 Z452 65)⟩,⟨Z820,(R u34 Z2125 34),Z4030,Z820⟩,⟨Z1192,(R Z2616 u179 179),Z1192,Z1192⟩⟩,⟨⟨(R u86 Z293 86),(R u62 Z1504 62),(R Z2989 u50 50),(R u86 Z293 86)⟩,⟨(R u107 Z548 107),(R u98 Z1936 98),Z3633,(R u107 Z548 107)⟩,⟨(R (R Z966 u81 81) u84 84),(R u107 Z2201 107),Z4067,(R (R Z966 u81 81) u84 84)⟩,⟨Z1273,(R (R Z2695 u84 84) u114 114),Z1273,Z1273⟩⟩,⟨⟨Z345,(R Z1653 u95 95),(R (R Z3094 u64 64) u188 188),Z345⟩,⟨Z614,Z1991,Z3902,Z614⟩,⟨Z1065,(R u48 Z2241 48),(R (R Z4130 u45 45) u109 109),Z1065⟩,⟨(R (R Z1363 u31 31) u155 155),(R Z2752 u119 119),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1413,Z2901,(R u65 Z128 65)⟩,⟨Z403,Z1791,(R (R Z3175 u109 109) u126 126),Z403⟩,⟨Z720,(R Z2059 u112 112),Z3944,Z720⟩,⟨Z1156,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z1156,Z1156⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1473 u31 31) u157 157),Z2948,(R u65 Z233 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1841 98),Z3328,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z2148 98),Z4044,(R (R Z828 u79 79) u112 112)⟩,⟨(R u86 Z1211 86),Z2630,(R u86 Z1211 86),(R u86 Z1211 86)⟩⟩,⟨⟨(R u15 Z309 15),(R u86 Z1528 86),(R (R (R Z3017 u90 90) u114 114) u126 126),(R u15 Z309 15)⟩,⟨Z565,(R u98 Z1943 98),Z3706,Z565⟩,⟨(R u18 Z981 18),(R u107 Z2209 107),Z4075,(R u18 Z981 18)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2700,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R Z351 u79 79),(R (R Z1657 u95 95) u128 128),Z3117,(R Z351 u79 79)⟩,⟨Z618,(R Z2009 u119 119),Z3912,Z618⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u107 Z2253 107),Z4155,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1369,(R u86 Z2783 86),Z1369,Z1369⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
