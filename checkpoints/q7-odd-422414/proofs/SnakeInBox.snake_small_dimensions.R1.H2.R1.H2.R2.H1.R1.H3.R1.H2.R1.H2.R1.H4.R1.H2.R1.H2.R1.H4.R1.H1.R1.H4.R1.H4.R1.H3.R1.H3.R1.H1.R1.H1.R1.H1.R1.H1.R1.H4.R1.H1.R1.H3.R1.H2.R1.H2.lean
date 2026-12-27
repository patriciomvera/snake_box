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
private def s2577354 : Store4 := (node (node (node (node (node (lf 90119) (lf 495422350444249102) (lf 133604958691475) (lf 1056833)) (node (lf 3154239495) (lf 101717107957911) (lf 8389369933) (lf 85771570872336)) (node (lf 100615582834823) (lf 70373106712624) (lf 1126029664986939562) (lf 128654538260526)) (node (lf 106113677861009) (lf 1053955576127045770) (lf 16443654356) (lf 128658296356966))) (node (node (lf 10134560903) (lf 62125695688721) (lf 16443449557) (lf 3260709)) (node (lf 88520417992845) (lf 66524816023593) (lf 128658297348290) (lf 85772107743256)) (node (lf 101715094462601) (lf 1859779) (lf 7449960527) (lf 12214829110)) (node (lf 56628003266567) (lf 8707854109071898132620) (lf 4722911483303528431672) (lf 56628003266567))) (node (node (lf 109961364447366) (lf 1466419) (lf 122060287918278) (lf 3350935)) (node (lf 1204243) (lf 103916399648939) (lf 127558852821190) (lf 10469269532)) (node (lf 237595) (lf 13893165191) (lf 1085497268139327664) (lf 126456722931776)) (node (lf 10994520702000933650442) (lf 999913480378695822) (lf 8255332459) (lf 10994520702000933650442))) (node (node (lf 86321394720907) (lf 4094107701) (lf 16711884953) (lf 3318163)) (node (lf 14161436819) (lf 68723839311931) (lf 136355549880520) (lf 12885426211)) (node (lf 121506840682637) (lf 15638143177) (lf 138005018599635) (lf 16644595832)) (node (lf 1400973) (lf 132505178595529) (lf 1056879) (lf 1400973)))) (node (node (node (lf 1204359) (lf 97318524477583) (lf 5973385299) (lf 3260675)) (node (lf 113809185431691) (lf 101167352135830) (lf 14832730268) (lf 102264245534736)) (node (lf 12282159239) (lf 869298094524989600) (lf 68726792478797) (lf 11677958190)) (node (lf 105563922038928) (lf 6241787981) (lf 8121147447) (lf 15436054630))) (node (node (lf 11208351879) (lf 11216124826914795094032) (lf 16443416725) (lf 3326247)) (node (lf 114909770817677) (lf 136902151184567) (lf 860261) (lf 102264782405656)) (node (lf 119307280490633) (lf 1745091) (lf 7449731119) (lf 113262180548666)) (node (lf 127005338427527) (lf 61028331806735) (lf 136905641107641) (lf 127005338427527))) (node (node (lf 2885902347) (lf 63225610002451) (lf 122059885166742) (lf 3260741)) (node (lf 3422740499) (lf 138001260109995) (lf 1908841) (lf 105563585773596)) (node (lf 483355) (lf 1646665) (lf 1990771) (lf 136352327729216)) (node (lf 11745452171) (lf 5436465225) (lf 8255266875) (lf 11745452171))) (node (node (lf 112710479093899) (lf 31339772698647) (lf 6241738779) (lf 3309929)) (node (lf 117108525703317) (lf 68723839311901) (lf 4501501009324950700106) (lf 16107044899)) (node (lf 8117414157133615939732) (lf 1663051) (lf 1126034063570518226) (lf 126457662455886)) (node (lf 1941681) (lf 132505178546321) (lf 70376932425838) (lf 1941681)))) (node (node (node (lf 1597587) (lf 96768768688270) (lf 7852466261) (lf 3293449)) (node (lf 113811198697611) (lf 1515577) (lf 8590688336) (lf 113259361976336)) (node (lf 396330512580509704) (lf 106115221553312) (lf 15906726093) (lf 13087719478)) (node (lf 811043) (lf 14832738507) (lf 13798705064518622167094) (lf 15704490090))) (node (node (lf 13356032135) (lf 106114751783057) (lf 14564352151) (lf 3211569)) (node (lf 114910844559497) (lf 136352328261814) (lf 4353927054535982596166) (lf 113259898847256)) (node (lf 119309428007049) (lf 116561924391106) (lf 62129856716849) (lf 131953878499386)) (node (lf 126455515504774) (lf 495439394686681102) (lf 136905573990584) (lf 126455515504774))) (node (node (lf 13624254603) (lf 133603213631667) (lf 8120901705) (lf 3342667)) (node (lf 10134659219) (lf 1126003273486450858) (lf 108807751488355205353373736) (lf 126454307012636)) (node (lf 102265051635858) (lf 5436416009) (lf 4501537042520552914994) (lf 15436636262)) (node (lf 15771984011) (lf 7583965261) (lf 16846250171) (lf 15771984011))) (node (node (lf 13758505101) (lf 65424633258007) (lf 67075712827418) (lf 3277173)) (node (lf 1677910035) (lf 12685107357) (lf 130307900334283) (lf 100067235512366)) (node (lf 1745010702) (lf 99740291179273090748661770) (lf 1126033512673722546) (lf 136353267253326)) (node (lf 1062952877965000844) (lf 1080978823360086160) (lf 8658067569) (lf 1062952877965000844)))) (node (node (node (lf 1543626759) (lf 35737416622121) (lf 14832804051) (lf 3293463)) (node (lf 927837190414786698) (lf 66524279136281) (lf 106993846205060452603936802) (lf 131951059927056)) (node (lf 119307280507029) (lf 811075) (lf 7584211047) (lf 128655075131446)) (node (lf 30239724216359) (lf 15906513101) (lf 66528440164409) (lf 136355683172466))) (node (node (lf 84122371432583) (lf 16174817457) (lf 14967005383) (lf 3326259)) (node (lf 7674638247921714299016) (lf 549472143847866410) (lf 128108608643271) (lf 131951596797976)) (node (lf 7969822190145161576584) (lf 127007486189767) (lf 132507057660081) (lf 12885450816)) (node (lf 3825541159) (lf 122609573945487) (lf 8389615731) (lf 3825541159))) (node (node (lf 11476885643) (lf 133053122240658) (lf 16711885013) (lf 3342675)) (node (lf 12013723795) (lf 1126002723126591642) (lf 136905372803273) (lf 136349911810076)) (node (lf 414364153013288980) (lf 13490512009) (lf 138005152948403) (lf 16107724912)) (node (lf 129205167022219) (lf 7583965201) (lf 4722929499901061201980) (lf 129205167022219))) (node (node (lf 3154255887) (lf 531455546046693398) (lf 1024093) (lf 3252619)) (node (lf 3691175943) (lf 35738222010417) (lf 138004481532075) (lf 13087653934)) (node (lf 1745010702) (lf 129206509461643) (lf 112434528969722038816768052) (lf 16107044965)) (node (lf 61026184060943) (lf 7718199315) (lf 1056889) (lf 61026184060943))))) (node (node (node (node (lf 155655) (lf 495421800352890894) (lf 16309182611) (lf 3162371)) (node (lf 5301723143) (lf 101717107859607) (lf 8389369885) (lf 9663963152)) (node (lf 10268893319) (lf 106115557171377) (lf 1126029114627145898) (lf 131953073193006)) (node (lf 88521156264080) (lf 1679437) (lf 16645005524) (lf 131956831289446))) (node (node (lf 11208302727) (lf 35737416572945) (lf 14564368533) (lf 3309861)) (node (lf 88520417992841) (lf 66524816023577) (lf 133056343859394) (lf 10200834072)) (node (lf 101715631349909) (lf 11953940565911115726914) (lf 7449960495) (lf 105565599039546)) (node (lf 88859811120682653817520134) (lf 1695823) (lf 4722911483302723125304) (lf 88859811120682653817520134))) (node (node (lf 1138699) (lf 32439284441139) (lf 122060287918230) (lf 3178821)) (node (lf 1543675923) (lf 103916399648923) (lf 127558852821158) (lf 95667980976156)) (node (lf 3959660571) (lf 127007486173319) (lf 132506990543024) (lf 128655746220096)) (node (lf 10994736874783047434250) (lf 999912930287337614) (lf 1007731) (lf 10994736874783047434250))) (node (node (lf 9731940491) (lf 7852236853) (lf 136903762026649) (lf 3162467)) (node (lf 7748434236364146507923) (lf 68723570860085) (lf 1925227) (lf 13825064995)) (node (lf 121508719763613) (lf 14564270217) (lf 138005018599603) (lf 1015875)) (node (lf 1941675) (lf 114912858284177) (lf 1007735) (lf 1941675)))) (node (node (node (lf 1597575) (lf 96218744414351) (lf 6241820755) (lf 3293443)) (node (lf 96216999387271) (lf 828762948696850582) (lf 1827023) (lf 105562780467216)) (node (lf 819738705199775878) (lf 106115490054320) (lf 13429734148749317144652) (lf 102266795671606)) (node (lf 319523) (lf 7315529805) (lf 7986896999) (lf 131957099724906))) (node (node (lf 13355835527) (lf 12953460911) (lf 9003002018649834406036) (lf 3162411)) (node (lf 114910844559501) (lf 136901614297241) (lf 893029) (lf 105563317338136)) (node (lf 119309428007061) (lf 1679561) (lf 1974385) (lf 12483076154)) (node (lf 127005875298439) (lf 495439944778072134) (lf 136904835801273) (lf 127005875298439))) (node (node (lf 5033385995) (lf 92484965266054652776169490) (lf 1777753) (lf 3293509)) (node (lf 5570224147) (lf 138001260109979) (lf 66528037642343) (lf 13087506460)) (node (lf 102814874558611) (lf 5973286983) (lf 64329148424243) (lf 12885917760)) (node (lf 15772016811) (lf 7583965263) (lf 1007675) (lf 15772016811))) (node (node (lf 13758472331) (lf 65424767508519) (lf 67076383981642) (lf 3244397)) (node (lf 116558434312338) (lf 11658900734477227950108) (lf 4501501009324950700074) (lf 16241279011)) (node (lf 8117414157133615939724) (lf 5302231115) (lf 1126034063570518194) (lf 128656685744206)) (node (lf 1548429) (lf 1080978823360118984) (lf 2056415) (lf 1548429)))) (node (node (node (lf 106662426919046) (lf 96768768655502) (lf 5973385237) (lf 3162391)) (node (lf 113811198697607) (lf 35737953558569) (lf 8590655568) (lf 9664503824)) (node (lf 396347555212083220) (lf 581699) (lf 16175177933) (lf 113261912113206)) (node (lf 434211) (lf 15906480331) (lf 2039929) (lf 133057014022256))) (node (node (lf 7305658333200028598407) (lf 132504104607919) (lf 14967054535) (lf 3162419)) (node (lf 114910844690577) (lf 136351858475160) (lf 4353927054535982596134) (lf 10201374744)) (node (lf 7969714099905612644488) (lf 1630279) (lf 62129722499121) (lf 133053390143546)) (node (lf 126456052375686) (lf 114912858300615) (lf 1121530463204868280) (lf 126456052375686))) (node (node (lf 10403045515) (lf 133602945163411) (lf 5973286937) (lf 3244369)) (node (lf 10403094675) (lf 1126003273486450842) (lf 136905372803303) (lf 128653330300956)) (node (lf 102265051635850) (lf 14027399367) (lf 4501537041969656250418) (lf 15704342595)) (node (lf 102816082649227) (lf 5436448785) (lf 138004951548090) (lf 102816082649227))) (node (node (lf 13758603405) (lf 65424633159703) (lf 1810525) (lf 3309941)) (node (lf 1677910023) (lf 12953559197) (lf 130307900334251) (lf 102266258800686)) (node (lf 213014) (lf 129206509478091) (lf 2007157) (lf 13825441870)) (node (lf 1433647) (lf 1080978823225868432) (lf 1056893) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 62125695688745) (lf 16443416787) (lf 3178789)) (node (lf 927837190414786694) (lf 35737953542169) (lf 106994141352965631956762658) (lf 133050571571216)) (node (lf 88520954929289) (lf 1630403) (lf 7584211023) (lf 131953610063926)) (node (lf 56628003282983) (lf 14027432077) (lf 66528305946681) (lf 16241361010))) (node (node (lf 110510650499207) (lf 16174686353) (lf 14967005335) (lf 3211577)) (node (lf 7674638256168252850316) (lf 549472143847866394) (lf 128108608643239) (lf 133051108442136)) (node (lf 7969822190145161560200) (lf 15503794375) (lf 132506789224625) (lf 13087801408)) (node (lf 1400875) (lf 999913480378728646) (lf 8389615723) (lf 1400875))) (node (node (lf 13624369291) (lf 133053390676114) (lf 14564368537) (lf 3178841)) (node (lf 14161207443) (lf 1548349) (lf 136355549880550) (lf 10469998620)) (node (lf 414364153013288972) (lf 14564335817) (lf 134706483716307) (lf 16241279043)) (node (lf 1053944579064422538) (lf 101553901283135817486237712) (lf 4722929499900524331068) (lf 1053944579064422538))) (node (node (lf 5301739535) (lf 531455546046595094) (lf 761885) (lf 3187075)) (node (lf 10256632912558071889926) (lf 576496490458316848) (lf 1126029664987136202) (lf 113261375242286)) (node (lf 88521223381137) (lf 1053955576194228418) (lf 112434676543674628493180980) (lf 16241279077)) (node (lf 216198623455920142) (lf 12470512450370236071954) (lf 8658034753) (lf 216198623455920142))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318524510375) (lf 1089987672217763986) (lf 3187075)) (node (lf 5301985295) (lf 100617327796375) (lf 14832795852) (lf 95667175669776)) (node (lf 12282175639) (lf 106115557171361) (lf 1941613) (lf 133052584837166)) (node (lf 105563922071704) (lf 5436448843) (lf 8121147507) (lf 133056342933606))) (node (node (lf 13355786375) (lf 62126769446953) (lf 16443482325) (lf 3326245)) (node (lf 114908697059465) (lf 94300641405253634983526424) (lf 133056612294850) (lf 95667712540696)) (node (lf 119307817394325) (lf 1646787) (lf 7449927759) (lf 12482797626)) (node (lf 100617059360903) (lf 61028331806795) (lf 136905641238745) (lf 100617059360903))) (node (node (lf 2885804043) (lf 63225610018867) (lf 118761350283414) (lf 3195205)) (node (lf 1812111379) (lf 138001394393267) (lf 127558852591782) (lf 100066027552796)) (node (lf 221203) (lf 15503777927) (lf 132506722107568) (lf 131954281152576)) (node (lf 10994736881380117200906) (lf 1712209) (lf 8255332411) (lf 10994736881380117200906))) (node (node (lf 112709673787531) (lf 1499191) (lf 136903761928345) (lf 3309923)) (node (lf 46730922074131) (lf 68723570860061) (lf 61030211084363) (lf 15435874339)) (node (lf 6936696433977169445004) (lf 15638012041) (lf 138005018468531) (lf 1597564)) (node (lf 1548465) (lf 132505178595473) (lf 1007727) (lf 1548465)))) (node (node (node (lf 1204363) (lf 792729753094504590) (lf 7852433491) (lf 3326211)) (node (lf 113809185431687) (lf 101167352037526) (lf 70374918914128) (lf 9664225296)) (node (lf 1253401) (lf 106115490054304) (lf 132507057873101) (lf 105565330604086)) (node (lf 352291) (lf 5436448781) (lf 7986896951) (lf 133056611369066))) (node (node (lf 11208417415) (lf 11879702673) (lf 14967054547) (lf 3244331)) (node (lf 97317584773257) (lf 136902151184537) (lf 958565) (lf 10201096216)) (node (lf 101715631349897) (lf 1745097) (lf 62129856946257) (lf 126456320278586)) (node (lf 100067236438150) (lf 495439944778072078) (lf 136905574121688) (lf 100067236438150))) (node (node (lf 9597722763) (lf 92487031301390908245950482) (lf 8120901717) (lf 3342661)) (node (lf 5570256915) (lf 138001260044443) (lf 66527500755017) (lf 113260167282716)) (node (lf 102814874558603) (lf 7047028807) (lf 4501537042520553046098) (lf 13825065027)) (node (lf 12550758539) (lf 5436465169) (lf 16846315755) (lf 12550758539))) (node (node (lf 10537279629) (lf 65424767508503) (lf 67076383981594) (lf 3309933)) (node (lf 116558702747794) (lf 12953559227) (lf 4501501009324950503466) (lf 16643981347)) (node (lf 8117414155484147122316) (lf 7181295691) (lf 1126034063570387122) (lf 131955220676686)) (node (lf 1941693) (lf 941365585509941392) (lf 2048222) (lf 1941693)))) (node (node (node (lf 1105927) (lf 96218677297294) (lf 6241820693) (lf 3211543)) (node (lf 783705509597364358) (lf 35737953558553) (lf 1859683) (lf 126453501706256)) (node (lf 396347555212083208) (lf 614467) (lf 131957302051020) (lf 12214640694)) (node (lf 1315106070263562274) (lf 13758980237) (lf 66528440393817) (lf 136355548954736))) (node (node (lf 1122313) (lf 132503030849681) (lf 14967054487) (lf 3277107)) (node (lf 6493974569610265067656) (lf 136352328261784) (lf 4353927054535982366758) (lf 126454038577176)) (node (lf 7969822190145161576596) (lf 12027736542807803314182) (lf 132507057856721) (lf 136351925076026)) (node (lf 1035927981531652230) (lf 114912858300559) (lf 136904768684216) (lf 1035927981531652230))) (node (node (lf 11476787339) (lf 133603213598867) (lf 8120901657) (lf 3162451)) (node (lf 12013707411) (lf 1126003273486385306) (lf 132506789404873) (lf 131951865233436)) (node (lf 102264984453258) (lf 14564270279) (lf 138005152948451) (lf 15705071722)) (node (lf 129205167055019) (lf 7583965257) (lf 4722929499901061333084) (lf 129205167055019))) (node (node (lf 1171471) (lf 252231819058266134) (lf 761941) (lf 3342709)) (node (lf 3691192343) (lf 105565801365660) (lf 138004481728715) (lf 105564793733166)) (node (lf 213006) (lf 113813212455051) (lf 68727597867123) (lf 15435874405)) (node (lf 26941189349391) (lf 1728595) (lf 8658067521) (lf 26941189349391)))) (node (node (node (lf 4764917767) (lf 35737416622097) (lf 14295916693) (lf 3195173)) (node (lf 927837190347636870) (lf 66524816023605) (lf 106994141370980030466244642) (lf 136349106503696)) (node (lf 101715631349911) (lf 1663171) (lf 7584210991) (lf 133053121708086)) (node (lf 30239724199943) (lf 15906611405) (lf 4722911483303528562776) (lf 16644014200))) (node (node (lf 110511187435657) (lf 132504104607889) (lf 14161600663) (lf 3277117)) (node (lf 7674638256168252850312) (lf 549472143847800858) (lf 128108608413863) (lf 136349643374616)) (node (lf 1269787) (lf 13490512007) (lf 132506990739664) (lf 113262583201856)) (node (lf 58827831894059) (lf 936862535504150670) (lf 1024123) (lf 58827831894059))) (node (node (lf 13624500363) (lf 3825639475) (lf 16711885001) (lf 3211609)) (node (lf 12013756563) (lf 35738222026805) (lf 131957033582792) (lf 12214255651)) (node (lf 121506840682651) (lf 15638077641) (lf 134706483716275) (lf 16241942642)) (node (lf 1450155) (lf 132505178595533) (lf 1056891) (lf 1450155))) (node (node (lf 3154239499) (lf 531454995955236886) (lf 8389369885) (lf 3219847)) (node (lf 100615582834835) (lf 70373106745400) (lf 1126029664987136170) (lf 11677769774)) (node (lf 106113677893785) (lf 927853687049044106) (lf 136905641320661) (lf 16643981413)) (node (lf 495422350444281894) (lf 16309199059) (lf 1056881) (lf 495422350444281894))))) (node (node (node (node (lf 1138823) (lf 97318524510351) (lf 1744981) (lf 3195139)) (node (lf 96216999387275) (lf 101167352135846) (lf 14832795804) (lf 100065222246416)) (node (lf 12282159251) (lf 106115288670369) (lf 68727060930667) (lf 136351119769646)) (node (lf 105563922071696) (lf 6241755211) (lf 8121147495) (lf 136354877866086))) (node (node (lf 10134610055) (lf 62126769446929) (lf 14832803989) (lf 3162407)) (node (lf 114909770817679) (lf 106115288719513) (lf 827491) (lf 100065759117336)) (node (lf 101715094446217) (lf 1679555) (lf 7449927727) (lf 13087752250)) (node (lf 127005875364007) (lf 44535523139599) (lf 136905641238713) (lf 127005875364007))) (node (node (lf 5033287691) (lf 63225878470707) (lf 122060287819926) (lf 3227973)) (node (lf 1812127763) (lf 102816351084699) (lf 127008761233574) (lf 102265050841116)) (node (lf 221195) (lf 8486430125394151096454) (lf 1085497268139327664) (lf 133053792796736)) (node (lf 12550791339) (lf 5436465229) (lf 1007723) (lf 12550791339))) (node (node (lf 10537246859) (lf 31339772796951) (lf 1117012018828214424) (lf 3342691)) (node (lf 86321931657363) (lf 68723839311925) (lf 61030076604459) (lf 15704342563)) (node (lf 8117288054694580748428) (lf 8560262142083443769480) (lf 133605898215603) (lf 13825253454)) (node (lf 1450125) (lf 132505178579089) (lf 974959) (lf 1450125)))) (node (node (node (lf 1597579) (lf 96768768688294) (lf 6241853525) (lf 3350935)) (node (lf 113811198713999) (lf 100617260679318) (lf 8590688344) (lf 13087408144)) (node (lf 48932092846103) (lf 106115489988768) (lf 16175177963) (lf 12214362166)) (node (lf 417827) (lf 14027432139) (lf 7986798647) (lf 136355146301546))) (node (node (lf 13355901063) (lf 16174686383) (lf 14564352199) (lf 3326251)) (node (lf 114909770817673) (lf 105565532897432) (lf 1892455) (lf 13087473688)) (node (lf 119309428072601) (lf 1745101) (lf 62129856946225) (lf 128655343566906)) (node (lf 126456052433063) (lf 495439944778039310) (lf 136905574121656) (lf 126456052433063))) (node (node (lf 10403029131) (lf 102816619585683) (lf 5973385241) (lf 3162439)) (node (lf 5570453523) (lf 846779546229620890) (lf 66527500754985) (lf 10469810204)) (node (lf 85772310036618) (lf 5973352521) (lf 4501537042520553046066) (lf 13826023502)) (node (lf 15772115115) (lf 62127843434513) (lf 16846315707) (lf 15772115115))) (node (node (lf 112710479126669) (lf 65424633258023) (lf 67076383916058) (lf 3285391)) (node (lf 1237015) (lf 106115557187741) (lf 4501501008774590709802) (lf 1015843)) (node (lf 8117414157133615890572) (lf 5302214667) (lf 1099011914909499570) (lf 133054732320846)) (node (lf 1941645) (lf 1080978823360118928) (lf 8658067577) (lf 1941645)))) (node (node (node (lf 1006706695) (lf 1450033) (lf 14564368595) (lf 3277079)) (node (lf 927820697673220230) (lf 66524816023607) (lf 63229100089443) (lf 128652524994576)) (node (lf 101715094462613) (lf 680003) (lf 7584211051) (lf 126456051843126)) (node (lf 1368103) (lf 14832771277) (lf 66528440393785) (lf 16107143280))) (node (node (lf 9740205152083120300038) (lf 12953460881) (lf 14564253847) (lf 3309875)) (node (lf 7674566190327676371080) (lf 1531963) (lf 4353927053985891008550) (lf 128653061865496)) (node (lf 7969822186296669536392) (lf 13893181639) (lf 132507057856689) (lf 12483264570)) (node (lf 3288670247) (lf 114912858267791) (lf 2056315) (lf 3288670247))) (node (node (lf 13624270987) (lf 102266796662930) (lf 12691900403601361141784) (lf 3277139)) (node (lf 10403111059) (lf 9224218816401005428890) (lf 136904835915977) (lf 133051376877596)) (node (lf 1286173) (lf 15638012103) (lf 138005152948435) (lf 16107044931)) (node (lf 129204361715851) (lf 5436416017) (lf 4722929499901061333052) (lf 129204361715851))) (node (node (lf 1140973579) (lf 531455546046693414) (lf 761933) (lf 3162487)) (node (lf 3691175955) (lf 1581121) (lf 138004481728683) (lf 11677491246)) (node (lf 180238) (lf 129206375243915) (lf 68727329415221) (lf 15704342629)) (node (lf 26941189316623) (lf 7718215763) (lf 8658034801) (lf 26941189316623)))) (node (node (node (lf 9597689991) (lf 62126769446959) (lf 14832836821) (lf 3227941)) (node (lf 1187857) (lf 35737953443865) (lf 133606435250403) (lf 9664692240)) (node (lf 119307817394327) (lf 1728707) (lf 7449960551) (lf 136351656640566)) (node (lf 56628540203047) (lf 14832738445) (lf 4722911483303528562744) (lf 56628540203047))) (node (node (lf 109960827576454) (lf 1080969475564880016) (lf 14966907031) (lf 3326269)) (node (lf 7674638256168252833928) (lf 549471593488007194) (lf 127008828350631) (lf 10201563160)) (node (lf 3959660571) (lf 15503843527) (lf 132506990739632) (lf 12885729344)) (node (lf 58827026554891) (lf 999913480378728590) (lf 8389615675) (lf 58827026554891))) (node (node (lf 7453250302387237781643) (lf 7852171315) (lf 14564270233) (lf 3277145)) (node (lf 14161240211) (lf 35738222026781) (lf 136355080093896) (lf 12482723875)) (node (lf 103914654638221) (lf 14027399305) (lf 134706483585203) (lf 16643981379)) (node (lf 1548459) (lf 114912858316945) (lf 1056887) (lf 1548459))) (node (node (lf 5301723147) (lf 101717107957927) (lf 8389369941) (lf 83572547584016)) (node (lf 10268893331) (lf 70373106745392) (lf 1062978719843958954) (lf 126455514972206)) (node (lf 106113677893777) (lf 1053954476615417994) (lf 16645005554) (lf 1015909)) (node (lf 495422350444281870) (lf 14295916691) (lf 8657969217) (lf 495422350444281870))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e7e11082270de9 0x1e7c342821f0d15 0xf2c28d83aa8f3f 0x146428d87688f43) (w 0xc4c18c84b08f47 0x1e961ad83308963 0x1e9e1e18353077d 0x1ea63c1851d0dfd)) (q (w 0x1ea428c85270e05 0x1eae10e83008f53 0x5ca3d6c4550d69 0x1ec639a87af8292) (w 0x1ece3ca84550d71 0xefa3dac0550129 0x1eb43c347b787be 0x1ee61ad84668f5b))) (q (q (w 0xcc23ddc49f0981 0x52439647bd88be 0x1f062e585e88f7f 0x1f0e3c183d90d29) (w 0xa223e2c29704ed 0x9c1e047c78522 0x1f2e1c787a48f93 0xf8c19847cd8782)) (q (w 0xe8419847cf87be 0x1f4e0ea82148fa3 0xb523eac19f03f9 0x69414647d78376) (w 0xf1424947d98202 0x1f7610f83008fb7 0xa223efc2df0da9 0x3bc14447e181fa)))) (q (q (q (w 0x1f961ec84928fc7 0x1e0a3f3c103088d 0x5d23f4c5170a3e 0x1f341e147eb8292) (w 0x161c2c487168f9b 0x1c7c2c787868fdb 0x6f40ff47ed8fda 0x1fc612a80128fdf)) (q (w 0x137a319c67b0c65 0x7f23f9c357097a 0xe6429f47f5843e 0x8c02047f78a8a) (w 0xd4c1ad84468ff3 0x1ff626584b48ff7 0xd4c1a383dd0661 0x84402b85008fff))) (q (q (w 0x200e07a81769003 0x17cc402c2e105f9 0x20260d384c2900f 0x1c343a0880b89a6) (w 0x20363a487450dea 0x1cda407c4610b69 0x4a408c74b05de 0x1cda409c14b029a)) (q (w 0x1d9400948158b7a 0x206639d8012902f 0xc4240dc7270025 0x193240ec30d03ca) (w 0x207e31283230c1e 0x1ef2410c33f0775 0x69c10747bd88b6 0x54c00681509047))))) (q (q (q (q (w 0x54e12082ba82a3 0x20963b885890e25 0x842413c7110025 0x8ac18748298392) (w 0x20b60d3828e9057 0x1762417c4610b61 0x190c19148318b72 0x1d1428d873c9067)) (q (w 0x6543078624906b 0x189602982148c1f 0xb4406e827f0026 0xb4241bc1c705aa) (w 0x20e6176830b03ba 0x20ee169805905a1 0x20f618d831f0891 0x20fe2e881d50a01))) (q (q (w 0x21063a485850e8d 0x210e38685890e91 0x13f2422c2330615 0x134c3cb4847893e) (w 0xcfc1e048498f12 0x213619b83c09097 0x213e30085f90e91 0x214637f84d30e05)) (q (w 0x252429c239061d 0x21561e083bb00ae 0x215e2e385cb0e5d 0x85242cc1a70989) (w 0xb7c36d485b834e 0x16e42f4485d85c2 0x1b4c174879090bf 0x1bd4294873c90c3)))) (q (q (q (w 0xc6c19084c690c7 0x74c31282d490cb 0x1be400946258bd6 0x21a641e801290cf) (w 0x842435c74f0025 0x21be048886d83a6 0x1fda438c7ff0a89 0x144427f4873845e)) (q (w 0x110a43ac3730396 0x21e622d887787fe 0x150c29f835d09bd 0x147c28c878a90f7) (w 0x21fe2ac825a90fb 0x22062fe85f90f29 0x220e07e824f0511 0x22161ad83610a89))) (q (q (w 0xf0c1ad838f07e5 0x148c38148878782 0x145c38048898f16 0x1292444c8890a3a) (w 0x222e007805b0a02 0x22361f084d506cd 0x223e0ef81ed0a01 0x2246196832f07e5)) (q (w 0xf02449c5750b41 0xba417e48958686 0x22660de82bc912f 0x91c15d489b85ca) (w 0x120c1748830913b 0x228628385d4913f 0x176a451c21703fd 0x6ec10148a585ca)))))) (q (q (q (q (q (w 0x22a60de8202914f 0x186c455c67b0c05 0x6fc456c195000a 0x22c607a827a915f) (w 0x20c2459c2170401 0x180c00248b585ca 0x141c2ed46038c0a 0x22de01783c08c0b)) (q (w 0xaf22ebc5730bad 0xbf245cc2110376 0x85c17f48bb85b6 0x22fe1208278917b) (w 0xc02460c19704f5 0xa5c35e48c3842e 0x6f438348c5852a 0xa5c37a48c78e6a))) (q (q (w 0xb6c3eb48c98de2 0x232e1f083308faf 0x140a466c19f0405 0x140a467c05900b6) (w 0x802468c05500ae 0xa5c18048d3833e 0x235e0cf827691ab 0x23660cb81bb0429)) (q (w 0x9da46dc1d50421 0x91c2a948dd848e 0x238607a827891bf 0x79410848e38532) (w 0xfd42a948e583be 0x239e16d82fe8aa7 0x1952474c5050a79 0x1dca32ac6430cf6)))) (q (q (q (w 0x87434c48eb8aea 0x7cc10f88ed8e06 0x23b63cf88ec91df 0x111a478c2990e91) (w 0xcfc1e148f3866e 0x23de17286c891eb 0x23e601680310891 0xeea47dc41f0661)) (q (w 0xc422348fd866e 0x137c29e48ff805a 0x240e1a084489203 0x1c8a482c5050ba9) (w 0x10641984907837a 0x242e2c085ac9213 0x1102486c29104f1 0x13742d6490f8766))) (q (q (w 0x244e0d8828e9223 0x190a357c6af0025 0x190e19180051156 0x19c455c2f302c9) (w 0x245e159830c922b 0xb6248cc251051d 0xbb416a491b84a2 0x207e40f8194923b)) (q (w 0x176248fc1e50619 0x11f42ed49218ae6 0x17cc300874a9247 0x121c1978488924b) (w 0x9440e782d8890f 0x1f9e3de87e68913 0x4a493c4250ad1 0x15c2494c1070212))))) (q (q (q (q (w 0xaea495c5cf04a2 0x16142f4492d85c2 0x24c62f985e8925f 0xdbe1b5836f0c85) (w 0x24ce1ae83530989 0x225a49ac49f0ad1 0x17ec17e48978bea 0x24e61e583ac926f)) (q (w 0x141c274493b8a36 0x102274c5bb0a2e 0x1512012c02506b2 0x5f4186493d89a6) (w 0x25060a4846e927f 0x171c1b6814108dd 0x15140f4853c9287 0x251e1b684ee928b))) (q (q (w 0x6a44a4c1c90025 0x14fc28983309297 0x1ec0ba494d910a 0x254609f8172929f) (w 0x1024a9c5cf0bd9 0x255605f80bb003e 0x255e245833f0891 0x25662de847908dd)) (q (w 0x256e1e0802910a9 0x257602d8053077d 0xdc430686410ca1 0x161c2f44371800a) (w 0x257e128856a8ca3 0x15f44b0c50f09c1 0x9fc2d8896092c7 0x258c2b4856b082e)))) (q (q (q (w 0x11c24b0c5cd0662 0x122437985cb0292 0x15a24b2c5cd07ea 0x135c4b289678b06) (w 0x131c0d68961065a 0x127c2e686f90982 0x11e42de85d492c3 0x15f438387090bf2)) (q (w 0xcec2b483310ae6 0x16c28289610872 0x140c27e836906ee 0x258624f85cd0df2) (w 0x25842b881d904ad 0x259600685cd093e 0x3d4222845b0d49 0xa6408a496981de))) (q (q (w 0x1bc44b486a508aa 0x25b6120856c92d7 0x17a4b7c88f0619 0x17342b884f300c6) (w 0x1a144b788c9117e 0x16242e6807500f6 0x111408d81770de2 0xd437d896b08b6)) (q (w 0x1be44b2834712d2 0x22fc2b640358de2 0x17342228421117f 0x15cc4b648c981ea) (w 0x3408588c892d7 0x1bc435282990b12 0x25b60a081729193 0x25c6074896f8d86))))))) (q (q (q (q (q (q (w 0x25c409d817b12dd 0x59c21288be92e3 0x45c08e896f00c2 0x16242e689710522) (w 0xf341d648bf8de2 0x1ec0bb496f80f6 0x1114090803492e3 0x25941a388c908b6)) (q (w 0x25c434240358df2 0x11144b48035117e 0xd1c46486f108b6 0xd637d86f912ca) (w 0x2442090c4590889 0x15f422c88bf8a1e 0x25ce2f787089193 0x259446480350e0d))) (q (q (w 0x25d623c8708806b 0x17cc3844977891e 0xd6245803492f3 0x1c224bdc96902e5) (w 0x25ec378497d8b7a 0x1be41a38035027a 0x232201ac9650916 0x23262e6857d126a)) (q (w 0x1d4361806100bd 0x253c0ba847b0d0a 0x15a40a484f3091e 0x111424484210de6) (w 0x122624586fb0b9a 0x24d62e681d91235 0x3bc222844b0911 0x24d4379814902e6)))) (q (q (q (w 0x122c01a86f9068e 0x25960e889608913 0x1bca4bdc3c90925 0x10842b682510f82) (w 0x123a3e0c0ef088a 0x1f040b9497f88aa 0x1bec29285870b9a 0xd1c244813d0916)) (q (w 0x1be424588c90e0e 0xd601a89650dfe 0xd2244c479091d 0x16f42f4403592f2) (w 0x25cc464c5870f83 0x15f429287070e12 0x1bec4b085690dfe 0xd41bc805d09e2))) (q (q (w 0x13cc16c40358b9a 0x4f42e687f10ae2 0x25a43d781730de6 0x1be401a848b068e) (w 0x259623c85d492c3 0x17344b4c1e30a05 0x24a41a384449303 0x15b421089838916)) (q (w 0x127c4b086f104a6 0xd400985cd1302 0x16fc4b249618df2 0x260629285e892cb) (w 0x1c24379897312c9 0x15cc2be87f10e0e 0x258427885690ae2 0x14142e686f9006a))))) (q (q (q (q (w 0x22fc2258976806b 0xbbc49f48bf8afa 0x25964be85e892c3 0x25de37d85250b0e) (w 0x17a2326c64d0645 0x122c4bb49858b7e 0x22fe37f88bf0e0e 0x258c26080310985)) (q (w 0x258e2e6849f0ad2 0xd44b18979117d 0x22fe2e685ec806b 0xf142484035806a) (w 0x25de29a85ac92c7 0x1fc24c3c4790919 0xbc221498983b2 0x524496498b8882))) (q (q (w 0xefc01583ba931b 0x26461e2848c931f 0x11024c9c0270785 0x12324cac98b068e) (w 0xb40d849978896 0x12324ccc2870512 0x1444198499b8796 0xd637c8035133b)) (q (w 0x11b24cfc2e10571 0xda423549a18292 0x1be41fe899c9347 0x17c43844035806a) (w 0x26961fe8330933b 0xc8a4d3c0db0511 0x16542ea46478c8e 0x26ae1a184c69353)))) (q (q (q (w 0x16b24d6c4e10981 0x11e423549af89a6 0x26ce09e846c9363 0x1bca4dac2a90519) (w 0x16a414449b78292 0x52415f49b98ada 0x9044c486f31377 0x1be41a384451372)) (q (w 0x1bc42f1848b0b9a 0x26f60dd86ff0b1e 0x24644dc80310889 0xaa437a49bf84a2) (w 0xaf412082e10512 0x26fc3798149057e 0x1bc42f185cd137a 0x26f60dd86ff0b1e))) (q (q (w 0x14044de81d11251 0x1bc401a85cd0df2 0x26e24e0c6ff0b1e 0x24a44c1801304a6) (w 0x26fc4a086f29307 0xda41bb89291306 0x173437c84791382 0x1bfc2c786f10bc6)) (q (w 0x3d40b949838e12 0x22fc4c189649373 0x25963d486f90662 0x25924c1c4dd0b69) (w 0x119a4b2c703133a 0x26762208449020a 0x1672325c64b0645 0x132e26585870bee)))))) (q (q (q (q (q (w 0x26fe2c385f70f81 0x1bfa4e0c5830ad9 0x1c0c3848707137e 0x150a4b2c9650f52) (w 0x7742a149bf87ce 0xf744e2c5011387 0xcc44b285cd06e6 0xeb24e3c0350df2)) (q (w 0xda44b749c980f6 0x77411d85010d0a 0x7644db49cb8a86 0x1ec077892902e2) (w 0xf9c2808685137a 0x163c37889cb071e 0xcc44b287090b9a 0x1bec29280350df2))) (q (q (w 0x1f0445f86ff138e 0x1bec29287090be6 0x1242494c6ff138e 0x1c1c2fc89b788f2) (w 0x24a448083c50e12 0x123a494c965006a 0x195419149658896 0x1404003837c8cab)) (q (w 0xa0409089bd068e 0x1be43e0858f0de2 0x11642d8832f006a 0x1734494857d0ada) (w 0x22fc24586fb0a4a 0x172c4a041218dfe 0x1c242f981209253 0x25064b185428243)))) (q (q (q (w 0x26f62e5814308dd 0x13f427d805d06f9 0x1bfc29288c8938f 0x1bec38389730e12) (w 0x48609088bf0916 0xdf2464c2410571 0x25ce197805d0df2 0x17b24e5c33f0881)) (q (w 0x211c4b989cd8916 0x173401a849f09f6 0xccc3d049738242 0x1bcc4cf86f48f43) (w 0x169c0ee81cf0616 0x6b24cfc2410376 0x130c018801304a6 0x259c2de899f0982))) (q (q (w 0x1740ef85690e12 0x1be44b988470ae2 0x173401a849f09f6 0x134c29e41218242) (w 0x267e2f885e892e7 0xeba49bc2a3126d 0xa5418049cf8666 0xa24016828693a3)) (q (w 0x275615485b093a7 0x3b2251c3210945 0xc7c20249d781aa 0xdf618e837c880b) (w 0xdfa1a3c31b068d 0xc741bd437f863a 0xe0618e838086f7 0x20823e5c31d0f95))))) (q (q (q (q (w 0xbdc47648218916 0x211e2e6884691db 0x15ea0e1c18d0385 0x1804249457b895a) (w 0xc4e189833493b3 0x13420e2c18d0389 0x12b42bc43358952 0x9360c7824c89a3)) (q (w 0x142a0c7c18f0495 0xc5c1fd424b8956 0x7060c681c087f7 0x126a0d1c18b0345) (w 0x64424c449b8322 0x12760c8849c8933 0x2232285c0ff10f1 0x122c48145798672))) (q (q (w 0x22362fe87e490f3 0x226a3ffc31b0ffd 0x16f4498489b8b7e 0xdc618a83709207) (w 0xdba457c18d115d 0x16f4235436f862a 0x276e300848e9263 0x1232496c5bf1259)) (q (w 0xc6c43849dd8bfa 0x277e2fa885e90e3 0x12305c60b0009 0x181c002460d8c1a) (w 0x1630480048c0f 0x652304c61b0329 0x187c0ca461b8c3a 0x187e31081948c3b)))) (q (q (q (w 0xc8a0cac6230329 0x192419146218c8a 0x164633b85908647 0x193a311c67b0cc5) (w 0x19ec30946458cf6 0x189e33d86268c27 0x1642315c67b0c55 0x19f430345918cf6)) (q (w 0x186e33e861a8c0f 0x1872310c67d0c41 0x19e4323461d8cf2 0x1633780048c8f) (w 0xc8a30fc66f0c3d 0x198430843238cde 0x186633086188c23 0x192a305c6610c15))) (q (q (w 0x190431446498cc2 0x18be320862e8c53 0x18fa31cc6410c71 0x1904306463f8c82) (w 0x126e18c849a8c1b 0x127224cc3190931 0x129c24d43198632 0x126625384988937)) (q (w 0x128218cc4a70631 0xc84009449d8642 0x192e3a880128c83 0x4a327c75d0025) (w 0x1b2c00946618eb2 0x19be3b080128cc7 0x4a33bc7550025 0x16243e246798d1e)))))))) (q (q (q (q (q (q (q (w 0x19f602c888a8cf7 0x26a2365c5f30911 0x269409047c58bee 0x154433488b8df2) (w 0x147c2f449a5877e 0x7a426f85449353 0xa0412b49e19202 0x279606c844293c7)) (q (w 0x150a4f3c5c70bd1 0x27ae18389e9873a 0x133e26684cf103d 0x27b600480db1225) (w 0x27be16c81df05a5 0xb8417f49f181be 0x27d61b6847093e7 0x15c2493c419124d))) (q (q (w 0x13a24fbc56b0836 0x14844f349f986da 0x27ee44485e893cf 0xdfa4fec5210bd1) (w 0xf041dd89ff80ae 0x248e17289229403 0x26ba501c47d1251 0xbcc1874a058afa)) (q (w 0x282623e8942940f 0xa32505c3cf1391 0x208437d4a0d8356 0x15b2507c36906da) (w 0x134c4a24a1187ea 0x1f1e12087c69427 0x285626988bd0a89 0x285e083810910cd)))) (q (q (q (w 0xdba50cc3450891 0x2414480436f87f2 0x153250dc5750b86 0xdb4498454d892a) (w 0x28762c685e89263 0x287e2ed85050a85 0x17a2510c14308d9 0x15d444f4a238b86)) (q (w 0x289e28d85e8944b 0x19b2514c0290025 0x219a336c24b0c92 0x15d42654a2b80ae) (w 0x28b62e085e88997 0x289a517c2910601 0x28ce3838a318b0a 0xeaa51ac5c50bd1))) (q (q (w 0x22d251bc52106da 0xbb418748b588fa 0x1c0a51dc2391473 0x28bc2d84a3d944e) (w 0x29061fa8442947f 0x16c2521c50f0a7d 0x11f42364a458ae6 0x3844f64a478282)) (q (w 0x292612082d293db 0x3aa525c5c308d5 0x29360b7816b01a6 0xfea527c02b0891) (w 0x268c27d46558caa 0x266e4cd87029347 0x268a528c3f508d5 0x268e090849f07ea))))) (q (q (q (q (w 0x1752529c42d0bd9 0x141401a87050aea 0x295e2de8a3c94ab 0x17b452cc4391359) (w 0x295c2c386ff093e 0x1c0451887050242 0x28c638185bd0e0e 0x11ac19983f50881)) (q (w 0x110406d840494af 0x92c2ea4a5b888e 0x191c33587090aea 0x1bdc37e8491078e) (w 0x92e383844d08a2 0x19ae19d84d50981 0x92a52ec0830c19 0x1c1c519858513fa))) (q (q (w 0x175426488e88497 0x161438485750b3a 0x1c1c125848d078a 0x11b2125ca330e06) (w 0x4140d648e987ea 0x297e11e830e9467 0x1302125c9750495 0xcac4e34a618676)) (q (w 0x1c042e6849f1462 0x1f1437f85050a0e 0x1be43848a3d0b0e 0x92c38287070746) (w 0x127c3354a318e06 0x33606683fa947b 0x1494531c9030e11 0x1c1401a8a3d0dfe)))) (q (q (q (w 0x14fa4fec9fd0e02 0x1a12532c54306ba 0xf141e685430476 0x28c44fe849114cf) (w 0x175438449fd8496 0x6ac2634a698a0a 0xddc2018867068a 0x28f427d89c70242)) (q (w 0x29ae37c85cd093e 0x195c4ac80cd08d5 0x1bf42ea85090646 0x1c04384836d0dee) (w 0x1bfc3788a6914d6 0x27f42c385890b2a 0x1c1422684510746 0x33651887070496))) (q (q (w 0x123a125c23d0a89 0x127c27d40cd819a 0x1bde08284468a13 0x2862066c9750199) (w 0x16dc2f646fd8212 0x28664eb813693fb 0x28c626383570985 0x124a4eec3cb13b9)) (q (w 0xe444e34a698796 0x111a4e3c49f0a12 0x96416c4a6b868a 0x29be0a682d494db) (w 0x3fc4334a7183b2 0x25f40664a738206 0x25f62e885ec819b 0x27c22cdc59b0bb1)))))) (q (q (q (q (q (w 0x73c28149f181c2 0x29de0e782d494eb 0xcec52d4a7985da 0xfd42a84a7b865a) (w 0x29f607781768aa3 0xeb253fc251050d 0x120c2484a8186da 0x2a16196890a9507)) (q (w 0xc42543c29105f9 0x25a427d4a89847a 0x28564b18a149517 0x70e30e862d0385) (w 0x111a30ec3cb0921 0x162c4c0462d867a 0x2a36154830a9303 0x6b2547c23d0a85))) (q (q (w 0x2a4626184c10062 0x16c2549c25b051d 0x4f40ba4a958896 0x2a6620b87ca952f) (w 0x14fc29e823b07d9 0x2a7626c83309537 0x2a7e22e84590661 0x1302550c44b13b1)) (q (w 0x135c5304aa389ae 0x2a960848a6a94c3 0x119623284630661 0x242a553c2ad0621) (w 0x134c4d78aa9884a 0x107c1cb87a49557 0xcb426c890a8f4b 0x2abe15685b4955b)))) (q (q (q (w 0x16d422384bd0519 0x37412c4ab1820a 0x242a559c2d105aa 0x1c1255ac32d06ba) (w 0x241454d4ab79446 0x26bc4858573065e 0xa3a482c70909a6 0x2ab44824a9b849e)) (q (w 0x146c37f8703120b 0x241255cc3a30a4a 0x170c38484790746 0x1112482c0cd0e0a) (w 0x16c4146841b097a 0x2aee15581050b6a 0x1c0c55ec3cb136d 0x1f02482c9050e12))) (q (q (w 0x241437f8abf8b16 0x1c142e180cd1572 0x2602482c70908f2 0xda452549818b86) (w 0x26ce23989b29497 0x2146292851b10a1 0xdba55cc149129d 0x134c4cd436f87ee)) (q (w 0x241406684790896 0x1bd422589da9337 0xf3438186850496 0x266c24683c50796) (w 0x1c24482844b08f2 0x214642885e8920b 0x1c1448289810dfd 0x4842e68a52920b))))) (q (q (q (q (w 0x260648280cd08ba 0x178c26b80351345 0x266e38484790b9a 0x11124d1c1d1142d) (w 0x1bca529c12106ae 0xfd42368149039e 0x285a4d1c9a314a6 0x52452986f3126a)) (q (w 0x11ac23783f5027a 0x268c2804a538bc6 0x17342f18a5306d2 0x294e2f1846a9347) (w 0xd426c861d0e05 0x1bc438484791346 0x26044cd86ff0b1e 0xb424cdc0cd120a))) (q (q (w 0xb843798251039e 0xaa437a85d905b6 0x127c54849a38b9a 0x268c378858f0dfe) (w 0x178c2d685b50ae6 0x241406684791336 0x12324c0c7091302 0xa224cdc51314ce)) (q (w 0x112c4cd4a678862 0x277438186f9153e 0x266e066844b08f2 0x294a4eec2e11429) (w 0x5244ac4a5387ea 0x294c49586f31583 0x1bfc2c786f108f2 0x2af438184d30942)))) (q (q (q (w 0xdb406689050df2 0xf144a24a538e02 0x2af438184790922 0x26064c0870914a6) (w 0x2832529c0ef02e5 0x94416941018202 0x16f442880cc941b 0x266c38448519302)) (q (w 0x16f44c085e89337 0x2a442b989a29303 0x1c0424f89af0b6a 0x146c29086ff0e06) (w 0x11e442889810a4a 0x266c06689050b7a 0x143c29e40cd8e12 0x2416176830a90a3))) (q (q (w 0x29824c0c2511331 0x134c37f499b893e 0x268e380851f1112 0x224255ec33f0981) (w 0xde41dd83c30112 0x26bc14184c7094a 0x111c20d8a170b62 0x1bc44e5833f14b6)) (q (w 0x1be42c5858d0dfe 0x1d43f54a178e0a 0x1bec562c3bf1587 0x268c2e886f3019a) (w 0x2b1c1b48ac0958f 0x268c38485d10de6 0x8a430d86309347 0xd043e484468453))))))) (q (q (q (q (q (q (w 0x2adc4d185ec8c63 0x2adc4a287a88f93 0x16b4485841b1396 0x1f2606686fb0f92) (w 0xcc24d1c0890785 0x2244334ab78836 0x9c3da4ac1811a 0x11ac1b483c309fe)) (q (w 0x1ed6220844707ea 0x1bec50b89630f91 0x6c23e4c965019a 0x8ec2a14a1789a6) (w 0xaac5484ac78a1e 0x17044d44ac98b6a 0x18c451583c09597 0xb4a566c33f1042))) (q (q (w 0x1ea45114acf81b2 0x2b3406d844695a3 0x2594566c9cb067e 0x265a569c0cd0df6) (w 0x292c1e14997878a 0x296c44883ff1582 0x1c144e5833f07ea 0x33437d8ad3132e)) (q (w 0x1f24383858515a2 0x15343da49978e0a 0x33437d858514aa 0xf9438485750b86) (w 0x272c53d8acd07ea 0x33437d833f12ca 0xcdc52d454d8e0a 0x286c38447b5865a)))) (q (q (q (w 0x286e4b187050e0e 0x286a525c055077d 0x1c1c2a689650f6a 0x1f244cb80cd0df6) (w 0x111c53986a48a9b 0x26724cbc44b08aa 0xdfc0d6832f14a2 0x283c1b080570052)) (q (w 0x1f2456688210782 0x131c38287010b82 0x15342528abd067e 0x264406686fb0df2) (w 0x1a940038a329323 0x112c22a8997088e 0x283e0838956932f 0xcfc26389971321))) (q (q (w 0x153425287c90e0e 0x264606686fb0df2 0x26b24cbc5751061 0x26a437f4a1b86ba) (w 0x1c042e089911467 0x1f2438385850a9a 0x14b42ea454d8e0a 0x482296c575091a)) (q (w 0xa40d64121866e 0x26460bf830c8f93 0xb9437a86c30552 0xb6c2e786f305c2) (w 0x2956154830c8d87 0x1342361c6c30bb5 0x2072339c6490ce6 0xe4447d4a73855a))))) (q (q (q (q (w 0x1eec50d8ad291f7 0x33437d833f093e 0x112c4b18acc9437 0x2a9a560c0cd0df6) (w 0x11b248fc2ab123e 0x1b0c3424ad19482 0x163c378849107b2 0x173438085070b6e)) (q (w 0x1c0c2db85cd13f6 0x2b0437f87090e0e 0x98c20886728d0b 0x19ce1ab83ba84c7) (w 0x110a361c379077d 0x15a2381c403020e 0x1752560c3fd0afa 0x1102131c5db04c6))) (q (q (w 0x1a142f641218242 0x1bda342c54d091e 0x162437f86f1067e 0x286c4fd46f78b0e) (w 0x33437d86f70b7a 0x164c22a86a50896 0x1bdc53149fb8e12 0x1bec22584550d4a)) (q (w 0x1a144fd87a9019a 0x1eda342c54d091e 0xe4c29e46a586e6 0x1bde1ee84d31042) (w 0x232a3dbc3730775 0x156c55e48cb87ba 0x27ee26989af1396 0x110c2d882810add)))) (q (q (q (w 0x251250dc3fd0afa 0x298e19883e109b2 0x2692562c3751589 0xcc428083dd0c62) (w 0xff42e686f9006a 0x23f201ac1210806 0x16ec4d448fd87c2 0xde401a49a58e02)) (q (w 0x18c4428886709b2 0xff446581210806 0x298a428c6f90242 0x286c43386f3158a) (w 0x1be4250870312a6 0x18c4383885113f6 0x1bce06686fb0896 0x1c042dd89fb1465))) (q (q (w 0x1bec383844b10a2 0x36412b4701819a 0x28ce221856f0b9e 0x1bcc378858f0e01) (w 0x112c4fd86ff0e12 0x1bc606686fb0e0e 0x15f45608a1b1465 0x1bc41ee8a6307fa)) (q (w 0x1be44fd88510942 0x112c38380cd0df6 0x1286342854d091e 0xcfc41089ff0781) (w 0x1bce1fe88ca8de3 0x1be637c89cb159a 0x222a380c3371401 0xeea01ac03506e6)))))) (q (q (q (q (q (w 0xcdc31883c11456 0x484201803507c2 0x1be437f8587134a 0xd638480cd0df6) (w 0x2512090c25505b1 0xcac2e68a0106ae 0x259401a43e187c2 0xd625086850a9a)) (q (w 0x2b22250c3911211 0x1a1624f854d89a6 0x33437d848b0069 0x3362698abc806b) (w 0x131237cc1ab1355 0xd0c26246fb8356 0x25d401a46ff8356 0x214620b8404806b))) (q (q (w 0x122c22380db1395 0x35c4ab488b867e 0xa0c2d8490981be 0x13041b089ac92eb) (w 0x26ae19c8aa2934b 0x27ee19b84030881 0x253a4ffc7f105a5 0xe7429e4a1b8282)) (q (w 0x25e401a4a2b8662 0x25e6016810a806b 0xc2a519c4d30981 0x10842c04aa3842e) (w 0x12ca564c5af158b 0xd842704acd892a 0x2b5652285d895a7 0x2b5e01680db0025)))) (q (q (q (w 0x1c8256cc341088d 0x11e44ed4adb88f2 0x2b7e19f87ec95bb 0x7fa570c1d305a9) (w 0xa8c38f4ae38376 0x2b9e0ea82d895cb 0x1b2a574c9cf088d 0x127c2814aeb88aa)) (q (w 0xf0c1ef837e95db 0x111c20b87cc95df 0x1812578c8790682 0x22f410846058b76) (w 0x2bd6042817495e7 0xbf257bc21f05fd 0x182257cc29d05ce 0x51c3054afb8432))) (q (q (w 0xa6c17e4afd828a 0x8640ca4aff85ba 0x2c0e2c58a349603 0x2c1601482090359) (w 0x11b2583c5e10911 0x112c5834b0988f6 0x14943894b078e42 0x108420b85689617)) (q (w 0x2c3e0458212961b 0x8424c3c5e1130d 0x75416a4b11846a 0x2c5629c82109627) (w 0x84a58bc7af0e15 0x84258cc4bb0a76 0x2441e14b1b845e 0x2c7e0d98214963b))))) (q (q (q (q (w 0x852590c0310429 0x84a591c21303ba 0xe3c1bf4b25846a 0x13f41c9837c964f) (w 0x8dc5034b298a06 0x2cb612a82d29657 0x2cbe0b580d302dd 0x2cc605f836512a9)) (q (w 0x25a6284849f12d1 0x2cce16a80dd05a1 0x5a259ac39d1201 0x11ba59bc16703d6) (w 0x5040ba4b3986da 0xd0404683c09677 0x2cfe0cb8200967b 0x12ca554caa90b59))) (q (q (w 0x2b5c2234b418992 0x23042634b438882 0x2d160f182109183 0x8bc43d45398a72) (w 0x2d261c783ec968f 0x4a5a5c851088d 0x95c2b84b4d81b2 0x2c9e59383c0969f)) (q (w 0x2a661e08a99088d 0x110c1aac355068d 0x2a7c2d84b518892 0x2d560d3828c96a7) (w 0x14fa5abc19704f9 0x6b42634b5983c6 0x21e420b844696b7 0xd842624b5d8682)))) (q (q (q (w 0x2d8619f84c696bf 0x2a4a5b1c33f16b5 0x2d2c2244b658362 0x6840cd88ac96cf) (w 0x68642e82fc8337 0x16c25b4c2210d11 0xe5c1f94b6b8bae 0x23d454c895696db)) (q (w 0x10bc3e64a99867e 0x8e4482442f882e 0x2dc624b84b296df 0x111a5b9c33f0989) (w 0xae25bac36106ae 0x7bc02f4b77837a 0xac1aa4b7983c6 0x2a4a1aac4490886))) (q (q (w 0x131a5bdcb650052 0x80a5bec0290056 0x3842214b7f832e 0x2e0e23384429703) (w 0x2e1619587fb0e01 0x130a5c3c1bb09fd 0x13d41bf4b8989a6 0xce619c8b5e9717)) (q (w 0x153a5afc4bd0361 0xe4c2814b8d892e 0x17c44c24b8f89fa 0x21403c86909723) (w 0x2e562fe8a689727 0x3d45cbc08502ed 0x2e6e09f86cc9733 0x143c27e4b9d8e52))))))))) (q (q (q (q (q (q (q (q (w 0x2e862ff8796973f 0xdf25d1c58f1205 0x17b416a848b00b6 0x2e3c28184fd03da) (w 0x15a40708257039e 0x225c39e4ba58ad6 0xb525d3c7730d9a 0x1cf25d4c4fd03da)) (q (w 0x8c43a34bab810a 0x77c1074bad8d36 0x2ec62ba88b4975f 0x84410780531451) (w 0xb3c2e782589453 0x2ccc5144bb385aa 0x2ede0e38bb585aa 0x160a5dcc22f1451))) (q (q (w 0xac25ddc56b13ee 0xf342484bbd84fe 0x2f061b68958977f 0x2f0e0e388e505a9) (w 0x2f161e683d90ed9 0x2f1e23c847b0db5 0x1a825e4c50f10f5 0x137a5e5c6d908aa)) (q (w 0xfc43e84b7596ea 0x2f3e23d86c6979b 0x2d425e8c4551119 0x6941474bd38806) (w 0x2f5e2e88b2897ab 0x2af25ecc47908d9 0x2e0a5edc88b0b56 0x2e0e195832f080a)))) (q (q (q (w 0x1dba596c5cf1659 0x2f1c24748eb91d6 0x2d9e2e78b6697bb 0x2f7e16780d91765) (w 0x2f5a5f0c3d9136d 0x7542814bd783aa 0x28462b98a1097c7 0x25fa5f2c49509d5)) (q (w 0x262c0854be78906 0x6a41094be98886 0xfaa5f6cb7d17d7 0x2fbe1cc835d0a6a) (w 0x2fc6013802d0425 0x17342514bf3969a 0x2e7a5fac50109fe 0xd8426e4bf78396))) (q (q (w 0x260a5fcc5af0b62 0x2fe42c08421065a 0xfbc19583f097f7 0xfc619783ec87df) (w 0x2ff60f181e9041d 0x14fa5ffc55d0945 0x12ec1074c0189a6 0x28862e58a209807)) (q (w 0xbf2602c6010bd1 0x18044e84c078c02 0x302e5c981fe9813 0x2b4a606c3e90661) (w 0x13541984c0f8b56 0x16c0aa4c118a1a 0x305615489049827 0x305e2f985f90f39))))) (q (q (q (q (w 0x138260cc2a9050d 0x7b443d4c1b86ba 0x307e15485b4983b 0x157c610c0e104b5) (w 0x309623d8a209847 0xa22613c36d0f21 0xd9405c4c299846 0x11041ab89949857)) (q (w 0x30be02a820e985b 0x96a618c4791141 0xa341438c3381b2 0x20060eb8800986b) (w 0x2e92617cc2f0425 0xb141434c378b9a 0xdfc3d34c39986a 0xd6401f4c3b8656))) (q (q (w 0xd6622381390062 0x30f638d83cb0e25 0x226a61fc13f02e9 0x4fc15d4c41827e) (w 0x2143894c4385ca 0x193403e860c988b 0x312629187ee988f 0x1292625c2df05fd)) (q (w 0xc7c56b44a58642 0x14262e6850895af 0x23d253cc5d114f1 0xc7447d48f58916) (w 0x128618f84a091f7 0x29c24e5c48b1395 0x17d44f94a718ba2 0x4862e7812093e7)))) (q (q (q (w 0x2cf247ec48b11f9 0x122c5ae4b3d8916 0x265e2f7899696bb 0x2c6a302c5f10c09) (w 0x4245ea4c4d8396 0x18c6245863097ab 0x2be23dac48b0f69 0x17ac1f04af98bde)) (q (w 0x2d9e2f58b6687c3 0x1f9a627c5fd0c39 0xc5c32a47e78016 0x248e2df89228cab) (w 0x29d2378c48b0de1 0x122c5c24a758ba2 0x2a662458a98970b 0x10ba4b4c5cd12d1))) (q (q (w 0x17bc497442f863e 0x314e2f885d498a3 0x289a512c5ef1449 0x116455d4a278bfa) (w 0x271e2e689c69577 0x2bc262ac5f50bb1 0x62c0cd4af18016 0x12a625484ce8337)) (q (w 0x2daa267c517133d 0x1624460499f8be2 0x264003809a9183 0x13f402e837c8133) (w 0x16f4523409b89f6 0x27ee24589fa948f 0x10ba5b5c45d0f69 0x16e4628442f885a)))))) (q (q (q (q (q (w 0x251e290894698a3 0x2a0a505c51b1415 0x122c5784a838be6 0x133e2dd84ce95e3) (w 0x1f72565c58b1595 0x178429647dd8bfe 0x277630089dc8a5b 0x293a50ac6011429)) (q (w 0x6945494a4f804e 0x31661748c5498af 0x83262dc291112d 0x12f40d9420d83be) (w 0xf3434f4c5d8062 0xf343664c5f8ee6 0x78c10746818d02 0x3c008881898c3))) (q (q (w 0x13e627c821098c7 0x6c2632c38f06f9 0x30e4633c25b0012 0x31ae1a3844698d3) (w 0xa32636c1a710f5 0x69c5fc4c6f804e 0x31ce06f857098e3 0x252663182531291)) (q (w 0x28a2631cc710519 0x13dc2524c7580b2 0x130c51884e098ef 0x31e60f5830e9463) (w 0x53a63dc4d30b5d 0x72c1074c7d81ae 0x3206176884498ff 0x2752641c3650081)))) (q (q (q (w 0xf940c14c8588b2 0x32260298bb2990f 0x17b2645c2391829 0x4141444c8d886a) (w 0x324623e8996991f 0x2eea649c5cf05a1 0x240a74c9584a2 0x32660d38a30992f)) (q (w 0x160264dc22b1209 0xf3c3b74c9d8836 0x15d43c94c9f8d36 0x28243c54ca18f2e) (w 0x328e3cb876d0daa 0x1b4a652c47d0db1 0x187c31e4ca7971a 0xb5402d814e8c3f))) (q (q (w 0xd74339463d9666 0xc7453a467389ba 0x11f43024a758642 0x32ae23c86049953) (w 0xb52656c0f30c19 0x22c10a4caf85e2 0x32ce1288c929963 0xb3a65ac17f061d)) (q (w 0x32e61778cb78296 0x13f2017c02f0519 0xd142624cbb8ba2 0xa46374cbd893a) (w 0xd741ad85b498df 0x33061288580997f 0x330e16c805311c9 0xb42662c1a50429))))) (q (q (q (q (w 0x7946174cc39986 0x332606b8288998f 0x33241674ccb85b2 0x7a427e4cc9849e) (w 0x333e0838288999b 0x1762668c1a7050d 0x307a508c46d1422 0x2b142da4cd39592)) (q (w 0x25a66ac5af158b 0x7b429c830f014e 0x8e42a2800d0a7e 0xb415781ad0216) (w 0x10fc2da84c50506 0x14e624584d3086a 0x15b266bc2af0b61 0x2cca66cc5cf13e2))) (q (q (w 0x67c3894cdb838e 0x148c3c04cdd8ed2 0x134c5484cdf8a4e 0x338e2e482bc99c3) (w 0x24a244ec5c51139 0x67c46e4ce586da 0x30bc40d4ce78b1e 0x17142e0872e99d3)) (q (w 0x33b62c7878499d7 0x33be123858d04f1 0x33c638581bd0e31 0x25fa679c5f90921) (w 0x33d6354897f8bf2 0x23724bfc97f0d75 0x17ac47f48dd8b1a 0x33de0a086c691ff)))) (q (q (q (w 0x1a24396807911a5 0x33ee03c8b3a99f3 0x1e40ff4cfd8d8e 0x340603c87ea99ff) (w 0x33fa681c07902e9 0x1512682c523037a 0x1144564d0787ca 0x160a684c20103fa)) (q (w 0xa5417e4d0b8842 0x3fc08180129a1b 0x344604282009a1f 0x1e40bb4d138a52) (w 0x134431c86749a2b 0x2a5212fc25f049a 0x29401f46398ae6 0x1340f840a586be))) (q (q (w 0x1e7c3a24a9580aa 0x148c3b5479f91de 0x3412b48ef8a52 0x3466118830e9a2f) (w 0x346e168827f041d 0xc8418f832912cd 0x347e128856c9a3b 0x2ff2690c237061d)) (q (w 0xa7417d4d23834e 0x2ea17dc5df05ba 0x5aa692c1ef03d2 0xb9c3074d2788e6) (w 0x120423f864c9a53 0x25ee228897a88ff 0x17a2695c5491869 0x11343244d2d8a2e))))))) (q (q (q (q (q (q (w 0x330e0e98cc29a5f 0x1f72698c3691251 0x1d41e04d338522 0x225604688949a6b) (w 0x2e4269bc1d70421 0x21c4364b918a2e 0x34e6048821090db 0x2c8a69dc3691275)) (q (w 0x165c17e4d3d8126 0x165c2f185d88b2f 0x34fe3ed85428b2f 0x13426a0c1e31801) (w 0x52415d44d18cea 0x350e10b82108ceb 0xa5c4034d458376 0x9c613882ba9a8f))) (q (q (w 0x32a25f0c5f117c1 0x3e43014ca985ca 0x352e13682fc9a93 0xfa42328a050661) (w 0x301a6a6c93d07ce 0xd3c3214d4f852a 0x354e2df8c429aa3 0x6ca6aac1e702c9)) (q (w 0x9c42f44d578052 0x35662ff830084e3 0xefa625c6011895 0x17a25b6c7a716da) (w 0x35762c78d5b8a4e 0xae26afc21f13e5 0x7fa137c1fd04de 0xd3419a4d61810a)))) (q (q (q (w 0xefa19ac4b3096e 0x16fc137434d86e6 0xe74198426f85c2 0x2bb225bc543110a) (w 0x9a40bb4aed8b9a 0x341e11e8d0684d3 0x358e172813f1139 0xcd26a4c0f71a91)) (q (w 0x21410143198632 0x20403e860a866b 0x359e07082569acb 0x284225bc41f096d) (w 0x28462df84790292 0x17a26b4c479132d 0xb846b44d6b8b2e 0x5240a98a109adb))) (q (q (w 0x197422b41538b7e 0x7a428046218c42 0x144c54e465d83ba 0x3032508c5430a8a) (w 0x30365088a9d87ce 0x2d541438c2f17e5 0x17242f44bf3834e 0x168c208857a9adf)) (q (w 0xfa42a244118b3e 0x2143f543e989aa 0x15ee02b865c89ab 0x167e3f4887d0f01) (w 0x1dba3f4c29705f9 0x1e726b8c78d0a42 0x8c09b4d7388f2 0x35de10e88d49aeb))))) (q (q (q (q (w 0x1f5e17f87d703fd 0xa340dd819703f5 0xb6c09e80ef05aa 0x17ac17f817502ee) (w 0x29be0e98a6e83f7 0x5b26bcc14d195d 0x17ac4f74d7b83c2 0x35fe3058b009afb)) (q (w 0x36060f681e305a9 0xd26c1cacb0f1d 0x1d40cb81f70426 0x87417f41f7842e) (w 0x2fae0498bea9b0b 0xb526c3c44b0d95 0x187c1754d7b9af6 0x11e42de85d88c3f))) (q (q (w 0x4dc2be89d69b13 0x127c5c74d8b8b62 0x144628885009b1b 0x1e2a6c7c2e90d99) (w 0xe0c1984d91989e 0x32c60ea8cb09b27 0x36563b684d30ed1 0x30026cbcbbf0d0d)) (q (w 0x12426ccc1ed03ca 0x2f1c2484d9b98be 0x367e11d8c0c9b3b 0x14426d0c5c30f35) (w 0x2eac0bb4511839e 0x8526d2c0351b47 0x29c5884da78126 0x36ae2418cf29b53)))) (q (q (q (w 0x36b629085170ed9 0x36be38b84d30e35 0x2f1434883cb0d31 0x24140ee891c978b) (w 0x16f46d04db18bd6 0x14a429387689b43 0x20ee2f5883a9b67 0x17ac0b1815d05a5)) (q (w 0x36de2128cc09b6b 0x71c6dcc22d0421 0x30ae65f8c2a9b77 0x1a9a65fc0870421) (w 0x1aaa572c8c515ca 0x3302462c8c511e2 0x134c63d85b50842 0x36f64b180b891e3))) (q (q (w 0x36fe2e185c70f19 0x1eaa469c52711a5 0x35244194dc18522 0x2cec204838500fa) (w 0x123c1a7846d08de 0x50423d81730922 0xe140408c469b87 0x11bc59d83f90812)) (q (w 0x1244247834f08da 0xfe62e1814108f6 0x311e07d86070c29 0x370610e8dc103f5) (w 0x1ddc3a986e707f1 0x5da3a9c78d0da6 0x124a0fbc8d503ee 0x2f142484dc5978a)))))) (q (q (q (q (q (w 0x37262e3876a9b8f 0x1a426e5c47312c9 0x1db26e6c7711aee 0x9ea6e7c5290a3a) (w 0xf144ec41f783ee 0x1c4c5d187689ba3 0x2e4c0ba4dd38ee6 0x13726ebc13d1bab)) (q (w 0x3c01e80ad181a 0x9640a78d8b0afa 0x5ec2f582d11666 0x30ac1a34dd98b62) (w 0x244f8809d088a 0x1640ee81e1029e 0x11840bd85eb1bb2 0xba44cf4dd9901e))) (q (q (w 0x1cf4366876d1b92 0xdb41d8499f8ee6 0x313c3c580851b93 0xccc282899f1bb7) (w 0x18c056844503e2 0x9640a78d8b0abe 0x5ec2f582d11666 0x362e47784610b62)) (q (w 0x1b8c3b38dc30d99 0x36846ed87130e9a 0x111419984b90ae2 0xb1c02c814f13e2) (w 0x17ac6ec84d31b16 0x23bc407846102f6 0x34c07642c7806a 0x27c6196803d026e)))) (q (q (q (w 0x34e069842901d9 0x1dac3b68507133d 0x23bc6ed499f8ee6 0x131c2ad84a49b17) (w 0x267c6c58333088a 0x2bc0d6854309ba 0x7b44f881370072 0x203c01a82c703ca)) (q (w 0x5ec23085b101a6 0x1d1417482fe858f 0x85c62787970daa 0x367c26e899f1856) (w 0x9642ae857d16b6 0x7946de499f8b62 0x18c029899f1076 0x46c21f814f001e))) (q (q (w 0x5ec163810301fe 0x316208dc80f08c2 0x1dcc39e86cd0b7a 0x9642ae8502858f) (w 0x17ac1688b330c7a 0x137425c8444933f 0x4dc05780ad0a86 0x37c07f817b13e2)) (q (w 0x7b402d84fd029e 0x17ac0e7899f111e 0x16c408d817b01a6 0x24945e38461101e) (w 0x122c01a8dd702f6 0x2f844698d9481a7 0x1c4c39e8691043a 0x1e5a08dcb930ee6))))) (q (q (q (q (w 0x1e7c0ff499f88f2 0x11e434f49f1806a 0x343c4e784449857 0xcbc19385810abe) (w 0x13642a183c507da 0x6ec5c9811b13e2 0x16c4230803511de 0x78c0e78461101e)) (q (w 0xb5416981dd039a 0x34c24585eb05e2 0x21459d411b830e 0x27c662786d5139f) (w 0x36026c5c42913ad 0x2cec3644d818bd6 0x25026decbab1b2b 0xd416389f10476))) (q (q (w 0x5ec23085b10ae6 0x36040bd8925178e 0x34e24580d30236 0x46e39e87ab0d21) (w 0xfb2163cdd70069 0x371c5328543072e 0xb540ee81e102da 0x24942f582c71b02)) (q (w 0x4f46bd42c785e2 0x17ac163847302ea 0x122c01a8b9305e2 0xb1e0c380d30246) (w 0x2e46ecc053029d 0x377609e8af49bb7 0x17a6efc1410da9 0xc7c0708013039a)))) (q (q (q (w 0xda419984450066 0x2a405383ad075e 0x30042a181af078a 0x5d2054cd810476) (w 0x21462780a91bbe 0x2e9c6ee8d7d0a52 0xb1c0bd8bc7006a 0xa44097811d025a)) (q (w 0x802054c48b01a6 0x34e10e87ab04d2 0xd1c22242698a52 0x1c4c6e6873c858f) (w 0xb9c3248b00974f 0x1b2c17e88d5089a 0x1a0c349869d052e 0xf341e483c70d1a))) (q (q (w 0x1a0e2c489028c93 0x19266cb86490921 0x1e743908d770d3d 0x210c48146498c92) (w 0x34c390468d8e96 0x1a343248c2b08f2 0x24945c98ba70a52 0x1b3414b889681a7)) (q (w 0x1dcc389873d0ee2 0x1bb46e186d88c93 0x1a0c2de875f0efa 0xba46b5468d8a52) (w 0x1a34362871f0b7a 0x2cec36d468d8a52 0x370a346c0850d1a 0x1d2c364870d0b7a)))))))) (q (q (q (q (q (q (q (w 0x1a3439f86e10e72 0x5ec4928bc70c92 0xd424580a901a6 0xa8414e861e8153) (w 0x34e10e87ab05fe 0x1b6214ec4690759 0x35d40d844699676 0xa342308abb01d2)) (q (w 0x16c466082ab020a 0xaac6478461030e 0x1014222461f8152 0x6c455d8649897a) (w 0xa346c581370072 0x41440782510b62 0x187c0bd8c8f08c2 0x187e05482ab1106))) (q (q (w 0x7ea346cb3f0519 0x2eea0fdc3010522 0x1a4e2f58251093e 0x1ce65c98dc10d21) (w 0x7ea55dcdc10d39 0x6ec5bf41fb9726 0x35d66598919174f 0xb6c6ba892f0d35)) (q (w 0x87434f85bd1ad6 0x14a45c9810503f6 0x370461541fb806a 0x7ee01a8b9303f6) (w 0x2aea6bbc3cd19e5 0xd45c9873903f6 0x1ce60828d7483f7 0x187c42781fb0151)))) (q (q (q (w 0x26dc3a541fb8916 0x7ec39e868b079a 0x7ee30f884f0916 0x1da43498a250edd) (w 0x16f46b588ef0a4e 0x1dc4366877305d2 0xb6c5434abb978e 0x1ce61288739191e)) (q (w 0x35ac1748c510dad 0xfe43cd4d758a52 0x1d8c3bf86ef0db6 0x11a439c8da11aea) (w 0x14a45e3884f010a 0x80a234c84f1576 0x11a239cc1bb0036 0x2a430f80350916))) (q (q (w 0x5ec6de81fb02f6 0x2a6245803503f6 0x1a320fdc7eb0e6d 0x254230fc17701de) (w 0x1f8e6a982410fc6 0x1dba6bac85d05fd 0x17a26cbc7691a9a 0x7e44f94dc190ae)) (q (w 0x7d43f54dc38fd6 0x52417089f3057a 0x285c2da41f58b96 0xa2414389d3023e) (w 0x18041344dcd8556 0x414155868c84d3 0x87429482690e16 0x26da134c48b0e52))))) (q (q (q (q (w 0x9a439a80d30c02 0x1cac3948689079a 0x55c2458b930dbe 0x1faa069c601030e) (w 0x9a624581579726 0xa441464de1806a 0x378e1008301032e 0x2a401a826901a5)) (q (w 0x1ca44e786c681a7 0x14a46e1877284d3 0x35426f2c48b1b87 0x123c20980c3071a) (w 0x5640ad87af0922 0x2e6c36682df08f6 0x1f43a686e30ece 0x18042458081010a))) (q (q (w 0x162436c40c38fd6 0xdac69741598d8a 0x904647415b891e 0x30c13442df8522) (w 0x5ec24580a9006a 0x2eac3f540c381a6 0x30c1b5c72301a7 0x2a605480350916)) (q (w 0x1c82061c4d30b69 0x180417f438d8b7a 0xa345d382d48827 0xe2c3364b9b827a) (w 0xc6c2604ba78baa 0x18041804d2f8642 0x379e2de879c9aa3 0x11ba0fbc60103ed)))) (q (q (q (w 0x37a623b8491070a 0x2c046f5cafd02e9 0x17ac3eb4ded85ce 0x325e0038c968faf) (w 0x17ac6c081cf09f9 0x37c60ee80b49bdf 0x37ce2f581cd195d 0xbc416a81e102c9)) (q (w 0x2d242a14df58bd6 0x240aa4b4994ca 0x127c4444df7800e 0x27cc3cb4df98f52) (w 0x37f611d8a429bf7 0x1f826ffc1490e15 0x357c3b647e181ba 0x341610e8d049c03))) (q (q (w 0x7da67eccfd0d11 0x7de5cb8771052e 0x46a463c8c70f1d 0x134c40782911bfa) (w 0x149c3b48dcf11de 0x46e24580350a52 0x5dc07c8ded0ee5 0xa5c17e830103f2)) (q (w 0x1b8c3a686010e26 0x14a424587710ece 0x220c080886a9bfb 0x2aec53883010522) (w 0x149c3b488ef0c02 0x239c01a85290916 0x63c2a748e78c02 0x18cc2ba8ded0006)))))) (q (q (q (q (q (w 0x188c24c883115f6 0x2be43b78afb0aea 0x7e43b9869308f2 0x1dc46fe826511ce) (w 0x1b8c3b387690236 0x149c29188ef0e9a 0xd42f285e70a52 0xe15b848b0c02)) (q (w 0x46e24589030ee5 0x8040408afd02e5 0xa4c135826d032a 0x1c4c3b386e30e9a) (w 0xb9c08d83010916 0x122c30080350ee6 0x46e30082ff0006 0x365a0c7c5bd0ee5))) (q (q (w 0x30143a7858f0b1a 0x87c10e876d0d22 0xd4389811b042e 0x46e245818f0006) (w 0x21ac0fcc14d1be5 0x16c40118d8b0933 0xa2409c81351106 0x46c08282ab051a)) (q (w 0x46e230848b0152 0x18040ba813d0fad 0x188e1358d128a9f 0x153a319c6010602) (w 0x20c601a87d7810a 0x239e2a683211a99 0x87c3bc87571afd 0x4f445382d48eaf)))) (q (q (q (w 0x17ac0bb817504e6 0x229e16d8085180a 0x4f457e873905a9 0x1ce6580817702ea) (w 0x229c38a86dd0e1e 0x2142f582db05ce 0x18046a58176914f 0xc6c2224d4b810a)) (q (w 0x5dc60680ef063e 0x162c2d8871d0afa 0x285417e87170522 0x229c6a5871b0d0e) (w 0x11843008479180a 0x87410f8217010a 0x30364248544914f 0x1e5a14ec29d0921))) (q (q (w 0x311a606c217181a 0x6c606819f0e1e 0xb540dd82030316 0x303609e810d0bd6) (w 0xf1460682f10db5 0x2cec0a38145053a 0x214300817702ea 0x20c44538035043e)) (q (w 0x229e01a80030236 0x2bf433286690631 0x67c0bb817501f2 0x36843c886850f12) (w 0x118439086ef0ec6 0x178c01a8219043e 0x1e5c2e185c70b7a 0x20c410f88a70b7a))))) (q (q (q (q (w 0xd408d80850006 0x10a432481b08237 0x4e409a802304a2 0xa24441880f0b62) (w 0x41418cc2ab051a 0x46e05484610236 0x7de0fb80f91bd5 0x192624587d70ee1)) (q (w 0x4f41e28d810a85 0xa763008175053a 0x192410f8795042e 0xc2458771010a) (w 0x301208dc11b006a 0xa5c6a846498b12 0x19a60c786488ccb 0x1dba342c2f11575))) (q (q (w 0x122c0c747d78b0a 0x21ac0a58aba831f 0x122c2f582d31076 0x94448c81ab0d0a) (w 0x161c2c287690ede 0x3014082848b0b26 0x18043348713031e 0x2be43cb46698916)) (q (w 0x29da342c21f0eae 0x17ac3c88175027a 0x171c2de82db010a 0x46c01a86690c92) (w 0x25ec0ad47578006 0xb9c39c415b8762 0x1c8416d80850bd6 0x1d5c38786dd0e2a)))) (q (q (q (w 0xc08d86691062 0x18043f44739806a 0x185630a80fa8eaf 0x20c630084791ad5) (w 0x46c39c87570e42 0x1ce43ab838d0006 0xa74342438d8236 0xb540dd82030036)) (q (w 0x5d409e8147028a 0x85c04285eb172e 0xd404282db0a9e 0x1a1414e86e88d0b) (w 0x2142a78217043e 0x2e6c0ba429d806a 0x18042f582fd0522 0xbc4234454f820a))) (q (q (w 0x2142c9848b0a9e 0xd4334838d053a 0x1ca2001c0030236 0x122c01a85291bca) (w 0x8c5af84448237 0x16c414681391846 0xa76155880f191e 0x2bec30482930601)) (q (w 0xe3630081731a92 0x1d9c371874d00fa 0x1c4c01a82dd0fd6 0x9c43d744698292) (w 0x11a40a485cb0c02 0x9c624587290e26 0x1cc2234cde10d11 0x1354396873311ce))))))) (q (q (q (q (q (q (w 0x85c10f821d08d2 0xd4319858f0b1a 0x1354385446988c2 0x46c1388c0508d2) (w 0x1cd2234c0350006 0x46c138846909aa 0x205208dc0350006 0x118414e42718b96)) (q (w 0x13543b8429d820a 0x9c408d829d0e6a 0xc24580350152 0x2c0403e81f68237) (w 0xb742c488d5071a 0x1b8c3b387130292 0x122c30087290e9a 0x192438541f78b26))) (q (q (w 0x7dc1c6c4d50a52 0x18043f4871283ef 0x9c424581f7071a 0x28bc30f41f7806a) (w 0xe3630080850a52 0x56a234c48b0e52 0x5d40bb8afd003a 0x180423c82e71602)) (q (w 0x11a439b80850a52 0x1b7c392872b0e52 0x56e01a81f70916 0x1354170848b0ee5) (w 0xd4001811b02b6 0x14a4418873682b7 0x11a601a848b0e52 0x180417e82df0575)))) (q (q (q (w 0x7dc0ad84690292 0xc13880030236 0x20ec4e980128007 0x56e54b8d808237) (w 0x1b40e7850f03e1 0xb7e66085b083ef 0x2ca2234c023142d 0x17ac559454f8bd6)) (q (w 0x19a62838c528c93 0xdbe237836f08d9 0xc6608284610631 0x1e22342c50d137d) (w 0x16ec3c5472588f2 0x171c3c847398f2e 0x23bc2f447e98b7a 0x20c62de8796902b))) (q (q (w 0x220e3b585070ed9 0x229e38982970ee1 0x313a46acdcf0bd1 0x7b429f48e788f6) (w 0x274e23c8790937f 0x29de2f581df09f9 0x2aee2b48d670ad5 0xc745454afd8bd6)) (q (w 0x218c2f44b298642 0x2e6e2de874a96bf 0x1d02606c93b0e89 0x1bd45cd870d1aba) (w 0x8ec3454c478006 0x352e1e283cd0a86 0x25ca623c925188d 0xf1409e87231b02))))) (q (q (q (q (w 0xeb44ac89290e8a 0x148c23c836d1276 0x353642185e892e7 0x2eac39e852312e6) (w 0x1d0c623874b0b76 0x25ce24580030dea 0x314c2828d3b0a11 0x2e943a5857308f2)) (q (w 0x17ac5af858d0e8e 0x1d145cd873d0e1a 0x25cc62384610a9a 0x142600186f51756) (w 0x142424f8a1d0e8d 0x218c3868973188e 0x127c3a385c30006 0xc4b98c470a12))) (q (q (w 0x25ce4218b5e8a13 0x25ca4c4c989171d 0x122c00185091736 0x1536230854c8a13) (w 0x1942284c9250a11 0xc6414e49738a4e 0x1d02054c5090152 0x1d245cd86f512e6)) (q (w 0x26ea14ec0030152 0x249414e4319837a 0x25ce23d86c8853b 0x2d7e39182410631) (w 0x1d1a5cdc47b1285 0x2eea5d2c74918a2 0x16ec2f58c9516be 0x26fc1684b5f8e96)))) (q (q (q (w 0x80c10081bb042e 0x12ec60685230bd6 0x1c8c1288919032e 0x11e45d28b5f1252) (w 0x14240828bab06da 0x1bd429180a9053a 0xc3a1874b0e7a 0x213c5114b5f8916)) (q (w 0x2a4420874710c6 0x17143914ba58006 0x311e1298012981b 0x2bb469dc36912b1) (w 0x35740dd82be9abb 0x16f439182410292 0x127c3a586931776 0xa7428485eb174a))) (q (q (w 0x122c0018b5f0152 0x16342c587168007 0x2a4676871c8153 0x142640a8034853b) (w 0x17243c64693853a 0x17a45afcceb0e66 0x2aba5d2c29d11de 0x17043c84ac99592)) (q (w 0x1a4e3498ceb8b72 0x1e6c4b08a090dad 0x2e94349876f0f1a 0x1922676c0350006) (w 0xbbc0be830f03ba 0x17ac17682d29abb 0x359c09e8b389acf 0x9046ae86d70906)))))) (q (q (q (q (q (w 0x1e6c0cf85bb04ee 0x1c743c2876f0f1a 0x33b41488ba50d26 0x1a4e14e80350006) (w 0x67c24b8b411591 0x1c843c4879b0f22 0xab414e88ef0be6 0xd40018693182e)) (q (w 0x14265af85088d27 0x2b262b986691b5d 0xab4417880f08f2 0x163438f87190e42) (w 0x12bc00185090b0a 0x19225a0cb5f0d26 0xc3c10b81ff0376 0x2e940be8752974b))) (q (q (w 0x23bc3b582ed010a 0x23bc5a08a2d0ea7 0x203a516c003006a 0x1c84156882f1592) (w 0x28b42c2858d0e3e 0x1d4c2e084af178e 0x1a4c5a08d5d006a 0x228c18547538006)) (q (w 0x2140a482bd05b6 0x14242c48799055a 0xc5af8733037a 0x1dbc38e803511de) (w 0x1b5a284c7530f1a 0x1e342848d5d1736 0x142600187530ede 0x1e5a3a9c2ad101d)))) (q (q (q (w 0x17cc2fe8c170a9a 0x14262848693094a 0x1a422a6c8ef1b81 0x21461f46939a02) (w 0x228e397876b0da6 0x1112516c7ed0bd1 0x2cec0ac4ac98806 0x1e3a5a0cb93102a)) (q (w 0x6041874ba58b8e 0x357611c8aa699db 0x359e21d842d0269 0x36726b5c81d0005) (w 0x7b42a18d7f878a 0x8e418782f31b2f 0x365c1854dc18006 0x37040be82ad0472))) (q (q (w 0x215c5a04d978006 0x37040be81811b2e 0x253a5a0c0350006 0x60436d869f027e) (w 0x1cdc3b98d5d02fa 0xc5a085f3182e 0x29ce53980029683 0x35762fe85f30f2d)) (q (w 0x1e2a6cbc2f30619 0x5aa6e0c731037a 0xcac1968485152e 0x95c2b64de189c2) (w 0x3a407384390b06 0x4f40cb8165098a 0x1fb42f581750402 0x79c5c988151bc2))))) (q (q (q (q (w 0x85c6cb8303046e 0x215c6ae88ef140e 0x365e03a8b3a8607 0xf1418781eb0176) (w 0x2f1411b81590922 0xc0c5e3854d0922 0x142401a800314e6 0x3672181cb411aba)) (q (w 0x604284cbc51aba 0x2d04181854d82fa 0x28ec00143038006 0x2d06156890494e7) (w 0x150a6f0c7e90bd1 0x379624883c502b6 0x37ae39085890f39 0x2d0460b8bc71bc9))) (q (q (w 0x6045c9823902fa 0xc0c01a800314e6 0x7746eb82d494e7 0x17ac51c82ed046e) (w 0xc0e18180350006 0x5f40c08bc51b39 0xc5398d5d0606 0x41450c8c8e8607)) (q (w 0x1a36082868c9433 0x4da539c1811511 0x414230828d08d2 0x29941f6832f13ae) (w 0x37340f685430a7e 0x29cc188817d0616 0x11a60018303054e 0x124c197844b1431)))) (q (q (q (w 0x4041e283ed007e 0x7b443d854314ca 0xc44185817d08d2 0xc18182a714e6) (w 0x37340de88c888d3 0x17cc60b87910e6e 0xc2c16d84690bba 0xc0c15380350622)) (q (w 0x23bc34644698006 0x11a410b80351726 0xc18182a714e6 0x1a36042872888d3) (w 0xc0c15381811039 0x5f440e48c98006 0x1cc26e6c2a71683 0xa340cb88a916d2))) (q (q (w 0x2e4c30f8b9314fa 0xa9c6e688a311de 0x11a446480030606 0x4141464469806a) (w 0x8e415389049147 0x11a400183031193 0x604176830c96d3 0x162c3c04dcd854e)) (q (w 0x25846e685089baf 0xc0c2348b69054e 0x2cec34043038006 0x11a65e38b930922) (w 0x223a284cb3b0d8d 0x1a062f5850f1692 0xd40c0817d08d1 0x1b6a234c0031ad6)))))))))) (q (q (q (q (q (w 0x11a42f98737187e 0x35ac0c08b9302fa 0x2f3a234c003006a 0x14225a4c4910fd6) (w 0x22743b74b698fd6 0xeb26b5c713173a 0x35ac3944dcd810a 0xf141b4849f1b9a)) (q (w 0x77c4478b9f10f6 0x17ac503850f158e 0x8f418782db055a 0x16fc3cd4a078302) (w 0x16e43994d6b8b8a 0xc3a6b5cd6b0e6e 0x36ac39a4de58d02 0xf143f586c70e6e))) (q (q (w 0x5f45c9850f0a86 0xd41568a071bca 0x8e4001830308d2 0x358c3b74a078006) (w 0x77c17988470d9a 0x1b345c98b3a9ac7 0x358c187817d0302 0x1dcc3b482390a1e)) (q (w 0x14a429387290e26 0xc1818035140e 0xe3c01e83ea940f 0x2fa01ec0bb016a) (w 0x15c04e801f18ca 0xc3c0f5888f007a 0x281c18185eb0302 0x36ac366403d8006)))) (q (q (q (w 0x2f146e687710ee6 0xbcc44783691b9e 0x2d226b1c0350bd6 0x5f44408bc51726) (w 0xc0c01e8d63061e 0x11a41568a07006a 0x235401a403d8006 0x1c2c2c4873491ab)) (q (w 0x37ac23c89291693 0xda4440827111aa 0x11a450382ad0cba 0xc0c2f5803d0006) (w 0xbbc0be830e807b 0x18f4576887a88d3 0xbb40e7850f0c92 0x11a448282ad0bd6))) (q (q (w 0xf400183030472 0x73c31e865c91ab 0x17ac4b082ed0616 0xf40018303140f) (w 0x2f141d58dd29ac7 0x49c01983331b9e 0x6bc1c8810302de 0xda418e837d0026)) (q (w 0x52c32488470132 0x79c0f482370cba 0x29c42348a79039e 0x358c17685eb02fa) (w 0xc0c01a803d11aa 0x6046e341278006 0x18f45e3865d061e 0x17ac0e782ad1102))))) (q (q (q (q (w 0xc0c6b182ed024e 0xf646a803d0006 0xa9c53981e50d01 0x49e0018303007a) (w 0xeae5e28d5d0921 0x49c0f2854d0621 0x49e001803d054e 0x1ca43b98d530d99)) (q (w 0x65c5c982010a52 0x414647828d0482 0xc340c0893f006a 0xa9c093830b042e) (w 0xc0c5038003007a 0xe001803d054e 0xa01ec2ed1a41 0x1f8c39840038916))) (q (q (w 0x1aa2093c7970daa 0x1e52181c6b109aa 0x1ad2234c71b0b12 0x1c2a2a6c6a70b1e) (w 0x8dc0c146818b96 0xc2c503c30d11ab 0x2e765ce817294e3 0x358e35884550ee1)) (q (w 0x348259cc5c71671 0x52439a4d2182fe 0x373622a87349b57 0xc0e6b1830309aa) (w 0xf3434e84550cfd 0x379624784911ac6 0x123c1e68d211855 0x122c3494ded8926)))) (q (q (q (w 0x37ce24587288d27 0x1a4e6f68d210d26 0x37f635f84550f39 0x37f423c8d211bc9) (w 0x7cc00186930916 0x248c5e546938552 0x37366e686a89c07 0x14141e28a8f0f65)) (q (w 0x380c6f28491189e 0xc6e6848b1ac6 0x7cc0018dfd03e6 0x2a3e5e3848f178e) (w 0x1e5a349c2a90d26 0x1dca701c791158e 0x317a702c6cd0906 0x381e249848f08f2))) (q (w 0x2e4c11c8dcf0c3d 0x5fc245861f842e 0x2354349830b061a 0xc349830d0616) (w 0x69383e6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14966702233),(2,14794586003383372562438),(18,13355909257),(23,896317493198766215),(26,1425454),(30,106115422748817),(76,113261375783055),(77,9224435015574619799756),(82,114908562792582),(84,126456051982451),(97,1121528813870317752),(102,1121528813870399695),(105,927847080650039343),(128,1040432681274515591),(141,552179897360348958132444479634),(144,1094477525197996179),(147,8855274926078627643504),(168,12483526811),(169,9224466481941360115771),(171,113259361820719),(172,1116992773615968284),(173,130307094700046),(199,14966284366),(202,1819509228529057826),(205,255045873673483133110011969546),(208,702631914976534584),(209,10847144912192706764806),(224,1342104577880973322),(225,262473513392659556898819031050),(226,1342130966965346314),(250,68723839295535),(251,72846451448275597360603281),(252,122608097140875),(253,12483264526),(262,851277098341679246),(276,277328793864097632645758074896),(293,1085495067505336465),(294,11289920813158069854226),(303,36272091640008663909163026),(305,1427417854162581457445396562946634865632149570),(308,927843788289163311),(311,2535595863433667105373334754680874),(312,1523835),(334,133056343490679),(355,69521204567150204940370054),(367,75263602219316446341030067),(381,4464648029931456340016),(385,9150512904347958583343),(393,1468229558448218118),(396,549497982371119151),(401,14794739153262386675778),(410,495439392874512422),(412,1040450824827379878),(419,1035941177416278150),(422,8670969628123868012686),(426,8486502188486216564879),(428,549710666226122040264730263696),(437,927847088837361711),(439,2474738728081079476284038643400710),(440,262466865186225991416331452422),(445,128656686547147),(446,113263389532298),(447,128656552321162),(448,128656686538890),(454,824202166880567343),(469,131955220938844),(496,1130537113307701449),(500,1085494517279621265),(503,131955422773392),(504,959381633421082768),(508,38689869429201336562630685),(509,1522279351851835410),(514,133055135768722),(520,7545373322689643506665528953864244),(521,4362567728),(535,119311173279886),(562,1121515617918664857),(564,1117024661198004336),(575,15053106169082238533698),(579,1810588),(580,8590958680),(588,67405215344333396605190222),(589,194621209362531),(590,15705358563),(592,121510196502728),(593,16242229475),(594,16242262243),(596,299613227610234533880162320418),(600,531485236149411907),(603,8892326058356624605360),(613,4612231017211802476632),(615,68727396507755),(616,15053083660431359901748),(618,5302083631),(628,563012083009732682),(636,9261323982526869790862),(644,102265050841102),(645,122060086124691),(648,1126029113217859771),(662,309521886523473356839325499480),(668,9187564043226112524439),(678,1035927980054863896),(679,8670987650768647307402),(680,7785075503138941591602),(681,7785075503138874343474),(700,8892371093803075444872),(701,1126029111338328203),(712,14352107386729908715574),(715,38690238458687543006732348),(717,316950433490470847659435851833),(719,131957100691567),(747,9039481125597648617532),(769,14351864145614343323654),(770,563012083009683516),(771,14499438098204019736582),(772,1747451634491129890),(773,14942159955973048975366),(774,15089733908562725388294),(775,1842027226665910306),(776,3318025),(777,3186967),(778,14462490561363849658374),(780,3318039),(781,1769969632627982370),(782,70376328233039),(783,62266800982128803013853231),(784,297135835857880420980431011864),(785,4390680905253208326191),(786,8228094636420488282251),(787,3186983),(788,3350823),(789,3186987),(790,999917878022160519),(791,3350827),(792,118761216139399),(793,4390680909651254837295),(796,136901546647641),(798,9224286370945775779996),(799,3350845),(800,124804368777350),(801,2028448957264014187361744988487686),(802,3187015),(803,14647165200672710262850),(804,8929228537758970462378),(805,1035908187906162790),(806,15052993570294320398402),(807,1089951383434608754),(808,576527830633791591),(810,34458075586179676921987090),(814,137454725710001),(816,1080944184179867760),(817,702641815480746012),(818,66524816007216),(820,4612235521361185693788),(821,132506655146185),(822,277331515939669829996165791810),(823,1116972981198831736),(825,8855486620552499159242),(826,67074236309554),(827,1053922586415644778),(828,657604719695413264),(829,544971292731129894),(830,9224462037722206527627),(832,102266796204086),(833,68727597809719),(834,1085496716571312273),(838,927843781712404495),(841,67404735733507025185800239),(850,8670969627573977489550),(855,684627416971264024),(865,8670969628123867496587),(869,1024088),(888,1053969320358043852),(889,8966203103345542553794),(891,1121528813870244045),(892,1040455772629557383),(893,1044962120432017543),(894,1040453573807628423),(895,1044962121035997319),(896,8634076139976448901321),(897,1094496769738727571),(914,15435874397),(924,131957099815024),(937,136904768495769),(939,66524816048183),(975,8855301942176215605295),(976,109408990912586),(977,126457662546031),(978,121510599205058),(979,999912930287362190),(980,131956831797359),(981,576496490189807633),(982,1117019161626460249),(983,483350),(984,136351925075990),(985,1117024659184681049),(986,133055404171465),(987,8670969628123868012742),(988,1117012018828288152),(989,1094503917638443206),(990,119310703411353),(991,126456320278555),(992,70377133752430),(993,1080990364070625361),(994,309521886523491371237633654873),(995,100615380738099),(996,100067236438159),(997,119311240405195),(998,67103389830416842886758542),(999,954878033860771985),(1000,584374197285134641396436189324),(1001,1058448728514674830),(1002,4058747597217511890986),(1003,1089984367642468430),(1004,828762948495417479),(1005,14026801240),(1006,62126769504303),(1007,8855139778499468304443),(1008,828762947153240211),(1009,828762945139204125),(1010,70376328200209),(1011,999911280751091847),(1012,1917051),(1013,483342),(1014,136354878374007),(1015,4058765613815044628494),(1016,8965991420966902775942),(1017,136355079839911),(1018,4169459592354651783206),(1019,132506722082992),(1020,109962371203209),(1021,122059818082454),(1022,36574359983911165934223398),(1023,8892366588004559020166),(1024,9224435015571264102539),(1025,3691192334),(1026,576529476142719032),(1027,68723839295544),(1028,1044962122311065775),(1029,9187564043226314105007),(1030,559606930624056423382736355374),(1031,136904768422041),(1032,851266649557827642),(1033,873801142584434822),(1034,8634004038396240904239),(1035,80273610948732),(1036,864771402066083904),(1037,837749804301860922),(1038,12953518240),(1039,247613398103517356856889901090),(1040,127007553347786),(1041,1040432131049119914),(1042,1117005969500332110),(1043,819735405792378934),(1044,96768768458891),(1045,106115489980576),(1046,1040432131183337622),(1047,136905573728409),(1048,16107135088),(1049,14315123807345938333762),(1050,1080977173152391232),(1051,619028659481759493526752977030),(1052,1126006022265569458),(1053,1004406083547447435),(1054,14899765398),(1055,1062978718233223343),(1056,1117025761380720704),(1057,1116998272918937664),(1058,1085473625686343855),(1059,1094504467595583658),(1060,1121524408642306150),(1061,1040453573673607310),(1062,999913480378720398),(1063,16644571265),(1064,133055471313042),(1065,132504104698016),(1066,67103057766500568564629638),(1067,15704998011),(1068,1044962120432017583),(1069,1040432130981970062),(1070,85766269542459),(1071,576529479699947630),(1072,1053928081825734717),(1073,927847088032440384),(1074,15503745190),(1075,783706608773414958),(1076,999881590447358086),(1077,927821796849270862),(1078,842269899086766219),(1079,932347939015483531),(1080,72846340956976084891861126),(1081,132506722082991),(1082,1058470171139219631),(1083,999917878827466899),(1084,115462613680263),(1085,1117025214578606256),(1086,131957099716711),(1087,1130538209128112274),(1088,16644964481),(1089,8855491110951476633678),(1090,132505715417264),(1091,72543740508641409404895374),(1092,131957100232815),(1093,127008090218643),(1094,7584022545),(1095,137454725710013),(1096,131955691233424),(1097,38690238458686994794610744),(1098,8523395675534191108231),(1099,68723839270941),(1100,4501487472134567878682),(1101,4612167936026263920666),(1102,517946946456313882),(1103,4722929496602458988573),(1104,38690238463189494776291420),(1105,101167352037529),(1106,38690238463185095320100893),(1107,9150512902143969075257),(1108,4058765613814977445902),(1109,7121163874714264961164),(1110,247607957051741242705001398278),(1111,2170465435547780508135207559380998),(1112,531455546046595097),(1113,797197610338533390),(1114,4722929496602458939421),(1115,8191291231259122057351),(1116,53199193063047703353057306),(1117,103912439291960),(1118,97315369525308),(1119,16309379294),(1120,69823804902845401987997718),(1121,97315369525304),(1122,1116998270905163831),(1123,9150639005139001606187),(1124,1085473625619226777),(1125,1085484072456282306),(1126,4058747597217444741134),(1127,1126029114626760843),(1128,1126029114626662539),(1129,463901001410535438),(1131,4353895502947090317359),(1132,96216797241383),(1133,1058448728581857422),(1134,517946396499173414),(1135,36876591447815424003498039),(1136,531455546046693401),(1137,545000429789265945),(1138,12685009038),(1139,7583948829),(1140,116006664765466),(1141,1089984367642452046),(1142,1080959577744744497),(1143,128656685785135),(1144,75264524642088524738650291),(1145,999917878425231510),(1146,127007486197902),(1147,7084252354570109820987),(1148,122059884912775),(1149,121510599155912),(1150,132505044336841),(1151,138003206168711),(1152,9150670557827942711496),(1153,8389574766),(1154,106115422945456),(1155,7084387452663326171179),(1156,127007485812883),(1157,1121529363693240532),(1158,833230805940977686),(1159,8191327261709301309643),(1160,9187577558973267247304),(1161,8486326530506415587462),(1162,7121163874714264961163),(1163,9150454358654328242328),(1164,1094477526070509718),(1165,9224466514380846350490),(1166,1126006022265454746),(1167,1121502422369566873),(1168,9039481125597648486460),(1169,576529479028400157),(1170,1572993),(1171,1126033512673812693),(1172,6174621755),(1173,1094498968359362743),(1174,562985691509047322),(1175,576527830633832558),(1176,563008783468085327),(1177,127007620407462),(1178,8966176068551893532811),(1179,66524816048153),(1180,508967236334600206),(1181,62127709175822),(1182,1121528813870252208),(1183,869298094524833945),(1184,1085497264380575836),(1185,58830046748701),(1186,16175136976),(1187,549497984988602410),(1188,601696894284350887331099623488),(1189,8523269556600267137170),(1190,8892375597952794116272),(1191,5301813265),(1192,3959660566),(1193,16309272763),(1194,62871522110311706454532236),(1195,127007687565462),(1196,8389214234),(1197,67103057766500568564818064),(1198,999913480378343563),(1199,9224471048769685119159),(1200,869297544769020057),(1201,14026801244),(1202,14563672156),(1203,9224489063168194805970),(1204,133606435250378),(1205,1126033511599218739),(1206,237590),(1207,60478441734161),(1208,5301780497),(1209,105563586011200),(1210,9187577545775973195927),(1211,9187577559523492823249),(1212,819746951604134034),(1213,70376864997449),(1214,15772401851),(1215,1089954680828477532),(1216,8966153550553824026798),(1217,9187559539076259971256),(1218,576529479699906619),(1219,68726926540880),(1220,5071204110804741054825783316865158),(1221,122060287918215),(1222,563017027993165874),(1223,999913480378728583),(1224,869298094524833937),(1225,8191286724913869807751),(1226,69521425955102886645530818),(1227,563016481593065532),(1228,1035929081647349934),(1229,1121529913650503881),(1230,74961592125354319019557047),(1231,16107044957),(1232,67076383981627),(1233,8191286724913869758603),(1234,9150666051479267909830),(1235,950360688727310483),(1236,576527830432440423),(1237,1121523315976560841),(1238,9150666051479267770566),(1239,1121530463808970968),(1240,68727664689226),(1241,121506437742674),(1242,1121502422369616022),(1243,8590958672),(1244,3691200537),(1245,67074169126954),(1246,50582501416989),(1247,132506721951920),(1248,9224489063167255265458),(1249,132506990543019),(1250,9224457534123116462282),(1251,73450951463264434129584322),(1252,495439944778072081),(1253,127008090243279),(1254,2048207),(1255,5301985309),(1256,576496490122706969),(1257,15704342621),(1258,1121530462130938039),(1259,116560246309013),(1260,5906235457),(1261,6174736449),(1262,75264524642054433703206971),(1263,563014832325771329),(1264,1117025214175772872),(1265,837771247530205330),(1266,999917878626377875),(1267,70376663900239),(1268,1085489020191482032),(1269,72845935029523422786298017),(1270,1035943925054292115),(1271,137451504287898),(1272,1080949678650548271),(1273,68723839295536),(1274,549497983914860570),(1275,1126033512673747122),(1276,563012083009732687),(1277,1094493470600011923),(1278,1818747),(1279,619043469044415206315850285190),(1280,8634076139976448901318),(1281,68724443275293),(1282,9187573055923462799573),(1283,7121289990348781879448),(1284,68726658031645),(1285,62127709175825),(1286,9224466514930870706330),(1287,1040446976536535187),(1288,9187564032779745771696),(1289,136905372786896),(1290,9187564043217320550460),(1291,9187564044322335940742),(1292,65289816507440175504367752),(1293,5301837841),(1294,576527830231138359),(1295,596749969572003696644192960572),(1296,50583038287901),(1297,70376663965806),(1298,563016481592844317),(1299,67078129066063),(1300,7158129430352400441490),(1301,72846340916443688849703106),(1302,9150620988538381877358),(1303,101713416036400),(1304,1117024664487215270),(1305,1121528813870399686),(1306,576525631207882811),(1307,58829241442374),(1308,106115422879904),(1309,132504104689824),(1310,1094507216374653129),(1311,9187577545772281372720),(1312,122060287426643),(1313,132506923630768),(1314,136903694680181),(1315,8389279773),(1316,1126003273486254131),(1317,8191291231262544846987),(1318,66498742345056558871937164),(1319,122059884716167),(1320,116006664765514),(1321,1237018),(1322,1121502422705299616),(1323,8191327213322936860743),(1324,74962256293718163120087240),(1325,1089993170111594694),(1326,123615579938415747535069194),(1327,1085473625686147217),(1328,136904701657289),(1329,9187564032779678744770),(1330,132506990485680),(1331,977397129965658290),(1332,70376328200271),(1333,1040453574210011271),(1334,75566792792319196128297106),(1335,9224218816400803995787),(1336,869298094524825752),(1337,1085473625417654417),(1338,15772180667),(1339,1062978719844131005),(1340,129205569806490),(1341,1089998118316605641),(1342,1237006),(1343,1094477526137757862),(1344,495454788252196878),(1345,8389263389),(1346,1121529363693240521),(1347,101713416036412),(1348,1085473625417711761),(1349,137454725906634),(1350,1121502422705299632),(1351,74961628933260876425723951),(1352,1044962122311057582),(1353,8929061901822569136274),(1354,1062952877964779659),(1355,1269774),(1356,127007485771918),(1357,842273746773524627),(1358,1085484072456175761),(1359,136903761952962),(1360,14563278913),(1361,106115490054193),(1362,1040453574210281607),(1363,1121502421899804825),(1364,1121529363693281496),(1365,9187568552323835470040),(1366,1121529364297220297),(1367,1121523865061171353),(1368,75264155666690596819886233),(1369,9224462011331243327658),(1370,1121529362619441353),(1371,1103497920874348738),(1372,5302083601),(1373,9224471048769685110966),(1374,127558852821199),(1375,576529479498580071),(1376,1126036812349587669),(1377,1171515),(1378,1121531013631901880),(1379,132506923434129),(1380,1094493469995614355),(1381,70376462573671),(1382,8375353294700285845542),(1383,9224218816399394660499),(1384,8191327228718113062938),(1385,136355549880537),(1386,616559428347356915480281186364),(1387,116009685147786),(1388,999917878424813703),(1389,12214575158),(1390,8389328961),(1391,1117006520397512823),(1392,9224218816400803971211),(1393,770176012641493006),(1394,1116992773347090489),(1395,9224430485583491883162),(1396,67103352657652184336949262),(1397,8389599257),(1398,1094503917571096746),(1399,579423041480217957366827696266),(1400,113809520967815),(1401,6457126115808912089148),(1402,5301985306),(1403,576522879072960559),(1404,68727597441077),(1405,117269494144196338226946082),(1406,9003105606939492958390),(1407,576496490391183385),(1408,122105197422654854925770786),(1409,576523981604839483),(1410,100067437764751),(1411,119309226336310),(1412,67075712458778),(1413,927841586246377526),(1414,1126033512673779925),(1415,792729752825897095),(1416,1085463728873414798),(1417,9224430486133851676826),(1418,8892398111550401233038),(1419,102266795638806),(1420,72846377854976078946623630),(1421,132502896590990),(1422,8191286724913870004363),(1423,8486322025257252274310),(1424,896312544523829383),(1425,11745411214),(1426,1085463728604979342),(1427,70730351734181270345859210),(1428,16779141315),(1429,106113610784913),(1430,1094478076094660755),(1431,8117414157133615882380),(1432,70427603630808318149271692),(1433,1126003273486385299),(1434,74962293182699961126068424),(1435,990879889489084564),(1436,58830046748698),(1437,237582),(1438,114363102011527),(1439,752161614132011022),(1440,106115221397657),(1441,8191327255111224582282),(1442,130303940485262),(1443,1117025214578606255),(1444,1116994974384054330),(1445,8929224046804464746642),(1446,873796744135131270),(1447,75566829861463123251609746),(1448,8486502188486216564870),(1449,1121530461325639864),(1450,1040432681274695830),(1451,752166012648308758),(1452,132506721845419),(1453,8523413684433464967302),(1454,117111881121927),(1455,133056611958907),(1456,127008761307302),(1457,8523413689381267292294),(1458,599232499111764944048062873734),(1459,1130512370671730834),(1460,12483526670),(1461,136905439699145),(1462,72543740526655808182812814),(1463,132504104689848),(1464,35667554925223303713710118),(1465,127558852665510),(1466,1117020816129376406),(1467,4501487472134567903279),(1468,1067464172697141387),(1469,599232499111764944048062873743),(1470,127008760782983),(1471,752161614064861198),(1472,999917876545765523),(1473,74962330040150511674638482),(1474,128656753631382),(1475,1062978719843958827),(1476,1121528813870399654),(1477,1130528314731618442),(1478,36876591452328371157786674),(1479,1126029114627170474),(1480,563014832191529019),(1481,113259361722383),(1482,7584022607),(1483,5301985302),(1484,43434400669721),(1485,7181295645),(1486,927843788289327126),(1487,1126032413766205610),(1488,131950053392449),(1489,68726859554871),(1490,136355146326136),(1491,1427417854162500322854617336213607913999630402),(1492,9224430507024572563610),(1493,927847080649941007),(1494,8929021365024385925136),(1495,103915661418662),(1496,4722929499351238008861),(1497,6936818044912077586578),(1498,75565021909394468820607146),(1499,9224245838549129494703),(1500,8892204438074390962322),(1501,1126036262593773746),(1502,1116998273120755879),(1503,70374918840337),(1504,68726658031642),(1505,1126002722925133966),(1506,131955220938833),(1507,1278045),(1508,1117025214511497392),(1509,1116978479696125980),(1510,39881627066971635936309555118835105932),(1511,102265051127866),(1512,66528036986897),(1513,73450730043775005798588550),(1514,100617260753031),(1515,8670987641421523443850),(1516,68727664689178),(1517,9187519004479986278547),(1518,10470031448),(1519,6936818044912077586583),(1520,8389533713),(1521,9224430507025579335855),(1522,8375371309099063795754),(1523,576529479900569625),(1524,8191327261707488919698),(1525,1040445325188653191),(1526,1040455770549117063),(1527,130307765969102),(1528,96768768532615),(1529,8523269561548874842287),(1530,1062978720112394410),(1531,1126032413766205615),(1532,1121530463741853880),(1533,1121529364230226104),(1534,15906234534),(1535,134705611301043),(1536,1121528814205984944),(1537,8597223194668955984042),(1538,67078129041473),(1539,4362567736),(1540,35737819283481),(1541,7600707137191037755434),(1542,864793391291850816),(1543,131957033476281),(1544,72846525446946367144100034),(1545,111612913737874),(1546,1121502422638190768),(1547,2031745),(1548,1121502422369714342),(1549,136355549880529),(1550,1117025214175617200),(1551,1121523865061171383),(1552,133055068455091),(1553,134704335896755),(1554,5503410205),(1555,128651182596171),(1556,9039854957905986379926),(1557,9664438288),(1558,70428415494743934446977218),(1559,96768768655499),(1560,4722929499901061374059),(1561,133053390676119),(1562,1089973376754573478),(1563,1099011915513610422),(1564,9261355500028216926374),(1565,8634076139426289926282),(1566,1080977172481056822),(1567,3959660558),(1568,563008781253206045),(1569,563017027590438941),(1570,927841582420713487),(1571,8965991418767879520390),(1572,481917598943272974),(1573,35738087718941),(1574,132506923163790),(1575,7584055375),(1576,68727597850734),(1577,4612235521361185701980),(1578,4612235521359776063548),(1579,73146875099735434166681735),(1580,4612235521359776063517),(1581,101713214709789),(1582,128106460790951),(1583,113259362353233),(1584,130303940485286),(1585,75264635363083714307678358),(1586,114912791191690),(1587,8929260061856313491623),(1588,5091484043015791735335549048086702),(1589,69521425955100687219212422),(1590,74962293209700666021634215),(1591,101167351849095),(1592,75264635363083714307678375),(1593,9224466535820987424915),(1594,7158129430351393734795),(1595,138004951490731),(1596,106114684551309),(1597,1121530463808970936),(1598,85772310077578),(1599,129204428857510),(1600,1085473625619234991),(1601,128103306305670),(1602,1121530461929611447),(1603,8892272009660383592600),(1604,56826413423919739052351627),(1605,1121528811319943351),(1606,16778993815),(1607,101167352135833),(1608,563016481592803357),(1609,1094478076094857386),(1610,9224489063168194601143),(1611,10470252679),(1612,9150666051479267631279),(1613,106115422945455),(1614,16443654355),(1615,8929151952371149840465),(1616,1090003059340124272),(1617,1080992567255072880),(1618,1116978477884440669),(1619,4746470121423339370177796216602652),(1620,563012083009413149),(1621,68727060914236),(1622,123615100178949695544115210),(1623,1126002722589614234),(1624,8670811983992216232071),(1625,1094478076094898346),(1626,869298093987963025),(1627,6936818042713054355603),(1628,7121285483450149871763),(1629,1062978719843836074),(1630,1053969871388590215),(1631,792729753094332555),(1632,1103498469489172659),(1633,1126002723126632587),(1634,824254950485901447),(1635,103915594236043),(1636,6936818046012461760659),(1637,75564763636960839488323731),(1638,1126029114626941098),(1639,101167352135827),(1640,1040432681274720431),(1641,9187568547373482705079),(1642,136905439903928),(1643,9187577545776577298584),(1644,1099011912291991699),(1645,1126003273486426259),(1646,8486430115490425069607),(1647,128658296397871),(1648,9187564043226314096814),(1649,481918149437243418),(1650,58830046748731),(1651,4243215040154167599151),(1652,56221544654215406439940154),(1653,15704481907),(1654,869298093987930257),(1655,517946396499173398),(1656,8633913996085943459883),(1657,8120926288),(1658,837753101695549498),(1659,102265050841115),(1660,569508638435044727787111186479),(1661,3154354193),(1662,837755302262030383),(1663,495422350444281873),(1664,3959808017),(1665,3154329617),(1666,481920898216353809),(1667,1085495067438227601),(1668,149740858133928029486236061870696503066630),(1669,16645005529),(1670,576496490458308633),(1671,106662896787594),(1672,495439392941662246),(1673,43433930907686),(1674,3154296849),(1675,102266796662923),(1676,869298093920878737),(1677,619026846056127575136335683754),(1678,137455598461123),(1679,9224471048768611377335),(1680,106115489833105),(1681,130307631538351),(1682,1067467471634702478),(1683,6936696433977169379421),(1684,123617277192009961460531234),(1685,837770698042949747),(1686,576527830432489579),(1687,15571148995),(1688,13623853115),(1689,101712409403439),(1690,999913480378695695),(1691,1058442681200525451),(1692,932341891634380939),(1693,13624123418),(1694,113811198886023),(1695,1085497264380575832),(1696,1121528813869990059),(1697,96218677100593),(1698,96216797290539),(1699,563016478237351991),(1700,14351864157160289263626),(1701,8892393598598616047680),(1702,74960485185556822413393984),(1703,35738154885145),(1704,4362534960),(1705,68723436568605),(1706,6936772996820303560852),(1707,126456052375695),(1708,62126769504304),(1709,576527830432407599),(1710,1966209),(1711,563012080190840879),(1712,495439392941662250),(1713,1117005967486820430),(1714,14942159963120948363279),(1715,8228198217561643622548),(1716,68727597850684),(1717,16241868923),(1718,563016481592844347),(1719,576525630872313915),(1720,1089999766509469807),(1721,16643981405),(1722,702631914976534576),(1723,66526628143121),(1724,1126002722589614219),(1725,75565981140086300442050708),(1726,122608097312922),(1727,14027030656),(1728,130307094700186),(1729,9150638973249540481127),(1730,576496490458243089),(1731,1777789),(1732,70377133735996),(1733,134702188167317),(1734,9224466540772346929322),(1735,7600761188634916823101),(1736,1080992560543662159),(1737,116561655906381),(1738,105563585773582),(1739,1171485),(1740,136905372786877),(1741,927820696666472540),(1742,10470031440),(1743,1121528812595069073),(1744,1982587),(1745,927847080649941014),(1746,927847088032055318),(1747,932341341542989959),(1748,8892271992068801568913),(1749,136351925075995),(1750,131955220668523),(1751,9187527987483609186358),(1752,1004408832326566042),(1753,126457662529583),(1754,8228243255208392794269),(1755,1103503417291497651),(1756,96218677125262),(1757,102816082436238),(1758,927847086824095791),(1759,16242262139),(1760,8855491099955487432747),(1761,927802550496223279),(1762,1080977169931305048),(1763,1080977169931305052),(1764,495454788185014286),(1765,14832836736),(1766,1116994972370542650),(1767,131955220668463),(1768,14026473537),(1769,1035941176207589454),(1770,113259361722394),(1771,1053968764628787306),(1772,85772310036623),(1773,515036254834863527255426039944),(1774,10402521135),(1775,131951865233435),(1776,128651451351150),(1777,453131393819546643773136429070),(1778,9150512885655724359772),(1779,16644006008),(1780,70376932089882),(1781,136351656673399),(1782,7121289975502086013007),(1783,1058470172212813978),(1784,6309507128873169551496),(1785,122608029384762),(1786,8228090117976245878932),(1787,12483518599),(1788,1094506666081501295),(1789,1080925487582634032),(1790,136349643407449),(1791,102266795638811),(1792,72543149798428957554991151),(1793,936828445408493674),(1794,113260167405646),(1795,113259362386008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577354,get4 s2577354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123c615888d133d 0x267e0bf8a7091ab 0x29c66f284791bf9 0x7cc001899f0c3d) (w 0x187e245830b061a 0x381a4cfcca50f39 0x37b43b94a7194e2 0x37b62478bc708f2)) (q (w 0x325c5998c831bb5 0x150c6c081e303de 0x1ecc11b83c50496 0x358c5e38c4f0922) (w 0x17ac5388ded1a42 0xaa434981f30006 0x2e230fc48b0c3e 0x324306469383de))) (q (q (w 0x2544326807d0102 0x1b3422787eb1aa6 0x1ac4371874d0e52 0x313c1e887730ece) (w 0xf141a78543024e 0x7cc001848f0922 0xbcc0f281ed178e 0xbcc54741278c3e)) (q (w 0x376e6438542951f 0x49a6f6c2f317b9 0x49e30f82ed0916 0x49c15482ed151d) (w 0x2e4c53e41278c3e 0x2a3e01b81108c3f 0x273e6b189cf1795 0x12446b183cb0f65)))) (q (q (q (w 0x220c2ed4e09891e 0x122c0694e0b8ee6 0x1d2a069c1270e46 0x56c6a54e0d88f2) (w 0x2eac2488c4f0e8a 0x49c706848b0e7a 0x109c07540d381a6 0xc22093c16502d6)) (q (w 0x5fc5444d4b846e 0x383e3d787289513 0x17b252fc17f14bd 0x383a708c2f701a6) (w 0x2e5c5ce4e13972e 0x385609e8172973b 0x2d4270bc4210885 0x386614684490062))) (q (q (w 0x312270dc4731c11 0x1372624c0790442 0xaa44ea85af08ba 0x387e23c8c4e9c3b) (w 0xbcc18581e702d9 0x3822711c1831c43 0x5fc6ea4e25978e 0x389e0b6816f027a)) (q (w 0x3892714c7af1b99 0x38ae11b80b900da 0x29c2716c48502d9 0x38be179830f02fe) (w 0x9c45e389a104d1 0xbcc1838d5484d3 0x85c17983089aab 0x29c40bf8e0f1a26))))) (q (q (q (q (w 0xa2414380ef032e 0x264617989908613 0x2752689c10d14e1 0x383e2ab856514ce) (w 0x38c62d784bb0add 0x60c10082f31545 0x1302551c81d1726 0x307a719c4410b4a)) (q (w 0x15547198437097a 0x383c1448c191c62 0xa1421b84c69c63 0xa3425e84489c67) (w 0x15644ea85af1c66 0x383e7078e310ac6 0xc24718c0ef1739 0x384a184c10d0512))) (q (q (w 0x26fc1854e3381de 0x19c7134e358472 0x38d47128e2785e6 0x12f42338423083e) (w 0x112422188690676 0x159437e8e33051a 0x434707830904a6 0xc2670882f701a6)) (q (w 0x1bf6141843d098d 0xcc422384bd0fed 0x38ce335823908ce 0x4c7198e1b1c4d) (w 0x3ac37e828f0356 0x100c1fe856104d2 0x34c086831f07ea 0xc241548e1105ee)))) (q (q (q (w 0x119c210856e8dfb 0x1124221833b097e 0x34c08686fd051e 0xaa470980ef05ee) (w 0x38bc5ee46fd8612 0x28c4221844b0472 0x1bf42b1856504fe 0xc241548e1301de)) (q (w 0x384417b80d3021a 0x112c6f6830a8613 0x15644ea8e1d0472 0x38440f982a91332) (w 0x3bc70c46fd8612 0x7cc4cc85651c26 0xc2470882f701a6 0xc3c0bf8d129c37))) (q (q (w 0x9a407582f31aaa 0x37dc47c83f507fa 0x7cc14789130012 0xc2417b80d3021a) (w 0x1bf470d8e1301de 0x35563ed89e084d3 0x355468983eb1c55 0xcf42258467065e)) (q (w 0x110c5a88355004a 0x3bc13485650892 0x384418486fd1c26 0x9a617b80d3021a) (w 0x1cda184cc230b5d 0x7b46ed433d8292 0x2a34188835585e6 0x26642ac8e1d0472)))))) (q (q (q (q (q (w 0x34c0f98e111c1e 0x312434e46fd85ee 0x373422a87b30f1e 0x2f2a46ac10d11aa) (w 0x2f1c2478dcd12a2 0xc2a689c99112a3 0x1a226aac23905e6 0x1d403c83c31a62)) (q (w 0x272a70dcbc702ee 0x224455e87b90ac2 0x256c70d8d551836 0x7cc4cc8287067e) (w 0x9a417b80d3021a 0x137c71a4d559c22 0x158c5b088d507c2 0x34c45f8d55050a))) (q (q (w 0x9a437e8e1105ee 0x150a6aac0ef021a 0x1bc44108e1d8726 0x389e1f2823d0de3) (w 0x3554077810d1a25 0x1bf6134810d0dfa 0x255a689c0791855 0x17b26aac5ed0aca)) (q (w 0x6c443c8e2b8aca 0x38be144828d1aaa 0x38ba719c9a5088d 0xbdc06981f30dfa) (w 0x4f40b646fd84d2 0xbcc03381731c5f 0x119c70d8423083e 0x272c60783391c4e)))) (q (q (q (w 0x2d8426285610c82 0xaa408685ed067e 0x41c08486fd0506 0xbdc06988bf01de) (w 0xc7c379433984d2 0x1104210899c8de7 0x38de42a86f30ade 0x8e443d8e1516f1)) (q (w 0x25141db83b30026 0x137c6838e370636 0x41c08480ef07c2 0xa0445f849d1776) (w 0xe3c71643b38552 0xe5c24243e19826 0xf0c029816d16f3 0xc7c009806707c2))) (q (q (w 0x160c07582f30ade 0x7cc42a8e1b1122 0x4344a843e1821a 0xbcc033816c92a3) (w 0x1094448801312ba 0x10f42b785830852 0xf8607783e10636 0xf84595c17f1655)) (q (w 0xce424e83b312a2 0x3bc1408109020e 0x22fc37e82a903e6 0xce613482f701a6) (w 0x389c379895b051d 0x22fc4ab8d55067e 0xd04379895a8767 0xf86147891310f2))))) (q (q (q (q (w 0x110c22587db1289 0x2dd468383e10aca 0x34c0f985ed0766 0xaa419c826905ee) (w 0x15844d643b38dfa 0x17b44ab833f170a 0x161c39a43e1917e 0x30ec23345618e5a)) (q (w 0x1c5ae808d11fe 0x127414789131776 0x25465958bdc8de7 0x17b42b284430896) (w 0x941b18446970b 0x18c05c43638082 0x23545c286f29877 0x22fc19c83b307c2))) (q (q (w 0x43417b80d303e6 0x9a637e82a904d2 0x5cc03c81490d11 0x424320433982ee) (w 0x254c13443b3820e 0x334a134c2f701a6 0x1bce15483e189a6 0x205c4358e1f0cc1)) (q (w 0x2e744c88aa28dfb 0x9a408686f31b9e 0x2a7a46ac1970552 0x33437b8c1f0642) (w 0x1ebc40d40cd89a6 0x3ac1cb8e209547 0x20741f988910306 0x208447a808900a6)))) (q (q (q (w 0x2dac0668aa306f2 0x9a40868ccf11aa 0xaa40f989991832 0x28cc21b8c1e819b) (w 0x226c36648d589a6 0x3342e98e10970b 0x3bc1348c19005a 0x3892066c2691866)) (q (w 0x161c3c24b9d9656 0x38a44a84c338b0a 0x334077810d0672 0xc441798dda819b) (w 0x215429d85350616 0x34c0f9833f157a 0x9a4252810d05ee 0x174c2f64535805a))) (q (q (w 0x35562528b609a0f 0x31a270dc58b0f31 0x2a321f0c2a907c2 0x7cc2f683e10472) (w 0x11221f0c2a90512 0x334c12d84bd01c2 0xa341448c6997f6 0xf846344e258552)) (q (w 0xf861548289051a 0xf82634c2a919a5 0x255a1f0c2f701a6 0x1fcc2244cd381c2) (w 0x34c12d8e3501c2 0xa3413483e105ee 0x34fa716c0cd0512 0x110c22582390a1e))))))) (q (q (q (q (q (q (w 0x34c549828f01c2 0x34fe13480cd05ee 0x256c22384171195 0x38de41e8957067e) (w 0x2447c8b5d0809 0x7cc5388e370362 0x2d402b84fe9c73 0x7c429f83050976)) (q (w 0x8f403181d10a1e 0xcc41ff84489c77 0x150c29f83e70fe6 0xd8c71d80130a1e) (w 0x8f441e81ab07d2 0x34fc71c823d1792 0x3341f082f701a6 0xd8e716810d04d2))) (q (q (w 0x341a1f4cb4b11f1 0x9a417b80d306c6 0x23e65ce8a7086c7 0x1cd43ce8d530db1) (w 0x34fe3f58730973b 0x124c61583d900f2 0x112c5ee8b2b091e 0x2a4c14780e10886)) (q (w 0x9a406682f701a6 0xd8c47c4e2d86c6 0x43413480cd07c2 0x13d43dc882091f3) (w 0xcfc22389a5082e 0x34c2f688f912ae 0x9a406683e105ee 0x1e4a27ac363021a)))) (q (q (q (w 0x1dca3dcc79718a2 0xfa271cc76f18a2 0x13d40d880090062 0xbdc06981f31c5a) (w 0x38ca1f4c269019a 0x34c47c84f5867e 0xd8c1f484a505ee 0x23e613480cd07c2)) (q (w 0x1a743c78c490f29 0x30cc2f44e2d8e6a 0x3341f08e2d1c67 0xfa4444826916be) (w 0x38b647c81f306c6 0x38ee39b81bd0f21 0x267e2478e33133d 0x2f2c09f889b0f1d))) (q (q (w 0x267c6e68dfd08aa 0x222447c8e2d1656 0xf841b183e916be 0x9a408681f3019a) (w 0xd8e2dc8d5a819b 0x26b21f0c3791345 0xfa619f89a514f6 0x27b4549803116c9)) (q (w 0x23c446a828891f3 0x254453848d58552 0x9a44be84a511aa 0x43406682f701a6) (w 0x3554141853491e3 0xbdc069826912fa 0x38dc1464535819a 0x14d471b8b60933f))))) (q (q (q (q (w 0x12940f988f11c4e 0xbdc069826912fa 0x344c0bb48f1819a 0x25460778951091e) (w 0x268e6198e1b0f0d 0x25445ba82390a89 0x23c46458493078a 0x23c606682f701a6)) (q (w 0x2f724a8c2371829 0xaa46e28a7b9322 0x93c5b385ec96bf 0x31a4144828d097a) (w 0xe6c7174b678552 0xbbc0b980eb072e 0x256c0c1889107e6 0x2d840838a7b103a))) (q (q (w 0x3bc5af89ab067e 0xaa44be84a516ce 0x29ee17b80d303e6 0x1dc25afcc4f0f25) (w 0x1ee43ca4b679c72 0x29ec6e78b6714d2 0x43413480cd11e2 0x25f425283e88f73)) (q (w 0x34c53d87b916cf 0x334134810d05ee 0xaa45fd47b991e2 0x31a64d185e894f7) (w 0x34c4be8dbf14f6 0x1ee40f987a905ee 0x1ee6066826911e2 0x1e0a3ebc7d70ee1)))) (q (q (q (w 0x344e3c988f18b16 0x35563b4858b0edd 0x2cec5e58b2b14e1 0x356e0868d63010a) (w 0xcfc7138535088d 0x25f425288d51ab6 0x9a43dc844b019a 0x240a29ac2f701a6)) (q (w 0x1e1c6fe88d58a4e 0x43429a8c8b1346 0x1ee422a80cd04d2 0x60c0a6816c8a6b) (w 0x8dc0f384250852 0xbb460a858114aa 0x34c55281070dfa 0xaa422585b105ee))) (q (q (w 0x20742148e2294ab 0x25441658db71982 0x16c452a82890bda 0x112c17b80d30552) (w 0x29560778ae892a3 0x358c04283cb172e 0x34c6e789510f2a 0x334134810d05ee)) (q (w 0x14d43dc84550896 0x272c20d8a5a95d3 0x11e46294c15867e 0x16c26e2c5071ab7) (w 0xbdc06982a9182a 0x388e19f84469c37 0x34c5748e1b16cd 0x112c066826905ee)))))) (q (q (q (q (q (w 0x217a066c5350f72 0x29ec6fe87991346 0x7cc29a80cd0f52 0x1ee422a8269021a) (w 0x9a666f85e8819b 0x172c39445359346 0x1f3618e87cc8f73 0x1afa42fc33f11ea)) (q (w 0x2f72574c0cd0912 0x2ba65748ded127e 0x2d9e33f8d010d51 0x2da23e6c7cd0785) (w 0x24bc35e4ded9726 0x386e4c886a0925f 0x1adc6248c410cfe 0x310635486bf0d72))) (q (q (w 0x1f5a716cd6b0bd1 0x13d608284f51a22 0x307a5c8c5851721 0x389c4e74e2f89a6) (w 0x1aa4680867f1512 0x323c2b28442939f 0x22fc4e78e33820a 0xbdc06985ed019a)) (q (w 0x273e574844b1c5e 0x19fc54483f91795 0x1ab435486bb1a02 0xd621fcc6b30d46) (w 0x5f461a8359820a 0x267c6f646a38896 0x34c35181f3020a 0x3341fc8a7305ee)))) (q (q (q (w 0x273c574844b1c5e 0xbdc06988be87f3 0x3bc03c81708d47 0x5244c88e250cfe) (w 0x1a8c35d892f0d52 0x1afc2df82f701a6 0xfe435c851d0d52 0x1f8c3504171819a)) (q (w 0x33435486bf02e2 0x1ab60c0891e82e3 0x4146478c210885 0x112c17b80d30d67) (w 0x5c63518ae902e2 0x110c09a841d13ad 0x17b23f1c105191e 0x247e17b80d31c1e))) (q (q (w 0xfc4ad861f026d 0x6ac25e84291122 0xbdc0698c350b02 0x307c26b85b103e6) (w 0xfe4574844b1882 0x1ab448f80cd02e2 0x5c41fc80cd1882 0x1adc624867e8c3f)) (q (w 0x2862356c6a90d72 0xd6419d817d007e 0x110c146844707fa 0x112c3568105154a) (w 0xfe40b88c4086b3 0x26443f1491f819a 0xd6448f892f8302 0x112c06682f701a6))))) (q (q (q (q (w 0xd660b883f915d2 0x1ab622586b30d59 0x1adc35e8b910d75 0x24bc35486bf0d72) (w 0x5c430f83590d5a 0x34c574844b07f2 0x2d9a0b8c0cd05ee 0x354c70d4359819a)) (q (w 0x1aa435f89990482 0xa341a081b087f3 0x187e0828e190892 0xa34356c0310361) (w 0x319c61a46b3888e 0x7cc351891f9332 0xfe41ac46a382e2 0xd660b880cd03e6))) (q (q (w 0x354c36843f99682 0x256e396892f8f12 0x118430f8c230b61 0xd6417b80d31332) (w 0x2e721acc17103e6 0x337c42b83590ca2 0x2664120895b0d46 0x5c60b883f903e6)) (q (w 0x1e4c3c58ca11719 0xfe62308ab086b3 0x1aa45958d010cfd 0x187e0668171054e) (w 0x1adc45f89970d75 0x120c172813f1136 0x1afc35e861f0d42 0x5c415382a90d52)))) (q (q (q (w 0x5c606682f701a6 0xaa42e782511071 0x254420d89ca8c3f 0x223422585b10b02) (w 0xbbc186817f0cfe 0x187c37986b90552 0x1752186c0cd02e2 0x1a84241848f0c72)) (q (w 0x1bcc35c8507061a 0x25f435b85bb0c3e 0x1afc0b882f701a6 0x1aea186c2a9019a) (w 0x1ad42938953157e 0x34c35f86bd061a 0xc360b880cd05ee 0xbdc06982a707f1))) (q (q (w 0x65c10b84f487f3 0xa9c082828d120a 0x5c44be8889094a 0x17a40f982f701a6) (w 0x36fc464888907f2 0x5c4186895312fa 0xfe60f982f701a6 0xa9c1fc81f31301)) (q (w 0x29ea186c171061a 0x1e1a241c1711916 0x1e744d1879906c6 0xc361fc830d0906) (w 0xc344a98c510d75 0x5c44be86b70a46 0x33435f82f701a6 0xc2c5c988b2819b)))))))) (q (q (q (q (q (q (q (w 0xb140c0833f032e 0x323c3f18447051a 0x34c247844b020a 0xa9c4b08bc705ee) (w 0xc367088171019a 0x23bc5398105133d 0x7cc4be830d1112 0xa9c0b882f701a6)) (q (w 0x414359430d819a 0x7cc5e3848f0896 0xa9c4b082f701a6 0x3361868171019a) (w 0x140a0b8c2ed1a95 0x268c716430d8c7a 0x17b42b18b7c86c7 0x120e67a873487f3))) (q (q (w 0xc3a27ac5870f1d 0x1022ddc239137e 0xd7e05a80bb06be 0x29230fc2f310a5) (w 0x173c68f40a5803e 0x18f60f9879e8c73 0x1442351c5cf12bd 0x171c4a345118ba2)) (q (w 0x7de11d81f68de7 0x22923cfc48b10bd 0x173c64a47e38b7e 0x19b6255866c90a7) (w 0x2dda42fc25519b1 0x179c13748a58b92 0xc662e3831884df 0x2ea2459c48b1829)))) (q (q (q (w 0x17e42d048c98ba2 0x254629188a8928f 0x165a2d1c5870b45 0x161c1ac45978bbe) (w 0xdbe2e1836e86b3 0x15a21f4c48b07d1 0x25ea4adc49f0b9a 0x17cc6c4495f8bf2)) (q (w 0x7de17881f692f7 0x14b24c8c35b1569 0x1ce41ac452d8bca 0x54e2f9815286b3) (w 0x1e0a1f8c32d07e1 0x2d2a1acc79506b2 0x2c224cbca4f0056 0xc7c2b4499f8286))) (q (q (w 0x273e1278cb8937f 0x1b6a527c97d1111 0x1b5a539c69f19f6 0x4a544c69b19f6) (w 0x14943b64aa5849e 0x17a43d1c7a30f06 0x75453a8bb49563 0x21945f94a758ba2)) (q (w 0x211401a4ab5834e 0x1e12574c2a7157f 0x1e22584c78d0a3e 0x224c5a5c7910a3e) (w 0x1dca449c5e91612 0x22fc2cf4b678a4a 0x2e46328878896ef 0x20aa5d4c22b0621))))) (q (q (q (q (w 0x2ebc187482b85e6 0x21125d7c22b034e 0x1cb260ac233183a 0x1b4a60ec72f0a3e) (w 0xa3a60fc6d10a3e 0x69c1098bf107f2 0x305401a43f98466 0x30866df8c68982b)) (q (w 0x268c6df8a4f0bd1 0x12745dd4a4f92fa 0x293e4a98a4e9883 0x267618d83291339) (w 0x21a2624cc9b149d 0x21bc049820f0506 0x25c28a8a9498cf 0x83c0d282831706))) (q (q (w 0xc3c0c189cf18ce 0x296a54ac1c70422 0xcac197834708ce 0x28404581f10a2a) (w 0x71c1088a95011e 0x3124176822b061e 0x37c5144515949e 0x25f44a98514949f)) (q (w 0x2a562cf8c208a2b 0x14541538c8f04a2 0x167c2f4451592fa 0x308628a88571707) (w 0x1a52624c3d91855 0x5f40bf86b517a2 0x3256066803497a3 0x32e60be87b30d95)))) (q (q (q (w 0x1b4266cc22b1929 0x2f462c3892317a2 0x1cb2491c9230da1 0x2f46283858717a2) (w 0x2f4418782f31245 0x1e2439687810a0e 0x145466c8c210b0e 0x248c32887829247)) (q (w 0x248e28a88570b3e 0x1f8e36c8ca50fc5 0x2cac34e8be10f39 0x141c3f1873497a3) (w 0x1f8e3ce87950f1e 0x248c3f18bd10f29 0x2f8434447e38a2a 0x2fd410383be9247))) (q (q (w 0x268c28a8e2c97a3 0x1cb45d886d09843 0x22d436a4bb18f0a 0x14643c98ca10e62) (w 0x22d628a8c211762 0x2c0a5d8c1cb0421 0x1e2439b879b0a32 0x145445a8b038f2e)) (q (w 0xc2a45ac7e3117e 0x33661798ca58456 0x1eb4296c4790a59 0x17a467ac5190f0a) (w 0x33ee6b589a302fa 0x33ec610882b0f51 0x247a610c8b50a2a 0x2ea628a8cb91752)))))) (q (q (q (q (q (w 0xa9c14887b30b41 0x22d46108ca11752 0x22fc28a8b031346 0x146463445a18fc6) (w 0x1cd42df87950f0e 0x22fc2d0879d0a2a 0x326464a45158fc6 0x168628a897d094a)) (q (w 0x13dc10783071869 0x69c2f68c99094a 0x13de28a85a1192a 0x69c14385631461) (w 0x158c1d9828e8b43 0x16841838c99185e 0x13dc64a85ed034e 0x2ebc64a44f78a2a))) (q (q (w 0x290227bc51509ee 0x9a401a45158896 0x144c38084de8b43 0x1c066438ddb0a8a) (w 0x259a3f1c0ef172d 0x307c48148b5924e 0x29064d181410db6 0xa9c57482c50511)) (q (w 0x8cc3804ae9820a 0x2f9c3b9470192fa 0x2ce43b886cd0d62 0x2ea629087689607) (w 0x1e445f3c5251205 0x1c04581876b0f02 0x7cc5e38a4115d2 0x32542f6897d1346)))) (q (q (q (w 0x534167470189ee 0x69413f8c67012e 0x5fc1078211139e 0x211443d870103c6) (w 0x13dc64a823305da 0x1e22380c4f71476 0x2f2468349cf96ce 0x1c0427b8c950466)) (q (w 0xff470b856e8e03 0x2dd42a287fb0662 0x3184141827f107a 0x305424e8b470a26) (w 0x8cc0f98701117e 0x25a380c4f7192a 0x17b463b8b6116fa 0x25c2018a0e8ff7))) (q (q (w 0x29c3fd83f90026 0x78c0ef8543061e 0x83c4328213185e 0x32541198701034e) (w 0x2541e143f989ee 0x2c18d800f063a 0x1c0603583a089ef 0x1cb23fdc94f0d29)) (q (w 0x1cd2507c7310a32 0xa0c6744a418b8a 0x2ce2574c109020e 0x93c66741438286) (w 0x2d9e07787ae9607 0x2676192831f1339 0x1e1a5e4c22b17e5 0x1cca60ac7950a32))))) (q (q (q (q (w 0x1cdc398872d0996 0x3086400872e983f 0x34da633c253199d 0x14643d94c77810e) (w 0x7841af4c878f5a 0x1840c24cb98422 0x1d1a674c0bd0172 0x2e2265c74b0996)) (q (w 0x1d120afc0bd02be 0x25ea265c7410996 0x1e5c6508cfb85c2 0x173c49a8c409943) (w 0xa8c4034d1f84a2 0x17a26a5c6b91a6f 0x41c4894d8996ee 0x2a52708c24f1c1f))) (q (q (w 0x5345ee4a9592fa 0x2a564a98a949c2f 0x24410881e917e9 0x1e2270dc1d706f2) (w 0x1e5a67ac51919ea 0x307c2658cf51a96 0x240a67acd6b18d2 0x268c67a8dfd190e)) (q (w 0x34dc35a4c8787f2 0x15842c387890e82 0x34de212856c99eb 0xfe44fe8cf51b11) (w 0x21a2643ca95190e 0x34740094cf5820a 0x1ea42f44d4b8b9e 0x2a546b589a31b13)))) (q (q (q (w 0x1e2429687849c4b 0x35ac4d185e90a32 0x307c2658ca1152a 0x2a4a265c3f9152a) (w 0xcc260fc28f01c2 0xcdc434850b10ea 0xd8c2cf87a31c36 0x112c223899d0946)) (q (w 0x2a542658c87020a 0x1b2c5c843639c4a 0x132e1b189fd16ee 0x1e025c8c6cb0f2d) (w 0x17a42c385951b8a 0x65c715828e8b2b 0x16543c485870ffa 0x111c19988bf16ee))) (q (q (w 0x112c082844304e2 0x321c54a83630996 0x161c5bb89028997 0xd8c26587970f06) (w 0x132e57182d886c7 0x1b0a2cacaa505a5 0x16643ee46c38112 0x172c40d4a958bd2)) (q (w 0x6f412082be96ef 0x112c2214c879226 0x35c08286ae9943 0x3bc0828e289c37) (w 0x2a6e0838a9a9c4b 0xb6267accf50d5d 0xc02714c1d5049e 0x4a298c4930a62))))))) (q (q (q (q (q (q (w 0x172c3914e2b933a 0x14c629885e89c5b 0x38de3a189f50e79 0x183403b83db0925) (w 0x1334323864d0ca6 0x1fac3d780190b46 0x123c23a84770546 0xcc438187b4899b)) (q (w 0x168e28580110f7a 0x1e1c28c8d1f18d1 0x384433747b58f2a 0x357c3ce47b58f6a) (w 0x231e46382bc9c73 0xfe43a48e390e69 0xd8c3da87950e0e 0xfe460287488f6b))) (q (q (w 0xd8c3ca87870a32 0x246e2e7891a9c73 0x74c71c8e3d9346 0x71c0904e398f6a) (w 0x38e433785e91346 0xd8c3ca87870a32 0x294c56847b58f6a 0x52471cc48f0896)) (q (w 0x35cc720c7351c7f 0x11b23dac3630f6a 0xad228ac48f0a2a 0x319c38180e30256) (w 0x38e08382530806 0x1ed63da83631bcd 0x170c39a89350f31 0x1cd249acba50b96)))) (q (q (q (w 0x4f471c4de78b96 0x1ed61b18d730f6a 0x301c15d80ef0f8d 0x342c2b747c782e6) (w 0x1ed44be8ba49c87 0xd8c3da8de706c6 0x1ed6214816c86c7 0x1014196841718d5)) (q (w 0x379e117886e98d7 0x39163a0851f0e85 0x292a723c1870265 0x14d401a4a4b80ba) (w 0x39260438b108a6b 0x147c2928de70ed5 0x14846f387689c97 0x14d46348e4b0f02))) (q (q (w 0x379e4a9897d06c6 0x392e6f38e111c55 0x754281831d0025 0x19da714c5d11c52) (w 0x1d0a726c64b0a3e 0x393e3a087471596 0x393c180821710e1 0x112c221844707fe)) (q (w 0x2c0c14881071126 0x38a4715810716ea 0xfe425189a31c96 0x21c64a98de706c6) (w 0x1e22449cc6b16a1 0x1cb401a8b7583ea 0xd463485270e82 0x379e43883f918d7))))) (q (q (q (q (w 0x392e04881c91635 0x394628f85250ed6 0x1e042908e4b0ed1 0xd8c6f38c691ca2) (w 0xefc58a84fe9c97 0x2c560eb83790122 0x37f43558d6d0d75 0x4147038dcd08aa)) (q (w 0x75c7248b151126 0xfe42518de71c96 0x392e006887106c6 0x394623c82e10b2d) (w 0x394e60e89030e6d 0x39563658b4b0bd1 0x395e3d6851f0d6d 0x395c082814915a1))) (q (q (w 0x115422584791206 0x183c15084109caf 0x193416e86710952 0x5246f487c70646) (w 0x1dfc3a586ef0ec6 0x11342288e570f12 0x15241fc8e531caa 0x1d0472887888543)) (q (w 0xa84208c5610b0e 0x22fc725887107f2 0x390c38142a19c96 0x38ac12989ed0953) (w 0x14d6150849d0a6a 0x4c338c2531c1d 0x14d46f385cd1652 0x35b45a545358542)))) (q (q (q (w 0x193c6b688169bcf 0x1cf26b6c8191036 0x33ee3b988eb19f6 0x3912707c6cb0e6d) (w 0x232c1a64de79bce 0x1d435f850b0b46 0x30429581fb099a 0x3063b186ef0efe)) (q (w 0x1e243a5852519f6 0x26746f3848f08f2 0xd3663483f91c1e 0xd343a38add0f35) (w 0x38ac1b1887107f2 0x143c2a0434d8542 0x1ffc565872f045e 0x3152266c72d0e66))) (q (q (w 0x150623c857505c2 0x168a67dcb4b1c9e 0x21d6355873d10ea 0x37f43b988730b45) (w 0x168e22a88750a82 0x14943a085410f11 0xfe42f48cfb0b46 0x1e6a2d1c9a30946)) (q (w 0x168c3a38875900a 0x1334148836307f2 0x38460f8ccf0fe6 0x112c650844707fe) (w 0x21c47158107069a 0xd361b185350542 0x38aa1ffc4890e95 0xa841a680e381c6)))))) (q (q (q (q (q (w 0x143c5a342a187f2 0xa864fe82a0869b 0x1ca2266cae10b29 0x269a29ac72d0a4a) (w 0x27b45b2459581c2 0x21c668f8d4a8b47 0xeea4d3cba90f01 0x52c5ee49ed9196)) (q (w 0xd46df826895c3 0x385c15042699346 0x2d1c5708e2a968f 0x28943554ae18542) (w 0x4146fe86bb1796 0xa841fc814d0886 0x289657084550896 0xa845128e1b0885))) (q (q (w 0x289657084550896 0x33d45a3c0591771 0x1154512831f01be 0xd8c13482a115c2) (w 0x2896712889284d3 0x25f4134c2691a0d 0x2b846b58c6a95c3 0x2c547034ba987f2)) (q (w 0xd8c02c8ba91c92 0x2ea615084a304d2 0x31a408285270f59 0x346b5803516ca) (w 0x28923d6cae11752 0x345d487ad162a 0x2b841b182690946 0x1e2406087368f5b)))) (q (q (q (w 0x9a41b183ff15ba 0x35c5a883a30022 0x2b843d68d6d01be 0x38aa060c2a107f2) (w 0x115470d8ca101be 0x30615087ad0182 0x269c28f85250ed5 0x127442980c084d3)) (q (w 0xffc42b85a087ff 0x1e045b38c868b43 0x4f42d085610b0e 0xffc42b80350542) (w 0x145623c851487ff 0x26741508b471c55 0x12a21ffc36307fe 0xa841ff80dd01be))) (q (q (w 0x31ca150c49d0182 0xed41be43ff81ba 0x30445f82a08953 0xa861f286c28183) (w 0x31a22d0c9270909 0x1c1c293866f126a 0x1e72361c0c10f0e 0x1d24438873503ea)) (q (w 0x304361870707f2 0x1eb617081528d87 0x2c54429c9a90f1d 0x21c45f3877090e3) (w 0x19bc3c389350f3a 0x268c25183630d86 0x11e472043638182 0x30439a879d0b7e))))) (q (q (q (q (w 0x288a1b1c36312a6 0x268c3c387070a4e 0xd8c33880c10f32 0x347148d828ce3) (w 0x41c28a879c8d87 0x170c36187350292 0xd8c33884a30f32 0xfe407180c10f0e)) (q (w 0xaf2071c363001a 0x69469e436385c2 0x170e0e382148a2b 0x19c617082e90d8d) (w 0x245ae840510f1 0x1c1e00489968d87 0x159c2628c0f0515 0x15c1e0428b96c2))) (q (q (w 0x20a6115882890e3 0x94c49ac4030ae1 0xc6c18e83ba932f 0xc7c18d84408777) (w 0x269e0de8ce2933b 0x30ea511c9f30e51 0xaac50c4a258476 0x2b761ab83469433)) (q (w 0x222c5a1864116c1 0x3d4677488b867e 0x2c56572830095c3 0x16d25a3c19711b9) (w 0x2ea62698b65855e 0xf0a5e5c1d3163d 0x445a74bdd86fe 0x18125f3c321063e)))) (q (q (q (w 0x162438c4c3b85c2 0x2316462870c98d7 0x1c8438c889b0d89 0x17dc2f787969137) (w 0x1e4459c87728bef 0xdee1c8837a98e7 0x1b243a181430e79 0x146c3c541438e46)) (q (w 0x31842a14c879b5a 0xac01384469943 0x1d0c654874a99df 0x1b1a654c7450d92) (w 0x250e394872f1286 0x111c2b287f3051d 0x1e523f9c5eb0886 0x1a7a67ac5ef0be2))) (q (q (w 0x16244f34cfb929e 0x1dc42c387689a0f 0x34f61fa89a09a3f 0x352e3a48aeb0d55) (w 0x28da6b6c3f116f1 0xdb42db85eb14ae 0x17ac2398e3894af 0x1fca6c1c1490b6e)) (q (w 0x17ac0828e330556 0x360e4928d828fe7 0x155c24289eb0b61 0x17ac5098c2d0832) (w 0x305c6f249eb928a 0x11cc6c1817d13d6 0x360a4f5cd6d090e 0x27ae24389eb0c3e))))))))) (q (q (q (q (q (q (q (q (w 0x379e290836d12dd 0x121c4f58b2b1b05 0x1cf41708e0a93d7 0xf2c52b4d83924a) (w 0x383e6728d909c17 0x1e443b98e0b0f2d 0x17ac2f98e3e9c2f 0x27ac70b84730b6e)) (q (w 0x123a4f5c5cd08e6 0x11ac0a28655089e 0x1cac2db85491672 0x295c1e483c706da) (w 0x1cdc2f987290e5e 0x27ac35485cd08e6 0x284c39a46558b9e 0x385e2c785890e5a))) (q (q (w 0x385c38587f30ca9 0x295c1e2894513ce 0x1734397872908e6 0x173c4f587370be6) (w 0x195470587308cab 0x11cc4f587290e5e 0x123a32ac5cf0b9a 0x27ae22587f3924a)) (q (w 0x382e32a8a5788e6 0x123a6c1cd830ee5 0x31ac3c74e179aba 0xe5c11c84b698d7) (w 0x382c32a841f090a 0x112c2398e169c17 0x1a2232ac6551c16 0xc9c2424e0b92de)))) (q (q (q (w 0x195632a83278652 0x1a5a70bc58f0f81 0x3d43d74e1b929e 0x38a632a85ec9c4b) (w 0x38ae195832d0909 0x34f2719cdeb13cd 0x27cc39e4e3988e6 0x1cf429087429c7f)) (q (w 0x1a2c6bb87489c83 0x85c50f4d778e7a 0xadc138847313e6 0x19d250fc2e1124a) (w 0x1064212856d0482 0x9c450f8397090a 0x328233ac2e1056e 0x195433a4a1f834e))) (q (q (w 0x123c2cd8c068ceb 0x392e67287428b37 0x394e23986750e7a 0x3956147808b188d) (w 0x168272bc0030bd9 0x16864e3849f073a 0x94c009808b1899 0x121420c84250ada)) (q (w 0x1a1611a868518ee 0xd24e3c3a71251 0x1c343428c7789aa 0x253c34589030b1e) (w 0x394c2d087410e7a 0x19d633a81490caa 0x1a16603829115a9 0x1d024f4c39713d1))))) (q (q (q (q (w 0x19d43d6873d0a4a 0x19d632a8e530b42 0x22d2528ca510885 0x28145bc48b5892a) (w 0x29c30f4ad59426 0x3284109848507e2 0xd411981a713d2 0x1a0c3898b79819a)) (q (w 0x1a1a729c4870ee2 0x1a7252fc2f314be 0x2de452f4e599656 0x253c4818e590b12) (w 0x297e0a484871ca6 0x12744938d3d12cd 0x9c432a847314be 0x8e44f44a5f856e))) (q (q (w 0x2de624e8927090a 0x19d432a8a5f15aa 0xe5c59a4a5f8be6 0x3341a68034966b) (w 0x34f43f689029a7b 0x195452f85a10cea 0xe4432e89e89ca7 0x396e66c80349cb3)) (q (w 0x1c4a72ec0cd0552 0x385e3b48e5d1c2e 0x1a1c06682a9157d 0x58c0bf86950b1e) (w 0x240c0a4894f0c3e 0x19d42438e531c2e 0x17cc32a8a5f0b42 0x35b450f82b294bf)))) (q (q (q (w 0x187c66c8b2b02fa 0x9a401a823315aa 0xb1a50fc48711de 0x34f255fc00901b2) (w 0x15b455f825713aa 0x27a42428419084a 0x16846d980350466 0x38ac32a85e1143e)) (q (w 0x385e0be861e943f 0x5fc2a38aa71661 0xe7c1ce8397047a 0x397655f82569ca7) (w 0x121420c84250ada 0x297a69ecd3d166a 0x19d615b8675143e 0xadc24889c703f5))) (q (q (w 0x1dcc2398925138f 0x11cc6394a1f8cea 0x297c2d08d3c94bf 0x5247158655182e) (w 0x31ce15b8a1f0cea 0x33ee0a48cfb0ee5 0x10942b689d51cb9 0x394c67d4d3d8832)) (q (w 0x168469e848519f7 0x52450f8c7314be 0x19542438e2b0cea 0x33d43e04675856e) (w 0x1d242c38740943f 0x36b4643876a94bf 0x31aa50fca1f18e7 0x19543d64c8799ca)))))) (q (q (q (q (q (w 0x141c3e2848e9a7b 0x34f43a287490e86 0xadc1388473143e 0x1daa3e2c67519ea) (w 0x1e2a50fc76d099e 0x9c450f8ce5144e 0x5f45384a1f856e 0x33401a8baf02fe)) (q (w 0x34f667a8d1f104a 0x5fc70d4dad99ca 0x52401a8781175e 0x36b43c780cd0b0e) (w 0x121c50f8d3d190e 0x1f1433a8cf508e6 0x9c42088ab08f8b 0x1d22208ccf5056e))) (q (q (w 0x19542d084110f5a 0x1f02208c7c50cea 0x16845584a1f8f46 0x19d467a86550f8a) (w 0x1fea558c2b704e2 0x33401a882b02fe 0x5fc4a7869c8ff7 0x161c06680351056)) (q (w 0x1fb468f81490ff6 0x104424385a11562 0x1f1433a8cf50caa 0x19d463987c08823) (w 0x19d450f86550b42 0x16847078d828f83 0xadc138865508e6 0x163c38947c58cea)))) (q (q (q (w 0x163c38c47fb8ed2 0x3644f14a1f8f02 0x1eb63d6873c93c7 0x2482558c2ab191d) (w 0x244423982b704e2 0x19d471587c50822 0x2ebe2398e4a9243 0x75c1a383b30889)) (q (w 0x13ec01a855d17aa 0x38e44ca80d30a02 0x1094242839d0722 0x38ac15b82710caa) (w 0x163c3868baf1222 0x1eb449082e10e82 0x19543e087c51c56 0x1d12208c4110cea))) (q (q (w 0x10443e0c5f10bea 0x12e42b444118cea 0x2cac6e344b98b5a 0x24860bf8dc68f8b) (w 0x19d423987c5090d 0x2f8434844118822 0x163c38d47c58eda 0x163c3434baf8f06)) (q (w 0x10462f98410990f 0x1e5c647c473189d 0x104620887730cea 0x372a33ac8251029) (w 0x305c6e548158be6 0x5f44154cf58822 0x360e672878a9a7b 0x104240ac8150821))))) (q (q (q (q (w 0x163c3904dad94ae 0x271c67d8d5c9b97 0x121c2428dad19ea 0x104420f88150ee6) (w 0x13d43c0441188e6 0x20565438b5489eb 0x2682316c1090c59 0x12e422249a18b96)) (q (w 0x271e0bf8d188973 0x1d12543c9db0e79 0xc9c20847df8fbe 0x33d62c186a28823) (w 0x1cc267dcd8f0ee5 0x1ca4397873713f2 0x36b63d18a2c9b1f 0x386e5c9863d03fd))) (q (q (w 0x314e4418c530ed9 0x1c3271cc0851199 0x2eae5d58741119a 0x392e3948bbf0d11) (w 0x38ac20f8a1308cd 0x39760e382d49ca7 0x1a2272fc15d02c6 0x397c394872f1bce)) (q (w 0x27964f28be89cc3 0x39840bd8e5f0905 0x29bc4ff448388e6 0x104432a848293ff) (w 0x150a241cad5090e 0x29aa5f4c1dd03c6 0xb5c02f87f10206 0x264725800317d2)))) (q (q (q (w 0x19542398d6d0312 0x5740b1837b0822 0x586243892502c2 0x2c5216bcdcd091d) (w 0x106469b437b842e 0xdee1bd89e90662 0x3bc5cb8d63150d 0x2bc05384bb0066)) (q (w 0x1fc42a1853f068a 0x249c4f281f91b02 0x8ec4f483310832 0x5742398d4b06f6) (w 0x28340bd8035124a 0x11cc0b0817b05ae 0x5740b184110caa 0x121c56a89251c56))) (q (q (w 0x1afa057ca570906 0x1a7c0bd81619006 0x39743848085177e 0x1dcc39b8a0d0e42) (w 0x58c0ae8925015e 0x121c208865508e6 0x30bc5748e54815f 0x8d40d38bf30426)) (q (w 0x2b544f48a9e82c7 0x58c3858d070e6a 0x24944b78689046a 0x1ca4397836d0a42) (w 0xf4c40f41638822 0xb9c111844d08a2 0x166c33286cb0922 0x1b8c3b887130d22))))))) (q (q (q (q (q (q (w 0x31aa1bdc7670e9a 0xf4e4b7890306da 0x1a5c34e8d070d0d 0xdee6bb837b07a6) (w 0xd1408188e90889 0x4f40a6814b10d6 0xbc472e43d388e6 0x1fa432a8a7107a6)) (q (w 0x2efc34b43d3890e 0x112c70344838a42 0x11cc1bd848307a6 0xf4e0b189250fd2) (w 0xa3c53f81050569 0x33ca241c251034e 0x120c1e9879d18be 0x35b4509816308e6))) (q (q (w 0x120e0d48b0e87a7 0x27fa384c14b0025 0x120c3a6c81305e2 0x121c0b183d3046a) (w 0x17d472541638caa 0xf4e23987370e46 0xdee492837b1b35 0xb6c10e85970d39)) (q (w 0x5d409e8a0d0996 0x207e1288b9311de 0x23a639e8bbf0d15 0x17a4474881f1b35) (w 0x249401a88ef06f6 0x11cc1e98d6d1426 0x58c3f484110caa 0x11cc72b82d686f7)))) (q (q (q (w 0x1cdc2fa81630caa 0x2b5216bc4110e46 0xb5e16b8a130f4a 0xd21e9c7f113dd) (w 0x395c09346758cea 0x166c16d8b2d00da 0x2143f48175027a 0x294240fc473006a)) (q (w 0x3bc35e800312ca 0x207c38f8b971006 0x2142f48c6b06da 0xdec01a88ef0cea) (w 0xb5c4928655015e 0x11cc3f4848702c6 0x3bc2258a50815f 0x3694001836d091e))) (q (q (w 0x2bc39e8d4b0e86 0x58c49287e908e6 0x1dcc7198790815f 0x2462057c925015e) (w 0x1c220b1c1ab0212 0xdee6598a0d00b2 0x2bc40fc16305e2 0x2be16b84870caa)) (q (w 0x118424283971ca5 0x2bc16bcad5083e 0x38ac59a8484815f 0x2bc24e8655124e) (w 0x19d6427867491d3 0x249c242822f13d1 0x279632a80af093a 0x1214725823b13d1))))) (q (q (q (q (w 0x11cc39b87230bea 0x2bc24e89270822 0x1fec2f44a7f8caa 0x2b564928269150f) (w 0x2652574c2691bc1 0xdb423583f512ca 0x1fa456a8ae9143e 0x30243584ad5924a)) (q (w 0x49a574c73d0e26 0x6246fa4b0f8312 0x132c12a823b01d6 0x2ba40428175027a) (w 0xc2a1821704d2 0xe5c715847315aa 0x121c53f8485073a 0x1954057849d124e))) (q (q (w 0x2512265c9e5006a 0x132c35189810b4e 0x279453f8485072e 0x2bc24e892711d2) (w 0x398441540af8caa 0x132e20886551656 0xd406686830e15 0x148424380af0996)) (q (w 0x1cdc2f787290e5e 0x1a0e20887350822 0x24140ae8a0d0565 0x17b400182390c3e) (w 0x132c32a868305de 0x1ac2265c487015e 0x1dca341c7131006 0xb5c5bc46a38be6)))) (q (q (q (w 0x2be05786550996 0x24c41fa88b513f1 0x1ca439787370e62 0x2e4c57142d788e6) (w 0x138465e44cb8c7a 0x52c32048b58352 0x279653789ff11d3 0x22d616b82f1116a)) (q (w 0x22d44938a5912cd 0x11a42f448b58bda 0x31cc3f48675189e 0x10ec48c4675909e) (w 0x11cc40f867494b3 0x2bc16b8e2b116a 0xb5e32a8411090e 0x18bc0e080491671))) (q (q (w 0x13a4276849b0cce 0x1cdc398836d0a0e 0x12bc63987290e5e 0x220c27541c183e6) (w 0x126e63987730ed6 0x854274c07502e9 0x6a472e81c7027a 0x15240e082f113ca)) (q (w 0x6a426344eb88e6 0x1c244ff44ed868a 0x13b43a6462f94de 0x152423981c109d6) (w 0x121c05787e90822 0x53447441c18caa 0x15744f584b889d7 0x2cb4169810b0ace)))))) (q (q (q (q (q (w 0x132a25cc37b09d6 0xb441cb839f016e 0x10942ae84851b6a 0x8401382af0b62) (w 0xd146398655088a 0x104424a8d8f02c6 0x335a010c003006a 0x58c00180210ab6)) (q (w 0x8620884951b1e 0x821cbcb391b21 0x38a400184b912ca 0x70424a8d8f124a) (w 0x2bc32a848705ae 0x363c17884730822 0x121c0578411092a 0xe7e62787308043))) (q (q (w 0x52c43544b98e52 0x58c1bd44cb829a 0x199e2af8cd686f7 0xb4c16a81cd0fe1) (w 0x19d623984b91026 0x40c4d9866705a5 0x19d44c58a6b07ea 0x12e41bd84730972)) (q (w 0x11cc25c82f108e6 0xf4e40983d286f7 0x157c333c9b313dd 0x335c016844507ea) (w 0x12e41a28163098e 0xc0fc83d308e6 0xdee23984b906f6 0xf4e38d8b990d71)))) (q (q (q (w 0x7040108a5706f5 0x121c208865505ae 0x382a010c0af0fd2 0xdb430282db138e) (w 0x1ca4346893a8383 0x1cc41b681c1006a 0x31cc394872f0e6e 0xb5e3e287728383)) (q (w 0xb5e16b817f0079 0xb521bdc4731241 0xc3c1cb813d03ba 0x11cc16b8d5d06f6) (w 0x11cc0e082d785de 0x121c20886550042 0x24c439b4021815e 0x11cc39481c18e5e))) (q (q (w 0xdec67a8a2c86f7 0x220463987e90822 0x249c4b383f5015e 0xdee010849d0caa) (w 0xe5e3988c8f0e51 0x1d2a33ac0cd1cb5 0x4a384c7c11742 0x31cc543474d83a6)) (q (w 0x287c48147c18e12 0x279c4508bae8f8b 0x1e5a3e2cc730f8a 0x1f1230ec7090c3a) (w 0x18744b289110ae6 0xdec3e087091c56 0x11cc3f480af0042 0x24ac1fa866686f7))))) (q (q (q (q (w 0x2bc1cb837b04a2 0x8424e84110fd2 0x10441cb82d70caa 0x8632a80af090e) (w 0x168429a85610bd1 0x17bc13880210caa 0x2be20887370e6a 0x2ed216bc8030d51)) (q (w 0xdee17e821705b6 0xe5e1ce8391107d 0x20c230ec84f1b59 0x63e30e818f189e) (w 0x63c11582ef1769 0x107c31c8995069a 0xe5c2428419084a 0x11cc0ea8e2b0b42))) (q (q (w 0x2bc01084870caa 0x18766d98a2c831f 0x199e20c841f1329 0xcd230ecc170c39) (w 0x1c840cf87731b66 0x6ec30e85bd0f12 0x12141ce83910a02 0x63c01a8e2b0cce)) (q (w 0x187632a80210b42 0x1c8435f8ae511c1 0x90451685bd0e96 0x121420c84250ada) (w 0x36cc30e8003166a 0x305c715818f006a 0x195401085a10fda 0x35b427989008c3b)))) (q (q (q (w 0x245c0ae817f05aa 0x2cd40018485124e 0x121c30e82ef117e 0x1684715818f015e) (w 0x36b20c7c6550042 0x313c3b944f3982e 0x11cc27985bd1062 0x63c32a80210b42)) (q (w 0x13ce1c88510831f 0x38ac333861d890a 0x199e32a80210b42 0x187420c84250c71) (w 0x2bc0c780210c3b 0x1db466e87f4815f 0x38e438d418f9b66 0x2e8c38546398f06))) (q (q (w 0x1c2639b85350e5a 0x95472f8bb91be9 0x106421384250ada 0x109e0ea8397090a) (w 0x1ac434282f91161 0x1fec3898cdd15d2 0xbe649287730e7a 0x3582342c42519ad)) (q (w 0x14040dd89e9042e 0x1a14242839d0722 0xbe66d9847305f2 0x144647d8511153d) (w 0x1c8435f821713a1 0x12142de89e90e96 0xd4288868505f2 0x38ac24384270006)))))))) (q (q (q (q (q (q (q (w 0x16847148709124a 0x104401080af0caa 0x2a7c212891085f3 0x18e2213ce2b090a) (w 0x6ec5d5818f189e 0xe441cb8bf5006a 0xbe43d18427073a 0x2bc20884730e12)) (q (w 0x63e32a80210b42 0x842d084110e11 0x57430f42f98caa 0x13cc213415d94f2) (w 0x121c0c782f902ba 0x195401085a1015e 0xdf432e894082bb 0xa042228347000e))) (q (q (w 0x106421285b10ada 0x11cc2878e59090a 0x2a7a0c7ce2b0caa 0x1684057818f1cb2) (w 0xe7c0ae86550042 0x249420884730e52 0x860ae80210c3a 0xaa439b85f30ce9)) (q (w 0xbbc08d8666831f 0xaa4633818f04a2 0x1044057815d0042 0xdec1804021890e) (w 0x46e1b68a50815f 0x2e520aec14d02c9 0xc9c010418f9b9a 0xbe647587708043)))) (q (q (q (w 0xc9e2c4858d0f31 0xc9c38e85850e3d 0x1dc4290878e86f7 0x1dcc29087908723) (w 0x11bc1d28490872f 0xe7e0838012873b 0x2b12208c28f17aa 0x3312213cc7b09a6)) (q (w 0x331c3124485804e 0x24942c589a889e7 0x144627187e905ee 0x168603a8b3b0da1) (w 0x9444958a4f05b1 0x2cec36b461d8bd6 0x1d42d085110c4b 0x69c24e861d0422))) (q (q (w 0x2ed417884e3041e 0x17cc3cd45118bd6 0x18762e180348b43 0x26fa31cc2110069) (w 0x299c2b746558642 0x19d667c870a8ccf 0x7ea017c031005d 0xdb4501468580ea)) (q (w 0x1f0611c8a108e13 0x247a3e2c50f1389 0x38bc48f48139916 0x355c108481f8552) (w 0x1ebc67b4831841e 0x17c43cd483f82e6 0xc360ea830c909f 0x1aec450c0f512d9))))) (q (q (q (q (w 0x5fc0c086d71163 0x22454f888a916b 0x23d4410848b07be 0x804139817691d3) (w 0x131426987930442 0xcfc2f38705035a 0x23a434d88f500ea 0x1d741938265053a)) (q (w 0x232c5f0879291d7 0x23ac58e888b08b2 0x1e6c3ae88e90d36 0x208419f848b064e) (w 0x1c1a474c265053a 0x23d44748707804e 0x23a62458265053a 0x131c1c78b8b0bd9))) (q (q (w 0x1b0c013802d0782 0x99414e833f0916 0x1d440148eb800e 0x11843cf86bb11f7) (w 0x99414e832708b2 0x177c6a18a3e9203 0x12945ad805700ba 0x222c1bc83271166)) (q (w 0x122c48088eb0eba 0x22ce132829d067e 0x8242f689050ba5 0x12945ad8b6117b6) (w 0x116454f879f06e6 0x122c3ae864f1116 0x20a45ad4901867e 0x24041bc8057094a)))) (q (q (q (w 0xc9c47588b30e8e 0x23a4132829d067e 0x87c55387469167 0x188c3ee48e9842e) (w 0x9cc5cb4623843e 0x1a6c11082738402 0x22cc3b780850bce 0x2142f3827291d7)) (q (w 0x1dbc475818111d2 0xab406187931166 0xc9c132829d08c2 0xc9c1158aa684e7) (w 0x1a6c50d86d691d3 0xd4474818102fa 0x9ce459876f04e6 0x89c180826d12e1))) (q (q (w 0x22cc3b785df0d36 0x30c3c982730e8e 0xc9c132829d08c2 0x5ec47386d691d3) (w 0x1e4c459876f11d2 0xa7419384610186 0x2e045d948e984ca 0xbc40e382cf0c92)) (q (w 0x253c09e87eb0e66 0x1ec193846104ca 0x5ec34d88b30ede 0x1d1c44b879a8c93) (w 0x1924475c6d704e6 0x19264748291023a 0x129428788c31801 0x1e4c0618ce10522)))))) (q (q (q (q (q (w 0x177c32487050c46 0x22cc3b78265053a 0x9cc3a3832708c2 0x192664e89ae8c47) (w 0x4d441784290b01 0x1b401f48e988c2 0xb6c1a2813302de 0x2aa4222832d0852)) (q (w 0x169c64e858118aa 0x99414e85e30ae6 0x2d7a099c32708c2 0xa444758133135e) (w 0x1dbc14e847911d2 0x1d1c19384611166 0x4ce132862304e6 0x572474c5df05f9))) (q (q (w 0xb8436b873300ce 0x45c47482db05d2 0x188c13987470522 0x4cc08180ff0c9e) (w 0x18603081668267 0x1dbc14e80c316bd 0xc9c23081331166 0x89c17f413384ca)) (q (w 0x4ce23c813282bb 0x1e6a113c333146d 0x25c434d41338266 0x188e5cb876e84e7) (w 0x4cc35d80f51166 0xe6454f8ba891d3 0x134c11a8c010a8a 0x4cc17b83270eba)))) (q (q (q (w 0x99414e88e9006a 0x113c229864c91d3 0x24062ef849291d7 0xc0248bcd290f35) (w 0x201439949218bbe 0x34a423f8490924f 0x177c686879b0bbe 0x248437582250796)) (q (w 0x4cc35d82950f26 0x1dec3ad88b30ede 0x124c09986bb08a6 0x177c47487930796) (w 0x1dbc13988b30ede 0x4cc35d80f51166 0x22cc4b8876e844b 0x9ce09986bb01ea))) (q (q (w 0x12946708da91a31 0x30040f18d990a1e 0x9cc34d823d0496 0x99414e832709a6) (w 0x9cc45983ea84e7 0xd7a474c2250e8e 0x21401a8bad0906 0x5dc45a869b00ea)) (q (w 0x1dbc4c888e90736 0x4cc35d80f51166 0x99414e83270d36 0x2a1214ec2250e8e) (w 0x4cc63c89551662 0x1d1c34d8237064e 0x8943a3829d116a 0x112c534429d8d36))))) (q (q (q (q (w 0x22cc3b785df053a 0x8943a382730f26 0x3d4459876f12e2 0x207a099c1330d76) (w 0x2fcc01a42259916 0x5da139c291042e 0x9cc17e429d80ea 0x1e6a139c2ff15ee)) (q (w 0x1012193c73313e6 0x129426344058836 0x22ce15a8b54903f 0x5da45ac0890781) (w 0x1dba474c5e714aa 0x212e03a80851096 0x16c415580250d25 0x1c7422184470836))) (q (q (w 0x20a411246938266 0x41c641864f19d2 0xcc434981050212 0x4cc38e875d153e) (w 0x144c2a284d90a86 0x41c43b46938a86 0x33410f874690ef 0x2486099871d0bbe)) (q (w 0x24c605c806d0309 0x3ea4a0c4790f35 0x8040ba801b018e 0x13742d9498b82ee) (w 0x1dbc19b83310836 0x12bc1c1898b010a 0x197c30985910646 0x115c22184470cb6)))) (q (q (q (w 0x43415581050006 0x179c3ad877b0eba 0x4cc38e81f30896 0x2b622c8c5930a56) (w 0x2442309c48b0212 0x110c03a8a99193a 0x1dbc2458447066e 0x11dc248465b810a)) (q (w 0x26ce1e885df1317 0x26cc41981450c05 0x1dec32d80ef02e6 0x20429586eb0eb6) (w 0x43c180465b80fa 0x164435d865b02ee 0x177c06687470896 0x1e622c8c1330e3a))) (q (q (w 0x178c2f38591152a 0x1c742ef80cd0e8e 0x166418045918266 0x177c06687470f32) (w 0xc8a2ccc1330e3a 0x136432f841b1b26 0x203c22b85b10886 0x43415581050006)) (q (w 0x2ada191c5930896 0x115e2da85b109b2 0x1d1c3ae8383145e 0x4cc38e85df019a) (w 0x2141d7465b8886 0x1c0628987008cbf 0xc0417f829f122d 0x19342ef86eb0ef6))))))) (q (q (q (w 0x177c06687470cb6 0x166419186bb0896 0x1c740f985910f26 0x1d743bd875b0266) (w 0x1dbc1f286928647 0x1a6c03a80850476 0x196e0778d1502ee 0x16443c985990646)) (q (w 0x4f40dd8cae8647 0x5d40ff86d70e66 0x16462f38b3b0fd6 0x164248bc3c71315) (w 0x17ac245876f010a 0x29ec38e43238646 0xd43ae8bc90266 0x1c7415485df019a))) (w 0x16463a3852b0266 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(2,14794586003383372562438),(16,16309264590),(18,13355909257),(23,109413756493959),(26,1425454),(30,106115422748817),(48,66496823744058005491163275),(76,113261375783055),(77,9224435015574619799756),(82,14026924169),(84,126456051982451),(87,619028659444811953933776330808),(96,74961887318280646809354361),(97,1121528813870317752),(102,106115154051119),(105,1004403330808021039),(113,74961887318280648151580800),(128,1040432681274515591),(141,67103352657658783218761807),(144,1094477525197996179),(147,56825417187140972361957516),(153,133048893849655),(161,70729761370807568561832000),(168,12483526811),(169,1126033505894498363),(171,113259361820719),(172,1116992773615968284),(173,130307094700046),(174,576522879072960529),(175,62871116281940435107168392),(176,83571205660686),(177,1094501715594895495),(184,869297544769044625),(199,9150422813661096173626),(202,1819509228529057826),(205,255045873673483133110011969546),(208,702631914976534584),(209,10847144912192706764806),(224,8633913946609799520314),(225,262473513392659556898819031050),(226,1342130966965346314),(250,68723839295535),(251,1085496715363197073),(252,122608097140875),(253,12483264526),(262,851277098341679246),(274,75264561580628611954041006),(275,109408588267599),(276,277328793864097632645758074896),(293,1085495067505336465),(294,11289920813158069854226),(303,36272091640008663909163026),(305,1427417854162581457445396562946634865632149570),(308,128658297176175),(311,309520977762821076142776508458),(312,1523835),(313,69822624243674542282121276),(325,40380168722265586201373020524677218454),(334,1171478),(336,8892389111500119351435),(355,69521204567150204940370054),(363,837753097467387918),(367,75263602219316446341030067),(380,1117025762320228430),(381,4464648029931456340016),(385,9150512904347958583343),(388,9187523499831867146419),(390,75566534713545849337929884),(393,1468229558448218118),(396,58827831918639),(401,599198948763516103626057973807),(403,1089973372055986224),(410,495439392874512422),(412,102264245444630),(414,12483264539),(419,1035941177416278150),(422,1117025214511497391),(426,72845418453126567274225816),(428,74962330121231253120090162),(431,53198639705774138227523718),(433,4612235493320014774298),(437,927847088837361711),(439,284756435575684562473986506758),(440,262466865186225991416331452422),(445,136355683680375),(446,113263389532298),(447,128656552321162),(448,128656686538890),(454,824202166880567343),(456,1117021364273741935),(459,128656685891695),(462,4722915983053254418458),(463,873798943158386822),(469,131955220938844),(473,124806851911818),(477,122059751022787),(489,8855256894083166756911),(496,8670969627573507727499),(500,9150675063626660593871),(503,131955422773392),(504,117112015798416),(508,1117014766332076160),(509,1522279351851835410),(511,1126033512673271955),(514,134706416476306),(520,7158160957199395111050),(521,4362567728),(531,1121529364297343160),(535,119311173279886),(555,75264524574547725809893560),(562,1121515617918664857),(564,1117024661198004336),(575,15053106169082238533698),(577,1040428282691068039),(578,824254950485975175),(579,1810588),(580,8590958680),(588,67405215344333396605190222),(589,72544183180912846577451050),(590,15705358563),(592,121510196502728),(593,16242229475),(594,16242262243),(596,941364485930737802),(600,531485236149411907),(603,8892326058356624605360),(604,1080977172749582394),(613,7600900817820719300686),(614,619028659481759492426704306310),(615,68727396507755),(616,15053083660431359901748),(618,5302083631),(628,1171482),(629,1022419930287661190),(630,127008761045127),(633,1004405532986228875),(634,1117021365884346474),(635,999912929817378960),(636,9261323982526869790862),(644,102265050841102),(645,122060086124691),(648,4523457718873599600131542604406849),(650,113811735830663),(662,4612231017211802542168),(664,38690127764709003063992376),(666,1035941176476033082),(668,9187564043226112524439),(672,4612235524110098636859),(678,1035927980054863896),(679,8670987650768647307402),(680,7785075503138941591602),(681,7785075503138874343474),(688,1117019163908300858),(700,8892371093803075444872),(701,1126029111338328203),(712,9187568485245773553728),(714,116010826260627),(715,4612231019409416134716),(716,74962329576229718047719471),(717,38690238463192242145730620),(719,131957100691567),(720,16241401970),(721,599232500034115663481835536518),(733,132506721984672),(737,102816082608270),(747,9039481125597648617532),(763,16107184249),(769,14351864145614343323654),(770,563012083009683516),(771,14499438098204019736582),(772,1747451634491129890),(773,14942159955973048975366),(774,15089733908562725388294),(775,1842027226665910306),(776,3318025),(777,118761148833927),(778,14462490561363849658374),(780,3318039),(781,1769969632627982370),(782,102815478431790),(783,132504104468637),(784,297135835857880420980431011864),(785,1089984367172116502),(786,133051376877582),(787,3186983),(788,3350823),(789,3186987),(790,999917878022430855),(791,619043469044415206317259726982),(792,118761216139399),(793,4390680909651254837295),(796,96768432914478),(798,1080969473349263407),(799,3350845),(800,124804368777350),(801,2028448957264014187361744988487686),(802,3187015),(803,14647165200672710262850),(804,9187568552323835429075),(805,1035908187906162790),(806,15052993570294320398402),(807,1089951383434608754),(808,576527830633791591),(810,137455330025667),(813,616567288468536587631228502063),(814,137454725710001),(815,495439944778039343),(816,1080944184179867760),(817,702641815480746012),(818,66524816007216),(819,73753441132045027646038194),(820,4612235521361185693788),(821,132506655146185),(822,33853944816845430664527938),(823,1116972981198831736),(824,837755300987019325),(825,8855486620552499159242),(826,569508639837150428363871354927),(827,1053922586415644778),(828,657604719695413264),(829,544971292731129894),(830,9224462037722206527627),(832,102266796204086),(833,927841588997636110),(834,12483420284),(838,927843781712404495),(841,41377130308683792241553742328325136498),(849,13825482830),(850,8670969627573977489550),(854,126457193283751),(855,684627416971264024),(857,69521425955088591450652822),(865,133054799724679),(869,1024088),(888,8892384612848361922736),(889,58830449401898),(891,1121528813870244045),(892,1040455772629557383),(893,1044962120432017543),(894,1080977170065604742),(895,1044962121035997319),(896,8892321549808993648779),(897,1094496769738727571),(899,133055806300295),(900,563008782595481629),(914,15435874397),(924,131957099815024),(934,7158178969948368552070),(937,136904768495769),(939,66524816048183),(975,1040450825162973326),(976,109408990912586),(977,131956832059503),(978,121510599205058),(979,999912930287362190),(980,131956831797359),(981,576496490189807633),(982,75566829771381231005057083),(983,483350),(984,136351925075990),(985,1117024659184681049),(986,74054823978158554413744268),(987,8670969628123868012742),(988,113262180917326),(989,1094503917638443206),(990,119310703411353),(991,126456320278555),(992,9187564032779745771713),(993,1080990364070625361),(994,1126032413766058186),(995,6752057805870390009882),(996,100067236438159),(997,119311240405195),(998,8191331766408306016398),(999,954878033860771985),(1000,584374197285134641396436189324),(1001,1058448728514674830),(1002,4058747597217511890986),(1003,1117025762320244814),(1004,828762948495417479),(1005,14026801240),(1006,62126769504303),(1007,8855301932278463569979),(1008,828762947153240211),(1009,10134085679),(1010,70376328200209),(1011,999911280751091847),(1012,1917051),(1013,483342),(1014,136354878374007),(1015,4058765613815044628494),(1016,8965991420966902775942),(1017,12885655640),(1018,4169459592354651783206),(1019,132506722082992),(1020,109962371203209),(1021,1035941176207663182),(1022,36574359983911165934223398),(1023,8892366588004559020166),(1024,9224435015571264102539),(1025,3691192334),(1026,576529476142719032),(1027,68723839295544),(1028,1044962122311065775),(1029,9187564043226314105007),(1030,559606930624056423382736355374),(1031,136904768422041),(1032,851266649557827642),(1033,616567288468572639522354290862),(1034,69822218379288219287560252),(1035,80273610948732),(1036,864771402066083904),(1037,837749804301860922),(1038,12953518240),(1039,1089999768187879590),(1040,127007553347786),(1041,1040432131049119914),(1042,1117005969500332110),(1043,819735405792378934),(1044,106114617294987),(1045,106114617442461),(1046,1040432131183337622),(1047,136905573728409),(1048,1035927981665935530),(1049,14315123807345938333762),(1050,1080977173152391232),(1051,619028659481759493526752977030),(1052,1126006022265569458),(1053,1004406083547447435),(1054,14899765398),(1055,12483526678),(1056,1117025761380720704),(1057,1116998272918937664),(1058,1085473625686343855),(1059,1094504467595583658),(1060,1121524408642306150),(1061,73148535482360593018904591),(1062,999913480378720398),(1063,133049564938353),(1064,133055471313042),(1065,74962034468861335468687463),(1066,67103057766500568564629638),(1067,15704998011),(1068,1044962120432017583),(1069,1040432130981970062),(1070,85766269542459),(1071,134156727574675),(1072,1053928081825734717),(1073,927847088032440384),(1074,15503745190),(1075,783706608773414958),(1076,999881590447358086),(1077,927821796849270862),(1078,842269899086766219),(1079,932347939015483531),(1080,8191291231262612177035),(1081,132506722082991),(1082,8928800655104251748408),(1083,999917878827737235),(1084,115462613680263),(1085,1117025214578606256),(1086,131957099716711),(1087,1130538209128112274),(1088,16644964481),(1089,8855491110951476633678),(1090,132505715417264),(1091,72543740508641409404895374),(1092,131957100232815),(1093,69823657410004893865951366),(1094,7584022545),(1095,137454725710013),(1096,131955691233424),(1097,73148498588871348504903814),(1098,8523395675534191108231),(1099,68723839270941),(1100,4501487472134567878682),(1101,70728875764892618084179994),(1102,517946946456313882),(1103,4722929496602458988573),(1104,3691225113),(1105,101167352037529),(1106,481918149437308975),(1107,9150512902143969075257),(1108,4058765613814977445902),(1109,7121163874714264961164),(1110,247607957051741242705001398278),(1111,2170465435547780508135207559380998),(1112,1089954680358232093),(1113,74961924076660808159002774),(1114,8191291231262276198539),(1115,8191291231259122057351),(1116,53199193063047703353057306),(1117,103912439291960),(1118,97315369525308),(1119,16309379294),(1120,69823804902845401987997718),(1121,97315369525304),(1122,9150449851754151936057),(1123,5030616993865470451630607920750618),(1124,1058470169796755610),(1125,1085484072456282306),(1126,4058747597217444741134),(1127,1126029114626760843),(1128,1126029114626662539),(1129,463901001410535438),(1130,68727396425775),(1131,4353895502947090317359),(1132,96216797241383),(1133,1058448728581857422),(1134,517946396499173414),(1135,36876591447815424003498039),(1136,531455546046693401),(1137,545000429789265945),(1138,12685009038),(1139,7583948829),(1140,8191327211672864153614),(1141,15052993573043099418649),(1142,1080959577744744497),(1143,128656685785135),(1144,1080990362393010288),(1145,999917878425231510),(1146,127007486197902),(1147,7084252354570109820987),(1148,599232500034174211926862971030),(1149,9597018137),(1150,132505044336841),(1151,138003206168711),(1152,7986675792),(1153,8389574766),(1154,106115422945456),(1155,7084387452663326171179),(1156,127007485812883),(1157,1121529363693240532),(1158,833230805940977686),(1159,8191327261709301309643),(1160,9187577558973267247304),(1161,8486326530506415587462),(1162,7121163874714264961163),(1163,8590581837),(1164,1094477526070509718),(1165,1094477526070542490),(1166,1126006022265454746),(1167,8929260061856649109678),(1168,8928760122710826557487),(1169,837748703917645882),(1170,1572993),(1171,73146874852009964454027320),(1172,6174621755),(1173,1094498968359362743),(1174,562985691509047322),(1175,1035913683047768114),(1176,515041091276038773616806051976),(1177,127007620407462),(1178,1126033512673460371),(1179,66524816048153),(1180,508967236334600206),(1181,62127709175822),(1182,1121528813870252208),(1183,869298094524833945),(1184,16241279069),(1185,8634004070284359598138),(1186,16175136976),(1187,545000433883217976),(1188,601696894284350887331099623488),(1189,8523269556600267137170),(1190,8892375597952794116272),(1191,5301813265),(1192,481917598876090382),(1193,16309272763),(1194,62871522110311706454532236),(1195,127007687565462),(1196,8389214234),(1197,1099011915513651410),(1198,999913480378343563),(1199,8120819785),(1200,869297544769020057),(1201,14026801244),(1202,14563672156),(1203,9224489063168194805970),(1204,133606435250378),(1205,1126033511599218739),(1206,237590),(1207,60478441734161),(1208,5301780497),(1209,105563586011200),(1210,9187577545775973195927),(1211,9187577559523492823249),(1212,819746951604134034),(1213,8389558332),(1214,15772401851),(1215,1089954680828477532),(1216,8966153550553824026798),(1217,9187559539076259971256),(1218,576529479699906619),(1219,68726926540880),(1220,5071204110804741054825783316865158),(1222,563017027993165874),(1223,999913480378728583),(1224,136905439715529),(1225,8191286724913869807751),(1226,69521425955102886645530818),(1227,1126033512673501331),(1228,1035929081647349934),(1229,1121529913650503881),(1230,14899937475),(1231,67075712704541),(1232,6174687291),(1233,136355684073591),(1234,9150666051479267909830),(1235,481918149437284378),(1236,576527830432440423),(1237,1121523315976560841),(1238,9150666051479267770566),(1239,1121530463808970968),(1240,68727664689226),(1242,1121502422369616022),(1243,8590958672),(1244,3691200537),(1245,67074169126954),(1246,50582501416989),(1248,9224489063167255265458),(1249,132506990543019),(1251,869298093920854161),(1252,495439944778072081),(1253,127008090243279),(1254,2048207),(1255,126457662636143),(1257,15704342621),(1258,1121530462130938039),(1259,116560246309013),(1260,5906235457),(1261,6174736449),(1262,75264524642054433703206971),(1263,563014832325771329),(1264,1117025214175772872),(1265,102266997989527),(1267,70376663900239),(1268,132505983885488),(1270,72845971941027068830597314),(1272,1080949678650548271),(1273,68723839295536),(1274,549497983914860570),(1275,1126033512673747122),(1276,563012083009732687),(1277,1094493470600011923),(1278,1818747),(1280,8634076139976448901318),(1282,9187573055923462799573),(1283,7121289990348781879448),(1284,68726658031645),(1285,62127709175825),(1286,9224466514930870706330),(1287,1080990366889271354),(1288,9187564032779745771696),(1289,136905372786896),(1290,9187564043217320550460),(1291,9187564044322335940742),(1292,75263602219314245438480520),(1293,5301837841),(1294,576527830231138359),(1295,1053968768856678506),(1296,50583038287901),(1297,7600896296623737937968),(1298,8892267471974620553352),(1299,67078129066063),(1300,7158129430352400441490),(1301,72846340916443688849703106),(1302,9150620988538381877358),(1303,101713416036400),(1304,1117024664487215270),(1305,1121528813870399686),(1306,576525631207882811),(1308,106115422879904),(1309,132504104689824),(1310,1094507216374653129),(1312,1116994970424639603),(1313,132506923630768),(1314,136903694680181),(1315,8389279773),(1316,1126003273486254131),(1317,999913480378474635),(1318,66498742345056558871937164),(1320,8191327228718113062986),(1321,1237018),(1322,67103352477491706500145166),(1324,8966122038550773293222),(1325,1089993170111594694),(1326,123615579938415747535069194),(1327,1117019164310954048),(1328,136904701657289),(1329,9187564032779678744770),(1330,132506990485680),(1333,1040453574210011271),(1334,75566792792319196128297106),(1336,1117005967487271040),(1337,85771571658799),(1338,1058449279075877039),(1339,1062978719844131005),(1340,129205569806490),(1341,9187568551774012317879),(1342,1237006),(1344,495454788252196878),(1345,8389263389),(1348,1089956881395236911),(1349,137454725906634),(1350,1121502422705299632),(1351,5354774034573095824041765148688390),(1352,1044962122311057582),(1353,8929061901822569136274),(1354,316949526759176629638721445935),(1355,1269774),(1356,127007485771918),(1357,102816619479187),(1358,1085484072456175761),(1359,136903761952962),(1360,14563278913),(1361,837749804301860886),(1362,7158178974346951868550),(1363,1121502421899804825),(1365,9187568552323835470040),(1366,1121529364297220297),(1367,1121523865061171353),(1368,136901480038553),(1369,9224462011331243327658),(1370,1040432681274704047),(1372,5302083601),(1373,9224471048769685110966),(1374,127558852821199),(1375,69521204567150204940607635),(1376,1126036812349587669),(1377,1171515),(1379,132506923434129),(1380,1094493469995614355),(1381,70376462573671),(1382,8375353294700285845542),(1383,9224218816399394660499),(1384,8191327228718113062938),(1385,136355549880537),(1387,116009685147786),(1389,12214575158),(1390,1049465170840576134),(1391,1117006520397512823),(1392,517946396499173401),(1394,1116992773347090489),(1395,9224430485583491883162),(1397,8389599257),(1398,1094503917571096746),(1399,579423041480217957366827696266),(1400,113809520967815),(1401,6457126115808912089148),(1402,5301985306),(1403,576522879072960559),(1404,68727597441077),(1405,117269494144196338226946082),(1406,9003105606939492958390),(1407,576496490391183385),(1408,122105197422654854925770786),(1409,102816686727315),(1410,100067437764751),(1411,119309226336310),(1412,1089999768120082543),(1413,927841586246377526),(1414,1126033512673779925),(1415,475425800392079190192571941004),(1416,1085463728873414798),(1417,9224430486133851676826),(1419,102266795638806),(1420,72846377854976078946623630),(1421,132502896590990),(1422,8191286724913870004363),(1423,8486322025257252274310),(1424,896312544523829383),(1425,11745411214),(1426,1085463728604979342),(1427,70730351734181270345859210),(1428,16779141315),(1429,12953297041),(1431,8117414157133615882380),(1433,1126003273486385299),(1435,990879889489084564),(1436,58830046748698),(1437,237582),(1438,114363102011527),(1439,752161614132011022),(1440,106115221397657),(1441,8191327255111224582282),(1442,130303940485262),(1443,752164363649351735),(1444,1116994974384054330),(1445,128658296504431),(1446,873796744135131270),(1447,75566829861463123251609746),(1448,8486502188486216564870),(1449,1121530461325639864),(1450,1040432681274695830),(1451,752166012648308758),(1452,132506721845419),(1453,8523413684433464967302),(1454,117111881121927),(1456,127008761307302),(1457,8523413689381267292294),(1458,9187523502581048852632),(1459,1237051),(1460,12483526670),(1461,136905439699145),(1462,72543740526655808182812814),(1463,132504104689848),(1464,35667554925223303713710118),(1465,127558852665510),(1466,1035883993750790191),(1467,837749804301860987),(1469,599232499111764944048062873743),(1470,127008760782983),(1471,752161614064861198),(1473,8855491124145817600118),(1474,510078448904709590268682559514),(1475,1062978719843958827),(1476,1121528813870399654),(1478,36876591452328371157786674),(1479,1126029114627170474),(1480,16107044952),(1481,113259361722383),(1482,7584022607),(1483,5301985302),(1484,43434400669721),(1485,7181295645),(1486,1116994972639232050),(1487,1126032413766205610),(1490,136355146326136),(1491,1427417854162500322854617336213607913999630402),(1495,1080990366620901488),(1496,129204428857486),(1497,6936818044912077586578),(1498,75565021909394468820607146),(1499,9224245838549129494703),(1501,1126036262593773746),(1502,1116998273120755879),(1503,70374918840337),(1504,68726658031642),(1505,1126002722925133966),(1506,131955220938833),(1507,1278045),(1509,69520134529876093897367686),(1510,39881627066971635936309555118835105932),(1511,102265051127866),(1512,4787230567801684267853193982386351),(1513,73450730043775005798588550),(1514,100617260753031),(1515,8670987641421523443850),(1516,68727664689178),(1518,70730351734181820101673098),(1519,6936818044912077586583),(1520,8389533713),(1521,9224430507025579335855),(1522,8375371309099063795754),(1523,1126033510593151158),(1525,1040445325188653191),(1526,1040455770549117063),(1527,130307765969102),(1528,96768768532615),(1529,8523269561548874842287),(1530,1062978720112394410),(1531,1126032413766205615),(1532,1121530463741853880),(1533,1121529364230226104),(1534,15906234534),(1535,134705611301043),(1536,1121528814205984944),(1537,8597223194668955984042),(1538,67078129041473),(1539,4362567736),(1540,35737819283481),(1541,7600707137191037755434),(1542,864793391291850816),(1543,131957033476281),(1544,72846525446946367144100034),(1545,111612913737874),(1546,1117024664419237999),(1547,2031745),(1548,1121502422369714342),(1549,136355549880529),(1550,1053968769125048378),(1551,8929174493463661822102),(1552,619041353129028925741836615738),(1553,134704335896755),(1554,5503410205),(1555,128651182596171),(1556,9039854957905986379926),(1557,9664438288),(1558,70428415494743934446977218),(1559,96768768655499),(1560,4722929499901061374059),(1561,133056342990967),(1562,1089973376754573478),(1563,1099011915513610422),(1564,9261355500028216926374),(1565,4612194984015327404091),(1566,1080977172481056822),(1567,3959660558),(1568,9224489063168731824306),(1569,563017027590438941),(1570,927841582420713487),(1571,8965991418767879520390),(1572,79172421263441),(1573,35738087718941),(1574,132506923163790),(1575,7584055375),(1576,68727597850734),(1577,594281948618051563158051192910),(1578,4612235521359776063548),(1579,73146875099735434166681735),(1580,4612235521359776063517),(1581,101713214709789),(1582,128106460790951),(1583,113259362353233),(1584,130303940485286),(1585,75264635363083714307678358),(1586,114912791191690),(1587,133603012305043),(1588,9150675058122189389934),(1589,1117021362663121002),(1590,74962293209700666021634215),(1591,101167351849095),(1592,75264635363083714307678375),(1593,131957100494959),(1594,7158129430351393734795),(1595,11677589563),(1597,1121530463808970936),(1598,85772310077578),(1599,129204428857510),(1600,1085473625619234991),(1601,128103306305670),(1602,1121530461929611447),(1603,819734305005428752),(1604,56826413423919739052351627),(1605,1121528811319943351),(1606,16778993815),(1608,563016481592803357),(1609,1094478076094857386),(1610,106115154428032),(1611,10470252679),(1612,9150666051479267631279),(1613,106115422945455),(1614,16443654355),(1615,8929151952371149840465),(1616,1085481871218172070),(1617,1080992567255072880),(1618,106115490054319),(1619,4746470121423339370177796216602652),(1620,8855491103256975245371),(1621,68727060914236),(1622,123615100178949695544115210),(1623,1126002722589614234),(1624,8670811983992216232071),(1625,1094478076094898346),(1626,869298093987963025),(1627,6936818042713054355603),(1628,53199193144128995025076358),(1629,1062978719843836074),(1631,792729753094332555),(1632,1103498469489172659),(1633,1126002723126632587),(1636,6936818046012461760659),(1637,75564763636960839488323731),(1638,1126029114626941098),(1639,101167352135827),(1640,1040432681274720431),(1641,1040445325389774995),(1642,136905439903928),(1644,106115221545117),(1645,1126003273486426259),(1646,8486430115490425069607),(1647,128658296397871),(1648,9187564043226314096814),(1649,481918149437243418),(1650,58830046748731),(1651,4243215040154167599151),(1652,515041091275998237371667669128),(1653,15704481907),(1654,869298093987930257),(1655,122060287369351),(1656,8633913996085943459883),(1661,927827290380312637),(1662,837755302262030383),(1663,495422350444281873),(1664,3959808017),(1665,3154329617),(1666,481920898216353809),(1668,149740858133928029486236061870696503066630),(1669,16645005529),(1670,576496490458308633),(1671,106662896787594),(1672,495439392941662246),(1673,1090003066655006832),(1674,3154296849),(1675,102266796662923),(1677,619026846056127575136335683754),(1678,137455598461123),(1679,1117019165250478158),(1680,106115489833105),(1681,130307631538351),(1682,1067467471634702478),(1683,6936696433977169379421),(1684,123617277192009961460531234),(1685,837770698042949747),(1686,576527830432489579),(1687,15571148995),(1688,13623853115),(1689,101712409403439),(1690,999913480378695695),(1692,932341891634380939),(1693,13624123418),(1694,106114617417881),(1695,131953878499342),(1696,1121528813869990059),(1698,96216797290539),(1699,563016478237351991),(1700,14351864157160289263626),(1702,74960485185556822413393984),(1703,35738154885145),(1704,4362534960),(1705,68723436568605),(1706,1089997567486255182),(1708,62126769504304),(1709,563017031416160364),(1710,1966209),(1711,563012080190840879),(1713,1117005967486820430),(1714,14942159963120948363279),(1715,8228198217561643622548),(1716,68727597850684),(1717,16241868923),(1719,576525630872313915),(1720,1089999766509469807),(1721,16643981405),(1722,702631914976534576),(1724,1126002722589614219),(1725,75565981140086300442050708),(1726,122608097312922),(1727,14027030656),(1728,130307094700186),(1729,8855491059272215289915),(1730,576496490458243089),(1731,1777789),(1732,8855473078960982540406),(1733,134702188167317),(1734,9224466540772346929322),(1738,105563585773582),(1739,1171485),(1740,136905372786877),(1742,10470031440),(1743,1121528812595069073),(1744,1982587),(1745,927847080649941014),(1747,932341341542989959),(1749,136351925075995),(1751,9187527987483609186358),(1752,1004408832326566042),(1753,126457662529583),(1755,1103503417291497651),(1756,96218677125262),(1757,102816082436238),(1758,927847086824095791),(1759,16242262139),(1760,8855491099955487432747),(1761,927802550496223279),(1762,563017031416160363),(1763,1080977169931305052),(1764,495454788185014286),(1765,100063880601703),(1766,1116994972370542650),(1767,131955220668463),(1768,14026473537),(1769,1035941176207589454),(1770,113259361722394),(1771,1053968764628787306),(1772,85772310036623),(1773,72846488427326089379152024),(1774,10402521135),(1775,131951865233435),(1776,128651451351150),(1777,453131393819546643773136429070),(1778,9150512885655724359772),(1779,7181295633),(1780,70376932089882),(1781,136351656673399),(1782,927843788289867823),(1783,1058470172212813978),(1784,6309507128873169551496),(1785,122608029384762),(1786,8228090117976245878932),(1787,12483518599),(1788,1094506666081501295),(1789,1080925487582634032),(1790,136349643407449),(1791,102266795638811),(1792,72543149798428957554991151),(1793,936828445408493674),(1794,113260167405646),(1796,9150666037730405777500),(1798,12885663808),(1799,1080992559604031547),(1800,8486344547653704114310),(1801,113262180294678),(1802,1269782),(1803,132504104444057),(1804,69521425928079088381517974),(1805,72543150100206419492331562),(1806,1085481873164558512),(1807,8389533775),(1808,8117436688325892325524),(1809,1040453574210478230),(1810,3959873561),(1811,8892384612848294699153),(1814,105565599522880),(1816,927843788289925167),(1818,132506721984696),(1819,70729761370772379223457818),(1821,1053944575707963435),(1822,74961887160654662267519095),(1823,7600923318221502111792),(1824,1053955575388168256),(1825,9150679559528766914738),(1826,1053968769527701568),(1827,534848131166699065170480726152),(1828,1085463728873414795),(1830,8634112134683976319087),(1831,8929278100444950822976),(1832,563016481861279803),(1838,1126003273486426266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577354 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c4252822b18fd 0x14ac2c889a3034e 0x177c3a380cd006a 0x1cca2c8c1330e3a) (w 0x84c03a81c70fd6 0x8cc4d181a7041e 0x33401a85910f26 0x1d1c099871d0bbe)) (q (w 0x150c23d89629317 0x2a3466c81ed0dae 0x1e4c119898b0552 0x1d1c06680350b22) (w 0x1646099871d0bbe 0x112422c83b71421 0x2afa4b1ce190886 0x25c6cf832d08b2))) (q (q (w 0x342ca89630916 0x14443c649638512 0x4cc38e875d1bde 0x96c43788930b22) (w 0xa244b180131452 0x2fcc10881a50946 0x29f43ae81330e3a 0x110a288c21100ea)) (q (w 0x1e6a437cabf0916 0x1e940b686d71aa6 0x37406a824110de 0x4c0838ccf0b2a) (w 0x72453285430e66 0x78c0e381e103be 0x1c745f981a50a22 0x193a288c75d0266)))) (q (q (q (w 0xa346378893820e 0x1c742888213185e 0xe3c1f545118266 0x2fcc2888bfa92c7) (w 0x1446099871d0eba 0x1c7442d805d11e9 0x96a4c5c0910266 0x34143821503a6)) (q (w 0x79c02f49b38122 0x2dac54f8982937f 0x2443ae89bf06ea 0x14424dfc511040a) (w 0x38544df49c5845e 0x1c744c589b3138a 0x224a4c5c0ef0266 0x1c744c588938212))) (q (q (w 0x314547498b8266 0x1ec116869a9367 0x262c3b7851102ee 0x27145fd451181de) (w 0x4cc38e851116aa 0x177c46182108a23 0x230e2c885110522 0x262e1ec8b1b0f25)) (q (w 0x7244c58db90d35 0x1e6c2ef89b69317 0xb6c093498b9316 0x177c44b82fd0dae) (w 0x14c02681890b22 0xbdc006898b010e 0x1c7428882ab0522 0x262e3cd85910266))))) (q (q (q (q (w 0x32da4dfc0f10c19 0xa410749c5849e 0xb6c0e389c50c9e 0xbf410b86d70e66) (w 0x177c1808897100a 0x4cc38e85110522 0x230c4c5879b0b22 0x20140e38926900b)) (q (w 0x144414885df0f36 0x29f45aa45118b22 0x14444d1885b00ea 0x85c51781330e3a) (w 0x69c2c885df041e 0x4cc38e85111346 0x71c43a8732900b 0xa4440285910bbe))) (q (q (w 0x14444d181a7051a 0x1a6a43ac1330e3a 0x32643b7807b046a 0x17425288f502ee) (w 0x224c02a81d7185e 0x69c402887501de 0x4cc38e85111346 0x124c229832280ab)) (q (w 0x1e4c1988921080e 0xf141f283e307be 0x41435d85df0eba 0x2143b781330e3a) (w 0xc8a203c0550e0a 0x1543828453089e 0x18444d98d648647 0x98414f81950102)))) (q (q (q (w 0x1dec18082ff02e6 0x16442ef86eb0eb6 0x27c07780550e0a 0x1c7408286bb0646) (w 0x31432145118266 0xf5428840c5882a 0x1aec49083231202 0x1c14099871d020a)) (q (w 0x196c3c9441580aa 0x1dbc24589a3082a 0x212c02a8705010a 0x2143b7848b080e) (w 0x3bc0bb80550e0a 0x101c68a869a880f 0x101e02a870501de 0x12400d81b91159))) (q (q (w 0x5d410081ff018e 0x30ca0dcc26102ee 0x18ec07882a51532 0x1dec304861b0c06) (w 0x101c09986eb0eb6 0x193c044869283ff 0x268c2458b3d1c22 0x87434d83e5042e)) (q (w 0x1c742c880550e0a 0x6e417f42618266 0x177c24741b98602 0x98447c42a59282) (w 0xa3415586bb0646 0x110c19f89a30362 0x1c742458613088e 0x112c20380550266)))))) (q (q (q (q (q (w 0x24c405e4261854a 0xd1c26c8544882b 0xaac012841519de 0xbdc22386ad051a) (w 0x4cc38e89a3080e 0x1c1410e869b042e 0x3602288c59100aa 0x168c327841500a6)) (q (w 0x320c489844501c2 0xbdc099871d068e 0x15400184070b22 0x101c0ad8b7a8b47) (w 0x168c004876f010a 0x14442a1854509b2 0x154382821d0d36 0x4cc38e82170b22))) (q (q (w 0xa9422582611346 0x2a4c09e8cae82b7 0x34943fc818502ea 0x4cc38e81e3082a) (w 0x214203859105ee 0x17ac38282610ede 0x240ad80550006 0x150c2a284d90b46)) (q (w 0x85c10e869b0a22 0x98402a87050b22 0x56e152844b1346 0x1aec00182ab0d65) (w 0x1c744d1815b0646 0x112c20380550266 0x19242cc415b854a 0xc8c35d80030886)))) (q (q (q (w 0x112c20380550e0a 0x1e3423c811a8a23 0x150c20385e30a1e 0x1aec00182610ede) (w 0x85c49e879908aa 0x56c22580550a22 0x23a208dc79b054a 0x112c19186bb0006)) (q (w 0x56e02a8705010a 0xf14130c9b70f35 0x46e2ef811b0a23 0x388a2ccc50f1801) (w 0x2a5424945a38916 0x178c2f385df0c37 0x24841e5815a8c77 0x154382811b0f26))) (q (q (w 0x168c3b7415b854a 0x101c152844b02b6 0xaac19186ba82b7 0x112c22383371306) (w 0x248420381330e3a 0x154382811b0f26 0xa960ad848b1346 0x111c19b8d331305)) (q (w 0x101c02a87050b22 0x122c4d1811b0f26 0x394088432382b6 0x24041ea864d006e) (w 0x183c0ca81ff0c22 0xa7c14681971a12 0x1dec18082910536 0x179c2ef86eb0eb6))))) (q (q (q (q (w 0x101c2c881330e3a 0x223403e80810706 0x1e4c49082a50d76 0x2a7c02a87050236) (w 0x1d44d1875d0646 0x179c2ef8de302b6 0x101c2c881330e3a 0x1c1408d87931242)) (q (w 0xcdc4c1403780aa 0xdc23082ab088e 0x101c099871d0916 0xde0ad89a30236) (w 0x111c2da835709b9 0x20600184610556 0x1d6c3bd80850371 0x16442f385df0dd6))) (q (q (w 0xdc3b787051242 0xde02a811b0f26 0x17a202ac51d0bd1 0x14a42f440e5806e) (w 0x46e01b80548223 0x17a2099c14902f1 0x2ac0b7415b982e 0x7fe6d085e88157)) (q (w 0x3463a42a58a3a 0x59c09480be8647 0xd5e04283b08253 0x12a2203c2e915ed) (w 0x25c47244a9871e 0x18460438dba8b23 0x196e6d380910025 0x1a4e2f5824f1995)))) (q (q (q (w 0xeba359cb270785 0xf3c54047f9879e 0x212e47282ce900b 0xa14107857b0429) (w 0x1aca2bdc5d103a6 0x324436448758416 0x230e0f2820e9127 0x174457348e985a2)) (q (w 0x240624a86f291f3 0x131a1e7c3cf0759 0xc43594921834e 0x8bc5ac8b1a924f) (w 0x260e1ba805e9263 0x23124c5c4d31a5d 0xf3c34548c595ca 0x3c0088678879f))) (q (q (w 0x27162db85e89367 0x12424e8c9250bd1 0x1c5ee49e5924a 0x26a4f5ca170062) (w 0x2eda4f7c4fb071e 0x75405749ff845e 0x28de3dc85e89407 0x1dca453c8a70e79)) (q (w 0x84a2f8c76d0be2 0x17ac6c64a3f8456 0xee01d80be949f 0x283252bc3e50a85) (w 0x280c01a4a0d8b9e 0xbdc49285d10f56 0x299e29d8c029407 0x2f604580390179))))))) (q (q (q (q (q (q (w 0x1d643a788e70cc5 0xbbc16a48e78022 0xc0413581fc94d3 0x1242135c5e70bbe) (w 0x4f472e4a6f87b2 0xbfc13682db02e6 0x29fe2e785df0602 0x71c176822b1769)) (q (w 0x2be0e380ae950b 0x29ba543cd9913fd 0x7a453a4a6f8bfa 0x38412c4a8f83da) (w 0x2a560d48da69527 0x5cc09e8a4904f9 0x2aa614c89469493 0x17a255bcb050781))) (q (q (w 0x13942374abf8a46 0x13a41094ac58bb6 0x1f5629387d495ab 0x2b6614882ef0615) (w 0x32c20480470c85 0x646f48a211252 0xd3c09f817302ea 0x22b2321c491091e)) (q (w 0x5d467180450032 0x77418748ad82e6 0x26f623d89bc9443 0x2b8e4f98d450579) (w 0x176a23ec47d1671 0x2492572c2e10b7e 0x127c2a74ae7903a 0x2c16079817695d3)))) (q (q (q (w 0x1e2a568c5b715a1 0x316c1444b159596 0xbb43a287970586 0x277a596c2f10daa) (w 0x1e4c3cb8b318b3e 0x246c2518cbb1a26 0x7b40ef8745165a 0xd62596c1a705da)) (q (w 0xb3c120827f17f6 0x133450685d1038e 0x2cb40d381a50eb2 0x2b2c5fd888086b3) (w 0x19840a6830d0f16 0x1e0c06e82cb04fe 0x128c3c981a506b2 0xc365968cb3034e))) (q (q (w 0x133649282a91101 0x2cd60a5814d0cc1 0x33242e884cd1629 0x69c3c9878319b6) (w 0x2c5659681c71966 0x8ac2e88b310e89 0x1e4c13f821105a2 0x69c0e38cb31a26)) (q (w 0xa240e3830c9663 0x2c5433080531662 0x6941ac8b2d0f2e 0x1d121acc28d061b) (w 0x83c10b822b0602 0xc340e983590522 0x2a12266c359099a 0x22041fc4b158bd6))))) (q (q (q (q (w 0xc344da8759162a 0x26d65be885a9103 0x17044da8d130bd1 0x1e4c3c584a518e6) (w 0x369c44089251232 0x13341278661038e 0x280c34c45c1861a 0xd6414885c11962)) (q (w 0x93c33088810e8a 0xa3c266830d0eb2 0x14c63e430d861a 0x230c24282cf166a) (w 0xc3414082830b86 0x38541674359838e 0xc340778215050a 0x1db44b88698899b))) (q (q (w 0x19842668091010e 0x12141ac80ef1992 0x377c0b94359861a 0xc3407782f1090b) (w 0x424330435986b2 0xd62186c30d020e 0x1c8a186c30d03a6 0x1b4a1acc735052e)) (q (w 0x52439844cd8282 0x71c1768d1a8b83 0x22062f58c9b0456 0xda1adc35b07e5) (w 0x3bc54c48c38b16 0xde40eb85029233 0x280e6b885e8936b 0x2b3a58ac51b0759)))) (q (q (q (w 0x24643c24acf81ae 0x2cc606e8dd8965b 0x28e09b80a30269 0x2aa254c0570951) (w 0xc22340ab8166 0x2cd649d87728167 0x57225bc7a5096d 0x272c53d415d8bfe)) (q (w 0x2dbc11b8099193a 0x9444ea89051936 0x207c53d40998502 0x2540298a79086e) (w 0x241464d8b6f046e 0xa04013828504a2 0x1d453e40998132 0xcb41b082de903f))) (q (q (w 0xb7e1288cd509ba 0x21aa1b0c22f041d 0x3bc433848b172e 0x7741094a7b849e) (w 0xa145918a7a9673 0xca46604a7b903e 0xef25acc24f0026 0x16c43a7844b1ba2)) (q (w 0xa0440c8b590fc6 0x219c40f831d0636 0x1d925acc24f0026 0x2de60668b5f8be6) (w 0x93c009886716b2 0x17b4164821490cf 0x29ec40f828510ce 0xb142f642c98212)))))) (q (q (q (q (q (w 0x74c1b048678616 0x2d662e88b9e94f7 0x1a5c34d8b8d0d29 0x4f416a81eb016a) (w 0x5dc0b9807500f2 0x1e2444f86d0816b 0x2d446180370e82 0x3bc0828041030a)) (q (w 0x322c01a892509b2 0x15cc2518b591b7e 0x2e4c0bc40b58b62 0xb542f6813d0916) (w 0x35e405a823b03ca 0x1c0778241191a 0x109c01a8cd5039a 0xb241408a7b04a2))) (q (q (w 0xba46c240b5850a 0x1d043c486d10d2a 0x277c3454179924a 0x5dc03c8a8914e6) (w 0x227e11d81791186 0x277e0a08ca70dad 0x5cc4ef81410da1 0x2241f280b893bf)) (q (w 0x41461680630082 0x227c4ef88c302f2 0x9042d88573193a 0x1364007800701de) (w 0x7345ac8cdf1b7e 0x322c01a84a319aa 0xa0453d8251084e 0x2d42f582850592)))) (q (q (q (w 0x5dc1ba8b9282f3 0x367c0f8853b0e02 0xcbc0358513090e 0x3c0778179153e) (w 0x29ec01a8cd5039a 0x94405a8c390592 0x2e4a0bcc2850502 0x367c0bb80751306)) (q (w 0x3bc2d88a9f065e 0x1ed46604427801e 0x19c21387019b6e 0x2d41658c3902f2) (w 0x29ec12881cd006a 0x2d614282c90502 0x8520bccd5d0199 0x207c16481d3050a))) (q (q (w 0x16c2213c0350597 0x11cc6db87b592ca 0x227e05a8d5d0502 0x16c4092842301d5) (w 0x93c380816d02d6 0x1c0621f84c68847 0x2f1c4f88c530ee5 0x131c21b85b10ae6)) (q (w 0x108a4c1c4a51b7e 0xb7c4c1814d00ce 0xb241428251113e 0x108e2138281016a) (w 0x17440ec8e1505a9 0x108e16480ef0846 0x1b343b984070e79 0x10142d844078eda))))) (q (q (q (q (w 0x2bdc6de440590a2 0x357416d80ef090a 0x5e405a84270846 0xb1465780b5084e) (w 0x5e621182c10586 0x108e3b68af70e79 0x1292213c35d12c5 0x12165b088f506f2)) (q (w 0x5e405a825105be 0xa0414282c90132 0x1e243e189b68133 0x17a45b089251186) (w 0x249416482850112 0x9446df84a50132 0xb2c0bc897d1112 0xa0416f4099816a))) (q (q (w 0xa1404c8485016a 0x122c12881790592 0x233c464409982f2 0xd7a05ac5eb03b2) (w 0x34a031c00700c6 0x357464a4179924a 0xb264408b6f03b3 0xaa460b88811929)) (q (w 0x75465d42c98592 0xb7e60b80cc8597 0x22062f589cd0041 0x5244a7848b0ee1) (w 0x1cd4415817f0d3a 0x152c12f482b8592 0x267c2ec80cf081a 0x2e7417284790b7e)))) (q (q (q (w 0x1e7441586d904ca 0x33e1648735182e 0x1a2404b8de71841 0xc2c0c081ed11ca) (w 0xa9c3ec848b0622 0x8ac2f58dcd1be6 0x72c620425f8592 0x28fc10881a704fe)) (q (w 0x123a153c22b0bd6 0x305c39b847904be 0x2e0a12fc2c9006a 0x72c1538c3318da) (w 0x84418581a703c6 0x33c60b88e5147e 0x33e11582c904e2 0x33a153c1a718fd))) (q (q (w 0x33e01a825f1586 0x97e1e285431789 0x10363b983cb0f2d 0x23922a5c075187d) (w 0x1fac363482b9b2e 0x336447280751056 0x8ac16482a9151a 0x20ac0f980ce9057)) (q (w 0x1cc44918736819f 0x227e1208c429057 0x247c6cf857d1909 0x1d941798d990306) (w 0x17cc00182390616 0x33c01a80cd15ce 0x3346ae82a90592 0xd416f80cf006a)))))))) (q (q (q (q (q (q (q (w 0x2e4c10042df819e 0x20b46618c7c9193 0x260e116803492c7 0xaba4cfce1f0e25) (w 0x15f45028c7b08c6 0x36ec34344639b3e 0x1d4042807b006a 0x27c62b185ec93bf)) (q (w 0x1d62333c5a50ccd 0x381424847599316 0x156406785ec94e7 0xa246318b5517f6) (w 0x31c25bdc3f90552 0x220c44f8c190bae 0x1dcc36682db117e 0x2ad418589fd17f6))) (q (q (w 0xfe4154822b19b2 0x41c40d45d78e52 0x2fc4472809116ce 0x8ac1fc82a90616) (w 0xf0a2ebcb7b0bae 0xf02441c31b063a 0xce244fc3c3071e 0x2de45a64b7b81de)) (q (w 0x35742eb8c9496f3 0x2e0627488e48baf 0x2b9c185811f06a9 0x36443f89d50472) (w 0x17b41548c19051a 0x47e0668c170bae 0x31bc45f83dd13d5 0x7b450b88130a86)))) (q (q (q (w 0xaa45468e351b32 0x305c1fc43558472 0xd408f835513d7 0x1a8c066411f8bae) (w 0x1b3208fc035023e 0x336447283559b2e 0x1a8c1fc82a9151a 0xfe62eb811f0466)) (q (w 0x198a50bc2a913d5 0x2b9e23280111676 0x232c1448b670e4d 0x27542e9857d0ab2) (w 0xf741da8bf515ce 0x24404985431bb6 0x77c47281ed00ea 0x21144f585ed19b2))) (q (q (w 0x8cc50b8311156a 0xb7c2eb811f07f2 0xed664d81d8823f 0x47c16489eb0552) (w 0x175e04c828c87f3 0x27ac1fc8c8b023d 0x112208fc11f0592 0xb2619f8403020e)) (q (w 0x24aa1fcc1df1235 0x27560098641063e 0x1a2a1fcc3f91419 0x175c1434a0d9a2a) (w 0xcc454f862c850f 0x18b645a88548baf 0x249242ac21f1b81 0x174458948b585be))))) (q (q (q (q (w 0x2b9e2e88be2942f 0x3842589c1cf16b1 0x14a432f4b598012 0xc8e00783229707) (w 0x1fe21abc52906ad 0x26745a147f98a36 0x1ff628c87fc9687 0x18ba060c5f90181)) (q (w 0x173c72e45f98b9e 0x2a3e54782ca8c5f 0x2652543c98b150d 0x17cc2ec4995933a) (w 0x222e245888a8bb3 0x233250cc4611431 0x6340e148cd8a4e 0x21be070886e8387))) (q (q (w 0x386a22bc31f08ad 0x262c2314b8b9b9e 0x18b6003862c88c7 0x101a139c5ff04e5) (w 0x180429844078be2 0xa2e14589568a63 0x35321cec5e10739 0x16ac33345ff924a)) (q (w 0x166e300859a8ccf 0x108a2fbc5f70bd1 0x17ec2f444238be2 0x14fc25d84fe8be3) (w 0x143c58d805717ea 0x13fe11781cb041e 0x3022fdc5870ff9 0x14743fa40c18b26)))) (q (q (q (w 0x1fd64928e4e8c03 0x2b923fec0d910dd 0x8b465c486f8bea 0xa2e19f828a95cb) (w 0x204a040c1050101 0x21401a48138552 0x2e862e38754971b 0x2cf209dc1870275)) (q (w 0x5ec6f84ba38f9e 0x2eae0be8a209753 0xcfc003879f1685 0x2eb65b18b6116fa) (w 0x27aa5dcc55b0881 0x28243c749eb85be 0x1a725e4c79d0db2 0x150a50dc6d91436))) (q (q (w 0x2ec401a4bdb8a26 0xc3a5d8c075010a 0x349a5eec22b11ca 0x11ae238846b027a) (w 0x21945a68c6f1645 0xaa40d38cd116aa 0x8ac5f84be393d6 0x27ac154828d03b2)) (q (w 0x27ac1068a8c97d3 0x25c0bf8662841b 0x8ac188820d1506 0x2fa440b86610796) (w 0xe8c60c828d01b2 0x7644f582a9023e 0xa24473839e841b 0x17b45fd8cd90ab2)))))) (q (q (q (q (q (w 0x2fe40d2811f0746 0x33c5f182a9041a 0x318a067c9eb03b2 0xe8c1448b511846) (w 0x1c4f582a9023e 0xd43d780ef019e 0xb7c4158d5d019a 0x8364f582a9076a)) (q (w 0x83406780871051 0x2ad2067cd5d192a 0x27ac15481d90456 0x85c68840cf819e) (w 0x27ac64580ce83b3 0x22fc6cc8812841b 0xe7e4f58a8d019e 0x2141cf89510f21))) (q (q (w 0x7cc10682df0e6e 0x17cc06643b5823e 0x7640cb83b5019b 0x76608f8529032e) (w 0x2de41bb8b8719fd 0x128c29b8109153e 0x8f463d85af0d3e 0xe7c43f8225042e)) (q (w 0x7cc16f85ed117e 0xa3406c811f0a52 0x1d940ec8c190552 0x27ac067820d019a) (w 0xb7e11c80ce844b 0xb7c54682db1149 0x33439b82250f22 0x76460c8241041a)))) (q (q (q (w 0x28640c140cd93d6 0x150c05380a507e2 0xe8c66c88e503da 0x8cc1888845023e) (w 0x27ac15480cd006a 0x22943aa40a5819e 0xd44cc82410e4e 0xaec6c28688819b)) (q (w 0x24940c48167027a 0x5e400189990482 0x27a4067c035014a 0x3ac0668a9d0662) (w 0x17b45cf800310ae 0xb6c43f8bff0afa 0x7942a181eb03be 0x247c12982f503da))) (q (q (w 0x3360528d991332 0x18a08fc42d0ad1 0x249424941d980a6 0x7b40f28543078a) (w 0x3342d8844b014a 0x112c22240cd89b2 0x24945e38405091a 0x2604052824f0132)) (q (w 0x366414386ad05e2 0x7942a183c5019a 0x14fc6cc899903da 0x47a04cc1ed03ca) (w 0x36643e58bf5093a 0x17b429f85a503be 0x3360f681e50a86 0xfc42b68087188d))))) (q (q (q (q (w 0x19541dc80cd082e 0x14fc2d285430bda 0x2d42066c1ed03ca 0x77c10781a51b32) (w 0x244434411f83ca 0xa141298565023e 0x17ac2e6849d0cce 0x69429f8d99019a)) (q (w 0x2640ef8b1b041e 0x232a066c1e503da 0x47e2a183b9133a 0x8360088a9d012d) (w 0x17ac112c2850ae1 0xc7c24e899d088a 0x834009831d17ea 0x6942d8857d0ffe))) (q (q (w 0x8961128444841b 0x17ac112843b1851 0x17b42ab8994844b 0x13fc24e85b1044a) (w 0x15f43ff811f041a 0x29946cc80cd0b62 0x77c58d820f034a 0x7940f680990a86)) (q (w 0x190456b892a819b 0x173c34982891986 0x694066895304a2 0x2640f281df041e) (w 0x3360c48b368133 0x15b208fc4a917e9 0x1484266420d93c6 0xe72112c5e5073a)))) (q (q (q (w 0x2e3a154c5e50282 0x266c24f83310396 0xb7e2be85eb0eb2 0xc464688ccd0421) (w 0x13b4009839f83ae 0x19544ad849f0806 0xd343d143b58bd6 0xd3629480350916)) (q (w 0x2eea1dcc5eb17ed 0x72c5478ae91a2e 0x127c1dc85eb1932 0xd4245834d0773) (w 0xb7c1da434d8a52 0x150c632850085bf 0x143c0e584ff045e 0xd3416f87a3091b))) (q (q (w 0xd428d848b0bd6 0xbc45db42df8a52 0x8940a4872f069b 0x14843aa85e5073a) (w 0x31cc2948035045e 0xb7c112c52113a6 0x175216fc48b0bd6 0x139c27282bf12d6)) (q (w 0x5244d0892907ea 0x11e42f285e10bd6 0x84417883548953 0x8bc3a781c7176e) (w 0xd54254872886ab 0x23bc3b58035072e 0x122c16f85eb18e6 0x13362f5848c8953))))))) (q (q (q (q (q (q (w 0x139625484d98916 0x1e8c273c1cb15d1 0xe7c254848b09ca 0x13943d1849f0bd6) (w 0x270a1cfc4a90916 0x30445c784e593de 0x10e41fe87bb0662 0x127c16f874f0bd6)) (q (w 0x373c2548db3147a 0x13fe245839f006a 0x13965c7850d09c9 0x1dcc2be8d630911) (w 0x13fc2b484e50662 0x36cc6e7849f147a 0x12a41cf8003006a 0x17ac2f082df0e9e))) (q (q (w 0x143c04d42df8916 0xcbc24585eb073f 0x18f45c98de28953 0x2940bc8025082a) (w 0xee412b8003006a 0x7a400688d1016a 0x25a41f5843f06fa 0xcb416f84a9135a)) (q (w 0x26c5608c1713ee 0x96197848b0bd6 0x5b42228e310069 0x233c05a83470422) (w 0x78c2a7800711a2 0x22040f781e903da 0x26c1fe85690852 0xcb4012832f0916)))) (q (q (q (w 0x2782012c5eb161a 0xee62488e09078a 0x2b0460b82df1459 0xfae2f580250fd2) (w 0x1e24254c47919c9 0x11e41dc44ff8b0e 0x13d42b084ff0f3a 0x305c2f48c171a3e)) (q (w 0xc459143b98fd2 0x41422283470056 0xfac12883b90006 0x2c3419682df0916) (w 0x17ac1fe89f71582 0x8bc51843b9804a 0x265c0d38013185e 0x13b42f58ac10652))) (q (q (w 0x28a1f5c3b90006 0x28e59180970562 0x1dfc39b86430db5 0x166a27ac7630dde) (w 0x2e740a184f50ce2 0x4d401f817b178e 0x3640518bbd026e 0x13b41f58b4f001a)) (q (w 0x2c34196848b0006 0x2b0460b89f70482 0x17ac1fe85690852 0x28e1dc80250fd2) (w 0x50e0ad84791bd5 0x5641f5c06d02d9 0x37ac62a8c5905b6 0x1fa40a1815b1086))))) (q (q (q (q (w 0x122c5a783ff14e2 0x2b0460b82df1102 0xff42b484290ae6 0x56e05180250bd6) (w 0x5540a8804f02dd 0xd40428b6882a3 0x5e462c86cc89ff 0x14de245803509fe)) (q (w 0x15660d387011165 0x14de27f85370ee5 0x19c63b984d50e6d 0x1a4e35482a30e69) (w 0x156401a8303091d 0xee45608c170916 0xc0e2f5815b0146 0xd23acc4790ce1))) (q (q (w 0x56c18187590ab2 0x17ac560848b0146 0x317451f40a38772 0xfc404b8e090a8a) (w 0xc2a0adc22b014a 0x29410881df0566 0x1d45958b688607 0x122c115815b0606)) (q (w 0xb6c2ec415b982e 0x8e4710830b09ea 0x56c15981ad1462 0x305c16f88810286) (w 0x15a421485731582 0x241dc80250fd2 0x36422283ff001a 0x27dc05180a5169e)))) (q (q (q (w 0x56e2f58b0d07fa 0x2f74181c07516d1 0x14fc6e344f58302 0x84425e81e30ab3) (w 0x305c27a8097147e 0x34f45e380030456 0x364222815b0006 0x2945a78009001a)) (q (w 0x2b04586848b0146 0xee42f583fd13ee 0xb6c3ab88108147 0x1c845cd86db0bf2) (w 0x240c3b987910f3a 0x210a0adc251056e 0x17e4115815905d2 0x37ac4bd82db176a))) (q (q (w 0xb7c24585eb02b6 0x13b43f881d304a2 0x15a42b98ac10652 0x28c1dc802507fa) (w 0x1aaa0adc5eb13ee 0x13d635f86bd0b36 0x24dc22a8843128d 0x1e7462a87488bf3)) (q (w 0x17e646284f50bf2 0xb6c16082c3123a 0x9443f481430bd6 0x2a445b784e08587) (w 0x33ea270c0030566 0x7346de82d51bba 0x11123ddc5eb03f2 0x20461a284c7005a)))))) (q (q (q (q (q (w 0x50c16187bb0bf1 0x20443f882510fd2 0x56c001803509c2 0x941dc80a304a2) (w 0x27dc56085690ae6 0xcb419483fd161a 0x9616f848b0bd6 0x1d427a89371b29)) (q (w 0x392458d82db1436 0x2a143f489ff06aa 0xed40fc8bc71c12 0x10e42638b5b1296) (w 0x259c2c18c170fe2 0x9424585eb1a3a 0x2622051c25104aa 0x169422241438bd6))) (q (q (w 0xc6c697865502b7 0x15a2161c5eb063e 0x157c2d8415b82b6 0xabc1aac15b085a) (w 0x17ac2608b5b150a 0x954128810b0586 0x4f40ec8dd4876b 0x2dc1e28a7283b3)) (q (w 0x2cc40ec823f15ea 0x35740e682d5027a 0x108a05bc185006a 0x2f1c05b82db189e) (w 0x241205bc0351946 0x13cc05b82ed140e 0x17ac26984bd0b4e 0x2a445428b64816f)))) (q (q (q (w 0x10cc21c8569016e 0x7e40a1806b076a 0x10416187f10662 0x17ac08580a314c2) (w 0x95412880250916 0x2de01f8e468147 0x10fc0fc8d8b0c22 0x34bc2608aaf0fe2)) (q (w 0x50e2308a610006 0x18446c5803f0275 0xfe0018c9b03f2 0x19dc40b8dc50cc1) (w 0x1fa40a185a7007e 0x298412a85690ae6 0xc5438a8f08c2 0x2da01fc5eb0146))) (q (q (w 0x2a140fc861113ae 0xfc18f843b0fe2 0x942f58a6108c2 0x259a01fc0a30006) (w 0x275c0c38bbd1ace 0x7e42798611150a 0xc01285eb001e 0x2dc68e87f0816f)) (q (w 0xfe01f80a30bd6 0x9d4412829106a9 0x90424585eb04fa 0x1b4178816c8147) (w 0x3d45cc80a2816f 0x131c0cb84c104a2 0x4f41788d7a8147 0x277c59d81750d8a))))) (q (q (q (q (w 0x122c2f580a30e26 0x2eca051c2511102 0x4ee17881e1152e 0xbc409d8a9702d9) (w 0x4ec59d86a08277 0x220405186b1010a 0xb412a802501d6 0xc01a8345098e)) (q (w 0x122c128803f09da 0x28e5ec8772807f 0x21413680af0069 0x38dc0ba817313be) (w 0xc7c2d388390146 0x13046be813d0ad6 0x17ac2b883f50872 0x17a42ef87e90916))) (q (q (w 0x134c6ae82df0fd2 0x17ac2b884390982 0x233c0e78ae8815f 0xa24057413b8bd6) (w 0x35f42c185a70276 0x15ac21d84390982 0x122c2f5803f0ae2 0xfbc1d0403f804a)) (q (w 0x13c514822d03d2 0x304c0aa8b5b0392 0x27cc34f40af9bee 0x28a09dc6890d16) (w 0x38fc39441439392 0x50c19e896f03b3 0x85c1168bc50276 0xda402b88290422)))) (q (q (q (w 0x524394414384e2 0xcf46ad85c0847f 0xe84282817504e2 0x17c03a808707de) (w 0x1c0358b5b0286 0x9c457a80a280d7 0x52423c81c08287 0x4a0e0c143067a)) (q (w 0xb7c276894b00d6 0xa24057857307ea 0xcc421d856b0b4e 0x1304269802514c2) (w 0xc7c2018439098e 0x220401f85eb0ae2 0x70411f406b8916 0xfd403580350286))) (q (q (w 0x122c01f85eb0ae2 0x10544768c0a80d7 0xc2c5be802306d6 0x77c0098003006a) (w 0xddc0dd81cb03ba 0x1ac4b48a4f071e 0xcc42b585a705be 0x1304269802514c2)) (q (w 0xc7c2018439098e 0x122c01f85eb0ae2 0x2be0a489f480d7 0x1ae2f5806b1775) (w 0x2fbc0b680b91bd9 0x14442381ed03d2 0x25a446788d103a2 0x14c05c81888287))))))))) (q (q (q (q (q (q (q (q (w 0x166a0e0c16d02de 0x13fc5ce8cfb178e 0x7bc5f786710382 0xc440848b03d2) (w 0x215c052803502f2 0x1dcc67d859a8383 0x122c5e384ff173a 0x215c052803502f2)) (q (w 0x85c57a8a2284db 0x4f402c81f10ce2 0x220424581c102da 0x19c052803502f2) (w 0x135439841c184da 0x2a740ab868884eb 0x87c10e82750a86 0x24dc358415785fe))) (q (q (w 0x7940f681570ee2 0x16c445a81c105b6 0x320c0a18179085a 0x9fc009802501d6) (w 0x308c01a831f0356 0x29426381a70006 0x10e4260840304ae 0x220401f806b0482)) (q (w 0xa320a1c5eb0916 0x130c26385a7087e 0x10cc25e85b482af 0x56e0ad84c08383) (w 0x55c142827f0382 0x942c185eb0ad2 0x17ac0a1856900d6 0x56e2f5815a82af)))) (q (q (q (w 0x9d647282f30605 0x25c10580a103e1 0x1cbc65587308143 0x7c613882b90e6e) (w 0x5b45e389bb1285 0x28410881bb03c2 0x28624582711102 0x7bc108816d0605)) (q (w 0x9d418780a103c6 0x6b444082af0456 0x250c0d08ca88143 0x16420d0cd5d178e) (w 0x1cc59b816d02f6 0x122c0508aaf0342 0x21cc14881ad1102 0x6b425e81c109ce))) (q (q (w 0x3652050c4330916 0x59c0f8850910ba 0x29c0dd81df1442 0x1c411683a1041e) (w 0x2ff45918075012e 0x68624583811102 0x2143b58b850ee5 0x2f1c4a1814916d2)) (q (w 0x197c21141ad8916 0xb6c0f2815f078a 0x59c710816d0312 0x27402081ad00e6) (w 0x122c0d08003006a 0x386a0afc2df1102 0x2741858041082a 0x7740ef8003006a))))) (q (q (q (q (w 0x2ba427384270376 0x134c2d3815f12d2 0x56c19980a10986 0x3644b38a610662) (w 0x2400683ff01aa 0x15a40ab8be7169e 0xfc03582410286 0x9416f848b0bd6)) (q (w 0x1ae2458682807f 0x1cc4050ce250d71 0x72c41841438e36 0x17ac0ee8ccc82af) (w 0x57e55c873682b7 0x56c0ab41a188f2 0x6b6643869482b7 0x1aa0adc03f02b5))) (q (q (w 0x1fec51b41c19276 0x7060a181c1010a 0x357401f82df0916 0x2a2c1b480350006) (w 0x7020f8c5eb039e 0x153c28180b506d2 0x56c001803503e2 0x17ac245803f05be)) (q (w 0x73c2a7415b9aba 0x25545c540b5816a 0x27bc04d81850656 0x7840f1815502da) (w 0x6ec0ee81df03a2 0x3ac05280351102 0x17ac4cb80b50006 0x26e245802502b6)))) (q (q (q (w 0x5d42e08c4f047d 0x2f1c0c2835f1726 0x234402881ed02da 0x13f46668007119e) (w 0x2d404d854f0a06 0x122c001803501d6 0x17ac4cb80251102 0x153a04dc15b014a)) (q (w 0x17ac04d81cb0622 0x2e64357409b8916 0x15c205ac82710d6 0x33f20adc40304aa) (w 0x13941cf41c18fd6 0x26e24585eb0136 0x2143468e010ee5 0x7c652c892a83a3))) (q (q (w 0x5e40e887dd1a7d 0xb0e052848b0573 0x30bc109802b0025 0x111418d82c3006a) (w 0x942b489670b52 0xa440f885eb132e 0x3345b442c3851a 0x4c0aa80750116)) (q (w 0x2944408c2f0426 0x33415c8034819b 0x9424582ab01d6 0xa4405285eb132e) (w 0x7c4161831f051a 0xae61b387d0819b 0x78400f82ff87de 0x31841c080130116)))))) (q (q (q (q (q (w 0xc6178213041e 0x10e406682b509b6 0x122c161831f085a 0x26c01f80251102) (w 0xa342f58997014a 0x21ec6308002819b 0x5b45b442c3856a 0x1d40ef81e10623)) (q (w 0x30bc109820f02aa 0x2e4c59b8b6886ab 0x294440848b0312 0x19542d4844486ef) (w 0x5421cfc31f0636 0x2e4c5b48b371176 0x5e41cf8d9f0312 0xaac0758355006a))) (q (q (w 0x220424580cd0586 0x265c45a803f004a 0xa440f880a50bd6 0x5bc5b440cd851a) (w 0xd418081788587 0xb0a1aac0a5116a 0x85411680750312 0x29444080eb06aa)) (q (w 0x7740f281e7042e 0xd5602981548587 0x2da40b5812302d9 0xc10a807506aa) (w 0x79c0f281dd0586 0x22041468291019a 0x7c42f58997004a 0x8547098034819b)))) (q (q (q (w 0x5b40aa805906aa 0x6240aa8b368587 0x33a21cfc06d00ce 0xd740678b4d053a) (w 0x77c26e820f064a 0xb0c16d809903ca 0xfc440848b073e 0x7c4052809b0fd2)) (q (w 0x320c4cb80eb01de 0x10d42b882810b6a 0x17ac012843b12ce 0x20fc0668109020a) (w 0x2660f880cd01de 0x17ac142843b0ae1 0x85c1808ca8819b 0x72458d82111286))) (q (q (w 0x14dc05281a50026 0xa2418f85730522 0x1fa424585710ad6 0x3342f58997116a) (w 0x1d40528bc70132 0x3792067c09b16d2 0x16c413681a515ca 0x22d4245842d1846)) (q (w 0x1d40528185178e 0x7c613f824116d2 0x250c10b8d751951 0x206a136cb1b0422) (w 0x205c43586770e12 0x69413681c90cc6 0x367c0e8426d814a 0x13fc0bc8b930e9e))))) (q (q (q (q (w 0x7c44b3826d006a 0x122c5b48075019e 0x265c45a809b004a 0x2945e380990bd6) (w 0xd942af82c6819f 0x28645588461101e 0x9424585830556 0xc0d280cd007e)) (q (w 0x72465f41f18132 0x4d409b8187015a 0x15a4009827f085a 0x6940f886550ad6) (w 0x9407680cf0006 0x3342f58997014a 0x8b46e340ad8132 0x11e40af8772819f))) (q (q (w 0x8b458d813b019e 0x28da067c211042e 0x1fac2b040ed9a3e 0x1cba076c0ed13ce) (w 0x1d407681378fd6 0x9fc41781c9019e 0x122c32a856b0026 0x22d404d803f05be)) (q (w 0x69405285eb132e 0x1112067c0990006 0x1184407855f15ba 0x33c2c182ab1562) (w 0x942458003034a 0x33604c80cd007e 0x5bc59b835511c9 0x5b40e48154819f)))) (q (q (q (w 0x206a076c8e50422 0x1d4043815f8fd6 0xe7c11680ec830f 0x6940678189030e) (w 0x34fa067c0a5073e 0xb6c0f8c1d115ee 0x37dc1bb8d9f02da 0xd40d881790016)) (q (w 0x2204245839f019e 0x26405288b5007e 0x9406680eb015a 0x7c2136c5eb132e) (w 0xb6c0f281ed10f6 0x6c40bc8df702da 0x22d41cf80cf006a 0x334075826d014a))) (q (q (w 0x94440848b015a 0x2642f58997007e 0xd419a80a2815b 0x4c65981a50376) (w 0x65c3f481f905e2 0x325c66181b0819b 0xfd409e80cd029e 0x94449583f9063e)) (q (w 0x17ac4cb8099015a 0x26c01f82df0916 0x17a46ac8bae8133 0x11e4627873c815b) (w 0x2b4066c7450e96 0x11142af85b10522 0x122c49282df153e 0x136c2168366815b))))))) (q (q (q (q (q (q (w 0xe8419880ad12ce 0x79c0f482d107de 0x71c6dd89ff042e 0x122c2f58a85176e) (w 0xbfa067c8e51102 0x7c60f381e9045a 0xf141f78ba91b39 0x20c40f181e10572)) (q (w 0x9b65b2892503e2 0xfbc1368b2b1b39 0x78c0f082b9078a 0x24c46ae81f11062) (w 0x28a0f8c8810916 0x30ac136c1a1047e 0x78405c8bc50922 0x13741ae8d5d1062))) (q (q (w 0x2d3c1fa842d03e2 0x2bf42c180090bd6 0xe043f4802d019e 0xa4018848b000e) (w 0x6bc0d9800b0046 0x9401f809b0132 0x4ec13684908587 0x26c3f4848b178a)) (q (w 0x242f58b4f07ea 0x85c1168d5d0132 0x7c42d38ca50586 0x242f58b4f085a) (w 0xe040678afd0b06 0x8c018848b000e 0x26c3f4800b005a 0x6cc01488e5004a)))) (q (q (q (w 0x9b601f8099035e 0x220407580ed1b39 0x7c42d38ca5124a 0x242f58b4f085a) (w 0xf1458d81e111ca 0x160c136822f1422 0x1c1c080cf15fa 0x8c01480310916)) (q (w 0x6bc0d9800b005a 0x26401f809b0fd2 0x11e40fd40ed804a 0x6860d087fa8587) (w 0x12cc1a584a70c41 0x103c39284b1096a 0x124461581a10926 0xf14076810d0992))) (q (q (w 0x367c22b8a110706 0x32941368925045e 0x10b42c981f10b4e 0x33c57e8b4f0b06) (w 0xa4018838111ca 0x24005802d0046 0x65c0d781b3000e 0x9416f848b0bd6)) (q (w 0x26404d87e9007e 0x1d44db81fa8047 0x33e01180031646 0x1afc35b854d099d) (w 0x26c01f80cf0286 0x2c8c01a40cf8132 0x68603a8b9301db 0x33c6cf84910586))))) (q (q (q (q (w 0x17ac5f380230916 0x9404c8afd0b06 0x1cdc7128720819f 0x264067849108f2) (w 0x6be1ff8354819f 0x2da403a81d101d9 0x7465e389431952 0x7446cf81a116d1)) (q (w 0x2f9c011809b0916 0x26457e85830bd6 0x77c18541d1804a 0xc156822b041e) (w 0x9b671286b083e3 0x28fc01a80851136 0x2da44a1814900ea 0x122c5e381d103e2))) (q (q (w 0x2bf42c180230136 0x1aa0e8c0250132 0x7ea035c143189e 0x1f041e284910be6) (w 0x6842f58be700d6 0x7c40e88b2b0916 0x9404c8afd0b06 0x122c0d082c30046)) (q (w 0x1ae01181d11656 0x686004800d012d 0x100c0b680d50ae1 0x22c107818703be) (w 0x6bc440822d00da 0x2f1406741af8bd6 0x2c8c0d78925045e 0x122c0e8806b0046)))) (q (q (q (w 0xf146508bc483f7 0x2c8c0d781fb019e 0x24940e880230916 0x35449a41af80d6) (w 0x97c06741fb81d6 0xffc0a881e503da 0x22042458189166e 0x7ec035892503a2)) (q (w 0x17ac01281af0006 0x33c1e580a28587 0xffc5a783f50286 0x26c3f4848b027a) (w 0x6bc001806b124a 0x9457e85831b3e 0xb0c2f5809917ce 0x108c1e580ce8147))) (q (q (w 0x28c0b682db0286 0x7ec1618d9f00da 0x24940d78003006a 0x2bf42c181d100d6) (w 0x220424585eb17ce 0x612035c099004a 0x2922051c189016e 0x33743fd86b101ea)) (q (w 0x328c24883cb0e26 0x60c0058d9f1aba 0xd40b680b5178e 0x71c0f081cd0566) (w 0x28c48e82ed1b62 0x26c01f88810916 0x7ec035815b0132 0x2882051c5eb004a)))))) (q (q (q (q (q (w 0x2de2f5891d05da 0xe845e2803b0661 0x124400583c50a86 0x7840e680b50702) (w 0x18bc5d9803503ba 0x1d4341403b978e 0x328c5e283cb0176 0x7ac4f283c50a86)) (q (w 0x2dc492803b03ca 0x36040518df5178e 0x26404d88810916 0x940fd806b02b6) (w 0x2e4c30e403b8bd6 0x2146e940a380ea 0x1d40518dbb006a 0xfc16f848b02ea))) (q (q (w 0x4f403580230132 0x28ec6ae403b8076 0x26e435840a3924a 0x136a05bc713016b) (w 0xe843de82b9015a 0xac16883ef0016 0x8bc04b8027003e 0x8ac0f381e5045a)) (q (w 0xe044188215042e 0xc5fe84f3038e 0x17ac011806b0076 0xfc01288810916) (w 0x7e04c809b0fd2 0x1dcc3cb8c271669 0x966e587888047 0x1e52015c3590e15)))) (q (q (q (w 0xee38d8745052e 0x1aaa01fc47b0c85 0x1ae603870d11c2 0xfb204ccaf5016d) (w 0x2bd4412409b86a6 0x20944fc8c6a815b 0x30aa067c4691bd6 0x30aa0a1c491129e)) (q (w 0x6be1b684911392 0x240a0a1c9250285 0x1c4c3b9873d14fe 0x85c1288bc50286) (w 0x2edc54289ff045a 0x7c19082df0916 0x50e2f582d5027a 0x13c5fa839506f9))) (q (q (w 0x122c04c404f83de 0x4f40a18003006a 0x50e2f5825105aa 0x2b424989031bf9) (w 0x37ac47086be815b 0x1bcc63541cd8e42 0x23140e68903104a 0x73660082b30616)) (q (w 0x8a067c0cf0bd1 0x2141e98c4f08f2 0x1fa4245849b0916 0x12740018035039a) (w 0x73c0e381e303ba 0xb7c24581430376 0x7c1288241092a 0xabc3da8e088047))))) (q (q (q (q (w 0x50e5e389250916 0x190430889251b8d 0xc472820f0052 0x94412a848b0286) (w 0x15745e381e50582 0x7c01182ed05e2 0x2b40a081588287 0xc01a88c500d6)) (q (w 0x150c29f83c514ce 0x122c24e81431802 0xb6c128824105be 0x24940f681e50582) (w 0x7c01182ed05e2 0x249443d8e0880d7 0x1f2c2a184dc815b 0x16c42d7845908ba))) (q (q (w 0x55c00182af015a 0x2f1c035849f111e 0xbb417881e503da 0x17ac2ae82510046) (w 0x108a011c01f0916 0xd45c98bc5075a 0xa240c2815712aa 0x160c22285a908c2)) (q (w 0xcac197856d068e 0xdf463e84030a86 0xda402d864118ca 0x7940f6888f192e) (w 0x13c16d82ed05e2 0x17ac0e7849f05a2 0x8c6be82df0916 0x2bd4211404f803e)))) (q (q (q (w 0x7741af8e1a80d7 0xb4404e81bb03c2 0x61403582db1076 0x122c2f58003006a) (w 0x35f464b813d05be 0x2e04168406b8046 0x4f42f5806b038e 0x2d92035c0231afa)) (q (w 0xfc400181dd129a 0x284c2318a8705a2 0x2b62f58d9909a6 0x16c42ad8a530889) (w 0x2a7c3ed83a08287 0xc15781430896 0xd140e381e303c2 0xbc4275838105a2))) (q (q (w 0x2494056806b03f2 0x4f4190848b0bd6 0x127444080231afa 0x15b2035c01f009e) (w 0x2b62f585a9085a 0xff426b8b2b1799 0x217c2b685ad029e 0xc8424e8d7d1102)) (q (w 0x78c245883b0702 0x2b417682d103c2 0x25e20a1c5eb1072 0x17ac22284c5159e) (w 0x13ac6bf83a082b3 0x56419d83450662 0x50c2ad857d0b4e 0x7746008d5d015a)))))))) (q (q (q (q (q (w 0xb441c081e303c2 0x20e417680031076 0x122c2f5806b150a 0x22040118d7d0642) (w 0x1ae00f804f093a 0x12fc2b68d0b0889 0x53c63e820f0806 0x330c16882f103ca)) (q (w 0x35f400f85eb038e 0xc04c80348287 0x4f4245806b0286 0x13c24e80231afa) (w 0x28543b6406b803e 0x33ec49b86050ee2 0x2bd43b587730d62 0x258c001803502f2))) (q (q (w 0x2940b184eb178e 0x4f424585eb00d6 0x13c24e80231afa 0x3bc41f4023803e) (w 0x12fc0098403088a 0x60c51f88290906 0xc3c03a82b3015a 0xc8413a8b69194a)) (q (w 0x12741158023014a 0x12ec2da404f803e 0x1ae23081f1055a 0x20740f681810ab1) (w 0x305c5e3822b194a 0x4c08e8ac88133 0x7c1908bdd1052 0x12fc0d480990606)))) (q (q (q (w 0x1ac011848b0976 0x84a04cc01f093a 0x116c4e040ad8606 0x2b20a1c5eb085a) (w 0x50c11580230132 0x7c24e804f00d6 0x1a5c6728688809f 0x379c0a4872e80d7)) (q (w 0x2722035c06b129e 0x11e4615836d18be 0x2d2035c06b13a6 0x1ac04cc713047e) (w 0x13c17989c71a7a 0x29401182df0916 0x2b624f8156809f 0x29400f822b009e))) (q (q (w 0x2d61368712809f 0x50e0de80a50de6 0x1a342848b2b00d5 0x13543b5414f8e52) (w 0x50e24a814f0286 0x53e3f582d70e15 0x566385858f0e59 0x26404280a5029d)) (q (w 0x122c0278003006a 0x2592027c0a50046 0x12fc49884451aba 0x12741818a3f0976) (w 0x7c2b3822b015a 0x294011825701b2 0x2d206ccbc7009e 0x2d62458b69010a))))) (q (q (q (q (w 0x1c2c354815911c1 0xcac02040b5816a 0x223c632837d0172 0x34004830b03d6) (w 0xa4440e8183046e 0x2740a1849f016a 0x17ac06c8003006a 0x90400f82df0916)) (q (w 0x13c12b800d0012 0x50a04ec0a50046 0x8441be80350a02 0xc1c0f081ef00e6) (w 0x5b471081a102fa 0x2741798b2b02d2 0x95c00680dd01aa 0x220424585eb009e))) (q (q (w 0x294011801f05be 0x2760ec8772809f 0x34fc09b836d1629 0x2745e2813b00f6) (w 0x3660d78790816b 0x85c117822d0169 0x4de3d68728816b 0x1dca0a1c925136d)) (q (w 0x97c492814301b2 0x5ac191864081b3 0x50e0bd806d165e 0x4dc1e58d830e61) (w 0x27941e28543081a 0x120c0a18bc7016a 0x58e05a849d01b2 0x2da209bc1370ee5)))) (q (q (w 0x58c5fe81a90286 0x122c44082df016a 0x1d4001849d0bd6 0x6be42b89d08287) (w 0x31ac6f387eb0d11 0x4942da81af104a 0x2da40b6816b0246 0x1d40a181a11452)) (q (w 0x7bc5fe82110976 0xc84440816303c6 0x13c00180b5093a 0x122c16f801f0046) (w 0x1238bd6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14966702233),(2,14794586003383372562438),(15,16309305567),(16,16309264590),(17,16309280955),(18,126456052023415),(21,9150449853955188408377),(23,109413756493959),(26,1425454),(27,16241320050),(29,9150666030035837517881),(30,106115422748817),(31,38690127683618369301659677),(39,16309280961),(42,576527830432489519),(48,66496823744058005491163275),(49,6493974573458757107851),(53,8634004070283554439247),(64,9187559539074045165721),(76,927843790034763854),(77,941365585509933200),(78,927847088837476400),(80,1080947480969306167),(81,12550668417),(82,1581239),(84,126456051982451),(85,66498631664601462463430801),(86,8966176090542059159727),(87,549497983914860603),(89,972886382841372822),(90,8634004073584908443823),(91,927841588997636122),(94,62870636662092568835793031),(96,1035949972367917177),(97,1121528813870317752),(98,16617236399593237087901235419493253126),(102,131955221332032),(103,5030631863654232573410554067927138),(105,1004403330808021039),(108,71335257361336705544749166),(113,74961887318280648151580800),(114,1089941486756053102),(118,11141234734),(128,1040432681274515591),(136,576527830432210991),(141,8928800659505587036207),(143,8707921675161204768911),(144,1094477525197996179),(145,8966171584743811235993),(147,56825417187140972361957516),(148,36558171682005433899783182154179158156),(153,3959603214),(155,9224466524826810925134),(157,864793392700588048),(167,102266796441614),(168,66497856892333821424468114),(169,1126033505894498363),(171,1058472368484516015),(172,1035930181091385402),(173,1126033512673534099),(174,62126769537041),(175,837749804301860878),(176,83571205660686),(184,869297544769044625),(188,1004408282301333551),(195,6862977005628823822470),(199,9150422813661096173626),(202,1819509228529057826),(205,255045873673483133110011969546),(208,113259563843727),(209,10847144912192706764806),(214,1035927979517992976),(220,2596420806301637351269552212951054),(224,837755302261940238),(225,32040223802814887316750346),(226,1342130966965346314),(250,68723839295535),(251,1085496715363197073),(252,122608097140875),(255,133049497862254),(262,75566866831512464336035991),(274,1126028563528409167),(275,109408588267599),(276,277328793864097632645758074896),(287,113262180548635),(293,1085495067505336465),(294,11289920813158069854226),(304,133049497829456),(305,1427417854162581457445396562946634865632149570),(308,128658297176175),(309,4390617853758443741226),(311,309520977762821076142776508458),(312,1523835),(313,8523269560994420498492),(323,1121499123901980838),(325,601711403165244848336144744598),(334,1171478),(336,8892389111500119351435),(338,1089941486487609391),(339,1058472918307438767),(340,61029070004253),(356,8966158073396448387219),(357,1062978719843836079),(367,16309280879),(380,1117025762320228430),(381,4464648029931456340016),(388,9187523499831867146419),(390,1080966727188471920),(392,66497856892330522419757070),(393,1468229558448218118),(396,58827831918639),(401,96768768565387),(403,1089973372055986224),(412,102264245444630),(414,12483264539),(419,1035941177416278150),(422,9224245837998635475101),(426,102264984453263),(427,43435675926575),(429,1080983221607956624),(432,132502896591014),(433,4612235493320014774298),(437,927847088837361711),(439,284756435575684562473986506758),(440,262466865186225991416331452422),(445,136355683680375),(447,128656552321162),(448,128656686538890),(454,824202166880567343),(456,1117021364273741935),(459,128656685891695),(462,549500183609204762),(469,131955220938844),(473,124806851911818),(477,122059751022787),(487,475412500584551752264598421518),(496,8670969627573507727499),(500,9150675063626660593871),(501,8117414155484147122321),(504,117112015798416),(509,1522279351851835410),(514,1121529362283692178),(515,8855365002467408986159),(520,7158160957199395111050),(521,4362567728),(535,119311173279886),(562,1121515617918664857),(564,1117024661198004336),(565,56825417187133273766772810),(574,563008782595235866),(575,15053106169082238533698),(577,1040428282691068039),(578,8929264576999940276363),(579,1810588),(580,8590958680),(582,1126032413766041775),(588,67405215344333396605190222),(590,15705358563),(592,121510196502728),(593,16242229475),(594,16242262243),(596,68726658031675),(603,1085489020795371696),(604,1080977172749582394),(613,7600900817820719300686),(614,1085496717779517615),(616,15053083660431359901748),(618,5302083631),(620,132506923557039),(628,1171482),(630,127008761045127),(633,1004405532986228875),(635,999912929817378960),(636,9261323982526869790862),(645,122060086124691),(648,133054933762162),(650,113811735830663),(662,4612231017211802542168),(664,4501537040869473394744),(666,1035941176476033082),(668,9187564043226112524439),(672,4612235524110098636859),(677,9597050909),(680,7785075503138941591602),(681,7785075503138874343474),(688,1117019163908300858),(700,8892371093803075444872),(701,71031291808900181231067275),(714,116010826260627),(715,4612231019409416134716),(716,1121528814138876080),(717,4612235524108555132988),(719,131957100691567),(720,16241401970),(721,127008090218646),(733,132506721984672),(736,131953878499355),(737,102816082608270),(747,75263823580254677375574151),(748,563017031415988284),(760,549505682912428097),(763,1080930988899352686),(765,544997684231585830),(767,9150449851752139046976),(768,508942495175229478),(769,14351864145614343323654),(770,563012083009683516),(771,14499438098204019736582),(772,1747451634491129890),(773,14942159955973048975366),(774,15089733908562725388294),(775,1842027226665910306),(776,102816082436235),(777,118761148833927),(778,14462490561363849658374),(780,3318039),(781,316949526759176629638117466159),(783,132504104468637),(784,297135835857880420980431011864),(785,1089984367172116502),(786,133051376877582),(787,3186983),(788,3350823),(789,3186987),(790,8191291231262276436107),(792,118761216139399),(793,4390680909651254837295),(796,96768432914478),(797,4464648056321144791087),(798,1080969473349263407),(799,3350845),(800,124804368777350),(802,3187015),(803,14647165200672710262850),(804,9187568552323835429075),(805,1035908187906162790),(806,15052993570294320398402),(807,1089951383434608754),(808,576527830633791591),(813,62569069289981063516536975),(814,137454725710001),(816,1080944184179867760),(818,66524816007216),(819,75264598438093461522931890),(820,4612235521361185693788),(821,132506655146185),(822,33853944816845430664527938),(823,1116972981198831736),(824,113262180925487),(825,8855486620552499159242),(826,569508639837150428363871354927),(827,1053922586415644778),(828,657604719695413264),(829,544971292731129894),(830,9224462037722206527627),(832,102266796204086),(834,12483420284),(841,9150422813657874776121),(849,13825482830),(850,8670969627573977489550),(854,126457193283751),(857,8634076139426088599690),(865,133054799724679),(869,1024088),(888,8892384612848361922736),(889,58830449401898),(891,1121528813870244045),(892,1040455772629557383),(893,1044962120432017543),(894,1080977170065604742),(895,1044962121035997319),(896,1040455773703159959),(897,1094496769738727571),(899,133055806300295),(924,131957099815024),(934,7158178969948368552070),(937,136904768495769),(939,66524816048183),(940,113262180671535),(975,1040450825162973326),(976,109408990912586),(977,131956832059503),(978,121510599205058),(979,999912930287362190),(980,131956831797359),(981,576496490189807633),(983,483350),(984,136351925075990),(985,1117024659184681049),(987,8670969628123868012742),(988,113262180917326),(990,119310703411353),(991,126456320278555),(992,9187564032779745771713),(993,1080990364070625361),(994,1126032413766058186),(995,6752057805870390009882),(996,100067236438159),(998,8191331766408306016398),(999,954878033860771985),(1001,1058448728514674830),(1002,463901001410535466),(1003,1117025762320244814),(1004,828762948495417479),(1006,62126769504303),(1007,8855301932278463569979),(1008,828762947153240211),(1009,10134085679),(1010,70376328200209),(1011,999911280751091847),(1012,1917051),(1013,483342),(1014,136354878374007),(1015,4058765613815044628494),(1016,8965991420966902775942),(1017,12885655640),(1018,1089999768120721472),(1019,132506722082992),(1020,508950193299922958),(1021,1035941176207663182),(1022,1035946674974253203),(1023,8892366588004559020166),(1024,9224435015571264102539),(1025,3691192334),(1026,4169459615446543245326),(1027,68723839295544),(1028,1044962122311065775),(1029,9187564043226314105007),(1030,559606930624056423382736355374),(1031,136904768422041),(1032,1040455773233758343),(1034,69822218379288219287560252),(1035,80273610948732),(1036,864771402066083904),(1037,837749804301860922),(1038,12953518240),(1039,1237135),(1040,127007553347786),(1041,1040432131049119914),(1042,1117005969500332110),(1043,819735405792378934),(1046,1040432131183337622),(1047,136905573728409),(1048,1035927981665935530),(1049,14315123807345938333762),(1050,1080977173152391232),(1051,619028659481759493526752977030),(1054,14899765398),(1055,12483526678),(1056,1117025761380720704),(1057,1116998272918937664),(1058,1085473625686343855),(1059,1094504467595583658),(1060,1121524408642306150),(1061,6899884020519721451662),(1062,999913480378720398),(1063,133049564938353),(1064,133055471313042),(1065,74962034468861335468687463),(1066,72544183090809514660061227),(1067,15704998011),(1068,1044962120432017583),(1069,1040432130981970062),(1070,85766269542459),(1072,1053928081825734717),(1073,927847088032440384),(1074,15503745190),(1075,8191223666271810117808),(1076,999881590447358086),(1077,927821796849270862),(1078,842269899086766219),(1079,563009333223759931),(1080,8191291231262612177035),(1082,579423041406390436032704471178),(1083,999917878827737235),(1084,115462613680263),(1085,1117025214578606256),(1086,131957099716711),(1088,16309280989),(1089,122059683815566),(1090,132505715417264),(1091,72543740508641409404895374),(1092,131957100232815),(1093,8523368653385798598790),(1094,7584022545),(1095,137454725710013),(1096,131955691233424),(1097,58034195288669679358836796),(1098,8523395675534191108231),(1099,68723839270941),(1100,4501487472134567878682),(1101,70728875764892618084179994),(1102,517946946456313882),(1103,999912930488664206),(1104,3691225113),(1105,101167352037529),(1107,9150512907648506642489),(1108,4058765613814977445902),(1109,7121163874714264961164),(1110,17780452848009836217045239751548026898),(1111,2170465435547780508135207559380998),(1112,1089954680358232093),(1115,8191291231259122057351),(1116,53199193063047703353057306),(1118,97315369525308),(1119,16309379294),(1120,69823804902845401987997718),(1121,16241320039),(1122,1116998272919207993),(1123,5030616993865470451630607920750618),(1124,7600707137191037755430),(1125,1085484072456282306),(1126,463901001343385614),(1127,1126029114626760843),(1128,1126029114626662539),(1129,463901001410535438),(1130,68727396425775),(1131,4353895502947090317359),(1132,96216797241383),(1133,1058448728581857422),(1134,517946396499173414),(1135,36876591447815424003498039),(1136,531455546046693401),(1137,545000429789265945),(1138,12685009038),(1140,9224214307853374406822),(1141,15052993573043099418649),(1142,1080959577744744497),(1143,128656685785135),(1144,1080990362393010288),(1145,999917878425231510),(1146,127007486197902),(1147,7084252354570109820987),(1148,1058448728716075162),(1149,9597018137),(1150,132505044336841),(1151,138003206168711),(1152,124801751048234),(1153,8389574766),(1155,7084387452663326171179),(1156,127007485812883),(1157,1121529363693240532),(1158,833230805940977686),(1159,8191327261709301309643),(1160,9187577558973267247304),(1161,8486326530506415587462),(1162,7121163874714264961163),(1163,8590581837),(1164,127007485706263),(1165,1094477526070542490),(1168,1040455772025577647),(1169,837748703917645882),(1170,1572993),(1171,70730351734161475378430087),(1172,6174621755),(1174,562985691509047322),(1175,1035913683047768114),(1176,132506721837198),(1177,127007620407462),(1179,66524816048153),(1180,508967236334600206),(1181,62127709175822),(1182,1121528813870252208),(1183,869298094524833945),(1184,16241279069),(1186,16175136976),(1187,545000433883217976),(1188,601696894284350887331099623488),(1191,5301813265),(1192,481917598876090382),(1193,16309272763),(1195,127007687565462),(1196,8389214234),(1198,999913480378343563),(1199,8120819785),(1200,869297544769020057),(1202,14563672156),(1204,133606435250378),(1206,237590),(1207,60478441734161),(1208,5301780497),(1209,105563586011200),(1210,9187577545775973195927),(1211,9187577559523492823249),(1213,8389558332),(1214,15772401851),(1215,1089954680828477532),(1217,11879456814),(1218,576529479699906619),(1219,68726926540880),(1221,136905372786883),(1222,563017027993165874),(1223,999913480378728583),(1224,136905439715529),(1225,8191286724913869807751),(1226,8486502191785020342472),(1228,1035929081647349934),(1230,14899937475),(1231,927841587185983542),(1232,6174687291),(1233,136355684073591),(1234,9150666051479267909830),(1235,481918149437284378),(1236,576527830432440423),(1237,1121523315976560841),(1239,1121530463808970968),(1240,68727664689226),(1241,107212048482320),(1242,9224430507025914781835),(1243,8590958672),(1244,3691200537),(1246,4966539293),(1247,123615100178949695544049670),(1250,137997300187246),(1251,869298093920854161),(1253,127008090243279),(1254,2048207),(1255,126457662636143),(1256,105561304514670),(1257,15704342621),(1258,8965959893568273334406),(1260,5906235457),(1261,6174736449),(1262,75264524642054433703206971),(1265,102266997989527),(1268,132505983885488),(1270,72845971941027068830597314),(1272,133605898305715),(1273,68723839295536),(1277,1094493470600011923),(1278,1818747),(1280,8634076139976448901318),(1281,73148646090723461310627954),(1282,9187573055923462799573),(1284,68726658031645),(1285,62127709175825),(1286,864770297587687446),(1287,1080990366889271354),(1288,9187564032779745771696),(1289,136905372786896),(1290,9187564043217320550460),(1291,1058449279075868826),(1293,1116978479159509071),(1294,576527830231138359),(1295,1053968768856678506),(1298,8892267471974620553352),(1299,67078129066063),(1300,7158129430352400441490),(1301,72846340916443688849703106),(1303,101713416036400),(1304,1117024664487215270),(1305,1121528813870399686),(1306,576525631207882811),(1308,106115422879904),(1309,132504104689824),(1312,1116994970424639603),(1313,132506923630768),(1314,136903694680181),(1315,8389279773),(1317,999913480378474635),(1318,66498742345056558871937164),(1320,8191327228718113062986),(1321,1237018),(1322,67103352477491706500145166),(1323,1085497266461343889),(1325,1089993170111594694),(1326,123615579938415747535069194),(1327,1117019164310954048),(1329,9187564032779678744770),(1330,132506990485680),(1331,72846377854976078946623658),(1332,9224241334398605303962),(1333,1040453574210011271),(1334,75566792792319196128297106),(1335,7584055313),(1338,1058449279075877039),(1339,1062978719844131005),(1340,129205569806490),(1341,1085470326278897803),(1342,1237006),(1344,495454788252196878),(1346,1126006572424061103),(1347,9224493565668645888175),(1348,1089956881395236911),(1349,137454725906634),(1351,129207784399023),(1352,1044962122311057582),(1353,133055068422323),(1354,1040445325121503367),(1356,127007485771918),(1357,102816619479187),(1358,1085484072456175761),(1359,136903761952962),(1360,14563278913),(1361,837749804301860886),(1362,7158178974346951868550),(1363,1121502421899804825),(1364,4464643554371321651225),(1365,9187568552323835470040),(1366,1121529364297220297),(1367,1121523865061171353),(1368,136901480038553),(1369,9224462011331243327658),(1370,1040432681274704047),(1371,67103057766500569101770919),(1373,9224471048769685110966),(1374,127558852821199),(1375,576527830432440367),(1377,1171515),(1378,316950433490425819909700681754),(1379,132506923434129),(1381,70376462573671),(1382,8375353294700285845542),(1384,9261265442876794044442),(1385,136355549880537),(1386,96768768655386),(1388,869297544232149049),(1389,12214575158),(1390,1049465170840576134),(1391,1117006520397512823),(1392,517946396499173401),(1393,433321935228714908870477570074),(1395,1058470170803527855),(1397,8389599257),(1398,1094503917571096746),(1399,579423041480217957366827696266),(1400,113809520967815),(1401,6457126115808912089148),(1402,5301985306),(1404,68727597441077),(1405,117269494144196338226946082),(1407,576496490391183385),(1408,122105197422654854925770786),(1409,102816686727315),(1410,1677836295),(1411,119309226336310),(1412,1089999768120082543),(1413,927841586246377526),(1414,1126033512673779925),(1415,475425800392079190192571941004),(1416,1085463728873414798),(1417,132506923581627),(1419,102266795638806),(1420,72846377854976078946623630),(1421,132502896590990),(1422,8191286724913870004363),(1423,8486322025257252274310),(1424,896312544523829383),(1425,11745411214),(1426,1085463728604979342),(1427,70730351734181270345859210),(1428,16779141315),(1429,12953297041),(1430,8929156454871265493015),(1431,8117414157133615882380),(1432,98416760938639),(1433,1126003273486385299),(1435,990879889489084564),(1436,96218744406158),(1437,237582),(1438,114363102011527),(1439,752161614132011022),(1440,106115221397657),(1441,999917877820973194),(1442,130303940485262),(1443,752164363649351735),(1444,1116994974384054330),(1445,128658296504431),(1446,873796744135131270),(1448,8486502188486216564870),(1449,1121530461325639864),(1450,1040432681274695830),(1451,752166012648308758),(1452,1035930730914758803),(1453,8523413684433464967302),(1454,117111881121927),(1455,1597569),(1456,127008761307302),(1457,8523413689381267292294),(1458,9187523502581048852632),(1459,1237051),(1460,12483526670),(1461,136905439699145),(1462,72543740526655808182812814),(1463,132504104689848),(1464,35667554925223303713710118),(1465,127558852665510),(1466,1035883993750790191),(1467,837749804301860987),(1469,102264716001327),(1470,127008760782983),(1471,752161614064861198),(1473,43985767284783),(1476,1121528813870399654),(1478,11677589519),(1480,16107044952),(1481,113259361722383),(1482,7584022607),(1483,5301985302),(1484,43434400669721),(1488,15705071739),(1489,954876933476327559),(1490,136355146326136),(1491,1427417854162500322854617336213607913999630402),(1493,869298093652418713),(1494,69823805010981830958432430),(1495,1080990366620901488),(1496,129204428070927),(1497,6936818044912077586578),(1499,9224245838549129494703),(1500,9039999095636601012422),(1503,70374918840337),(1504,68726658031642),(1505,1126002722925133966),(1507,1278045),(1508,1117021360918298703),(1509,69520134529876093897367686),(1511,102265051127866),(1512,4787230567801684267853193982386351),(1513,73450730043775005798588550),(1514,100617260753031),(1515,8670987641421523443850),(1516,68727664689178),(1517,132505111470256),(1519,6936818044912077586583),(1520,8389533713),(1522,8375371309099063795754),(1523,1126033510593151158),(1525,1040445325188653191),(1526,1040455770549117063),(1530,1062978720112394410),(1534,15906234534),(1536,1121528814205984944),(1538,67078129041473),(1539,4362567736),(1540,35737819283481),(1542,864793391291850816),(1543,131957033476281),(1545,111612913737874),(1546,1117024664419237999),(1547,2031745),(1549,136355549880529),(1550,1053968769125048378),(1551,8929174493463661822102),(1553,134704335896755),(1554,5503410205),(1555,128651182596171),(1557,9664438288),(1559,96768768655499),(1560,4722929499901061374059),(1562,1089973376754573478),(1563,1099011915513610422),(1565,4612194984015327404091),(1566,1080977172481056822),(1570,927841582420713487),(1572,79172421263441),(1573,35738087718941),(1574,132506923163790),(1575,7584055375),(1576,68727597850734),(1579,73146875099735434166681735),(1582,128106460790951),(1583,113259362353233),(1584,130303940485286),(1585,75264635363083714307678358),(1586,114912791191690),(1587,133603012305043),(1588,9150675058122189389934),(1589,1117021362663121002),(1590,74962293209700666021634215),(1591,101167351849095),(1593,131957100494959),(1595,11677589563),(1597,1121530463808970936),(1599,129204428857510),(1600,1085473625619234991),(1604,56826413423919739052351627),(1608,563016481592803357),(1609,1094478076094857386),(1612,9150666051479267631279),(1613,106115422945455),(1614,16443654355),(1615,8929151952371149840465),(1616,1085481871218172070),(1622,123615100178949695544115210),(1623,1126002722589614234),(1625,1094478076094898346),(1626,869298093987963025),(1640,1040432681274720431),(1641,1040445325389774995),(1642,136905439903928),(1647,128658296397871),(1648,9187564043226314096814),(1649,481918149437243418),(1650,58830046748731),(1651,4243215040154167599151),(1653,15704481907),(1654,869298093987930257),(1656,8633913996085943459883),(1661,927827290380312637),(1664,3959808017),(1665,3154329617),(1666,481920898216353809),(1670,576496490458308633),(1671,106662896787594),(1674,3154296849),(1680,106115489833105),(1681,130307631538351),(1684,123617277192009961460531234),(1685,837770698042949747),(1686,576527830432489579),(1687,15571148995),(1688,13623853115),(1690,999913480378695695),(1692,932341891634380939),(1693,13624123418),(1694,106114617417881),(1695,131953878499342),(1696,1121528813869990059),(1699,563016478237351991),(1700,14351864157160289263626),(1703,35738154885145),(1704,4362534960),(1706,1089997567486255182),(1708,62126769504304),(1710,1966209),(1711,563012080190840879),(1713,1117005967486820430),(1714,14942159963120948363279),(1716,68727597850684),(1717,16241868923),(1719,576525630872313915),(1720,1089999766509469807),(1721,16643981405),(1726,122608097312922),(1728,130307094700186),(1731,1777789),(1732,8855473078960982540406),(1740,136905372786877),(1743,1121528812595069073),(1744,1982587),(1745,927847080649941014),(1747,932341341542989959),(1749,136351925075995),(1751,9187527987483609186358),(1753,126457662529583),(1757,102816082436238),(1759,16242262139),(1760,8855491099955487432747),(1761,927802550496223279),(1764,495454788185014286),(1766,1116994972370542650),(1767,131955220668463),(1771,1053968764628787306),(1776,128651451351150),(1777,453131393819546643773136429070),(1779,7181295633),(1780,70376932089882),(1781,136351656673399),(1783,1058470172212813978),(1785,122608029384762),(1787,12483518599),(1788,1094506666081501295),(1789,1080925487582634032),(1790,136349643407449),(1791,102266795638811),(1793,936828445408493674),(1798,12885663808),(1799,1080992559604031547),(1801,113262180294678),(1802,1269782),(1803,132504104444057),(1806,1085481873164558512),(1807,8389533775),(1810,3959873561),(1811,8892384612848294699153),(1814,105565599522880),(1821,1053944575707963435),(1822,74961887160654662267519095),(1823,7600923318221502111792),(1824,1053955575388168256),(1825,9150679559528766914738),(1826,1053968769527701568),(1830,8634112134683976319087),(1832,563016481861279803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577354 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33e42b8925019d 0x47408b8a29166d 0x16b42ad844501fe 0xc844408461101e) (w 0x14fc0678003003e 0xbd410784bb097e 0x2d409181df03da 0x125416f848b093a)) (q (w 0xc0278023003e 0x48e49d8d3e819f 0x274091807b0275 0x85c116865d06d2) (w 0xc06780ad091a 0x8c00f848b0bd6 0x1ec09140cf809e 0x2d409d850106d2))) (q (q (w 0x27411781dd03d2 0x2da451481268247 0x7bc10880750342 0x2b406c81ed03c6) (w 0xc842f5812301b3 0x1fac33a41238312 0x49424f806a824b 0x27409180351726)) (q (w 0x8c00f82df0916 0x53a035c04f019e 0x33c011848b1726 0x27406c8034813b) (w 0x122c0c4806b042e 0x8c00f832105be 0x262035c0cf009e 0x344222844b172a)))) (q (q (q (w 0x26669f84030916 0x11142258b95016d 0x2640b6813d01ae 0x2cbc05385451a7e) (w 0x7b4067888116d2 0x2ff425f84bb03de 0x78c10881870806 0x2b424e84830046)) (q (w 0x1ac00f822d0916 0x4c0538b2e8133 0x299c58c8c2f03be 0x14fc2a1806d0976) (w 0x1274241832116d2 0x309c49c409d845a 0x1fac39440b78ee6 0x34fc05b8479189e))) (q (q (w 0xb7c4408099013a 0x1ac11680ad0046 0x343204cc48b003e 0x1ca439e86b105c2) (w 0x353a04ec9250e26 0x389435540d185c2 0x48e70f809c81b3 0x4963b986f30f21)) (q (w 0x48c39884a90f15 0x6ec4988125013a 0x1d410982110976 0x33c02784950132) (w 0x8b4056849d0046 0x1ae00f848b00d6 0x27404cc085029d 0x2b404c8772815b))))) (q (q (q (q (w 0x8c245806b006a 0x1a7a035c04f019e 0x21403d8035045a 0x317c1e58e028133) (w 0x27cc04c83ad078a 0x25bc09d4099842e 0x2640bc8035045a 0x17ac10b865d06d2)) (q (w 0x2ec43f5409989c6 0x122c24e82df0132 0x2662f5848b026e 0xf343988ac70d11) (w 0x11e42488c4f078a 0x249404c87290e6e 0x274204cc48b093a 0x17ac0a940ad84e2))) (q (q (w 0x2d456a40cf85c2 0x5e401a8149034e 0x11645024123819e 0x122c09141259b3e) (w 0x1cc409286888247 0x1cbc39a8e1f1bce 0xc8424581230e52 0x2dc3cb4123893e)) (q (w 0x2d41098c0100ea 0x1e7401a8d23034e 0xb7c24581230ce2 0x2d455a40b7893e) (w 0xb843ac859a8247 0x496338817904e2 0x49e2c98dcd0d95 0x48c01a8671024a)))) (q (q (q (w 0x127c05b8593056a 0xc4204cc0990916 0x77c1a284450256 0x30bc107801303c2) (w 0x94c03a8355016a 0x20b45aa8b230ace 0x2204245849f034e 0x2d608280030642)) (q (w 0x2ac4155855d18c5 0x1d2205bc1050006 0x2dc3ce8735019e 0xc05a849d091a) (w 0x13c04c85eb0916 0x48e00f806b0046 0x2b2092ca5f0159 0xb7c09280cf0ac2))) (q (q (w 0x2d424e848d016e 0x2642f5848b0006 0x7c0358023009e 0x1e242c380ac816f) (w 0x26405a82df016e 0x7c011804f00d6 0x2f840d6401f8246 0x1c82011c025175e)) (q (w 0x11e43b9404f82c2 0x266042876c80d7 0x217436382e90e6d 0x2d60a88168815b) (w 0x1e1a05bc01f13e1 0x2732067c7710a4a 0x196c10a41238b9e 0x5ec037816a824b)))))) (q (q (q (q (q (w 0x2d340eb812480df 0x2d5466881a701fa 0x4de03a88cc8257 0x4ee3a285190e81) (w 0x1e5c0a1c5190f11 0xb84123879a829f 0x1d720a8c2bd057e 0x2aba0b0c7270b8a)) (q (w 0x1e94515416388ca 0xf2c39e4169883e 0xf2c39841878e8a 0x124c1e4847e835f) (w 0x21c447e41cd891e 0x15ba0e8c3371196 0x1c0c1298c670b52 0x12742b88e430bd6))) (q (q (w 0x1c0c12984030592 0x5a455541d9803e 0x1494358416989a6 0x1cc428b872e83c3) (w 0x7be29086d283d7 0x7c616a8b3105a1 0x7ee0a081490d8d 0x18e20f7c1ef0d99)) (q (w 0x222a12ac075010a 0x18c441083c100ae 0x268c00f8bd280af 0x9b62a48aac84bf) (w 0x173c13ac01f0bd9 0x30041cc893c8573 0xff422d84428583 0x21402742c3803e)))) (q (q (q (w 0x9bc2f4404f8ee6 0x17cc2ea426f837a 0xb5e0de87d4858f 0x27b2062c3510189) (w 0xb7e3de845b06e6 0x22fa174c5a3067e 0x7c6d042f5803e 0xc0e1bc8b1c85ff)) (q (w 0x6e2183cc6d0425 0x1e22188c21d00f2 0x134c37f43259abe 0x29ac14586c2866b) (w 0x6ac003848b0766 0x315a145c3350df2 0x9c45b43358012 0x3ac0b381c08677))) (q (q (w 0xd442889531bee 0x1d40498189072a 0x2a7c230845d0942 0x2d745788b3d131e) (w 0x122c309810910f2 0x3ae052800b0012 0xf740058a9f0c25 0x112c30940eb81d6)) (q (w 0x1f0c05289250926 0xc220e0c28b01d6 0x28ba144c28909ba 0x29407588ed124a) (w 0x42443c845d0512 0xa2c46181230c26 0x7060e081f301d6 0x70424589fd1b11))))) (q (q (q (q (w 0x3ac0f980a5124a 0x42457841c18516 0x7060e0808d0513 0x221c01980b10781) (w 0x122c30981090682 0x3ac04981a50426 0xcc0e080348067 0x2e8c3f2868a8067)) (q (w 0x184c0848b5d0896 0x249400580330e8a 0x25f2019c0eb014a 0xae46d040b18916) (w 0x102c1fd40eb84e2 0x37a41b8847108de 0x17cc3c841c18bfa 0x1c0488bca8517))) (q (q (w 0x2ce35680b28613 0xd2e0d281c706c1 0xdd40328a4b00bd 0x21ba02fc08912ba) (w 0x1964f984910a66 0x176a1a8c5510885 0x22b21aac5f30a5e 0x32413387150e1e)) (q (w 0x5cc111825d031a 0x27cc17e82bd0576 0x9762fa82e10b92 0x99e4c586f7153d) (w 0xcc41a98bb90cd5 0x28144d7801f128a 0x134c4c582c1153e 0x33842aa85ec86a7)))) (q (q (q (w 0x1d0a1acc9af045e 0x27404286330fde 0xadc13285e7009e 0x85c24f8239006a) (w 0xd4c1ac826708c2 0x9942c68037003e 0x8bc13284d31522 0x13e2c6803706a6)) (q (w 0x2af45b0853b156d 0x25646f5409d867e 0x9942c4878f06da 0x163401b801f117e) (w 0x13c3b8804f0292 0xb4578404f8b12 0x2d845b187c904cf 0x2b0c5b38a9886b3))) (q (q (w 0xd9644f833086bf 0xf02027c35f009d 0x8342d843679586 0xd41378740841b) (w 0x179c2ef822f0472 0x85c027858f0bc6 0x16c44f1856e84df 0xdf6680803486ef)) (q (w 0x17c1df81ad0122 0xdc00f83dd06ea 0x6b602782650b1a 0xff42be820d0885) (w 0xde447e8331041b 0xe5654f801f0b9a 0xff42be83770885 0xe541bbc49d14c6))))))) (q (q (q (q (q (q (w 0xdc00f81ad153e 0x163c3a882b70b1a 0x6b6132804f0fda 0xdde54f801f06ed) (w 0x192a106c01f0419 0x232c198863113f6 0x2a7c1bb85cd041a 0xdcc3e243778ea2)) (q (w 0x28421cac3dd0b9a 0x1e241ee875104de 0xddc1ca8a1f065e 0xadc3f681ad0b1e) (w 0x13c132858d006e 0xda42e687c4835b 0x11e46728929143e 0x9942c680370f12))) (q (q (w 0x163c02781ad0ed2 0x11641fe8994835b 0x1e22137c01f065a 0x6b41e285df136e) (w 0x2682027c04f0b1e 0x163c3c481ad88f2 0xfd45b3844286ef 0x163401b801f06ee)) (q (w 0xddc2258b9486ef 0x9940278baf0ed2 0xde400943778b1e 0xd7424e86730c62) (w 0x244455d85ad13f6 0xadc2c68037003e 0x1d4413287ed009e 0x11e44b283770b1e)))) (q (q (q (w 0xe7e2c787890bbe 0x1e242ef844b0911 0xd7450043b38b1e 0x24442d6832b066e) (w 0x7c1cf85cd0766 0x1fb4027858d006e 0x30c21aec37704ca 0x13c5d785e30bbe)) (q (w 0xd742b9878904ca 0x9942e68a1f0b1e 0xda1aec58d006e 0x9d61ae858d04ea) (w 0x205c3308d5f1031 0xd9619f836486bb 0xdde00f89cb07fa 0x6340c886f30dcd))) (q (q (w 0x28cc1db83ec8323 0x2a1c2e784a51322 0xe7e0e388311636 0x129426083b70135) (w 0xacc0be81f10b9e 0x2c6c41880a7073e 0x71c51d8c9b05da 0x29429f85450732)) (q (w 0x25c0d08c888137 0xbb41078b1b0052 0x168a0f8c0a5038e 0x326c418811d025e) (w 0x7c451c80a5038e 0x2d8419f8874823b 0xbbc159884483e3 0x47608e80a50306))))) (q (q (q (q (w 0x134c1ccc1c71061 0x47604d80a5023a 0x71c15984d31061 0x28ec08e8181014a) (w 0x26da04dcc810136 0x150c1e2811d8be6 0x294269883103c6 0x83c0d38786873f)) (q (w 0x69459143b38a3e 0xed61fa80ae834b 0x21401a81a516a2 0x1e3c2e4801f0ee2) (w 0x2bfc12643b980ea 0x1430b863501f6 0x9943af86ed0192 0x10c0528749124a))) (q (q (w 0x15242e4866f0576 0x69446342bb8032 0x3bc1dc81d90576 0xadc0ba817300ea) (w 0x2494634878f0b92 0x172405287870a3e 0xb843ce41a58f1e 0x5240d280a50e92)) (q (w 0x5dc4698b2c834b 0x88403c80a50e3a 0x1aec0be86248443 0x29438e8b9701ea) (w 0x1c14110876f00f2 0x2400680950d36 0x1aec0be8a888577 0x29438e862301ea)))) (q (q (q (w 0x238456c81828773 0xa444334183821a 0x235c3c243d38472 0xc1e982791232) (w 0x8e41dc81830d76 0x1c7401b82bb0f26 0x3404a8241014a 0x1e4a0c1c7050012)) (q (w 0x2a02110c2211476 0x29e43c9878d193e 0x8843b785291476 0x1a6c04a80790306) (w 0x37400680090e0a 0x36fc44485f68307 0xab451d8a790f32 0x6040b88181006e))) (q (q (w 0xdc48681708443 0x29438e86bb01ea 0x294458871c82e3 0x8840b8817f0dae) (w 0x96412080dd0306 0x60401e40dd814a 0xf4681869a807b 0x2eac167403d8e0a)) (q (w 0x50436b417185de 0x37401e813d02e2 0x1e4c01b82a4807b 0x3763c9884f0e0a) (w 0x228436b82ef1969 0x1aec11e80a50e3a 0x1c7403c880282e3 0x5c434d86bb014a)))))) (q (q (q (q (q (w 0xf6382803d01ba 0x1b5a06ec0370221 0x22641798371137a 0x446375830f05b6) (w 0x8f416b81c10f25 0x195c052871d042e 0x4443ad86eb000a 0x1aec48c81810f0a)) (q (w 0x1d400c807d01ee 0x1fac0b98e251bd2 0x5243b780a50e3a 0x1ccc2d08da10e0a) (w 0x340434d4111807a 0xf439987050222 0x1c146d085a101ba 0x37649280e4807b))) (q (q (w 0x1c12088c03d0fe5 0x46e01e89250236 0x1c140b8c52901b9 0xb9c2684183807a) (w 0x1e6c2828d29058e 0x113c10b821914ae 0x25fc2478c0905fa 0x1543c9877b0dd6)) (q (w 0x1d1c01b8705052a 0x60c3b7803d124a 0x60e6d086bb1282 0x96a088c9410221) (w 0x26640d887fd050e 0x22400941c18186 0x1b5c0368b590172 0x201c44b82170e66)))) (q (q (q (w 0x1d1c492875d0602 0x7041488a13007a 0x1e4c1f2879b0082 0x1e645b586130236) (w 0x1aec088844b08aa 0x2e60c1871d1b42 0x193206ec03d01b9 0x123c24984750792)) (q (w 0x1dba088c91711d6 0x368438280b902e2 0x3ac08d40b9807a 0xa8c50987988237) (w 0x149c3c2803d0e8e 0x24941e287ab0e0a 0x1a6c01e87470d76 0x1c1408d87930172))) (q (q (w 0x2e601e892504c2 0x2e406ec0eb01b9 0x5c64be87328173 0x5140b980cb08e1) (w 0x4a60bd81288307 0x225432780ff05d1 0x14a43b782a107ca 0x148c3c685270f0a)) (q (w 0x1d7405c80030e0a 0x37606e811b0f26 0x1bac3c685230621 0x2494382877b0eb6) (w 0x37434d803d0e8e 0x14a4410876e8237 0x1a6c18885270f0a 0x1dec492874701ba))))) (q (q (q (q (w 0xf438286eb0eb6 0xcfc3de80568383 0xc3ae81c106e6 0x149c3c2811b0172) (w 0x1a6c18885290ede 0xf4492874701ba 0x1c14375875b0ef6 0xf601e89250a22)) (q (w 0x2e66d085a101c9 0x3447c857b14d9 0x38542e8803d03a6 0x2743c940dd81de) (w 0xf4584851710b6 0x2442f4878d094a 0x74c2d080371a72 0x280c06e8dbf007a))) (q (q (w 0x3746df85a1006e 0x24dc07f86ba81bb 0x1d1c23c8a150f32 0xb3c16d82ed0f36) (w 0x1e4c3278b4d01ae 0x35c45848517152a 0x168401e875d01ca 0x26a072c78d1b7e)) (q (w 0x7c4584409b8466 0xf407284a51ae2 0x168401b85e901ba 0x9c3e940379b7e) (w 0x35c47c40e5805a 0xdc072864f169a 0xde01e875d01ba 0xf206ec5d11565)))) (q (q (q (w 0x1b5c09f82e51172 0x46e399879b1ad6 0xf44f9822b0e8d 0x1ccc3cd811b042e) (w 0x46e39986d70a96 0x5ca0e0c3630e8d 0x1aea110c4e91232 0x1c7401e8d3d1372)) (q (w 0x70415b811b014a 0x338a08dc79b0b7e 0xbc439941c185c2 0x9860a081490dae) (w 0x79416a81490e65 0xa9609e85eb03ba 0x5241308bb70e65 0x17ac01e875d054a))) (q (q (w 0x17944a0839c84c3 0x2e4245876f04c2 0xf0c02e86b284c3 0xaee4df88ea854b) (w 0x15141098c5d0781 0x46e0a4811a85af 0x6ec13080370e66 0x129413081f0806f)) (q (w 0xf405c8d711612 0x7c40488a9883e3 0x2c246b8803d006e 0x142c46540378172) (w 0x1aec37882610eba 0x84403a871d1006 0x69c5f58d390c9e 0x1e4c584803d041e)))))))) (q (q (q (q (q (q (q (w 0x2e46b8878d0a2e 0x6ec08d4037806e 0x1ccc561803d0422 0xde01b826112fa) (w 0x1d1c2f685d1064d 0x85c130803d0466 0x8843b7411b806e 0x1e4c28c87850a36)) (q (w 0x5c208dc0b90236 0x46e08d82610292 0x5c654c820916c1 0x1e4c19f89210139) (w 0x1e346b88b090a2e 0x2e401b811b094a 0xd8201bc261007a 0x69c474403d834e))) (q (q (w 0x8b41b483ce8173 0x83c3e980750cba 0x1cec092873d0a36 0xf43a281a7049e) (w 0x2e405281d50ba2 0x1c8a01ec1d50ba2 0x1d4077803d0266 0x2e6052882d10b6)) (q (w 0x1cec05c81d70821 0x252205cc0a5034e 0x69c052820f17da 0x7740f488468237) (w 0x49605c849f0236 0x340708957012d 0x30d412d89e30012 0x2e40d3885b045a)))) (q (q (q (w 0x31fc0ee803d024a 0xf605286f5034e 0x28c449083b70a85 0x39042f440b9834e) (w 0x12946df89250172 0x2e605286f5007a 0xf43a18dc90e79 0x29437a89210666)) (q (w 0x164c696880c824b 0x12bc49282650172 0xf42528dbf0e86 0x2d8409240b9814a) (w 0x81c63080b90bce 0xf425281a700ea 0x69c59180a50dea 0xad205cc0a50dea))) (q (q (w 0x3f6052801301fa 0x1a2c3fc8b610e79 0x1d4117822d0e8a 0xccc05c885b041e) (w 0x1bd40d384a51242 0x20b205cc0a5007a 0x24440c8253020e 0x2e405286f50126)) (q (w 0x25c1178c2e824b 0x2dc08d4133804e 0x494099882d045e 0x29437a81a70172) (w 0x46e1178ab4816f 0x1d0c34588050e89 0x1cf405b803d1c82 0x216a05bc0a5024a))))) (q (q (q (q (w 0x69c05b81259672 0x49205bc0a50dea 0x1bd40d380b700ea 0x8b437a40b7814a) (w 0x1042092c0b7014a 0x30bc241881904a6 0x69c05c80b7024a 0x2de052873b0dea)) (q (w 0x29408481071031 0x15d42f7859c824b 0x7c617088988267 0x15a0e8c32d03a1) (w 0x29544b84057867e 0x11dc419420780f6 0x78435a420988ea 0x8862f986be83c3))) (q (q (w 0xda12dc8bf006d 0x1ec389415382a6 0x1ec3b842618d0e 0xc7457342b58d3a) (w 0x17cc71d42e98642 0x92412288ae85fb 0x9ec13c8199033a 0x28c17e41998bbe)) (q (w 0x90464980368147 0x173c01b41998332 0x9162f98788833b 0x1dfa124c5f30ec5) (w 0x254c01b427b8be6 0xbf45b789248603 0x66413c43219aba 0x177c1908291060a)))) (q (q (q (w 0x92413d89250516 0x28e05181bb05fa 0x1c820ccc5f30d3d 0x92649280a50be6) (w 0x249435f82ad16dd 0x28c07a85f3182e 0x28e17e8d5d0492 0x249213dc2ed1249)) (q (w 0x2f9217ecd5d0472 0x177c47043058a0a 0x305c15682210492 0x904492830b0522) (w 0x308c22142fd85fa 0x8f40f68a568643 0x21403c86a30332 0xcb617e8327924a))) (q (q (w 0x25440cf8d990489 0x1cda1b1c249182e 0x9ec17e43718be6 0x9ec1b1837084f7) (w 0x357414582fd065a 0xb3c0f18a5684f7 0x1a8c03c813d0332 0x3d45cc817702e6)) (q (w 0xab4673822106e2 0x92413d830b0522 0xbf64928c17006e 0x6640bf85f30db5) (w 0x5dc0b98079027e 0xc2c156822101ea 0x92460b8925061e 0x4f44dc417f86e2)))))) (q (q (q (q (q (w 0x173c15682d30442 0x249417e817f0616 0x5fe1248c1704f6 0x28c0bf82170fa9) (w 0xc1429f417f8492 0x17742698ce10472 0x66649280a50bc2 0x67c0bf83270405)) (q (w 0x305c1248199048a 0x28c0f985e10516 0x8f452b40a39aba 0x2fd4487899482ff) (w 0xc2c25181df14ee 0xcc42d3857d0836 0x299460085430a7e 0x28c54f82390a1e))) (q (q (w 0x290a0ccc92516be 0xc2a11ec9250472 0x169c1c785cd111e 0x8e411e87c10b02) (w 0x28c0cc832f124a 0xbd401b419996be 0x6645af8b5284f7 0xc2c0ef8bf5071e)) (q (w 0x28c28785431802 0x2b32145c9250472 0xda169c5e10bbe 0x2c4c61b837111ba) (w 0x67c145829105a6 0x8f460084c9048a 0x9240cc82390a1e 0x35740518925014a)))) (q (q (q (w 0x29441840a3982e 0x249405180350466 0x58c40182208333 0x305c0cc84d30582) (w 0xd4119821100ea 0x2d7c12489250146 0x26e411041639aba 0x58c0ef8845055a)) (q (w 0x92449280a3006a 0xdc40a48c171aba 0x58c0518035038e 0x19bc02d8b1c8147) (w 0x58e484848b067e 0xd0404981d50549 0x99c6d341998916 0x17a20ccc0930332))) (q (q (w 0x6646fb42218146 0x2b2c4be878e8333 0x122c4a980370146 0x8f600481630f0e) (w 0x1e3a0b1ca9502c5 0xdc2518acb15ce 0x28c3c3805b12a6 0x9140cc866e848b)) (q (w 0xb6c579416382c6 0xa7405182ed0e92 0x1e3c62687948333 0x216c3c3851f0a32) (w 0x91605180eb0bd2 0x19bc11e824f059d 0x66412280910126 0xa745ab8214848b))))) (q (q (q (q (w 0xb3c12082450e3e 0x249c6d341998332 0x38540cc42458126 0x16dc2e888528333) (w 0x28c4e242498146 0x142c46586f084cf 0x3bc07a86bd02e2 0x99c28b87950332)) (q (w 0x1d841628cd10e3e 0x1744252878f0bd6 0x9243c3823d0242 0xb3c5a68cd282e3) (w 0x1d84124878702e2 0x5c611e800d0012 0x8ac0ccc9571061 0x93c5a680e10562))) (q (q (w 0x92600680090ec2 0xac40f283b304cd 0x5c412482cf05da 0x5c62e8878f047a) (w 0x2d3407081e50331 0x5c459982d9049e 0x1d84004800d047a 0x34e404980128013)) (q (w 0x1d8416a81e511ca 0x122c0b141718012 0x5c60b8800902c7 0x1e1a0ccc2450cdd) (w 0x306a122c0a31596 0xcfc26083c10a76 0x6640488d39048a 0x174401b878f094a)))) (q (q (q (w 0x240b885eb0b9e 0x246c42d89a28013 0xdec2e78bc282e3 0x666004809102e2) (w 0xdec54a81210cdd 0x9160cc80090fda 0x24c0d38a9b0cdd 0x91448d81711346)) (q (w 0x58a004c0090332 0x2f22004c009047a 0x1dc442d837b15da 0x16c0a680530012) (w 0xb6c45e832282c7 0x268c0528cb30e92 0x58e05181630fda 0x2f54337810704bd))) (q (q (w 0x41e3f689a304a2 0xa441b08d590f29 0x85c54d866f18de 0x216c0d380b7041e) (w 0x240b1810703e6 0x58c15c837a82c7 0x159c013844882c7 0x6a42768345042a)) (q (w 0x48400f82d90cde 0x41c0b1837b0b9e 0x79450b41218012 0x2a6c33784ed094a) (w 0x48448d81a7041e 0x4860b18009020e 0x12940f285d1106d 0x69c3b08b551462))))))) (q (q (q (q (q (q (w 0x69c0038a7b14fa 0x5c40d3820f00ea 0x5c609081631236 0xb5417886111435) (w 0x1dc40b8837b0b9e 0x48609081630012 0x58c0908e3d0fd9 0x1d240ae87948243)) (q (w 0x21c115822f0d3a 0xb5416d8215041e 0x1c48d81b30b9e 0x58e5d2822082bb) (w 0x83c01488db1749 0xb6c0908221117a 0x1d2405185cf05aa 0x1fc42e782d505da))) (q (q (w 0x1d842e782d902ba 0x17a20aec009019e 0x4840ff41718242 0x28c0ae8009019e) (w 0x28c2de8170819f 0x319425d854682bb 0x1e5444788010596 0x83c0ae851b0722)) (q (w 0x1dc416a81e503da 0x754067879d0012 0x4f427440cf8ba2 0x21c337415d819e) (w 0x2404276408b8116 0x6ec0e98013020e 0x5743c787610242 0x58c04f81a10ee2)))) (q (q (q (w 0xdea04fc15d0722 0x24040ad41079536 0x6ec10581070b9e 0x5743c787710242) (w 0x17a404f869d0116 0x28c0ae8ba50722 0x82c09181068117 0x244049866f0012)) (q (w 0x48c045409f8116 0x2d844d48786820f 0x1fa4004820b0f1e 0x41c252809f0116) (w 0x1d02045c0a302ba 0x2b1204fc179016e 0x7d439441078146 0x56e57a81218ee6))) (q (q (w 0x37820aec231154d 0x1fac38541638146 0x666123892c82e3 0x28720e9c22f18fd) (w 0x28c51a41ff8146 0x916042874e847b 0xda124c2f9128d 0x15bc01b424f8ada)) (q (w 0x97e2e6803684a3 0x1602133c49f006d 0x1524252428b8a92 0xae62b180368563) (w 0x124a12cc54904b1 0x28c24742d38146 0xbd6051859c85b3 0xda17ec3fd006d))))) (q (q (q (q (w 0x100c01b43058802 0xc9e2b280368647 0x176a196c557006d 0x28c24843638146) (w 0xe3e2a485d286e3 0xda1d9c5490afd 0x94c01b43b98afa 0xf3e2a4884084a7)) (q (w 0x128a1e9c5490cf9 0x152448543ed8a92 0xfe62a48a5a87df 0x2642131c0a304c5) (w 0x1c0c01b43fd8a92 0x1006586803687ff 0x2bfa201c54916d5 0x28c6b7440b8146))) (q (q (w 0x103e0518984881b 0x37a220ac0a3174d 0x37e401b441f8146 0x34e05180d28847) (w 0x1942213c969006d 0x15244d1442d8146 0xfa62a483e8886b 0x1f5a21cc5491aa9)) (q (w 0x15246b5443b8a92 0x113e2a487f4887f 0x1c1a22bcc67006d 0x152460f44638a92) (w 0x11fe2a486c288cb 0x2052071c0a301c5 0x15241bd44898146 0x123e0518bbe86f7)))) (q (q (q (w 0xda010c021006d 0x152417c449197ce 0x124e2a4864885f3 0x6e224dc0a3122d) (w 0x152455941b98146 0x12860518de2893f 0xfa251c5491939 0x15246d0403f8146)) (q (w 0x129e2a48cd4894b 0xda202c5490809 0x152442844b193aa 0x12162a484848967) (w 0xda164c2c9006d 0x48c01b44bb8cce 0x12fe0518abe8247 0xda0a8c54902a1))) (q (q (w 0x28c0e6401f803e 0x7660ec8036839b 0xc420b0c54902c1 0x15240b443118146) (w 0x156051805482d3 0x372032c0a300c9 0x28c30d40dd8a92 0x28e05181108983)) (q (w 0xda088c5490669 0x83401b433586ee 0xb0e1618036841b 0xda1bbc5491525) (w 0xe5401b435386a6 0xde1378036872b 0x92205cc5490171 0x10d400f42498a92)))))) (q (q (q (q (q (w 0x130e3ef873084df 0x2ac408284610641 0xc862f582ab105e 0xb62262c58b0441) (w 0x1b2c35f44cf978e 0x135e1e2837089a3 0x136e39485210e5d 0x3502270c4a50441)) (q (w 0x42a102cb89040a 0x148c01a44e588c2 0x1c6428b871a89cf 0x13d61bd802089d7) (w 0x30c14888070e41 0x13fe0278b4889fb 0x7ba280cbcf06e1 0x337c11041ef88f6))) (q (q (w 0x14260e48d388a07 0xb4a288c51d03fd 0x361c390452f878a 0x14de28d87308a67) (w 0x1c6a1d2c3a5130d 0x5e405b453b8a36 0x151e07784a082f3 0x1d2a2a4c5f10ee1)) (q (w 0x23dc3a5454b9126 0xdb41ab454d815a 0x67400f85ec86af 0x154628a80c08a9f) (w 0x203a088c1090221 0x25d424245558556 0x1f3c1de45579222 0x122c1e143bd8112)))) (q (q (q (w 0x156e077829d0ab3 0xc022aec81f0785 0x1a542938339098a 0xde4325455f81d6) (w 0x157a2b1c52719be 0x28322afc48b1a2a 0xcd22b2c0ef014a 0x1a7219ac4851266)) (q (w 0xb3c16d8405126e 0xa0c33f83390602 0x159419a82851a2a 0x157c445805d00b6) (w 0x4142ad83c1063e 0x3bc06d84310c26 0x62423544858916 0x3ac1fa847103f6))) (q (q (w 0x14442588e5014a 0x17402d8215050a 0x10c4309831f0026 0x414242803501b6) (w 0x3bc14e855b06d2 0x11ae2c58054853b 0x10c4309831f0025 0x11ac396447181b6)) (q (w 0x2444071446b8e62 0xf941f183350836 0x122c18f83c10f9e 0x22414184310c26) (w 0x156c238805b053a 0x13742d980e2866b 0x38c2ab83e881c7 0x106c21886130916))))) (q (q (q (q (w 0xf941f182fd0562 0x122c18f83c10f9e 0xde414e8089066a 0x5da071c55b00b6) (w 0x38c009429d9a6a 0x36c18f84310c26 0x1860bd806081c7 0x1c8a071c43d01c5)) (q (w 0xcea056c54d015a 0xcf219ac47909ae 0xcee1b8817308f2 0xf8e2f6823309f1) (w 0xf8c0c48b37107d 0x1c07780e502aa 0x39606d810b004e 0x39401a897d16f5))) (q (q (w 0x9c31883c31122 0x107406d80e30216 0x10f413d83f90832 0x59a013c48b0862) (w 0xc0c55140e582fa 0x122c0588339006a 0x36c07780270206 0xc7c6874027887a)) (q (w 0x5cc19a833c8163 0x2c4085897d01de 0xf8424580db01c6 0x9e21e848b004e) (w 0x27404882a51a71 0x2c6158848b16c6 0x6d404882a5163d 0x2c62458b430162)))) (q (q (q (w 0xb43088b630369 0xf0c02d8061107e 0x280405888910112 0x3bc5a1802d0216) (w 0x9c15880db01c6 0xfe420c841d065e 0xb62458431087a 0x18604882a50429)) (q (w 0x184058c5030069 0x2a4245843d0fd2 0x9c158802d16c2 0x125c46f406181c6) (w 0x40e33b864b1036 0x209a0aac48b1325 0x1841bf81550206 0xcbc06d87e907ea))) (q (q (w 0x122c218843d07f2 0xac40168b610152 0x1572030c0e3004e 0x10f41fc832f06fe) (w 0x36e013848b0862 0x18406d83090161 0xac40168b610152 0x48c01387e901c6)) (q (w 0x122c077829c804f 0xb41e2833a805b 0x9e21e80ef004e 0x2eca016c27502b1) (w 0x2c7a030c2ef1756 0x1c05289cb0392 0x1f32058c091004e 0x36e245843708b6))))))))) (q (q (q (q (q (q (q (q (w 0x1e0a058c0910162 0x38e25287170a22 0x2abc39885fb0e69 0x12d413e84c9048e) (w 0x2a40718b17033e 0x14c5b640e3814a 0x8dc0b2816f0472 0x24fc187811703ce)) (q (w 0x1274128410382fa 0x95c071812384be 0xbcc08140e3814a 0x294003810b0916) (w 0x109407480e48207 0xccc19b80e30662 0x122c05280610882 0x2cac19c40619396))) (q (q (w 0x3c077806114d2 0x174028837500b6 0x42c05880350ac6 0x1c01389cb0206) (w 0x3a4455405d814a 0x14402e81d10662 0x3c081805b06ea 0x1c245810b02fa)) (q (w 0xbbc19c405b814a 0x1a401a817d02ca 0x17402980da80bb 0x1ef422d8375077a) (w 0x2c402d84370232 0x1c085800f01de 0x5f448a405b814a 0x17605280070216)))) (q (q (q (w 0x42c02e81171681 0x8202ec0a5000e 0x24fc08b80b509c2 0x1740a682f302fa) (w 0x294003810b00b6 0xd4115821080c3 0x14c02c80611b9e 0x2d202cc05b00ba)) (q (w 0x5f408b82ad09ea 0x16c02e82f3029a 0x16405280070216 0x1c08582f3127e) (w 0x42c0be861f014a 0xb1a02cc0a5000e 0x176282805b88f2 0xb62030c23917b5))) (q (q (w 0x13c110406993a6 0x44c0628114809f 0x48c12740b18712 0x150c1c987bc816b) (w 0x168a02bc0571042 0x7a062c9cb004e 0x2a7c06240e38b1a 0x29d2081c6f701cb)) (q (w 0x8cc2cc411385e2 0xc5c18a89b0822f 0x48e2458bd08233 0x99c06284011759) (w 0x1f320aac48b04be 0x1d8a0b2c0930682 0x11e42cd41198232 0x466075811882cf))))) (q (q (q (q (w 0x7c386858b013d 0x51c0ba409f81c6 0x3c465640e380fe 0x51452e416f8232) (w 0x38c0b7817302ee 0x1b8439f86ab0146 0x1744158417d8232 0x864307419f833a)) (q (w 0x118c1f28094836b 0x74624588f51042 0x1cc20f3ca0f0441 0x1d1438d87951a8e) (w 0x8bc508424f8f2e 0xa76134822084eb 0x25620aec18102b9 0x126c47542ef874a))) (q (q (w 0x1e0a181c1190eea 0xeb45ca83c50a86 0xdb435a860d0606 0x2a943c08003002a) (w 0x36046be8def038e 0x17ac65781f903ba 0x4641f686e50ea2 0x540e38b8c802b)) (q (w 0x51439686d1195e 0x2a40a48141028e 0x5609e85eb0bce 0x26920fccb2711e9) (w 0x11841f44303867e 0x73c06e4309818a 0x7cc48940dd85e2 0xc5614a8ae0861f)))) (q (q (q (w 0x1e2a18bc59f0441 0x9ec4444335892e 0x2a641b9859e8673 0x9ec639433b877e) (w 0xe26068873086ff 0x1634398824704f1 0xe961c785ec8727 0x7c1ff844b1721)) (q (w 0x38c03b83da877b 0x8243238d490ca6 0x8821edc11908ea 0x1a6419d86a50e72) (w 0xf6c4af83d70eda 0x1de437482d3078a 0x5d403a838301de 0x3bc22180110f7a))) (q (q (w 0x3d435c801f0646 0x1c6c3ca846902e6 0x110a19dc2d9077a 0x112c3d980ff81fe) (w 0xcee191801f0676 0x26e435c846101fd 0x1c6c00f83230676 0x46400240ff877a)) (q (w 0xc8e08c860a800b 0x20ca19dc1190c19 0x46432643838232 0xf5e08c8602877b) (w 0x98a1f0c1190c0d 0x4640cd42638232 0xf8e08c866c8337 0x35221fcc1191ac9)))))) (q (q (q (q (q (w 0x46420a44018232 0x6e608c81b8882b 0x188220cc11911d5 0x46401f441d8232) (w 0x73608c81cc807f 0x28a188c1190621 0x46410440a38232 0xaee08c82ba8413)) (q (w 0x1982058c1190161 0x172c01f41198122 0xb6132802c807f 0x5e21ffc01f07fd) (w 0x3402c4179814a 0x109613284fe80b3 0xb22218c5d11785 0x147c26242c98916))) (q (q (w 0x10f62c58b70886f 0x2b4204ec48b0139 0x1484110445b8bd6 0x8961d1822488c7) (w 0x27641b884770831 0x314259895688e3 0x125e681869e890b 0x1e3a259c4350441)) (q (w 0x1c643a1872f1a8e 0x215c11044b58f22 0x13e6138822089eb 0x88227fc3d70705) (w 0x129426245058a52 0xec661383b08a23 0x1e2442483450df5 0x155e225852e8a9b)))) (q (q (q (w 0xc9c0f484430a7a 0x42414785ed0fee 0x153425780370bae 0x7c3b280330a56) (w 0xc9c221453d8062 0xbc14785ed0b56 0x7c08480310a7a 0xbc1da8448805f)) (q (w 0xcc3b981090f22 0x7c18082710e6e 0x47c2a1402f84f6 0x31340e5850f0b32) (w 0xbf43ff4031845e 0x169c21e8251088e 0x150c29f84c90b56 0x12745a587890f22))) (q (q (w 0xa414181970062 0x8bc107827f1636 0xbf44bb8a108053 0x144c54f8443065a) (w 0x1d9410780290506 0x1e74012801f0bda 0xa611787890b0e 0x14fc40b85ab07fd)) (q (w 0x8bc01481e30392 0x1e242c3879d005e 0x1a1458d4029804a 0xa422b80130392) (w 0x7c3b28301005e 0x1e242c3879d004a 0xbe28d87968053 0x3542018cb4b0441))))) (q (q (q (q (w 0x263435f4109842e 0x7262928220823f 0x141213fc8ef0441 0xe4330428f894a) (w 0x5ec09a813901ce 0x39e077827c8073 0x4d614a80f50725 0xe4a09cc2b10611)) (q (w 0x1140e1427d9232 0x170444e8730808b 0x1dc01c8698852b 0x3bc20084610086) (w 0x1824374817502e6 0x1de414882930076 0x1ae42e082650dd2 0xbdc26182dd026a))) (q (q (w 0x2c201cc731052a 0xb641698017028e 0x3d408a81731006 0x241c3a1401788aa) (w 0x1dc414c86b08163 0x21ac28d8660822b 0x160c2d2899c826b 0x17ac697825704a2)) (q (w 0xca418f86410922 0x5840ff42518026 0x23d43a742578026 0x131c10582570a42) (w 0x4c18e831b0c82 0x20f2149c1db0cee 0x17427d40e781ce 0x205c2ba80e70bd6)))) (q (q (q (w 0x23d409a898b0ec2 0x95c14981970416 0x16341238b5b098e 0xc7418d864104ca) (w 0x17600981611036 0x2a2c2f58b6710d1 0x174388892103b6 0x4c18e831b0c82)) (q (w 0x109c0ed405d9036 0x190402e82511242 0x176009831d0636 0xc7c47a881f12ad) (w 0x2dfc43240e7863a 0x19dc27380e7048a 0xd402e81bb039e 0x1904009831b1242))) (q (q (w 0xc6c0e38b5a81cf 0x39c02e80130c82 0x39e54581da80bb 0x88209ac5b90441) (w 0x149c288416181d6 0x73e02e864b006a 0x67612f819d03b5 0x4c01a83a30489)) (q (w 0x39c2588827119a 0x73c0ce8641063a 0x4c02e864b006a 0x4dc44141db8376) (w 0x39c25888270376 0x73c320831d033a 0x1d3c01a805d0c96 0x73c00f801303b6))))))) (q (q (q (q (q (q (w 0x5dc077883c81cf 0x1d3c00f888300ea 0x10dc33b41378026 0x16e43f5872705d2) (w 0x1743258137102e 0x156209bc0e70026 0x1d3c09b819d80ea 0x4de009831d0636)) (q (w 0x14420e7c5250989 0x17432581370a4a 0x2ddc1748ba083b7 0x192c0e481368417) (w 0x4c073820b00ba 0x12c40778aa281cf 0x39c2c78711107a 0x17432581db003e))) (q (q (w 0x2f54008805d8026 0x161411040e78822 0xb0454f89ae826f 0x5241ce873c8393) (w 0x14dc6f941db85c2 0x1e8c24680348417 0x1dca128c2691b66 0x17ac1284257805e)) (q (w 0x94426b893c84a3 0x1fac10542938916 0x1b5408985c085d3 0xaa628d82a9073a) (w 0x1d406e8b3b0d99 0xaa417481cb0422 0x72c411821100ea 0xa4c6e7803518e6)))) (q (q (q (w 0xbfc245801f04a2 0xbc245806a84a3 0x11e44e7429388f2 0xc9e294806a85d3) (w 0xd4246822500d5 0xbc0354329864e 0x944194802f88f2 0xeaa128c48b0bd6)) (q (w 0xca66e78035045a 0xa4e128848b0526 0x3192196c251045e 0x2c4c50982d507a6) (w 0x7740f281e90cba 0xcb401a88ef1b66 0x944245801f0bd6 0x79416a41e98526))) (q (q (w 0xb5609e85eb03ba 0x14a4196c22f0069 0x1dca1c9c48b047e 0x122c119873d13ba) (w 0x1cf21d5c29304a2 0xeac01a815b0472 0x122c1c9839d0e52 0x7a4128829305fe)) (q (w 0x8cc1ce8e3e8727 0x14d401a8149139e 0x122c0f483931b66 0xa4c128821705fe) (w 0xcb4245832683d3 0x7a6128829303d2 0x91c33d88d9057d 0x5d403a82b504c2))))) (q (q (q (q (w 0xa4e706839c84a3 0xafe39e88a71aa1 0x1a62128c2510e79 0x8b4128851b129e) (w 0x7a417f801f0456 0x946245822f0292 0x7760ee84e910b5 0x8bc3d1814904a2)) (q (w 0x14a409042518916 0xc9e12388e28243 0x1dc46e181790e26 0xc2948db30d62) (w 0x7c1288393806a 0x9460f485e70916 0xe4e2f38393003d 0x1ac46b182a30491))) (q (q (w 0xc1e5a283068757 0xa9e3d182a718e5 0xe4c1538ac3060d 0xa9e24581e904a2) (w 0x39043698d3d0d6d 0x822183c02f099a 0x1dfc071895f0802 0x9e41e9c4790dde)) (q (w 0xc9c18383ff852e 0x11ec29085e7048e 0xbfc1c98149073a 0x35cc245801f03d2) (w 0x5241ce84790e42 0xc1e17f81e9054e 0x5d403a8b470425 0x13fa208c713114e)))) (q (q (q (w 0xe1402383f708a2 0x24a461282d906e2 0x1b32023c47b02ea 0x3e407b80471a7a) (w 0xc9c358841102e6 0x1d9c37187710e26 0xe4c1538149060e 0x179c245801f04a2)) (q (w 0x71c108425183d2 0x9446f9817500ea 0x5041a686cc854f 0xa9c245874f0bd6) (w 0x1cf2153c2511be6 0xa4415182db0616 0x1dcc17c824912f6 0xa9c00186b11ac6))) (q (q (w 0x179c245801f0ee2 0x1234154424983d2 0x44c5e38529006a 0x89429480350bd6) (w 0x122c12482ff0bd6 0x373455486a88227 0x10040bb42258e6a 0x126c1b883830752)) (q (w 0x1cda151c451089a 0x123426d42a788f2 0x14a401a81130416 0x94424585eb0492) (w 0x1a24153848e8227 0x1ca42948035046a 0xb541ce420b8416 0x944089820b05fe)))))) (q (q (q (q (q (w 0x8bc08942498916 0xa9c00183aa854f 0x7a43b885e7003e 0x122c12480a50e7a) (w 0xaa624581130652 0xb6c38987570ee1 0xb54115873c85ab 0x75424f8dcf006a)) (q (w 0x17ac6398dcf006a 0x944089820b003e 0x122c12482a903d2 0x85c11982be83ab) (w 0x122c0f482490226 0x5a089c1d50552 0x44c00186b1022a 0x1b8c3b882a90e26))) (q (q (w 0x7a424582490ece 0x14a415380348227 0x1ac089848b005e 0x882089c48b0226) (w 0xbfc11041158872 0x202c38941d58226 0x75421c858d0876 0x122c00f84d90562)) (q (w 0x37cc2798aa483d3 0x20b41488773100e 0xac4276870116aa 0x1c4c0bc81a70e9e) (w 0x122c00f84390b1a 0x1a440358a6e8417 0x122c0e58823045a 0x10e42c687130416)))) (q (q (q (w 0x754245876d003e 0xa7c6a841e983d2 0x1d9c16e8b01032a 0x163438980d30dc6) (w 0xc35887290442 0xd400f82ff0226 0x1db2105c48b03d2 0x92610b821f127a)) (q (w 0x82c23883c50826 0x1d9c078816f07f2 0x34c21d84390dc6 0x1ac4110858d0e26) (w 0x7c17f81130006 0x7a401a807d0916 0x1fac245823f02e6 0xa1a105c48b0e52))) (q (q (w 0x44c6a88291167e 0x7a401a80d30416 0x32bc1a284ca84a3 0x10840f186cd088a) (w 0x30040e48b3b0836 0x1a443b68a9d0a72 0x85c10e821f0492 0x122c069874f0bd6)) (q (w 0x7a4001803504a2 0x2044265421d8416 0xac425184211b02 0x7dc54e8c010392) (w 0x1f7410b82490eda 0x1d3c00f82911aa2 0x8745c980d30416 0x7de0f480350916))))) (q (q (q (q (w 0xa1c58181ab0931 0x7de105848b03ee 0x122c031823b080d 0x7a40018185006a) (w 0xa1c58181ab10d6 0x2e4c03a80a50416 0x7a401a848b043a 0x33ec603406383ee)) (q (w 0x34c0fb80630522 0x18e24581e9006a 0x18c0c2c5110ed1 0x18e2458113003e) (w 0x34c031843b0a91 0xd408982ff003e 0x1c4a031c48b03d2 0x122c00f806303fe))) (q (q (w 0xcea031c11305fe 0x5dc0b98083028a 0x1b7438a80a302de 0xe1c1b840d381c6) (w 0xf5a0d5c3c7075a 0x5cc04181e9828a 0x7de071816f02ee 0x162c3c48a130f39)) (q (w 0x1b2c3cb801f0b0a 0x20c1b7420b83aa 0xf14105421d82ea 0x82e0318b9505a6) (w 0xaec31f819305d5 0x3cc23c84770832 0x5dc0878c0706e2 0xf2c59d80e30fd6)))) (q (q (q (w 0x43c3d782ea8327 0x18fc2098d510536 0x11e423d84770832 0x5ca124c3cb06e2) (w 0xdc423b82518576 0x84c0d386e5002a 0x20c01a8249042e 0x64c03a808500fe)) (q (w 0x94200ac58b0796 0x64e1d7847700fe 0xc4c0c9814703d1 0x64e22982090c8a) (w 0x162c0c980831609 0x7c089806303aa 0xdc423c86ef0416 0x38c0b781728327))) (q (q (w 0x82c0c983c70832 0x20c0bb41e980c6 0x51c0a2816f0676 0x64c1e3841903d2) (w 0x1bb20a2c20b00c6 0x51437486e51426 0x82c00a8193078a 0x162c03180a5013e)) (q (w 0x5600f81d50b0a 0x313a0a2cdaf16c9 0xbdc0a2806315b6 0x163400a837b0a66) (w 0x43400f81d50b16 0x163408e8720828b 0x84454841938796 0xfc40f182b1014e)))))))) (q (q (q (q (q (q (w 0x16ec1f78c010b32 0x1c6c6d782391426 0xdec031858b0326 0x7542c680a90a66) (w 0x51404f848b003e 0x34aa00ac1d5002a 0x27e00f81a7050e 0x12b4255805b0efd)) (q (w 0x27a00ac2ff002a 0xd204fc0030556 0x135c509414590b2 0x1afc23c8e1f0d72) (w 0x27e00a8063013e 0x10120c9c5110d69 0x118456e84450b2a 0x41415587d9101e))) (q (q (w 0x7c04f81930006 0x27e00a81130916 0x8820c9c1490e45 0x27c08982ff04de) (w 0xb840e583b083d3 0x77424480751046 0x11140a483331646 0x18c08984650e6a)) (q (w 0xc08281a702f2 0x5e600f81d50b0a 0x16140bc808b0b85 0x7c0f481a703aa) (w 0xac20bcc003013e 0x21644908ad309b2 0x4c43f0866083bb 0x4a405e8545010e)))) (q (q (q (w 0x1b411680bb017e 0xc5e38c2b02f6 0xb641e283cd08e6 0x77426f82d3172a) (w 0x5e4225843308be 0x27c031801f0006 0x27c09b86bc80db 0x5400f82ff0226)) (q (w 0xf6c10e406d80da 0x1a9a043c17302ea 0xf8430a409f83fe 0x38c3f587af0106) (w 0x7c2c68ada8177 0x2f603681d506e2 0x7b424f825502e1 0x1a1c11a854303c6))) (q (q (w 0x27c00185eb0e36 0xbfc089801500da 0xf341e583c5003e 0x21a001c063017a) (w 0x561e383c90796 0x19ec16e81b70451 0xa031c7570cca 0x44c17f801f03fe)) (q (w 0x7e57a80348007 0x1382036c4590419 0x55435a40878b1a 0xd427385270d6e) (w 0x2f602a8034813f 0x2fe39a8c510e6d 0x312089c0030bd9 0x88206dca9901b6))))) (q (q (q (q (w 0x31cc1104129805a 0x5c622580c48263 0x2d20bcc0030891 0x5ee17e80b58772) (w 0x11020eac5190441 0x23c01a4027804e 0x7a611a803483bb 0xc223842f0891)) (q (w 0x22541a18aee8417 0x31466f4007800e 0x1a5a106c44b11de 0xf2c40e8181040e) (w 0x314061876b0f16 0x31ac0018461055a 0x60605285e7143e 0x268436989610e5d))) (q (q (w 0xe2c20e8409148e 0x1b2c08e82c7069e 0x1fa44e9810d0eee 0x20bc2b985930f22) (w 0x604110410d855a 0xd4210ecceb040f 0x3dc02342298ae6 0x1cbc09f817301f2)) (q (w 0xd469e86d30136 0x1b9c66f859f027f 0x1e3c05287190eee 0x31ca116c21d021a) (w 0x8b406288ef027e 0x1c643bb86e7043a 0x4fe086878f014a 0x4fe09f844b00d1)))) (q (q (q (w 0x8cc41881e310f5 0x1a4110820d006a 0x1fa40868181014a 0x21f40c08162821b) (w 0x36a086c10d0f02 0x6060868c731586 0xf74378823306f9 0x31471387bd0d2e)) (q (w 0x7ba086c10d0eaa 0x23bc1ce80351a7a 0x5240c0810d0ed6 0xc043f4872f040e) (w 0x20c2086c003027e 0xe7c1a9853f03c6 0x17b404d8791071e 0x1e3c00180a50466))) (q (q (w 0xdc40fb82088137 0x1b9c3b583cb0146 0x26c3c584530eee 0x1a408686b708aa) (w 0x28c06283168147 0x1a422584550136 0x1a63f4810d0d6e 0x16342a78e250e5d)) (q (w 0x1adc052871900d2 0x23ec44f4069821a 0x1c643aa833f01ca 0xc08686b7014a) (w 0xd466f81628137 0x29404d8a1f00d2 0x1a45cb80348137 0x1c6407a809b0ed6)))))) (q (q (q (q (q (w 0x1a608686b7014a 0xa643bb86e7002d 0x1a43c780a50e32 0x13ba04dc10d0d6e) (w 0xd2025c0490096 0x71c01a40a3950a 0x4fe1a58034821b 0x218a0c0c4310069)) (q (w 0x55a090c0350242 0x282436241c7845e 0x7de58d803483df 0x55e052822b02ad) (w 0x1c5a103c3550825 0x147c3c742099616 0x147c38c420d8f0e 0x8ae1178398843b))) (q (q (w 0x62e0c6818b0405 0x63650781c71839 0x71e3cb85170f21 0x23ba116c13b0441) (w 0x8e601a822f84f6 0x80610188550401 0x1b12124c1a71645 0x1c5436e870b007e)) (q (w 0xdc41d3846e807f 0x1b3c03186d884a3 0x2f3c23d82470d82 0xfc252825112e6) (w 0x5d44a780750492 0x7ec2958af5006a 0xa440568c0680c7 0x2b60f980b70236)))) (q (q (q (w 0x11ec1fd80af0da5 0x94432b8bcf08ea 0x6440ba80e3000a 0x215c0b980f901ee) (w 0x18c13d803f03f6 0x14056801e800b 0x2c9415a400583f6 0xe8c0d387eb00ea)) (q (w 0x16141bd873518ee 0x18e03a8248807f 0xf4c39040ad82ea 0x5cc1288d7308f2) (w 0xfc110419182ea 0x94c073403f894a 0x30bc10780fd10d2 0x379c34482350906))) (q (q (w 0x69c08d827b0e5e 0x10940a48dff0e4e 0x1d459240e78006 0x69c4a7868902ea) (w 0x39446f540fd9692 0x339208dc8430e3e 0x1ec59286971856 0x69c13d817500ea)) (q (w 0xfc07380fd0236 0x1bc3de40e7884a 0xdb46f38a510d12 0xb6c082827b0e5e) (w 0x11e42cb81270042 0x37fc19e87270e6a 0xe8c09e81930292 0x2140ba80030bc6))))) (q (q (q (q (w 0x1421280e7006a 0x1cd2002c4f9007e 0x6643ce4021826e 0x122201fc7490e3e) (w 0x69c0e9406f81de 0xe7207ec72f01cf 0x2b208dc5e51ae6 0xd407e81278292)) (q (w 0xa8a07ec5210a52 0x11e41ce8947028e 0x1c2c01587370aea 0x179439586df0e6a) (w 0x91c1ff41378bce 0x17941ce84790e42 0xe720a3c1490bce 0x51c149425588f2))) (q (q (w 0x3f409b81490236 0x1eba07ec0050bca 0xfa037c2e100de 0x1bc1cb403f8292) (w 0xd405b827b09b6 0x179412a87208237 0x46c13d84b4826f 0x1429485210746)) (q (w 0x1d448c400581fa 0x2b40ad803481fb 0x46e002873d047e 0x1e740a3cd870189) (w 0x56e25282210b0a 0x351c3b9411b8236 0x1cf439487710e26 0x9bc1af80be84df)))) (q (q (w 0x1af205fc0050236 0x1d840b987bd01ea 0x1bc44e87128237 0x8fc3b9812105c2) (w 0x1cda149c73d0e52 0x2fc1498147828e 0x1bc01a42a3800a 0xf9424b42a783ea)) (q (w 0x39c01a81f506ce 0x39e001833f0292 0xfd4150812512ad 0x1d2c6808bd90d16) (w 0x52425280e70172 0xa4c15183a50006 0x2e60018005017e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,223),(2,9150670555076613324879),(3,70730683843130786994831495),(4,9150517408498885935224),(10,34760307027570334900699162),(11,4464562456590465384473),(15,11677589530),(16,9150422797168556228666),(17,1080990366621106295),(18,126456052023415),(19,999917878425206935),(20,8892366567657888997490),(21,9150449853955188408377),(22,126456320417847),(23,131955220668509),(24,1053968764964388982),(25,136903090692231),(26,1425454),(27,1121522765348323442),(28,72542411883648704596877367),(29,9150666030035837517881),(30,1058472918306521134),(31,9150449851752004870203),(34,32040223802814887316750351),(35,2454456318476210118065603293102086),(37,4501501008774590324747),(39,1085434587788042295),(42,67078129066031),(43,596756922592927268598225174681),(44,106113409409163),(45,68727664967788),(46,94018043199622),(47,8191291231262745960587),(48,132505111470273),(49,127005875363855),(50,563012082002829371),(52,136904902713450),(53,13825187918),(54,1126036810335993970),(55,8523220017001278218299),(64,9187559539074045165721),(67,7718420535),(69,1116995523670302840),(76,1080977167783157775),(77,15705055338),(78,8892371099300633428145),(79,62568626563609795765329944),(80,1080947480969306167),(81,1126006572424060974),(82,1581239),(84,126456051982451),(85,66498631664601462463430801),(86,127005875363866),(87,549497983914860603),(88,8633941019883402027051),(89,8486475147094625820822),(90,9187514493733734596722),(91,127005874454574),(92,74962293187187616358260851),(93,2914851305713219862546),(94,95665699864689),(95,74962293187187616357703790),(96,1035949972367917177),(97,1121528813870317752),(98,15503917263),(102,131955221332032),(103,9150643509288452178040),(104,562985691509088281),(105,100060860170265),(108,864774695634296887),(109,127007485796494),(110,1058448728984363123),(113,647179),(114,1121523314701467842),(117,123),(118,11141234734),(126,127007484731407),(127,1080944732324888602),(128,1040432681274515591),(129,1121528813870244034),(131,37783433368469535524880410),(132,11878801464),(134,12550758446),(136,837770147750010995),(137,250),(138,8486430082507559780430),(139,9187564045425672986799),(140,72543186917134474973069424),(141,9150562453837316546586),(142,1024080),(143,5608359673300330627096),(144,927847088838262895),(145,584378731421040985658298343599),(147,127005875363899),(148,1035930177064779831),(149,4766938247725361725835215040094342),(152,1080992567254794358),(153,4612231018861204144216),(154,68727396524142),(155,819716160378814490),(156,8855491124700875268211),(157,1080990367291924544),(159,1085470326815514670),(161,126452159619183),(162,1044962120432017454),(163,127007486066746),(167,131956831387759),(168,36876480542149558088843290),(169,1125968633970262075),(170,8671010159969080557682),(171,129208052883631),(172,1035930181091385402),(173,1117019715073368174),(174,1121502421832638609),(175,837749804301860878),(176,966766),(177,15704440942),(178,8191331766408305827975),(179,563017031751311420),(180,75264524642107217510154355),(183,1841990940970115082),(184,15503843417),(188,14094483606),(189,1121522765348094066),(190,105563317461056),(191,1085497266461483153),(192,1058448727105191982),(193,8187887635),(194,1035941171711295566),(195,1080977173152145472),(197,60476293931022),(198,8486340043504387743802),(199,9150422813661096173626),(200,1116992771333939226),(201,105565599039515),(202,1819509228529057826),(204,4612203968122623287322),(205,31133529438104464922918922),(206,113813011087375),(207,16846184635),(208,113259563843727),(209,10847144912192706764806),(210,9150639029328861397051),(213,60478441758734),(214,8389279803),(215,1080966170586767418),(218,123616354697173141394153506),(220,33249149680977411427287054),(224,4612167939325604216858),(225,32040223802814887316750346),(226,1342130966965346314),(227,131957099823215),(228,9187577559523089989808),(230,1837537374155505743),(231,67077927657551),(232,72846303959899646807064691),(233,132506923163814),(234,67078129066087),(236,1053956124540297330),(237,510089329237153694069822038075),(238,113809185431598),(240,1035941174194331672),(243,8855473085557649621050),(244,132503030603822),(245,1080992565912526906),(247,6715317473098804617270),(248,37783433350432045056516122),(250,68723839295535),(251,132502560817198),(252,70730683843130790551601290),(253,12483526683),(255,67077927714871),(256,594281947880114214874546225166),(258,9187564043226314039467),(259,37783433377478933802917948),(260,1035941176207597622),(261,113812742258830),(262,1117021365884354671),(270,1053942375812751414),(272,8188248174),(274,74960263689514451116441655),(275,109408588267599),(276,606657722602493993484528017458),(277,1085493966584332463),(278,8855473088856184504384),(279,113257348980783),(284,113261375537263),(286,64878904459323),(287,113262180548635),(290,113262784274447),(292,127005875363982),(293,1085495067505336465),(294,11289920813158069854226),(295,9150666030036106526832),(296,549489737375891471),(297,100617327632498),(298,563017031080337434),(299,131955220775023),(300,100067571810419),(301,15772401778),(302,55010736960404953053216785),(303,16846250098),(304,927841588460568591),(305,20771662185251023817211120256314605640),(307,129208120270962),(308,128658297176175),(309,4390617853758443741226),(310,1121528812863561843),(311,9150512907648775929934),(312,1523835),(313,8523269560994420498492),(314,9187564032779745771695),(317,1925234),(318,4868350295743324740861199970140215),(319,1053955570690605103),(323,1121499123901980838),(324,113811735560327),(325,16443408499),(327,64878904205359),(329,69823067006096593929494606),(330,8855274888140710969399),(334,1053968770467315830),(336,8892389111500119351435),(337,74962293187187616357703738),(338,8634076139426088837262),(339,1040432127625666619),(344,15705333875),(348,138003944464498),(349,247614909260620715815583432710),(352,1121528813870227632),(353,117108257243250),(356,1040445325658185842),(357,1062978719843836079),(361,720976),(363,596754201993319784273983955086),(364,753752),(367,596758131518787415624314798233),(372,126457662529629),(375,563010982222880794),(378,545000433883349080),(381,4464648029931456340016),(382,14295916658),(385,9150666051479267909839),(386,117112149532786),(388,8855477611153214087283),(390,1080966727188471920),(391,8486326530504804843567),(392,4058734091916120702993),(394,517949695235383321),(395,1080992568865407094),(396,58827831918639),(400,1130540408151400601),(401,1823976541990764550),(402,8486011236743742185519),(403,4464643553819619680281),(406,16174686254),(410,8855491060922825105507),(412,131953073209455),(413,1841990940500246534),(414,12483264539),(419,1035941177416278150),(425,1121528813869990002),(427,58829174259759),(428,1040455772629549230),(429,1080983221607956624),(430,72542633384203475841671215),(431,15503843387),(432,132502896591014),(433,563017030879117372),(434,69823657391990495759581326),(435,999913480378695739),(437,927847088837361711),(440,753744),(443,116010692010099),(445,136351656632435),(447,131955220693103),(448,128656686538890),(452,72542411928684700870565913),(454,824202166880567343),(455,138004414283891),(456,1117021364273741935),(458,1085496716705767538),(459,128656685891695),(462,549500183609204762),(466,128657760141427),(473,16645005427),(474,950326598765764667),(476,136905641074802),(477,122059751022787),(478,1837523629186318408),(487,1116998268691046464),(497,4132561623150076985416),(500,9150666051479267827827),(501,8117414155484147122321),(502,15436898419),(503,1121523865061326963),(504,117112015798416),(508,1823983689890152463),(509,1522279351851835410),(510,136903225057395),(513,136903090839667),(517,35738087759897),(518,64878568890427),(519,68727396483131),(521,4362567728),(522,20771662175346898966231294447360548936),(524,1837523629521862681),(526,36271464338120168576712728),(527,8187912218),(529,1080988716816547951),(530,1117025211222253623),(534,67078330368103),(538,136354877857907),(540,1035941171979771982),(541,1117005965272440910),(543,12483256435),(551,1053968769527734336),(557,1130522263792877594),(561,67078129016911),(564,1117024661198004336),(565,72544035516888265494315055),(574,563008782595235866),(575,113809520910451),(578,1040445323443585139),(579,1810588),(585,9187564043225643245683),(590,15705358563),(592,55313890766023093968560142),(593,16443400307),(594,1007731),(595,136904768422003),(596,68726658031675),(601,1117019159613300846),(603,1085489020795371696),(604,1080977172749582394),(605,75264229471681839856238706),(607,67078129016879),(608,36876702119279263941664815),(610,67077927714919),(615,1278040),(616,10201268248),(618,5302083631),(619,1712220),(621,1053955574985515066),(624,7919788142),(626,9187455929892188864646),(627,11677851755),(628,1171482),(629,1080992565644091446),(630,127008761045127),(634,128655343665262),(635,999912929817378960),(636,12483215470),(638,616566985868119797940785471542),(640,102265051021370),(641,1053968764830138415),(642,67078128787503),(644,113811266068619),(645,122060086124691),(650,113811735830663),(662,4612231017211802542168),(663,1712216),(664,4501537040869473394744),(665,14564114486),(666,1035941176476033082),(667,1080966172600033338),(669,1080963973576777782),(672,4612235524110098636859),(675,55312414823825868056616974),(677,7084252352374509142076),(679,1532018),(680,8486502186835405824121),(681,7785075503138874343474),(682,136904768413849),(683,1777873),(688,1117019163908300858),(700,8892371093803075444872),(716,1121528814138876080),(719,131957100691567),(736,131953878499355),(748,563017031415988284),(767,9150449851752139046976),(768,508942495175229478),(770,563012083009683516),(775,1842027226665910306),(780,3318039),(787,3186983),(788,3350823),(789,3186987),(790,8191291231262276436107),(796,96768432914478),(797,4464648056321144791087),(798,1080969473349263407),(800,124804368777350),(805,1035908187906162790),(816,1080944184179867760),(818,66524816007216),(820,4612235521361185693788),(828,657604719695413264),(829,544971292731129894),(832,102266796204086),(841,9150422813657874776121),(850,8670969627573977489550),(869,1024088),(888,8892384612848361922736),(894,1080977170065604742),(934,7158178969948368552070),(937,136904768495769),(939,66524816048183),(975,1040450825162973326),(976,109408990912586),(977,131956832059503),(979,999912930287362190),(980,131956831797359),(983,483350),(984,136351925075990),(987,8670969628123868012742),(988,113262180917326),(990,119310703411353),(991,126456320278555),(995,6752057805870390009882),(998,8191331766408306016398),(999,954878033860771985),(1006,62126769504303),(1009,10134085679),(1011,999911280751091847),(1012,1917051),(1013,483342),(1014,136354878374007),(1021,1035941176207663182),(1027,68723839295544),(1028,1044962122311065775),(1035,80273610948732),(1036,864771402066083904),(1037,837749804301860922),(1040,127007553347786),(1042,1117005969500332110),(1046,1040432131183337622),(1047,136905573728409),(1050,1080977173152391232),(1054,14899765398),(1055,12483526678),(1058,1085473625686343855),(1062,999913480378720398),(1067,15704998011),(1069,1040432130981970062),(1072,1053928081825734717),(1078,842269899086766219),(1083,999917878827737235),(1085,1117025214578606256),(1089,122059683815566),(1090,132505715417264),(1091,72543740508641409404895374),(1092,131957100232815),(1094,7584022545),(1096,131955691233424),(1101,70728875764892618084179994),(1102,517946946456313882),(1105,101167352037529),(1108,4058765613814977445902),(1120,69823804902845401987997718),(1122,1116998272919207993),(1124,7600707137191037755430),(1125,1085484072456282306),(1127,1126029114626760843),(1128,1126029114626662539),(1130,68727396425775),(1143,128656685785135),(1144,1080990362393010288),(1145,999917878425231510),(1146,127007486197902),(1149,9597018137),(1151,138003206168711),(1153,8389574766),(1156,127007485812883),(1168,1040455772025577647),(1169,837748703917645882),(1172,6174621755),(1175,1035913683047768114),(1187,545000433883217976),(1191,5301813265),(1195,127007687565462),(1196,8389214234),(1199,8120819785),(1206,237590),(1214,15772401851),(1217,11879456814),(1221,136905372786883),(1222,563017027993165874),(1230,14899937475),(1231,927841587185983542),(1232,6174687291),(1234,9150666051479267909830),(1235,481918149437284378),(1237,1121523315976560841),(1239,1121530463808970968),(1241,107212048482320),(1242,9224430507025914781835),(1251,869298093920854161),(1255,126457662636143),(1261,6174736449),(1262,75264524642054433703206971),(1268,132505983885488),(1270,72845971941027068830597314),(1273,68723839295536),(1278,1818747),(1284,68726658031645),(1285,62127709175825),(1287,1080990366889271354),(1288,9187564032779745771696),(1289,136905372786896),(1291,1058449279075868826),(1295,1053968768856678506),(1298,8892267471974620553352),(1299,67078129066063),(1300,7158129430352400441490),(1304,1117024664487215270),(1309,132504104689824),(1312,1116994970424639603),(1314,136903694680181),(1318,66498742345056558871937164),(1321,1237018),(1327,1117019164310954048),(1329,9187564032779678744770),(1342,1237006),(1349,137454725906634),(1351,129207784399023),(1356,127007485771918),(1358,1085484072456175761),(1359,136903761952962),(1360,14563278913),(1362,7158178974346951868550),(1368,136901480038553),(1374,127558852821199),(1377,1171515),(1385,136355549880537),(1391,1117006520397512823),(1393,433321935228714908870477570074),(1397,8389599257),(1402,5301985306),(1404,68727597441077),(1405,117269494144196338226946082),(1408,122105197422654854925770786),(1409,102816686727315),(1411,119309226336310),(1415,475425800392079190192571941004),(1416,1085463728873414798),(1423,8486322025257252274310),(1424,896312544523829383),(1428,16779141315),(1439,752161614132011022),(1444,1116994974384054330),(1445,128658296504431),(1446,873796744135131270),(1451,752166012648308758),(1452,1035930730914758803),(1456,127008761307302),(1457,8523413689381267292294),(1459,1237051),(1460,12483526670),(1462,72543740526655808182812814),(1465,127558852665510),(1466,1035883993750790191),(1470,127008760782983),(1473,43985767284783),(1476,1121528813870399654),(1482,7584022607),(1483,5301985302),(1497,6936818044912077586578),(1504,68726658031642),(1507,1278045),(1515,8670987641421523443850),(1519,6936818044912077586583),(1520,8389533713),(1538,67078129041473),(1539,4362567736),(1542,864793391291850816),(1543,131957033476281),(1545,111612913737874),(1546,1117024664419237999),(1550,1053968769125048378),(1553,134704335896755),(1555,128651182596171),(1565,4612194984015327404091),(1566,1080977172481056822),(1570,927841582420713487),(1572,79172421263441),(1573,35738087718941),(1574,132506923163790),(1575,7584055375),(1593,131957100494959),(1595,11677589563),(1597,1121530463808970936),(1608,563016481592803357),(1612,9150666051479267631279),(1616,1085481871218172070),(1647,128658296397871),(1648,9187564043226314096814),(1649,481918149437243418),(1653,15704481907),(1654,869298093987930257),(1656,8633913996085943459883),(1661,927827290380312637),(1664,3959808017),(1665,3154329617),(1666,481920898216353809),(1671,106662896787594),(1674,3154296849),(1680,106115489833105),(1684,123617277192009961460531234),(1685,837770698042949747),(1688,13623853115),(1693,13624123418),(1694,106114617417881),(1699,563016478237351991),(1704,4362534960),(1711,563012080190840879),(1713,1117005967486820430),(1716,68727597850684),(1721,16643981405),(1731,1777789),(1740,136905372786877),(1743,1121528812595069073),(1745,927847080649941014),(1749,136351925075995),(1753,126457662529583),(1757,102816082436238),(1760,8855491099955487432747),(1767,131955220668463),(1771,1053968764628787306),(1779,7181295633),(1789,1080925487582634032),(1790,136349643407449),(1791,102266795638811),(1799,1080992559604031547),(1801,113262180294678),(1803,132504104444057),(1806,1085481873164558512),(1807,8389533775),(1814,105565599522880),(1821,1053944575707963435),(1824,1053955575388168256),(1826,1053968769527701568),(1830,8634112134683976319087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577354 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3b282df0d7d 0x1cec16f86aa81cf 0x2c1c19380e70332 0xc2f380c5067e) (w 0x19ec099874a824b 0x2d8455e81970992 0x112c58382b1048e 0x52401f80c5024a)) (q (w 0x179c14980b90546 0x13da01fc005017e 0x2e600183bb07ca 0x1cf405fc2a70ee5) (w 0x16002872904de 0x190404882a510b5 0x49600185151242 0x4ce001833f06cd))) (q (q (w 0x232c17e8a5312ad 0x1a2a137c1490266 0x361c39b42939a02 0x1401f80c504de) (w 0x1c9c5618882807f 0x160018005007e 0xfe19f82c90249 0x7e0a48127003d)) (q (w 0x2f2092cdcf0981 0x10ec02a40bd824e 0x2bd40568034824f 0x1ac0328772815b) (w 0x289c398426f8eda 0xa961bd87290547 0xaa638981990ee5 0x1ca439a85850545)))) (q (q (q (w 0x2fa151c4a5000a 0x1e5a05fc2a3003e 0xa940a4871b0332 0x289c00284a5017e) (w 0xaa425280bf06f6 0x1405f82a50292 0x40409540bf894a 0x5c429882910d26)) (q (w 0x8428e81eb006a 0x1cd42c287310e4e 0x8605f84a5000a 0x40600184e9110d) (w 0x86010835f017d 0x9f2095c2a70f2d 0x1c6c398803b1586 0xee01080bf000a))) (q (q (w 0x112c1af802b0a61 0xdec05f84a5018a 0x1982010c03b0042 0x289c39e403b8112) (w 0xd7c39140bf894a 0xf3c3a280bf0333 0x93a010c0050042 0x143b685c1015a)) (q (w 0x28c415c85ec817f 0x93e00181a7105a 0xd41278105031d 0x1ca439a83cb024a) (w 0x18c01a418f8bc6 0x18e1b684d5075a 0xf2c031827b0f1d 0x1e42127c5e70ee2))))) (q (q (q (q (w 0x494031803500de 0x9ec2f185e70796 0x18da031c18f049e 0xbec064824d0646) (w 0xd410f807d0632 0x6413d876b0492 0x1b8c3f587af00ea 0x9940c7824f00c6)) (q (w 0x1f63d78b4880c7 0xcec32c83fb015d 0x24a41d6847500fe 0x3e407b878f06da) (w 0x1bb438f807d04f6 0x20941e585e30bce 0x1e84223407d9692 0xc3d780ef0896))) (q (q (w 0x9ec38c836d172a 0x20945a4807d0b12 0x9ec42b406380c6 0x18c0108a2700fb) (w 0x2be0028021017e 0x2bc3dc837f0441 0x1401080bf00c6 0x9cc170877280c7)) (q (w 0x82a057c74f0e52 0x1fac0b9807501de 0x2fe39885c1067e 0x18b4344808d1035) (w 0x13041e283d90782 0x2694133803f006a 0x1cd4062833f0592 0x23600185e701d6)))) (q (q (q (w 0x312064c02104f5 0x3f43f541258606 0x18c05f808d0f62 0x18ea07ec0050042) (w 0xfc0998035078a 0x2fc04680c901fa 0x2360318021000a 0x88207ec12b0e61)) (q (w 0x2f4075812b83d6 0x8400280fd04f6 0x42a046c08d01d6 0x2a6406d81f9001a) (w 0x1e001808f000e 0x1c7a05ecadf0201 0xf141ef863b0236 0x2f400380350266))) (q (q (w 0x5240628adf08d2 0x2b7c06289a504ce 0x18c01080051692 0x140954021811a) (w 0x8606488570042 0x86010835f00c5 0x2b2031c0930231 0x1cf428d85ff0326)) (q (w 0x1401087451c5a 0x140108198800b 0xf1c2408370800b 0x23620c81cc8043) (w 0x2b6010829b0c1e 0x80a05ec43f0441 0x1c4a024c1a30092 0x11340e640c98a76)))))) (q (q (q (q (q (w 0x36e010895f077a 0xa7207ec1a71a55 0x12942594101894a 0x46e60e82208233) (w 0x10d4106840d0f1d 0x63e00284b28267 0x1c5a0fcc0030aa1 0x10d40f3420b843a)) (q (w 0xc08880c0843b 0x63e252818e8493 0x93621a8a410441 0x2b8a0c8c1490321) (w 0x5243f5807505c2 0xd439a879d087e 0x93e00287870a4e 0x1134295841506e1))) (q (q (w 0xac23c894708a2 0x15d439584350492 0x1cdc3968527006a 0x93c271843f000a) (w 0x6dc022402b831e 0x91c3f5867b02a2 0x1c84332889d05ba 0x1dfc29380350492)) (q (w 0x10fc0028789067a 0xac0c7824f09c6 0x63c127843f0a82 0x10fc10e402b8056) (w 0x1e240ea879682a3 0x9320dbc43f086a 0x6dc0028541182a 0xac21f800502a2)))) (q (q (q (w 0x10fc21a811a8057 0x10fc21a80308237 0x46a018c0050056 0x4ce002802b0266) (w 0x9a466f81f90069 0x82a0dbc22102a3 0x6dc11081d59a8e 0x10fc21a80310266)) (q (w 0xae002802b0236 0xac0c940318e96 0xe2c1a783e28237 0xfdc02d837105b2) (w 0x15d4606847908da 0x46c3a085190a3e 0xac0c787490062 0x1584110402b800a))) (q (q (w 0xac13d4031800a 0x215a08dc85700b7 0x2134198413384b6 0xc20c7c0030f9e) (w 0x96c0d240318236 0x1fb4110411b8006 0xac002811b034b 0x10b43c4411b8062)) (q (w 0xac03e80050236 0xb840a487c680fb 0x69403e82710062 0x96a018c00504e2) (w 0xc40028c1d0056 0x9ec5a5407d8006 0xae002802b0062 0x46e12f82e102a5))))) (q (q (q (q (w 0x54e3de88f30661 0x5440ea41a58586 0xc4002805b041a 0x1faa015c07d0056) (w 0x882018c73d04a2 0x297c716805b1c8a 0xfba015c0050056 0x284c1e283f11542)) (q (w 0x166202dc02b09a6 0x10a441f8d990156 0x124c22189af01de 0xff454e816908b2) (w 0xc015898b1426 0x16e00183a500b6 0xd4a03eca130055 0x16c06182910212))) (q (q (w 0x1f41e28aa10056 0x1f62c68c0480b7 0x52055c18b0371 0x17043b686e90ef2) (w 0x1cc40378c76802b 0x1db2037c3cb0f2e 0x1be03780af815e 0x7c061c11d0e6d)) (q (w 0x263200fc06f015e 0xf2c3948773048e 0x1c8200acc3d002a 0x7c00a811d00fa) (w 0x1ca200ac05b04e2 0x16c00f406f835e 0x1fac1d38958803f 0x9bc0a483cb0f2e)))) (q (q (q (w 0x9ec38c407d80de 0x1c6c17084790c0a 0x89c22340af8e42 0x3d43c886bf08c2) (w 0x4743d780ef04f6 0x2bc08e87730006 0x16c00a807d0186 0x240a00fc01f0056)) (q (w 0x16e39687370b16 0x9c43b981cf0f11 0x17b4626838e80fb 0x1d421c8085006a) (w 0x16c03e87eb081e 0x1c9c6cf405b8006 0xdc39483cd0d12 0x1f639b847906e2))) (q (q (w 0xa63b9802918ed 0x9d2057c2710442 0xa1425d411d8d1e 0x1514650899d107a) (w 0xc08e82351b3e 0x4760a4894f18ee 0xd20a8c74f04e9 0x4743b58151134e)) (q (w 0x135c08d82e10292 0x11e401b811b093a 0x7c02d807d015e 0x1bc06140378056) (w 0x10741a4834680b7 0x3bc00c82bb088e 0x107c071844b08ea 0xb4c1b887af0fd6))))))) (q (q (q (q (q (q (w 0x1e5c3bf86ef0796 0x52413885930222 0x313c47840198006 0xd400c84790442) (w 0x61402d827109aa 0x9ec01b802b003e 0x60c15d80ba8033 0x1fc04187af172a)) (q (w 0xf2c49483ad08ee 0x309c3cb877f0dde 0x1bc23c8e0e80df 0x1be02d826504e2) (w 0x1db43b9806b1875 0x6402d806f0ed6 0x2a41104019806e 0xde00c801f04e2))) (q (q (w 0x9c4037c1590441 0xc01b825a80fb 0x1fec5e0802880ff 0x88403e8149143e) (w 0x12a4012402984e2 0x9c46028a1f0ff6 0x1fc01b802900b6 0x110a00cc019003e)) (q (w 0xb040e48a9f0946 0x1174136401f8006 0xa629984fc804b 0x4441e84e51339) (w 0x271a01bc0030016 0xd4c25c407d85e6 0x1a46f38689046e 0x1ca439b847904f6)))) (q (q (q (w 0x9c41da844280ff 0x1342041c00301de 0x1dca057c44b08c2 0x110c04183f5035a) (w 0x9ec07a8069015e 0xc03f87af01de 0x8440ef8cec80ff 0x1d404280350462)) (q (w 0xdb450583ad0d3a 0x9ec07a878f0d7a 0x11a46d583cb02e6 0x2942128589104a) (w 0x4cc110407f80fe 0x64203fc00300fe 0x1a9c130803502ba 0x1c2c06987eb15ea))) (q (q (w 0x20e34087131bfe 0x1fe04380a500fe 0x1fe03f80a50105 0xab42308229105d) (w 0x9c407780f50d62 0xc39482470b1a 0x1d43f586a88107 0x3d40628a9908c2)) (q (w 0x11641b2408781de 0x2be0018883018a 0x1fa05dc5330189 0x51c03f40d386be) (w 0x21c0bb407f81a6 0x34e29b8728810f 0x179c2f2855312ad 0x2084047835a81c7))))) (q (q (q (q (w 0x2dca088c0c511ea 0x38c0778ad316ae 0xfa45838495048e 0x1fc2f380a5018a) (w 0x1cc4296873681c7 0x1fc071873502e2 0x221c07f806281c7 0x26c00381490a2e)) (q (w 0xcfc09282670846 0x38c03f80a5018a 0x96c0f5411b8006 0xc03f80e30236) (w 0x46e29786f081c7 0x31422582b1013a 0x13c40bf411d814a 0x345b1809513da))) (q (q (w 0x255c242847f082e 0xcfc06280a51532 0xa6407340958006 0x24a413c8d7308f2) (w 0x20fc02c81d106d2 0x179c05c809501de 0x2c1c123811d067e 0x38c03f80a5018a)) (q (w 0x232c02b846681cf 0x22144ab883d082e 0x2d9c02bc003018a 0x39e07180e70466) (w 0x20fc11280591a1d 0x25439b80ef0aea 0x38c2f384e70136 0x1fc05280c5160e)))) (q (q (q (w 0x16607387350e4e 0x34f43548299002d 0x15c077896d0d8e 0x1b7c39a80590466) (w 0x31458380e70e56 0x5e071807f014a 0x29427381550135 0x8cc12d811a80b3)) (q (w 0x5c062844b00b2 0x5e001807f01c6 0x1c4c1938e170d61 0x1ca42f38771014a) (w 0x1fc01a85291b9e 0x11c3664059802e 0x1dc4371876700b2 0x384c07c80f7047e))) (q (q (w 0xd429487130e52 0x11e00b80a500fe 0x2943898dff026d 0xbbc35f405980fe) (w 0x5240b980f50d62 0x25469e84ce812b 0x37f40a48254812b 0x116a071c5e51ac6)) (q (w 0x7ec5e3817301de 0x25422580e31a7a 0x5c02c807f0bda 0x7ea04ac003008e) (w 0x15d41ce82251a7a 0x1cd4394873708f2 0x17940238059012a 0x11e00b807f0bce)))))) (q (q (q (q (q (w 0x1ac202cc25b18e5 0xb94083409595d6 0x11e404a8d3d0d9a 0x26c1cb81490a42) (w 0xd412d839109b6 0x179400b8047045e 0xe9200bc00300fe 0x4e405040478006)) (q (w 0x1a40f584eb0a2e 0x25600b80a500fe 0x394225852f0f6d 0x254062833f006e) (w 0x2560018017014a 0xbc1ce808302e5 0x52405280c90bca 0x34c00b807f012a))) (q (q (w 0x40a041c07f012a 0x5c04180959316 0x3d43a986b08143 0x29429487131c26) (w 0x17b408b838e8193 0x134c05080c9006a 0xc00b807f0106 0x28603f83390107)) (q (w 0x24428b80ff0cc1 0x11643cf806902ca 0x96c0f58149018a 0x20c00b807f0142) (w 0x20c03f80590006 0x5c04a80598006 0x8e4119835280d3 0x5c041805900d2)))) (q (q (q (w 0x172404d401780fe 0x1a6054823c80b3 0xd8c34382db1a41 0x11e4283889b1a06) (w 0xd404d80590e42 0x4a4052871b1bfe 0x1fe02c80170b3e 0xc1e18b21163d)) (q (w 0x16400b83168107 0x1b1403e80228143 0x284390801705ca 0x1641b180a500fe) (w 0x26c390850708f2 0x167c09480a50e36 0x4a2011c059002e 0x55c01140598b3e))) (q (q (w 0x1ea4094407d802e 0x63a03fc01700fa 0x1ea403440a18d4a 0x1faa064c0a5002e) (w 0x1d405040e3988a 0x38c68181750d0e 0x1c4411087ed00da 0x32401a8dff04be)) (q (w 0x8c03e80170f52 0x172c00180a500fe 0x23fc2d5887a8047 0x14fc16d81b3108a) (w 0x17b40dd81e3057a 0x5d403a82110426 0xc00b8233014a 0x37fa036c0230292))))) (q (q (q (q (w 0x23c16b407d814a 0x12fa03fc00307ca 0xb601a8017005a 0x1f2047c0170251) (w 0x3404343407d805a 0x34ec1df40a1806a 0xc03a8c4507ca 0x1f439080a10fd6)) (q (w 0x26c0368035005a 0x24ba016c023014a 0x7fc29386b51c2e 0x8c01a80f5048e) (w 0x5240b9801700da 0xe540d2809e80fb 0x3bc07a808f1b66 0x2ca401a8017014a))) (q (q (w 0x1b43d7800304be 0x8e011802d00fa 0x1a638b852700d1 0x1b4011825b006a) (w 0xc01680a5002e 0x79a011c00313fa 0x8c052801702b2 0x29400b806e805b)) (q (w 0x34f45b4406d8046 0x29438580f50d52 0x1cb40368527006a 0x1402037c023002e) (w 0x1bc03a82d7078a 0x1c2c07a86a91a7a 0x149c01a85350466 0xb400b872d00da)))) (q (q (q (w 0x1be0018023014a 0x1d416b83c50185 0xd4119806f02ee 0x1cb403685270a6a) (w 0xb401180a5002e 0xc0a940178006 0xcc419b87bd004e 0x27f400b40238006)) (q (w 0x387c3c440178006 0xb62c680bc804f 0x4a2036c403015d 0x215c094406f84e2) (w 0x23e001844680fb 0x110a04dc003077d 0xc285409f8006 0x2f600187e68143))) (q (q (w 0x25f2061c0030f99 0xc3d340c98006 0x39e00186a481c7 0x30207ac00316d9) (w 0xc15040c18006 0x3e6001887681ef 0x17a07fc0031105 0x75c01a40038006)) (q (w 0x40e0e5803480bf 0xd2049c0930069 0x83c01a41178352 0x47611980348237) (w 0xd2092c2150069 0x24401a4129834e 0x4ce0f988888123 0xd209bc1f30361)))))))) (q (q (q (q (q (q (q (w 0x2f5c01a41399452 0x5465888034828f 0xd20a9c8090069 0x326401a41559b76) (w 0x48e091803482af 0x33820aec1f316b1 0x13b401a416583e6 0x5c6626803482d3)) (q (w 0xd2040c1f30101 0xc3401a417f942e 0x61616580348307 0xd20c7c9b50069) (w 0x21b401a419186c2 0x69e0f98358834b 0xd2059c1f30165 0x33c01a41a9951e))) (q (q (w 0x22e0458034819f 0xd2004c0090069 0x1d3401a41ad83a6 0x6c669e8034835f) (w 0xd20d9c22b0069 0x81401a41b78a12 0x4860f981208377 0x2e20c6c18d0069)) (q (w 0x1fc01a40b983e6 0x18e031803480ff 0xd2003c0070069 0x44401a40fd81fa) (w 0x20e04180348223 0xaa01ac03f0069 0x5c116403f802e 0x72e507806e8393)))) (q (q (q (w 0x5c09d88070f11 0x14644038796839f 0x5c09d81cb039e 0x11e410341cf80de) (w 0x50c00b813b05c2 0x1bc09d81cf0072 0x9ec0e58271002e 0x2f61a080bc8073)) (q (w 0xde4048805f0105 0xdcc091854280bf 0x632041c50d07ba 0x1bc396852704ca) (w 0x47e18a811e8247 0x28605080bd0025 0x9c408f801701b1 0x9419880a1048e))) (q (q (w 0xe40418123006e 0xde132805f007e 0xdc2938b750e81 0x9ec03780170246) (w 0xe60f4807e806f 0x1fe39688d50e6d 0x2f629381f50e81 0x5c39185350031)) (q (w 0x1d2c23c8030823f 0x273a018c0170326 0x91c01881ff131a 0x9ec01b8271023e) (w 0x1600b80050063 0x54043807500d9 0x560028031002e 0xde00b80190e45))))) (q (q (q (q (w 0x14072831d0221 0x81c14a40878062 0x95c41a802f03b6 0x16c1388017005a) (w 0x2082043c087005f 0xdcc01880c50aae 0x147400a4087810e 0x5600b87230e62)) (q (w 0x14743a281f50f2d 0x5600b8015005a 0x21a016c47913b9 0xc40028095002a) (w 0xaba017c02f002b 0xfbc1458c7b08c2 0x284c2cc823b07e2 0x5c00a802f09a6))) (q (q (w 0x16018800504ca 0x560fa80550f2d 0x1e0a002c00504f5 0xccc047402f866a) (w 0x145c3a140318896 0x1409540558e8a 0x142e3872e810f 0x23ec3544087810e)) (q (w 0xcfc23084590186 0x5645a4805b018a 0x6202dc265010e 0x312043c01718e6) (w 0x15403e40c388c2 0x36202ac017000a 0x64c5e0407d8186 0x16c02a807d0e7a)))) (q (q (q (w 0x1d2c0028743007e 0x215c02c4055802e 0x71c1104059800a 0x13d203ec00510ae) (w 0x34435b40d9800a 0x36428b8c730186 0xfc02a805900fa 0xfa068c00500b6)) (q (w 0x36463980590186 0xe2435c40d9800a 0x1f402a80d90223 0x34c4410407d81a2) (w 0x112c16983c51892 0x6419f80c5000e 0x16402a8005002e 0x16c03e82650bce))) (q (q (w 0x30e0618110800f 0x179c00387970032 0xfc00b805900fa 0x38ec135400780aa) (w 0x1c02a821f000a 0x16c10f89f300fa 0xfa003c00700aa 0x21c3cb80550186)) (q (w 0x1402a8059000e 0x15600b836a800f 0x1faa02cc32d1421 0x27cc11181c300ee) (w 0x26340a48243057a 0xb8442b87770d2e 0x5c7228c1d1696 0x337c13282690072)))))) (q (q (q (q (q (w 0x16e003800500de 0x147c3df8479020d 0x2d2c170885700b6 0x140378e45183a) (w 0x13c391405b802e 0x1442b8007002e 0x5c04a8018809f 0xfc02d8007009e)) (q (w 0x1c04a803e809f 0xb426d406f80b6 0x5c03783971c82 0x13c02d8007000a) (w 0x11e40324005807e 0x1c34385871b0e42 0x2ea003c005002e 0x85c31c402d800a))) (q (q (w 0x1fac03a89f30206 0x1cb43a08789009f 0x53a02dc0170b16 0x13e4507813b009e) (w 0x13e2027c01700b6 0xd8a02dc04f0b3e 0xb84283827108f2 0x5c3a0872d0f12)) (q (w 0x16c6eb88f10b16 0x16e13d804f809e 0x1cc439b89831245 0x1be62586da80cb) (w 0x5b40c480e90045 0xdd4494847302d6 0x5c1b48c1300a2 0x137461185b28047)))) (q (q (q (w 0xaac0828461013e 0x62452640519562 0x22441f9839b00a2 0x8c071809b01ea) (w 0x3fc00b874b00de 0x27cc5f0868a8047 0x1d12011c0170046 0x19400b80231bf6)) (q (w 0x6dc10b81e51306 0xcc07f81d90026 0x1c01f804f00b6 0x205c5f086788047) (w 0x76404881dd00c6 0x1c019802300b6 0x2ec011c03f009e 0x42408d404f800a))) (q (q (w 0xa4405b81290206 0x11c011804f01fa 0x39419580ae80a3 0x13c13d803480b7) (w 0x201a011c0510046 0x2844ed86a7021e 0x9419887af08f2 0x1c44011802b0e42)) (q (w 0x1400b870d0e16 0x9ec02f80230106 0x37fc12e402b805a 0x8c01c86870e42) (w 0x1c6438580170e1a 0x8a015c02b000a 0x3e4198402d82e2 0x206c012c025153e))))) (q (q (q (q (w 0xcc393802d0122 0xac011803f0106 0x8c5618170805b 0x6da016c047005a) (w 0x4a01ac023065a 0x2d201cc0ff03b2 0x232c02c4047860a 0x57c0088253008e)) (q (w 0x9ec01a803900ea 0x8c016803f0066 0xedc509402d8056 0xfc269814501da) (w 0x8c015802d0252 0xae00b80b08047 0x9ec29980c500d1 0xb6002870b0046))) (q (q (w 0x1c841708dff19c5 0x33c438580170e1a 0x1401687190046 0x8c138846a805b) (w 0x1d042c581c8806b 0x11e1388039802e 0x5601182710029 0x54478858b0649)) (q (w 0x5601a80470046 0x87c39580750155 0x8c00b87230e62 0x11e00a827a806b) (w 0x1b2027c0170331 0x8c398851d006a 0x11a01ac047007e 0x39201ac03506be)))) (q (q (q (w 0x99c5948a8b06e6 0xfc023803504be 0xfe410d8194806b 0x11e0cd88a903fa) (w 0x5c39180cb1341 0x11c00b819302e6 0x141c23c836305c6 0x76440c80430e96)) (q (w 0x1d143a087430056 0x5c39186e10e7e 0x4cc01f803304e2 0xb401a80150046) (w 0xf4413182d88057 0x141c23c837107aa 0x1cac39787310e6e 0x14601f82710b26))) (q (q (w 0x228a02fc9f30f21 0x3c40b940638556 0x11c0cb80630d7e 0x1dfc37780430c02) (w 0xcf420982dd037a 0x357c011821f007e 0xfc019801706ba 0xc940ec80230266)) (q (w 0x144011821f00be 0xb401a80150056 0x17040e087968087 0x1440218dc10f16) (w 0x5401a80230056 0xae03a805a802b 0x802021c04f0029 0x2d84057819700ea))))))) (q (q (q (q (q (q (w 0x4cc01f82b11356 0xd400a80430046 0x16c044881a806b 0x1c9c39b89230592) (w 0x5401f802d0066 0x13a402d4047806a 0x13c6af833c809f 0xcc00b835d001e)) (q (w 0x10c0238023007e 0xb4164802d002a 0x5405f8035002a 0x1cb42c5807e802b) (w 0x9440b40358046 0x1a7c03a80f701ce 0x1e2429383110fd6 0x5c3a586ef0efe))) (q (q (w 0x8c05c802d0066 0x1d02021c03f002a 0x8a023c017098a 0x10c05e804703ea) (w 0x9c40118017006a 0xd466f84f8806b 0x1efc0f840438046 0x162c6eb872d0f12)) (q (w 0xd466f80470086 0x5404a82710046 0x10e13d8035807e 0x5ec17e8281013d) (w 0x367c023c3b90b62 0xc4436586890896 0x1c8c39586df19be 0x8c05c8737002e)))) (q (q (q (w 0x13e01f802d002a 0x11e5318a9f008d 0x13e0218035009d 0x1e4468280030d3d) (w 0xa4a028c74b102e 0x11c1ee88190006 0x10c05c804f03b2 0xb40198015006a)) (q (w 0xe00b8023007e 0x1d410b8e1d0135 0x5241ee817513e6 0x11c1ee80510006) (w 0x5c021804f03b2 0x2e401f802d0066 0x25401a80150046 0xe2001c03f002a))) (q (q (w 0x56003843f007a 0x8e00180170031 0xa9c3d1402d802a 0x54016825701a6) (w 0x1e13d8003000e 0x2e545c180ef0061 0x5c39e8da3002b 0x5c3a281870006)) (q (w 0x5c00c8003000e 0x1e00180071b9e 0x332016ce1f0e95 0x1c63980170032) (w 0x2cc14640078006 0xc600180548033 0x1c3401ac3210225 0x82201cc005002e))))) (q (q (q (q (w 0x8c01a8003000a 0x6201ac03f0072 0x1cf200cc2ab08c2 0x5c001803502fa) (w 0x1d9c14f80448073 0xe742058807057a 0xb8417487eb0292 0x14d40f084e3139e)) (q (w 0xc01c802304d2 0xc201ac03504e2 0xd46d980318046 0x6b426d40358006) (w 0x1438580370252 0x1c3201bc0070006 0xe60028017016e 0x54c09481ad0561))) (q (q (w 0x1401b80390052 0x232002c00709a6 0x15400240298042 0xde001803f006a) (w 0x1401b81210045 0xd401f8003002e 0xd4c1968006800b 0x8bc0184007800e)) (q (w 0xfc0018005000e 0x1615b8003806a 0xa003c5d10005 0xb340014017829a) (w 0xc60a580028047 0xa01ac2d10005 0x140e24037859e 0xe60868002800b)))) (q (q (q (w 0xa01ec2ed0005 0xbc4001403f858a 0x1162a780028087 0xa023c0c90005) (w 0x2ecc001404f97be 0x1560a3800280a3 0xa02fc1550005 0x2c0c001406382ba)) (q (w 0x1a60bf800280cb 0xa036c1830005 0x28c001406f830a 0x1f6143800280ef) (w 0xa03fc1a50005 0x4fc00140838352 0x26e0678002810f 0xa045c08b0005))) (q (q (w 0x6bc00140098012 0x28e0d980028143 0xa057ca3b0005 0x67c00140b1954a) (w 0x2d60c080028167 0xa22001c0dd0005 0x30410640938126 0x20e04183168173)) (q (w 0x2ee00388cf00a9 0x2a425283ed0105 0xd2041c0a3008a 0x24c0c780b103da) (w 0x1bc08180070106 0x234405a403587da 0xfb401a80550176 0x58a01ac045000e)))))) (q (q (q (q (q (w 0x20c01a80930172 0x1fa421a829d086a 0x17a01ac045006a 0x2f8434a405583ba) (w 0x8842c5878900aa 0x11c2cf806d094a 0xcbc1ee805880ab 0x2440fb4059804a)) (q (w 0x16472680a100bf 0x12941108033008e 0x1be041803500aa 0xcc050805f0c95) (w 0x154037858b00b2 0x40202ac083006a 0x9c21c4059808e 0x129403682210b16))) (q (q (w 0x20c023805504d2 0x1c44f483a0804f 0x192c01283e70a26 0x1a540f4807f0702) (w 0x10e46eb80871bce 0x11c01380590b16 0x11402a8083006a 0x8e0118112804b)) (q (w 0x1cf4364847d0e95 0x1d409240278e86 0xdec0b1403582ea 0xac41f4802480ab) (w 0x156639805480b3 0x11c02a804700b1 0x152a02cc04500ab 0x3244362405f8eae)))) (q (q (q (w 0x882036c71f0e42 0x35a43a5406f8722 0x1c8203fc75700e3 0x33ac038807f02ce) (w 0x1b240a0802680e3 0x1c840f7871280ff 0x282436c40838e32 0x21e3ce878f0ee2)) (q (w 0x246430846319f5 0xb6c001805f00d9 0x1c04d806900ee 0x3bc46288c08007) (w 0xf41ee80570f7a 0x31404e86f10a66 0x941588009067e 0x1bc16d8070800f))) (q (q (w 0xf4675837b000e 0xc01c8059006e 0x232c0308330800f 0x121c0d0842b0af2) (w 0x4b40d88ced025e 0x38406a83b30566 0x96401e86390616 0x9402c80af023a)) (q (w 0x2d3402b40098072 0x940b4809d036e 0x25c25b83ea807b 0x3406a81f7013e) (w 0x9641bb832d009e 0x44c01e8169007e 0xac400380250072 0x46a006c0590006))))) (q (q (q (q (w 0x199410b8277032e 0x1fc0418087052e 0xac41bd803d001a 0xc00380090482) (w 0xe02280590072 0x37c0bc40078046 0x13a431c400981ae 0x2740018007027a)) (q (w 0x11c158802500aa 0x2bc053824a801b 0x9c048805e8047 0x4f400484bd0046) (w 0xc431c811b19d6 0x68404180250272 0x18e409c808b0062 0x1541bd80070006))) (q (q (w 0x1b62004c00d008e 0x1e743c7877108fa 0x8e04180270cca 0x5c00981170069) (w 0x85c08e80230062 0x154023800d0012 0x1c001813d004a 0x2cc0894003808a)) (q (w 0x940018157000f 0x4a401c81908013 0xe01280030012 0x1c82004c58d0105) (w 0x4c2006c71b133e 0x8e67580098012 0x9e24283090215 0xdc027837712ad)))) (q (q (q (w 0xd601c80250086 0x3145e3844b05b1 0x14201ac035004a 0x11cc16c403d8086) (w 0x2a7c225807302da 0x3540218003013e 0x10c01b804f06ee 0xd40118039007a)) (q (w 0x24240134023808e 0x8c01280470562 0xc400b8012804f 0x129401380470012) (w 0x1c5be40098046 0xe40048117024a 0x4e2003c045004a 0xcb400f804f01ae))) (q (q (w 0x11415881bb1b32 0xc0038025008e 0xa446a880b6800f 0x1f401c811b042e) (w 0x1c01281290006 0xc02385028007 0xa003c4a50152 0x9fc0014009972e)) (q (w 0x4e0238ceb0b1a 0xc02382b1034d 0x1412009c0070026 0x1c4c158816506f6) (w 0x11c00687210b72 0x31400980070006 0x1e00380130a66 0x361e58015172d))))))))) (q (q (q (q (q (q (w 0x87c0428547172d 0x2be40da80da8027 0x1cf200ac7950372 0x4c093400d801a) (w 0x4c052802c802f 0x291433440139b9e 0xa44365806b0896 0x1cf43b98ceb0fba)) (q (w 0x4c3b58003014a 0x4e0238003000e 0x373c05280170019 0xc003801319d6) (w 0x12f403e400d808e 0x1ae404782ab0aaa 0x1de40e684190896 0x4c08286b88027))) (q (q (w 0x843bc81cd0832 0x1ba43bc8c071a52 0x1d1410c87970eda 0x23a009c003014a) (w 0x11842aa8105097a 0x5c05686b8802f 0x864009829100fa 0x1db437487790006)) (q (w 0x2ac05287450f2e 0x1d143bc80031b9e 0x5bc0464013814a 0x5dc57a86b90096) (w 0x4c01780810356 0x1de467580031b9e 0x1e2c3cb876d0dd2 0x1db43cb8745002a)))) (q (q (q (w 0x343bc86e90132 0xc6e78007014a 0x29f4250400d808e 0x85c11d88c88027) (w 0x65c2538283003e 0x23bc15884d31712 0xc0068007008e 0x56052844e801b)) (q (w 0x5bc0d181bf0405 0x86401480f30c52 0x4c00bc085172e 0x1e243f180190d6a) (w 0x375c2c586e50eea 0x11c132808509c2 0x23bc6758015022a 0x1c001800d008e))) (q (q (w 0xc8c3138048801b 0x62c10c8b0115f6 0x661478002802b 0x400d80050405) (w 0x31c57d80150c56 0x15dc17385d88003 0x4c2948000800b 0x2e5c0ba8d73000a)) (q (w 0x14a4257826509c6 0xf3c2f18003010a 0x1e743be86ed014a 0x741ab40018b0a) (w 0x5c580861901f6 0x1df4376879d095e 0xc13285290f1e 0x35cc2ec4005818e))))) (q (q (q (q (w 0x1e74002857705ce 0xe34001808502ea 0x16141e780010012 0x3405280190bc6) (w 0x4d2000c003000e 0x10ec001804711de 0x60008773001a 0x340018db30231)) (q (w 0x22434540018002 0x303c032888d1032 0x16c55e87450896 0x2943a08095018a) (w 0x2d82002c58b0066 0x4a004c003167e 0xac40028003043e 0x18f4032803a801b))) (q (q (w 0x16c55e8009181e 0x294001800d018a 0x58401582b10066 0x2540038001008e) (w 0x4dc03e40098002 0x1e0c3ee8291001b 0xc02382b1000a 0x400380330b16)) (q (w 0x2892002c1610012 0x19c587401387ca 0x50418786d1007e 0x34540ba80ef027a) (w 0x44c05280130d2a 0x5601980630c96 0xc3c368803f161d 0x34540ba80ef0282)))) (q (q (q (w 0x14c02680890d2a 0x2941558041002a 0xcc00180630c96 0x4c34a40158226) (w 0x54020807500f2 0x100c002800d0556 0x162c00480630c96 0x4019800302c2)) (q (w 0x11c0994005800e 0x404a80050006 0x1c0238cde800f 0x56c002c003000a) (w 0x3ac00284b30002 0x132422582f4800f 0x1e4455e80c50aea 0x11c1588cdf0f1e))) (q (q (w 0x148c2f380050002 0x60228003000e 0xc7c00040038016 0x1e18d8000800b) (w 0x2004c00f0001 0xc74000400b8022 0xc005805c801b 0x2437e400f8012)) (q (w 0x26ca004c00b0006 0x3bc0bc400b82a2 0x16003800502ee 0x1d3c03a807b0015) (w 0x3c00180010012 0x412280048007 0x400180048003 0x40ce80048003)))))) (w 0xd000e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h31 h45 h48 h79 h84 h86 h95 h107 h109 h112 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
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
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577354 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1154 u31 31) u151 151),Z2100,(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u15 Z317 15),Z1370,(R u48 Z2343 48),Z3896⟩,⟨Z546,(R (R (R Z1631 u16 16) u31 31) u160 160),(R Z2750 u119 119),Z4029⟩,⟨Z820,(R Z1904 u109 109),(R (R (R Z3016 u90 90) u114 114) u126 126),Z4153⟩⟩,⟨⟨(R u65 Z116 65),Z1192,(R u98 Z2157 98),Z3493⟩,⟨Z381,Z1412,(R (R Z2537 u81 81) u114 114),Z3918⟩,⟨Z599,(R u98 (R u65 Z1695 65) 98),(R u63 Z2820 63),(R Z4049 u126 126)⟩,⟨Z936,Z1955,(R Z3094 u188 188),Z936⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1235,(R (R u107 Z2217 107) u123 123),Z3613⟩,⟨Z406,Z1478,(R (R Z2641 u119 119) u123 123),Z3941⟩,⟨(R u45 (R u15 Z622 15) 45),(R u107 Z1790 107),(R Z2908 u119 119),Z4073⟩,⟨(R Z1044 u22 22),(R Z2009 u119 119),(R u63 Z3135 63),(R Z1044 u22 22)⟩⟩,⟨⟨Z275,(R u18 Z1299 18),(R u107 Z2259 107),Z3756⟩,⟨(R u65 Z452 65),Z1504,(R (R Z2699 u84 84) u114 114),Z3987⟩,⟨Z712,(R u98 Z1839 98),Z2955,Z4100⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2043,(R u63 Z3234 63),(R u86 (R u82 Z1108 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1161,(R u34 Z2119 34),Z3323⟩,⟨Z330,(R (R Z1390 u95 95) u123 123),(R (R (R Z2379 u109 109) u112 112) u126 126),Z3902⟩,⟨(R u107 Z558 107),(R Z1653 u95 95),Z2761,(R Z4033 u126 126)⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1916 34),(R u63 Z3025 63),(R Z4157 u126 126)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1205 u22 22),(R u98 Z2163 98),Z3506⟩,⟨Z394,Z1427,(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z606,(R u98 Z1732 98),(R u63 Z2826 63),Z4053⟩,⟨Z962,Z1968,Z3113,Z962⟩⟩,⟨⟨(R u1 Z211 1),Z1251,(R (R u107 Z2222 107) u123 123),Z3637⟩,⟨(R u1 Z420 1),Z1491,Z2647,Z3946⟩,⟨(R u45 (R u15 Z634 15) 45),Z1799,Z2912,Z4077⟩,⟨(R u86 Z1052 86),(R u48 Z2016 48),(R u63 Z3139 63),(R u86 Z1052 86)⟩⟩,⟨⟨Z282,Z1349,(R u45 Z2285 45),Z3799⟩,⟨Z498,Z1516,(R Z2721 u181 181),Z4009⟩,⟨Z720,Z1852,(R Z2959 u123 123),Z4108⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2056,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R u86 (R u82 Z1115 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3357⟩,⟨Z342,Z1394,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u176 176),Z3906⟩,⟨(R (R Z587 u16 16) u140 140),(R (R Z1657 u95 95) u128 128),(R u86 Z2789 86),Z4037⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),(R Z3042 u43 43),(R Z4161 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),Z1216,(R u107 Z2200 107),Z3546⟩,⟨Z398,(R (R Z1442 u84 84) u90 90),(R Z2615 u179 179),Z3928⟩,⟨Z611,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2869,Z4061⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z1984 u47 47) u167 167),(R (R Z3120 u123 123) u128 128),(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z1274,(R u48 Z2240 48),Z3670⟩,⟨(R u65 Z434 65),(R Z1495 u95 95),Z2673,Z3955⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1812 34),(R Z2935 u185 185),Z4092⟩,⟨(R u86 Z1059 86),(R u48 Z2025 48),(R u127 Z3165 127),(R u86 Z1059 86)⟩⟩,⟨⟨(R u86 Z289 86),Z1357,(R (R (R u45 Z2302 45) u47 47) u173 173),Z3847⟩,⟨(R u15 Z513 15),(R u86 Z1534 86),Z2732,Z4017⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1875,(R Z2964 u123 123),Z4112⟩,⟨(R u86 Z1126 86),(R Z2062 u112 112),(R u63 Z3266 63),(R u86 Z1126 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1187,(R u98 Z2148 98),Z3428⟩,⟨(R Z350 u79 79),Z1404,Z2511,Z3914⟩,⟨Z595,(R u34 (R u1 Z1669 1) 34),(R u63 Z2811 63),Z4045⟩,⟨Z922,(R u98 Z1943 98),Z3081,Z4165⟩⟩,⟨⟨Z172,(R u86 Z1223 86),(R u107 Z2207 107),Z3561⟩,⟨Z402,(R (R Z1469 u31 31) u157 157),Z2623,Z3936⟩,⟨Z616,Z1778,Z2901,Z4065⟩,⟨(R u18 Z972 18),Z1993,(R u63 Z3125 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1285 u81 81) u90 90),(R u107 Z2252 107),Z3706⟩,⟨(R u65 Z446 65),(R Z1499 u95 95),Z2690,Z3959⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1829 98),Z2945,Z4096⟩,⟨Z1069,(R u48 Z2031 48),(R Z3200 u190 190),Z1069⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1364 u31 31) u155 155),(R u48 (R u45 Z2332 45) 48),Z3854⟩,⟨(R u15 Z529 15),Z1617,Z2746,Z4021⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1894,Z2989,Z4145⟩,⟨Z1139,(R u45 Z2083 45),(R u63 (R u48 Z3270 48) 63),Z1139⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1155 u31 31) u151 151),(R u107 Z2106 107),Z3317⟩,⟨(R u15 Z318 15),Z1375,(R u48 Z2345 48),Z3898⟩,⟨(R u107 Z547 107),Z1643,(R Z2752 u119 119),Z4030⟩,⟨(R (R Z825 u79 79) u112 112),Z1905,(R (R (R Z3017 u90 90) u114 114) u126 126),Z4154⟩⟩,⟨⟨(R u65 Z117 65),Z1199,(R u98 Z2158 98),Z3495⟩,⟨Z384,Z1413,(R (R Z2538 u81 81) u114 114),Z3920⟩,⟨Z603,(R u34 (R Z1729 u2 2) 34),(R u63 Z2821 63),Z4050⟩,⟨Z941,Z1958,(R Z3096 u188 188),Z941⟩⟩,⟨⟨Z194,Z1236,(R (R u107 Z2219 107) u123 123),Z3632⟩,⟨(R u1 Z408 1),Z1479,(R (R Z2642 u119 119) u123 123),Z3943⟩,⟨(R u45 Z628 45),Z1791,(R (R Z2909 u119 119) u128 128),Z4074⟩,⟨(R Z1046 u22 22),(R Z2010 u119 119),(R u63 (R u45 Z3136 45) 63),(R Z1046 u22 22)⟩⟩,⟨⟨(R u86 Z276 86),(R u18 Z1306 18),Z2265,Z3765⟩,⟨Z455,Z1507,Z2700,Z3993⟩,⟨Z713,(R u98 Z1840 98),Z2956,(R Z4101 u126 126)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2044,(R u63 Z3237 63),(R u86 (R u82 Z1109 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1167,(R u34 Z2122 34),Z3325⟩,⟨Z332,(R Z1391 u123 123),(R u127 (R u107 Z2425 107) 127),Z3903⟩,⟨(R Z559 u79 79),(R (R Z1654 u95 95) u128 128),(R Z2776 u22 22),Z4034⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),(R u63 Z3029 63),Z4158⟩⟩,⟨⟨(R u65 Z127 65),(R u86 Z1210 86),Z2166,Z3517⟩,⟨Z395,Z1430,(R u34 (R u18 Z2560 18) 34),Z3925⟩,⟨Z607,(R u98 Z1735 98),Z2859,Z4057⟩,⟨Z963,(R (R Z1979 u47 47) u167 167),Z3117,Z963⟩⟩,⟨⟨(R u1 Z212 1),Z1256,Z2223,Z3639⟩,⟨(R u1 Z421 1),Z1492,Z2652,Z3948⟩,⟨Z650,(R u34 Z1801 34),Z2922,(R Z4078 u126 126)⟩,⟨(R u86 Z1053 86),(R u48 Z2019 48),(R u63 (R u45 Z3140 45) 63),(R u86 Z1053 86)⟩⟩,⟨⟨(R u86 Z283 86),Z1350,(R (R (R u45 Z2297 45) u47 47) u173 173),Z3813⟩,⟨(R (R Z509 u66 66) u90 90),(R Z1525 u22 22),(R Z2722 u181 181),Z4011⟩,⟨Z721,(R u45 Z1854 45),(R Z2960 u123 123),Z4109⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z2058 u112 112),(R u127 Z3255 127),(R u86 (R u82 Z1119 82) 86)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1180 u95 95) u119 119),(R u34 Z2132 34),Z3422⟩,⟨Z345,Z1399,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u176 176),Z3910⟩,⟨(R (R Z588 u16 16) u140 140),(R u34 (R u1 Z1663 1) 34),(R u86 Z2795 86),Z4038⟩,⟨(R u18 Z887 18),(R u98 Z1937 98),Z3071,Z4162⟩⟩,⟨⟨Z139,Z1217,(R u107 Z2201 107),Z3553⟩,⟨Z399,(R (R Z1444 u84 84) u90 90),(R Z2616 u179 179),Z3932⟩,⟨Z613,Z1746,Z2875,Z4062⟩,⟨(R (R Z967 u81 81) u84 84),Z1985,(R Z3121 u123 123),(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z231 65),Z1277,(R u48 Z2241 48),Z3691⟩,⟨(R u65 Z437 65),(R Z1496 u95 95),Z2678,Z3956⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1826 98),(R Z2938 u185 185),Z4093⟩,⟨Z1063,(R u48 Z2026 48),(R (R Z3175 u109 109) u126 126),Z1063⟩⟩,⟨⟨(R u86 Z293 86),Z1361,Z2329,Z3848⟩,⟨(R u15 Z517 15),(R u86 Z1540 86),Z2733,Z4018⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1881,Z2965,(R Z4113 u126 126)⟩,⟨Z1129,(R Z2063 u112 112),(R u63 (R u48 Z3267 48) 63),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1189,(R u98 Z2151 98),Z3488⟩,⟨(R Z351 u79 79),Z1406,Z2512,Z3915⟩,⟨Z596,(R u98 (R u65 Z1689 65) 98),(R u63 Z2814 63),Z4046⟩,⟨Z924,(R u98 Z1944 98),Z3087,(R Z4166 u126 126)⟩⟩,⟨⟨Z174,(R u86 Z1224 86),(R u107 Z2209 107),Z3582⟩,⟨Z403,(R (R Z1470 u31 31) u157 157),Z2624,Z3937⟩,⟨Z617,(R u107 Z1780 107),Z2904,Z4066⟩,⟨Z1023,(R Z2005 u119 119),(R u63 Z3126 63),Z1023⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1286 u81 81) u90 90),(R u107 Z2253 107),Z3725⟩,⟨(R u65 Z447 65),Z1500,(R (R Z2695 u84 84) u114 114),(R Z3960 u126 126)⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1836 98),Z2946,Z4097⟩,⟨(R Z1075 u81 81),Z2034,(R Z3201 u190 190),(R Z1075 u81 81)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1366 u31 31) u155 155),(R u48 (R u45 Z2333 45) 48),Z3866⟩,⟨(R Z536 u43 43),(R (R Z1628 u31 31) u160 160),(R Z2747 u119 119),Z4022⟩,⟨Z814,(R Z1899 u109 109),Z2990,Z4147⟩,⟨(R (R Z1150 u31 31) u151 151),(R Z2088 u43 43),(R u63 Z3271 63),(R (R Z1150 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1156,(R Z2115 u109 109),Z3318⟩,⟨(R u15 Z320 15),Z1381,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3900⟩,⟨(R u107 Z548 107),Z1644,Z2753,Z4031⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1906 34),(R u63 Z3019 63),Z4155⟩⟩,⟨⟨(R u65 Z118 65),Z1200,(R u98 Z2160 98),Z3496⟩,⟨Z386,Z1418,(R (R Z2539 u81 81) u114 114),Z3922⟩,⟨Z604,(R u98 Z1730 98),(R u63 Z2823 63),Z4051⟩,⟨Z960,Z1961,Z3111,Z960⟩⟩,⟨⟨(R u1 Z206 1),Z1239,(R (R u107 Z2220 107) u123 123),Z3633⟩,⟨(R u1 Z411 1),Z1480,(R (R Z2645 u119 119) u123 123),Z3944⟩,⟨(R u45 (R u15 Z631 15) 45),(R u107 Z1792 107),(R (R Z2910 u119 119) u128 128),Z4075⟩,⟨(R Z1048 u22 22),Z2011,(R u63 Z3137 63),(R Z1048 u22 22)⟩⟩,⟨⟨Z277,Z1341,Z2269,Z3773⟩,⟨Z463,Z1510,Z2703,Z4005⟩,⟨Z718,(R u98 Z1841 98),Z2957,(R Z4102 u126 126)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2047,(R u63 Z3238 63),(R u86 (R u82 Z1113 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1176 u95 95),(R u34 Z2125 34),Z3327⟩,⟨Z333,(R (R Z1392 u95 95) u123 123),(R (R u48 (R Z2456 u47 47) 48) u176 176),Z3904⟩,⟨Z565,(R (R Z1655 u95 95) u128 128),Z2782,Z4035⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1918 34),(R u63 Z3031 63),Z4159⟩⟩,⟨⟨(R u65 Z128 65),(R u86 Z1211 86),(R u107 Z2197 107),Z3521⟩,⟨Z396,Z1439,(R u34 (R u18 Z2561 18) 34),Z3926⟩,⟨Z608,(R u98 Z1736 98),Z2862,Z4059⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z1982 u47 47) u167 167),(R (R Z3118 u123 123) u128 128),(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z221 65),Z1259,(R u48 Z2235 48),Z3641⟩,⟨(R u1 Z424 1),Z1493,Z2655,Z3949⟩,⟨Z652,(R u34 Z1802 34),(R Z2933 u185 185),Z4079⟩,⟨(R u86 Z1057 86),(R u48 Z2020 48),(R u127 Z3161 127),(R u86 Z1057 86)⟩⟩,⟨⟨(R u86 Z287 86),Z1351,(R (R (R u45 Z2299 45) u47 47) u173 173),Z3816⟩,⟨(R (R Z510 u66 66) u90 90),(R u86 Z1528 86),(R Z2724 u181 181),Z4013⟩,⟨Z722,(R u45 Z1866 45),(R Z2961 u123 123),Z4110⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z2059 u112 112),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u86 (R u82 Z1120 82) 86)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1181 u95 95) u119 119),(R u34 Z2135 34),Z3424⟩,⟨(R Z347 u79 79),Z1400,Z2488,Z3912⟩,⟨(R (R Z590 u16 16) u140 140),(R u34 (R u1 Z1666 1) 34),(R (R Z2800 u114 114) u126 126),Z4042⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z1938 98),Z3074,Z4163⟩⟩,⟨⟨Z141,Z1218,(R u107 Z2203 107),Z3559⟩,⟨Z400,(R (R Z1446 u84 84) u90 90),(R Z2619 u179 179),Z3934⟩,⟨Z614,(R Z1770 u43 43),Z2897,Z4063⟩,⟨(R Z969 u81 81),Z1988,(R (R Z3122 u123 123) u128 128),(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),Z1280,(R u48 Z2242 48),Z3697⟩,⟨(R u65 Z440 65),(R Z1497 u95 95),Z2679,Z3957⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1827 98),Z2943,Z4094⟩,⟨Z1064,(R u48 Z2028 48),(R Z3198 u190 190),Z1064⟩⟩,⟨⟨Z300,(R (R Z1362 u31 31) u155 155),(R u48 (R u45 Z2330 45) 48),Z3849⟩,⟨(R u15 Z518 15),(R (R Z1549 u90 90) u126 126),Z2743,Z4019⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1882,Z2966,Z4141⟩,⟨Z1132,Z2064,(R u63 Z3268 63),Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1190,(R u98 Z2152 98),Z3489⟩,⟨(R Z352 u79 79),Z1407,Z2513,Z3916⟩,⟨Z597,(R u98 (R u65 Z1692 65) 98),(R u63 Z2815 63),Z4047⟩,⟨Z934,(R u98 Z1948 98),(R Z3092 u188 188),(R Z4167 u126 126)⟩⟩,⟨⟨Z185,Z1228,(R u107 Z2211 107),Z3602⟩,⟨Z404,(R (R Z1471 u31 31) u157 157),Z2630,Z3938⟩,⟨Z618,(R u107 Z1781 107),(R (R Z2906 u119 119) u128 128),Z4067⟩,⟨Z1038,(R Z2007 u119 119),(R u63 (R u45 Z3127 45) 63),Z1038⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1290 18),(R u107 Z2257 107),Z3726⟩,⟨(R u65 Z449 65),Z1501,(R (R Z2696 u84 84) u114 114),Z3983⟩,⟨Z701,(R u98 Z1837 98),Z2947,Z4098⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2040,(R u63 Z3232 63),(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1367 u31 31) u155 155),(R u45 Z2339 45),Z3868⟩,⟨Z541,(R (R (R Z1629 u16 16) u31 31) u160 160),(R Z2748 u119 119),Z4026⟩,⟨Z815,(R Z1900 u109 109),Z2994,Z4149⟩,⟨(R (R Z1151 u31 31) u151 151),(R u107 Z2093 107),(R u63 (R u48 Z3272 48) 63),(R (R Z1151 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1158,Z2117,Z3319⟩,⟨Z329,(R (R Z1389 u95 95) u123 123),(R (R (R Z2378 u109 109) u112 112) u126 126),Z3901⟩,⟨(R u107 Z554 107),Z1649,Z2755,Z4032⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1910 34),(R u63 Z3023 63),Z4156⟩⟩,⟨⟨(R u65 Z125 65),Z1202,(R u98 Z2161 98),Z3498⟩,⟨Z388,Z1426,(R u34 (R u18 Z2551 18) 34),Z3923⟩,⟨Z605,(R u98 Z1731 98),(R u63 Z2824 63),Z4052⟩,⟨Z961,Z1962,Z3112,Z961⟩⟩,⟨⟨(R u1 Z207 1),Z1248,(R (R u107 Z2221 107) u123 123),Z3635⟩,⟨(R u1 Z417 1),Z1490,(R (R Z2646 u119 119) u123 123),Z3945⟩,⟨(R u45 (R u15 Z633 15) 45),Z1795,(R Z2911 u128 128),Z4076⟩,⟨(R u86 Z1051 86),(R u48 Z2013 48),(R u63 (R u45 Z3138 45) 63),(R u86 Z1051 86)⟩⟩,⟨⟨(R u86 Z281 86),Z1344,(R Z2275 u112 112),Z3774⟩,⟨Z486,Z1513,Z2716,Z4007⟩,⟨Z719,Z1850,Z2958,Z4106⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2053,(R u63 Z3241 63),(R u86 (R u82 Z1114 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),Z3328⟩,⟨Z336,(R (R Z1393 u95 95) u123 123),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u176 176),Z3905⟩,⟨Z575,(R (R Z1656 u95 95) u128 128),(R u86 Z2783 86),Z4036⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),(R u63 Z3036 63),Z4160⟩⟩,⟨⟨(R u65 Z129 65),(R u86 Z1212 86),(R u107 Z2198 107),Z3525⟩,⟨Z397,(R (R Z1441 u84 84) u90 90),Z2594,Z3927⟩,⟨Z610,(R u98 Z1739 98),Z2863,Z4060⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z1983 u47 47) u167 167),(R (R Z3119 u123 123) u128 128),(R (R Z965 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z225 65),Z1273,(R u48 Z2236 48),Z3642⟩,⟨(R u1 Z426 1),(R Z1494 u95 95),Z2656,Z3953⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1810 34),(R Z2934 u185 185),Z4080⟩,⟨(R u86 Z1058 86),Z2021,(R u127 Z3163 127),(R u86 Z1058 86)⟩⟩,⟨⟨Z288,Z1356,(R (R (R u45 Z2300 45) u47 47) u173 173),Z3823⟩,⟨Z512,Z1529,(R Z2726 u181 181),(R Z4015 u126 126)⟩,⟨Z723,(R u45 Z1867 45),(R Z2962 u123 123),Z4111⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z2061 u112 112),(R u63 Z3265 63),(R u86 (R u82 Z1121 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1182,(R u98 Z2145 98),Z3427⟩,⟨(R Z348 u79 79),Z1401,Z2499,Z3913⟩,⟨Z594,(R u34 (R u1 Z1668 1) 34),(R u63 Z2808 63),Z4044⟩,⟨Z917,(R u98 Z1942 98),Z3075,(R Z4164 u126 126)⟩⟩,⟨⟨(R Z164 u2 2),(R u86 Z1222 86),(R u107 Z2205 107),Z3560⟩,⟨Z401,Z1447,(R Z2620 u179 179),Z3935⟩,⟨Z615,(R u107 Z1777 107),Z2898,(R Z4064 u126 126)⟩,⟨(R u18 Z971 18),Z1991,Z3124,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1282 u81 81) u90 90),(R Z2247 u43 43),Z3703⟩,⟨(R u65 Z443 65),Z1498,Z2681,Z3958⟩,⟨Z671,(R u98 Z1828 98),Z2944,Z4095⟩,⟨Z1065,(R u48 Z2029 48),(R Z3199 u190 190),Z1065⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1363 u31 31) u155 155),(R u48 (R u45 Z2331 45) 48),Z3850⟩,⟨(R u15 Z524 15),Z1606,Z2744,Z4020⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1888,Z2972,Z4143⟩,⟨Z1135,(R u45 Z2070 45),(R u63 Z3269 63),Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1191,(R u98 Z2154 98),Z3491⟩,⟨Z353,Z1411,Z2525,(R Z3917 u126 126)⟩,⟨Z598,(R u98 (R u65 Z1694 65) 98),(R u63 Z2817 63),Z4048⟩,⟨Z935,(R u98 Z1949 98),(R Z3093 u188 188),Z935⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z1233 u84 84),(R u107 Z2214 107),Z3604⟩,⟨Z405,(R (R Z1473 u31 31) u157 157),Z2636,(R Z3939 u126 126)⟩,⟨(R u15 Z621 15),(R u107 Z1789 107),(R (R Z2907 u119 119) u128 128),Z4071⟩,⟨Z1039,(R Z2008 u119 119),(R u63 Z3128 63),Z1039⟩⟩,⟨⟨Z244,(R u18 Z1297 18),(R u107 Z2258 107),Z3729⟩,⟨(R u65 Z450 65),Z1503,(R (R Z2697 u84 84) u114 114),Z3985⟩,⟨Z711,(R u98 Z1838 98),Z2948,Z4099⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2041,(R u63 Z3233 63),(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u15 Z315 15),Z1369,(R u48 Z2341 48),Z3895⟩,⟨(R u107 Z542 107),(R (R (R Z1630 u16 16) u31 31) u160 160),(R Z2749 u119 119),Z4028⟩,⟨Z817,(R Z1903 u109 109),(R (R (R Z3013 u90 90) u114 114) u126 126),(R Z4151 u126 126)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u107 Z2094 107),(R u63 Z3273 63),(R (R Z1153 u31 31) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
