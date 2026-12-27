import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2540917 : Store4 := (node (node (node (node (node (lf 286739) (lf 15906250925) (lf 118211661586583) (lf 9663963152)) (node (lf 385039) (lf 1482805) (lf 128108608643239) (lf 16241279011)) (node (lf 85232590957988797898440714) (lf 32989308665898) (lf 884840) (lf 136353804124246)) (node (lf 127005875314855) (lf 13490512009) (lf 3211529) (lf 127005875314855))) (node (node (lf 4765048839) (lf 792729753094504590) (lf 1794139) (lf 10469212184)) (node (lf 1812127763) (lf 30239992635415) (lf 66527500755017) (lf 133052584837166)) (node (lf 86321998758028) (lf 68723570860077) (lf 2007157) (lf 16644874360)) (node (lf 7046832169) (lf 128656552321162) (lf 3309867) (lf 7046832169))) (node (node (lf 5033287691) (lf 106114751783085) (lf 1024077) (lf 16912449560)) (node (lf 1237015) (lf 35737953558581) (lf 58830449360938) (lf 119859250413626)) (node (lf 1368227) (lf 12953452704) (lf 9298262528114529304756) (lf 1368227)) (node (lf 58827831877675) (lf 4966629390) (lf 3162439) (lf 58827831877675))) (node (node (lf 112711552835723) (lf 63225878437907) (lf 860261) (lf 11677319203)) (node (lf 117657878806662) (lf 136901614297269) (lf 7315742797) (lf 136352327729216)) (node (lf 1026919682631073954) (lf 6912925767) (lf 16980541676) (lf 1026919682631073954)) (node (lf 129204361715851) (lf 120410953375891) (lf 3309923) (lf 129204361715851)))) (node (node (node (lf 1335431) (lf 26941189316623) (lf 118211594469526) (lf 102264245534736)) (node (lf 95667176464522) (lf 4094107701) (lf 131407143526567) (lf 16912449571)) (node (lf 120407060603019) (lf 102816351084699) (lf 1990771) (lf 126458467762266)) (node (lf 127005338427527) (lf 1044949476249747592) (lf 3244315) (lf 127005338427527))) (node (node (lf 11208351879) (lf 1071953480082833550) (lf 50033282596890) (lf 12214255640)) (node (lf 5570256915) (lf 30790016876566) (lf 108807751456828358694338600) (lf 105565330604086)) (node (lf 213014) (lf 35738221912093) (lf 68727597867061) (lf 133056342933606)) (node (lf 12416524455) (lf 893005) (lf 3309875) (lf 12416524455))) (node (node (lf 10403029131) (lf 106114751783057) (lf 14967070935) (lf 102265050841116)) (node (lf 5838675991) (lf 66524816023607) (lf 130307900137643) (lf 128655343566906)) (node (lf 434211) (lf 680003) (lf 8121032761) (lf 434211)) (node (lf 58827831861259) (lf 1728595) (lf 3244363) (lf 58827831861259))) (node (node (lf 112711552966797) (lf 102816619602099) (lf 1908965) (lf 12482723875)) (node (lf 3825410071) (lf 136902151184565) (lf 8389500973) (lf 1876035)) (node (lf 56628540153895) (lf 127008023060679) (lf 16980541676) (lf 56628540153895)) (node (lf 8633913990596238000266) (lf 981902380739747986) (lf 3342697) (lf 8633913990596238000266)))) (node (node (node (lf 89070240874630) (lf 25841342136334) (lf 991319) (lf 119856431841296)) (node (lf 88520417992845) (lf 12148170901) (lf 1071984270166999206) (lf 105564793733166)) (node (lf 837755303000948874) (lf 12550750362) (lf 63228495937586) (lf 138553095848026)) (node (lf 8486285992611741450374) (lf 7181393995) (lf 3309861) (lf 8486285992611741450374))) (node (node (lf 13356032135) (lf 3288719405) (lf 999919527894007962) (lf 14362001432)) (node (lf 12013723795) (lf 101717107859607) (lf 1117020816129425576) (lf 15369420854)) (node (lf 106113677893777) (lf 95509714830349899516968988) (lf 139104933028083) (lf 136355146301546)) (node (lf 15637815465) (lf 15906513101) (lf 3277117) (lf 15637815465))) (node (node (lf 13624270987) (lf 864788446778294416) (lf 106993846205060452603936802) (lf 119857237147676)) (node (lf 47832446984211) (lf 66524816023605) (lf 129207851638955) (lf 12885450816)) (node (lf 1417379) (lf 1745097) (lf 136905574121656) (lf 1417379)) (node (lf 102816082665643) (lf 12470404365078690807826) (lf 3293523) (lf 102816082665643))) (node (node (lf 1140973579) (lf 133603213615283) (lf 57731273482311) (lf 14362001443)) (node (lf 1946378251) (lf 1116994424628740264) (lf 139104127393965) (lf 16643981379)) (node (lf 56628540137479) (lf 117661167575174) (lf 3187075) (lf 56628540137479)) (node (lf 7315234859) (lf 16443416725) (lf 3285391) (lf 7315234859)))) (node (node (node (lf 2617368583) (lf 131403519221927) (lf 598041) (lf 128652524994576)) (node (lf 7674638247921714299016) (lf 16443154581) (lf 1908841) (lf 11677769774)) (node (lf 4093878299) (lf 35738222026797) (lf 134156727894226) (lf 15705350250)) (node (lf 3825541159) (lf 129207314784459) (lf 3309863) (lf 3825541159))) (node (node (lf 109962438189190) (lf 3288719377) (lf 999919527894007962) (lf 15435874328)) (node (lf 14161436819) (lf 101167352135830) (lf 59930565173323) (lf 136351656640566)) (node (lf 319523) (lf 4362567728) (lf 139104664576181) (lf 138555109113976)) (node (lf 8560118009301034123400) (lf 5033746447) (lf 3195205) (lf 8560118009301034123400))) (node (node (lf 7453250302387237781643) (lf 63225878454323) (lf 1089997568963535010) (lf 128653330300956)) (node (lf 84023517546404981246148614) (lf 66524816023577) (lf 1062978719843958954) (lf 15369502784)) (node (lf 1876137) (lf 125358554317000) (lf 2072701) (lf 1876137)) (node (lf 129205167038635) (lf 133605092925651) (lf 3244381) (lf 129205167038635))) (node (node (lf 3154239499) (lf 133603213598867) (lf 57181517660198) (lf 1876003)) (node (lf 6107127827) (lf 33539064487979) (lf 16040943791) (lf 15369683030)) (node (lf 100617059377319) (lf 7047028807) (lf 3285391) (lf 100617059377319)) (node (lf 11879686315) (lf 47834326425623) (lf 3252619) (lf 11879686315))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 122609976533143) (lf 10939924496)) (node (lf 96216999387275) (lf 3825639475) (lf 131407277777095) (lf 16241680498)) (node (lf 102814874558611) (lf 32989308665882) (lf 7248609328) (lf 138552827412566)) (node (lf 127004935774343) (lf 15638077641) (lf 3178773) (lf 127004935774343))) (node (node (lf 10134560903) (lf 1071953480082866342) (lf 6107586635) (lf 286744)) (node (lf 3422740499) (lf 252231819058266134) (lf 66527500754985) (lf 136351119769646)) (node (lf 87971467526284) (lf 68723570860061) (lf 68727597867123) (lf 16912449637)) (node (lf 7046897705) (lf 128657491845258) (lf 3326251) (lf 7046897705))) (node (node (lf 2885902347) (lf 97318524526737) (lf 630813) (lf 10469269532)) (node (lf 1677910035) (lf 66524279136309) (lf 131407546245323) (lf 12483076154)) (node (lf 1400995) (lf 106115221553312) (lf 9298276040562678857908) (lf 1400995)) (node (lf 32438747488267) (lf 14027423944) (lf 3342663) (lf 32438747488267))) (node (node (lf 95118293082253) (lf 92484965266054652776169490) (lf 893029) (lf 11678277678)) (node (lf 117659959222418) (lf 106115288719529) (lf 7315742765) (lf 138551351017536)) (node (lf 1368103) (lf 5839052807) (lf 16980541676) (lf 1368103)) (node (lf 129205167022219) (lf 133605092909203) (lf 3342691) (lf 129205167022219)))) (node (node (node (lf 1204363) (lf 26391433527334) (lf 122060220711062) (lf 105562780467216)) (node (lf 95667176464518) (lf 7852204085) (lf 127008828350631) (lf 16912769148)) (node (lf 120409073885339) (lf 102816283967642) (lf 63779392733266) (lf 128657491050586)) (node (lf 127005875298439) (lf 1663051) (lf 3178789) (lf 127005875298439))) (node (node (lf 13355835527) (lf 1071952929991475342) (lf 122610245066955) (lf 12482723864)) (node (lf 5570453523) (lf 30239925518358) (lf 136904835915977) (lf 117659958689846)) (node (lf 213006) (lf 68723839311917) (lf 13724918087124272316468) (lf 136354877866086)) (node (lf 15637749927) (lf 14027432139) (lf 3326259) (lf 15637749927))) (node (node (lf 13624254603) (lf 106114751766673) (lf 14967062742) (lf 105563585773596)) (node (lf 47832447000599) (lf 66524279136297) (lf 131407411962059) (lf 133053390143546)) (node (lf 434221) (lf 811075) (lf 66528238960696) (lf 434221)) (node (lf 90067113590792198824411146) (lf 63228026216531) (lf 3342667) (lf 90067113590792198824411146))) (node (node (lf 918828891648401546) (lf 100617462112403) (lf 1941733) (lf 12483584058)) (node (lf 252215324504653832) (lf 136902151184553) (lf 110016824868412175078228012) (lf 15435874371)) (node (lf 30239724199943) (lf 118210990497927) (lf 1958111) (lf 30239724199943)) (node (lf 1417261) (lf 1089988771796639890) (lf 3178861) (lf 1417261)))) (node (node (node (lf 1105927) (lf 97318524510375) (lf 712729) (lf 9664503824)) (node (lf 114909770817679) (lf 16443154611) (lf 1044962122311188646) (lf 11677491246)) (node (lf 981870491076804746) (lf 102816283967642) (lf 134706483716307) (lf 15435874405)) (node (lf 8486322021408760414342) (lf 6107521035) (lf 3326245) (lf 8486322021408760414342))) (node (node (lf 7305658333200028598407) (lf 35737416622121) (lf 122060489244826) (lf 14630469656)) (node (lf 14161207443) (lf 100617327796375) (lf 1049465172316979368) (lf 126456051843126)) (node (lf 10805805200) (lf 1581121) (lf 136905641320661) (lf 138554169589866)) (node (lf 12416524425) (lf 14027432077) (lf 3309885) (lf 12416524425))) (node (node (lf 11476885643) (lf 1466419) (lf 106994141352965631956762658) (lf 10469810204)) (node (lf 3691175943) (lf 66524279119897) (lf 1071986469458690250) (lf 117660629778496)) (node (lf 1482915) (lf 1745101) (lf 16712106168) (lf 1482915)) (node (lf 96218878664843) (lf 12470512451469747699730) (lf 3342675) (lf 96218878664843))) (node (node (lf 1140973575) (lf 102816619585683) (lf 57731273482279) (lf 14362632278)) (node (lf 3959660571) (lf 1116998273120780456) (lf 1067481769849749676) (lf 16912449603)) (node (lf 88858040197222780681601030) (lf 126457260597382) (lf 3195139) (lf 88858040197222780681601030)) (node (lf 4094042157) (lf 1761367) (lf 3178869) (lf 4094042157)))) (node (node (node (lf 4764852231) (lf 96218744414351) (lf 991257) (lf 133050571571216)) (node (lf 7674638256168252850316) (lf 1499191) (lf 8121032807) (lf 15369355310)) (node (lf 720662262378037388) (lf 35738222026781) (lf 134156727894194) (lf 16241279077)) (node (lf 7046766631) (lf 120410282221707) (lf 3326247) (lf 7046766631))) (node (node (lf 1138699) (lf 4362477613) (lf 745549) (lf 15704342552)) (node (lf 7748434236364146507923) (lf 101167352037526) (lf 59380809351242) (lf 138550679928886)) (node (lf 352291) (lf 4362534960) (lf 139104933028053) (lf 352291)) (node (lf 1400875) (lf 606278) (lf 3227973) (lf 1400875))) (node (node (lf 86321394720907) (lf 32439284424723) (lf 1089999767986790562) (lf 133051376877596)) (node (lf 118209782145171) (lf 66524279021593) (lf 1071985919098699946) (lf 126456722931776)) (node (lf 1482925) (lf 1630279) (lf 8389566573) (lf 1482925)) (node (lf 129204227498123) (lf 118211795902611) (lf 3342685) (lf 129204227498123))) (node (node (lf 122891) (lf 6863008549520194945170) (lf 57181517430822) (lf 15435874339)) (node (lf 3959644171) (lf 33539064487963) (lf 16040911023) (lf 126458199326806)) (node (lf 96218610196615) (lf 860233) (lf 3293443) (lf 96218610196615)) (node (lf 11611234445) (lf 47834259308566) (lf 3187075) (lf 11611234445))))) (node (node (node (node (lf 1138823) (lf 1062946280693907596) (lf 122060220809414) (lf 95667175669776)) (node (lf 96216999387271) (lf 4094074931) (lf 131407277777063) (lf 16643981347)) (node (lf 120407060603027) (lf 32989308600346) (lf 884784) (lf 14630559834)) (node (lf 100617059360903) (lf 14027399305) (lf 3162391) (lf 100617059360903))) (node (node (lf 11208302727) (lf 8781442908838841073806) (lf 6107521051) (lf 1335320)) (node (lf 5570224147) (lf 30790016974886) (lf 8121032777) (lf 138550143057966)) (node (lf 1812127759) (lf 35738221977629) (lf 66528306159669) (lf 16913309820)) (node (lf 3837174995301750325256) (lf 1679437) (lf 3162419) (lf 3837174995301750325256))) (node (node (lf 5033385995) (lf 106114751783081) (lf 1024029) (lf 95667980976156)) (node (lf 1677910023) (lf 35737953558569) (lf 131407546245291) (lf 15369453626)) (node (lf 1466531) (lf 581699) (lf 2039929) (lf 1466531)) (node (lf 58827831894059) (lf 14027423888) (lf 3162443) (lf 58827831894059))) (node (node (lf 112710479126669) (lf 92487031301390908245950482) (lf 958565) (lf 12214255651)) (node (lf 117659959222406) (lf 136902151184567) (lf 68726792478765) (lf 14362001475)) (node (lf 30239724216359) (lf 6912794631) (lf 2072820) (lf 30239724216359)) (node (lf 6862972516324592599178) (lf 133605361344659) (lf 3211625) (lf 6862972516324592599178)))) (node (node (node (lf 1335435) (lf 26391433527310) (lf 999917328870719638) (lf 9664225296)) (node (lf 1187857) (lf 7852236853) (lf 131407143297191) (lf 100067235512366)) (node (lf 120409073868947) (lf 12550815914) (lf 63779392733234) (lf 133055537627226)) (node (lf 6715398561535624495238) (lf 6107537483) (lf 3227941) (lf 6715398561535624495238))) (node (node (lf 11208417415) (lf 1450033) (lf 122610245066907) (lf 12885426200)) (node (lf 12013707411) (lf 101717107957927) (lf 136904835915945) (lf 119858981978166)) (node (lf 180238) (lf 68723839311901) (lf 13724936101522781798452) (lf 138553901154406)) (node (lf 12416589993) (lf 15906480331) (lf 3211577) (lf 12416589993))) (node (node (lf 10403045515) (lf 106114751733905) (lf 1859683) (lf 10469531676)) (node (lf 3691175955) (lf 66524279136281) (lf 131407411962027) (lf 136351925076026)) (node (lf 10773348927599370633250) (lf 1459221259950293058) (lf 136905641238713) (lf 10773348927599370633250)) (node (lf 90068884478223274941366282) (lf 50033618214931) (lf 3162451) (lf 90068884478223274941366282))) (node (node (lf 918828892453707914) (lf 133602945179827) (lf 2007269) (lf 12885426211)) (node (lf 1269787) (lf 864792845495992488) (lf 139104127639757) (lf 15704342595)) (node (lf 56628540203047) (lf 127008023044231) (lf 1949918) (lf 56628540203047)) (node (lf 3288703019) (lf 1089990970819895442) (lf 3244397) (lf 3288703019)))) (node (node (node (lf 1006706695) (lf 131403519221931) (lf 8120885273) (lf 15369109520)) (node (lf 114910844559501) (lf 12416622741) (lf 1071984270166769830) (lf 117659421818926)) (node (lf 981886983751221386) (lf 102816283967642) (lf 134706483716275) (lf 15436914790)) (node (lf 1384489) (lf 7181262859) (lf 3162407) (lf 1384489))) (node (node (lf 9740205143287027277830) (lf 3288719401) (lf 122060489179290) (lf 827416)) (node (lf 12013756563) (lf 828762948696850582) (lf 1117020815994978472) (lf 128655075131446)) (node (lf 12886220956) (lf 35738222010417) (lf 136905641320629) (lf 136355683172466)) (node (lf 15637881001) (lf 15906480269) (lf 3350935) (lf 15637881001))) (node (node (lf 13624369291) (lf 32439284441139) (lf 133606435250403) (lf 15369207836)) (node (lf 5838659591) (lf 35737953443865) (lf 1071986469458690218) (lf 119859653066816)) (node (lf 1417385) (lf 1876173) (lf 136905574121656) (lf 1417385)) (node (lf 129204361732267) (lf 12470512453668770955282) (lf 3211609) (lf 129204361732267))) (node (node (lf 3154255887) (lf 133603213631667) (lf 56631493189671) (lf 14630469667)) (node (lf 6107144219) (lf 1116998273120764072) (lf 1135037413527748780) (lf 119861129461846)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 3227907) (lf 88859811084653856798556166)) (node (lf 7315267629) (lf 5839151175) (lf 3309941) (lf 7315267629)))) (node (node (node (lf 2617434119) (lf 131403384971431) (lf 8120770585) (lf 136349106503696)) (node (lf 7674638256168252850312) (lf 31339772796951) (lf 7047274569) (lf 126455514972206)) (node (lf 87971467575444) (lf 68723839311931) (lf 134156727763122) (lf 16242221170)) (node (lf 3825606697) (lf 129207314768011) (lf 3162411) (lf 3825606697))) (node (node (lf 1812062219) (lf 4362477609) (lf 1024091) (lf 16241279000)) (node (lf 1243022086335799314) (lf 100617260679318) (lf 59380809351210) (lf 105565599039546)) (node (lf 417827) (lf 12953518256) (lf 139104933028021) (lf 417827)) (node (lf 32438747504683) (lf 606222) (lf 3293509) (lf 32438747504683))) (node (node (lf 95117487743115) (lf 63225878470707) (lf 1876069) (lf 136349911810076)) (node (lf 118209782145159) (lf 94300641405253634983526424) (lf 1941613) (lf 128655746220096)) (node (lf 1876141) (lf 5839069255) (lf 8389500989) (lf 1876141)) (node (lf 102816082649227) (lf 133605361361107) (lf 3318163) (lf 102816082649227))) (node (node (lf 3154239495) (lf 8929043885775664726162) (lf 56631426072614) (lf 15436374118)) (node (lf 6107127819) (lf 33539064422427) (lf 131407344877742) (lf 128657222615126)) (node (lf 127005338443943) (lf 14027399367) (lf 3326211) (lf 127005338443943)) (node (lf 15906218155) (lf 122609976631495) (lf 3219847) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 1433647) (lf 122060220809366) (lf 100065222246416)) (node (lf 79174434898054) (lf 7852171315) (lf 128108608413863) (lf 16644333688)) (node (lf 102814874558603) (lf 32438948806682) (lf 852016) (lf 15369715802)) (node (lf 127005875364007) (lf 15638012041) (lf 3211543) (lf 127005875364007))) (node (node (lf 10134610055) (lf 1071953480082866318) (lf 50033349713947) (lf 11677319192)) (node (lf 3422773267) (lf 30790016974870) (lf 8121032745) (lf 102266795671606)) (node (lf 1745010702) (lf 68723839311925) (lf 68727329415221) (lf 128658296356966)) (node (lf 11879653543) (lf 630859) (lf 3277107) (lf 11879653543))) (node (node (lf 9597722763) (lf 97318524493969) (lf 1567320846086275100) (lf 100066027552796)) (node (lf 3691192343) (lf 35737953558553) (lf 130307900334251) (lf 126456320278586)) (node (lf 1859747) (lf 614467) (lf 8121131113) (lf 1859747)) (node (lf 58827026554891) (lf 14027391120) (lf 3195211) (lf 58827026554891))) (node (node (lf 112711552868493) (lf 92487031319405306755432466) (lf 1876195) (lf 12215148598)) (node (lf 1677910025) (lf 136901614297257) (lf 8389501005) (lf 14630469699)) (node (lf 56628003282983) (lf 98531217821732469624815622) (lf 2072812) (lf 56628003282983)) (node (lf 8633859947400709554314) (lf 1089990970954121427) (lf 3309929) (lf 8633859947400709554314)))) (node (node (node (lf 1335443) (lf 26391433494542) (lf 712777) (lf 117657408552976)) (node (lf 26389420032008) (lf 12416622771) (lf 1071984270166999238) (lf 102266258800686)) (node (lf 120409073868939) (lf 12550815898) (lf 63779392602162) (lf 136354072559706)) (node (lf 8486322024707362447522) (lf 7181279307) (lf 3260709) (lf 8486322024707362447522))) (node (node (lf 13355901063) (lf 35737416622125) (lf 122060489244874) (lf 548888)) (node (lf 10403111059) (lf 101717107957911) (lf 136904835670185) (lf 12214640694)) (node (lf 1745010702) (lf 95509714816837451367415836) (lf 13724936103172250566708) (lf 133056611369066)) (node (lf 11879653513) (lf 13758980237) (lf 3178813) (lf 11879653513))) (node (node (lf 11476787339) (lf 797232803100295312) (lf 63229100089443) (lf 117658213859356)) (node (lf 5838659603) (lf 35737953542169) (lf 131407411765419) (lf 138550948364346)) (node (lf 1384611) (lf 1679561) (lf 16712106216) (lf 1384611)) (node (lf 90068884532266470469812234) (lf 63227757748243) (lf 3277139) (lf 90068884532266470469812234))) (node (node (lf 1171471) (lf 102816485367955) (lf 1892455) (lf 12886237248)) (node (lf 1946378259) (lf 1116998273120780468) (lf 139104127639725) (lf 16241279043)) (node (lf 56628003266567) (lf 126458200129735) (lf 3162371) (lf 56628003266567)) (node (lf 4094009387) (lf 16443416787) (lf 3309933) (lf 4094009387)))) (node (node (node (lf 1543626759) (lf 97318524477583) (lf 991305) (lf 126453501706256)) (node (lf 6493974569610265067656) (lf 16443187381) (lf 1071983720075411622) (lf 119858445107246)) (node (lf 1286173) (lf 35738222026805) (lf 134706483585203) (lf 15704342629)) (node (lf 3288670247) (lf 99740291233316286277107722) (lf 3211559) (lf 3288670247))) (node (node (lf 92918464454791) (lf 4362477615) (lf 120410617757850) (lf 1875992)) (node (lf 14161240211) (lf 101167352135846) (lf 1925227) (lf 133053121708086)) (node (lf 12886220944) (lf 4362567736) (lf 139104664576213) (lf 138554706460786)) (node (lf 15637749897) (lf 1062963875027697804) (lf 3178821) (lf 15637749897))) (node (node (lf 13624500363) (lf 63225610018867) (lf 1053968771944571042) (lf 126454307012636)) (node (lf 5838921751) (lf 66524816023593) (lf 1071986469458493610) (lf 12885729344)) (node (lf 1482921) (lf 1876181) (lf 16712007864) (lf 1482921)) (node (lf 102815948431499) (lf 120410953392339) (lf 3178845) (lf 102815948431499))) (node (node (lf 139279) (lf 133602945163411) (lf 57181517660230) (lf 14631067738)) (node (lf 3959644179) (lf 1531963) (lf 16040943847) (lf 14362124374)) (node (lf 88859811120682653817520134) (lf 598087) (lf 3260675) (lf 88859811120682653817520134)) (node (lf 7315365933) (lf 5839052823) (lf 3342709) (lf 7315365933)))) (node (node (node (lf 4764917767) (lf 131403384971407) (lf 1549304248285069336) (lf 138548129792016)) (node (lf 1204243) (lf 31339772698647) (lf 7047274537) (lf 128654538260526)) (node (lf 87971467575436) (lf 68723570860085) (lf 133605831098546) (lf 16643981413)) (node (lf 3288670217) (lf 119860459298954) (lf 3244331) (lf 3288670217))) (node (node (lf 2885804043) (lf 4362477585) (lf 745501) (lf 16643981336)) (node (lf 116560313360530) (lf 1515577) (lf 59380809154602) (lf 117660227125306)) (node (lf 811043) (lf 12953518240) (lf 9150688575524852891828) (lf 811043)) (node (lf 58827026571307) (lf 573454) (lf 3342661) (lf 58827026571307))) (node (node (lf 95118293049483) (lf 63225610002451) (lf 827491) (lf 138548935098396)) (node (lf 100065692762246) (lf 106115288719541) (lf 8389501035) (lf 133053792796736)) (node (lf 1876149) (lf 6912811079) (lf 68727262249020) (lf 1876149)) (node (lf 129205167055019) (lf 133605361377491) (lf 3162467) (lf 129205167055019))) (node (node (lf 122887) (lf 8929061900174174208146) (lf 128108608643271) (lf 15704342563)) (node (lf 6107389979) (lf 32439015923739) (lf 7315726385) (lf 133055269191766)) (node (lf 100616656707719) (lf 15638012103) (lf 3350935) (lf 100616656707719)) (node (lf 11879686285) (lf 122609976631447) (lf 9663873040) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13aa39dc3df0809 0x8fc348473d88c6 0x8dc305473f8472 0x13aa302c73f0c0a) (w 0x118c280850703ea 0xd141a584768e7f 0x4e409f84788e83 0x1d1620d86388e87)) (q (w 0x3fc09447478936 0x1d2e38786cd0e93 0xc3a3a2c7450e55 0x3fc363474d81da) (w 0x6a415c474f8e12 0x1d4e20d86308ea3 0x12d23aac2bf0571 0x3fc09547578356))) (q (q (w 0x16ec2fc85ec8eb3 0x8aa275c34d09d6 0x5b410545ed83be 0x1d760dd83108eb7) (w 0xcea3afc2750619 0xbd415c4761846e 0xcdc18d86508ec7 0x1d9e0e2820c8ecb)) (q (w 0x1da635f84110d99 0xcec3b5c5490a0d 0x51413c80108edb 0x162c2fd85a48edf) (w 0xa922d2c14d04ca 0xa5c2a147718592 0x14a418f855e8ee7 0x1dde1be840a8eeb)))) (q (q (q (w 0x1de6113805109ad 0x4b23a6c74d0255 0xa3c13d477b818e 0x1dfe0fe85628efb) (w 0x12423c0c31d066d 0x19cc0084783830e 0x41408480108f0b 0x423c3c66b0d82)) (q (w 0x40c08386778cee 0x423c3c7870216 0x19ac008466f8cde 0xd342bf85be8cd7) (w 0x11b42b047898b26 0x199c008478b88d6 0x1e3612083408ccf 0x1ae23c7c1870579))) (q (q (w 0x1e4e35587918822 0x169a3cac1ab02c1 0x15e62c782670af2 0x19ce37c867302c1) (w 0x5823cbc5b70699 0x164a345c7250d16 0x8aa2bfc14d0afe 0x14c42a94593809a)) (q (w 0xcf40fc830c8f33 0x11b429a87948f37 0x1e560a085530aae 0x1e76233846d0a35) (w 0x1e7e18780530619 0xaf23d0c3e1080d 0x88a3d1c141028a 0x113c31c47a583be))))) (q (q (q (q (w 0x1ea6298851a8f4f 0x153a3d5c45509a9 0x13ec24a47ad8a62 0x61c11547af830e) (w 0xc7418d865e8f63 0x1ed619683388f67 0xc4223dc49b08f5 0x164e2b581dd0b26)) (q (w 0x42331c6630021 0x11b428c47a38f46 0x5040c847b788ce 0x1ee6134830c8323) (w 0x1eee234846d0aa1 0xbbe179815705dd 0xbce0aa815b05e1 0x1ef6356816d0e11))) (q (q (w 0x15ba3dfc28f061d 0xc2c587c18bf6 0x6fc0e387c3829a 0x1f160e28210837f) (w 0x1f1e39882c90db9 0xa3e4c2c70c61 0x143a2b7c5710ade 0x7e40f445718a46)) (q (w 0x1f363e483368f97 0x1f3e16382c90c7d 0x1a8a0c7c141031d 0x11623e8c6cd038a) (w 0x136a22cc14708ce 0xa923e9c05300aa 0x14426d47d588e6 0xb2419d47d7809e)))) (q (q (q (w 0x1f6e11c85068fb3 0x15923eec5210ac1 0xf8421c47df8a42 0x17ec2c547e1821a) (w 0x15923f1c14d0b9a 0x13743ee47e58526 0x43421947e78a16 0x1fae0d382268fd3)) (q (w 0x159a3f6c25d0605 0x17ec2e647ef89ba 0x17123f8c5b70b9b 0x14ec2b247f38bf6) (w 0x1fde11685048feb 0x1fe61c0837f0371 0x10e23fdc2cd0dc1 0x137c28247fd87be))) (q (q (w 0xc8e191864a8fff 0x200601680310819 0xbd2401c2530579 0xa5c2a0480582aa) (w 0x1b72403c54f0aae 0x12ea404c6db089e 0x14842a747e78fce 0x6d4259480b8932)) (q (w 0x8aa406c54f0aa6 0x6a40c8480f83c2 0x42408c2bd0572 0x1f042db46258c4a) (w 0x115a3e0c34d0006 0x1f0a409c4fb09f2 0x4240ac25504b6 0x6b4178414f829e)))))) (q (q (q (q (q (w 0x201a40bc341067e 0xc5240cc54f08da 0x1e240a6481b84ea 0x158629885608f13) (w 0xaf222bc46708ad 0x9d4187481d84ea 0x20861ef8406903f 0x154a411c4af0a9d)) (q (w 0x532412c54f036a 0x13dc3d545798af2 0x209e06481288f57 0x1162414c2750a3d) (w 0xe4c3e0448b8916 0x1541d0438d871a 0x14fa1c9c433085e 0x1442415c2930a2e))) (q (q (w 0x12ea416c4c105fe 0x74c0b0482f89be 0x20c60c4817d0022 0x4a2419c2930619) (w 0xf5c1cf483581e6 0x1fac115483786b2 0x20e6040812a8fd7 0x146a41dc4ed09a5)) (q (w 0x1274280483d84ea 0x123c24c8500907f 0x210e21e86a49083 0x189a40dc1e31035) (w 0x4b2413c0ed104e 0xdcc204484580de 0x212620d8626908f 0x1a8a2dfc5bf0699)))) (q (q (q (w 0x126c23b48499092 0x189e20986269097 0x101a426c1e30edd 0x1a52427c405005e) (w 0x12642ab48518c4e 0x21561b9840490a7 0xb9c2ab4857909e 0x216e016819090b3)) (q (w 0xada42ec2b70572 0x55c42d485f8f2a 0x214242dc2b70572 0x35c09448618892) (w 0x21960d682ba90c7 0xae2433c2e3056d 0x6a42ab48698166 0x21b6256849110d7))) (q (q (w 0x15b2437c1810921 0x16ec1a6487189ee 0x123c3ab84968b77 0x21ce07f83068eaf) (w 0x12ca43ac35b0811 0x9b428e48778356 0x1041cb48798a6a 0x17ec1dd83bf0b8a)) (q (w 0xd322dbc34d0b6e 0xa4c2a145bd8b7a 0xaea2e2c5190a3e 0x7d427548019002) (w 0x1fc63f8834c90f7 0xe7a43ec0d7054d 0x21fe26a84d300ae 0xeea440c3610775))))) (q (q (q (q (w 0x1dc09648838716 0x221e03b812a910b 0x102c444c35b077d 0x4b4446c0c11117) (w 0x2246163833a911f 0x224e15c802d056d 0x154a44ac055073d 0x51c22b489785ca)) (q (w 0x9fe0a2827e88af 0x14fa0c6c1410319 0x11b42a0453f88da 0x116e0a3845a8a83) (w 0x79213ec14504f9 0x50c0f441e58286 0x79e0a181e683d3 0x9ea0c9c1410325))) (q (q (w 0x11b43b9427b828a 0x150e23685428ee7 0x12c2279c46b09e5 0x11a425944b188d2) (w 0x12d623484b48967 0x1df227ac46b09e9 0x11243fe477d828a 0x1f2e0a187ca8ffb)) (q (w 0x20aa409c1471025 0x4ec0e6482b88da 0x14b6232852c839b 0xe5a1b3c34506cd) (w 0x4ec0e74397868e 0x12a623084a8839f 0x14aa297c4650a5d 0x4f4133452b88ca)))) (q (q (q (w 0x99609e826484cf 0x5ca131c13d04c5 0xd241ea41738272 0xf461a483d087ab) (w 0x72a1e9c34907a5 0x4e40bb41cb8276 0x5d609c817482ef 0x1142229c13f08a5)) (q (w 0x4f42d24451827e 0x20c60a188308b4b 0xe320dfc13b037d 0x15ec001438d868e) (w 0x15f62be80028af7 0xa2b9c5730005 0x15dc00145758aea 0x15de2c5814c8007))) (q (q (w 0x5322c5c58d0299 0x16440a6458d8b1e 0xd362dc834c829b 0x17022c7c5fb0bbd) (w 0x17ec2c245918bf6 0x16562fd85948b0b 0x171a2cec5fb0b39 0x17f42b945b98bfa)) (q (w 0xd362fe834c8ae7 0x162a2bac5f90ae9 0x17e42dd458b8bf2 0xe2f880028b77) (w 0x17422c6c5f10b19 0x17742bd45c18bba 0x16f62ee85bc8af7 0x168a2cdc5b50b35))))))) (q (q (q (q (q (q (w 0x16d42d545a38b6a 0x15f62da857c8b57 0x420a0c1410021 0x51c008415382a6) (w 0x50e0a18010828f 0x420a2c1450021 0x19f4008415182a2 0x171e34180108b6b)) (q (w 0x422e8c6870021 0x240b040118c06 0x3600681608013 0x114a007c00f02c1) (w 0xd2c22841618696 0x58622f816088a3 0x116a228c45f08a1 0x119c409445388ce))) (q (q (w 0x17761f7882a88b7 0x152a2efc2af0ef9 0x140c2af85f1866a 0x17ee05c851a8bf3) (w 0x17f600680090289 0x17ee28c85fb07d1 0x10a2301c0c7054d 0x1a0e07f867d8722)) (q (w 0x79a343c31b066d 0x2cc408481380a6 0x2dc187482b800e 0x226e2bd85a89133) (w 0x227628d83ef0a3d 0x15f244fc82f0d3d 0x228609680d5019e 0x1f02451c32b0afd)))) (q (q (q (w 0x174a1aec36306ba 0x2433143638afa 0xef2452c00d001e 0x94c3aa48a780ee) (w 0x1a3e085868e8eab 0x10ca454c1a7056d 0x22b607688ab8792 0x4a2457c36d0819)) (q (w 0x2541a048b1818e 0x13743fb4095823e 0x22ce0608128823f 0x142a45ac0290281) (w 0x16f42f348b78a42 0x22ee067838c9173 0x101c42780af0cc5 0x22f6217843300aa))) (q (q (w 0x139c3c448bf87ae 0x137c28048c189d2 0x231607684349187 0xe2c21748c78716) (w 0x232e1e484069193 0xa9a466c31d0671 0x2e441548cf84ba 0x3b4129830e9057)) (q (w 0x229634d88a491a3 0xd9a3f8c7f107a5 0x6742a543678036 0xfb2469c4a70a0e) (w 0x2ce20584050166 0xc3a46ac07f0af9 0xda424748d78526 0xef41b383ba91b3))))) (q (q (q (q (w 0x13dc22a84d286cf 0x14dc1ec851891b7 0x237e29c851a91bb 0x15f2470c3a70775) (w 0xefc1dd8041002e 0x23961d683a091c7 0x111a473c1310681 0xf422ecc5bb0bb2)) (q (w 0x23a6286850b0156 0x198a475c4490ad9 0x10bc21a83e10212 0x1041cb48ed8892) (w 0x22ba477c3bf0776 0xea443d48af81ba 0x126c43dc5010a0e 0x23ce1ad840a91e3))) (q (q (w 0x23d61d483a70975 0x22f622483df1179 0xeea2f4c57f0bd1 0x1124202835b1192) (w 0x125c1bf84909193 0x150c3b9885a91ef 0x23e6085830e90b7 0x1f0247dc36d0815)) (q (w 0x23f6095807b0886 0xc4247fc36b06b1 0x240e0f18901820e 0x241621a80b707d5) (w 0x152a483c0ff0851 0x2e444c490989fe 0x242e27385009133 0x143a465c0c11195)))) (q (q (q (w 0xe2c21a490d8792 0x24461d08434921f 0x17da489c275056d 0x68425449158afe) (w 0x24662908550922f 0x162e2c5859f0399 0x103c1b083a70b6d 0x984287491b9102)) (q (w 0x22e645c84a8923b 0x14140d0837b0882 0xb9419e491f8a02 0xf241c587e69243) (w 0x9fa3f3c433086a 0x248e15e82bb051e 0x24961e780cf07f5 0x15ba48dc4b71235))) (q (q (w 0x1a343cb850f04be 0xf8433180dd0ab6 0x1ec202840b0792 0x249e1ad836506be) (w 0x114447783f50a15 0x156c3cb858f0fe6 0xfd648f84e7081e 0x23ea2adc4ab11b1)) (q (w 0x1a641fa48d981ba 0x1a9425b85450d26 0x112434a884908de 0xfd6350869710e2) (w 0x23ee34986991235 0xe741de89270775 0x198434986990716 0x1914182868e924f)))))) (q (q (q (q (q (w 0x6ec07684450aba 0x1374493843509b2 0x201c24c85011216 0x22fc35086a50d36) (w 0x1a5c47d86951092 0x13661fa869d08b2 0x15d42e4844111dd 0x1a4c1df807b00fe)) (q (w 0xd8449284b70cc2 0x136434b84490d2a 0x1a9435083f50d3a 0x13662a0855287eb) (w 0x159a347c905085d 0x218443848fb89de 0x249e2768358920b 0x126423888b70a9d))) (q (q (w 0xd7c20283c910f6 0x1a641c583bb06b6 0x20fa43dc4b70d26 0x16ec2f5837b0e7e) (w 0x238447785c90fe6 0x4a4060840b06b6 0x1a5443d843501da 0x12dc34986991236)) (q (w 0x218442486970ab2 0x1a84482869d0d2e 0x4b21fac3f50d2e 0x22e2047c08f01ce) (w 0x41421940e78342 0x23b41cd866307c2 0x137c48f45bb8892 0x1514349869908de)))) (q (q (q (w 0x1726352869f1092 0x72c29382590a19 0x198434c85a30afe 0x14140f6849f0b7e) (w 0xe3c41f84bd0a02 0x1a6444f84df072a 0x1a7434f844f0d26 0xfd435086a50b92)) (q (w 0xe2c41384368b93 0x148428583c91102 0xd8423b84990a9e 0x142c40584768bd7) (w 0x101c20583c906b6 0x1f9c07681290182 0x21242f586950892 0x14022f5c69d089e))) (q (q (w 0x1cfe24c86a58fde 0xb40d482b10319 0x23f2158c40b0926 0x191412f80ed06f6) (w 0x16ec34684350a02 0xd6415e838b0972 0xda424684010776 0x94c158835b06da)) (q (w 0x15b4290850b0a1e 0xf2439f85570a9e 0x22fc44788c900fe 0x1a6434d88510892) (w 0x114c2e486610d26 0x1a8434b83f50d3e 0x1a7c35085eb1092 0xac634b85c907ea))))) (q (q (q (q (w 0xfd629e82e10aa1 0x1592200c3991075 0x13b42b345bb8a7a 0xc4405a827c8b93) (w 0xe2c34745eb861a 0x1fc2be85ca8c8b 0x24941df88ef00f6 0x16740e5473f86c2)) (q (w 0x210c15847f38aee 0x209e13982bc9017 0xb842a9483b81b6 0x21ee134830e90c3) (w 0xd6244fc0ed0251 0x6a424a83690b92 0x14f445284ad0aae 0x1a6c3fa88fb0aca))) (q (q (w 0x202c313869509ee 0xb9c45246279092 0x140424c855707ea 0x21621fac4dd09de) (w 0x1f5428648b9895a 0x8ec19b814d050a 0x155c15f82eb0d22 0x140434685bd0932)) (q (w 0x13741fa883f0a0a 0x65433086930d32 0x148429e88a50ace 0x212421d88fb0aca) (w 0x1a7435082b11016 0x55c2a043f58c4e 0x1fbc25d46278966 0x39a330c69d089e)))) (q (q (q (w 0xeec282850106f2 0x1514349869909ba 0x198421d856708de 0xfd434f83910d42) (w 0x39e424880b0562 0xc32158c53510c1 0x147a1bcc27503b2 0x13742b143f587ca)) (q (w 0x14d4138851c8cc3 0x1a5c45e88508d1b 0x1592349c0e71086 0x39c34986978a62) (w 0x9d442e40e79092 0x1a6600280de8d27 0x203234ec0ed0255 0x14ba34fc3510a76))) (q (q (w 0xa1e2858511050e 0x15523eac7f506b1 0x202e2908555857e 0x210e09580f11141) (w 0x212611d823d0afd 0x2146251816908f1 0x140a430c0d70259 0x22f619e8499045a)) (q (w 0xcfa45fc131067d 0x36c20348c985ca 0x14cc28c48ed87c6 0x9e418a43d987b2) (w 0x24160e484c091fb 0x141a48dc35309e5 0x1dbc187491f8936 0x24ae29e85529253)))))))) (q (q (q (q (q (q (q (w 0x1592496c53d0ac5 0xe44453492f8a72 0x24ce17585569263 0x220249ac22d0679) (w 0x126428349378716 0x15dc2ce81ce9273 0x191c22286ba9277 0x24fe0ee8310927b)) (q (w 0xc524a0c2d90d71 0x115426d431583be 0x25160dd82269287 0x15f24a3c3910d59) (w 0xcda4a4c0f701f6 0x15da4a5c2d1064e 0x15ea117c22f0466 0xcda4a6c0f901fa))) (q (q (w 0x199a4a7c317059e 0x2546358800f001a 0x25424a9c10b0621 0x21411449518012) (w 0x255e064862892ab 0x122a4acc1df0621 0x1f2c115448b8a12 0x2dc21747cb8452)) (q (w 0x5f4248495b886a 0x13541d6839e92bb 0x1ac44a8439f89b6 0x257e125834092a3) (w 0x159a4b0c279061d 0x14d428d49638402 0x5f4111496584e2 0xc4405a830c92cf)))) (q (q (q (w 0x25ae07a812a92d3 0x10e24b6c163041d 0x189c406496f815e 0x2c40a24627900e) (w 0x1464149827a900f 0x13942af49718a3e 0x25ce1ef851e89cb 0xf7c28c82930a3d)) (q (w 0x25de0f787c292eb 0xf7c4ba827b0a3d 0x25e611f88cc92eb 0xaea4bdc3a10861) (w 0x504115497d830e 0x6ac0c6497f8286 0xda44c0c48f092e 0x6a413f82b89307))) (q (q (w 0x2616491819102ae 0x5be0b781670f85 0xa924c3c7bb0e41 0xdfc205498984ba) (w 0xa401584969317 0x263e291854a931b 0x140a4c8c2530ae1 0x1fbc25f49938932)) (q (w 0x265e0b1820a932b 0x266612a831f0601 0x200a4cdc4f10acd 0x165c0bb480382c6) (w 0x113c386499d8ae6 0x2686227850c933f 0x10ae261842b0ad9 0x268e26a83ad09b5))))) (q (q (q (q (w 0x4b24d2c361077d 0x5b410749a78102 0x225644a83109353 0x268c1ac83dd09b6) (w 0x209414785fd03b2 0x146c05c85530efa 0xf7628c854f08d2 0x10ae28c842b0bf5)) (q (w 0xd4421583df1129 0x268c26d84d507ba 0xa3c2fe877d03b2 0x153c23488250aa6) (w 0xf7628d85190172 0x3b4215c83901cd 0x76427c877d0622 0x154c14785fd0efa))) (q (q (w 0x146c28c80b9104a 0xf761ee854f08d2 0xc022fdc4dd0a01 0x13e4407477d863a) (w 0x72c2bd85a0901f 0x186c12486de912b 0x3400485c69357 0x90400449ad8e3a)) (q (w 0x9042fe49af848a 0x2433549b1848a 0x88a4d9c6c5001a 0x3400481430282) (w 0x26de2b58392936b 0x89c111804d1169 0x26ce00789b2916b 0x26d24dcc9691169)))) (q (q (q (w 0x26e418849b5801e 0x19ba4ddc1d11373 0x1b64004800d001e 0x146c44e8772937b) (w 0x27061c886d4937f 0x1b4a1b8c8f706e1 0x12424e1c6db06c2 0x6a411149c588aa)) (q (w 0x7543e549c7835a 0x13bc26a49c98456 0x273627c81d51397 0xc324e7c1d10621) (w 0x6a411049d1851e 0x10fc32f49d3835a 0x116c28d49d5887a 0x197420d862093af))) (q (q (w 0x1c3c20d863293b3 0x277627d856c93b7 0xeea4efc43f0c91 0xe441de49e18722) (w 0x27961f1840693c7 0xe7a4f3c1850579 0x13dc24a49e989f2 0x27b613e830e93d7)) (q (w 0x27b24f7c1d70621 0x111438849ed8f7e 0x1aca4f8c9d50ca2 0xecc03649f3889e) (w 0x1592036c097013a 0x77c4f443b3852e 0x17b627c85ec93d3 0x37a4fac2eb0685)))))) (q (q (q (q (q (w 0x8a24fbc407109e 0x25524fcc98d0312 0xe0c1e149fb82f6 0xb411443c38762) (w 0x27fe2b589fd804e 0x280615d82b7100e 0x15041a888770aad 0x42421a48778aa6)) (q (w 0xd3c1e34a03873a 0x14c18743c5878a 0x88a1e3c2931066 0x28162b581fd0402) (w 0x281e114804f03d1 0x6b40d48155138e 0x282e24d85029413 0xcf2506c0550221))) (q (q (w 0x1c1b94a0f85d6 0x12f2508c3ed0166 0x12b42484a13838a 0x285e2248406942b) (w 0xada50cc0550229 0x113c23e4a1b85ca 0x287e1728556943b 0x288620884130c7d)) (q (w 0x288e12282e30685 0xa4c28b80b904fd 0x289e27c856c944b 0x288651087530e01) (w 0xada514c3910e65 0x13ec3d84a2b8526 0x15b410c833c8f63 0x10141bf8856945b)))) (q (q (q (w 0x28c6209863a945f 0xcf2519c4130c79 0x90419e4a359362 0x28e60278222946f) (w 0xaec15b80b104fd 0x6ec03782209477 0x1de60f08778947b 0x1aa51cca390451)) (q (w 0x48c2b38049076a 0x6ac114406b823a 0xdfc2ab4a3f8362 0x155c5104a41880a) (w 0x115c0be89b49487 0x11a42a74a4588ce 0x7744034a4788da 0x1412524c30f0622))) (q (q (w 0x255c3554a4b8fde 0x1cee224873a92af 0x17f23a9c4110ea5 0x13ec4b345fd801e) (w 0x279e06e89e692cf 0x17123bcc4f90ef1 0xd243f845c58f6e 0xd5e1ab869e8fe3)) (q (w 0x101a34fc13b1129 0x13e44db4895804e 0x230623188c0936f 0x22a0b7c13902dd) (w 0x392044c089000a 0x252045c0e3000e 0x7f427940958262 0x39636289b281c7))))) (q (q (q (q (w 0x26ce44e85430a35 0x18aa526c1851245 0x29463538a4f818e 0x11e2330c6610a09) (w 0xb7c19e4a53889e 0x28e40fe81e894ab 0x29544da4a578446 0xd54235887e94b3)) (q (w 0x1c0a52dc46706ab 0x1cb252ec64f088a 0xdcc2054a5f86c2 0x298e01382ba94c3) (w 0x9dc4de81d302a1 0x23dc25a4a6584da 0x126c39c44b58922 0x15c0f24a678e5a))) (q (q (w 0x12a2534c4d509a6 0xa4c15c45e98bd2 0x14d42a94a6b8aa2 0x13544d184f494db) (w 0x1c9c24d873094df 0x25fe007897e94e3 0x90412289af001a 0x3400785d094e7)) (q (w 0x125a53ac7210012 0xe44260437186e2 0x29e621e86e294ef 0xe253dc0af0225) (w 0x2bc1874a7d870e 0x204e409830e94ff 0x1e22540c15b0f72 0x9d44df42db85b6)))) (q (q (q (w 0x2a161e5850a9507 0x244a543c1fd0619 0x1c92349c693034e 0x2a26390871d0a46) (w 0x24006800f028d 0x9a42fe4a8b88ce 0x2a3e0078140951b 0x16c2548c3ef0a81)) (q (w 0x91419e458d8b1a 0x212a549c2eb0b63 0x126c2a54a95889e 0x77c27c89b8952f) (w 0x2a6e1ef85189533 0x15f254ec3df109d 0x15f2078c0f101de 0x2a862df8a9f818a))) (q (q (w 0xc2a551c10b0869 0x9345464aa584d2 0xb415c424b8496 0xae2553c2751226) (w 0x2aa6016817f151a 0x14fa2eec5dd0ac9 0x246e2b285671236 0x115c22d836d0929)) (q (w 0x298e0148a629557 0x15021c1c3830aad 0x8aa556c27504d2 0x41c5524aaf830a) (w 0x17b427c87d6954b 0x2ace4b1891a9563 0x2ad6537820109a9 0xae221cc38b0871))))))) (q (q (q (q (q (q (w 0x61c15b4ab781b6 0xaec0c08a8c9573 0xb9c5454abb8572 0xfbc4274abd85c2) (w 0x13140f345418a82 0x1ff255fc1fd09f6 0x1892560c05300ae 0x2431b800d001e)) (q (w 0x1dc3ac4ac38c6e 0x2b1e0e88968958b 0x2b2600780090285 0xb941718a8b1365) (w 0x2b3613582b69597 0x1d64567c0f30ca1 0x14c42a84ad18256 0x2b56227870895a7))) (q (q (w 0x18c2567c0ff159d 0x1ad256bc0d7018e 0x192256cc6a7038a 0x32435f4adb81ea) (w 0x2b5c4ab4add8c56 0x2b5e4f186b492af 0x16d256fc00d0021 0x1c54006800f0012)) (q (w 0x26b600789ac95c3 0x182436380751351 0x2b96224882095c7 0xf021bfc37f0e75) (w 0x35c1544ae78102 0x82c01f897695d3 0x1cf42814aeb841e 0x2bb613888de8e7b)))) (q (q (q (w 0xce24e5c1d91395 0xb1c19b4aef846e 0xc0c02181cc95e3 0xed427a4af38602) (w 0x664145814c95eb 0x12b44994af788ca 0xf1c53f81409267 0xa5c15b82b9005a)) (q (w 0x20410743c78526 0x2bee03c857a95f3 0xef41b083910e4d 0x137c5094afd877e) (w 0x2bfe15682229427 0x2c42034b01861a 0x20160ad88049607 0xcda0bdc17b0451))) (q (q (w 0xc9c4514b0585b2 0x2c1658286309147 0x28e411480850edd 0x2c2642485f6960f) (w 0xcdc2a5828d0a5a 0x2c3622085be9617 0x14ae1458b090a55 0x16f2584c39d09b5)) (q (w 0x142451d4b0f8882 0x2c4e00e81749623 0x2c5616582c30afd 0xd6258bc1dd0619) (w 0xb5c4604b1991ee 0x15dc2ca81749637 0x13ae1d484ea8b2b 0x7a258ec1e1044d))))) (q (q (q (q (w 0x26341b84b1f900a 0x2c8e20b88c09643 0x15ba3f1c7e307a1 0x255c0944b2581f6) (w 0x11540be8a14964f 0x3040964a1589f2 0x285650a86729653 0x1b4c18e87cd0d55)) (q (w 0x2cae26f84bc8f9b 0x3dc07f87e30a21 0xc743be83030382 0x1f363e686be8fc7) (w 0xfa628f889d07d1 0x251244ec9570551 0x2516095830500de 0x4b2596c06f0451))) (q (q (w 0x183c03b8b2f92ae 0x239c3074b318492 0x281c4b34b3380ee 0x255c599812c966b) (w 0x1afc079864f1662 0x5323e6cb270f9a 0x20fc24f8b31961e 0x882599c4df1186)) (q (w 0xba42a94b3782c6 0x34c2b74b398a6a 0x3ec03f856e9677 0x9244734b3d81ee) (w 0x2cfe277867291cf 0x1c0c2b285311441 0xbec1534b418f9a 0x2d1629e86729687)))) (q (q (q (w 0x113c2b684fb0df5 0x9745a086fe968f 0x24325a0c6ab0d7e 0xb1c153490d8a42) (w 0x1b4c355863112ae 0x8b419d4b419682 0x9042dd86729693 0x255c4674b4b848a)) (q (w 0xcf434b82bf0dfe 0x288435f8b4b0d56 0x1f365a087cd0e06 0xcda5a0c0d30259) (w 0x23325a5c31d057e 0x1dec3184b4d846e 0x2d3e34a86ab0102 0x49415547cd8f9a))) (q (q (w 0x4c43074b518422 0x2c9607b8b2496a7 0x15da5aac4df0a05 0x5ac0b28b57964a) (w 0xc044cc8b510642 0x33459d4165860e 0x2666174833e82d7 0x143259dc1c50601)) (q (w 0xe2c1de4b598a5e 0x2bee03e8afa96b7 0x17825aec0b904f5 0x24225afc16115f6) (w 0x242626e85630a42 0x13dc22a85371631 0x2c6644e86aa8a6f 0x1aaa5b0c5250299)))))) (q (q (q (q (q (w 0xa9a3e4c6d30f92 0x114c2494b6392ae 0x1e0438149eb93d6 0xc745824b658d7e) (w 0x2c1638187010d7e 0xafc5b3c8530a01 0x13e437e84df066e 0x1afc381831d0ada)) (q (w 0xb9c3394b69960a 0x1bc5ad4b6b85c2 0x28025b6c22709ae 0x2db40ea8b6b0f2a) (w 0x107a3bcc56b0ef2 0x1de25b6c34d0baa 0x155c24c850109ba 0x8b45b282bf0f9a))) (q (q (w 0x1c0c5828b69119a 0x137c5b347798d7e 0x2d9415f87790dfa 0x135a3bccb050e06) (w 0x1a52582c1f90402 0x1c0c18e877915de 0xd7c1dd47798d7e 0x2d962e585bf072e)) (q (w 0x2d9e35f8b4b0e05 0x2da635f88cd0e05 0x168c424825915e5 0x3ec07f844116ca) (w 0x19c437b86e5128a 0x12dc34a86ff063a 0x1e125b7c23b045a 0x28ec51c8acd13fa)))) (q (q (q (w 0x2dbc37d818712fa 0x1c0c5b38b69045a 0x1f3434a87790d7e 0x2d9e5a586be8f0b) (w 0xadc51c89fd100d 0x1f8a5b7c18712fa 0x251417f855f0a4e 0x2dbc37d844f1656)) (q (w 0xc7433886f716ce 0x1f3434a86ff0d7e 0x1e1437e84df0ef2 0x2da411e822d0e06) (w 0x1f8e2278b2a8f0b 0x1e1435f8b4d0e05 0x149c2af47858da6 0x137c466823b1666))) (q (q (w 0x13ec27c86fb0dfa 0xc7433886f70dca 0x2d3434a49458dfe 0x1c0c35f8785128a) (w 0x21da3bcc6d30ef2 0x28023c2c5530526 0x2c2c19d49459472 0x2cce27785609617)) (q (w 0x11640c38b490445 0x13bc0ea84d51666 0x2d9e3e682bf16d6 0x2d125b4c22d1495) (w 0x89c0bc855303aa 0x2cfc26a4b458452 0x5e42a9821b0a7a 0x2d142b687d71402))))) (q (q (q (q (w 0x28043cc84589403 0x28065b387cd16d2 0x28565368b331429 0x2854536c5bb1475) (w 0x1f345b38a01030e 0x1ea43bf8afe9403 0x1fbc25e477f8a62 0x21242fb8b5905f2)) (q (w 0x113c19d8337129e 0x19c437b877f0dfe 0x2d2431885450ab2 0x1afc15f87cd16d6) (w 0x1dfe37e86fb08ae 0x295c2b084531641 0x1dfc0c38b490452 0x11e23bfc7cd057e))) (q (q (w 0x214e51d816310a6 0x1e6437f844f1256 0x1f3250ac6fb0f9a 0x29b2429c6fb10a6) (w 0x1dfc50a81870f32 0x1a545108a010dfa 0x1dfe3bc86d30f9a 0x237a437c1b510dd)) (q (w 0x1db43804a0184da 0x28563bf86d3046e 0x152a29bc4ed0a6d 0x8dc3b6452d8a5a) (w 0x29a426e850494db 0x1f345b5879908b2 0x2bfe11b820711f6 0x1f52599cb6b0aad)))) (q (q (q (w 0x159c2768b330956 0x2bfc47d87cd0df2 0x1dfc3698779142a 0x9842fb8b5895ff) (w 0x664020816f0afe 0xcec26087670416 0x1bdc37286ff089e 0xc5c34b81c50ce2)) (q (w 0x156437d83390632 0x98637e82370a8a 0x82c0b189930921 0x1a5c229856709ba) (w 0x2bfc37e81c504c2 0x1afc3bf8a15046e 0x1302130c7790da6 0x8dc525477f889e))) (q (q (w 0x19824c9c4f90d2a 0x1bfc5a388530a7a 0x198619d82bf0f32 0x1bfc5a3853d10a5) (w 0xcdc34b8565057e 0x137441f85be90a7 0xc5c47a85671092 0x1b9437f8b4710a6)) (q (w 0x1bec35f86710dee 0x15ac27d86610d2e 0x98451089930dfa 0x28ea330c6d30ef2) (w 0x8dc2b2853d132e 0x7143b082bf0f32 0x1bf451086610d2a 0x1b4c3e686bf1326))))))))) (q (q (q (q (q (q (q (q (w 0x1d62130c2610ef2 0x17c450546618102 0x5e451d45f18936 0x1b9629e8a3a8d2b) (w 0x4b40b180c10575 0x130c34747798422 0x14458244c38a76 0x99e44d82668a77)) (q (w 0x214e39c843d0e1d 0x240244dc1851289 0x744580490183ba 0x265e0fd81209327) (w 0x402468c8d1054d 0xc42080c5750b12 0x8a4073458983fa 0x8b403781630412))) (q (q (w 0x4f405382668413 0x282e4cb831084cf 0xa14197c58d065d 0x285616085768b1b) (w 0x2bfe03d807f0201 0x12be1ac84af0aad 0xefa580c9a701cd 0x1252599c12d07ee)) (q (w 0x90c1134b3f895a 0x255c4d34b4583a2 0x8325b3c0e7168f 0x2dae1168b698102) (w 0x18a25b8c2910241 0x25043144b7390fa 0x1fec31649418f9e 0xb1c32047cf8f9e)))) (q (q (q (w 0x2dd606489a68ff7 0x2dde12381790451 0x2de60bc88650451 0x1c72564c00d1591) (w 0x204c1864b7b8f6e 0x26b638e89ac9027 0x2df630e82c90c0d 0x15e02b84c911c9)) (q (w 0xada264c2370a09 0x2400688e58282 0x17f42c4856696ff 0x1b522c4c78b061e) (w 0x10f43084b81887a 0x1c142ec4b838c3e 0x2e1e22185be970b 0x4b4060896d0575))) (q (q (w 0x2e2e0c08a3a9713 0xaea5c6c1c50609 0x8325c7c163057e 0x2e3c19d42fd85fa) (w 0x35c3564b8f841e 0x235c2a94b918dea 0x14003811291af 0x2e56546830e9727)) (q (w 0x2b7a5cbc8a31619 0x17f256fc009001e 0x1c08a4b998526 0x3fc3534b9b800a) (w 0x1e640d58a3a973b 0x17f45bf4b9f8aae 0x23960a288e496ff 0x1cc25d0cb990ac9))))) (q (q (q (q (w 0x25245864ba38fa2 0x161e2c380d8974b 0x154a5d3c28b0abd 0x131c1864aad955a) (w 0x6d40d484909753 0x15ac5904bab8ad6 0xe7e2b5839e9643 0x29d25d6c36108f9)) (q (w 0x1e225d7c9510592 0x2ec638286750dce 0x2ece399843d0e15 0x2ed628c8b5d0a35) (w 0x12ba420c35b1081 0x21344d144af86ae 0x2ede28a85509347 0x2b22439c1c510e5))) (q (q (w 0x2eee0d88bb983f2 0x14425dec16d14a5 0x3cc0954427884e 0x1c9c54b8730977f) (w 0x1b1c54b86cc9783 0x2f163ac86ce9787 0x93a5bfc00f16fd 0x29a2127c15702b6)) (q (w 0xd545644a6988d6 0xd56545856b073e 0x44a5e3c39d029d 0x18aa5e4c30f0f3e) (w 0x21b25e5c6330cc2 0x2433b486d8ad6 0x18fa5e6c00f001a 0x14f444b4bcf8192)))) (q (q (q (w 0x2f4e564830c97a3 0x3b441c4bd58bfa 0xb8c16f858917af 0x257e098895e8b13) (w 0x83c25381391339 0x1b324cec2390a0e 0x1c1c5e64bd981fe 0x2f6e20d86cc979b)) (q (w 0x2f2e4ed8bcb0cc2 0x2b0c5eec41b14e9 0x11242c48bca97bf 0x2e222c4c2e51442) (w 0x2e2619e822d0102 0x278c36a45898b12 0x23ec36986dd0892 0x2f8631689bd0826))) (q (q (w 0x18b4173841b0dc1 0x2f8c1d98be097c7 0x1af25f0c5890102 0x58c3ac82110eba) (w 0x3b422482bb0daa 0x4b409586d30182 0x2043168be116ea 0xb8449545898b12)) (q (w 0x1e2c5468bd28ebb 0x2b7e30a8ade9257 0x236e4a181fd11b5 0x250e320841b0e71) (w 0x250a5f0c41b1585 0x2f961728be3887a 0x276a5edcbdb0c55 0x29725f3ca210892)))))) (q (q (q (q (q (w 0x19725f4c9f10892 0x2f945f34beb888a 0x2f9a5f2cb8905ca 0x104c3814bed97c6) (w 0x2fac39c4bef8c82 0x2fc6222862097d7 0x27d6126813113e9 0x287a5f9c1310685)) (q (w 0x104c31c4bf58362 0x1b4c2248b8097ef 0x2f94371862d0826 0x2dd431645898b12) (w 0x2fe6013881c97cb 0x5fc070882b12dd 0x2fee17188670572 0x147c0bf83e501c1))) (q (q (w 0x2ff617188670572 0xe740a880dd1001 0xf7c3db85fd085e 0x24d649a87fe9003) (w 0x147a5ffc7030dfa 0x12342064c018912 0x300415b440d8576 0x10bc1cd8392891b)) (q (w 0x103424688071803 0x13f45ff83df115e 0xccc2c482070ada 0x26fc265842e97ff) (w 0x300e1578ae4937f 0x26fe1ef856d137e 0x1dce3b983530725 0x4c43078239011d)))) (q (q (q (w 0x1114040833f0c9e 0x9b413b88010e06 0x2dd45ff887110ba 0x23e10383330b12) (w 0x1472400c2e5137d 0xf7c40087731806 0x162404782e51442 0x132c5fd408f8666)) (q (w 0x289444b44cb97fa 0x26fe5ad842e9003 0x20419985891002 0x81c43884cb1442) (w 0xccc2c4856d011e 0x8e45a983428997 0x1bf43ff8a5d045a 0x23c17187030996))) (q (q (w 0x2f1c217434396ea 0xf7c20380dd01b6 0x201c02a84328997 0x22bc206848d085e) (w 0xb8c103856d09fa 0xccc2c484cb07be 0x1ffa047c08f0686 0x93409943438472)) (q (w 0x1c0a206c33f067a 0x287a246c6f5087a 0x225c5128a410966 0x21c410382e510ba) (w 0x1a2a265c3330b12 0x29765e688af887a 0x250c5a9c43d13b5 0x23c24684cb178f))))) (q (q (q (q (w 0x121450f44cb96ea 0x13f44008a1b17f7 0x120c2024bfd8ada 0x15b45fe84fd143e) (w 0x2f165e287108907 0x12342658483178d 0x1624103808f16ea 0x24cc5e344838666)) (q (w 0x5543ca88668997 0x290442a4bfd85c6 0x162406e8bfd1002 0x1542400c2e30666) (w 0xaec20381ab144a 0xccc2c488010572 0x1032265c4cb05c6 0x2f1a126c24d17e6))) (q (q (w 0x69c19e440d8996 0x123420684828997 0x1c42047c08f16ea 0x1872206c6cf01fe) (w 0x250c20d87310686 0x123616f8aca8907 0x123443886930679 0xc3a246c27506f2)) (q (w 0x1a4e13a80c1113e 0xb94541848908ad 0x1a4c13a82b9103a 0x51a244c48d0ada) (w 0x23a246c0db01ba 0xccc2c482070912 0xccc2c48870811f 0x1a4e06089a68913)))) (q (q (q (w 0x2484400c22d15f1 0x215617282bb02c6 0xaf405c84071441 0x215419985891246) (w 0x101a520c08f0d26 0x2b2e15c827f0172 0x644018840b1441 0x16241038a410912)) (q (w 0x120c34988550666 0x2faa241c69310aa 0x1a4c42a841b117e 0x257c20d8bea9483) (w 0x215452082df17ba 0x2e2a241c4830d26 0x20ac203485582ae 0x1d409680c1130a))) (q (q (w 0x6ac5218a1f0c3a 0x55c1038a3b02fe 0xb8c12682e310aa 0xccc2c484830836) (w 0x9a4540424d811e 0xaec5fd856c8907 0x12cc1a884d8930b 0xb9442e8269143e)) (q (w 0x269c040888c89b3 0x1a4c4c24a419442 0x2904199858905ca 0x29024c2c3330b12) (w 0x1624103898509b2 0x23e126808f0666 0x29041718bf50679 0x23e1998589011e))))))) (q (q (q (q (q (q (w 0x9362fe80091021 0x13660068009151d 0x132e15b84cb10b9 0x288420383df1795) (w 0x2612540c799130b 0x16243498a8105ca 0x1b924c2c08f0666 0x15b450f8553090a)) (q (w 0xcf411687668dcb 0x1b945ed87310102 0xe4a372c41b10e2 0x159c29f84f107de) (w 0xb8c53a8bcb0aca 0x21c437282df05ca 0x23c19985890836 0x1c13f4393930a))) (q (q (w 0x28ec0d5819110ba 0xb9450f85530a7a 0xccc2c482071482 0xe4e1c98985011e) (w 0x50a29fc9df0d81 0x2b2441582e3154e 0xde42668a011052 0xc3c029878b09fa)) (q (w 0x17421bcc75f04ea 0x106c51088ed11b2 0x81c1bc8abf0ac2 0x14c19985890ada) (w 0xe4c3af8275061e 0x258c5464379811e 0x24cc50f84851436 0x101a242c78b1242)))) (q (q (q (w 0x133618682af0bba 0x159c510833d03fa 0x120c2428ab31236 0x162410388710ada) (w 0x69c54644858666 0x1e2c19e82b90576 0xb7c171824c8bbb 0x13f447d86930bba)) (q (w 0x162410384850ada 0x23c1c9878b0666 0x3d4360408f86f2 0x18821bcc649049b) (w 0xd0c22285ff117e 0x1de21c9c6410c76 0x744ce448580ea 0x83c0e180a10dcb))) (q (q (w 0x8e4242812b025a 0x70e237829b00ea 0x190431d83430bfd 0x23c24483928687) (w 0x8e449c8a1e8727 0x28ea242c08f0bfe 0x2322244c7bb10ee 0x190422286210262)) (q (w 0x1f6a242c08f090a 0x1f6e31c87798936 0xe4c047863f0bfe 0x22fc5f84393890a) (w 0xe4e1c9808f0c82 0x1624438895f0685 0xb8c16f8ac30666 0xd21a1c08f0726))))) (q (q (q (q (w 0x8d40d2820f002a 0x14a42c0814d02ce 0x242c2a5834d0b7a 0x18e424d84170ef2) (w 0x188c31a82bf0686 0x7ac172863f0c5e 0x190417182df1586 0x1b9200ac08f0726)) (q (w 0x4ac10780fb01ee 0xd603a8239025a 0x23c320801517e1 0x18bc0e187da802b) (w 0x17fc31587990c7e 0x59e0478015117e 0x59c03a896d1475 0x22fc11685ff049e))) (q (q (w 0x1d60478207067a 0x257c2ff87790069 0xb94171863f1586 0x18bc315807505be) (w 0x20e201ac08f0536 0x18ac01a862101e6 0x1d243284035811e 0x113c3f34075906a)) (q (w 0x696172893482cf 0x70e0c081b10921 0x159c0fe8bd70621 0x2e2416f82e31586) (w 0x5601a808f002a 0x1afa01aca310df9 0x193a047c62b0826 0xe21a1c6210826)))) (q (q (q (w 0xe604b809b070a 0x2bd204bc1b714f9 0x112454e409b8406 0xe161038604836f) (w 0x27ba1c9c13915ed 0x13dc46d4485820e 0x160627d87828a53 0x226a302c56b16f1)) (q (w 0xb8453546bf8ad6 0x1de60588a7e8dcb 0x25123c1c4fb16dd 0x11842f447db8ad6) (w 0x1fce09d87f28bd3 0x13aa415c45b1489 0x11b429b44eb88c6 0x226e1738b9e8a6f))) (q (q (w 0x205245fc6e71709 0x1eec43b4815827a 0x1e163dd878490ef 0x17f244dc1571135) (w 0x1ee426a830d08d6 0xfac1a9891091b3 0x7f456443eb8866 0x24460fc81e691b7)) (q (w 0xefa499c2df067d 0x81c27e49458102 0x5e427c87a489fb 0x261613981448f4b) (w 0x26760c384fb0969 0x236627c81df11b1 0x39a4efc3b9097d 0x1e0c07349ef944e)))))) (q (q (q (q (q (w 0x135627c84d4943f 0x39a520c01501cd 0x10443814a4593ba 0x84c44f830a94d7) (w 0xc2e15c82b70182 0x1d1253ec0c1113d 0x1cc253fc22d123e 0x29fc39c8a818ffe)) (q (w 0x12743c44a7f845a 0x29fc19e4789893e 0x2a3e20d863c94ff 0x20d254ec54b0a46) (w 0x250a553c40b0182 0x29fc15f849b153a 0x149c4744a9d8e8a 0x2c3c3cb814d0b9a))) (q (q (w 0x127c24e843d11ea 0x113c38f86f10d0a 0x1cc453a88c303d6 0x2a7439a87390e56) (w 0xfcc53f82df05c6 0x126c46145279442 0x29fc20d863a94ff 0x1dca54ec7451286)) (q (w 0x10f43878a9b07be 0x1cc449a87391442 0x115c2938a9d0e72 0x1dce00a89ee8a4f) (w 0x1a5254ec1d5044d 0x2304280469582ae 0x149e3b985269183 0xc0a55fc3df085d)))) (q (q (q (w 0x27745204af581e6 0x1ee2293c52715ef 0x1e9257ccab3042a 0x236647d88d9048a) (w 0xb8c2b388db0999 0x15b457c833d14aa 0x288422c88d90f16 0x24aa266c5271482)) (q (w 0x237c10e81d110ce 0x15b413a875f08ae 0x149c52084cd144e 0x219e0e28306899b) (w 0x88a42ec8a910b9 0x104453a48a9940e 0xb8c4da48d98ce6 0x23ce479847691bf))) (q (q (w 0x18ec41a844f0182 0x11ea495c9d90c7a 0x22124ecc35b02c6 0x17fc1ad840b0182) (w 0x24ac227813108ee 0x106c24d863d0c76 0x289c20d862b0e8a 0x24ae2668a411442)) (q (w 0x11f23f3c0ed0fcd 0xf241ad85111006 0x276a23ec4070816 0x3043a481290fce) (w 0x1cc4366844f08fa 0x1334495872b0e6a 0x149c5208a21144e 0x126c352852688fb))))) (q (q (q (q (w 0x26c40dc85fc899b 0xdcc51b837f0702 0x1edc20382af0566 0xf7c4b981b70e76) (w 0x18720dcc8ed1402 0x19741de813100ee 0x1cc43878391087e 0x1d140dc8a27099a)) (q (w 0x2884513845708fa 0x2f7a0dcc5271482 0x6e4499878d1446 0x30458041b99482) (w 0x6e657b81b886ff 0x292223ec35b1095 0x149e07084cd815e 0xc2a352c1d11591))) (q (q (w 0x1ffc393473b951a 0x1f9e48f878d8e5a 0x2c72401c277156d 0x126c4c7492b8106) (w 0x106c3a289430c7a 0x26c60a18a6e9267 0x4d23d0c0db0f41 0x27604e809900b6)) (q (w 0x26cc489821d1065 0x9d422d89d71506 0x115c43d89b2843b 0x2c6a40dc2751036) (w 0x2bbc49985f90512 0x18bc31e862d0a46 0x105c4a187470c46 0x17e60dc80e70836)))) (q (q (q (w 0x106c4a188c30c75 0x17e2499c9330a92 0x206a2fcc933144e 0x30420d8625113e) (w 0x9d410e88ed1022 0x87651085f90ada 0x16fc466894b1091 0x188c317862d1216)) (q (w 0x2f6c4a187470c6a 0x6e410e841b082e 0xaf405c8922843b 0x204625c84768bf3) (w 0x2e5240dc41b0c59 0x206a0ebc31103ae 0x29b4073490b8372 0x50a485c90b1267))) (q (q (w 0x275e188830f04e6 0x1c22500c2d90c79 0x23c2503c6c70e92 0x126c21485010972) (w 0x101c13044b9882e 0x2bc3124a238822 0x1bd421f864e956f 0x102c25c847c95ef)) (q (w 0x104451182610792 0x1b443a480ff0182 0x248a23ec6bd0dae 0x276a57cc40b13b2) (w 0x2c6e0608bdb0e92 0xaec28482bf1615 0x212c0b1845f1246 0x2c2e24d874308f6)))))))) (q (q (q (q (q (q (q (w 0x28c42483170605 0x1e5c2df856f0eda 0x1d6407f80170876 0x1c4c3638709140e) (w 0xd6c585867b0dd6 0x105c1308b1b0816 0xec00581b90822 0x18f4227882c940f)) (q (w 0xe741e483df0c76 0x4a421a84330716 0x2c2a58dc0c117b6 0x2c6c585c40b06b6) (w 0x98420d800b0ab2 0x281c3a281b90822 0x24fc0dc881b0ab2 0x13e40f08b08940f))) (q (q (w 0x242c503821c9613 0x192c21f86d4940f 0x20744cf870a9637 0x113422f84b91562) (w 0xd6c23d884b02c6 0x2bdc203840b0792 0x126c3a084111166 0x195c21f870888f7)) (q (w 0x41c087847b0973 0x2be223dc0ed0ab2 0x1044511826107be 0x11f409486d50182) (w 0x2c2a23ec00b0db6 0x1d1420882611166 0x15640dc847b08fa 0x3b4005890b043a)))) (q (q (q (w 0x27642fc421d940e 0x36c4768a230816 0x104420d82610c4a 0x6e44eb847b8e8a) (w 0x2adc3d1447d843a 0x161406c47a38836 0x25ac0948797002e 0x1bd437b864f0876)) (q (w 0x104420d8417080e 0x12e414d849b0e82 0x27c076810d0206 0x8743d180b7015e) (w 0x6e410e847b08fa 0x1b7433e86d481b3 0x19744818a80843b 0x11ee11b87390f6a))) (q (q (w 0x12f45ac84e31229 0x78c39a8731089e 0xa2412982750376 0x2bbc3b0830f0622) (w 0x75c0ca871f0d0a 0x1cac390847b0ab2 0x2baa0ebc9d70d46 0x18fc06182d502de)) (q (w 0x1a143a5875900fa 0x1a8c11b871f0de2 0x1b8418b83190076 0x1d84577870f0d9a) (w 0x11ee35181b90dc2 0xeec26084750415 0xe2c1ce87311746 0x1a8c11b847b086a))))) (q (q (q (q (w 0x75c39581b90dc2 0x11d606c81b90dc2 0x82c24f87d10e79 0x2bec0b785ef029a) (w 0x1a143ac843b00f2 0x2d3404f871f0de2 0x1b3457783170632 0x6e437086a3046e)) (q (w 0xf84440870082df 0x1c3c4ad84330716 0x75c23a85d102de 0x6e406c86e10e56) (w 0x75e4eb893f02df 0xc5c283843b0f11 0x1bc434283390632 0x1cac0dc86e10e3e))) (q (q (w 0x36438781d70d9a 0x103c45d888088eb 0x1ddc1c0809888f7 0x11ec130840b06e6) (w 0x1d2c3ac80c1002e 0x8fc30e808300b6 0x10fc32e8475045a 0x1b8438f86850e1e)) (q (w 0x75c366816f0372 0x2a9a1c0c0d90e56 0x22041dd826106b6 0x1b3432e84350716) (w 0x21245d3833688eb 0x16dc466831d09be 0xd8447085d90b7e 0x12742ec447b881e)))) (q (q (q (w 0x233428285070752 0x1fc20c8ba488fb 0x30409681290c7e 0x12e638f86f10d0a) (w 0x2b9415c8b711595 0xc7419b82bf0972 0x12e636681b90dc2 0xf7c39881670e69)) (q (w 0x1ce421a8433073a 0x8fc30e805b0972 0x45c23d826108fa 0x1a141c0842108ea) (w 0x6e4370871f0de2 0x3640eb86cd0e56 0x75e05287f082cf 0xbd21c0c27707e9))) (q (q (w 0xaf405d8179052a 0x36c13b83e31006 0xdd403f838c8177 0xd6c1b983bf0776) (w 0xf841ed870f0166 0x288406d80bb080e 0x5bc0b385d1013e 0x36438f86850372)) (q (w 0x59e27c892a8177 0x5be32e843f0e1d 0x2ec06c8107021e 0x10640618aa0852b) (w 0x1c3c21d874b0c7e 0xec38f86f10d0a 0x1d521edc0d9052a 0x4a419b83030182)))))) (q (q (q (q (q (w 0x1b3432e831b07eb 0x42423ac1b90dc2 0x3b406c829507b6 0x4340b742958176) (w 0x36414a85d10206 0xc5c13243db8176 0x10a418283070796 0x16a42be8041007e)) (q (w 0x1d6406a85bd0b7e 0x1c0421d840f0e96 0x3b438f86f10d0a 0x101c38786cd013e) (w 0x2bc0dc86e10536 0x2ec14a85d1016e 0x11d223dc0d907b6 0x17441ed847b020a))) (q (q (w 0x2ec07680d9052a 0xfb41a88a608177 0x4f409f851081b3 0xcdc16c8632852b) (w 0x36606c840687b7 0x21a223ac93f13ad 0x1114325447b8172 0x7b42d2447d8dc6)) (q (w 0x1616029875e8973 0x17be05a80b70a3d 0x1f02327c44f14ed 0x6b435243cf879e) (w 0x29a2351c2290456 0xf8c28f46f182ba 0xbd23a0c2770e7b 0x201415d475593a6)))) (q (q (q (w 0x1e2608784348eef 0x1e8e1a983ad0d1d 0x21523e8c3e10fd1 0x2bc4bd47e990de) (w 0x200e20380df0016 0x21560a381511361 0x15c2434c4df097d 0x1f3c35448ab9156)) (q (w 0x22ee458862a8f9f 0x1d2409680770c21 0x1ac4063863691db 0x206e40d86e09217) (w 0x1dea48ac0c70e91 0x5b4108492b80ee 0x21413b814292f7 0x1c0588846933f))) (q (q (w 0xb2c0b482a8908f 0x177e05885de9363 0x39a406ca471019 0xe4441749d389f2) (w 0x1edc1fe848e93af 0x27662b5846708d2 0xcea423c8470a3d 0x3d44584a079282)) (q (w 0x185c0b686069447 0x1b6c4bd86a894c3 0x7442fe4a698102 0x2c0c4fb4a8184e2) (w 0x24a6480892893ef 0x2a061888a81061d 0x21d24aac18912a9 0x40c0a348758792))))) (q (q (q (q (w 0x2a9e1ff881c9543 0x2ade27d817d167d 0x13ec1b68189092d 0x40c0a1830c8313) (w 0x40e48089290ede 0x32083c1071541 0x31c4d34929890a 0x2bae0ee81429543)) (q (w 0x26e257bc77b0c55 0x8dc5b44af9845a 0x1fc066857c9607 0xcea585c5bf00f6) (w 0x6b43cc4af995f2 0x16162c2881e8f33 0xaf44f380db0285 0x514013822a963b))) (q (q (w 0x2aba59fc2730566 0x32431e4aaf804e 0x2dbe15c86b696d3 0x1a9a5b8c22701cd) (w 0x1fc1334ae395c6 0x14ce299882496f3 0x26d25c2c0290325 0x1bf25c4c2eb05d2)) (q (w 0x1bd257ec39115fa 0x2b6a5c5c709134a 0x17aa56dc1290e92 0x1a925cac33d05d2) (w 0x283c5ca82e90f16 0x10642df46a5867a 0xafc1168a1e941f 0x287e19c8aef066e)))) (q (q (q (w 0x28ae1708a2b0aa5 0x6b443787a508a5 0x25f415e8805151a 0x14125cac18709f6) (w 0x2a3c39a4b9f8752 0x262e4c584b29747 0x15f25d2c0c30af9 0x2e9e1de8b0d008a)) (q (w 0x1a523d0c4490f41 0x2a43e04bcb835a 0x740cc89768f83 0x83c10680a10086) (w 0x25de144812d0256 0x17a2500ca010e69 0x159c39b41a38346 0x2fc626e855d17bb))) (q (q (w 0x25de19d89770671 0x1fae27c81df0fd5 0x18f25facb690dfd 0x2cfc15d4bfb818e) (w 0x13e40ef8179056e 0x2ff63df82f4967f 0x2c5a5ffc0c90c59 0x182a601c593055a)) (q (w 0x14ec1154c0580ee 0x7741598a8d0446 0x374337453b89f2 0x6141398140980f) (w 0x1b8a604c2bb0572 0x61c24b4c0b8a46 0x303e1e58428981b 0x25fa608c44f0e61))))))) (q (q (q (q (q (q (w 0x17aa004c00d0012 0xec42b3497f93a2 0x7dc0f883048763 0x1f3e4a087ce93a3) (w 0xaaa4a0c08113dd 0x17b40734c1384ba 0xf9e50883e6982b 0xfea465c8cb0a1d)) (q (w 0x2b6c3604a118796 0x5e43ed407580ea 0x1bc0954adb85ce 0x12c60d884b0982f) (w 0x30662b58a730451 0x16c257ecafd0779 0x1cec19e4c1b85c6 0x57c39dca371836))) (q (q (w 0x4ec09f84c0983b 0x49c1dc83fa983f 0xd6c4f541278852 0x308623f854e93d7) (w 0x308e0e882411371 0x157a174c2e90679 0x8241544c2589be 0x30a61008a98984f)) (q (w 0x2e161138b850445 0xa9205cc0b904f9 0x28c2bc4c2b82da 0xa941548327185b) (w 0xcec11e823b066e 0xaa41428c2c864f 0x8f411d8337054a 0xa142bc4c2d8676)))) (q (q (q (w 0x77c27c8af88af3 0x1aac3e4889c95f3 0x14f43b58700913b 0x159411682450ce6) (w 0x1dae15f8a37067a 0x1bf43b589350e05 0x22745a78b19057e 0x24d607688868ed7)) (q (w 0x9243078b1992b2 0x13e40ef89b90c1f 0x22743e68b4f0ed6 0x13e430782228ed7) (w 0x58c3e68b4f03be 0x3b4593460f8ed6 0xcf415f8b62913b 0x1be43558a81048a))) (q (q (w 0x2d3c44e830f04a6 0x2a4c56449b98f9a 0x7442b282931236 0x12443df88bc964f) (w 0xc440e88a930ce6 0x10dc37a48bd89f6 0x1c042b883c90846 0x113c1c586fb117a)) (q (w 0x1c0c26f84bd097e 0x26e437f8453164e 0xc3c18882530376 0x1f345a786f9113a) (w 0x183c37e876b02c6 0x234445844378f92 0x18c43e686ab12ae 0x13742f84437886e))))) (q (q (q (q (w 0x2e2419e45f18a42 0x56c2f5460f83a2 0x1be61c884be8d57 0x4ac09680d301e1) (w 0x1f261e5867c8ed7 0x1b523e6c6ad0d6a 0x212c36d47658eca 0x5c0e087c2917b)) (q (w 0x4a40958305007e 0x234620785be8f87 0xcfc4dcc1ad1771 0x11541cf4b278682) (w 0x10bc5068432969f 0x15ac27d80ba941b 0x1f6c61188de96c7 0xecc48d48df8ad6))) (q (q (w 0x30be0e8830c8767 0x30c636682c90d79 0xcf23b2c7650d81 0x9741834c3385e2) (w 0x30de11b820a986b 0x237a52cc56b14b1 0x308c52c815702f2 0x307246fc56b0c2a)) (q (w 0x9044c94a5985be 0x237a4c9c56b146e 0x29644c98adf048a 0x28e435f801091bf) (w 0x5e42c94adf8ad6 0x143448c861c983b 0x185c227833b05b2 0x2cfc2ff87af0c32)))) (q (q (q (w 0x6c460e8011005e 0x9cc30d8adf045a 0xadc48982bb04a6 0x2d8248cc1790c16) (w 0xcdc1ca857b03ee 0x130406184bd0a1a 0x186c30b844f025a 0xaf440e8b9504a6)) (q (w 0x1804309801313fa 0x17fc30586150c1a 0x183630c806f0c3a 0x4441d8527104d) (w 0x6ec0ee81df0c1a 0x271c17381ad0d46 0x15ac46f8919057e 0x5e40ca81570c2a))) (q (q (w 0xd2c25d86ec8023 0xf541fd434b868e 0x1836163863c8a4f 0x15ec18183170299) (w 0x334069807b102a 0x4aa30ac1290256 0xb04162831916ae 0x4b419d833901a6)) (q (w 0xc0c18b8576904f 0x285241dc12502d6 0x20ec09482a7164a 0x1ec03f883b902a) (w 0xcec4138319058a 0x7cc3e148278672 0x33441386150296 0xbe419b414b8252)))))) (q (q (q (q (q (w 0x18560cb819d054a 0x43444cc8990865 0x24660d8833c91bf 0x155c25983511559) (w 0x2ddc442801086a3 0x9a435f8aaf1772 0x15ac4c28a630182 0x461bf82af0f76)) (q (w 0x10ca35fca910aa5 0x9d413486bf14fa 0x159235fc011055e 0x159a261c5670986) (w 0x124c25587d50f46 0x1afc26184fd08a6 0xacc13a87bb0ada 0x4401780dd055e))) (q (q (w 0x8dc3ff402f930a 0x9d444f83ea8927 0x4406e80c104e6 0xacc01780e70bda) (w 0x46157898514c6 0x159c5f788c31765 0x290c24c850109ba 0xacc34980e70bda)) (q (w 0x261406e82af14c6 0xd8450840118022 0x1c344d0870a805f 0x196c4d086588957) (w 0x1c22255c4ab01ea 0x4a4255865701ea 0x14087847481eb 0x148407a44ab8022)))) (q (q (q (w 0x130e0d8855101eb 0x130c1a880f50ac9 0x94c3d882211202 0x77415782b30182) (w 0x211413a84ab0022 0x2adc22c40f58182 0x289c29d8ab10806 0x1eec00882b304ea)) (q (w 0x1407080f5055e 0x1a4c07382730022 0x3d620184968023 0x2d521a8c2370dc5) (w 0x18ec32084ab846e 0x1c0c25586fc8987 0x14ee3e983108957 0xe2349c56b03c6))) (q (q (w 0x21da01cc00500ba 0x9d42c98c03030e 0x1d8436c405d84d2 0xb9c17285fd114a) (w 0x4413482bb057e 0x1afe55d87848b27 0x9d42c982ad0f76 0x11244f845938022)) (q (w 0x12ac5ba84c28e07 0x12642c480e70e06 0x1204349855701ce 0x1415681910aae) (w 0x1742c9848502aa 0x12163b085888903 0x120415d80e7057e 0xaea02ec01100ba))))) (q (q (q (q (w 0x9d42fe82e70d7e 0x2902240c01104d2 0x37452144ab9326 0x4cc48d8903100e) (w 0x17740d8824b0022 0x17f4171833f067a 0x12ac13482750f16 0x267448f87148497)) (q (w 0x1cec12284670e42 0xcf4116801501ce 0x13560ef84d48987 0x9a426182e317bd) (w 0x261c24044c38956 0x92c261854505ca 0x5e45bf424b8956 0x1de40a9448194b2))) (q (q (w 0x2dfc3dc848303c6 0xb942a289870902 0x12ac0c084ca8957 0x1e6c24082b91126) (w 0x92c50d8545130e 0x5433144ab85ca 0x224c15c879f0ef2 0xadc3cd84810496)) (q (w 0xc2c19e44818496 0x92c24080150d36 0x1c8420d86368617 0x264c5e944818956) (w 0x120452082e305be 0x1f6a125c24b0616 0xb8e122817905c6 0x306c5f087f714a9)))) (q (q (q (w 0x2f9a185c56709ba 0x89c0378bdb0eb2 0x159c185824103fa 0x1972185c24b0ad6) (w 0x1206037895f177e 0x120430e893117cd 0x13bc0fe8731044e 0x90412586cd0ad6)) (q (w 0xae2240c5670616 0x29d416f87e51166 0x3fc18584811836 0x2f9c185824b0d9a) (w 0x1ce421e8be68617 0x10f439c44818616 0x39c1858be28957 0x132e21e86ce8987))) (q (q (w 0x2f9a2c9c2411241 0x164e10385930986 0x26722eec41b0c55 0x28ac407826d08a6) (w 0x198e16f81871572 0x8b41098a6f0fcd 0x295422c830b0902 0x25f4149826d0aa6)) (q (w 0x164c2b582bb0572 0x221430b421385be 0x9241168481123e 0x112449c8a428617) (w 0x1b02240c22d05be 0x1afe367869b887a 0x924125848111da 0xc2c3ae82130182)))))))))) (q (q (q (q (q (w 0xb7c19e82130182 0xa4c44b8a208617 0x120616f830b1572 0x198c02680470241) (w 0x4cc24080dd02a6 0x2ae456682490522 0x84c18581870f06 0xb7c19f82df02ae)) (q (w 0xb945238b7e808f 0x84e023859302a7 0xb944c382e316fd 0xb8c5e642918a8a) (w 0x81c22482910986 0x2362148c0470b26 0xa44023859305c6 0x11c1718212808f))) (q (q (w 0x28ea109ca41008f 0x39a148c1a70f32 0x13ec5a242e38486 0x20403b80e70c0e) (w 0x2cf4094430b80de 0x183c113433f825a 0x26d40bc88a88903 0x120c438885c8987)) (q (w 0x295413482df0496 0x120e00882ba85bf 0x2fe22c9c2e51436 0x268436f460f8052) (w 0xada331c6dd0db6 0x5fc17384838906 0x1cee23588da82ff 0x2afa3bcc0810421)))) (q (q (q (w 0x14c428c47858892 0x1e6e27b89c48f33 0x25523d1c4490fa1 0x13ec4ae47b989f6) (w 0x1f9e61484d48fa3 0x162a01cc1550071 0xd243e0458b8276 0xd261a483ce8f83)) (q (w 0x2ea1e7ca470c4d 0x22401946278a8a 0x1fde39d85668113 0x1392407c22d1659) (w 0x84c0dc44e58642 0x20454e80e68373 0x2bf45c5485d80de 0x22964b682b69127))) (q (q (w 0x32454c78b17a9 0xd562b5835514b6 0xa42126cacf0499 0xa460ab81b905ca) (w 0x6e246cc17901cd 0x2f440dc415382a6 0x240649081b891b7 0xb9451b88db02a5)) (q (w 0x290448082910372 0xb7c4b181528523 0x92c0d3856d0432 0xb9448082910906) (w 0x28ac24442198372 0x11c4ee821905ca 0x92e0dc85931482 0x15144c389af1241))))) (q (q (q (q (w 0x29041258b3905ca 0xaec05888e50372 0x92e0dc82e51436 0x92c52080471459) (w 0x1b92125c1b905ca 0x55c09680c11316 0x8640dc82e50912 0x92c1ef8c0082af)) (q (w 0x21da0abc07702ae 0xae415d82930f2a 0x55c51b80e1112e 0x2c00281b905ca) (w 0x86400a80e70496 0x38600a80e7144e 0xae42038a250aa5 0x224c59481b905ca))) (q (q (w 0x38603b80e10ee6 0x187c30c81a50371 0x540738a270432 0x4ca00ac21301c2) (w 0x28dc0bc8153154a 0x23241258a4103ba 0x6e417280150906 0x29041248900802b)) (q (w 0x11c4ee4015802a 0x47200ac0151482 0x2b4429f4047826e 0x1faa099c44901c3) (w 0x27a20a9c9e90fae 0x13d443f41578d26 0x6e655a8226834b 0x1f4c109c12113e1)))) (q (q (w 0x18cc06386ac8433 0x190406386ba8497 0x15ac29d839e8523 0xb9620d870e85bf) (w 0x237422483d9178d 0x13d6040813287b3 0x1984367453b81ce 0xb6436645938e22)) (w 0x24a44f846e58c56 0xff424b898102fa 0x11242b585c50ede 0x1dce13a89d907b2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,71939498793112199188775054),(6,1026919682631073931),(7,1026919682631073939),(8,1121499123834839191),(10,1581239),(23,517970588104056854),(26,15705227370),(28,6494033124651959435403),(35,864777450453893264),(43,15906463915),(46,76171514118675878886400139),(53,9334827208404408369296),(54,435806883542358030672054009992),(58,119859250954262),(68,59848248285541806252294279),(69,14362787991),(71,14362820666),(74,941358435529867409),(75,15637487750),(77,16913375373),(78,62871226962398280093360264),(89,8929224050653896802502),(92,1089987120515678387),(93,1117019166324744326),(108,599232500440088165882096926854),(112,119859250954254),(113,130307833036971),(114,837768498281513018),(115,1425454),(120,15089733908563463725062),(122,71939609680768615469858967),(128,1825580289944514897476308764278790),(129,1094477525533565062),(131,1022419930287661190),(143,1941681),(147,409875400349663254),(153,1004420926887133198),(160,91819019944070),(161,94018043199622),(162,98416089710726),(163,124804368777350),(165,2170465435548260177530916606066714),(166,14905419600110310195234),(167,92918531571846),(168,95117554827398),(169,71939757254718454488228009),(171,8670987650769452753071),(176,194621209362531),(178,2535548808413768866215935795871778),(179,1058442681200550027),(181,14351864157160289263626),(183,136354072854648),(185,10846928735012546469894),(186,10847144907794660253702),(187,10847144912192706764806),(189,8781442908838773768327),(191,1121499123834757255),(196,1040455773166362759),(198,819750800968704134),(199,1035927981531660455),(200,1035923583082487942),(201,1035927981128999046),(209,297137347494716231541116469282),(210,76171108344370895630467244),(219,133605361377415),(220,76171108344370892744507534),(223,2170465435547780508135207559380998),(225,8781690634856765464745),(229,10994520702001000833034),(230,10994736874783114616842),(231,10994736881380184383498),(235,34458075595186876176728087),(242,837765199746654346),(243,1053937981860438154),(244,1053944578930204810),(260,130845172359183),(265,1135026963200770188),(268,623993719557086377001029304459),(270,8634058116773456642074),(279,117269494144196338226946082),(293,119858981978135),(294,981886983817371675),(295,99517682008208),(304,117660630597718),(305,11289668611578937106450),(306,11289920813158069854226),(307,282270278373146871828672757766),(317,837769598330101906),(318,1089971177462849682),(319,1089973376486105234),(323,13724936103172116332626),(328,138550679928855),(330,7718191139),(344,136905506611381),(365,20106601865395866816070293120356728857),(367,8670987650769452753066),(369,97318390079534),(370,136354072313881),(372,136902151151792),(375,136352328261814),(377,136351858475181),(382,2250768515762013560846),(389,8523238035251299532815),(394,1058448728716075162),(401,7084252354570109820987),(403,2535583481010959698030963424804898),(407,2515266397298923014271456770277404),(415,1751936542890541078),(417,14362574876),(420,2332724718724998253256490438705158),(421,15704358979),(422,1769969634238857282),(424,1135012667535532079),(426,8670974137219241312424),(427,139104932905173),(430,247614304797877564227935420426),(433,12507189738243388162054),(435,1468229559387766856),(440,8781690634858845749382),(444,981886983817609243),(447,1425559),(448,1094498968963309715),(449,136903225057464),(450,105562780344367),(454,30226503135596701259284486),(457,1819518574713471015),(459,12175328519691929477130),(463,8670987650769452613770),(472,16980254925),(473,9335169527061232951468),(481,15906709713),(482,1712272),(483,134702725259445),(487,9298280542513173004488),(488,1522266157846519826),(489,1522279351986053138),(490,1522279352254488594),(492,1094498969232007381),(493,981851245260578876),(494,9187577560622870315190),(499,73148498588877949735952584),(500,8966135553199758000274),(501,599233709365912283561411625098),(506,824194469963718682),(512,9335124487216131956941),(518,1135026965348057115),(531,4243192539749491818523),(533,1425434),(539,14362787926),(540,999919527893614667),(552,194620672491619),(553,16242262243),(555,15705358563),(556,16242229475),(557,16040878255),(570,842273747377537158),(573,116010826260627),(574,138551351279680),(576,616566079062971042491446714510),(577,1121499123901980838),(578,122607827877935),(580,623997044361362731071933178036),(581,124807925784691),(582,1022435325195247754),(585,68726657916975),(596,13282196222757367775272),(597,138555109081179),(599,76473745605127274969366697),(600,136355080093873),(601,128108541313192),(602,9150657044280012767398),(604,2312442299146564760276648040136722),(609,4827792910523117849955081175556268),(612,7248289839),(613,138550948094010),(614,842269347720355974),(618,1062978719843836079),(620,1026919682631073959),(626,563013732276854829),(629,4575283480918300835884),(633,130307833036972),(634,1004420926887133231),(638,131407344877615),(659,102158438020456770957393938),(660,1094503917571096749),(661,297140974715023038385618296866),(662,112434676561689027270869044),(663,1675407239156768820),(665,136905506857129),(667,76473598089726430331855014),(669,1004420926887280796),(671,119859250954298),(672,76171366630310925731004551),(673,1135043461982617780),(682,136905574121529),(685,9187550532427432255689),(688,139104933011692),(695,14351864145614343323654),(696,563016481592983602),(697,14499438098204019736582),(698,14647012050793696149510),(699,14315123789751604543522),(700,2312442301262406305528384630046738),(701,14942159955973048975366),(702,15089733908562725388294),(703,15089887040847405711394),(704,1044962122311065775),(706,133603213631627),(707,118477903405421912725274630),(708,122607827943471),(709,262473513392659557448776220682),(710,2515266397298923009767857142906908),(711,3187043),(712,3187015),(713,1135026965348057135),(714,2069053383298060412922936460328966),(717,3350823),(718,3186987),(721,3350827),(722,282280554095039643588122443794),(725,3350835),(728,106115221545129),(730,1035908187906162790),(731,32040223973968167777648706),(732,3219787),(733,16980582581),(734,1824012829767303234),(735,1837523628649414722),(736,3318099),(738,9298276039463033012434),(739,1089951383434608754),(740,16980467917),(742,3187027),(744,1116972981198831736),(748,37480390162233999063793692),(750,12483239994),(751,102266997989527),(756,297137347494716228791800496162),(757,1089973926376145066),(758,1058448728514674830),(759,133605830647955),(760,9039972015756733325373),(764,8929174493463661822102),(765,1941608),(766,1026919683100868776),(769,30790016974873),(770,8228072111824878878862),(774,1089933786348986423),(775,1094477526070321287),(778,2398342472200115019817),(786,80273610948632),(787,1035949972367917177),(802,8929224051203585507403),(807,517972787932651562),(816,6107389999),(817,73148646198845036336513074),(819,819735405792378934),(821,837749804301860922),(823,864771402066083904),(825,963869287847886934),(827,981864992377716826),(830,58829979664410),(833,58829979664443),(835,35738087784477),(837,1135006073687965820),(838,1121529911972421813),(839,8929224051203585507530),(841,1058470172212813963),(842,8929061902373466005673),(843,16980582643),(844,100065692762251),(845,119859250700346),(846,1269774),(847,163425616307353245215308726278),(849,589328374371474593181169139854),(850,626472924439766858985140256943),(853,1089973926376087722),(863,138553096355898),(882,1116994966531817529),(888,8781708650907428143278),(892,59380809293866),(897,138553432137884),(925,130304208887976),(926,1094498968694833299),(927,284758249370291901884415885346),(928,1094498968694874259),(929,6980165667),(930,16644882534),(931,15436030057),(932,6107389974),(933,1117012566838542358),(934,12550815758),(935,1035947773545725979),(936,824256599686439062),(937,1753209),(938,74960485199096212155089038),(939,74962182506742967994745030),(940,6107389966),(941,463901001410535466),(942,139104932520117),(943,133603213631658),(944,4362534959),(945,74960485190089013101658262),(946,8043645209530870743096),(947,481917598943272974),(948,136353804664890),(949,15089733920108671377422),(950,8120705072),(951,1094477525801844870),(952,544971292731129894),(953,343045836853372833861184405476435639558278),(954,563016481123033141),(955,9150449852305317871766),(956,3154460710),(957,3691192334),(958,562985691509047338),(959,517972787932512298),(960,68723839295544),(961,1040432681274704047),(962,133605361377482),(963,707150362641645626),(964,999919527357014155),(965,2072805),(966,1135035764393689136),(967,1040432131183337622),(968,136351656370230),(969,136353804632118),(970,1121529910227468455),(971,1747451636102004802),(972,1139547611231699154),(973,1094503917638443174),(974,16309330098),(975,12550815883),(976,120410953146515),(977,120410953179283),(978,8670811988390934077609),(979,1035891143395270680),(980,1139547611231699122),(981,1094504467595583658),(982,139104933011688),(983,1044962120432017583),(984,1040432130981970062),(985,1134992872366907451),(986,68723839205405),(987,16309330130),(988,1040428282691068039),(989,16711983288),(990,8486484158686758821927),(991,102816753819802),(992,247613095872062435605732212742),(993,17780452848009836217045239751548026898),(994,481917598876090382),(995,9150639008432972570679),(996,517972787127312410),(997,71939720181062681064751242),(998,70730204047590304023756826),(999,136352328237113),(1000,1044962122311000233),(1001,1071985919098314891),(1002,1139547610224885960),(1003,1071985919098216587),(1004,66524816007216),(1005,8228076619823022727334),(1006,16980476021),(1007,2072693),(1008,8191340775256492564627),(1009,563013182521401386),(1010,16980025523),(1011,1058470169796796589),(1012,73148793777319922036564137),(1013,1058448728514699406),(1014,517946946456313882),(1015,2072685),(1016,34458075595186876176728082),(1017,247605539200129040543652315146),(1018,16980582613),(1019,139100301910184),(1020,7416487435123968778406),(1021,1134975280180830263),(1022,1094495120404332698),(1023,8389484592),(1024,11878653990),(1025,579423041849188874239067209862),(1026,136352328261805),(1027,98416425255046),(1028,8634112159971199967296),(1029,136904767873081),(1030,136905574105288),(1031,1071952929722081295),(1032,4021872150410328367174),(1033,1053945129088696492),(1034,2028404386284037923462673126735878),(1035,1116998822675251360),(1036,1135044011537268948),(1037,16644571200),(1038,1094477526070509718),(1039,133603213631642),(1040,1094496769940316310),(1041,136905573867689),(1042,16712106153),(1043,30225580753349874091950114),(1044,1094498968359362743),(1045,70730536080009972552138919),(1046,34760565358550211042435099),(1047,68726658187338),(1048,69823878608786598065922194),(1049,134702725243050),(1050,3959660566),(1051,68916704768357243251392650),(1052,385050),(1053,136123914217843328727649065152279419633670),(1054,1099011914909311159),(1055,7248601161),(1056,1071983720074674247),(1057,15089828501748160110606),(1058,1171478),(1059,73450730061794356137361555),(1060,15089887047994768236578),(1061,66527366496326),(1062,8966176068551625236614),(1063,122060220809351),(1064,544992186337779753),(1065,138555109884024),(1066,9298230999063343480966),(1067,1035949974516023496),(1068,136904768413865),(1069,623996742240588306150480822446),(1070,1071985915743019023),(1071,9187573024584159871148),(1072,5838921742),(1073,5838921754),(1074,824256049930616982),(1075,481917599077490714),(1076,68726657990698),(1077,136904768299175),(1078,1121523315976691881),(1079,8781690634856899731625),(1080,15772475614),(1081,481935191867539503),(1082,118207566995527),(1083,76171514204267911373553831),(1084,1121529911972389045),(1085,102816619602074),(1086,47832514355250),(1087,8781713157805590659276),(1088,6912925770),(1089,1663046),(1090,180241),(1091,213009),(1092,1630222),(1093,122060220317710),(1094,122060219277326),(1095,14899929102),(1096,35737819283481),(1098,999917328870269063),(1100,999919526350110867),(1101,1139547607406141609),(1102,14362787995),(1103,1269782),(1104,15089828501748159987722),(1105,123617277192009961460531234),(1106,6789226075716680278030),(1107,606225),(1108,1139513522142937256),(1109,67103463356139274192707634),(1110,122060488204315),(1111,1135006073687965787),(1112,3691200537),(1113,1237018),(1114,8781442908838840983698),(1115,134697892724818),(1116,136904701305001),(1117,102258474147866),(1118,8486367031561879601216),(1119,8043338911974282559516),(1120,37782769110019953840685090),(1121,8389484648),(1122,122060489179163),(1123,122060488138779),(1125,8191322706426317914135),(1126,68723839295536),(1127,517946396499173398),(1128,1837523629387644994),(1129,8121122857),(1130,15089733908562725429258),(1131,1121499123901964442),(1132,100616656707630),(1135,122060489056403),(1136,630854),(1137,15089751940554494763026),(1138,828762946549137542),(1139,106114617417873),(1140,12470521474612927873110),(1141,15973703895),(1142,119856431587350),(1143,1486246157188956230),(1144,37481164997557534188961858),(1145,8191322725117277823074),(1146,7181451341),(1147,1071983720075436198),(1148,120409074057373),(1149,16980467885),(1150,1094477525197996179),(1151,8412683688093364576391),(1154,481939041164943371),(1155,50033282596923),(1156,1139477233493540913),(1157,15369420823),(1158,134704335314994),(1159,122060488785995),(1160,1053939631262097546),(1161,1094477526137757862),(1162,50031738937369),(1163,13282196222757367775281),(1164,128106058154153),(1165,9335169527061232910508),(1166,522480784196984851),(1167,8121016368),(1169,8929061901822569136274),(1170,63227757641747),(1171,9335119983616638746824),(1172,8412557569709195894923),(1173,3691192337),(1174,139104932954293),(1175,16980533429),(1176,7181393937),(1177,11677933633),(1178,1269777),(1179,13623943255),(1180,1908784),(1181,2150183023526277184971203076702218),(1182,138550680191030),(1183,102816082509963),(1184,15772401679),(1185,16913465468),(1186,573487),(1187,981884781506158646),(1188,15089733922307694616582),(1189,68727597441077),(1190,14942272563556993163270),(1191,35738087759897),(1192,819754099772031030),(1193,120409073991837),(1195,14362787863),(1196,129205167055002),(1197,122060489179283),(1200,133603213394067),(1201,16979992749),(1202,1121529913046163637),(1203,1040428282691272873),(1204,12550750355),(1205,6107144206),(1207,8191340772507713200275),(1208,8966135548799832473746),(1209,1094498968963571890),(1210,73450582456316567458594962),(1211,30225580753343826241011726),(1212,68723839295505),(1213,463901001343385614),(1214,1040432681274695830),(1215,1089973926577488042),(1216,71939609680754869359984774),(1217,589329282504820461436558229638),(1218,842273747645841542),(1219,15369437304),(1220,517946396499173414),(1222,1071983720074961031),(1223,563016481593163832),(1224,806213060897169490),(1226,139095402168362),(1227,779216754316624020),(1228,136902151151776),(1229,16980222125),(1230,9150625516330956480680),(1231,601694174053664785226502627466),(1233,601710798849949524908637053062),(1234,6912925710),(1235,385046),(1236,463901001410535438),(1237,8929021365024385925136),(1238,1089970077414260850),(1240,544992183451983894),(1241,9298276039463032750258),(1243,1076480721559322799),(1244,1026922431947088043),(1245,1071959527463968941),(1246,864790096045736000),(1247,122060489244686),(1248,981890279064297536),(1249,1035945574924869696),(1251,1071958427885191337),(1252,71937949244090909535092874),(1253,9335124487216131694765),(1254,1139539913509036205),(1255,102816082665626),(1256,59927343505434),(1257,16040943662),(1258,16912711771),(1259,68726658187355),(1260,1094501718413795543),(1261,16644784218),(1262,15503966383),(1263,486447588393173007),(1264,7181393990),(1265,7181393934),(1266,1094496769671348371),(1267,968374537145409671),(1268,8670987648018593210506),(1269,1089998668675989575),(1270,8929066406522781909138),(1271,15772401710),(1272,16913219740),(1273,8486321992267675230262),(1274,1121502421430018193),(1275,999917328870588595),(1276,8781690634856295686279),(1277,8781442908838773792903),(1278,1071953480082710663),(1279,1004399485672153223),(1280,1117025756145786937),(1281,1058467972920877195),(1282,1067475718978773158),(1283,136351656190000),(1284,8781704123665549222057),(1285,842268248611438740),(1286,8191340772506639499410),(1287,1837523628649365529),(1289,563008783870550063),(1291,120410953367702),(1292,981896331680506002),(1294,517972787932479526),(1295,127005874462780),(1296,2031830),(1297,50031470288921),(1298,134704335896755),(1299,15772401839),(1300,1135035757280059467),(1301,136901480063142),(1303,1049465171914449106),(1304,15704342615),(1305,16241279063),(1306,68915892990007614341767314),(1308,1071953480082833547),(1310,792729752825061391),(1311,1071984816164249742),(1313,15571009720),(1314,15503966254),(1315,2040037),(1316,842269347921715334),(1317,2072624),(1318,73146875099735434166681735),(1319,102258474147863),(1320,102266795671575),(1321,517972787999858726),(1323,71939831077705953421156518),(1325,130857656164570),(1326,1135026964945797288),(1327,1135033558256771143),(1328,8486322008206566809616),(1329,101167351849095),(1330,4929100957977402469016370397888576),(1331,1135043460975263849),(1332,8486367065094702358570),(1333,138552827412601),(1334,8120705071),(1335,9298230999068712468650),(1336,1117021365884239977),(1337,71939498851661743459262606),(1339,58830449500202),(1340,138551350747200),(1341,981870491076845706),(1343,68727597785191),(1344,8966144543353965183130),(1345,76171477315281164759933111),(1346,522480785270988887),(1347,130304678707373),(1348,1135043461781430389),(1349,124806650757288),(1350,8412557571359201657000),(1351,16241336434),(1353,136902151102633),(1354,544998784011919430),(1355,66528238952504),(1356,129205167063215),(1357,1099011914909573335),(1359,123615100178949695544115210),(1360,3691372569),(1361,999919527357014173),(1363,73450471757835527735664806),(1364,68915671629080378624761991),(1365,70730720759141332610760839),(1369,9335169527061232910513),(1370,9298230999068712509610),(1372,1040432681274720431),(1374,1121521114201645228),(1376,1094495120404078731),(1377,98967590600728),(1378,6107389969),(1379,102816082665619),(1380,1026919682631098536),(1381,599230082330050387363522576534),(1383,119857236893723),(1384,119857236893710),(1385,1139547611231748280),(1386,8486484121854260568154),(1387,1053942374470172686),(1388,8633913996085943459883),(1389,9187482952041386860713),(1390,117660226895895),(1392,1035926881885814886),(1393,69520097636370898410143791),(1394,133605361377430),(1395,4966629423),(1396,47832514355238),(1397,842269349062525062),(1398,1139544311555645621),(1399,4362567727),(1400,35738154885145),(1401,90068884541281916531621932),(1402,32989308665885),(1403,102258474147854),(1404,1058448728513847352),(1405,14942159963120948363279),(1407,222849156487367541195838472207),(1408,1425430),(1409,4362461226),(1410,1071985917487882413),(1411,601710797078850408706309669009),(1412,1058470171944280203),(1413,247610980104277147362577801231),(1414,1837537374155374658),(1415,1824026575273263170),(1416,6863017558368784269427),(1417,10847144907794660253719),(1418,123617129618052973334986786),(1419,102816284008587),(1420,129205167054865),(1421,119859653607488),(1422,64986515114354248252702858),(1423,74962034757126900354998410),(1424,8523413698179507732623),(1425,37783396465951646178148386),(1426,14351864159359312551942),(1427,1026926829993549984),(1428,1237006),(1429,68726658187306),(1431,14362787854),(1432,309515235623463847233986035746),(1433,712718),(1434,4827792911429812183138106617438374),(1435,792729753094307879),(1436,136905506693301),(1437,481918149437308975),(1440,3691102215),(1441,2250768520160596942870),(1442,8781492448434943303822),(1443,14362787887),(1444,11878801464),(1445,101713214709819),(1446,68723839295535),(1447,73450914551757489952866442),(1448,2029367053930761338907),(1449,16644784253),(1451,2028404386283927211470834052063238),(1452,112434676557185976996626482),(1453,1662990),(1454,950361788171845811),(1455,282281160218219465731658104847),(1457,1117024111509758086),(1458,1010191112391569780620843827210),(1459,14362788014),(1460,133048558084119),(1461,11878653994),(1462,36271464324604971379605528),(1463,8929052891873461289014),(1464,1071953479747092526),(1465,819702964695744536),(1466,5838856217),(1467,8781474434036165386382),(1468,282270278373146871828672798730),(1469,15369650290),(1470,9150404794861318774800),(1471,8412544060560386654376),(1472,119859653353536),(1473,138553096011792),(1474,71939572589096243238879400),(1475,1837523628380930077),(1476,616566079062971041391935086764),(1478,481918149437284378),(1479,6752183906659150979086),(1480,981902378725490711),(1481,119857237680263),(1483,309515235623463854381952466978),(1484,1103507265045233832),(1485,119859250946183),(1486,837769592356388891),(1487,630832),(1488,1139536062064197800),(1489,16644980850),(1490,123615100178949695544049670),(1491,2535548810227415755466672986767366),(1492,1067482319538315442),(1493,1040455773703315625),(1494,56631426211878),(1495,74960116241692341310070841),(1496,65889777925243715329556520),(1497,138554170359914),(1498,9003105606937009897652),(1499,9187573050975391776947),(1500,1026919682966642856),(1501,1049464069583937707),(1502,4243233079294842822703),(1503,3959660558),(1504,9150639029324364988472),(1505,9150620990736599302200),(1506,1135026965348057102),(1507,16913465562),(1508,981887535050621074),(1509,8929061901823307538601),(1511,136347495620631),(1514,1026923531458674856),(1515,1269807),(1516,1116994970223075355),(1517,16644522042),(1518,133056745668722),(1519,136351522848936),(1522,105558955261999),(1523,16644825178),(1524,138553431654486),(1525,138555109376120),(1526,16913465567),(1527,16913186940),(1528,133048558264381),(1529,869295894964707473),(1530,133055269191703),(1531,15435874391),(1533,133048557821975),(1534,9150449854505146450074),(1535,105558955261975),(1536,1053964373293940875),(1538,105562780467215),(1539,64986847178252377344000064),(1540,6899911046515867697290),(1541,9298023770806375309376),(1542,8781690634857772146863),(1543,517963990765748250),(1544,9150638968851158327395),(1545,517946396431925270),(1546,1058448727910498350),(1547,1171482),(1548,68916999835184433292689550),(1551,7181254691),(1552,1121530463137849543),(1553,1071962826737049773),(1554,68727262240828),(1555,8780902410904737595407),(1557,463901551636135983),(1558,282280554500895037557014052898),(1559,102816284008621),(1560,9150449853946866901047),(1561,9150454355355659272360),(1562,517946396431958042),(1563,35737282363430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2540917,get4 s2540917 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2540917 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260a449c56b1345 0x224c1aa835902a6 0xf64224856b1396 0x1022449c27513b2) (w 0x15941ac851706d2 0x2a8435c489793b2 0x278431d48c98836 0x40c32e48db8c66)) (q (w 0x39c20d870f087e 0x1d5c1ad88db1192 0x11242b58897069e 0x9e413a80df13b2) (w 0x1d5e3b983d91126 0xbb420485170aa5 0x17f42b589811846 0x9d406f89d910da))) (q (q (w 0x1e644f8477384f2 0x1dbc494877307fa 0x2764224875710da 0x1f440d889668eaf) (w 0x191c0768a0a8ee7 0x1ab4185896b0256 0xc2e13a84491542 0x7ec3e8c69d0621)) (q (w 0x224c34e81209127 0x1a744b586208d3b 0x2fc18586330102 0x60c2fe827907b2) (w 0x15ac1b6849713b2 0x11243ab818901ce 0xc3c076867c8307 0xc2c46187108617)))) (q (q (q (w 0x159a185cbb30932 0xf24185469d950e 0x147c1fe848f0892 0x2d3a185c69d0ad6) (w 0xc2c2b587d303b2 0x125c0d584d9061e 0x60c28f83fd091e 0x60e4ec84490ad6)) (q (w 0x90c10083c5076d 0x26040e98049116a 0x1265cd8a19022a 0x90c185c8a71705) (w 0x1d5e1c58051044e 0x10f436089790da9 0xcf4095840d1706 0x16403782170106))) (q (q (w 0x1403089810eae 0x125c24781ab09b2 0x186125812c80b3 0x10340408757887a) (w 0x542449c7a91072 0x1ea40c4883100b2 0x146c2a682b90092 0xf642ad835907fe)) (q (w 0x276424781ab09b2 0x147c1f183fd092e 0x1262b584490306 0xae4024889301cd) (w 0x123c1ff851b0a9a 0x11240c1851f07fa 0x543b140498ad6 0xb0c2708bb080b3))))) (q (q (q (q (w 0x1ab42a588d30a02 0x14023b1c6830e1e 0x1bb63b186ed09d6 0x152c1b38b150b85) (w 0x1b2436686a70722 0x1bb436086690d86 0x170e24c846f06ea 0xfcc2e1899b06b1)) (q (w 0x6ac26c855903d6 0xff42b58497091e 0x6ac02c84490792 0x15ac1fe848f092e) (w 0x1244d988fb07fe 0x123c24b81ab09b2 0x147c28d83fd0a42 0x60c4ec83d90ad6))) (q (q (w 0x13404c81368093 0xf0c29d81210246 0x16600a82010406 0x48402988010409) (w 0x14ec02f80e700b2 0xf6405f809702c6 0x17f40c582ad11ca 0x125c0c389d90302)) (q (w 0xff424783e304f6 0x1662b581830092 0x13c425a82b3112d 0x14c42b381550ad6) (w 0x153420182ba812f 0x62e2b58491092e 0x10241e1c4870aad 0x14640c582b3055a)))) (q (q (q (w 0x60407a82ba8317 0x150c04b85fd1756 0x27641ec856b0316 0x25e02c85190092) (w 0x1dcc07388c911b5 0x14dc2b340f583d2 0xd6c29885fd01ea 0x23dc1ac899b092e)) (q (w 0x27641ec84490ad6 0x60c04b89710016 0x62e02c85190092 0x7941ad8b4f01e9) (w 0x5540d5817d091e 0x266c44b40f58ad6 0x14c40c580f50bfa 0x14644ec83d90892))) (q (q (w 0x25c4b880b10016 0x3d6024818300b2 0x21c10d80910409 0x62e0fd82128123) (w 0x11242b58091044e 0x24410182128123 0x112417682410682 0x27c2048c3c3031a)) (q (w 0x19c1db80930236 0x15ac50287cb010e 0x482033c4490746 0x19c07384f500d2) (w 0x14a41d7821280cf 0xd64204809100ce 0x1714436855b0bfa 0x17bc05680b101ea)))))) (q (q (q (q (q (w 0x25c4b880070016 0x27640c1804900b2 0x1261ec84490ad6 0xe140408ad115c5) (w 0x1f5c04e80bf0242 0xe7c00586930fa6 0x80439d8203067a 0xd3c1c1838710fe)) (q (w 0x39c2b581550966 0x19404d887e80b3 0x2e0c11c820c80cb 0x92c21e835080cf) (w 0x19c4fa812d041a 0xe2c2fd84d280cf 0x1c0c040806680d3 0x16453783550376))) (q (q (w 0xf64224856b01ce 0x1661ee854d0092 0xef2033c43d0819 0x2e12034c56b00d2) (w 0x2ad2048c35503aa 0x242049c56b1776 0x1bc03440918ad6 0x1640498091147e)) (q (w 0x112452d80490932 0xebc26940598ad6 0x2ad2034c56b076a 0x296c2ab856b1372) (w 0x211a049c4490ad6 0x454109409787c6 0x1a404b80bf0137 0x29bc0f081a5069e)))) (q (q (q (w 0x55c049809102aa 0x1241ec84490ad6 0xbac3b08a688127 0x55453781bb057e) (w 0x39c02485570ad6 0x2fc10940938126 0x11240038b9b013b 0x25c42a40f587b2)) (q (w 0x7f443f834f01ea 0x15ac0ec81db03f6 0x25e22483550092 0x2c3e9804b0139) (w 0x24c04b839f09b6 0x15ac22483d900b2 0x694034821280b3 0xe7c0ec8309017e))) (q (q (w 0x17145da83e30d26 0x15ac02c89b30a86 0x2b2202cc3d90892 0x50c42d81d902fe) (w 0x1a4c13a883d073e 0x862049c56b14b6 0x15ac0d281e500d2 0x1643a08093017e)) (q (w 0x1a622483d90092 0x1a40ed81fb0135 0x1643a08093017e 0x1a622483d90092) (w 0x136c3e9804b0425 0x15ac05f8069073e 0x1643a083d90892 0xd540ea81b88097))))) (q (q (q (q (w 0x384060806f0c0a 0x55c02c856b00ea 0x452034c4490096 0x19409040938fa6) (w 0x2fc034811d026e 0x15ac3a0809307b2 0x54025844902ae 0x9e428f404b80b2)) (q (w 0x69c432405987c6 0xaec261837e80cb 0x5640aa856b1226 0x121407340698096) (w 0xb9c54184c30127 0x5640aa856b057e 0x20411b820e812f 0x58c0bc80e70b12))) (q (q (w 0x3d655388288137 0xabc2ab81b100d1 0xf641ff851f0b8a 0x25c15d40698136) (w 0x12c04d806900ca 0x214023813280d3 0x8a40a8811500de 0x54224856b1472)) (q (w 0x291c05f85fd0126 0xafc034874107b2 0xbd415e80f50576 0x11e15d8069002a) (w 0x1a2c07288cd1379 0x39c19d85888127 0x4dc0918132812f 0x25c115824300de)))) (q (q (q (w 0x8b400a856b017e 0x45204bc1f903fe 0x25c049409b809a 0xaec15f8047045a) (w 0x1a43a0801507b2 0x8ac580404781ea 0x48408a80530136 0x45408e40938ad6)) (q (w 0x17e031805f026e 0x3d400a84490126 0x17f43a080bf0182 0xffc28f80690f6e) (w 0x8aa031c04707b2 0x1bc049c7cb03a6 0x17f4031853b0266 0x11c1ff87b70a3e))) (q (q (w 0x1a4025856b01ea 0xacc1ff851e808f 0x10f453f870880c7 0x1c2c3ac86c8812f) (w 0x4840e9811481eb 0x1d643354115844e 0x46e03780830cee 0x46c02f82430229)) (q (w 0x17c0c28123026e 0x2e6c090411b802a 0x15ac02f811b0322 0x1c0c05f8a5d002a) (w 0x1d04224804907b2 0x39a02fc04700d2 0x1d7c0c281bb0ef2 0x46e0b189290282))))))) (q (q (q (q (q (q (w 0x44c5c98b170321 0x9d440f846d0236 0x1a4023805f107a 0x11e02484490e82) (w 0xcec02fca790da9 0x102428b8553057e 0x12c41c440698892 0xf141db835900d2)) (q (w 0x8b40ff8201061a 0x308c4dd81d1168a 0x92a034c56b02ba 0x4544f8411b8d06) (w 0x15ac5c281fb017e 0xe8c0168069000e 0x63c0188449000a 0x9401483d90096))) (q (q (w 0x55402480470326 0x4540ff809c822b 0xe8c03480071736 0xb40128031000a) (w 0xa41ec84490096 0x124023818f0326 0x15ac049402582aa 0xa6037808101ce)) (q (w 0x112401487571789 0xa602380250096 0x21a034c5ef0135 0x1cf2049c0070016) (w 0xc4204dc0bf015a 0x26c01484490316 0x744115409d87b2 0x2b6037808101ce)))) (q (q (q (w 0x4aa08aca290e21 0x274076856b015a 0xef2012c029004a 0xd945d34029822a) (w 0x19d437387050e12 0x10f41df80a106ee 0x2e0c03b8887110a 0x18943bd8666813b)) (q (w 0x8a451c806f010a 0x10f431940ad848e 0x204224877b0247 0x55c550864082af) (w 0x60e21e86ba82af 0x11240ab818b8d5a 0x16405680e702af 0x1124023802514ba))) (q (q (w 0x24ac32040ad8ad6 0x2e0c0c5809d031b 0x11c2248049015a 0x69c0d4833c813b) (w 0x63e1638b6c815b 0x230c24e8327012e 0x1c1438486ad0daa 0x10f4220834b0cea)) (q (w 0xb240c7409789be 0x10ec4f08c2d06be 0x1a2439186bb0dc6 0x25c39687110de6) (w 0xbdc28480ad1766 0xfcc04e8a5d02c6 0x11c02580490892 0x20fc3844097804a))))) (q (q (q (q (w 0x1b04190831f1762 0x10f422084df184a 0x2454320409d9766 0x63e36786bb015b) (w 0x29740ca809d0e22 0x25c5da85210892 0x1240258047004a 0x5417a8b7e804b)) (q (w 0x12e2b28024808f 0x162411b8081171d 0x15ac03284c301ce 0x1ac03a409782aa) (w 0x39c2618247026e 0x15ac04b80c1134e 0x5422480250f16 0x1ae1ec809b02aa))) (q (q (w 0x26c5cd812109e9 0x15ac11380e70322 0x80c39d804907b2 0x1a5c02385670402) (w 0x1124012878b00d6 0x26c0908132812f 0x11c2b3820307b2 0x943c5806b0d2e)) (q (w 0x1a6224806900de 0x5403480970eed 0x1e2c0358697008e 0x295c5804069804a) (w 0x80403480c100c6 0x1ac34b80470ace 0x11e012878b0ad6 0x18fa031c7470a95)))) (q (q (q (w 0x1ae43878069922a 0x1f3c035cbc300c6 0x12404dc521012f 0x945da85310892) (w 0x27c4b8409d808e 0x30c435341338fe2 0x1d6458587488323 0x1bac33d86b30876)) (q (w 0x2a5c20b84610e12 0x10ec09941a58a96 0x1a0c4f083c906be 0x694395871f0e1e) (w 0x4ce5e08bc30a12 0x47e2b3811f0679 0x2741f98133057e 0x2ed429085310092))) (q (q (w 0x11e2248025008e 0x1aa04ec11f0049 0x148404e82bf0892 0x2ed2035c049176a) (w 0x124224806b0136 0x1bc060860480d7 0x19843ac874901ce 0x13bc1aa8be717b6)) (q (w 0x17242b5844910fe 0x1a5c012804700d6 0x1a5c0124047804a 0x1642248bc880d7) (w 0x1d8440d409b808e 0x1cc2099c7cf013b 0x4a4031824b0cfa 0x1f3c09980e702a6)))))) (q (q (q (q (q (w 0x1d12031c30f01da 0x221c30e4153952e 0x6bc04441a582a6 0x692044c245034e) (w 0x4c4044833d057e 0x3b40a78063102e 0x15ac04d830f0f3e 0x11c02c84490092)) (q (w 0xff41ff83c900d6 0x18e02585170a42 0x145c03187511039 0x12e02383ff0096) (w 0x18e1be83b106b1 0xb7a044c56b160d 0xdcc1a784f303c6 0x3b40d2409b800a))) (q (q (w 0xf6403180990622 0x1464290806b0092 0x11c012878b057e 0x1a8c1da84ed03ce) (w 0x1dbc1b5802b06b2 0x1241ec856b0136 0x11c28f84490f16 0x4c40d24063804a)) (q (w 0x191a0d2c0ed14f6 0xa9c0d7c6ad087e 0xd641c483c5012a 0x69418881e709da) (w 0x1124012878b07b2 0x30415f8049008e 0x27f403582ef102e 0x148428f82530ad6)))) (q (q (q (w 0x102428c80471052 0x20a402c80df00c6 0x1a640318409008e 0x6cc2b380630812) (w 0x940d681a9036a 0x12c414815500b2 0x2740734063808e 0x15ac19e82290f9e)) (q (w 0x9c016806300d6 0x164025882901be 0xcec40d4095808e 0x2720d2c22d013b) (w 0x8b41bf8c190f9e 0x37c0168027012a 0x20a402c80250f16 0x25603580470096))) (q (q (w 0x1dbc01581a502f5 0x159c2b581550136 0x943c58a350f9e 0x20a428f80590892) (w 0x18c024806b008e 0xae02580950812 0x27631c8c2b0c51 0x274301841b0d71)) (q (w 0x23fc426409d8f9e 0x1e2c1ec82df09da 0x942b380470892 0x20448887d082f7) (w 0x5ec04e833d0136 0x112401580e70ace 0x147c1298155004a 0x12403580471052))))) (q (q (q (q (w 0x12c04a840900c6 0x12e5dc830c8057 0x12e02589630bf9 0xbc4073833d0139) (w 0x2f7a031c25304ea 0x12e02580630d3a 0x9d42b382011709 0x12c5ea869d03a2)) (q (w 0x1e2c023806b0056 0x962b58049004a 0xc2a015c8871705 0x90c01540478722) (w 0x11242b589bb1516 0x9428a85651516 0x3b4215831101da 0x10f4014402b8622))) (q (q (w 0x11244d380810496 0xac0ec81d101ce 0x14542b282751516 0x30bc215402b804a) (w 0x2a2c015830f01da 0x11c5d9402b804a 0x184449586328093 0x239c02486ad0097)) (q (w 0x18e00a84490e06 0x18c035c4550121 0x540128a8b0482 0x92c4d340638892) (w 0x1d6457b86a68123 0x2040488015012b 0x18c0738449002a 0x80461940638056)))) (q (q (q (w 0x5403185670d2e 0x3d2031c0251516 0x26e5c180770ffe 0x11e38880470e65) (w 0x26e11682430136 0x1b0436a89790c21 0x2122023c047087a 0xb243c0409d8582)) (q (w 0x135c1c588a682f7 0x2ee4100809b1706 0x11a0d2ca8b08ce 0x15ac0d2804780d6) (w 0x2040248060834b 0x2b8c3ac80908093 0x6e422a80488373 0x11240d280e70102))) (q (q (w 0x126031802b004a 0x69604080950121 0x39a0dcc02b0892 0x12411681b9008e) (w 0x18c01580250892 0x1ac3ab8028808f 0x940238a8b0486 0xc7457840498892)) (q (w 0x74e21e86ac8373 0x1a6c5c081230372 0x1c4453b87328247 0x1bc11381bb0246) (w 0x18c226856b0092 0x2a2c121806b0056 0x11e0128449008e 0x11c024c1a501cd)))))))) (q (q (q (q (q (q (q (w 0x115a023c02b0892 0x245435c406b91f6 0x48e20d86cd0e1e 0x3fc0a586150981) (w 0x18ac31f83910fb2 0x18cc31486230c5e 0x48c31d86350c5a 0x1a5c226806b08aa)) (q (w 0x18c02380251516 0x2c02023c4490056 0x13bc10084570f06 0x145415c80c10ace) (w 0x1ae34b88050aca 0x1d64466822d10b9 0x18b4319862b0c82 0x39c121861e8247))) (q (q (w 0x23341de808100ee 0x2c141c58a79045a 0xb8c30841a58ad6 0x4ac443808110ba) (w 0x16a41328af283b7 0x15bc2bd822f0b42 0x8b442e812d018a 0x3ec25b81eb0ad6)) (q (w 0x233418e894f01ee 0x1c4436086d503b6 0x15ac33a86e70e0a 0x1d640d2885c83b7) (w 0x48c0ed84cb0ad6 0x1ac14d856b0a12 0x1f6a091c4570892 0x11240c3809b1696)))) (q (q (q (w 0x76e5a680e6834b 0x112421e86d5034a 0x69622a84490d36 0x26c114806f0051) (w 0x6942c980e7030e 0xa622a84490ad6 0x26e040849301e9 0x11c03580290245)) (q (w 0x94545802b00c6 0xaf44cf82228053 0x15ac0bc8b77091a 0xae0148247004a) (w 0x11e123856b13f5 0xbbc20487f906e5 0x15845948247008e 0x88c11484c700de))) (q (q (w 0xf8c01584550ad6 0x59c0128047029e 0x25a031c029048e 0x6a456984490fbe) (w 0x9422a80630356 0xa412381670056 0x18e01482471532 0x23f2035ca9901c1)) (q (w 0x18204bc1df020e 0x25436040618eb2 0x1ac04b844900c2 0x11c0a7802b0892) (w 0xa41238167004a 0x5543ca8bec8057 0x1b2023c0290352 0x11c1144061826a))))) (q (q (q (q (w 0x91c2b5802b00de 0x249a015c0630052 0x14c42b085331046 0x11e014802508ce) (w 0x1b543058ac50d79 0x64411f833a80c7 0x1c3c11f87d880d7 0x18c0358ac50d5a)) (q (w 0x185c5be8a9680d7 0xc34031806b0c3a 0x14542908455098e 0x112402385650ace) (w 0x187a031c02b004a 0x12c015843d031a 0xac22480630316 0x1e940d689128097))) (q (q (w 0x6c45db406382f2 0x55455e8adb056e 0x106c2ff406b82f2 0x11244ed8ac50c3a) (w 0x12c031806b17b6 0xae01580250052 0x12e125843d0521 0x39c0ab80470265)) (q (w 0x198437240638056 0x1d8415f88a504ea 0x1124040823713b6 0xac07380630b12) (w 0x145442f402b808e 0x5540128abd104a 0x18c0158bed0052 0x159404d85928057)))) (q (q (q (w 0x130c07380638b12 0x19415e881d0a2a 0x55423384490ad6 0x9401584570302) (w 0x145403140658052 0x28e415b891301ce 0x123424a81b1036a 0x15ac0c080650806)) (q (w 0xac22b80290892 0x81c0248063804a 0x1dec31640658892 0x18b448a86bc80d7) (w 0x155a036c6a90daa 0xbec5ed4097895a 0x31c19b8129054e 0x3fc0a5409b858e))) (q (q (w 0x18cc311862f0c76 0x26e04d862b0c6a 0x38635c841b0c51 0x25c0ca806d0136) (w 0x15ac03280e71412 0xac22b80290892 0x2c6a032c063004a 0x2aac08187cf0676)) (q (w 0x18c224822d0362 0xac22b817d00ca 0x2fb2036c0250052 0x102428980978aca) (w 0x8a4043836d13fe 0x5f42b5806d1472 0x94014802b08ae 0x21e063862c80db)))))) (q (q (q (q (q (w 0x26e114806f0e99 0x1942b582470112 0xa4015845702fa 0x1c0a036c06d004a) (w 0xac22b84ad0f5a 0x40c012806d0052 0x1b42568aab00ca 0xac22b802902fa)) (q (w 0x1ac3544065804a 0x18d4311897680d7 0x1ab2036c2370ef6 0x1124035806d15ae) (w 0x39c01583bf068a 0x39c040806300ca 0x1454409402b80ca 0x20ac59a40638aca))) (q (q (w 0x1960aa856b08ae 0x1ae01485b10055 0x1ac4e384c70acd 0x1ae01280290ad6) (w 0x4ac0a98bd90495 0x20408f82bf134e 0x11c22485650a42 0x54073802508aa)) (q (w 0x2ea2023c06b0056 0x11c2b285670a2a 0x20ac04d4047804a 0x15940318515048a) (w 0xac01481550ad6 0x192031c025008e 0x11c0318049048a 0x5401480250892)))) (q (q (q (w 0x1e5411440258056 0x4b4073806f048a 0x5412581550122 0x24642ab404785d6) (w 0x11c172404985d6 0x2a4c07340478c66 0x106c024873880c7 0x15ac023843d0c82)) (q (w 0xa4012802b0892 0x4b407e8b78804b 0x31c48a8129054e 0xae2b287388053) (w 0xa2023cb390049 0x1c441408509059a 0x159435d86410de6 0x9422480470056))) (q (q (w 0x14d429c89428053 0x2d4a014c0250052 0xa401284491672 0x192419686ce8053) (w 0xb1c151402b8f66 0x1ab436a86330496 0x1dc40c140478892 0x11c2a9805f0956)) (q (w 0x94c49780290892 0x11e012828f0526 0x154c04a8209140d 0x11c149828f0ad6) (w 0x94497827100be 0x18ca023c4490052 0x1b04024c31d15e2 0x19635686d50e22))))) (q (q (q (q (w 0x24bc0148449008e 0x4a2023c02504e2 0x11c18780ed0096 0x11e2248025125e) (w 0x24bc023843d031d 0x24bc032404b804a 0x11c22480250052 0xa5c04b40298096)) (q (w 0xac413683ff0572 0x2f1a023c029004a 0x11c28e88790a72 0x1124012802904da) (w 0x134c39d84da804b 0x107416982da8053 0x1b4427384e90c5a 0x1444129878e808f))) (q (q (w 0x12e284844d08b2 0x1cda032c0cb0c71 0xc14183831d04ba 0x19603286b280d7) (w 0x1b61308015086d 0x201c05781470a3d 0x213c1ce84070866 0x226012878507be)) (q (w 0xeec1d383470b6d 0x2561bd8b0c8123 0xc0402181ed0b15 0x1f6439840978606) (w 0x1b8204dc6dd0d6a 0x2a52065c6db123e 0x2b3c1bc40f586c2 0x1bc0408b708207)))) (q (q (q (w 0x221c30341078ad6 0x1b52091c12901ae 0x1ab20a5c633058e 0x28fc0734153973a) (w 0x15ac09689a700de 0x55e5f286d282ab 0x1c2c37a80f50e11 0x5432540f58e1e)) (q (w 0x59e16682d90c8e 0x27920bcc40f170d 0x59c3104181804a 0x60e1bb85be82cf) (w 0x63613b80af0f1d 0x63e364844f0d8d 0x1d6a0d2c9f30d69 0x16840e741e3838a))) (q (q (w 0x11241ef889483cb 0x7ee1e5890683cf 0x7f6396832d0cad 0x1c1438d8a850ded) (w 0x2a320ffc46508be 0x11a415d82bd036a 0x8160038a4c8407 0x20a41f480b7103d)) (q (w 0x6d425a420984ea 0x152446042138922 0x86e16882d70433 0x15c415380a507a1) (w 0x15fc00a82850c8e 0x1ffc45181f30c96 0x129c4748451184a 0x17842e6854b152e))))))) (q (q (q (q (q (q (w 0x105c5868b0f0f2e 0x275422081670822 0x156432686430ca6 0x29ba0b3c65d0a46) (w 0x1d6c5af422f8fce 0x582130c1c50ece 0x5342c78afb12f6 0x98411882350aee)) (q (w 0x15b2130c1c51426 0x10fc32c4271804a 0xa8e610840484f3 0xab61ef80251419) (w 0xefa157c4fb1819 0x85e037821713d6 0x4ec09f8a770cfd 0x1ff4498870e8563))) (q (q (w 0x144041804d0c3a 0x115c39887410ba2 0x1d6438740518e6a 0x14430781e70d9a) (w 0x1d52028c73500de 0xaec40e8b1f051e 0x140c280dd13ce 0x2d8c13841e7802a)) (q (w 0xacc02881e68567 0x4fc25e40518a12 0x253c5ab41e78276 0x77c27c822e8567) (w 0xc4449a89aa845f 0xade0ef83331532 0x5435b8bfb134d 0x21c439442bd8d42)))) (q (q (q (w 0x5445886b685a7 0x16c09042db8c7a 0x1b7c5f884c880b7 0x1a8457782bd0d42) (w 0x283a090c2bd0dbe 0x243c1de42bd8876 0x4a4052842885bf 0x8fc52542e381f2)) (q (w 0xbb6513812085cb 0x4a202bc0570acd 0xc42177c0c71686 0x4840ee82f1913e) (w 0x30417842f58182 0x48426685c685e3 0xe2c4ca430185ea 0x4a4076830b886a))) (q (q (w 0xbc40dd872f0182 0x5841af89e0863f 0x15bc2f084c10f2e 0x3e421d894d084a) (w 0x1c6c37786810e1a 0xe2c43443218e5e 0xc8418f84350e6e 0x4a409680ed007a)) (q (w 0x1cbc06083010026 0x262178c2f10376 0x2661d083af0756 0x9e01680270bd9) (w 0x171c40380af0629 0x48417a82f1004e 0x41408485c6804f 0x1b7c18e8304805b))))) (q (q (q (q (w 0xa745b7410585b6 0xb6e15f82530182 0xbc615f82ef0c79 0xc1c19d82db0251) (w 0x1d7450042db8dbe 0x26b419d860d0d6e 0x1b7c11681050e6e 0x1cdc17286de85eb)) (q (w 0x90c180c61b020a 0x1cda17ac2f50242 0x91c18042e585ca 0x2e8a17ac12105ea) (w 0x26b4180c5650a7a 0x41439b82450482 0xcf2082c12105ea 0xbba082c10505e2))) (q (q (w 0x41436f863d058e 0x30c11e85a4820b 0x1b7c38d812905b6 0xc6431e86b7002a) (w 0x41435b80150dbe 0x4161838305050a 0x49e1e680cf024d 0x2f72082c1050d95)) (q (w 0x1c3437c843d09ba 0x1cbc0948bf50892 0x4840dd810503be 0xb6e5b48128820b) (w 0x20cc21e85650e6d 0x186c1238b45135a 0x4ac443806f020e 0xb6c37f84490e1a)))) (q (q (q (w 0xbc6082856b0242 0xafc35b8ba10571 0x233419d88270e6e 0x8b412389ab0486) (w 0x1d6444381070c36 0x1124094870d0182 0x1c7438d86ef0d02 0xbc436581050242)) (q (w 0x41416d86fe820b 0x1cd414c8552820b 0x4dc15f82d9023a 0x47631e83330676) (w 0x1b7c00a892b0d6d 0x120c5e541378c7a 0x196c08e89ad034e 0xb6435b87350232))) (q (q (w 0xce419d8891057e 0x3b4090808d026e 0x466116863d020a 0x476466887b0d95) (w 0x1cd408e85bb0e6d 0x22444d682d90d6e 0x186c4d582470676 0x3b4090822d0232)) (q (w 0x1bfa08cc63d020a 0x10f438684491466 0x306208ec3010e6e 0x1adc0d4877b00de) (w 0x48438e8015067a 0x22441638c26826f 0x2b6c35b80c70ef6 0x4dc36f8a8f0e6a)))))) (q (q (q (q (q (w 0x46431e856b0242 0x2fd208cc11d135a 0x1b2c07f870d0892 0x4842b581191376) (w 0x584260411d820a 0x174c29383610772 0x1cbc0dd89490bc6 0x4b442e810700fe)) (q (w 0x3dc3778681023a 0x3fc38684490dfe 0x15ac08c89bb0d96 0xb9208ec1050242) (w 0xc4430d86cb119a 0x9040fc82430dbe 0x3b408c811d045a 0x1e3a082c121020a))) (q (q (w 0xb8c2be4119851e 0xe444f1807b00fe 0x1a0439789e10306 0x47621d871b0dde) (w 0x47409bc10505d9 0x5860dd8220823b 0x20fa0c1cba5141d 0x60c5b6837b1022)) (q (w 0x10d4076807f0252 0xefc470838b072a 0x1bbc340835b0776 0x47438681050e36) (w 0x14020d3c7290a8a 0x138447088f508e2 0xddc19f87968533 0x30438d86ef0d02)))) (q (q (q (w 0x9e08280270d96 0xeec1c5889f0869 0x69c20580c1004e 0x13ec39482990dfe) (w 0x48408e870d0ada 0x2202013c1050e5e 0xd5c01383f30c8a 0x4842b684fb0e52)) (q (w 0x2e8c08e870d020a 0x30941458336804f 0x2e120d3c8491146 0x26b44db802d132e) (w 0xfbc1f886ff0a82 0x28cc14b82eb06a6 0x11bc2a785571032 0x1c3409085450952))) (q (q (w 0x1264222865b023a 0x1b7c00a8b0f0bce 0x1bbc1bd8b0d034e 0x1cdc3ff88c30342) (w 0x1c6c082872f004e 0xb4a013cba30d02 0x2bcc12a857f093e 0x5415b86b70d96)) (q (w 0x157427483390dbe 0x81c38d86810a0a 0x1cdc25b81050242 0x9e09b8026805b) (w 0x1cdc01687ff0e5d 0x1e5c2df892d0b3a 0x14145cf837b09ba 0x90412289ad0a0e))))) (q (q (q (q (w 0x8b4090871b0dde 0x155a016cba3004e 0xcec15f822d1272 0x8b45d1802d0dbe) (w 0x61c3134027804e 0x2d0c19b402d830a 0x2d6c58241058252 0x1bc36c81ad151a)) (q (w 0x61c27d82230bda 0x182a08ec01503be 0x3044728083110a 0x9cc08e897d14c6) (w 0xc3400a81870bda 0x126410b411d83be 0x30442287b08243 0x2af459041378f1e))) (q (q (w 0x61c20a86e110e2 0x75455c80150da6 0x7843168187163a 0x1b8210bc015026e) (w 0x2b241708273882a 0x18b410b8229035a 0x7540f08b1d0da6 0x13ec0c386d9026e)) (q (w 0x141a09bcab9002a 0x88c090c22d0242 0x26f400581d51392 0x1b8451588b904fe) (w 0x4dc27d8187082a 0x18b400a811d0da6 0x2992005c0150d22 0x1e0c11189f9036a)))) (q (q (q (w 0x85e27d8187002a 0x2ee44de82010f55 0x115413682170362 0x61c00a86d90f36) (w 0x4843d84217826e 0x301c4914121842e 0x4840f08bb904d6 0x61c00a86d91796)) (q (w 0x48610b8137023a 0x1b5418384270781 0x11343d78a1706b6 0x17e42fe886f036a) (w 0xa3c0dd81d500de 0x1e0c11182290bbe 0x85c013800b0242 0x47435e813704a6))) (q (q (w 0x1a4427d81870db2 0x1e844e0400b802a 0x13ec0c383710782 0xabc1ad800b0dba) (w 0x263403780150d22 0x1a44005845309f6 0x26340f48151002a 0x13ec0058453009e)) (q (w 0x28aa027c0150d22 0x12d400a8691030e 0x1fa402782291772 0x114c27d81870db2) (w 0x13e00a86910016 0x80c52481c313f9 0x13c0e88309151a 0x160427d81870db2))))))))) (q (q (q (q (q (q (q (q (w 0x54348800b08a6 0x47600a8b1e809f 0x13c55c84fb0425 0x1a440c3800b08a6) (w 0x21141144121802a 0x61c36c82e11772 0x2ae4437878f0182 0x13ec0058453009e)) (q (w 0x13e09080150d22 0x13c3d8806f077d 0x1a4422982af06b6 0x1b8a027c0150016) (w 0x295c28a8b2b0ac6 0x27e4307878f089a 0x28e40dd866f13fa 0x1a4427d81870446))) (q (q (w 0x54027800b0dba 0x4de44487ae8243 0x54348822d1272 0x4da049c0930242) (w 0x1ec40fc82510362 0x13ec0c380930452 0x5460280150d22 0x2b0453b86d48127)) (q (w 0x123404187b10376 0x11343c7800b0dba 0x2ae417081870426 0x91c4de804f04da) (w 0x5434884fb0486 0x105436941218126 0xb8431686e10242 0x91c4de826d1572)))) (q (q (q (w 0x13c00a86910486 0x2ff408e41218126 0x2cac371411d802a 0x474170873b0ac2) (w 0x6340dd87830dba 0x2c741b8844d0016 0x28e4027866f04ee 0x1ee427d81870446)) (q (w 0x5434880930242 0x2c17382728017 0x9dc58e86d30c5a 0x88c51c87b90cde) (w 0x13c04981210f06 0x54348818709f6 0x24e1c5882c8017 0x47652984ff0415))) (q (q (w 0x1e02090c5231849 0x113c4eb41378f9e 0x1dc4468884831b 0x6d605385108363) (w 0x5920e1c43b0f2d 0x96c1304165838a 0x7560b2825d04aa 0x143a0f4c973004d)) (q (w 0x7e612e8c35115a 0x255c076806f025d 0x1e42101c271002a 0x1e2c5c482178c06) (w 0x9c421b825316e6 0xc3c00a833d057e 0x22a2101cc230406 0x9460d48223925e))))) (q (q (q (q (w 0x308c12882030451 0x85c5b94203867a 0x87c1868253042f 0xd3c1b7421f886e) (w 0x53c2b3803309e6 0xce57688a90bde 0x181a0a7c217086d 0x540a7407780ee)) (q (w 0x22c019830f04a6 0x15942988015057e 0x2bb445481b30352 0x87c11081dd067a) (w 0x159445485310352 0x2bb454c833d057e 0xce00a84fb08b6 0x54019869705e5))) (q (q (w 0x88a019c203067a 0xce01982450482 0x92400a8123086d 0x1594149830f01da) (w 0xeca045c2451152 0xcf4352897f03be 0x22e01980150116 0xcc04581d10d55)) (q (w 0x545b34033802a 0x11b45cc40338066 0x48e28f80268117 0x29820a7c01514a1) (w 0x6ce108820d0472 0x12ba101c28f0679 0x278c38742178f76 0x2c6430e421f8e62)))) (q (q (q (w 0x13405a85d1010a 0x1360ef830d12b2 0x11243808bcf0259 0x2d6086889900de) (w 0x20e04280830ba1 0x11241de88c7110d 0x2d4041861d00de 0x18745e788848447)) (q (w 0x88c38080b50106 0x134037821e8107 0x604013404d8106 0x1b8c09086dc8107) (w 0x1fc0788178816b 0x91c12180088303 0x82421b421f8ad6 0x3e4093422380da))) (q (q (w 0x9741608096824f 0xf7c0134239833a 0x91629a80268483 0x114a128c455004d) (w 0x142413e425b8a12 0x9ae28483ec84c3 0x9a136c531004d 0x145c013427387ca)) (q (w 0x9d613a802684ef 0x206213ec50908b1 0x1424059427f8a12 0xa3e284868e8167) (w 0xf3a149c975004d 0x259401342978a12 0xabe28488768533 0x27b215bc961004d)))))) (q (q (q (q (q (w 0x1ea401342b98a12 0x6de0db802685a7 0x2a2216dca9b004d 0x1d7c01342e58a12) (w 0xbb6284891a85d7 0x9a178c5091565 0x25c401342f58d1a 0xc5657280268603)) (q (w 0x17aa18fc697004d 0x142424443218a12 0xcfe2848aca864f 0x9a1a0c5090d29) (w 0x142406c434b8702 0xd3e28487e881b3 0x9a1a8c785004d 0x2a0401343558b0a))) (q (q (w 0xdbe28483ea86db 0x9a1b8c50907cd 0x142433143798f32 0xdfe3ce802686fb) (w 0x9a1c0c5090d55 0x142403540898112 0x96012802680d7 0x9a02cc059004d)) (q (w 0xab4013427184e2 0x1460288026855b 0x8120ffc50903fd 0x208401342058a12) (w 0x2e628480b88707 0x13a104c209004d 0x14241d9404f8a12 0xe1e4978026870b)))) (q (q (q (w 0x1b72013c223004d 0x88e36a86bd10e6 0xe2636d864f0da9 0xade15b8aeb0621) (w 0x321cec2410865 0x12f2121c2470486 0x2b5425e4247889e 0xf24341439f8df2)) (q (w 0xe8e24d8a528743 0x1b243638bbd0d4d 0x1b745de86a88757 0x97443343af8db6) (w 0xece57c80e68763 0xed635387810d75 0x10121dbc7590d59 0x2c4c15243c38892))) (q (q (w 0xedc35343c5854e 0x7a40588314876f 0x2bc1c142938526 0x10cc02a81b70cce) (w 0x156120802506a2 0x28fc004435192ae 0xf36207838c8013 0x2e3a1e7c5890015)) (q (w 0x104c31443d98182 0xf7e164833687bb 0xc8e01583230dc5 0x2dea1f1c2bf130d) (w 0xf960af837f16ba 0x57c0ac83391379 0x37410243e782ba 0x16041f5c0bb07d3))))) (q (q (q (q (w 0xf9a1f6c46908ce 0x22ba1f3c0e7046e 0x57c0ac815d0f16 0xafc19383ec87df) (w 0x26f45a6878101ce 0x1124362878b0d16 0x5640ae83ef0e0e 0xf7c1f1432782be)) (q (w 0xc7419386b10f02 0x1b144de878b0d16 0xc9e0af815902ba 0x137c0d3883f1619) (w 0x8f4374867908ba 0x5740af8159137a 0x13e449b802887c7 0x233407383e30e32))) (q (q (w 0x1b144de8467169a 0x5740ac878b0d16 0xc9c339802982be 0x57c0ae815915c2) (w 0x119c27b86f0864f 0x15445d743e3864e 0x26f423682a5057e 0x58c0af815d02b2)) (q (w 0x119c23484f70922 0x1604358825d0d62 0x1b14234846707c6 0x155415243e3864e) (w 0x1244358816304ba 0x11b423384fb0b02 0x484390832708d2 0x26f418e83e30e32)))) (q (q (q (w 0x5643c5868b0d8a 0xc741f3815f02ba 0x5644de878b0d16 0xc9e362815d02be) (w 0x39c2c0802915c1 0xdfc33982531676 0x10f438382db07ca 0xc74234846d08ce)) (q (w 0x5644de878b0d16 0xc9c362815d02be 0x29bc27c81da8053 0xdfc129877d0376) (w 0x119c19380290e32 0x5644de878b0d16 0xa6362815d02be 0x230c11e81a70129))) (q (q (w 0x1ba433c845d0ffe 0x5740af8159137a 0x135438c878b0d16 0x57c0ac846b08ce) (w 0x1322014c02902ba 0x5644de8aef0aba 0xa4073815d02be 0xa42b487248053)) (q (w 0x261a014c46b08da 0x242c15382bf059a 0x195447c82530c6e 0x1ac41f78707088a) (w 0x1e2c3458029002a 0x2560af815d02b2 0x1dd425284e51661 0x19e422e872105ca))))))) (q (q (q (q (q (q (w 0x14043ff81a10dd2 0x5404a83e50d8a 0x1e2c34584df0052 0x76e0af815d02b2) (w 0x1eec15f890b119d 0xf9436286b103b6 0x76e0148015012a 0x1ba433c82c30431)) (q (w 0x57c0ae868b0d62 0x1e2c17288d302b2 0xa400a809507ca 0x5665238721082e) (w 0x1c540b184f70921 0xb940ac8a971312 0x76c38c8a470e42 0x119c04a86c507ca))) (q (q (w 0xa400a86b108d2 0x1d8435e40298f16 0x5665358738812b 0x1af20aec4110dc1) (w 0xd62015c3230056 0xa441b415f8052 0x3e014800e83b7 0x1f52006c0290019)) (q (w 0xa453942198052 0xb6e0148a8c8587 0x2b22172c0291551 0xa45bf43238052) (w 0xd66014836c864f 0x2c9a1b6c0291251 0xa45dc437f8052 0xf96014848087c7)))) (q (q (q (w 0x90a10fc029043d 0xa400442438052 0xa613884368013 0xfec054836307a9) (w 0x4a401e807f06c2 0x14ac19c40a9825a 0x120a1b1cc25066e 0xb960ad82e105ca)) (q (w 0x233214fc29f0675 0xf5618e87810472 0xeea1f3c1ef1275 0x2bd21a2c347068a) (w 0x76c21943478636 0x203c09641db8732 0x5fc19143998676 0x3f4095417f85ca))) (q (q (w 0x30c54f42e580f6 0x3e446a43ed868a 0xb941f68129025a 0x19b436b862d057a) (w 0x202426043ef868a 0x9422543f1896e 0x11dc43a851087fb 0x100e458864087ff)) (q (w 0x442204c3d702bd 0x64a088c43512b6 0x9820c9c5ed0fd6 0x21ac11444158fca) (w 0x8f421f832e883b 0x9443844278476 0xa7c3578976804b 0x269c040820f0272))))) (q (q (q (q (w 0x1f3c3b0442b868a 0xddc23b44538666 0x2eb433d44558942 0x1bea22cc139027e) (w 0xddc4f0445d97ee 0x120a233c3450386 0x6ae17388590356 0x25621aec34506b9)) (q (w 0x2382234c86301da 0x1664468817506c2 0x3ec03f857b0afa 0xd144d38129025a) (w 0x6fe1a281be88d7 0xa236c3450ae9 0xd142bd4003868a 0x12161a2857c8903))) (q (q (w 0x23c2243c3451141 0xd142ec4489868a 0x123e1a285bc891b 0x16fa248c3450f2d) (w 0xd141a64495868a 0x125e1a2856e869b 0x238a250c3450ae5 0xd1439f44a5868a)) (q (w 0x12ae1a28948894f 0x3c2256c3450d3d 0xd1458640f1868a 0x12c61a28b64895f) (w 0x5aa259c34515f5 0xd1440a416b868a 0x12f61a28b24896b 0x2e1a261c34509d5)))) (q (q (q (w 0xd1408044c7868a 0x99e1a282668203 0x2bfa266c3451085 0xd144bb44d3868a) (w 0x135e1a28a0e89ab 0x1f0a26cc345174d 0xd1441d44db868a 0x13a61a2876a89cf)) (q (w 0x2db2275c345104d 0xd1446844ed868a 0x5e61a2817889df 0xaf210dc3450435) (w 0xd1415942bd868a 0x13d61a28b228567 0x2e5a0eac34503a9 0xd140e144ff868a))) (q (q (w 0x60e1a281828387 0x5920c0c3450301 0xd140544165868a 0x93608b824c8153) (w 0xe721a2c4490fc1 0x1f424245098892 0x4ac17e83388a27 0x2384207848c85fb)) (q (w 0x145e02c82928a2b 0x12ec0f8c1f10959 0x13ba28cc39114ee 0xfdc252851b91c2) (w 0x249426940d181a2 0x241228ec02f06c2 0xd342cb451f872a 0xa74094417382e6)))))) (q (q (q (q (q (w 0xfc2c545298606 0xc0c61a87590632 0x14ae16082c504ba 0x91a298c4970aed) (w 0xd841e0411d823a 0xa241bd81a28783 0x8620d1c3390676 0x25f2144c25b0ab6)) (q (w 0x5ac0e141198232 0x1a2439182e5082e 0x212424a4533887a 0xdb643d836c8a6b) (w 0x1abc29bc4850579 0x2a8406280c30cca 0x121229cc2e5134e 0x4b4094807f01f2))) (q (q (w 0x199435782bd07da 0x180429b453b85ca 0x9245f945418c26 0x1fc1f780f90a82) (w 0x24ac3bd82c70252 0x14e4073853b018e 0x18422a1c2bf05ca 0x52c073854991ce)) (q (w 0x92c35689a7110a 0x9241f245438a86 0x39c03786110e1e 0x221403a82cd0296) (w 0x92c35689a7025a 0x190c07c85368297 0x288c094807f0ca6 0xb9429d80c70ef6)))) (q (q (q (w 0x52e2b585430296 0xe642a0824907dd 0x1fc0b1825f0452 0x1dec15482a700de) (w 0x14ec07380c71256 0x1b52166c2e50a72 0x58c11483990492 0xaa4073806f0c22)) (q (w 0x1ab44d3812d110a 0x15ac0a582cd0496 0x67c05e80ea8297 0x3dc25e82b30b06) (w 0x11d4360824d129e 0xcdc1cc81f3030a 0x1b5433a87050676 0x12ba05ec0ed002a))) (q (q (w 0x1c142dd87110832 0x112433a807b090a 0x5340f5832700fe 0x2ddc33a87050902) (w 0xafc03788850c22 0xb6438782d5059e 0x4b403d807f017a 0x5436a856b0252)) (q (w 0xff40a589a701ce 0xdb436040eb8892 0x3bc07b81410ca2 0x3b40c280eb013e) (w 0x22143088b770252 0x269c073812d00de 0x11241fe814b0ad6 0x120c5158b1081d7))))) (q (q (q (q (w 0xb6438780eb033f 0x39c03f80bd057e 0x15ac4d3812d0252 0xff40a580150daa) (w 0xe9c1de40bd8892 0x7ae02283bc81d7 0x31433a87050306 0x112409280eb024a)) (q (w 0x1d743fb42b3817a 0x8b422081070e22 0x2f9c0c180e90676 0x1bc03d80e70c0a) (w 0x314159812b1072 0x19d436a80bd0182 0xff40a580150e0a 0x3e424b40bd8892))) (q (q (w 0xfb4096812900fe 0x10f45ac40c585ca 0x31409e813f0292 0xaf424784910bea) (w 0x52620c841b0876 0x52e23084630a01 0x11241fe80bd0292 0x23ec4cd8288817b)) (q (w 0x52622483fd0ad6 0x141c28281f70345 0xa2611b84d483ef 0x61c0cf42b38102) (w 0xa220cfc44907fa 0x20405e86230c6a 0x67e1e7819f01ce 0xb9c17081491585)))) (q (q (q (w 0x19020a4c0bd033e 0x18cc0a4819f887a 0x226a0a4c0bd0892 0x266c56142cd8356) (w 0xd5c166837502be 0x10f4320875d09da 0x151431986350876 0x2f422483f30292)) (q (w 0x1b5407f86bc8293 0x14941688a9685ab 0x18e424a876d1092 0x105c21d86230c6a) (w 0x12a193c63f0c66 0xd9c06082130846 0x8b42c883990f06 0x287c3b681c3066a))) (q (q (w 0xc9c0c3846f082e 0x18cc1fe856b07e6 0x18d400a862d0892 0x12e05e81490c7e) (w 0x12c0a4c2b301cd 0x5431686350c46 0x2420e404b817a 0x23ec2dd8ac3043e)) (q (w 0x119c20b863b0c7e 0x39c03785ff0922 0x20e4095888702d6 0x188c31a856b0252) (w 0x70a004c2e50876 0xef400d8377092e 0x84e07c84250776 0xb9421e86410012)))))))) (q (q (q (q (q (q (w 0x18a431986350c46 0x84e17282128013 0x1fc10fc4a10b0d 0xc9e17287590e92) (w 0xdb6172816b0921 0x112405e804b0011 0x12e0b3865e8013 0xf8a05ec39b0869)) (q (w 0x59e114822b035a 0x39a05bc0b704d5 0xafc2ab41ad8442 0x1d2421d836c8453) (w 0x84c1b681288733 0x19fc20b839b8876 0x121427743a78e2e 0x140118098879f))) (q (q (w 0xeec1ad840b01be 0x10d4219838b07c2 0x1bc30c80ed0492 0x31c3bd892b0252) (w 0x18ec01a80150d6a 0x8e03f84aa800b 0x1600284490069 0x19fc15e80c50385)) (q (w 0x18ec20c870b0e2e 0x242b64005800a 0x5455086b4806b 0x1600280e70c76) (w 0x148429185650e65 0x262423984508133 0x131c21d832f11d2 0x15fc2e0848f0bc6)))) (q (q (q (w 0x232c15340c5829a 0x68427f80c504ae 0x1c5c33f80990a96 0x2400286dd082e) (w 0xcdc0f984110dfa 0xa6c00286dd0136 0x3e409440998a8a 0x6400d8a1c8137)) (q (w 0x10c02284c08037 0xb841e38552808b 0x2421b806d018b 0x141448b850081bf) (w 0x159c26e850b089e 0x123c47d85e71462 0x1d4c31983cb0876 0x9b4318840f0c6a))) (q (q (w 0x70e29080091442 0x159c11680e3020d 0x12344cd8b9f01d6 0xfdc25240e38c6a) (w 0x6040944107819e 0x38c2638107099a 0x18d40e1842111f6 0x18c45f7840f0c46)) (q (w 0x6a40b340e38012 0x554073806f1486 0x242b589a7025a 0x2b0c166895702ab) (w 0x2fbc510853d01c6 0x245f785650012 0x606004844a81c7 0x235a02ec05d1309))))) (q (q (q (q (w 0x8c24341a98f7e 0xc741fa84af01f6 0x188c31a80150c5a 0x11aa0e1c0090c62) (w 0x233c15580f70332 0x18a44ab825d10c6 0x18c431186350386 0xabc24141c38012)) (q (w 0x39a124c8b905ce 0x254c4d3826d83a2 0x11142578621020e 0x18d406282491586) (w 0x70c04785590c46 0x18c420780e30302 0x2b0a062c0091442 0x39c4e781a902aa))) (q (q (w 0x255c43189a701da 0x70c04780c50c52 0x24318840f1442 0x173429340c581c6) (w 0x12bc248835d020e 0xfd407d80f70882 0x18d400a862d063a 0x38c318840f0c46)) (q (w 0x2406281810842 0x12ac25741a98c56 0x255c094812d00fe 0x188c31a862b0352) (w 0x240718631081e 0x70e22283428353 0x9d4004830f0216 0x6a4062818101c6)))) (q (q (q (w 0x10b43df85528493 0x2c02122c2f5048a 0x255c0e1810b06b2 0x60406281a90492) (w 0x9140aa80e30012 0x6040d4824912ae 0x31606280091442 0x80426489bb01cd)) (q (w 0x15ac5f7856709ba 0x37c33980150da6 0x104c21b806d0356 0x38e0048a21018a) (w 0xc3c086810f02a1 0x30c26c405d80ba 0x39c4d380811072 0x4c5f4895303a2))) (q (q (w 0x604071855900ba 0x1bdc06f81ab0ce6 0x106421b806d0ce2 0x3140048a210826) (w 0x19d405487088013 0x30e18c833880bb 0x39a062c0a90e55 0x13fc57840df88d2)) (q (w 0x546240859881c7 0xcd411c415582ea 0x1ec07d812e8303 0xb2c0ba85970942) (w 0x4be12e88cf0556 0x304a0bac34f1339 0x238425341a981ae 0x104439581ab86c2)))))) (q (q (q (q (q (w 0x23841a441c388b2 0x1c7c1b0807f07f6 0xf420784110d0a 0x146a0e8c12d0252) (w 0x2f3c0e84239820e 0x118424841d18822 0x113c03f8477092e 0x23844928395134a)) (q (w 0x11641b088810356 0x9265a683d4848b 0x84609d81390421 0x25f2157c8630f99) (w 0xc741b1416782ce 0xb3606b83508597 0x31620886850189 0x59a170c10709dd))) (q (q (w 0x30403781870232 0xdb208cc1290256 0x1b0c36686a7082e 0x5ac23341678876) (w 0x1c7c35c8731030f 0xe8420342f585ca 0x1aea19ac0090d6a 0x4a4429843d0a66)) (q (w 0xd260048a268687 0x12441c882e3092d 0xd3e17286af0d6a 0xd4606b802500d9) (w 0x16a21acc00910e1 0xa1405182650966 0x46627d811886bb 0x1b3453680e70426)))) (q (q (q (w 0xe5636086c30cd2 0x39a1d0c66101cd 0x3fc08cc8390232 0xe561ca89db078f) (w 0xa9c21e8257084d 0x6443ec8167066e 0x1b0c33486cd0d4e 0xf960b5857687c7)) (q (w 0xc6418b803f047a 0xc1c27587590e92 0x1a1435c825d0606 0xe621f7c0ff0e3e) (w 0x24741c64399882e 0x130c28084610a8e 0xf244f083bb052a 0x8ec205840706b6))) (q (q (w 0x1db403f80c100da 0x1d643a48411082e 0xd0c00483ef0ab2 0x276c1ca83e301fe) (w 0x1aa448a862c8687 0x1af416a86d50232 0x68c28343438686 0x19a410981188347)) (q (w 0xe564ed83c70d86 0xcdc1538285084d 0x19a436181670fb2 0xf1e21e86a70d9a) (w 0xd4417a43e38322 0xe9a17ac6850d72 0xac41e4834f0d06 0x10440368025080e))))) (w 0x1fc21d82f5082e 0x243a480c10eb2 0x961a1839507c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(2,15705055338),(4,223),(5,127005874454574),(6,98967590600843),(7,98967590600851),(8,1121499123834839191),(10,1581239),(13,517972787932028935),(17,1842004685469474831),(18,74961924193759347010658369),(19,1017933376915390550),(20,130854098452566),(21,1135012671697158205),(22,999899734335611001),(23,517970588104056854),(25,139102583791803),(26,1949911),(28,6494033124651959435403),(34,58830448975883),(35,475406758482051995899944968226),(36,8043343415573171626039),(37,1135043456009134108),(38,1116995523670302840),(39,1040432126954569774),(40,614088990132466720600023302258),(42,986406528108871734),(43,16980205739),(44,1017931725836279922),(45,707149813825806475),(46,8486484121303363805206),(47,138553096405056),(48,475422174168031671867029930120),(49,136902151053358),(50,1035927976699158551),(51,1135026965347786779),(52,1116958684392939575),(53,76166569679625006266794010),(54,14362820694),(58,119859250954262),(59,100065222246415),(65,118207567519858),(67,105557411684375),(68,129207314866290),(69,134702188298408),(71,14362820666),(72,477436542123049030),(73,61357228578518425515024411),(74,864793386929291311),(75,2150183024130998385228195511517224),(76,8633621225280014581815),(77,6107086867),(78,123616354697175890575892514),(84,4206321569051258929174),(86,1134975281925677111),(89,8191336271657536372851),(90,76170960576705790703304764),(91,981901281160552563),(92,950359589014364275),(93,1117019166324744326),(94,999919527558070411),(97,35738087718957),(98,9150620951152436109334),(101,1117019164310503472),(104,450407795184123927),(108,569519521498012310903213572211),(111,1058448722608185390),(112,16644489270),(113,309515235623459345283357622297),(114,837768498281513018),(115,1425454),(117,630798),(120,1841990941238583302),(122,74962034928281280326819930),(128,222846737750257574251306500102),(129,119859250954267),(130,292766415130648598),(131,224855966629911),(136,8191340768108592988298),(138,1135035763588563019),(140,15503646746),(141,8043600130098921431063),(142,4243233078741328805926),(143,16980123832),(144,563016481593188412),(145,124258908258418),(147,6107619347),(151,20106906165908874219174759964470296582),(153,136352328237103),(155,9150449851752340004923),(160,91819019944070),(161,94018043199622),(162,98416089710726),(163,124804368777350),(164,95664223035426),(165,101),(166,14905419600110310195234),(167,106115354804247),(168,1328580582980009990),(169,981886985562406939),(170,252553672137058329290067755014),(171,117660629598255),(172,138555109851260),(174,136352327458880),(175,14228750536),(176,792729752825872427),(178,309517352276634317415055220770),(179,74960263824607592638070807),(181,1751930493898776586),(183,136354072854648),(185,247610980104223099219649814534),(186,614090199095229364622322950259),(187,10847144912192706764806),(188,224307083665437),(189,563016478237351991),(191,9187320822454533054599),(192,2332739577933814432211241909231662),(193,30225949548601065989029894),(195,32342455433363877276082186),(196,1040455773166362759),(197,138553096323126),(198,563013182521401435),(199,8634112156672665083962),(200,9150449853955188408377),(201,71032878246906568029356166),(207,16912179224),(209,4427677980589633667106),(210,8634112154473641828406),(211,1012672735015357649503190843426),(212,517961789863288870),(213,4243228575144587485218),(214,792727004046802990),(215,119858982518838),(216,14899929105),(217,8486322008206566834190),(218,517967838720516115),(219,120410952753266),(220,562985691509088281),(223,264949393471234821048244518918),(225,9150620951703265689687),(229,10994520702001000833034),(230,10994736874783114616842),(231,10994736881380184383498),(232,136347160207447),(233,119858982264886),(234,37782879916581337575055394),(235,34458075595186876176728087),(237,581898921927759630940306096266),(241,3948067134974747607087),(242,14905446625006609326090),(243,7248633891),(244,1017933926738837618),(245,1812054027),(248,32945368614000418885812230),(251,4427677980590506115106),(252,67103463184996986633248810),(253,517963990765748283),(254,9298194926832661831741),(255,119861129666661),(257,106115020251312),(258,6863013050369096867955),(260,8338910223695779127410),(264,3154403342),(265,54981688573979),(267,9335174024061777281193),(268,139104932692168),(269,4612230993569080877090),(270,8634058116773456642074),(271,212942008510136900825406062598),(273,70730204092665331416711215),(276,16712007737),(279,1135036313881764015),(284,450407796190756887),(288,120410953375858),(289,810745251450986635),(290,8486020244494430691400),(291,517973337956999210),(292,37783175091530655351660599),(293,119858981978135),(294,119859249913883),(295,99517682008208),(296,129208120270962),(301,15705333875),(304,819754100241612915),(305,11289668611578937106450),(306,11289920813158069854226),(307,34456525915544701768908806),(309,981901281160478835),(310,102815948431406),(312,15973671026),(313,120410684416114),(314,102816619585650),(315,134704335839346),(316,128653330301019),(317,837769598330101906),(318,15436898419),(319,1135044010866016371),(323,13724936103172116332626),(324,450395700019347470),(327,8191340774707407962227),(328,138550679928855),(329,8338914727845095194738),(330,7718191139),(331,9298280535914895179891),(332,1121520564580032626),(335,292764215570391063),(337,75264635322574959778914514),(342,8080642280469719826546),(343,8634058111278113284122),(344,15704219683),(345,54979943850018),(347,842269347921576050),(348,6899915549564329934963),(350,224307083698201),(353,8781519472781755277454),(357,309521281802273096545872601122),(358,986388381603389463),(361,1139547610090455154),(362,981890284365807643),(365,842273747646120104),(367,122060488785934),(368,450407796593410071),(369,6107512851),(370,745483),(372,136902151151792),(373,102816619511922),(374,9335169522659562455155),(375,274752016621166617),(376,9335169522659562496115),(377,136351858475181),(382,292766414593712142),(384,8338874179505261527154),(389,9335052420821168250922),(394,120410952876146),(399,16980582514),(400,842273197957398643),(401,98967590625448),(403,27506235501955558878150674),(407,2515266397298923014271456770277404),(410,70730093367145103488409654),(415,549710364068530686742135750771),(416,6863017558368448749683),(418,986406529451647123),(419,35738087735325),(420,1925295),(421,1017933924591100018),(422,216060746367048),(424,8671010148419644088343),(426,102816619257970),(427,139104932905173),(428,1925351),(430,282268767068293895154347204623),(433,309521281802273096545872609314),(435,1468229559387766856),(438,30226503140100302296072215),(439,579423041849184339849221587059),(440,69521425964111185747443827),(444,1139547610090717298),(446,70730646814484620961644594),(447,106114953076896),(448,842273197487636595),(449,999919528229126258),(450,9335169522659897999475),(451,16980025458),(452,69521278273011672465014826),(454,30226503135596701259284486),(457,1819518574713471015),(458,1117019715812147383),(459,12175328519691929477130),(460,4464562475832187478050),(461,450409995348402210),(462,999919528229159026),(463,8486484121854327742506),(464,11677687867),(465,544998784011919398),(467,1053908840372461623),(469,579425458483194323611368767535),(471,579425458704555252495883436079),(472,4243233054552609906714),(473,1058448721131798574),(474,9297996782740225589302),(475,981886985562406926),(480,56630687907854),(481,120410953367750),(482,88859811129698100147765288),(483,74960263824607593108029496),(486,30226503189641546055172102),(487,30226355566126819415506950),(488,1522266157846519826),(489,1522279351986053138),(490,309519770349819128640803627054),(492,6751801091344908345358),(493,981851245260578876),(494,12214526006),(495,66524816048183),(498,247604632505755320172889169930),(499,2150183024433192946639856491315210),(500,7932937721842857205875),(501,614087780911499202441300533363),(502,1841990940970115082),(503,74960115971445022419066939),(504,69520318695538267999698986),(506,824194469963718682),(511,64985297345479569671209010),(512,9335124487216131956941),(513,138546787049498),(516,986406530055766216),(518,1135026965348057115),(522,1139510773296545907),(533,100059920597039),(539,14362787926),(540,999919527893614667),(552,194620672491619),(553,136351656189999),(554,66527366496329),(555,15705358563),(556,15435751459),(557,16040878255),(558,15436791910),(563,213312437256283),(565,247614304170548639289955237906),(566,1787947744971800582),(570,842273747377537158),(573,116010826260627),(574,138551351279680),(576,1823976541990764550),(577,1121499123901980838),(578,1841990940500246534),(579,1842020078632157194),(580,4575337524115909935176),(581,124807925784691),(582,4575242939725829963804),(584,213311967297608),(585,68726657916975),(586,224307083575368),(587,1751918947952836614),(594,1842010732783394834),(596,13282196222757367775272),(597,1842004685469474822),(598,17531121683048928624328710),(599,224308761493576),(600,123314344774361545485942794),(601,1823983689890152463),(602,247605841542286926641138581510),(604,2312442299146564760276648040136722),(606,1751932692922064902),(609,558506284291784748),(611,224307083542557),(613,138550948094010),(617,27202970916779489044348943),(618,3689641575109122867214),(619,224307083575321),(621,2170465433734650055646644197867538),(626,563013732276854829),(627,16616668450029234759063359578326515718),(628,1842002486446235662),(629,3689641581156973805602),(630,4427668984937130295320),(631,224307083665484),(633,130307833036972),(634,4612231013909173436450),(638,131407344877615),(639,37782621536066815012438050),(644,120410952908914),(649,15089648340169805389834),(650,4575242939726568144924),(651,8338914727844826472562),(652,264948790447220592726694248454),(654,2332732146364311439159080280834063),(655,58830449238027),(660,270248417060904986),(661,19109802622441666067871925993745006618),(662,112434676561689027270869044),(663,1675407239156768820),(664,247603725516224686323537100806),(665,1134973632658202647),(666,30225949719759844008140834),(669,100061665476633),(671,119859250954298),(676,8043649707083251269648),(682,136905574121529),(685,9187550532427432255689),(699,14315123789751604543522),(700,2312442301262406305528384630046738),(703,15089887040847405711394),(710,2515266397298923009767857142906908),(712,3187015),(714,2069053383298060412922936460328966),(717,3350823),(718,3186987),(721,3350827),(722,282280554095039643588122443794),(725,3350835),(730,1035908187906162790),(732,3219787),(733,16980582581),(742,3187027),(744,1116972981198831736),(750,12483239994),(756,297137347494716228791800496162),(760,9039972015756733325373),(787,1035949972367917177),(807,517972787932651562),(816,6107389999),(819,819735405792378934),(821,837749804301860922),(830,58829979664410),(833,58829979664443),(835,35738087784477),(863,138553096355898),(882,1116994966531817529),(929,6980165667),(930,16644882534),(932,6107389974),(933,1117012566838542358),(935,1035947773545725979),(940,6107389966),(941,463901001410535466),(942,139104932520117),(944,4362534959),(946,8043645209530870743096),(947,481917598943272974),(948,136353804664890),(950,8120705072),(952,544971292731129894),(957,3691192334),(958,562985691509047338),(959,517972787932512298),(960,68723839295544),(963,707150362641645626),(964,999919527357014155),(966,1135035764393689136),(969,136353804632118),(976,120410953146515),(977,120410953179283),(979,1035891143395270680),(986,68723839205405),(988,1040428282691068039),(990,8486484158686758821927),(991,102816753819802),(992,247613095872062435605732212742),(994,481917598876090382),(995,9150639008432972570679),(996,517972787127312410),(1001,1071985919098314891),(1004,66524816007216),(1006,16980476021),(1007,2072693),(1009,563013182521401386),(1010,16980025523),(1014,517946946456313882),(1015,2072685),(1017,247605539200129040543652315146),(1018,16980582613),(1021,1134975280180830263),(1023,8389484592),(1025,579423041849188874239067209862),(1028,8634112159971199967296),(1029,136904767873081),(1030,136905574105288),(1033,1053945129088696492),(1042,16712106153),(1047,68726658187338),(1050,3959660566),(1052,385050),(1055,7248601161),(1056,1071983720074674247),(1060,15089887047994768236578),(1061,66527366496326),(1063,122060220809351),(1064,544992186337779753),(1065,138555109884024),(1066,9298230999063343480966),(1067,1035949974516023496),(1072,5838921742),(1073,5838921754),(1075,481917599077490714),(1080,15772475614),(1081,481935191867539503),(1086,47832514355250),(1089,1663046),(1093,122060220317710),(1095,14899929102),(1096,35737819283481),(1102,14362787995),(1108,1139513522142937256),(1109,67103463356139274192707634),(1112,3691200537),(1113,1237018),(1115,134697892724818),(1117,102258474147866),(1118,8486367031561879601216),(1119,8043338911974282559516),(1121,8389484648),(1122,122060489179163),(1126,68723839295536),(1127,517946396499173398),(1132,100616656707630),(1135,122060489056403),(1136,630854),(1138,828762946549137542),(1139,106114617417873),(1140,12470521474612927873110),(1141,15973703895),(1142,119856431587350),(1143,1486246157188956230),(1145,8191322725117277823074),(1146,7181451341),(1148,120409074057373),(1156,1139477233493540913),(1158,134704335314994),(1159,122060488785995),(1170,63227757641747),(1177,11677933633),(1179,13623943255),(1180,1908784),(1182,138550680191030),(1183,102816082509963),(1184,15772401679),(1185,16913465468),(1186,573487),(1187,981884781506158646),(1189,68727597441077),(1191,35738087759897),(1192,819754099772031030),(1193,120409073991837),(1195,14362787863),(1204,12550750355),(1205,6107144206),(1207,8191340772507713200275),(1213,463901001343385614),(1218,842273747645841542),(1220,517946396499173414),(1223,563016481593163832),(1224,806213060897169490),(1228,136902151151776),(1235,385046),(1236,463901001410535438),(1240,544992183451983894),(1247,122060489244686),(1249,1035945574924869696),(1254,1139539913509036205),(1256,59927343505434),(1257,16040943662),(1259,68726658187355),(1261,16644784218),(1262,15503966383),(1263,486447588393173007),(1264,7181393990),(1267,968374537145409671),(1268,8670987648018593210506),(1271,15772401710),(1272,16913219740),(1274,1121502421430018193),(1275,999917328870588595),(1281,1058467972920877195),(1294,517972787932479526),(1296,2031830),(1298,134704335896755),(1299,15772401839),(1303,1049465171914449106),(1310,792729752825061391),(1314,15503966254),(1319,102258474147863),(1320,102266795671575),(1321,517972787999858726),(1327,1135033558256771143),(1329,101167351849095),(1331,1135043460975263849),(1334,8120705071),(1336,1117021365884239977),(1355,66528238952504),(1360,3691372569),(1361,999919527357014173),(1379,102816082665619),(1388,8633913996085943459883),(1390,117660226895895),(1395,4966629423),(1396,47832514355238),(1397,842269349062525062),(1399,4362567727),(1400,35738154885145),(1401,90068884541281916531621932),(1408,1425430),(1409,4362461226),(1412,1058470171944280203),(1418,123617129618052973334986786),(1429,68726658187306),(1431,14362787854),(1433,712718),(1435,792729753094307879),(1437,481918149437308975),(1440,3691102215),(1443,14362787887),(1444,11878801464),(1446,68723839295535),(1448,2029367053930761338907),(1452,112434676557185976996626482),(1454,950361788171845811),(1461,11878653994),(1466,5838856217),(1478,481918149437284378),(1480,981902378725490711),(1487,630832),(1497,138554170359914),(1502,4243233079294842822703),(1503,3959660558),(1507,16913465562),(1511,136347495620631),(1515,1269807),(1517,16644522042),(1525,138555109376120),(1531,15435874391),(1535,105558955261975),(1536,1053964373293940875),(1540,6899911046515867697290),(1541,9298023770806375309376),(1543,517963990765748250),(1544,9150638968851158327395),(1546,1058448727910498350),(1547,1171482),(1551,7181254691),(1554,68727262240828),(1562,517946396431958042),(1563,35737282363430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2540917 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102c45f835b11c1 0x1b4060831d0636 0x10440828337082e 0xbd600482c90d82) (w 0xe54012870f0d5a 0x11842318502804b 0x1b54330800a8687 0xe64354434f8d7a)) (q (w 0x1b5436b866d069e 0x9601286e10d7a 0x1104167857f09ad 0x23343ec86ba859f) (w 0x73424085a0869f 0x6c600481b0839b 0x2450181db0869 0xe561a480e683b7))) (q (q (w 0x1aea1f1c0090ad9 0xfde16486650436 0xff633486c30565 0x1fc255844109dd) (w 0x139a20dc12d0252 0x8ec11e807b00fe 0x68a20ec4eb025a 0x1fc09740c38186)) (q (w 0xa5432e864701ee 0x20d4094812d134e 0x102c1e180c10792 0x2f4204412f8012) (w 0x2f600481090866 0x65c00e815102ed 0x197412e834682a3 0x24f20bbc6cd0d72)))) (q (q (q (w 0xae0bb802b07be 0x30a0bac4fb02e9 0x39c34286cd046e 0x20411b82fc8347) (w 0x39c53681a285fb 0xd6412d846f02ea 0xda405e85d082eb 0x624203840b07c2)) (q (w 0x107406080d700da 0x1b3435c81a302ee 0x96c237871f0d0a 0xc9442440bd8012) (w 0x118429a4347898e 0x13c400685010502 0x57c2b3817d09ba 0xf241eb8225052a))) (q (q (w 0x44421a842f00a6 0xefc470838b00de 0x4bc1ad83690776 0x2427d822d08de) (w 0xea442088e080a7 0x14c08b848c8223 0x14e0a584210ab2 0xfdc08b87810919)) (q (w 0x4440a580530056 0x1db403680e709f6 0x108420b841114da 0x2f6c1ac825b004a) (w 0xd640128175017a 0x1d9c0a887c48057 0x2044d380fb01ee 0x11bc14d804f0232))))) (q (q (q (q (w 0x105c24a404f8cda 0x66c1e240538882 0x166c58a854b1312 0x148c272816500a6) (w 0x1ec0b540bd84ba 0x12342488bbf106a 0x20427d80e68233 0x2f408c80eb0222)) (q (w 0x11bc20b804f0d52 0x19b412d80250842 0x1b7437086bd0dae 0x1a22015c3590056) (w 0x68a027c13d0efa 0x2f6004846f13ba 0x1a1a088c00913b9 0x4be079831b0a52))) (q (q (w 0x5460048081137d 0x104403641758482 0x444073817502fb 0x2f605e802b004a) (w 0x1b20bac11101cd 0x4e461b419b862a 0x26fc120806c8347 0x204012802b02ba)) (q (w 0x57600480bd0016 0x8e09680230251 0x8c06980cd0909 0x14c47a8118844b) (w 0xa4c226851f044a 0x1af436b866d0842 0x5f420b86a90dba 0x941ac802b02ba)))) (q (q (q (w 0xaca012c0bd0dc2 0x1b2015c71f0d0a 0x9e438540bd873a 0x9e6341876482bb) (w 0x39c102847b01b1 0x57413c82bf1072 0x30408184070792 0x576004853f00ea)) (q (w 0xe6213cc3e90c4d 0x4bc09d86510ca6 0x40c29f8177186a 0x7b42c641038536) (w 0xf7c3278851054e 0x1b1c0c781670fb2 0x19a436686c90322 0x9414d86c10d86))) (q (q (w 0x131a081c103022e 0x23120bbc3250afe 0xf24049431b8012 0x1db40fa84c28127) (w 0x126c3668501082e 0x156401286cd0d8e 0x81405d4325896e 0x1d2c35c80e70182)) (q (w 0x9e2102c0090056 0x105c24442798012 0xf0e35986af06d3 0x29b4073817d04f2) (w 0xf160128559040a 0x15da1f7c3ef0e1d 0x30d21fbc4bd0296 0x65c1fb812b147a)))))) (q (q (q (q (q (w 0xc640b18139003a 0x1dc41168105062e 0xfbc3ec82c907be 0xa6c12e845301ce) (w 0xc9425b801d878a 0xc9600483ea832f 0x12f41e2c07b0255 0xcdc18b857702d6)) (q (w 0x60411d823d01a6 0xc9435c84eb083a 0xac0d580e700da 0x1b3439586850e3e) (w 0xfae21084b70303 0xfde01281970bba 0x70e13c81c300d9 0x8f406983170b29))) (q (q (w 0x10741ef87710476 0x19ec359825d0fb2 0x52c1b444098e26 0x39c0e1840906d3) (w 0x108425b855914da 0x941fb819707d6 0x5f413c8932832f 0x9414d820507d7)) (q (w 0xfbe1f786cc840b 0x65c2ac81030d4d 0x5cc0b580228207 0x23d41b28491092a) (w 0x4e411e851f08ee 0xe8c3b6849b089e 0x40c00e814b0812 0x81422983ef082e)))) (q (q (q (w 0x744036401d804a 0x1cac01580e7064a 0x1232081c02507d6 0xf7c428823b02ee) (w 0x1a9c20b88f50fb2 0x1b3436486c7031e 0x176a0bbc6c30cd2 0x147c47a8447044a)) (q (w 0x1cc435c844f025e 0x5ca0e8c6850e56 0x212c47a823d0042 0x6941d184170a0e) (w 0x5ce24d86b50d5e 0x30404c844f07fd 0xb2420882a700da 0x102424d817304ba))) (q (q (w 0x40c229817703a2 0x108401281970ab2 0x8b40b0401d803a 0x105c10d854a8133) (w 0x1b3c363849b0a46 0x1ce2081c6690d9a 0x58625b872d06d2 0x24ca0b9c43d0301)) (q (w 0x1ab20bbc025064a 0x10f40c0c7050492 0x5cc208806d02ee 0x70c0734177804a) (w 0x5dc2108173169a 0x12dc012810302c2 0x105c10d4177803a 0xc7419b82c90cca))))) (q (q (q (q (w 0x40c0b0817302ee 0x40e25b801d004a 0x13fa0b0c5ab00a5 0x58413183df10a2) (w 0x252c22a850d0156 0x1b1c0c785230a16 0x1b0c33486cd0d9e 0x58641f84ae8157)) (q (w 0x1cac39881a709be 0x13d20b9c71f0d0a 0x252c2af81210cfe 0x1e040ce81730a46) (w 0x2ac4a1831d119a 0x76081801d004a 0x1402055c6e5066d 0x10d416a410389c2))) (q (q (w 0x1b820b9c00901da 0x12dc01286db06d2 0x24c0b94177803a 0x1af407682d50866) (w 0x9e435440938012 0x270c20b836d01ce 0x40c36b866d0102 0x5ce36d849b0dba)) (q (w 0x39c13c81190d51 0x19b404089c3082e 0x40c0b986bd0dae 0x4a436d849b117a) (w 0x202436e80930256 0x9400e86e102ee 0x157c17d88aa8233 0x11c00480ed0a46)))) (q (q (q (w 0x1af436b866d05aa 0x4a4074862c808f 0x148c36d8a97008e 0x9400e86e10232) (w 0x19a43618212803b 0x17c42b240478d82 0x1dc2055c0ab0ace 0x3fc4ed40e982d2)) (q (w 0x24dc0364047808e 0x3b4395831b073a 0xb415d41198012 0x14240be41698012) (w 0x11c076811902e7 0x2a2023c025003a 0x189a08cc3c1024a 0xc540bbc00901ba))) (q (q (w 0x30406b819a832f 0x1b3c05586c68337 0x4a2055c0250d9a 0x1420d3c06d179e) (w 0x2401580e7144e 0x8ec273402b834e 0x146275807b047a 0x1c3c01580690d71)) (q (w 0x2ac023801d004a 0x1ab433e86b48057 0x4ac040839480d3 0xcec04c8306834f) (w 0xb44f382bf04a6 0x1bc004862702d2 0x39c09480c10256 0x2ac01580251072))))))) (q (q (q (q (q (q (w 0xb6015817d008e 0x19ec35983990e11 0xbd204cc3690296 0xc041e480690d06) (w 0x115c09480c10106 0x218c3c941c3896e 0xb404c81c300da 0x2ac015801d004a)) (q (w 0x12142e9402b808e 0x3041c1402d87a6 0x51204cc0090252 0x2ae00481231802) (w 0x1b406484110c7d 0x11c00e81290132 0x244df402b8056 0x1c3c33089ee808f))) (q (q (w 0x1212064c0090d9a 0x2431380530026 0x48e1fe89ee80a7 0x1b0407e80f900a5) (w 0xf6a029c6c30cd2 0x14e029831d01fe 0x69a042c08501cd 0x9401580c900a6)) (q (w 0x1b0416483c680a7 0x87a0a2c15302f6 0xb6433280a3007e 0x1e040bd8303060a) (w 0x4ac00b8a51063a 0xfcc02981450252 0x99a0a2c0c90056 0x2ba443e80fd02e2)))) (q (q (q (w 0x1b04353819110c6 0x5c600e80250d8e 0xc0c18280cf0971 0xb5c0a986af0252) (w 0xc741a7878102f6 0x1b44a5805302e2 0x156400e80c9028a 0x156403340538056)) (q (w 0xb421440678d82 0x5c03d839105c6 0x1b2403381290256 0x14c01586690d82) (w 0x1c3a016c3f3003a 0xfd418e80ff07b6 0xac0168053863a 0xb40298768805b))) (q (q (w 0x15e4153402d8056 0x3a42bb40539362 0x14c069816b04ce 0xcac45d80fd01f2) (w 0x1a9c0c8894b07be 0x19a436686c70d82 0xb401580250d86 0xb40158137003a)) (q (w 0x14e0cb86cc805b 0x3b4210890f0231 0xb4029806d0012 0x943638669003a) (w 0x30418a8adc80a7 0xb400e80530252 0x24076839c80a7 0x49424384ee80cf))))) (q (q (q (q (w 0x1a1438f80c50882 0x19c03680fb0842 0x7b45a68af28193 0x167c2d382650efa) (w 0x31406a846d0006 0xcdc16888cd08b2 0x39a074c29b063a 0x169c1328b3b02d2)) (q (w 0x31406080d50006 0xb4415f829b08b2 0x1084074831d066e 0x32403680f701f6) (w 0x118c2af406780ce 0x9403340c988ca 0xac029802d003a 0x7b406485a480cf))) (q (q (w 0xc140ce80cf0506 0x233419b81290606 0xc74033809900da 0xac00e829b00a6) (w 0x29c2694053805a 0xb2033c2a7025a 0x24076801d073a 0x29c4d88578805b)) (q (w 0x35c19b82a70656 0x74015802d00da 0x1b1c36686690d86 0x14c0c886a7004a) (w 0x14c3538a4f0252 0x960158053026e 0xae01282d5034d 0x12142e98bff07a5)))) (q (q (q (w 0x19b410e807b014a 0x1d243ac801705aa 0x7401586bd0daa 0x3b40b9402b804a) (w 0x30418a817c805b 0xac370802d0252 0x125200ec025003a 0x84426a40258206)) (q (w 0x176c07584468057 0x10741128125005b 0x3ec07f86750e0a 0x10aa029c24d02a6) (w 0x29e0738099846e 0xe82074c23d0675 0x19d406140f98222 0x39c1fe823701f2))) (q (q (w 0x3e623785450222 0xddc1bd88c311dd 0x7207ec5b9069a 0xb1407440f981f2) (w 0x46603f8b4081d3 0x48a06dc0db0105 0x19841ca41238012 0xb9424b41378246)) (q (w 0xe44233836505c6 0x19a436386c913c2 0xd5c05941458d86 0xaf2059c37506e6) (w 0xc9c24286830e2e 0x364203809f0792 0x30400b807b0562 0x241f987490eb2)))))) (q (q (q (q (q (w 0xe841f481450536 0x36607c8137028a 0x10400b80cf079d 0x7ec3a487590876) (w 0xf2c14a812302d3 0x48c0b481448247 0x1b41e581ff052a 0xe5206cc0f901b2)) (q (w 0x48e33a87050566 0x1c1438880b30919 0x126440540b38012 0xc744618c250f02) (w 0x57408b80b282d3 0x912059c01d07d2 0x5c6036815d881e 0x113c47a81690166))) (q (q (w 0xacc07381230e16 0x1b0438486750e0a 0x2ce00e80f901b2 0x1c8c34482e10e91) (w 0x132a06cc43b087a 0x60c1934173863e 0x1ec03f874905c6 0x1c8c34483bd0876)) (q (w 0xc7c21e83f3022a 0x3620bdc1730536 0x5cc0bd806d063e 0x366059801d026e) (w 0x151418f82cb0e21 0x1c2c33a87050d82 0x2cc06c801d0246 0x8b40dd8b368167)))) (q (q (q (w 0x14ac275806b054a 0x1c8c34480e704ba 0x1bc21e88390d76 0xdc2035c75901fe) (w 0x101c276835706ea 0x4a403680c1018e 0x84c21d88630d7e 0x1b0c33486c10d4e)) (q (w 0xe3206cc0090a8a 0xeec14a809f06ea 0xd6c1e4826b06e2 0x52c1ab840b080e) (w 0x30400e84b700d6 0x243a48759002e 0x144029812a80d7 0x19d438286ad0232))) (q (q (w 0xa541e640538302 0x7fc1e58c0f019e 0x3fc035801700da 0x36402987490eb2) (w 0x12dc05980f9003a 0x27e0b986c080d7 0x1aec391868900a1 0x1d243ac843d002e)) (q (w 0x222a091c09f063e 0x34c0608b9100a2 0x19d438286ad083a 0x74035809f0246) (w 0x142035c0090166 0xcd415881238296 0x1d643a480170182 0x4de07f82af00da))))) (q (q (q (q (w 0x35c276849d07fd 0x113c47a80c11722 0x14c12e841d018e 0x1c2433a87050d5a) (w 0x742a280d9026e 0x14e03580b301f2 0x1a2406cc2e5030d 0x10f439986bb0e46)) (q (w 0x3e60b9831f0e92 0x1ab418f80490e21 0x1ac02980f90d82 0x522024c0b3003a) (w 0x19a4361805393ba 0x8dc283406b8012 0x2cc230802a8167 0x4440738081046e))) (q (q (w 0x241eb88568057 0x106c09283f48167 0x1164389872d063a 0x1f040da848481f3) (w 0xfb4096812900fe 0x1b240c788f509ae 0x18ac01d8b090832 0x9f43d083e90cd6)) (q (w 0x39c0b886690d86 0xee21086c707fa 0xd0202dc10900b5 0x16c09a410985ce) (w 0x21242f4802480b7 0x2c244a784190e4e 0x39c1f485b50c72 0x30c159823d0476)))) (q (q (q (w 0x9f42a287130cf6 0x1f7c28740258f42 0xf2415f833705f6 0x4ac0608407067e) (w 0xe2061c009025a 0x113c30c824300b6 0x15941e485210a16 0x241a4800d1802)) (q (w 0xafc5a48220801b 0x3447281430282 0x30c0378357017e 0x940d887a10eba) (w 0xfa4024802b0076 0x223a006c01d0212 0x212425740398012 0x1ccc4a78419119a))) (q (q (w 0x135a02dc67f0c76 0x1a2432081830046 0x16c227816911ea 0x13e442a405b8296) (w 0x1fc03d805b1612 0x9f41f4800d0072 0xac01d80250f42 0x39a006c01d0092)) (q (w 0xac01d800d05fa 0x5e428a400d8092 0x13ba012c3610296 0x9418e84410192) (w 0x2ccc03f807b090a 0x2fdc012c361124a 0xec006806d08b2 0x3601580490842)))))))) (q (q (q (q (q (q (q (w 0x22422b81b70155 0xac06d80398482 0x2a201dc049001a 0x1b1c02dc3610472) (w 0x3e2055c4590d86 0x2ccc0a5831f00b6 0xec03684590156 0x124006802b0842)) (q (w 0x904023400d803a 0xee03381288057 0x5e202dc8910c55 0x249403d851d090a) (w 0x35c43088630232 0x19a436386a706c2 0x117c5ac40678d86 0x66416085f708d6))) (q (q (w 0x6a443e802301ee 0x2fe12e80d710c6 0x30e38b83d50e65 0x2fc18e80c90835) (w 0xf1424240bf81ae 0x13bc49280d50956 0x1aec1b084410836 0x116405f86b30d5e)) (q (w 0xce206ac06d00ce 0x100410c40f983ee 0x4d6438825a8213 0x24357866500a5) (w 0xf2400482a280a7 0x113428685110a42 0x144255812a826f 0xf4414a41418232)))) (q (q (q (w 0x176c0a085cd0002 0xe940a584470bae 0x108427d855b0432 0x4dc09783f30ab2) (w 0x139a000c0a704ba 0x2bbc07d807d0632 0x29e07483b10512 0x34035800100a5)) (q (w 0x1b2000c01d0092 0x4e405f405387ba 0x14c047806b8352 0x742a2800100da) (w 0x11c44744001801a 0x130c47085d30a02 0xc5c18c848d1092 0x148419b833b0d0e))) (q (q (w 0x85c4128375057e 0x2734200895102be 0x156421084b709f2 0x1abc35983f304fa) (w 0x14e2dd83570cca 0x215c40683c9116d 0xfb4011408f8012 0x23c1ba849509da)) (q (w 0x1ad40d288f50a3e 0x199415980e700a6 0xfcc2a286af0d4e 0xd1c063803a80a7) (w 0xafc19b833b0c56 0x10041ba80e5042e 0x108427c8109139a 0x742dd86690d86))))) (q (q (q (q (w 0x13b407888b0817f 0x23c1ba8495091a 0x2fc364818f11ea 0x19a41fe811901ce) (w 0x156421085450d86 0x413e805307e6 0x2fe00e8049001a 0x262423c84990451)) (q (w 0x39609c813f0cf6 0x52c02881410059 0x1084084c119025e 0x1f7c286412f8ab2) (w 0x2fc072812e826f 0x4006804900a6 0x19940124053803a 0x1b4033806b0d66))) (q (q (w 0x742a2800100a6 0x600680490842 0x50a012c0090269 0x8ac0f084d112de) (w 0x213c202806f0916 0x2412d8047080e 0x101c057843280a7 0x24584885507c2)) (q (w 0x57c1eb880280cf 0x126446140bf8012 0x1ad405f835304fe 0x942ad818900ce) (w 0x1aec5a680e709f6 0x3400080490d4e 0xf840a34025803a 0x96c27b80530f72)))) (q (q (q (w 0x39c324822d1406 0xff4304844501f2 0x11bc2a286690d9e 0x14e00481b104b6) (w 0x30423f85550209 0xf240048407080a 0x97428685110a42 0x12a2029c053089a)) (q (w 0x19c36488c306f6 0x13ec0c480fd0bca 0xff422080e901ce 0x10842a286c30d9e) (w 0x124000805308de 0x422029c025003a 0x52c12480678d12 0x30a05fc421096e))) (q (q (w 0x52c159810902d2 0x19fc59586888187 0x30c072c13b027e 0x942108053017e) (w 0x9600e80490002 0x1aec20d844105c1 0x14e35786a70cca 0x3e401d809d09dd)) (q (w 0x19a436784450882 0x1ac04ec0d70d86 0x11bc012806d00a6 0x124210801d0a8a) (w 0x76a012c001001a 0x9641ba830301da 0xb3c35a82dd083e 0x191c11d85ad0baa)))))) (q (q (q (q (q (w 0x110407e819d02d2 0xed418e8445119a 0x1abc35386650d76 0x1ae1f984210a8a) (w 0xa5a05fc0e309d9 0x3a405f83750166 0x1b0c33486cf0882 0x2ce03583f30a8a)) (q (w 0x52c03381690491 0x35403584210166 0x742a28001004a 0xab2012c00d0092) (w 0x6dc2198787015e 0x241208421062a 0x11c072812280cf 0x94418f82410232))) (q (q (w 0x12402a829300ce 0x11e00e8025001a 0x19e036831f00a5 0x52c028813b009d) (w 0x35c096807f013a 0x11c0368067063e 0x124210854508de 0x11e00e8025001a)) (q (w 0x15403682cd0151 0x13e21086b30cca 0x552028c9a71489 0x142033c1990272) (w 0x152403a406b8012 0x23407380758e92 0x46a03fc8ed134e 0x30400a84070792)))) (q (q (q (w 0x1fc1a880050012 0x10ec1e7408d813e 0x19a436081190136 0x4a403f803d0d86) (w 0x23403680d7025a 0x39c330824a811b 0x1ac004801513ba 0x19a40b386c0813b)) (q (w 0x23400a806b013a 0x1ab429d862880d7 0x92a035c01500d6 0xcc2046c015033e) (w 0x10fc2d782c30502 0x7bc27d816b044e 0x1bc073813b0376 0xb943308c350fda))) (q (q (w 0x156419980ff0eb2 0x31c04680150496 0x18aa035c06b00fe 0x1b0c04d8485057a) (w 0x46452782e50cd2 0x39a035c06b0d82 0x20e403b807f91ce 0x54c35681af0eb2)) (q (w 0x1ae03580150d4e 0xe5c0a581d5088d 0x3ec2e585db077a 0x20e40758bbf0956) (w 0x10840ba80810422 0x243c573408d81a6 0x18aa04dc00906b6 0x1ae03580c7011a))))) (q (q (q (q (w 0x233c07b80670555 0x1ac028406784ba 0x251407340518012 0x304205835b0222) (w 0x1ae00a89570012 0x39c03b88e70c8d 0x1ac4d3812d106a 0x14600a80510d4e)) (q (w 0x1ad456c8b2b0d75 0x594396406b834a 0x2d4409c816d0e26 0x714035825d0762) (w 0x2363f7824680d7 0x2760e280150d66 0x4e411280810059 0xec45a880f301f6))) (q (q (w 0x15640e2809d04ba 0x54028800500d6 0x12042d9402d8842 0x1e405182590662) (w 0x21cc5c689d100fa 0xedc12381170e92 0x19940d786ad02a6 0x540e283330d66)) (q (w 0x1ef45a8409d80a2 0x27412e83b110e6 0x540358559005a 0xb600281c500a2) (w 0x14e149805300d9 0x14422b80e7005a 0x9cc13d406b802a 0x104435c837905a6)))) (q (q (q (w 0x1b40358387013b 0x39c01680150526 0x1cb2035c05108ae 0x1c8a057c71303aa) (w 0xaac17d84b50192 0x78c0b682350462 0x1407d80e5015e 0x218403e886301ae)) (q (w 0x2418540b381ce 0x8d411884b48187 0x3b406180b281ab 0x140e2806b10c6) (w 0x39c016829300da 0x1ae028801508ae 0x1d24433835d1719 0x54c3568665076e))) (q (q (w 0x39c0168005002a 0x1c140ea40b380d6 0x38e07f840d0cea 0x354230845f08f1) (w 0x714105813d015e 0x4ac06982a100f2 0x2be071812910ce 0x1c145a8807d01a9)) (q (w 0x3ec0f1816d12f6 0x38e0e2874f01fe 0x14b423081a10969 0x7cc198811702de) (w 0xb4c10585b30bea 0xa8414e80790966 0x34c09e825304aa 0x219c5c6812b019a))))))) (q (q (q (q (q (q (w 0x2bc2ac80e30252 0x14422b83330166 0x39c0168005038a 0xf24218402d80d6) (w 0x20bc17f838b0a22 0x3b435981a50fc6 0x115c00280530012 0x1ae00a86bb00a2)) (q (w 0x1104057c1830c51 0x1acc00287e30392 0x14400a86650d5e 0x4a40958053002e) (w 0x5422b86bb00d6 0xb4c3c9405380a2 0x1484512850f03d2 0x30c2b283c905fe))) (q (q (w 0x2400a80ed0866 0xa34425852e80d7 0xc0c288850d07f2 0x127c08184ee8167) (w 0x17cc05982590aee 0x7240e08497090a 0x5c2ac80cf011a 0x14c2059c1290256)) (q (w 0xffc052828d093e 0x30418185110a1a 0x136c24f88f2819f 0x33c051825905f2) (w 0x1b404681c90382 0x14435981a50166 0x30400a86650d5e 0x24094812b002e)))) (q (q (q (w 0xe1c04e806c8167 0x14c03580b30526 0x54028800508ae 0x181c03880ae80a7) (w 0x1d2421d801711ce 0x1abc01681af076e 0x5402986ad0cca 0x1ae028863880a7)) (q (w 0x113c038c3d10a21 0x31c25585d300d6 0x3dc07f80d701a6 0x91a04ec0e504ba) (w 0x14341c984e30382 0x642408067089e 0x27409688cf0556 0x3dc07d820701ca))) (q (q (w 0x394054406784ba 0x104c03580d701fe 0x54033829300da 0x14c016800508ae) (w 0x1c14257406780a2 0x4b4039807480d7 0x20fc03584ab01a6 0x1d3c206867509be)) (q (w 0xb400280ff00ce 0x1c2016c05100a6 0x72400185cf0f4e 0xa4c12e8c350276) (w 0x19e03680150842 0x1ae384843d0e59 0x12fa039c485095d 0x1c140398041007e))))) (q (q (q (q (w 0x4ac26f843d107e 0x14072864100eb 0x4a406380d3019a 0x34c063806700d6) (w 0xb44318129019a 0x144029800508ae 0x143c16982f2805b 0x148451284f3023e)) (q (w 0xf2421a8565075a 0x30c219856705fe 0x3b40288457002a 0x113c18f409d8012) (w 0x2a5c45f870f11ea 0x148426e82bf107e 0x1d3c2b28567023e 0x14407980ff013a))) (q (q (w 0x10fc038409d8ab2 0xa342d785cf0662 0x724286816b0006 0x30d422781ef0276) (w 0x33443187ed04ba 0x22fa054c12901a6 0x126c0818485098e 0x1c14387807b082e)) (q (w 0xc041e486830cea 0x18e40548083063e 0x33406980c700ce 0x4a4095806d0182) (w 0xb42ac809d10c6 0x115c00a833300a6 0xd24016c00500a2 0xfc0f781cc80a7)))) (q (q (q (w 0x1fb461a80cd0276 0xe5c1de4067802e 0x84407584ab0b96 0x12dc07d812501a6) (w 0x39c01689a70842 0x14c073883900a6 0x1ef412582aa805b 0x144073801501fe)) (q (w 0x39c016883904ba 0x3543ad402d80a6 0x66c4d3408385fe 0x3fc00a824a813b) (w 0xaac03e8082815f 0x1ef438280af025a 0x5407f80fb0e9e 0xb404e883900a2))) (q (q (w 0xb7a016c05301ce 0x39c07681530102 0x5407388390012 0x4aa016c02d00a6) (w 0xf44287405380ce 0x6f40ce814d0516 0x5b44bd89a91312 0x174c038845f08a2)) (q (w 0x84425584810bc6 0x3fc12e80d3024a 0x2c0406b80f701f6 0x131a033c0e7096e) (w 0x51408083bf06ee 0x34c24281250d86 0x63c02286a7019a 0x7c2041c6690d92)))))) (q (q (q (q (q (w 0x144426084bb04be 0x10cc21a83c90716 0x63c35381450d82 0x1b2400a812d0036) (w 0x24028802d0d8e 0x1b240c780450106 0x81c0168051002a 0xb40a7401b81da)) (q (w 0x1b0405580bc8107 0x3b433486c30426 0x14400d80ab8012 0x5435388bb005a) (w 0x95c0df401b805a 0x4b4155807d04be 0x127c08e8a4f015f 0x5b436486c30756))) (q (q (w 0x14436380150d4e 0x1e414182668167 0x4b415582a900fa 0x5b405980830252) (w 0x1a9c363801b01ce 0x6e0168051002a 0x10c0f6848103c9 0x34c092897b1352)) (q (w 0x7ac095402d819a 0x2504096404380f6 0x6e004801b0106 0x103c1b0814b0121) (w 0x1ee208885280a3 0x1f6233859106cd 0x20e1698b5d06f1 0x14441e484390981)))) (q (q (q (w 0x2420540918012 0x2f600484348167 0x101a061c009085d 0x2442740cf8012) (w 0x38e004828e81ab 0x10ca075c009145d 0x2431340f38012 0x2ee00480ba81ef)) (q (w 0x27da07dc0090f11 0x2455140fd8012 0x40e004836e81ff 0x237a084c00906e1) (w 0x240fc41118012 0x45e0ef80e68013 0x39a08dc18501cd 0x854073412383ba))) (q (q (w 0x4be22d80e6824b 0x39a09ac93f01cd 0x279c073413993d2 0x50656380e6827f) (w 0x39a0a2c207049d 0x3024073414788ea 0x53611780e68293 0x204a026c04d01cd)) (q (w 0x2bac073414f840e 0x55615b80e682a7 0x19a073c19301cd 0x6c00e4067840e) (w 0x224028843682bf 0x154c48680ea82cb 0xfc1f340eb8aae 0x19a436389a90eb6))))) (q (q (q (q (w 0xafc075843682cf 0x5b415282ab01a2 0x19b436b86db04ba 0x34614d801b0d7a) (w 0x3ae232845f0a19 0x1d8411b89390451 0x57c1ca831f01a2 0x3a4160816681a3)) (q (w 0x1af404a823715de 0x1af204ac01b0d86 0x12c20b3c01b004a 0x1104021843d044a) (w 0x19b40b4c6db0dc6 0x3ac06884b70036 0x14a0b7c16704ba 0xc5c0698577097a))) (q (q (w 0xcdc19d810503e6 0x3a43fd825d01d6 0x3ac0b783d50d12 0x59c12e80d1096e) (w 0x254033883880a7 0x10da029c4b700a6 0x2ac04f88630112 0x19e029829b02be)) (q (w 0x6c33686d702d1 0x1c42044c0d1096e 0x1cb204ac0d1015a 0x27e21084b702ca) (w 0x4f418e80c90839 0x6741608097053a 0xc740648781119a 0x12425b829b013e)))) (q (q (q (w 0x22402980d10036 0x2d3404a409780ce 0x25c0338089013a 0xbbc578405380a6) (w 0x14a033c641058e 0xddc477405386b2 0x892044c5cb092a 0x24c05440958086)) (q (w 0x6c36d86dd1012 0x6c012855900a6 0x2540b0409782ce 0x1b6c37186dd09be) (w 0x6c012409d8cda 0x9740758097013a 0x25e029801b02ce 0x27639883690e4d))) (q (q (w 0x12ec26e87dd0a19 0x63436e409f8722 0x2a636d86e30daa 0x2ca04bc175012d) (w 0x148400440ab86b6 0x71411186e30aca 0x1b5c36e825d03aa 0x25c00d86bd0cda)) (q (w 0x6c000400980a6 0x124c36740018012 0x402980090d92 0x29c39940ad812e) (w 0x97407580e5169a 0x14c04b8001015a 0x4ec0d140018012 0xa6c2dd80828013))))))))) (q (q (q (q (q (q (q (q (w 0x4bc1f140838002 0x230a041cbdb0106 0x15141b184ff06f6 0x1af4361866917b6) (w 0x3a436480010036 0x1b3c00d86bd00a6 0x8dc02d40838106 0x16e041801b0d7a)) (q (w 0x20e000831f02bd 0x110404a837b0929 0x1b5c336805b1186 0x14c04186e30dba) (w 0x16c03380958036 0xb2c31d40678106 0xc74064854501ca 0x14c04180010372))) (q (q (w 0x25402d806702be 0x1b84605837c8003 0x16e00d805e80a7 0x400d80250d51) (w 0x124023804e804b 0x6000801b0d52 0x3041ad80b300d9 0x2044d389451666)) (q (w 0x18b2024c395008f 0x4a409580170306 0x6c36b866d0126 0x2c40488f50086) (w 0x94023801b0dba 0x6c012800d0092 0x1b40838022804b 0xd2c1bd8039095e)))) (q (q (q (w 0x19b435e805b1186 0x1b8c22b86dd0dae 0x400d8049001a 0x34005831f004a) (w 0x94000801b003a 0xe2c0714001808e 0x3617b80008017 0x6e00082710065)) (q (w 0x41368385023d 0xc344b48414803b 0xbb2011c001003a 0x9600088f90fca) (w 0x11e1dc84e9098d 0xfc432588bd082e 0x1aa433686d71012 0x105c1a340498dc2))) (q (q (w 0x1c4c32b87d907be 0xa5404686b30e56 0x232027c0f30792 0x8ec1f2405b8376) (w 0x1f6407481290086 0x1acc395867b0e26 0x3b4176828100b6 0x1240dd8025009e)) (q (w 0x156404e81bb004a 0x413683950046 0x7d42d181ca804b 0x126c0658501098e) (w 0x1243258043082e 0x3437086d70db6 0x43420a830c8093 0x9601280010622))))) (q (q (q (q (w 0x137c25f838b01fd 0x94c048844f0e5a 0x13e000810b11f2 0x19e39587e30e71) (w 0x1ccc53887c7131d 0x11a036c6b50e62 0x212c23186bb0d12 0x113c12387e30982)) (q (w 0x11143964047882e 0x19c046c0470107 0x6ec002804f0096 0xec1508090809f) (w 0x1cb4164844f0746 0x3421086bb0dc6 0x1c4c07484fe8077 0x1f8c09086b30db6))) (q (q (w 0xf2414a84170076 0x234025810b01e6 0x13c000806d00ce 0x254c000403b8376) (w 0x28402284ac809f 0x6b4037812b025a 0x58c010822d03da 0x126c1d1884b0a0e)) (q (w 0x234041800d089e 0x14027804b17d6 0x861ca80250076 0x48405a83df0d75) (w 0x3a402187f2808b 0xcb40fe86bb008e 0x12c02480eb0652 0xc8408582530502)))) (q (q (q (w 0xec0228311061a 0x11e000800d00da 0x1ce408584450095 0x401d80470622) (w 0x861ca80250042 0x94c22e844f0121 0x96000810b11f2 0x42dd80631151)) (q (w 0x22c15c85528077 0x94079806307c2 0x6ec002810b11f2 0x100a012c00104da) (w 0x13041c580bd01da 0x6ec35d872d089e 0x1262228656808f 0x6ec023806f8fc6))) (q (q (w 0x14136803b004a 0x960008021072a 0xee00083810075 0x4a4143816b0be5) (w 0x2f406180ed0792 0x10c22784c10716 0x11e35d86890e5a 0xc44000406f80de)) (q (w 0x194c06680728107 0x1ce22280170c8e 0x137c039883f0091 0xa44037813b007e) (w 0x20c076812b0252 0x14012804f0076 0x960108545072a 0x15fc00c82c115d1)))))) (q (q (q (q (q (w 0x218c43084ef01e2 0x1c4c32b84e109c6 0x1dfc25f8c1f0d66 0x200cc43707e2) (w 0x9bc000403b84d2 0x1ce0ec80008093 0x2045c1170001 0x4340004091821e)) (q (w 0x25608580008127 0x204bc3090001 0xc4c00040a7861a 0x2d61878000815b) (w 0x72a061c00d039d 0x9d400040c9801a 0x34613680008197 0x2071c1230001))) (q (q (w 0x25a400040e58f7e 0x41e14c8000820b 0x12b2085c1350001 0x4e4000410d801a) (w 0x45e60a8000821f 0x208fc2db0001 0x504000412185d6 0x4be006832e8247)) (q (w 0x2080c00d0201 0x3ec0004135828e 0x4e61aa800081f7 0x207fc0ff0001) (w 0x44400041418292 0x51e1d980008223 0x20a4c7a30001 0x120c000415f91f2)))) (q (q (q (w 0x46008800082c3 0x202cc0590001 0x824000414d829a 0xce019800082c7) (w 0x2026c04d0001 0x54c000414f829e 0x5560aa800082a7 0x20b2c9850001)) (q (w 0xd14000416782fe 0x39e073800082d3 0x1462000c0df0001 0x3401640df801a) (w 0x49401b8060801b 0x10541f1832302be 0x50c04280d10b76 0x220a016c0e30292))) (q (q (w 0x196405f80ff06be 0xb439984450882 0x6ac37e81b10c32 0x19fc393871701d2) (w 0xe5421086dd0d6a 0xde01280210a8a 0x6202bc05701fd 0x8fc30b802d0016)) (q (w 0x1b6c33d80e901f2 0x942a2805b0d66 0x15c3fa80370376 0xe2c07f400b8042) (w 0x1bc02384df097e 0x151401b800b0033 0x222005c1bb0042 0x4a422180cd090a))))) (q (q (q (q (w 0x20c07681190086 0x1ad433f87170cb2 0x4da012c04f0842 0x13041dc8a1d0542) (w 0x3b4094812b089e 0x4a406386390106 0x23a016c08301da 0x69433380b306d6)) (q (w 0x3040498091005a 0xb604180ed0252 0xde094815d00c9 0x11e27181ed0a09) (w 0x28c05281a50a21 0x11c0864057819a 0xb402dc03f008f 0x942108037086e))) (q (q (w 0x4a402b812b002e 0x1962012c08301da 0x432016c733088a 0x16c00c4037807e) (w 0x2540128545005a 0x4a402b812b002e 0x84005808301da 0x25c284400b872a)) (q (w 0x35c062401983d2 0x6421b84210f26 0x861ca84570016 0x34408380630645) (w 0x144393402588ae 0xb426f89de805b 0x3cc1e483fb14be 0x35c431886101da)))) (q (q (q (w 0x103c27f402d8842 0x1abc35d86b506c6 0x9401686a90cca 0x151400c84370376) (w 0xc7c0838323032a 0xe54010845701a2 0x145c01c40218016 0x2e005839508ae)) (q (w 0x84005889d0105 0x144422787448017 0x3cc09f83c904a6 0x2ec00380e30206) (w 0x22cc1c282b48043 0x27401080ed012e 0x2ec08d80d10ab2 0x2744c88730804b))) (q (q (w 0x3cc010813f0792 0x2ec00380e30206 0x12c22281588043 0x8404b8095027e) (w 0x2882010c0bb004a 0xe5422b80210032 0xbc40d640198016 0x8b419d80528043)) (q (w 0x9660b81ad0042 0x14c06e87b502b1 0x8415d822d0096 0x9415f8a63035a) (w 0xec04180ed012a 0x2ec08d80a704a6 0x7a45104021802a 0x115c00c80210196))))))) (q (q (q (q (q (q (w 0x58200cc3950016 0x4d2010c2e711b2 0x3440b381530126 0x29c012c00b0032) (w 0xcec2b3847c805b 0x305c0d6822d0402 0x5940a0811b057e 0x5404180ed0122)) (q (w 0x47c0088025009e 0x2c00c8021005a 0x66608872a8017 0xbb2012c0f70ba1) (w 0x2d406881530092 0x2c085827d021e 0xb40038414805b 0x1aea003c083016a))) (q (q (w 0x1cb2016c6b30fc6 0xea426f848d0c9e 0x19c0758417073e 0x1aec074812e8073) (w 0xa1409e84df09c6 0x2a404680450072 0x1b41cf846300ce 0x2c0038bc68077)) (q (w 0x1b54336839a800f 0x11620b86a90dae 0x9dc20880d5004d 0x115c0aa80b50aca) (w 0x1e003800b0116 0x10c10981870251 0x1c7c34286b90e1e 0x1564005809d000e)))) (q (q (q (w 0x2c5e380830116 0x1ac15083a2800f 0x62c094808d0072 0x3b400e800500ce) (w 0x22c0dd800b000e 0x1acc32786ac803b 0x1f641648908804f 0x1cac327870e8073)) (q (w 0xe7c1c480270072 0x7401d8559013a 0x7600581bb0116 0x9e4e987d3021d) (w 0x9f40138023178d 0x29a011c00b000e 0x7600e8105082a 0x4340f681ef0671))) (q (q (w 0x4ac069803f00ae 0x62c01d80a90252 0x9f40138023003a 0x7600380ed0016) (w 0x1140a382c90785 0xc40594023896e 0x45c07380c1086e 0x13435c81290002)) (q (w 0x156400d80228003 0x1ec014402393a6 0x3b400580010046 0x64e9801d000e) (w 0x1dc0b584670495 0x12fc08981310082 0x79c0dd80e306fe 0x8e076812b0252))))) (q (q (q (q (w 0x8c0538277019d 0x1c07681290182 0x115c02c8005070e 0x13742b280010296) (w 0x7400580330ace 0x5ac1c784908047 0xe40f384bf0082 0x8ec01b4027882e)) (q (w 0x5c3ec80cd004e 0x104421d81d6804f 0x4ac01386ad00d2 0x11420b814b0252) (w 0x4a2013c559013a 0x1a1435c870f01b2 0x156404e814b004e 0x3b4000801d0046))) (q (q (w 0x1c4200ec00b000e 0x126c3a180750a66 0x8e09480d3019a 0x8c34280750e71) (w 0x8e09480d3019a 0x8c39883a70e15 0x400e818b00d6 0x600380ed0016)) (q (w 0xdd424a80f10919 0x46422788f5011e 0x19d438287090e16 0xac410940078d5a) (w 0x1564003801d8296 0xf441434007872a 0xc22785f30b9e 0x1c24385804302d6)))) (q (q (q (w 0xe02b86ad0cea 0xd5c06783750211 0x3041f9854509da 0x8e0a5843b0252) (w 0xc01180c70a75 0x1c094812b002e 0xe542ac854507e6 0x1e12287088007)) (q (w 0x1c1e582950425 0x10dc0ff82af081e 0x418f83950006 0xd5c05b40038016) (w 0xb8c06f4017819e 0x113c02181190047 0x1c443968733022a 0x322013c27d029a))) (q (q (w 0x20fc0f684910b3a 0x10c3f184df0ffe 0x1c14384870b0882 0x62c013843d0053) (w 0x17a013c27d029a 0x20fc24f80bf00fe 0x137c46186110ca2 0x1c440d884450882)) (q (w 0x151433a87090e16 0x119a018c14b07e6 0xb9408c82e3092e 0x52c3448733022a) (w 0x172018c031087a 0x10dc43180d7003a 0x9c1ca818b0062 0x6000800b0006)))))) (q (q (q (q (q (w 0x1ccc08a844f0045 0xffa001c2e50e5a 0x126c0bb813f04a6 0x1c3c38480f5089e) (w 0xb8c02340278176 0x4c1c8864f0086 0x104403e40318176 0x52c20b80310722)) (q (w 0xe4402180228063 0x2ec00980310032 0x156404e8013804e 0x640098bb28033) (w 0x4e1ca80010016 0x4fc06d81390049 0x115c00980cb02c6 0x4e000800b072a))) (q (q (w 0x66068816702a5 0x4409480ed0159 0x5c04140118182 0x3a008c0190022) (w 0x1d74008800f8246 0x49c25240118042 0x10ec1b0802f09de 0x19fc393870b0dfa)) (q (w 0x103c00340178296 0x94c04f40078dea 0x3c00c844f014e 0x3e1ca80170042) (w 0x3c37d801d0f91 0x443ae8017000e 0xa43884007872a 0x27841b28002801f)))) (q (q (q (w 0x2ecc007844f13ae 0xe54005800700d6 0x482001c0010026 0x115c0b180db0032) (w 0x4c001800b072a 0x25ac12540018002 0x80c1304003825a 0x2e01686b4800f)) (q (w 0x2007c1bb0105 0x2040d9400182ea 0x2e405880ce8023 0x4e05a803304c2) (w 0x6ec008813106fd 0x6613080b4802f 0xa010c1691441 0x5c02580210102))) (q (q (w 0x4c00084cf0032 0x41f184fd07c6 0x5e01a8b468007 0x5c26780bd13e1) (w 0x1cc191801113ea 0xc00981bb0002 0x44407d81028007 0x12fc1cf838b11d6)) (q (w 0x25ec393872d09be 0xc00584fd0102 0x20c00081bb0026 0x1ccc5338bbc8007) (w 0x4aa008c6bb0e5a 0x204006c12d001a 0x4e36d866d096e 0x5e00080030d52))))) (q (q (q (q (w 0x127c08e8087015d 0x5b400b86dd075e 0xc36d86a90dae 0xe00080990002) (w 0x2c0a00bc00f0eb5 0x1aa2009c013001e 0x167406140198566 0x95c2e980708043)) (q (w 0x35c0df8485031a 0x71c057805701a6 0x20240b687e3093e 0x1b5c37186dd075e) (w 0xa92011c6db0cda 0xdf2012c2570582 0x34c0df82570a4a 0x128c08e80af00ae))) (q (q (w 0x1b5c36e83af02da 0x9e36d86e10d52 0x8cc5298461037d 0x26a4006805701a6) (w 0x3609d8025025a 0x3940dd8b6b0679 0x400180258106 0xa400980008053)) (q (w 0x8601085768027 0x199435780250031 0x4e00080030026 0x660ad87e5029d) (w 0x18fa012c7e30009 0xaac06380050746 0x940dd80ad04a6 0x160b680190022)))) (q (q (q (w 0x12fc1c580bd073d 0x3c396872709be 0x5a002c019000a 0x135a008c2e9045a) (w 0x1dec01e80ef0a26 0x18e432b88b1173e 0x4c4008867b0e26 0x2664174822d028a)) (q (w 0x114c0134005800a 0xacc01140118b76 0x5e5de84610276 0x7bc00b80790041) (w 0xb1461b800d0686 0x8dc57787610012 0xa04008816d0046 0x1e342dd872a8013))) (q (q (w 0x1b6c11b87610592 0x2a002c0050012 0x4c0028019001e 0x45eb80030002) (w 0x1604080008007 0x6405a80b9019d 0x35c095843701da 0x26000812d0182)) (q (w 0x22005c29f041d 0x251c5734005800a 0x4059835b0136 0x30435480ed0066) (w 0x199409682891072 0x1435a80010d5e 0xc1ac80010102 0x2611b800a800b)))))))) (q (q (q (q (w 0x255c005c9a70001 0x3e1ac8002801b 0x83411680070169 0x1e08880830376) (w 0x1c008c01d0c65 0x4ac07680090c5a 0x4007812d018e 0x402003c0010102)) (q (w 0x26222801d0086 0x284004801f1289 0x433289a70256 0x404083590d76) (w 0xe00280070006 0x269c4a280c10155 0x2041ec89a6800b 0x140004007846e))) (q (q (w 0xc00a81568013 0x400180070002 0x140ab40038012 0xc7a002c007002a) (w 0x4cc00040078006 0x140004009800e 0x1422004c009000b 0xc23e805f012a)) (q (w 0x3c04c8000801f 0x16002800d0012 0x2004c0c70015 0xc019824102a2) (w 0x9dc07e400b800a 0x159c2b284c5014e 0xc00d8033002a 0x4441c400d800a)))) (q (q (w 0x1c00580e11542 0x3400280150002 0x10f40158632800f 0x2cbc00080810006) (w 0x40408005002a 0x2600380090c82 0x2dd421b805503a5 0x18a435d80030002)) (w 0x1400380150012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h48 h55 h56 h59 h61 h76 h79 h94 h95 h97 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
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
  have u46 := (R (R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u44 := (R (R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u108 := (R u44 Z2223 44)
  have u110 := (R u46 Z2329 46)
  have good : Claims4 f s2540917 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u82 Z1115 82),Z2211,Z3898⟩,⟨(R u39 (R u15 Z320 15) 39),Z1288,Z2624,Z4011⟩,⟨Z643,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64) u184 184),Z4122⟩,⟨Z952,(R u98 Z1829 98),Z3352,Z952⟩⟩,⟨⟨(R u1 Z104 1),(R Z1176 u95 95),Z2276,(R Z3918 u76 76)⟩,⟨(R u1 Z417 1),Z1355,Z2655,Z4031⟩,⟨(R (R Z722 u94 94) u110 110),Z1509,Z2965,Z4150⟩,⟨(R u18 Z983 18),(R (R Z1901 u97 97) u103 103),Z3524,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1210,(R u48 (R u46 Z2343 46) 48),(R Z3939 u76 76)⟩,⟨Z512,Z1395,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4055⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3016,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1032,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3642,Z1032⟩⟩,⟨⟨Z283,Z1254,(R u34 (R u18 Z2557 18) 34),Z3981⟩,⟨(R (R Z560 u76 76) u79 79),Z1424,(R u56 Z2756 56),Z4077⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1763 39),(R (R (R Z3224 u110 110) u125 125) u128 128),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1065,Z2103,Z3773,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1135,(R (R Z2220 u108 108) u123 123),Z3902⟩,⟨(R (R Z350 u79 79) u103 103),(R u18 Z1299 18),Z2633,Z4015⟩,⟨Z653,Z1490,Z2912,Z4127⟩,⟨Z962,(R Z1850 u108 108),Z3445,Z962⟩⟩,⟨⟨(R u65 Z126 65),(R Z1180 u95 95),(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z3923 u76 76)⟩,⟨(R u1 Z424 1),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2671,Z4035⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1514,Z2978,Z4155⟩,⟨(R u82 Z998 82),(R u46 (R u34 Z1922 34) 46),Z3560,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1216,(R u127 Z2420 127),Z3945⟩,⟨(R u15 Z519 15),Z1401,Z2736,Z4060⟩,⟨(R u18 Z887 18),(R u34 (R u1 Z1668 1) 34),(R u44 Z3091 44),(R u18 Z887 18)⟩,⟨Z1043,Z2064,Z3665,Z1043⟩⟩,⟨⟨Z293,Z1262,(R u98 (R u82 Z2583 82) 98),Z3985⟩,⟨(R u44 Z575 44),Z1433,(R u56 Z2768 56),Z4088⟩,⟨Z926,Z1780,(R (R (R Z3229 u94 94) u110 110) u128 128),Z926⟩,⟨Z1074,(R Z2112 u97 97),Z3800,Z1074⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u48 (R u44 Z2229 44) 48),Z3908⟩,⟨Z381,(R u82 Z1322 82),(R Z2642 u123 123),Z4019⟩,⟨(R Z665 u79 79),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4132⟩,⟨Z966,(R u39 Z1866 39),Z3495,Z966⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z1186 56),(R Z2324 u110 110),(R Z3929 u76 76)⟩,⟨(R u65 Z446 65),Z1375,(R Z2695 u120 120),Z4043⟩,⟨Z817,Z1526,Z2992,Z4160⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z3602,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1234 u120 120),Z2511,Z3951⟩,⟨Z528,Z1407,Z2745,Z4065⟩,⟨(R u82 Z902 82),(R u98 Z1736 98),(R (R Z3119 u123 123) u128 128),(R u82 Z902 82)⟩,⟨Z1051,(R Z2086 u42 42),Z3704,Z1051⟩⟩,⟨⟨(R u15 Z302 15),Z1268,Z2597,Z3995⟩,⟨(R u15 Z620 15),(R Z1444 u76 76),Z2799,Z4099⟩,⟨Z937,(R (R Z1794 u97 97) u103 103),Z3318,Z937⟩,⟨(R u18 Z1083 18),(R u98 Z2163 98),Z3823,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1162,(R u48 (R u44 Z2241 44) 48),Z3913⟩,⟨Z402,(R u82 Z1334 82),Z2647,Z4026⟩,⟨(R u46 Z681 46),Z1502,(R (R Z2959 u123 123) u125 125),Z4144⟩,⟨(R u18 Z972 18),Z1886,Z3505,(R u18 Z972 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u56 Z1192 56),(R Z2328 u125 125),(R Z3934 u76 76)⟩,⟨(R u65 Z452 65),(R (R Z1390 u95 95) u123 123),Z2706,Z4048⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2998,Z4167⟩,⟨Z1021,(R u39 Z1971 39),Z3633,Z1021⟩⟩,⟨⟨Z244,Z1242,(R Z2538 u97 97),Z3956⟩,⟨Z536,Z1413,(R Z2751 u125 125),Z4072⟩,⟨(R u82 Z909 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3177,(R u82 Z909 82)⟩,⟨Z1058,Z2093,Z3745,Z1058⟩⟩,⟨⟨(R u15 Z314 15),Z1280,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4002⟩,⟨(R u15 Z631 15),Z1452,(R u127 Z2847 127),Z4117⟩,⟨Z948,(R u34 Z1802 34),Z3324,Z948⟩,⟨(R u82 Z1103 82),Z2185,Z3854,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),Z2214,Z3899⟩,⟨Z329,(R u18 Z1290 18),Z2626,Z4012⟩,⟨Z650,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4123⟩,⟨Z953,(R u98 Z1837 98),Z3412,Z953⟩⟩,⟨⟨(R u65 Z116 65),(R Z1177 u95 95),(R u46 Z2281 46),(R Z3920 u76 76)⟩,⟨(R u1 Z420 1),(R (R Z1362 u31 31) u155 155),Z2656,Z4032⟩,⟨(R (R Z723 u94 94) u110 110),Z1510,Z2966,Z4151⟩,⟨(R u18 Z985 18),(R (R Z1904 u97 97) u103 103),Z3525,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1211,(R u48 (R u46 Z2344 46) 48),Z3941⟩,⟨(R u15 Z513 15),Z1398,Z2729,Z4057⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1657 u95 95) u128 128),Z3017,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1037,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3651,Z1037⟩⟩,⟨⟨Z287,Z1256,(R u34 (R u18 Z2560 18) 34),Z3982⟩,⟨(R (R Z561 u76 76) u79 79),Z1425,(R u56 Z2757 56),Z4078⟩,⟨Z917,(R u39 Z1764 39),(R (R (R Z3225 u94 94) u125 125) u128 128),Z917⟩,⟨Z1069,Z2106,Z3774,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z2221 u108 108) u123 123),Z3903⟩,⟨(R (R Z351 u79 79) u103 103),(R u18 Z1303 18),Z2636,Z4016⟩,⟨Z654,(R (R Z1494 u94 94) u95 95),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4128⟩,⟨Z963,Z1852,Z3488,Z963⟩⟩,⟨⟨(R u65 Z127 65),(R Z1181 u95 95),Z2313,(R Z3924 u76 76)⟩,⟨(R u1 Z426 1),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2681,Z4039⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1515,(R Z2989 u42 42),Z4156⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z3561,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1222,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3946⟩,⟨Z522,Z1403,Z2738,Z4062⟩,⟨(R u18 Z894 18),(R u34 (R u1 Z1669 1) 34),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u18 Z894 18)⟩,⟨Z1044,Z2076,Z3670,Z1044⟩⟩,⟨⟨(R Z296 u66 66),Z1264,(R u98 (R u82 Z2586 82) 98),Z3986⟩,⟨(R (R Z586 u16 16) u140 140),Z1438,Z2778,Z4091⟩,⟨Z934,Z1781,(R u127 Z3260 127),Z934⟩,⟨Z1076,(R Z2114 u97 97),Z3810,Z1076⟩⟩⟩,⟨⟨⟨Z88,Z1156,(R u48 (R u44 Z2230 44) 48),Z3910⟩,⟨Z388,(R u82 Z1323 82),(R Z2644 u123 123),Z4020⟩,⟨(R Z666 u79 79),(R (R Z1498 u94 94) u125 125),Z2946,Z4141⟩,⟨Z967,(R u39 Z1867 39),Z3496,Z967⟩⟩,⟨⟨Z139,Z1187,(R (R Z2325 u110 110) u125 125),(R Z3930 u76 76)⟩,⟨(R u65 Z447 65),Z1381,(R Z2696 u120 120),Z4044⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1606,Z2994,Z4161⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),Z3603,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1235,Z2512,Z3953⟩,⟨(R u15 Z529 15),Z1410,(R Z2747 u125 125),Z4068⟩,⟨(R u82 Z903 82),(R u98 Z1739 98),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u82 Z903 82)⟩,⟨Z1052,(R Z2088 u42 42),Z3706,Z1052⟩⟩,⟨⟨(R u15 Z305 15),Z1273,Z2598,Z3996⟩,⟨(R u15 Z621 15),(R Z1445 u76 76),(R Z2802 u120 120),Z4101⟩,⟨Z938,(R (R Z1795 u97 97) u103 103),Z3319,Z938⟩,⟨(R u18 Z1087 18),Z2170,Z3842,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1167,(R u48 (R u44 Z2242 44) 48),Z3915⟩,⟨Z403,Z1341,(R u56 Z2652 56),Z4027⟩,⟨(R Z719 u110 110),Z1503,(R (R Z2960 u123 123) u125 125),Z4147⟩,⟨(R u18 Z974 18),Z1887,Z3506,(R u18 Z974 18)⟩⟩,⟨⟨Z194,(R u56 Z1197 56),(R u48 (R u46 Z2331 46) 48),(R Z3935 u76 76)⟩,⟨Z455,(R (R Z1392 u95 95) u123 123),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4049⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z3003,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1023,(R (R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55) u167 167),Z3635,Z1023⟩⟩,⟨⟨Z275,Z1247,(R Z2539 u97 97),Z3958⟩,⟨Z554,Z1414,(R Z2752 u125 125),Z4073⟩,⟨(R u82 Z910 82),Z1746,(R u46 Z3194 46),(R u82 Z910 82)⟩,⟨Z1059,Z2094,Z3749,Z1059⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1282,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4005⟩,⟨(R u15 Z632 15),Z1453,(R u127 Z2850 127),Z4118⟩,⟨Z949,(R u44 (R u34 Z1813 34) 44),Z3325,Z949⟩,⟨(R u82 Z1108 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3866,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1126 u94 94),(R (R Z2217 u108 108) u123 123),Z3900⟩,⟨Z332,(R u18 Z1293 18),Z2627,Z4013⟩,⟨Z651,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64) u184 184),Z4125⟩,⟨Z960,(R u98 Z1838 98),Z3422,Z960⟩⟩,⟨⟨(R u65 Z117 65),Z1178,(R u46 Z2285 46),(R Z3921 u76 76)⟩,⟨(R u1 Z421 1),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u56 Z2664 56),Z4033⟩,⟨(R u15 Z735 15),Z1512,Z2969,Z4152⟩,⟨(R Z995 u148 148),Z1905,Z3553,(R Z995 u148 148)⟩⟩,⟨⟨(R u1 Z212 1),Z1213,(R u48 (R u46 Z2345 46) 48),Z3943⟩,⟨(R u15 Z517 15),Z1399,Z2730,Z4058⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1663 1) 34),Z3071,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1038,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3661,Z1038⟩⟩,⟨⟨Z288,Z1259,(R u34 (R u18 Z2561 18) 34),Z3983⟩,⟨(R (R Z563 u76 76) u79 79),Z1427,Z2762,Z4081⟩,⟨Z922,(R u39 Z1765 39),(R (R (R (R Z3226 u94 94) u110 110) u125 125) u128 128),Z922⟩,⟨Z1070,Z2109,Z3794,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2222 u123 123),Z3904⟩,⟨Z353,(R u18 Z1306 18),Z2639,Z4017⟩,⟨Z663,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4130⟩,⟨Z964,(R u39 Z1854 39),Z3491,Z964⟩⟩,⟨⟨(R u65 Z128 65),Z1182,Z2315,(R Z3925 u76 76)⟩,⟨(R u65 Z440 65),Z1369,Z2682,Z4040⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1516,(R Z2990 u42 42),Z4157⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),Z3582,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1225,Z2488,Z3947⟩,⟨(R u15 Z524 15),Z1404,Z2739,Z4063⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R u34 (R Z1729 u2 2) 34) u42 42),Z3112,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1046,Z2077,Z3697,Z1046⟩⟩,⟨⟨(R Z298 u66 66),Z1265,(R u98 (R u82 Z2587 82) 98),Z3987⟩,⟨Z618,(R Z1441 u76 76),Z2787,Z4093⟩,⟨Z935,Z1792,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z935⟩,⟨(R u18 Z1077 18),(R Z2115 u97 97),Z3813,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1159,(R u44 Z2233 44),Z3911⟩,⟨Z395,(R u82 Z1328 82),(R Z2645 u123 123),Z4023⟩,⟨(R Z670 u79 79),(R (R Z1499 u95 95) u125 125),Z2947,Z4142⟩,⟨Z970,(R u39 Z1868 39),Z3498,Z970⟩⟩,⟨⟨(R Z163 u2 2),(R u56 Z1189 56),(R (R Z2326 u110 110) u125 125),(R Z3932 u76 76)⟩,⟨(R u65 Z449 65),(R Z1388 u95 95),(R Z2699 u120 120),Z4045⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1617,Z2995,Z4165⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),Z3613,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1236,Z2525,Z3954⟩,⟨(R u15 Z530 15),Z1411,(R Z2748 u125 125),Z4069⟩,⟨(R u82 Z906 82),(R u98 Z1740 98),(R (R Z3121 u108 108) u123 123),(R u82 Z906 82)⟩,⟨Z1053,(R Z2089 u42 42),Z3726,Z1053⟩⟩,⟨⟨(R u15 Z308 15),Z1274,Z2610,Z3997⟩,⟨(R u15 Z622 15),(R Z1446 u76 76),(R Z2805 u120 120),Z4114⟩,⟨Z940,Z1799,Z3321,Z940⟩,⟨(R u18 Z1089 18),(R u44 Z2172 44),Z3848,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1168,(R u44 Z2243 44),Z3916⟩,⟨Z404,Z1344,(R u56 Z2653 56),Z4028⟩,⟨(R (R Z720 u94 94) u110 110),Z1504,(R (R Z2961 u123 123) u125 125),Z4148⟩,⟨(R u18 Z981 18),Z1898,Z3517,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u56 Z1200 56),(R u48 (R u46 Z2332 46) 48),(R Z3937 u76 76)⟩,⟨(R (R Z484 u2 2) u42 42),(R (R Z1393 u95 95) u123 123),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4050⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1654 u94 94) u95 95) u128 128),Z3004,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1025,(R (R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55) u167 167),Z3639,Z1025⟩⟩,⟨⟨Z276,Z1248,Z2541,Z3959⟩,⟨Z558,Z1418,Z2753,Z4074⟩,⟨(R u82 Z912 82),(R u39 Z1751 39),(R u46 Z3197 46),(R u82 Z912 82)⟩,⟨Z1063,Z2096,Z3756,Z1063⟩⟩,⟨⟨(R u15 Z317 15),Z1285,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4006⟩,⟨(R u15 Z633 15),Z1455,(R (R Z2855 u103 103) u120 120),Z4119⟩,⟨Z950,(R u98 Z1826 98),Z3327,Z950⟩,⟨(R u82 Z1109 82),Z2207,Z3868,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1129,(R (R Z2219 u108 108) u123 123),Z3901⟩,⟨(R (R Z348 u79 79) u103 103),(R u18 Z1297 18),Z2630,Z4014⟩,⟨Z652,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64) u184 184),Z4126⟩,⟨Z961,(R u98 Z1841 98),Z3424,Z961⟩⟩,⟨⟨(R u65 Z125 65),(R Z1179 u95 95),Z2294,(R Z3922 u76 76)⟩,⟨(R u1 Z423 1),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u56 Z2665 56),Z4034⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1513,Z2972,Z4153⟩,⟨(R u82 Z997 82),(R u46 (R u34 Z1910 34) 46),Z3559,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1214,(R u46 (R Z2354 u42 42) 46),Z3944⟩,⟨(R u15 Z518 15),Z1400,Z2733,Z4059⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1666 1) 34),(R u44 Z3085 44),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1039,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3663,Z1039⟩⟩,⟨⟨Z289,Z1260,(R u98 (R u82 Z2577 82) 98),Z3984⟩,⟨(R u44 Z574 44),Z1429,(R u56 Z2767 56),Z4083⟩,⟨Z924,Z1770,(R (R (R (R Z3227 u94 94) u110 110) u125 125) u128 128),Z924⟩,⟨Z1072,(R Z2111 u97 97),Z3799,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u48 (R u44 Z2228 44) 48),Z3907⟩,⟨(R (R (R Z378 u16 16) u40 40) u136 136),(R u82 Z1316 82),(R Z2641 u123 123),Z4018⟩,⟨Z664,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4131⟩,⟨Z965,(R u39 Z1855 39),Z3493,Z965⟩⟩,⟨⟨(R u65 Z129 65),Z1184,(R (R Z2323 u110 110) u125 125),(R Z3926 u76 76)⟩,⟨(R u65 Z443 65),Z1370,Z2693,Z4042⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1525,(R Z2991 u42 42),Z4159⟩,⟨(R u82 Z1008 82),(R u98 Z1938 98),Z3598,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1231 u120 120),Z2499,Z3950⟩,⟨(R u15 Z525 15),Z1406,Z2742,Z4064⟩,⟨(R u82 Z901 82),(R u98 Z1735 98),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u82 Z901 82)⟩,⟨Z1048,Z2080,Z3703,Z1048⟩⟩,⟨⟨Z300,Z1267,Z2594,Z3988⟩,⟨(R u15 Z619 15),(R Z1443 u76 76),Z2788,Z4097⟩,⟨Z936,(R (R Z1793 u97 97) u103 103),Z3317,Z936⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3816,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1161,(R u48 (R u44 Z2240 44) 48),Z3912⟩,⟨Z400,(R u82 Z1329 82),(R Z2646 u123 123),Z4024⟩,⟨Z671,Z1501,Z2948,Z4143⟩,⟨(R u18 Z971 18),Z1877,Z3500,(R u18 Z971 18)⟩⟩,⟨⟨Z173,(R u56 Z1191 56),(R (R Z2327 u110 110) u125 125),(R Z3933 u76 76)⟩,⟨(R u65 Z450 65),(R (R Z1389 u95 95) u123 123),Z2700,Z4047⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2997,Z4166⟩,⟨(R u82 Z1012 82),(R Z1955 u110 110),Z3632,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1239,(R Z2537 u97 97),Z3955⟩,⟨(R u15 Z531 15),Z1412,(R Z2750 u125 125),Z4071⟩,⟨(R u82 Z907 82),(R u98 Z1742 98),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u82 Z907 82)⟩,⟨Z1057,Z2091,Z3742,Z1057⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1277,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3998⟩,⟨(R u15 Z630 15),Z1447,(R u127 Z2843 127),Z4116⟩,⟨Z941,(R u44 (R u34 Z1801 34) 44),Z3323,Z941⟩,⟨(R u18 Z1094 18),(R u44 Z2179 44),Z3849,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1171,(R u44 (R Z2247 u42 42) 44),Z3917⟩,⟨Z406,Z1349,(R u56 Z2654 56),Z4029⟩,⟨(R (R Z721 u94 94) u110 110),Z1507,(R (R Z2964 u123 123) u125 125),Z4149⟩,⟨(R u18 Z982 18),(R (R Z1900 u97 97) u103 103),Z3521,(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u56 Z1202 56),(R u48 (R u46 Z2333 46) 48),(R Z3938 u76 76)⟩,⟨(R (R Z509 u66 66) u76 76),Z1394,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4054⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3015,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1027,(R (R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55) u167 167),Z3641,Z1027⟩⟩,⟨⟨Z281,Z1251,(R u34 (R u18 Z2551 18) 34),Z3960⟩,⟨(R (R Z559 u76 76) u79 79),Z1421,(R u56 Z2755 56),Z4076⟩,⟨(R u82 Z914 82),(R u39 Z1752 39),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u82 Z914 82)⟩,⟨Z1064,Z2102,Z3765,Z1064⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1286,Z2623,Z4007⟩,⟨(R u15 Z634 15),Z1464,(R u56 Z2872 56),Z4121⟩,⟨Z951,(R u98 Z1828 98),Z3328,Z951⟩,⟨(R u82 Z1114 82),Z2209,(R Z3895 u76 76),(R u82 Z1114 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
