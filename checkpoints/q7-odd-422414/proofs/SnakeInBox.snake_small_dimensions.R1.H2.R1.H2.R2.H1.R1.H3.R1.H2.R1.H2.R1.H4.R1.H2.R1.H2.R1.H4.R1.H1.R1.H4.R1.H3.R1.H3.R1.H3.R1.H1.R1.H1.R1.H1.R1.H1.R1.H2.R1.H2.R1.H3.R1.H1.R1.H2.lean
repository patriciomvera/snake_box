import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2498006 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12685025453) (lf 16443416725) (lf 3547567)) (node (lf 3154239495) (lf 1499191) (lf 1135028616360984732) (lf 3514795)) (node (lf 819738705199775878) (lf 13893181639) (lf 1630362445917470794) (lf 1245208)) (node (lf 1368103) (lf 114912858300615) (lf 8389566517) (lf 1368103))) (node (node (lf 11208351879) (lf 96218744414351) (lf 66526963769429) (lf 3309867)) (node (lf 114908697043081) (lf 16711491737) (lf 1013431976714764448) (lf 3178861)) (node (lf 3959644171) (lf 14564270279) (lf 62129722712141) (lf 1490998)) (node (lf 1035923583082487942) (lf 62128917192783) (lf 16712114409) (lf 1035923583082487942))) (node (node (lf 5033287691) (lf 132503030800529) (lf 123709622493337) (lf 3350935)) (node (lf 10403094675) (lf 138001394393259) (lf 128108608643271) (lf 3342709)) (node (lf 8117288054694580748428) (lf 12175328513094859710474) (lf 132507057627309) (lf 1687630)) (node (lf 32438747504683) (lf 132506252353741) (lf 139105067245757) (lf 32438747504683))) (node (node (lf 95117487743115) (lf 102816485367955) (lf 8389402717) (lf 3490127)) (node (lf 810733705035423890) (lf 139100906021037) (lf 13282160193960348811304) (lf 3506559)) (node (lf 6509830169) (lf 14832738507) (lf 132506990739632) (lf 136354475212896)) (node (lf 129205167022219) (lf 14228807826) (lf 8658067553) (lf 129205167022219)))) (node (node (node (lf 9799024774) (lf 8707709976289488486540) (lf 14564352151) (lf 3277079)) (node (lf 96216999387275) (lf 170427993604118) (lf 1843297) (lf 3424615)) (node (lf 10805780631) (lf 15503843527) (lf 130307900334283) (lf 138548666662936)) (node (lf 30239724199943) (lf 122609573945487) (lf 136905641074869) (lf 30239724199943))) (node (node (lf 13356032135) (lf 96768768655502) (lf 66526963769369) (lf 3522863)) (node (lf 7674638247921714299016) (lf 136351657033880) (lf 1859683) (lf 3285391)) (node (lf 3959644171) (lf 15638077641) (lf 68727060930637) (lf 128655075131446)) (node (lf 7046766631) (lf 62128917192777) (lf 16980599019) (lf 7046766631))) (node (node (lf 9597722763) (lf 1080961229026295952) (lf 9150593986187708924056) (lf 3227973)) (node (lf 12013723795) (lf 846779546229620890) (lf 127558852821190) (lf 3449251)) (node (lf 8117414157133615890572) (lf 129206509461643) (lf 1135039063399170220) (lf 1966192)) (node (lf 58827026554891) (lf 123709085524113) (lf 139104664527069) (lf 58827026554891))) (node (node (lf 95118293082253) (lf 102266796662930) (lf 68725987057741) (lf 3359067)) (node (lf 1677910035) (lf 1135011022429913260) (lf 132506789404841) (lf 100065222246416)) (node (lf 123705863938201) (lf 14027432077) (lf 7852548179) (lf 136354877866086)) (node (lf 1053944578930204810) (lf 7852433491) (lf 3162371) (lf 1053944578930204810)))) (node (node (node (lf 4764852231) (lf 25841409253391) (lf 14966907031) (lf 3473695)) (node (lf 113811198713999) (lf 12282290327) (lf 53332555735073) (lf 3309929)) (node (lf 14563877001) (lf 1646665) (lf 138004481532075) (lf 113260167282716)) (node (lf 100617059377319) (lf 999913480378695822) (lf 138554908508340) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 62125695688745) (lf 14564368537) (lf 3473719)) (node (lf 1204243) (lf 33539064422427) (lf 1917155) (lf 3506545)) (node (lf 102265051635858) (lf 15638012041) (lf 13429788193594314162220) (lf 1523770)) (node (lf 15637749927) (lf 132505178595533) (lf 2072701) (lf 15637749927))) (node (node (lf 10403045515) (lf 3959857203) (lf 5570650139) (lf 3211591)) (node (lf 14161436819) (lf 1126002723126591642) (lf 1908841) (lf 3391869)) (node (lf 157232310468622) (lf 1679437) (lf 13577380161132188991536) (lf 126457662455886)) (node (lf 102816082665643) (lf 8265082710607389065360) (lf 1139548161054572732) (lf 102816082665643))) (node (node (lf 918828892453707914) (lf 7852236853) (lf 123709890928797) (lf 3490139)) (node (lf 3691175943) (lf 1745097) (lf 136905372803241) (lf 123154966773776)) (node (lf 123156108116120) (lf 8707854109071898132620) (lf 203417436569650) (lf 138554169589866)) (node (lf 7315234859) (lf 14564368595) (lf 3260675) (lf 7315234859)))) (node (node (node (lf 9597689991) (lf 1360112928808026126) (lf 118761350283414) (lf 3309861)) (node (lf 927820697673220230) (lf 12282306713) (lf 12987084341976316379168) (lf 3441003)) (node (lf 237595) (lf 5973352521) (lf 1126029664986939562) (lf 136349911810076)) (node (lf 100617059360903) (lf 62127843434573) (lf 1693423836756607080) (lf 100617059360903))) (node (node (lf 900812294115631238) (lf 97318524493969) (lf 16711885001) (lf 3506491)) (node (lf 3422773267) (lf 1414163272302936090) (lf 1612345848116297798) (lf 3539315)) (node (lf 51131384569883) (lf 7181279307) (lf 139104127639757) (lf 128655343566906)) (node (lf 1384585) (lf 114912858284177) (lf 14020102025498824769596) (lf 1384585))) (node (node (lf 13624369291) (lf 3959840787) (lf 190221015138330) (lf 3359055)) (node (lf 117108257235091) (lf 11658900734476825231388) (lf 66527500755017) (lf 3383707)) (node (lf 2214830105) (lf 6241787981) (lf 132507057856689) (lf 138552290541646)) (node (lf 129205167038635) (lf 696403) (lf 2056415) (lf 129205167038635))) (node (node (lf 5301739535) (lf 1548469) (lf 139103053717661) (lf 3375457)) (node (lf 10268893319) (lf 56630151028807) (lf 1117024664621220008) (lf 136349106503696)) (node (lf 1417385) (lf 1504246261309063238) (lf 8389599349) (lf 1417385)) (node (lf 11879686315) (lf 14832836821) (lf 3416479) (lf 11879686315))))) (node (node (node (node (lf 1138823) (lf 15906250925) (lf 9003002018649834406036) (lf 3383707)) (node (lf 5301723143) (lf 30239992635415) (lf 1843423) (lf 3539297)) (node (lf 1253401) (lf 127007486189767) (lf 1630362445917470762) (lf 113259898847256)) (node (lf 30239724216359) (lf 122609573945547) (lf 13724936103172250435636) (lf 30239724216359))) (node (node (lf 13355835527) (lf 792729753094504590) (lf 53332287332377) (lf 3359023)) (node (lf 114910844690577) (lf 100067639099544) (lf 1013431976714698912) (lf 3244397)) (node (lf 221195) (lf 15638012103) (lf 62129722712109) (lf 113261912113206)) (node (lf 1035927981128999046) (lf 53331750412305) (lf 16712114393) (lf 1035927981128999046))) (node (node (lf 2885902347) (lf 797232803100295312) (lf 136904298930377) (lf 3547567)) (node (lf 12013707411) (lf 102816351084699) (lf 128108608643239) (lf 3252619)) (node (lf 8117414157133615939732) (lf 129206509478091) (lf 1135039063399415980) (lf 1835104)) (node (lf 58827026571307) (lf 123709085556881) (lf 139105067180253) (lf 58827026571307))) (node (node (lf 112709673787531) (lf 102816619585683) (lf 6510321693) (lf 3539279)) (node (lf 954862087250813074) (lf 139100906021021) (lf 13282196226605859799080) (lf 3539327)) (node (lf 6509830161) (lf 15906480331) (lf 132506990543024) (lf 138553498501216)) (node (lf 837765199746654346) (lf 1744981) (lf 8658034801) (lf 837765199746654346)))) (node (node (node (lf 1105927) (lf 1433647) (lf 14967054535) (lf 3359007)) (node (lf 113809185431691) (lf 1396146124410372118) (lf 53332555800657) (lf 3457383)) (node (lf 10268893321) (lf 13893165191) (lf 138004616011947) (lf 100066027552796)) (node (lf 56628540203047) (lf 999913480378728646) (lf 139104664330421) (lf 56628540203047))) (node (node (lf 7305658333200028598407) (lf 96218677297294) (lf 12691792317210304249880) (lf 3277107)) (node (lf 7674638256168252850316) (lf 136351522816152) (lf 7181492323) (lf 3375473)) (node (lf 102814874558611) (lf 14027399305) (lf 68727060930605) (lf 131953610063926)) (node (lf 7046832169) (lf 62128917192721) (lf 16980598971) (lf 7046832169))) (node (node (lf 10403029131) (lf 1080961228892078224) (lf 6241804363) (lf 3293509)) (node (lf 14161207443) (lf 1126003273486450858) (lf 127558852821158) (lf 3187075)) (node (lf 2214780943) (lf 113263389532298) (lf 1974385) (lf 2031736)) (node (lf 58827831861259) (lf 132505178546321) (lf 139104127525053) (lf 58827831861259))) (node (node (lf 112710479126669) (lf 1482805) (lf 68725987057693) (lf 3391835)) (node (lf 1677910023) (lf 1135011022027194524) (lf 136904835915977) (lf 102264245534736)) (node (lf 123705863938193) (lf 15906611405) (lf 7852417075) (lf 138553901154406)) (node (lf 1417261) (lf 6241853525) (lf 3187075) (lf 1417261)))) (node (node (node (lf 2617434119) (lf 1360113478899417126) (lf 122060287918278) (lf 3490079)) (node (lf 113811198697611) (lf 100617260679318) (lf 53332287299617) (lf 3342697)) (node (lf 7969714099905612644488) (lf 5436416071) (lf 1126029664987136202) (lf 123155772080156)) (node (lf 96218610196615) (lf 999912930287337614) (lf 2039929) (lf 96218610196615))) (node (node (lf 110511187435657) (lf 62125695688721) (lf 15101272265) (lf 3522871)) (node (lf 1812127763) (lf 32439015923739) (lf 1892455) (lf 3391859)) (node (lf 102265051635850) (lf 8560262142083443769480) (lf 139104396091627) (lf 113262180548666)) (node (lf 1450153) (lf 114912858316945) (lf 68727329366109) (lf 1450153))) (node (node (lf 11476787339) (lf 3557187603) (lf 190221686292554) (lf 3342663)) (node (lf 7748434236364146507923) (lf 1548349) (lf 66528037642343) (lf 3416479)) (node (lf 157232310435854) (lf 5436448843) (lf 13577380161132188794928) (lf 128656685744206)) (node (lf 96218878664843) (lf 8855378520966094717072) (lf 1139548160517701820) (lf 96218878664843))) (node (node (lf 1171471) (lf 1482931) (lf 139103322218701) (lf 3539291)) (node (lf 10256632912558071889926) (lf 1745101) (lf 132506789159081) (lf 126453501706256)) (node (lf 123156108116112) (lf 1695823) (lf 203417436438578) (lf 136355548954736)) (node (lf 4094042157) (lf 14832804051) (lf 3293443) (lf 4094042157)))) (node (node (node (lf 11208302727) (lf 97318524510375) (lf 122060287819926) (lf 3326245)) (node (lf 927837190347636870) (lf 16711606441) (lf 12987084341976047943712) (lf 3457387)) (node (lf 3959660571) (lf 7047094345) (lf 1126029114627145898) (lf 138548935098396)) (node (lf 127005875364007) (lf 53331750412361) (lf 1693423836756607064) (lf 127005875364007))) (node (node (lf 900812294652502150) (lf 132503030849705) (lf 14564270233) (lf 3522875)) (node (lf 5570256915) (lf 1414162721943142426) (lf 1612345848116297766) (lf 3178869)) (node (lf 121506840682651) (lf 7181295691) (lf 139104127639725) (lf 131953878499386)) (node (lf 1908905) (lf 132506252353743) (lf 14020102025498287898684) (lf 1908905))) (node (node (lf 13624500363) (lf 11289668611578937106450) (lf 1810525) (lf 3408207)) (node (lf 99516339626131) (lf 103916399665309) (lf 66527500754985) (lf 3408255)) (node (lf 2214830097) (lf 7315529805) (lf 132507057660081) (lf 126458870415456)) (node (lf 102816082649227) (lf 5704933395) (lf 2048222) (lf 102816082649227))) (node (node (lf 43433863553039) (lf 1482901) (lf 139103053652125) (lf 3408225)) (node (lf 12282175639) (lf 56630151012359) (lf 1925227) (lf 138548129792016)) (node (lf 1482921) (lf 1504246261309063182) (lf 8121131093) (lf 1482921)) (node (lf 12684992683) (lf 16443449557) (lf 3449251) (lf 12684992683))))) (node (node (node (node (lf 1204359) (lf 12684992653) (lf 14967054547) (lf 3162383)) (node (lf 5301985295) (lf 170427993702438) (lf 15101321423) (lf 3342691)) (node (lf 10268893333) (lf 15503794375) (lf 1630362445917274154) (lf 123155503644696)) (node (lf 56628003282983) (lf 114912858300559) (lf 139104933028053) (lf 56628003282983))) (node (node (lf 11208417415) (lf 96768768688294) (lf 66526963769417) (lf 3457327)) (node (lf 6493974569610265067656) (lf 136351657132200) (lf 1013431976446263456) (lf 3309933)) (node (lf 483355) (lf 13490512009) (lf 68726792478797) (lf 123157516910646)) (node (lf 1035927981531652230) (lf 62127843434513) (lf 16712016089) (lf 1035927981531652230))) (node (node (lf 5033385995) (lf 1080961229026328744) (lf 123709622395033) (lf 3178821)) (node (lf 14161191059) (lf 138001260109995) (lf 128108608413863) (lf 3375481)) (node (lf 8117414157133615939724) (lf 113813212455051) (lf 1080994218401956012) (lf 1884262)) (node (lf 58827831877675) (lf 132505178579089) (lf 139105067180221) (lf 58827831877675))) (node (node (lf 95118293049483) (lf 100067639189650) (lf 8389369885) (lf 3211601)) (node (lf 954862087519248530) (lf 139100905971869) (lf 136905372803303) (lf 83572547584016)) (node (lf 53328528777241) (lf 14832771277) (lf 132506722107568) (lf 128658296356966)) (node (lf 1053944579064430763) (lf 5973385299) (lf 8658034785) (lf 1053944579064430763)))) (node (node (node (lf 1543626759) (lf 26941189349391) (lf 14564253847) (lf 3408159)) (node (lf 96216999387271) (lf 12282388647) (lf 53332555800609) (lf 3506535)) (node (lf 119307280490633) (lf 15503777927) (lf 130307900137643) (lf 102265050841116)) (node (lf 56628003266567) (lf 936862535504150670) (lf 138555110105268) (lf 56628003266567))) (node (node (lf 84122371432583) (lf 1450033) (lf 15101272277) (lf 3408183)) (node (lf 7674638256168252850312) (lf 1531963) (lf 194620672491619) (lf 3457393)) (node (lf 102814874558603) (lf 15638143177) (lf 13429734148749316948012) (lf 136351656640566)) (node (lf 11879653543) (lf 101553901283135817486237712) (lf 16846250171) (lf 11879653543))) (node (node (lf 11476770955) (lf 1466419) (lf 6241804315) (lf 3342661)) (node (lf 12013756563) (lf 1126003273486450842) (lf 127558852591782) (lf 3219847)) (node (lf 1812127759) (lf 128656552321162) (lf 62129722695729) (lf 2064508)) (node (lf 10994520702001000833034) (lf 132506252353681) (lf 1139548161054703836) (lf 10994520702001000833034))) (node (node (lf 112711552966797) (lf 4094074931) (lf 105181121531399715324264476) (lf 3440987)) (node (lf 3691192343) (lf 178126521466952) (lf 136904835915945) (lf 1179664)) (node (lf 123705863905425) (lf 14832738445) (lf 6644457523) (lf 131957099724906)) (node (lf 3288703019) (lf 7852466261) (lf 3195139) (lf 3288703019)))) (node (node (node (lf 4764917767) (lf 1360113478899417102) (lf 999917878626533526) (lf 3522847)) (node (lf 113811198697607) (lf 12282405017) (lf 12987084341976316444752) (lf 3359083)) (node (lf 1269787) (lf 5973286983) (lf 1126029664987136170) (lf 126454307012636)) (node (lf 127005338443943) (lf 1712209) (lf 66528306077785) (lf 127005338443943))) (node (node (lf 110512261177481) (lf 97318524526737) (lf 16711950553) (lf 3359035)) (node (lf 3422740499) (lf 1414163272303001642) (lf 57731273482279) (lf 3424627)) (node (lf 102264984453258) (lf 1663051) (lf 132507057873101) (lf 123157785346106)) (node (lf 11879653513) (lf 123709085573321) (lf 14020102025498824900700) (lf 11879653513))) (node (node (lf 13624270987) (lf 3959873587) (lf 190221686292506) (lf 3162443)) (node (lf 86321931657363) (lf 68723570860061) (lf 62129454243913) (lf 3441021)) (node (lf 157231907782670) (lf 6241755211) (lf 13577380161131920359472) (lf 131955220676686)) (node (lf 129204361732267) (lf 8855446076609772716176) (lf 1139544861982818492) (lf 129204361732267))) (node (node (lf 1140973579) (lf 12685058227) (lf 123709890863261) (lf 3244381)) (node (lf 100615582834835) (lf 14228750536) (lf 1080992019110232232) (lf 128652524994576)) (node (lf 123156108083344) (lf 44535523139599) (lf 203416228479026) (lf 138554572243056)) (node (lf 7315267629) (lf 16443416787) (lf 3326211) (lf 7315267629)))) (node (node (node (lf 13355786375) (lf 97318524510351) (lf 122059885166742) (lf 3162411)) (node (lf 88520417992841) (lf 16711606425) (lf 123709890896033) (lf 3506539)) (node (lf 3959644179) (lf 7047159881) (lf 1941613) (lf 1425454)) (node (lf 127005338427527) (lf 62127843434569) (lf 1693423836756508760) (lf 127005338427527))) (node (node (lf 1138699) (lf 132503030849681) (lf 16711884953) (lf 3178813)) (node (lf 5570453523) (lf 103916399648939) (lf 1612345848116068390) (lf 3228021)) (node (lf 121506572181645) (lf 5302214667) (lf 139104396091597) (lf 136351925076026)) (node (lf 15637749897) (lf 123709085573265) (lf 139105067245805) (lf 15637749897))) (node (node (lf 7453250302387237781643) (lf 102816619602099) (lf 6510321749) (lf 3440975)) (node (lf 99516339658901) (lf 139100906021045) (lf 66528037642313) (lf 3441023)) (node (lf 6509830173) (lf 7315628109) (lf 132506789224625) (lf 128657893703776)) (node (lf 129205167055019) (lf 679955) (lf 8658067577) (lf 129205167055019))) (node (node (lf 3154239499) (lf 2007221) (lf 1135030266232471756) (lf 3440993)) (node (lf 12282159251) (lf 1468216364308684806) (lf 59930565173323) (lf 85772107743256)) (node (lf 1482925) (lf 1504246261309030414) (lf 8121131061) (lf 1482925)) (node (lf 11611234445) (lf 16443482325) (lf 3482023) (lf 11611234445))))) (node (node (node (node (lf 1204363) (lf 15906349229) (lf 14564352199) (lf 3244303)) (node (lf 81605370723237347941498886) (lf 170427993702422) (lf 1827023) (lf 3408231)) (node (lf 119307280507029) (lf 13490512007) (lf 1630361895557480490) (lf 126454038577176)) (node (lf 56628540153895) (lf 114912858267791) (lf 139104933028021) (lf 56628540153895))) (node (node (lf 13355901063) (lf 96768768688270) (lf 53332287234073) (lf 3506479)) (node (lf 7674566190327676371080) (lf 136351657132184) (lf 1013430876934635680) (lf 3342701)) (node (lf 3959644179) (lf 14564335817) (lf 68726792478765) (lf 126456051843126)) (node (lf 1384489) (lf 62128917192781) (lf 136905574121688) (lf 1384489))) (node (node (lf 5033517067) (lf 1080961229026328720) (lf 136904298930329) (lf 3195205)) (node (lf 10403111059) (lf 138001260044443) (lf 127008828350631) (lf 3424633)) (node (lf 8117414155484147122316) (lf 129206375243915) (lf 1135037413930401964) (lf 1917034)) (node (lf 58827831894059) (lf 132506252353737) (lf 139105067049149) (lf 58827831894059))) (node (node (lf 112710479093899) (lf 102266662445202) (lf 68725987057749) (lf 3211609)) (node (lf 1237015) (lf 139100905906333) (lf 132506789404873) (lf 85771570872336)) (node (lf 88521223381137) (lf 15906513101) (lf 1085497268139327664) (lf 131956831289446)) (node (lf 1053937981860438154) (lf 6241820755) (lf 8657969249) (lf 1053937981860438154)))) (node (node (node (lf 2617368583) (lf 26941189316623) (lf 14161600663) (lf 3440927)) (node (lf 113809185431687) (lf 12282388631) (lf 70925010313297) (lf 3178857)) (node (lf 10805780617) (lf 1035941177416278150) (lf 138004481728715) (lf 1277980)) (node (lf 56628540137479) (lf 999913480378728590) (lf 136355885252788) (lf 56628540137479))) (node (node (lf 110511187370119) (lf 62125695688749) (lf 16711885013) (lf 3424567)) (node (lf 7674638256168252833928) (lf 33539064487979) (lf 1884387) (lf 3482023)) (node (lf 85772310036618) (lf 14564270217) (lf 13429788191944845393964) (lf 138550679928886)) (node (lf 1384615) (lf 123709085573325) (lf 138555311341754) (lf 1384615))) (node (node (lf 13624254603) (lf 3691421747) (lf 6241738779) (lf 3162439)) (node (lf 14161240211) (lf 1126003273486385306) (lf 127008761233574) (lf 3375485)) (node (lf 157232310468630) (lf 128656686538890) (lf 13577380161132188991568) (lf 123159127523406)) (node (lf 10994736881380184383498) (lf 8855446076609906966728) (lf 1139548161054703804) (lf 10994736881380184383498))) (node (node (lf 918828891648401546) (lf 7852171315) (lf 139103322218709) (lf 3473755)) (node (lf 3691175955) (lf 1679561) (lf 136905372803273) (lf 113259361976336)) (node (lf 88521156264080) (lf 15906480269) (lf 203417436569682) (lf 136355146301546)) (node (lf 4094009387) (lf 7852499029) (lf 3227907) (lf 4094009387)))) (node (node (node (lf 4765048839) (lf 1360113478899384334) (lf 122060287918230) (lf 3178789)) (node (lf 783705509597364358) (lf 16711606453) (lf 12987084341976316444704) (lf 3391851)) (node (lf 3959660571) (lf 7047028807) (lf 1062978719843958954) (lf 128653330300956)) (node (lf 127005875314855) (lf 53331750412365) (lf 13872528070710125199448) (lf 127005875314855))) (node (node (lf 756688309946753158) (lf 132503030849709) (lf 15101272217) (lf 3391803)) (node (lf 5570224147) (lf 1414163272303001626) (lf 57731273252903) (lf 3506547)) (node (lf 1286173) (lf 5302231115) (lf 132507057873069) (lf 126456320278586)) (node (lf 15637815465) (lf 132505178595529) (lf 14020102025498824900668) (lf 15637815465))) (node (node (lf 11476885643) (lf 3691405331) (lf 190221686226970) (lf 3342667)) (node (lf 99516071190675) (lf 68723570745373) (lf 62129454243881) (lf 3359103)) (node (lf 1318945) (lf 7315497035) (lf 132507057856721) (lf 136353267253326)) (node (lf 102815948431499) (lf 1728595) (lf 3129472) (lf 102815948431499))) (node (node (lf 3154255887) (lf 16443154611) (lf 139103322218653) (lf 3318163)) (node (lf 10268893331) (lf 1630279) (lf 1117020816129196200) (lf 131951059927056)) (node (lf 160532187676712) (lf 44535523106831) (lf 2007157) (lf 138555109113976)) (node (lf 7315365933) (lf 14295916693) (lf 3350935) (lf 7315365933)))) (node (node (node (lf 10134610055) (lf 97318524477583) (lf 1777753) (lf 3244331)) (node (lf 97317584773263) (lf 16711590041) (lf 1013431976714764496) (lf 3539307)) (node (lf 221203) (lf 14027399367) (lf 68727060930667) (lf 102266795671606)) (node (lf 819750800968704134) (lf 44535523123217) (lf 136905641238745) (lf 819750800968704134))) (node (node (lf 2885804043) (lf 132503030833297) (lf 136904298930389) (lf 3309885)) (node (lf 10134659219) (lf 138001394393267) (lf 1612345298024710182) (lf 3309941)) (node (lf 6936696433977169445004) (lf 7181262859) (lf 139104396091565) (lf 138550948364346)) (node (lf 1400875) (lf 132505178595473) (lf 139105067245789) (lf 1400875))) (node (node (lf 86321394720907) (lf 100617462112403) (lf 6510321741) (lf 3457359)) (node (lf 117108525703317) (lf 103916399599773) (lf 66528037642281) (lf 3473791)) (node (lf 2214797329) (lf 14027432139) (lf 132506990739664) (lf 131956428636256)) (node (lf 129204361715851) (lf 14295916691) (lf 8658067569) (lf 129204361715851))) (node (node (lf 5301723147) (lf 16443220149) (lf 1008927826794610844) (lf 3490145)) (node (lf 12282159239) (lf 1468229558448218118) (lf 59930564976683) (lf 102264782405656)) (node (lf 12081004712) (lf 1504245711217672206) (lf 8389566549) (lf 12081004712)) (node (lf 15906218155) (lf 14832803989) (lf 3514795) (lf 15906218155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1de637682330e39 0xe3a3bdc32705e9 0x182a3bec393063e 0x134c3b0460b8db2) (w 0x4940a7477f8eb6 0x1e0e1d9838e8f03 0x1b2436347858122 0x1e2621d82f48f0f)) (q (w 0x165a311c6d90c45 0x182c33c478b89a6 0x180c36b85d68f1b 0x1e3e36c86788c07) (w 0x19e43c8c6d90dad 0x126c3cac5d70f27 0x18d636c86348f2f 0x12fc3ccc5fd0d15))) (q (q (w 0x1e7603b86f28f37 0x175c3c8c7910d89 0x1e860d884f88f3f 0x1dea3d1c01f0721) (w 0x1e9e1c887a586be 0x1b5c3d4c6d90d55 0x1eb62eb85550f57 0x1ebe1d983b905e9)) (q (w 0x1a8a3d8c6010c29 0xbb429786490d86 0x1ece0ee822a8a5f 0x175a3dac18b0425) (w 0x180437147b78dc2 0x185630a87b98bae 0x1eee31286af0c21 0xe4a3dec12502a1)))) (q (q (q (w 0x71c10a47a78f4e 0x15941b385608f7f 0xc7c193841a8f83 0xc3c1d882f48f87) (w 0x1eec0a847c5863e 0x58407681528f8f 0x7ec0ff85ce8f93 0x1f36299855e8f97)) (q (w 0x132a3d2c3f10f49 0x1d1427287cf8336 0x1d2c3a4871d0e42 0x1f4e29985128fa3) (w 0x1f563a682e30e61 0x19fa3ebc4ef0b4d 0x1abc32f47d98d02 0x12923edc6df0cbf))) (q (q (w 0x1a0433047dd878e 0x18ba313c6270cc3 0x1e3424c462f8bf6 0x19a636c86688f1b) (w 0x17fc31c47df8cf2 0x18de36986368c73 0x193231cc6390ce1 0x1f8630d82ed0bee)) (q (w 0x11cc23783b505e9 0xe2a3f1c4a1094a 0x1b742eb47e58612 0x11cc1d784a28dbb) (w 0x1f8c222844105ea 0x1ee431947e7890a 0x11cc23782f48f73 0x1e2621887888fd3))))) (q (q (q (q (w 0x4c23f5c5fd0c49 0xbd2098c133000e 0x18bc3074133875e 0x189435786de8fdb) (w 0x1fc610b87ef8bae 0xa4a314c6010c51 0x1b4c36847f38336 0x17fe2ff86128feb)) (q (w 0x186a3fbc64505d9 0x15ca2fbc1770bee 0x8aa2fcc5f90d66 0x334146800900a2) (w 0x186e0e882cf0596 0x176a3fcc5ab0bb5 0x15c16547fb8906 0x188c33c47fd859a))) (q (q (w 0x1ffe0ee82248c47 0x176a400c255056d 0x1b6432c4803890a 0x1fa2403c679100b) (w 0x1b4c3354809878e 0x20362ee874a9017 0x1d2a407c56d097d 0x197c30848118bc6)) (q (w 0x1d8240ac37d1027 0x1d2a40bc5e30bce 0x54a40cc7430bca 0x189631285fd0c22) (w 0xe441c58055012d 0x2076364865c9037 0x8aa40fc19b0999 0x134c25e48218336)))) (q (q (q (w 0x2096255875c9047 0x89a413c1190e25 0x20ae049882983b6 0x105a312c625042d) (w 0x20be218882d87be 0x158c2b0832909ed 0x20ce08b87149063 0x184e30986810dc1)) (q (w 0x1dca370c61502a5 0x205e40b875f0bca 0x20d6193832d0ac9 0x12c2356c5fd0d59) (w 0x1d8a41bc0590a32 0x146241cc71308ca 0x152241dc1fb040e 0xbcc1ea483d86ce))) (q (q (w 0x1b6434a43d585e2 0x5ec15346958d8a 0x1b2435a42a78552 0x1b661af834c8553) (w 0x20fe02680530149 0x15942b083670a8d 0x210e0be82a49083 0x15e42dc484582f2)) (q (w 0x21260d98242908f 0x1672425c1bb0665 0x17ec36a484d8d8a 0xb322fdc6c70b72) (w 0x17a2363c27304f2 0x430b86d58d96 0x70c0e4884f82ee 0x1ace36986b290a3)))))) (q (q (q (q (q (w 0x2429c1c70431 0xe422f4c5eb0bd2 0x12ac28345eb804e 0x215e0fc81e890ab) (w 0xbd242cc255050d 0x62c10c485b876e 0x1806300863a90bb 0x18c231dc18b097d)) (q (w 0x16428d45fd8bfa 0x15428d485f80ae 0x8cc2aa486180a6 0x14cc28a48638756) (w 0x19663d4865890cb 0xb4c2e847a98aaa 0x14cc2e648678aee 0x21ae1fd858e90d3))) (q (q (w 0x21b63c480f70829 0x1732437c6af0d35 0x89a438c5d304fe 0x89a439c1fb0402) (w 0x9dc2c74875835a 0x17f62fe868a90ef 0x1a5a345c1c70a09 0x21e631686978da6)) (q (w 0x1a6243dc55b0a89 0x15bc28086b50d92 0x21f6273855e8d6b 0x12e243fc3fd0ba5) (w 0x1b2c32a488189a2 0x220e2bc87588cab 0x1d22442c3bb093d 0x147c2dd48878aca)))) (q (q (q (w 0x105c190830e9113 0xc0420d488b883a 0x141f0488d8866 0x224628f8552911f) (w 0xe4a364c6c90d11 0xb5438748938612 0x94014841c912b 0x22661fc82f4912f)) (q (w 0x1f0e1b287c3082e 0x15dc2bc85a70e95 0x1e963d2841a9137 0x157c2b181b709ed) (w 0x10b421982f4913b 0x2286185841c913f 0xa4a451c44305e9 0x5e415548a5849a))) (q (q (w 0x22a60e38730914f 0xbd2455c5190e8d 0x9f42c848ad87e6 0x5e412348af8b4e) (w 0x12ac3a342478492 0x17f414442498e8a 0xfcc1f048b1897a 0x169c0dd84f49167)) (q (w 0x4ce1da8132916b 0x144a45bc3bb0715 0x6bc0d048b98b5a 0x191245dc2930343) (w 0x191617680010daa 0x1b5620b83f30941 0xbd245ec0cf07c1 0xfc41f048bf878e))))) (q (q (q (q (w 0x230e20e841b1183 0xd9425048c58046 0x1f840bb48c7894a 0x23261fd85cc8fc3) (w 0x1d3201ac03505e9 0xeac24d48cb8bc2 0x1ac634086b0919b 0x1832467c1bb0b4d)) (q (w 0x1e442cd48d18da6 0x234e2bc87918bae 0x1b6a46ac795092d 0x175c22988d79016) (w 0x236e2f0846111b3 0x237619b833d0c89 0x237e194831f0999 0x1732470c435082d))) (q (q (w 0x1fb40a948e3840e 0x5ac1e948e5850e 0xbcc178849f0942 0x23a61b5854691cf) (w 0x23ae28382b30ae9 0x1402476c5770b2d 0x121445b48ef8a3e 0x74192803a916f)) (q (w 0x1592478c1b9003b 0x234433548f389ca 0x49422b87810cd7 0x111422082f491a3) (w 0x228e21f88a291eb 0x115a45fc3c1117d 0x23a247bc33b0232 0x23e62b2855f0406)))) (q (q (q (w 0x114c34d86af0cdd 0xbd234dc33b0a0e 0x1abe41a85610a82 0x23ee13b827f0595) (w 0x107247ec117029d 0x115a47fc4870612 0x21d4115490188c2 0x164028838e90eb)) (q (w 0x11543ef84969207 0x175c3098150920b 0x1ada483c0850c27 0x2426338856f0d02) (w 0xd042fa86410cad 0x14e428946578002 0x1ac433f490b8686 0x13541d4854e8cff))) (q (q (w 0x53c3f682868d63 0x24361d0854e8fdb 0x243e0cb84e90995 0x175a488c39b0935) (w 0x118446a49138db6 0x1b4436986da922b 0x16d4369c5d70da3 0x193632682ec8db7)) (q (w 0x125248bc5570b4d 0x1b8a36bc6d70f1e 0x175c15d878f8c02 0x18ce32186329233) (w 0xa1e2eb82870dc6 0x190e2098027082d 0x246e1c780230715 0x16da48ec01f0725))))))) (q (q (q (q (q (q (w 0xada368c5d70da2 0x18cc145491f85aa 0x190c18784129243 0x249621a88b49247) (w 0x1e2a493c435093d 0x1b2425c479f8f3e 0x24ae20f84949253 0x24b61b58367093d)) (q (w 0x12e23d5c7ab0bad 0x6bc265492f89a6 0x65c265493189da 0x192632482ec9267) (w 0x1e8626487a1099d 0xaea49ac4e50b4d 0xbdc20c4937824a 0x24ee09284569273))) (q (q (w 0x104c20e80fb0891 0x192e32582ec927b 0x138a297c1f50a5d 0x6a625c84bf0352) (w 0x175a49fc4351245 0x201c24c46d78dae 0x19c2403c07906f6 0x1e3c2eb46718d02)) (q (w 0x1e3e03781468d03 0xd2a4a0c0df0805 0x250e28a851300b6 0x1a22340c681056d) (w 0x1e4c24c4689903a 0x207623087938bae 0x11524a2c66106f9 0x221246bc5d711ae)))) (q (q (q (w 0xc242094885890a 0x2526272855e928f 0x5423edc7db0bad 0x20540a8494b80f2) (w 0x121c3f2494d80f2 0x249e24189268fcb 0x20ba3c5c5e30f15 0x121c450482f81ee)) (q (w 0x2236241888c9143 0x23323f1c4850fc5 0x11c447348cd8bce 0x17ce2f9800091cf) (w 0x22fac5f50001 0x17bc00045ed8bda 0x62f880008bdf 0x5da2f8c61702ed))) (q (q (w 0x191c17641778c32 0x185e37185d685db 0x193a2ebc6df0bad 0x1b2c30246198d96) (w 0x1876365861c8c0b 0xbb22f6c6cd0bd9 0x1b0c35e42ed8d9a 0x17be36185ee8c8f)) (q (w 0x2324c6c30c91 0x19dc2f940018d52 0x192e33b864a8be7 0x21da2fac6410be9) (w 0xd9c43d464187ea 0x19de02b88368c9f 0x2072354c5e11229 0x13dc2b246bd8bc2))))) (q (q (q (q (w 0x1b0e2a3820302f2 0x46c48f46cb913a 0x9a614782688d9b 0x1f8236fc36b0ac5) (w 0x22ea371c4d909b6 0x54240ec0050196 0x14f444e48378cd6 0x21ee409815090ef)) (q (w 0x1541a6491586fe 0x253e1c8838b123f 0x157c2b282030a8d 0x254e405891292a3) (w 0x128a4aac46511ed 0x255e23a83c302d6 0x21ee03c887b06f5 0x25663db85ff029d))) (q (q (w 0x25324adc6d30b71 0xf7446e495d82b6 0x258628e856292bf 0xdfa4b1c51f0db5) (w 0x15ac22a49658cbe 0x16e24b3c5b90d9a 0x1474289456b8ad6 0x25ae073895892d3)) (q (w 0x106a4b6c2e30ba1 0x84004496f81ce 0x166e2fd859a92e3 0x250a2fdc64b0d21) (w 0x46430949738a66 0x1a9632586a48c27 0x25d60fb852d8a5a 0x23ba4bbc0550011)))) (q (q (q (w 0x15e4255878b0d2a 0x14ac29487e08d2b 0x1e2e13c817e8a53 0x15824bcc3d7082d) (w 0x46c4b3497b8a6e 0x34440e496788ca 0x25f613f85d2903b 0xb3213fc27f0b1d)) (q (w 0xaa4336497f849a 0x242648484529303 0x5240a280c101c5 0x26161f0841c9307) (w 0x174a46cc33b11b1 0xbfa13fc5cd04fe 0xd8428949878ca2 0x262e00882fe9313))) (q (q (w 0x140236bc3a10dad 0x17d4329498d8956 0x11e423d82f4931f 0x17de2fb86a69323) (w 0x1b6a353c3f91191 0x147c2da48c98af2 0x104c06583e09327 0x139c26449958836)) (q (w 0x17d24ccc305132f 0x12a42b8499b8106 0x267e2d685da933b 0x157a4d0c3050991) (w 0x15824d1c323063e 0xde24d2c5630652 0x106a4c5c37b1316 0xd541bc49a781f6)))))) (q (q (q (q (q (w 0x8042b0435986b2 0x26ae172817e9353 0x153c2aa835d0a5d 0xbdc20d452f89a6) (w 0xd741aa8500935b 0x264e2bc8992935f 0x26c626783230995 0x9924d9c30d0835)) (q (w 0x26d616882cf04ea 0x1f323c6c78d029d 0xb3a4dbc327065a 0x26ee0f089b9825a) (w 0x3e44dec0f70011 0x270645f84a2937f 0x146c45c81d90a91 0x270e0ec82ce9173))) (q (q (w 0x120c4e0842d0941 0xbc418f8994938b 0xbc41828994938f 0xbbc27389509393) (w 0x273607389789397 0x15ce12683d70ae5 0x12ba4e7c5770f21 0x14cc3e6894309ce)) (q (w 0xa40cf49d18b52 0x99a4e9c4cb0992 0xbd24eac29304e6 0x10bc17a49d789de) (w 0x13ac26449d98872 0x268627589a093b7 0x23524eec0ff1365 0xff445749df883e)))) (q (q (q (w 0x278e272893513c3 0x1dee1fc83650ef5 0x279617884ef115d 0x174a4f3c5350abd) (w 0x5fa4f4c53b1076 0xb842e949eb8542 0xb742e849ed8a76 0x33413249ef8b0e)) (q (w 0x22ba4f8c2cb059e 0x7324f9c2f10652 0x15ba30ec5f10c3a 0x13224fac6dd0552) (w 0xcd44b449f789a2 0x27e6131829292d3 0x134425e49fb81fa 0x10624ffc5a713fb))) (q (q (w 0x9741664a0187ae 0xb9c2e94a0385b6 0x176a502c5a90a76 0xa6c0bf4a078b52) (w 0x1582505c2971413 0x14cc506c4f10366 0x28462c3817e941f 0x284e1af8361124d)) (q (w 0x285627a817b0b21 0xb9450bc2e702fd 0x286e24189949433 0x279a4afc3d912bd) (w 0xaa436e49e7917e 0x287e49889d2943b 0x1742510c23f0acd 0x3b40a74a23840e))))) (q (q (q (q (w 0x289e03480a4944b 0x259a514c53f0b9d 0xc24264496785aa 0x28b625584b89457) (w 0x49422a4a2f85ee 0xc2c3d1841a9463 0x28ce2c288b48f47 0xbc45194a3585ea)) (q (w 0x28de04583929467 0xd0251cc08b0011 0x144a1a0c7f70caa 0x9bc2c14655895e) (w 0xbd251dc56f0aea 0x8fc2b14a3d8b0a 0xa7450f4a3f8a6e 0x1e8c4bb8390943f))) (q (q (w 0x106a520c3090fca 0x251c1848a410196 0x290e29c827e9483 0x21a2522c5790b31) (w 0xc044ca4a478b52 0x14c1c74a4985e2 0x36606c80d29497 0xbb400b865105f9)) (q (w 0xbb43284a4d8976 0x293e178847e8ca3 0x61e26d81870975 0xe3a528c11502a1) (w 0xbdc25c4a53866a 0x295e010819e94ab 0xe3a52cc3611131 0x3f420b4a5b8692)))) (q (q (q (w 0x1e0e1a1878294bb 0x1f9452fc3630abd 0xe2a530c3b109ca 0xec442d4a638686) (w 0x26dc35382f490b7 0x6cc2b246a78a66 0x1f9448f839094cb 0xd8c361491f8612)) (q (w 0x297e52f89508d87 0x22b2361c6c31139 0x18ac12d48ad86c2 0x18ae2728a1e84b7) (w 0x126a533c24d0ae9 0x12e2534c54f0cfe 0x230447f431b8636 0x29b624385da94d7))) (q (q (w 0x121c20d80cb128d 0x31c47f4a6f8612 0xcb43d04a71819e 0x14f413f4a738992) (w 0x14fc0bf4a7585e6 0x276e18189da94ef 0x151253cc1ad033d 0x19fc2aa4a7b85e6)) (q (w 0x155233fc3ab119a 0x18e415c4a7d89a6 0xc844db894e8c73 0x16942af49b785de) (w 0x2a061fe82f494ff 0x169a541c5a10b9d 0x1fa2542c5cd0ef6 0x2a1e25284a30886)))))))) (q (q (q (q (q (q (q (w 0x169a544c0ed11c9 0x198434e4a8b8b92 0x46441b8954951b 0x105c084816e92ab) (w 0x46441b88f6951f 0xae2548c079106f 0xdac2af4a938c02 0x17f425c4a9585ea)) (q (w 0x2a5e1d788a28bfb 0x173454cc59f0abd 0x80c2e74a9b8a7a 0xfee1fd8590953b) (w 0x2254fc11b08a9 0x2a8e0128aa18196 0x1c2a552c30b0835 0x1184231872f05c6))) (q (q (w 0x2aa60ed82ce954f 0xb42555c1bf0429 0xfc43d34aad83ba 0x2abe450830b0836) (w 0x137626e84df0a51 0x1cb226fc42911a9 0x4842fa45298af2 0x48c2f9411d823a)) (q (w 0x11c417a4121823e 0x2ace24f8ab188ea 0x1e1255ac35b0a61 0x9d41684ab78686) (w 0x87c53c4ab9859e 0x2341144a798042 0x2af611e82269577 0x2afe2d681dd059d)))) (q (q (q (w 0x89a560c4af0a35 0x8dc113455b8ab6 0x2b1604983929587 0x2b1e43a81a30455) (w 0x8aa13ac2750ba1 0x174a564c22910ae 0x279c4514acb8b56 0x8f41144acd887e)) (q (w 0x2b460ca84ca959f 0xd2a3efc7df08a5 0x146c569c51506c6 0x2b5e1de84a295ab) (w 0x2b6606d812b0285 0x3060a280c10291 0x16d256dc1b10345 0x6541124add8b2a))) (q (q (w 0xb3c06682ca95bf 0x2b8e100856295c3 0x5040a1820500dd 0x2b9608c8150840b) (w 0x133a573c1810455 0x23c1c84ae98962 0x1b2425d408f8616 0x27842d34aeb8d32)) (q (w 0x2bb612a857093c3 0x28564578a151169 0x173a577c51d0a05 0x9dc1324af185a6) (w 0x104c551841a95e7 0x5e411b883095eb 0x2bae0c08aea95ef 0x2257cc35f07a1))))) (q (q (q (q (w 0x1b641c84afb8192 0x1e963d283908db3 0x2b1a57ec1db1369 0xe441c7830900b6) (w 0x133c0d8819e95ff 0x9541424b018992 0x2c1618484ce9607 0x2752583c3091601)) (q (w 0x6144274b098342 0x12bc28b4185831a 0x194632882fc9617 0x12c2586c6290425) (w 0x1e9447f4b0f8692 0x1e9a3d2c3091126 0x106a588c3f1080e 0xa8a589c32d0646))) (q (q (w 0x26b258ac8cf04f2 0x8c26749ad883e 0x6ec2b24b178042 0x254419183909633) (w 0x13942654951876e 0x15e4214859a9637 0x2c7623881328b37 0xd3258fc1330949)) (q (w 0x12c44e9450f8a1e 0x22960c088a49643 0x200a440c8810b4d 0x13bc2af4b238b52) (w 0x14541b1851a964b 0x21403b86ee964f 0x2cae1d285549653 0x29a62f383a114d1)))) (q (q (q (w 0x1bb2596c0850dc1 0x1452597c74302c6 0x2bc5974b318a6e 0xe841bd4b3382ae) (w 0x2cde1d08740966b 0x179c4864b398a9e 0x2cee0428740921b 0x2cf60e685f30c41)) (q (w 0x89c112805112e1 0x2cfe13282c892e3 0x25c25a0c1db0011 0x7445a1c2cf15c2) (w 0x173c1fe858e968b 0x5fa5a4c5d3168f 0x8dc4b84b4b83a2 0x9cc14682a4969b))) (q (q (w 0x9e41654b4f835e 0x6cc0d7822496a3 0x16a45a389ec96a7 0x27c24f6c2e10a76) (w 0x21fc2c74b4785c2 0xbe017811290ff 0x145257bc53f15ed 0x21cc1674b558a76)) (q (w 0xbc41f04b5783a2 0x2d425acc41b061e 0x21fc2c64b5184e6 0xe8c1d587548b1b) (w 0x1184231871a90ff 0x2d664608b588e37 0x27525adc8bf0ac9 0x12c42654b5d8332)))))) (q (q (q (q (q (w 0x1cd4231870c96bf 0x2d8e299856096c3 0x19ba5b2c33b06f1 0x19be22982f712ca) (w 0x2b524b2c1990525 0x16945154ad58b5a 0x32459f4a6f94de 0x12ac3934b678592)) (q (w 0x2dae1b5854496d3 0x1ba5b6c2dd0595 0x77456a436d86da 0x20e638d883895ab) (w 0x173c5b5cb6b0ba1 0x105c321810096df 0x64e0c98aba96e3 0xbd25afc5ad16bd))) (q (q (w 0x8a25b9c3c30792 0x11fa5bac01f004a 0xff44c883650fd2 0x2de60ea8b3096ef) (w 0x7a25bdc3a10931 0x15425bec22900a6 0xcc089455189a6 0xbc445f89ca96ff)) (q (w 0x14cc4be88689397 0x173c5bb85d290d3 0x2dde272856092fb 0x2e063db866106f5) (w 0xb742e74b838676 0x127a5c2c5ab0b0e 0x2e262c28b87917e 0x2e2e2c382790ba9)))) (q (q (q (w 0xbd25c6c33b08ad 0x120c49f4b8f8796 0x2654002830e927f 0xcb427c4b9187c2) (w 0x140a5c9c5a50376 0x13b42654b95838e 0x14d427382f489db 0x2e6622d85d2972f)) (q (w 0xe3a5cdc0590269 0x2e7624283bd0122 0x1d0a5cfc487071d 0xb9c2ea48cb9196) (w 0x1e6c2eb4ba19322 0xa457a479b8956 0xca427c4ba38006 0xbc417983d2974b))) (q (q (w 0x2ea619d8770974f 0x2eae20983231245 0xf825d6c0530449 0x15142ea4baf87ea) (w 0xe25d8c2f308de 0x24c57f4bb38656 0x2eb65d6822895ff 0x2ed617788f50fb9)) (q (w 0x2ede1dd83cd1651 0x2ee60db81b10451 0x1df24a8c2ef12a1 0x21023bec2ef069a) (w 0x5645124bbb89e2 0xb3c0ed8afa977b 0xe843914bbf859a 0x227c2524bc18e56))))) (q (q (q (q (w 0x2f1604287229787 0x2f1e326807d0be9 0x193a2c5c58b05e9 0x33c459464f8406) (w 0x27be2d589ee9793 0x251a449c4871125 0x16b44dd4947890e 0x22462ef88909377)) (q (w 0x23a56cc2db15b1 0xedc592408f890e 0x211e2ee88469797 0x2b0a444c5df1111) (w 0x16a44344bcd83aa 0x259607f896490d3 0x1e8a4e3c327138d 0x121c52447a3890e))) (q (q (w 0x27a62d489e89493 0x230a4dbc327136d 0x179c5bd48c38bb2 0x27b60be89ec96f7) (w 0x1a9a48fc487123d 0xc57f46a78b52 0x22e62d688b895ff 0x2eea3d2c4870f49)) (q (w 0x178c3cf4bbb82f2 0x234e2ee88d28f3f 0x2ce236bc5e70dad 0x179c3584b398bce) (w 0x2f3e21c8a488d63 0x2bfa4c9c5e31325 0x1c57e4aff890e 0x10162028b1095fb)))) (q (q (q (w 0x2aba4e8c2ef13a1 0x17742cd4aaf890e 0x14be2f1852e8b37 0x21a2a2c1ff0a89) (w 0x2d6a588c5ef0c0e 0x12ac25d4bd1847a 0xa42628ada97a7 0x1d641d186fa97ab)) (q (w 0x1b9c1d1871097af 0x2f6e0ff81e897b3 0x2f6a286c50d00b6 0x151a5edc225175a) (w 0x6041144bdd85de 0xd7c1a54bdf80e6 0x2f765ee84f697c3 0x2f8e3a6851f0a05))) (q (q (w 0x13e25f2c05712e1 0x1dda27cc4cb1362 0x127a4d8c76b09a6 0xbc417983f307a6) (w 0x144c02d81e297cf 0x16bc2ed41e38a2a 0x1bc41d2874e97d3 0x1454593854897d7)) (q (w 0x1d94269876e8a93 0xcd419d88aa97db 0x2fbe19d84589157 0x105a5f8c33b0a0d) (w 0x140974bf387ea 0x2fde063812e97eb 0xea5fcc1d50449 0x2440544bfb8662))))))) (q (q (q (q (q (q (w 0x2d262d58b4897fb 0x28a25ffc53f0ba5 0xb2a600c53f0b1a 0x11d444f4c0383fe) (w 0x301e12e817e980b 0x2852604c3f50b21 0x134c2cc43fd87fa 0x16b40ee8b429817)) (q (w 0x303622885749687 0x1262607c0eb0be9 0xb7c6034c118756 0xb22609c2d1059e) (w 0x173a60ac2db04ba 0x16b428a4c178b56 0x306e2c68c169833 0x105c20e83211131))) (q (q (w 0x30761d288909133 0x27c25b5cb6b182d 0x16ac5b54c1f96a2 0x306c53d858e96d7) (w 0x305253dcb6b0b56 0x80c28a4b6b825a 0x2f744204c218a92 0x1774369884697bb)) (q (w 0x2d445a9817e8da7 0x16441fa86429847 0xb7416643fb87f6 0x19841bf4c258b56) (w 0x18543de4c278f6e 0x2b82615c0791853 0x16a44324c2d83a2 0x274e27289d290cb)))) (q (q (q (w 0xa12617c33b0e9d 0x21e60c58b9510f2 0x21e2468c33b11a1 0x17ea43cc2550956) (w 0x6ac271835707d2 0x141c2ba8571062e 0x21e410984bb097e 0x1e643f584ab038e)) (q (w 0x18b4359863110de 0x84e0c58255050a 0x242fdc1a31759 0x6040df82248c5b) (w 0x21e60c588b08c63 0x1e4a458c0e7082d 0x12c0374c318bca 0x1e5a619c1490286))) (q (q (w 0x4945124c358bca 0x1ee63dc8b02944b 0x1c325d1c5d91745 0x30e60928c378232) (w 0x1bc261dc80b11ed 0x1ef261ec15f02c2 0x8523ddc2150f76 0x62c58146238c46)) (q (w 0x854313837a987f 0x1eee03b87ba8c4f 0x175a586cb0d0c2d 0x2141bf4c418bbe) (w 0x311608b8bbc9887 0x225aac1d916a9 0xa5c0804c4781f2 0x31260038003053e))))) (q (q (q (q (w 0x312e46585871031 0x11f2626c0850e9d 0x313e0a1813f00d6 0x1d22628c07d0be5) (w 0x62c3b24c538ef2 0x315610b87bf0e52 0x2ac05381b50489 0x91614f89ea836b)) (q (w 0x542453c17d114d 0x1eea62bc12500ee 0x15e42db47bb838e 0x316e0f5854898b3) (w 0x119e23484670c99 0xb32234c4251221 0x2ee427c491184c2 0x2b7424a4bb98996))) (q (q (w 0x3176095800895bb 0xb3262fc05f027d 0x1cc5294c618256 0x21840ef822694a7) (w 0x31962318c3098c7 0x140a414c0891051 0x118424c450390de 0x31a6049822698cf)) (q (w 0x1942635c65305fd 0x13b2328c421084a 0x7fc42044ed832a 0x140c6204c6d96ee) (w 0x2a4c30b4c6f8a3e 0x31c611b817e9527 0xef42524c738476 0x6041114c75890a)))) (q (q (q (w 0x177c1d58c6698ef 0x319e07885e88757 0x2d8a47ac3af11e9 0x26944c84c7989d2) (w 0x2b6a63dc53f0ba6 0x4cc24f4adb8042 0x31fe2318a9e98fb 0x2d6a640c3e90b05)) (q (w 0x10fc2504c8389de 0x11045b94c859382 0x1a02643c4a10946 0x178c6054c8984aa) (w 0x32363d887809917 0x54a647c6371001 0xc5c2714c9181e2 0xbd2649c4bb097e))) (q (q (w 0x32562b1883506d6 0x55264bc1830509 0x319a141c2190506 0x109424a4c6781de) (w 0x326e23086d29933 0x185a64ec4610b71 0x228c25249219242 0x11c423a8133193f)) (q (w 0x129423a88a29943 0x14f417a44758946 0x32962c2885a9947 0x32062b88c810ae9) (w 0x329e09481270be5 0x3142654c22d042d 0x14cc2b14c518102 0x287650e85709957)))))) (q (q (q (q (q (w 0x3252656cc670be1 0x18540aa4c9587f2 0x32c61dd8564995f 0x12820e0c1c11959) (w 0x80c28c4cb38fd2 0x15044eb4cb583f2 0x2e3a2a0c5630aca 0x2e3e2a089d7878a)) (q (w 0x2aa65bc1c70569 0x12ac6374cb980d2 0x9f413c85ce98df 0x32f64d2897c9977) (w 0x32fe22d82d30ba9 0x185a660c45b11a9 0x6ec4994c8d991a 0x17de2fb85309267))) (q (q (w 0x139e27383cb0ac9 0x330e48986970a0d 0x1ef2662c6931925 0x116c49d4cc7810a) (w 0x1a2e19d868a9993 0x1282665c5a10abd 0x5b46434ccd9146 0x11c445f8474990f)) (q (w 0x333e08880ae88e3 0x1dda668c6a90e99 0xb7c0bf4cd388c2 0x118424b4cd585b6) (w 0x26e60ed89b899af 0x4b46094cd98bb2 0x336e03986e09827 0xb3a4b0c9610ee5)))) (q (q (q (w 0x337e1038cdd83fe 0x33863ca8839092d 0x338e0bf84f10e55 0x83c672c2290e39) (w 0x8b40398181041f 0x33a617b838c99cf 0x51a675c09310e9 0x3345794ced809a)) (q (w 0x81c1008b7695e7 0xbae12e82ea99df 0x1b82678c0790dc1 0x8aa679c71d1676) (w 0x13943954cf5812a 0xe8437b4cf78e4e 0x1ff2377c87f0dde 0x177c3af47fd8bb2))) (q (q (w 0x256e230895a90ff 0xefc27882410ac9 0x74411a822699f3 0x4ec4f7826499f7) (w 0x14e4037413b8256 0x1c06a81e7028e 0x17642e9826503fe 0x33f614e872080df)) (q (w 0x33fe17082dd02fd 0x1fda3f8c18b0fe1 0xf941a9807d18ce 0x1ec422a845715ca) (w 0x185c46a880b0632 0x118c4ac89130f26 0x2045e34d018232 0x2b941ee83e506a6))))) (q (q (q (q (w 0xc643d8845508ae 0x1e4c30b88d51016 0x2f1e08c84631226 0x340e60b82771835) (w 0x1bde37b85330de9 0x1c5a4e7c9cf0ba1 0x2f1c3874d05978e 0x342614a817e9a0f)) (q (w 0xb846014d0b8532 0x1bc1664c038bb2 0x176417089c280df 0x34361d087969387) (w 0x33762ec82e119b9 0x1502311c6230931 0x28a40fc8585197a 0x17641708cdd059e))) (q (q (w 0x343e1708bfe99bb 0x17644f84d118bb2 0x1c8c68087109a27 0x345e23086fa9a2b) (w 0x54266fc5d919bd 0x314c3114d198f62 0x1c82311c71d0dde 0x1a8268dc70f1a02)) (q (w 0xc3c20c4d1d8bd2 0x209e41389069a3f 0x1a0c16787b114a1 0x1bbc3118499037e) (w 0xe8c35e46238bb2 0x1d0c3a0874d0dda 0x232c68d4a5182ae 0x55c52881670e86)))) (q (q (q (w 0x5fa528c71d090e 0xcec66e8747141e 0x20140a8837b022a 0x126434186790f62) (w 0x2ca437686230746 0x1bc16746238e3a 0x27aa037c2e30bb2 0x174c037813b1806)) (q (w 0xb8c3a0862308b6 0x55c2ec829f02e6 0x30c2037ca51090e 0x1d043a586ed0746) (w 0x5442278b808277 0x1bb41d186170f62 0x55c59487410276 0x1be243806f0e3a))) (q (q (w 0x283c28c81d902fd 0xcd419d87470a66 0x33744f5413b8bb2 0x198c3d88151022a) (w 0x1ec14f813b06f6 0x1d0437687490746 0x55c03788190bce 0x1d0c528871d090e)) (q (w 0x4ee0ab8d1480df 0x764689462382ce 0x158c1e2847e9703 0x28a429f823f0b0a) (w 0x20da23fc5d91a22 0x1c3c59d874708c6 0x344614f82451702 0x188c68882e113d5))))))))) (q (q (q (q (q (q (q (q (w 0x188e0b38157053e 0xa7c0bf82e108fd 0x188c2f387490542 0x1d3a23fc74302ce) (w 0x4ee40c81670276 0x209c38e88191a0d 0x59c23f88190276 0x55c38e8a5100de)) (q (w 0x4ee14e806f890e 0x342a23fc1570d79 0xbdc4a246239806 0x188c32084190f6e) (w 0x116c20f85d30ba2 0x1f543ca84990936 0x1bb41d1847f0e9a 0x5cc59487430e82))) (q (q (w 0x121c15681570bb2 0x3ec09d88190e3a 0x341c3a1406f80de 0x4ec40c806f02ce) (w 0x2462037c1570e3a 0xb9c5ff413b838e 0x188e0e38a9288ff 0x5fc1738cb518f5)) (q (w 0x179c14f8749141e 0x1d1c3db88cb1032 0xe8c1bd83350676 0x1d0c2ec86ed02e6) (w 0x32aa0b9c4870e82 0x5fc11f883b197a 0x20641508533053e 0xcd43a48bc71196)))) (q (q (q (w 0x23dc49d8b7b0e8e 0x5cc0b3870f08c6 0x17fc405865f0cf2 0x1ef430686110c16) (w 0x1d0c39887411676 0x55c037871d090e 0xd6c4ba406f8bb2 0x27c20b9c5b50b72)) (q (w 0x16d62ec817f03b2 0x5fa2dcc23f1971 0xd4c22b4641853e 0x117c48987931016) (w 0x209e0eb82ce8f2b 0x31724a2c5d91405 0x1a40a249eb825a 0x29460018bf49407))) (q (q (w 0x2fd60bf8c071849 0x209a5ffccc10289 0x5fa413c5d905be 0xefc2dc4c0385c2) (w 0x25ee11f897a8b73 0x280a62ec06b0281 0x3045cd4a0385ce 0x37c0a04cb986e2)) (q (w 0x73c42e82fe997b 0x4842fa86210ca6 0x86242ec11f0246 0x98c63047ef8fde) (w 0x33062bc876298c3 0x2632683c05f014d 0x32e40a24d118a3a 0x115c4af84549973))))) (q (q (q (q (w 0x340e2ec8d029a2b 0x176422d848d139d 0x32661cd8c98939f 0x346e3a9851f0ea9) (w 0x348611680730155 0x18d631a86cf108d 0x2102691c45d0c99 0x1dc2692c561040e)) (q (w 0x7ec0f14d2788c2 0x174a694c5d90a2a 0x34a44a1851306c2 0xbdc4fb890c9a53) (w 0x34a62ec8d2893ef 0x13942998a850f99 0x1f543874a858bb2 0x116c23185d11a57))) (q (q (w 0x2be2696c5b10bb2 0x6044bd8cb511be 0x17641508b0302fe 0x14cc4a48b7709ca) (w 0x5fc17085b491bf 0xe5468885628b6b 0x2cd41bd822d0e92 0x1d0459d833b0fe2)) (q (w 0x21bc3db8661090e 0x1d143a3871d0bae 0x2be62ec8b5492f7 0x219419a8b350e91) (w 0x1d0425785d90a36 0xbec42e4b55890e 0xdec1bf893b0736 0x2b02688c4611202)))) (q (q (q (w 0x2d543a68d11066a 0x1fc410c81bf03da 0x18a424387411676 0x1edc30b86610ce2) (w 0x1d140c587430bb2 0x1d0c4bd84fb0e42 0x1bb24bdc7210e3a 0xe8c2b18ac1847e)) (q (w 0xb844be4b55872a 0x71c2b189a50e62 0x18a410b8219045a 0x14fc5aa837b0cc6) (w 0xcec14f82a102fe 0x2cec3a087430bb2 0x206446587450316 0x1d1c3a185e70e92))) (q (q (w 0x34a2688c721090e 0x283c0bf84af15f2 0x20644658533053e 0x34443a185e70e92) (w 0x5fa694c71d12f6 0xa7c5078d2f83f2 0x219428983831956 0x34a425785330bb2)) (q (w 0x20642f387491a22 0x1c743a1897b1196 0x60465480ac8707 0x2c042678b170036) (w 0xbdc37684b10037 0xdec1bf83950746 0x1edc30b86610c52 0x25ee38e87470676)))))) (q (q (q (q (q (w 0xe541d1801b0dd9 0x1bc4bd401b85ee 0x2cec3a083830e86 0x6c1bd497b8e3a) (w 0x25ea00dc71d06fe 0x25a459c497b890e 0x198431486ab0036 0x17643db86170c06)) (q (w 0x13443a489698e82 0x1d0c0378a1f0c56 0x1c7459d897b0706 0x287e57c817e8c57) (w 0x1c842da88df0e61 0x15dc57687309953 0xcd428c87cb03b2 0x14ec6548749166a))) (q (q (w 0x1d0c2ec829f02fe 0x2bb615087210e82 0x9540bf8b810e61 0x256c2b8829f05a6) (w 0x1c8436e82a91136 0x49442e489b887a 0x6fc10c81891a2a 0xc5428e852b0a32)) (q (w 0x1b5c59c837d066a 0x13943a483a1166a 0x1d34230889b09a2 0x1d0c2ec82a115da) (w 0x1c7459d874109f6 0x1edc33886610952 0x1aac30b86330c52 0x18ac36e82a90c06)))) (q (q (q (w 0x626390897b0706 0x3162295c2a10b69 0x192c135817703e6 0x13a43a683e302fe) (w 0xe5c1cd8533172e 0xbdc4b4837d0e92 0x60c26584cf09a2 0x7fc10a82190302)) (q (w 0x146c28981bf0a3a 0x1c742ec801b066a 0x1edc33087410e42 0x180c36786170c52) (w 0x32242bb8af08037 0x176412a81250ae2 0x6fc141857083e7 0x30941658577022a))) (q (q (w 0x176416e8d030b9e 0x1c3c5978d008507 0x306c63c87d50482 0x1cc44f6828302fe) (w 0x17fc3a185d903e6 0xaa430b86290f6e 0x7ce29985b10dba 0xaec0aa857d0381)) (q (w 0x9540928c970ae2 0x15d43ea897e8383 0x57408a84510e1e 0x2cec2ec8cf302aa) (w 0xaa43db85ff0e3a 0x34b2141c7310dba 0x109464c831711da 0x3c42fa865305fe))))) (q (q (q (q (w 0xcf40e0828301de 0x1c7459d87410e86 0x18cc3db87d90bfe 0x180c36286170c02) (w 0xdf42d886dd0552 0x7cc3a483a1166a 0x2cec3a084b30e86 0x1edc330874b0e3a)) (q (w 0x5540788d148383 0x326416982cd022a 0x17fc2ec846112b6 0x15e43db87d90ce2) (w 0x15c412682550e62 0x12a40e0874d0af2 0x1d0c36e82a90036 0x1c7459d87410e42))) (q (q (w 0xe0c03781890e96 0x274a00dc48712f6 0x18cc46f406f8542 0x12a412a85710d72) (w 0x161442d857700de 0x62627287cd150a 0x312c0c4852b0e61 0x1d2403784b1150a)) (q (w 0x6c46588190bce 0x6e3a187210706 0x574387406f853a 0x7060e389368313) (w 0x2f1a0f9c4630e1d 0xcf6387828382ba 0x28a21c1c53d1291 0x14ae2ec853f1352)))) (q (q (q (w 0x30d422d88e3139d 0x14ac3a483a10dae 0x1b142bb859d09a2 0x14ae2ec86030f22) (w 0xe843a4853f16a9 0x18ae23188f68b6b 0xa540bf85b51705 0x6c3a18b3b0532)) (q (w 0x1c743a3806f1032 0x107c500464b8e82 0x309c46988db05ee 0x2cec19d86538e96) (w 0x206400d874301f6 0x1d343a0871d00de 0x192e24387470c96 0x55424680151a29))) (q (q (w 0x1cc41be81250f7a 0x14ac4f685b5084a 0x1edc33886610bfe 0x1534555452b8e96) (w 0xcdc28e852d0a32 0x10842cc86db066a 0x234c2bc86531932 0x7ac295874d08c2)) (q (w 0x1b1414c829502fe 0x185c30187d90c52 0x176407d8b3b0f6e 0x206400d871d0e86) (w 0x192c27d806f0e96 0x234c3a6401b8e82 0x6e243801a80df 0x2f4a19bc1b71a5d))))))) (q (q (q (q (q (q (w 0x12ac5f8452b8316 0x192e08b81508a5b 0x194e39c8c570de9 0x1ae62f385e10ee9) (w 0x23f23eac7bd0e7d 0x2b94386485d82ba 0x584380489b8f7a 0x5840ae86fc91bf)) (q (w 0x1c0c214875691c7 0x23f6214873c91db 0xe8c37c84290dc9 0x23b624b849911da) (w 0xcec39889c30e8d 0x5441bd81150f7a 0x1a0c33c87b1100a 0x28145c18746926f))) (q (q (w 0x16d449b849908b6 0x82c00d88df02fe 0xe8444345b58912 0x1d2c2148797072a) (w 0x1c0414d81b30376 0x1224105801b11be 0x24de3de8730910f 0x17443a5845b09bd)) (q (w 0x16d413c827d052e 0x1c043a085d9110e 0x6c24388df1676 0x24da26fc4890416) (w 0x16d60a88115128a 0x184c38746158c2a 0x6c59d88df09be 0x137e24384890416)))) (q (q (q (w 0x24de38484290eed 0x1bfa4a2c48919c1 0x11845eb48fd91fa 0x24da4adc49b092e) (w 0x23b64ad88ed08c2 0x1b9249bc08515c9 0x1d620b0c16302c2 0x346c2dd46e59a36)) (q (w 0x2cec30a45bb8eb2 0x1224105801b11be 0x166c3a54615890e 0x1c3c16a846b052e) (w 0x1cc4380874d0c2a 0x1224105801b09be 0x166e243874088d7 0xe8c3a48a3f0dd9))) (q (q (w 0x12645bd8747072a 0x182c4058679171a 0x4942308cc70c1a 0x1d3439884870e82) (w 0x1224105801b11be 0x1854235817e8c2b 0x2b94387446b89be 0xa5c3a545b58b6a)) (q (w 0x182c33c84970852 0x11842438b3b0b6a 0x137c46f87010e9a 0x16d6244820b0036) (w 0x334230ac4610e99 0x82c244801b11be 0x19ac5c6495b89be 0x1d1c08a896982a2))))) (q (q (q (q (w 0x1bb45aa8a3f19be 0x2dec1ca83a30e92 0xe5c1bd497b8932 0x48c2fa88dd0c9a) (w 0x54c0a880b301d6 0x1a0c33c87b1100a 0x256c211842712f6 0x185424387411676)) (q (w 0x1c0446f85b502fe 0x137c244820b0036 0x221c3a0446b88d6 0x78a235c46b090e) (w 0xd8402e41e38a66 0xa4420784ce89bf 0x1856092873e8b6b 0x247c3f283630ac5))) (q (q (w 0x221e08a81468d07 0x1baa030c0610151 0x54c0a78077024a 0x25ee469877492b7) (w 0x1e824bfc349146d 0x1e861848a731392 0x20744ea80291611 0x273e184841a9353)) (q (w 0x25aa426c6031099 0x2a745b749ed824a 0x107419084489453 0x134c4264a37882e) (w 0x29ce18487a6947f 0x2a164358bf30b1d 0x218a54ec4e91081 0x238c5e3486389a6)))) (q (q (q (w 0x8cc33f48e38dfa 0x21560e388548cff 0x65e0cb81b70995 0x218a10ac7c70429) (w 0x19e447647ab8f56 0x6f60de8bfa9557 0x209a576c20b18a5 0x178c2a84827825a)) (q (w 0x2bc62f28c988aa3 0x29ca0f1c5a903c5 0x178c4314a73890e 0x2ce60be8c0090c7) (w 0x320a5aac3f117cd 0x12146504b6f85e2 0x18b60bc862c9703 0x1e8256ec5e515b9))) (q (q (w 0x179423447a1890e 0x2f1e2f08c9c88d3 0x2e3a4f9c32713e5 0xb9c63d4b8f847e) (w 0x2f9e0ff817e97af 0x1b4a5f9c51f0eb9 0x234c4d84bfb88ca 0x11044e049b1909a)) (q (w 0x81c2a444418942 0x300613180088a93 0x13e24bdc9b112f5 0x412d49b18336) (w 0x2f765ee883084b7 0xf8260dc1bb09f1 0xbdc4b74b5596aa 0x2c2c10e838e92df)))))) (q (q (q (q (q (w 0x2dcc44f86d498a7 0x107c4bc43c38786 0x1bac03b8ae48dab 0x316661489798e1a) (w 0x89263cc24d0381 0x6044114b7d96fa 0x229425f4c7b85ee 0x106c1eb82f70aea)) (q (w 0x60456444bf882e 0x320e0b188cc914b 0x12fa64bc2f7125d 0x6445d644bf8956) (w 0x29162698a449933 0x2b4054805f02e1 0x32761ca8ce882e3 0x328613180fd1175))) (q (q (w 0x2c2c1c782031079 0x77c1a48093044e 0x32a62148700907b 0x68607a81a113f1) (w 0x3ec20b85731175 0x15ce20f874d0af2 0x29163a28a450e99 0x291225fc0fb097d)) (q (w 0x2752522c6030d8a 0x1d2266fc29301a2 0xb845fa4a45948a 0x2d2a670c5ab059e) (w 0x33a62d582d1184a 0xb8c4dc8c610011 0x28fc3a249b98b56 0x3406380842918c3)))) (q (q (q (w 0x2ffa681c12d0679 0x1c3c171816700be 0x19fc37680090506 0xcf233fc74509a6) (w 0x19fc13182cd05c6 0xcf233fc71d0b56 0x19fc68180090256 0x1eac376433d8e3a)) (q (w 0x59c62f467f8e3a 0xa0c1fb870f05c6 0x2fd23d5cd0307c2 0x19fa5facce103ae) (w 0x3ec20b80090f56 0x1c7419e841f0342 0x75c53d41a18e8a 0x98c12e80091376))) (q (q (w 0x1c3c17182cf059a 0x1c3a19ec5ab02ba 0xcf433fc15d13d6 0x6865228d010342) (w 0xb32141c2830e29 0x6843a4433d9802 0x39c64687308343 0x348a53dc1a10f57)) (q (w 0x126c24b85f50752 0x2c225ffc42901d2 0x22c52d4c5f800e 0x33864c88a0294b7) (w 0x340605381b50066 0x29ee0d08a7b18bd 0xecc4c88cbd05e9 0x17c0458d010772))))) (q (q (q (q (w 0x32f622e852e98bf 0x32f4073892b0835 0x2cd417b82f90676 0x1d040aa83a106fa) (w 0x4943878c5f1676 0x218c37688df02ba 0x19e435585ff0cc2 0x1d1439886030f6e)) (q (w 0x29ec0ab871d0b62 0x3ca495c1a1148a 0x2ffc000c0010c12 0x17fc3de808100fa) (w 0x180c3db87950cf2 0xa04079c125191a 0x2405887310e3a 0x280c4d581428c13))) (q (q (w 0x26ae01880331322 0x5fc03482e7027d 0x280e06a82950532 0x237c597815d0e1e) (w 0x1224004860902ae 0x182649581a1148a 0x1d1a495c0d51355 0x1d0452d838d145e)) (q (w 0x134c61a8d0d072a 0x14ba1c6c6dd0d92 0x1154245854f09fa 0x109421084d308b2) (w 0x26ae07d8b0889fb 0x1bb41c684290e02 0x1c7430186ab10c6 0x16402880070e8a)))) (q (q (q (w 0x3ce05880f290c7 0x22517c41f082d 0x1c74140886301e6 0x26ac46f40f38e62) (w 0x2132079c0f3000e 0x2406380cf145e 0x3ce3a284d301e6 0x1822431c0c70011)) (q (w 0x3ce3a481a101e6 0x33ac3a083a118c9 0xb840ed870f02fe 0x76c16782e305ba) (w 0x18143fb41a18b56 0x233404383a908ba 0x19e46868c3511aa 0x13f464b46058c06))) (q (q (w 0x13f651783d70836 0x343ca8605083e 0x32343de812501ce 0x17fc30186ab0e62) (w 0x1b7436487b70ce2 0x106c63d89d48c0b 0x16c430287448c13 0x1e0447e403d807a)) (q (w 0xf2302c0e701f6 0x3cc52281a10416 0x107c4b584fc807b 0x1aac33886c9147e) (w 0x68630187b70dba 0xe541d089030ea1 0x68438a84631862 0x68608a85b1025a)))))))) (q (q (q (q (q (q (q (w 0x19e41c688cd0dd9 0x107c304438d8c06 0x256436480e7071a 0x14400387450dba) (w 0x29140d0811500b2 0x6444fd403d807a 0x686004826319d2 0x28bc20d8c7b19bd)) (q (w 0x28fc20f800901fa 0x4fa1c6c6dd0d92 0xe343a244fd82ce 0x3cc52281a1071b) (w 0x98c16841a1807a 0x28bc51f460983ba 0x118c4ef84169357 0x31c09589ab0e2a))) (q (q (w 0x68401e8009019e 0x62201ec03d071a 0x26b451f41a19372 0x134c4ea8181097a) (w 0x5fa1c6c6dd0d92 0xbdc20d843b19c2 0x55c0c08191097a 0x3ec0c48489165e)) (q (w 0x3ec1c649ab91be 0x6863a288df0342 0xe362d582e30679 0x28fc4d58cdf145d) (w 0x134c36e86c9052a 0xe343a288df01ea 0x29140d080070312 0x1d020d0c03d01e6)))) (q (q (q (w 0x12f21c6c74717de 0x155417b822d18ee 0x28fc20f84930836 0x1b7435586c901f6) (w 0x1d1446f84d30c06 0x31824d5c05100ae 0x2406380cf145e 0xf407981a11356)) (q (w 0x3ce01980a6807b 0x116201ec03d0e91 0x1b5422a41a1816e 0x39c3db867111aa) (w 0xf43a546d592b2 0xb3c59882ea807b 0x16b40f0886505a2 0x2d240df8aee83c3))) (q (q (w 0x2fd417182cf02f6 0x1fe438d42eb8b56 0x10a425f88e29357 0xaa44d588d5083e) (w 0x1b741418d050d92 0x12fc38b42838e3a 0x10a408c86fd0e2a 0x7cc46a86d5083e)) (q (w 0x78436e86c90552 0xbaa0f0c03d095e 0x1d143a3874d0956 0x1bf602d8a4a85d7) (w 0x244c34b86a905d5 0x1c042d8857291c7 0x1a5c471842905d6 0x78436e89130552))))) (q (q (q (q (w 0x15ce0448abc85d7 0x1d143a384bf0e01 0x89c0c88c70897f 0x39c37080730456) (w 0x20ac6758c709357 0x106c1f082f1061e 0x238c20f89ab082e 0x76c5b58007007a)) (q (w 0x7864cf81e105d6 0x784175cca10011 0x11840b9879291c7 0x16b430480089357) (w 0x1d143cd87468c13 0x106c4efc2f71373 0x27e40c0806f083e 0x182400487f901fa))) (q (q (w 0x1d020f0c1e111c6 0x331c3de850714a6 0x1cc43a381c70956 0x1c3d58b0891c7) (w 0x315c1df86ec93f7 0x2c22471c73111c6 0x7844fd4a458c0a 0x2c244f6873e93f7)) (q (w 0x2d6444549ed940e 0x1c35489ec9497 0x1c3db85ff148a 0x6044ef839093db) (w 0x1eac52589d50126 0x277e0038c35072a 0x277c20f8429097d 0x78436e86c90552)))) (q (q (q (w 0x156c28b44bf93f6 0x77c1a48093071e 0x3ec6548cd08ab7 0x77c432855b1496) (w 0xf425789fb097e 0x21dc17a44bf800e 0x277e11d8c9890ef 0x207444588e30e89)) (q (w 0x1edc2ff800901fa 0xf425f89130d2e 0x28ba471c1e10e3a 0x27ee302841b1352) (w 0x78c43281fb1671 0x17fc4fd4a458b52 0x2914037841f0f6e 0xf447181e1095e))) (q (q (w 0xbbc1b1889c91c7 0x22924fdc94f0716 0xbdc3de879b00e6 0xe32452c74713f6) (w 0x1d041eb833b11d6 0x1d1c25588a51116 0x1edc33885ff01fa 0x244c34b86dd0552)) (q (w 0x281c3cb83950e8a 0xf4004806f0e62 0x22960f084bf11c6 0x1d3430186cf1355) (w 0x109421084bd0b2a 0x13ec3a286dd0d92 0x106c17b854b1372 0x165601e80fd083e)))))) (q (q (q (q (q (w 0x6042ca8a071371 0x28bc20d8cdf05ee 0x2407e88a5083e 0x8920f0c4bf03c2) (w 0x78a25fc23b0322 0xcf20f1c86503f6 0x207458445959552 0x9d613b8274914b)) (q (w 0xd627980350665 0x251213bc85b0715 0xa0a279c0090256 0xa0e0f082eb025a) (w 0x2292175c605145d 0x17fc03782eb0c0a 0x1b8a141c2830f6e 0x165c16b83d90672))) (q (q (w 0x211c482845704d6 0x1d1c0bf870f0af2 0x19e433487450e9a 0x19f43c3867b0fea) (w 0x277c5a6871b092e 0x4540038057025a 0x13cc01e828303c2 0x3ec380428383c2)) (q (w 0xa0c214841f082e 0x4b438d86d48507 0x45414180cf0012 0x2aaa141cbe903c2) (w 0x292c30280fb0c16 0xbae4cf828285af 0xce617589ed0505 0xce42b9855b05ad)))) (q (q (q (w 0x784003805719a2 0xbac01e8283095e 0x28bc06780088507 0x784141806f10c6) (w 0x292a16bc7f90507 0x1445cd838f0f56 0x1e5c1ca81e1026a 0xb942ea42eb85ae)) (q (w 0x2bdc4b8817f0c9e 0x15c4ea8b090322 0x2f241f0890307ea 0x4544b58a2f1496) (w 0xbac09a81310506 0xb5e16b803d03c2 0xbdc14981811371 0x33c063841d019a))) (q (q (w 0x30ca0f0c1e105ae 0x281c0f042d782ea 0xc468441e18506 0xefc04585b9014e) (w 0x55c0048a4b00be 0x3ec0c48489165e 0x326c3a6428391be 0x2cbc0ab8c4f05a6)) (q (w 0x20bc50181890912 0x2cbc0c4828301aa 0x55c01e848911be 0x33445d428383c2) (w 0x292c1df890285d7 0x3ec2448b2f0012 0x237c07d82eb11be 0xbae0f0803d0506))))) (q (q (q (q (w 0x1d1c19cc52d0e81 0x13ce5f280088853 0x1f1408880910159 0x107420b888b105e) (w 0x13cc06380cf047a 0xa0c46f8b2f047a 0xbac0f081570912 0xa0e3a581e1807a)) (q (w 0x8a411581b31695 0x13ce00288c485d7 0x21da2adc4331491 0x10d421686058866) (w 0x51c0b746698776 0x5fc11f80608cf7 0xc8c18740618116 0x16d62da89468cfb))) (q (q (w 0x227a371c343113d 0x1b8c3f2889d0a6a 0x104a3d5c8850866 0xc043f447c587ea) (w 0xff61fe88b4914b 0x1052462c24f0509 0xbdc4ca48e3860e 0x25160d68bba920b)) (q (w 0x25ae4e984e50996 0x24d449885890545 0x277e0ed8ac69357 0x1dd24f6c31f0825) (w 0x158a501c5e30bba 0x7c20d4a4597b6 0x49436a4a498046 0x58461e87048dab)))) (q (q (q (w 0x294e11e86ec82c3 0x56638781590e01 0x14145c682b11111 0x180c43786710d9e) (w 0x147c2ef8c410f6e 0x1fbe0c587ee94f7 0x28c236fc3650dbd 0x1b7a31cc1250c72)) (q (w 0x347a554c361196a 0x29ea555c0050192 0x3241344a7b8676 0x2bbe2ef874884d3) (w 0x23ba584cbf30ebd 0x5b42524b318676 0x20443a44b4b8792 0x2d360c487429023))) (q (q (w 0x44a273c23d09cd 0x293a5acc0d501ee 0x2240044a4f85de 0x2e6e2f3874896d7) (w 0x1baa406c80d0e99 0x1ccc39c870d1522 0x201e1d188069523 0x2aea54ec1791539)) (q (w 0xf5c49c4abb833a 0x17c03481e69273 0x106c1eb866e9777 0x10dc252466f882e) (w 0x2fce1d0876c97df 0x2fd6186819d099d 0xdfc1be833b17e5 0x2c26584876297e7))))))) (q (q (q (q (q (q (w 0x1d320b1c163100d 0xfe4491480795de 0x21fc3b14aef87e6 0x20dc3a346b98d72) (w 0x24dc38a47638e1e 0x21fe3d8869e906f 0x2e4249bc4f10abd 0x1d5a5ffc92315de)) (q (w 0x30144e44c339106 0x18d415b4c059562 0x30f607e80088c6b 0x5fa627c29312ca) (w 0x89c38e4b5196a2 0x1ee039807b18af 0x1bb262fc29d0e01 0x22b42094c6182be))) (q (q (w 0x840d148b7916e 0x2eb404c82288043 0x2b6c1134c658346 0x1e0461b4c77844a) (w 0x1b7c2404c37829e 0x54a240c483170e 0x7c2794c7b80f2 0x325e0e8820889e7)) (q (w 0xdf25a3c5ab168d 0x9f4604496f92de 0x17c0a04c99926a 0x108c213864c9937) (w 0x109e13e82a28847 0x189e19d81c70c4d 0x13942d6894516bd 0xe0e1e08382928b)))) (q (q (q (w 0x20b2654cc950949 0x3fc552482d81fa 0x2141be4aa5890e 0xe5c22f8498997b) (w 0xb7c0348c9699c3 0x2aac2438416992f 0x13d658984f49557 0x1912589c0e90be9)) (q (w 0x2b8a05dc3e70176 0x161449a4ae38a7e 0x252410188f299d3 0x340629b8b7699d7) (w 0x3ca4e7c487139d 0x3ce23c899113ae 0x340e089877b015d 0x341a682c3670a31))) (q (q (w 0x1c5f24d078116 0x50408680ae97cb 0xcbc01d4d1180d6 0xcbe0448cfa8077) (w 0x346e67a80930011 0xe4a691c15f0e01 0x1e437646d98db2 0x15d44c084589a53)) (q (w 0x34b607f80089303 0x2ab2698c5790e99 0x66c2674aad8b5a 0x34d61dd8cea9a67) (w 0x1efa235c46b0e85 0x5fc11b871d1652 0x25f44d2829b045a 0x1d0c5cd8ccb13ae))))) (q (q (q (q (w 0x17642e785850b0e 0x34de39888191196 0x5fc15182370035 0x161c4be89a50366) (w 0x1c7269cc5d90b9e 0x2aa411b87470426 0x1d1427882f502fe 0x158c4a4855f164a)) (q (w 0x179c2c987211a72 0x161c2e987431736 0x232c2ec85cf0b0a 0x1d1269dc7311032) (w 0x13240e384298852 0xc7c39884b10e8e 0x1c742c2885b0652 0x161c14d817f046e))) (q (q (w 0x34ec665897d134a 0x176446588190b9e 0x280269ec7431736 0xcd426689090522) (w 0x219465a84a9095e 0xa6c0bf81f91a7a 0xc7c3bd89a50652 0x2e6c69d8ccb12fa)) (q (w 0x173c2c385770e86 0x232c2e9845b1032 0x2ca41bd49098bb2 0x8dc65a871d066a) (w 0xa6c69b817f0e8e 0x18a433089a50e82 0xe544eb897d10b6 0x2424665869f0d3a)))) (q (q (q (w 0x16142c387431736 0x206446585d90b9e 0x32d433b834a9213 0xa6c0bf89c315f2) (w 0x25f41b2885b134a 0x173c2c285870ba6 0x12bc50f46778bb2 0x161c33b8949126e)) (q (w 0x166a33bc5d90b9e 0x15c435b8671171a 0x33741658115049a 0x13c4255817f03f2) (w 0x158c4a4855f0e8a 0x116c2e785870aee 0x19dc3a385d90ba6 0x232c3a18b9b1212))) (q (q (w 0xa3c20c46779032 0x7e466e82cb1792 0x1dec4d2829b02fe 0x242433b897d063e) (w 0x161c2e987431736 0x206446585d90b9e 0x1d1c10987308cef 0x8dc55489f10e3a)) (q (w 0x13c417a817f03f2 0x25242af8b250e8a 0x19dc3908d390ac6 0x173c2e985870b0a) (w 0x232c40c85930bb2 0x19de3a18b9b0bce 0x1d0c5cd8a0d1031 0x2b0c56d82248d6f)))))) (q (q (q (q (q (w 0x9e414082a30036 0x8042b081fb02f2 0x20643a18b9b19de 0xa4468f49098cee) (w 0x2b0c11283890332 0x12bc0f187628713 0x1c7424387411676 0xa7438081650712)) (q (w 0xd943bd82f507e6 0x7ec2ec85cd08b6 0x33bc1708201134a 0x1c3c40c87431736) (w 0x1c84465867705ce 0x8042b085a11212 0x206433b87431736 0x59435b817e82cb))) (q (q (w 0x1e2a0b2c67704f2 0x5942af8ae309e2 0x20643a18b9b0cee 0x13c453241659196) (w 0x29445fb8d1e8713 0x264461287fd07e6 0x2344277873105ea 0x27643a089350b4e)) (q (w 0x14f446f80ed090e 0x5945cd85330e8e 0x1c8414f870104e6 0x116c3a18819052e) (w 0x176446582790ba2 0x21fc28046779896 0x1d1437684ab18f6 0x12c42b284cb0796)))) (q (q (q (w 0x6cc0d780ed05ea 0x169c19d87210b0a 0x27643a088df0536 0x13c41508701090e) (w 0x14cc3a3867702fe 0x1d0c5cd853f0a7a 0x206446581650a3a 0x49408c8d2a82cb)) (q (w 0x59624181648cef 0x174c4388ae302fd 0x1ff613c85d08d6f 0x1dba438c3a512b9) (w 0x8ec38e487f8956 0x19ae335845891a3 0x24262728acd1269 0x20324aecd1d0a61))) (q (q (w 0x1c724e1c8cb086a 0x5942ed4a01842e 0x287e5e6817e941b 0x1ec5d18b410b5d) (w 0x2ca438e82290bb6 0xf34376816500e6 0x15741ef83bb0e82 0x232c45f83f50b4e)) (q (w 0x1ee40389c3101a 0x9bc17d81851679 0x23ac02181f10172 0x15bc2ba84b90976) (w 0x1b2422c8bf10a02 0x197440586970d66 0x2e619d84ab0cb6 0xcec05c807b06f5))))) (q (q (q (q (w 0x1d143a0839509f6 0xfd42d384d107ae 0x22fc1dd89e5127e 0x270c40688cb100e) (w 0x1d041e68d2880f7 0x9be46588070776 0x6fc15d825911b9 0xbec22c83351616)) (q (w 0x253431b880b05f2 0x9bc3de81250c1a 0x1d1c4a185ad0e62 0xf5c1fa891700f6) (w 0x27943a284af127e 0xf041ca880d1386 0xeec3a083cd0dda 0x232c40388bf07c6))) (q (q (w 0x205463d407b82ae 0x104c07382f700f2 0x55c03d8c99082e 0xe540b2880d1386) (w 0xeec3a083cd0dda 0x2bba03dc8cb100e 0x22fc03d89c513c6 0x232c4f281650776)) (q (w 0x1ee403880d1386 0x278c5ff87a30011 0x232c40389e5093e 0x1ec40689c302ca) (w 0x13c4416829700c2 0x2ffc45b88f113c2 0x105c084816f13c6 0x2acc24f84a507e6)))) (q (q (q (w 0x20344e189e500f6 0x1864658165100e 0x1c74038823d17f9 0xa8c43c817d1892) (w 0x23c40b780610e42 0xfcc20b80e70212 0x1d1455984a505e6 0xbdc4f084f109a2)) (q (w 0x27944f18bff116e 0x1ec24f8807101a 0x1864e181651196 0x1c604f829f02dd) (w 0x1c40bf8237012d 0xa740b74071813e 0x284c038838e812f 0x2acc030848105ea))) (q (q (w 0x278c5ff87a3094a 0x1ec24f89e109e2 0x270c46589e502ca 0x2a3a038c807101a) (w 0x27c038800707c2 0xbd42408a13071e 0x2acc4f18bff00c2 0x279403d84a5093e)) (q (w 0x232c403880d1386 0x156c3f4406182ca 0x18440c8071910a 0x169c625817e80f7) (w 0x1845e584ef0a7e 0x1d14516874684df 0x2d343de860f0d92 0x265423d807305ee)))))))))) (q (q (q (q (q (w 0x68c57f85d51592 0xa5c13c87310b52 0x21240bf8b851976 0x16842688a610f46) (w 0x9bc17a853d0abe 0x216c03080710366 0x1d1a240c07b02ca 0x197659786ed0f76)) (q (w 0x305c38e88650e62 0x1204571823703f2 0x1684530822d095e 0x9bc17a853d0abe) (w 0x216c03080710366 0x13bc651448180f6 0x216c24085650ac6 0x1d0a240c06100f6))) (q (q (w 0x5944ca47bb9736 0x1eec099849f114a 0x12060b280610902 0xa8c58a817d1761) (w 0x42446784b10b6a 0x273c3dd87e30b0a 0x281c40880611466 0x20ea2dac16500c2)) (q (w 0x5fc2098ae30702 0x16a465d83f30b9e 0x233c0b28533148e 0x16d403d80610b0a) (w 0x5942e385da8703 0x2fc07045c780c2 0x2fe20b8403020a 0x1d143a382130e41)))) (q (q (q (w 0x1c7420789a901c3 0x4163988387044e 0x18b43f1c0e10e39 0x1cc40bf82a301f2) (w 0x118c0e386388c5b 0x1c743a1870f0e8e 0x106c3168291044a 0x2fc1eb83df020a)) (q (w 0x8040fd87310b8e 0x14fc5d08ae305c2 0xbc4169827902fe 0x59403885930a96) (w 0x33a41c08585119e 0x18424085b500f6 0x1d741098724817f 0x2eb43f141058eb6))) (q (q (w 0x1cc414b80090346 0x155c2d5817f0f46 0x17542e8853f0ab2 0x164c2a583df07e6) (w 0xe042c288cf0b4e 0x1842da807b19d2 0x12ac2fe88588427 0x171e3a287470e42)) (q (w 0x5942e387f90e61 0x39c2d384d100c2 0x12ac494860e8b8f 0x1d143a3870f10ba) (w 0x2e842d587310e86 0xa5c0bf85db0a7e 0x104c07382f70b8e 0xe0405f8213082e))))) (q (q (q (q (w 0x33a42d388cf09a2 0x16d403d80710b0a 0x1840b2848105e2 0x10bc42d8a7e80f7) (w 0x14f403d84350f76 0x10d43dd806113b2 0x300c60b40bf80f6 0x2ba21c0c061170a)) (q (w 0x21ac2ea4481843e 0x1204121817d15c6 0x14f42b1855f09d2 0xbd41848a730f56) (w 0x10b421988770fd2 0x2fc40c88110776 0x169a03dc06100f6 0x13c41c040bf8b0a))) (q (q (w 0x1752219c5610703 0x5ba240c53f03f6 0x233c3c545b58542 0x184571878a8b8f) (w 0x183e62585a68bfb 0xb3a316c6b700c1 0x1e2c2e8463985c2 0x1ade03085a913d2)) (q (w 0x17f640c83890bf9 0x26323d5cb2f02a1 0x1c723f1c60d0d2e 0xa5c0bf48078456) (w 0x158c04f8a72901b 0x1eea40ac2f30a7a 0x212603d83bf077a 0x158c4d1809f0721)))) (q (w 0x21e621a881090bb 0xc8c4a748b78f76 0x16fc23987e90b4e 0x20443dd88b7093e) (w 0x212450680610b52 0x8b782ca 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1992356458997280227334),(13,123160269013145),(14,109412682498185),(16,1035927981128999055),(23,65289410570967669760229511),(26,4888595568657767060404891605606545),(29,977373488317800582),(30,614090803521227667738425557089),(48,2064513),(55,16912425048),(56,1139543211977146575),(61,13892714625),(71,114363102011527),(75,1121496923335000208),(92,12359800471727045754959),(93,28110587807869520008265734),(95,1139547610493419733),(96,8117414157133615882380),(108,64383048328715367900954771),(112,70730646769450823509827631),(121,5132046383621863369512268780912780),(130,4746653367379123207885708836954159),(142,224854087524358),(144,27179311110),(152,12483526811),(153,123709286916303),(157,4722848400468722704410),(172,10470228001),(176,123155504037921),(177,4722803382616337235985),(178,1826945),(184,554660008236408864685138469000),(185,63140926257732844179407098236942032968),(187,222104838832168),(194,31131758528153741401669642),(195,13208413748962376736809),(196,10469777441),(201,792729753027223687),(203,1040455771018895529),(208,1558286154745438227),(212,891425031574052344718489616454),(218,594274089419844137426158207116),(222,128103306305670),(224,1414189110826254383),(240,614087780911355058662230925409),(241,76473450479738993235148974),(249,10469777501),(258,544755278406032920444406988938),(263,6494001589552519897103),(265,7969952822575526019201),(266,1771099123350495248398),(290,16711516313),(291,131953275027600),(292,15705358435),(301,17531416866987303042629638),(308,12483715223),(311,616566985609865394661874794625),(314,1139548159443640499),(315,8892330559207405863110),(319,9335178537559157080276),(321,74961887318280646809354337),(323,70372435574806),(339,16644489368),(340,3449203),(363,4543804506497413293108400376414352),(373,842272098110193806),(374,216059672625224),(397,13208332681419164295238),(407,842269349196734603),(411,128105185681579),(412,1630416321987272746),(414,75564800543959784178663558),(416,32039633624114613744893962),(428,1504253408134668358),(438,995390085313699978),(448,75264635367615904592912513),(449,9335174030110903509197),(452,136905372598441),(454,1558374127755739162),(469,12987070839973862440977),(481,8302034747196278227089),(490,1080987070167130256),(509,1135041811171410055),(510,76171514195260714602135752),(514,119311173279886),(529,1837521980254421017),(531,134702389592216),(532,1630431723405295658),(537,75264635367615901505814657),(544,8892344075504718184601),(563,1837537373954220104),(564,12987052816778052313120),(565,1008928924359458863),(568,75264524615086170910752925),(570,9187491980683265704093),(575,9335178533709792256157),(576,9335151512112028033195),(607,1085468127255675049),(622,37783396483989687744757812),(623,66800715464475091397607563),(627,1085494517279613073),(630,1121523315976298665),(633,14899339399),(634,8855486620552498839702),(636,9150666051479267508390),(638,56825306493165181198278796),(641,1914089222441812010),(646,130305752514731),(647,1130528314731618442),(660,1116992771535577142),(661,13208350699117684908079),(662,1630361895893065770),(663,61147003124512628533347499552801423432),(672,9187564032779745624237),(674,1080994218401956011),(676,623997346519062210572633743530),(680,13577348635934797389872),(685,15101190345),(693,114852675792873177769017395),(697,1085463728873414795),(709,1139545409590984885),(710,9224489064268377325748),(714,75564800543959785588080774),(717,1826894),(730,1121489226753605776),(732,72845418363038630533013646),(733,7707939643711617773674649356976188),(739,1121530462130905260),(747,3473536),(756,213856219643910),(757,8191291231259122057351),(758,216055242899462),(759,218254266155014),(760,213308745809960),(761,222652312666118),(762,224851335921670),(763,37480832969660159670714408),(764,229255959691314),(765,69519950035413760782459014),(766,1085490669458792577),(767,3514655),(768,3547451),(769,3383424),(770,626472622171585121259710218448),(772,71031291808897980798419078),(773,3383583),(775,9187523506980705968257),(777,70370891898894),(778,138550948364315),(779,3539072),(780,3187015),(781,75564800543959785588236422),(782,17531343052985563827470346),(785,4722848401019082498074),(786,1771099121151471960078),(787,32341717509559933328547854),(788,3547439),(789,1558304301452484637),(790,75566756119528323721527425),(791,3449143),(792,96768767647783),(793,3547447),(794,37783396389387154447810586),(795,3416379),(796,9335178504019824165018),(797,13208332681418425950255),(800,136900741759129),(801,122060287918215),(802,3099395317538511470598),(803,3252597),(804,218258695880776),(805,1288061931168702478),(806,224306009833544),(807,130307833077937),(808,36573585112556085078188038),(809,86446830016421184703684640),(810,1126029664987168970),(811,32039412254177976394006534),(812,3023183),(814,8634085111981398163503),(815,3481935),(816,3514703),(820,9335137995266167873743),(821,157785422118938),(823,67103352657642288665149454),(824,3514715),(827,12684591131),(829,544750442739634438176733528204),(830,1049465170840576134),(831,842258351462817825),(832,576493741612089370),(833,8892384612848361922736),(836,2941263),(837,13355929156954645553199),(842,37783396483988588098945098),(843,3416427),(845,3948044635120364806186),(850,200666509836360),(851,1139543212648243404),(852,68725987016736),(854,3481969),(855,8892375597952793968813),(856,13577312604388663763017),(857,3416435),(858,4280131072690821414986),(859,9003069574842529677441),(860,138554573062273),(862,68725986951200),(865,623996742093032377856596467912),(867,137451504312474),(868,3449191),(869,623996742093032377856596476104),(870,1414199006430904349),(872,576529479565672508),(873,68727597662268),(874,8190930882811832786976),(875,508960090381549647),(876,8634076139426088599690),(877,576529479565672540),(878,3440768),(879,132505983885488),(880,70370891841550),(881,1058469622054510795),(882,9298240005716868702286),(887,1080977169931051089),(891,9335119933581074186256),(894,999913480378474635),(909,138548934877277),(945,8633778838620776693774),(956,95667176218673),(957,14832836817),(958,8634076139426289926282),(959,9150621011627119288416),(960,157234122457110),(961,8670969627573977489550),(962,8191286726563405881489),(963,3449209),(964,14564294809),(965,12684984488),(966,38689205310393581574504470),(967,4462635249165255837419295248351370),(968,70376865300568),(969,576514084792041504),(970,576514083785015322),(971,576514084523606048),(972,3481959),(973,576519583088295974),(974,1035907085977903119),(975,544999334170386520),(976,1117024664487215311),(977,118761216139399),(978,127007485771918),(979,8191331766408306016398),(980,12359895052267089952816),(981,1288152648394162190),(982,576522881690370096),(983,116562259992721),(984,3547423),(985,1058448728514674830),(986,11142297321521979711530),(987,3506304),(988,70372704051238),(989,16107962497),(990,157234122457102),(991,11142315338119512449038),(992,132506722082992),(993,999920627405693078),(994,1103503968993714374),(995,166578159304718),(996,1288082823433101326),(997,1139548161054187691),(998,1139543212648366288),(999,1044962122311065775),(1000,8338468814851498491950),(1001,9335178533710799323338),(1002,10552672619530864033806),(1003,1121530463808848073),(1004,3514721),(1005,2744448),(1006,8892344075504450085024),(1007,194069976989770),(1008,3099395317540793450536),(1009,1292592473864724554),(1010,127007553347786),(1011,1139534414675706009),(1012,139103322218696),(1013,3481903),(1014,247725469443768342),(1015,4722830383870988599310),(1016,4722830383871055749134),(1017,1040432131183337622),(1018,3416445),(1019,213310893555784),(1020,16980361403),(1021,2048225),(1022,1139548161054572725),(1023,1058448728581857446),(1024,1414163272303042586),(1025,16779059407),(1026,3383631),(1027,93469629595694),(1028,1139543211977187537),(1029,3416411),(1030,136901479989416),(1031,13208332673172088709158),(1032,16644964481),(1033,2744607),(1034,5132046386646281077086516443095185),(1035,136355549806721),(1036,16644833409),(1037,67103057766500568564629638),(1038,1035943925054292115),(1039,1044962120432017583),(1040,1040432130981970062),(1041,13208413754460270542886),(1042,1053965465020031072),(1043,1004405532851937419),(1044,842269899086766219),(1045,932347939015483531),(1046,999917878827737235),(1047,122060086124691),(1048,9150670557827942449320),(1049,1035913683047768091),(1050,132505715417264),(1051,86446682307337514650034208),(1052,138553498763357),(1053,1126029113016426669),(1054,623994324020014200917109104779),(1055,6494024117452704669832),(1056,9298244509318241452204),(1057,136351657074856),(1058,16644489389),(1059,1711436585998450748),(1060,14027448449),(1061,7969930299079226892424),(1062,70376865202264),(1063,1918659564040838266886),(1064,32340684347767820887670790),(1065,11142315338119445266446),(1066,13355924651155659382831),(1067,1053944579265749130),(1068,170428262178838),(1069,132505379938511),(1070,596758433750201786885163196561),(1071,1126029114626760843),(1072,1126029114626662539),(1073,85222285721734),(1074,1139543212648317098),(1075,1139548159443116093),(1076,1139543212648267957),(1077,136355885293748),(1078,8191300236812263563411),(1079,3481963),(1080,4169319983513774276625),(1081,103915594293390),(1082,96218677321870),(1083,76473708761179823500034248),(1084,131956496605313),(1085,2951834876848168452113),(1086,1085497268072218825),(1087,1117021358502240355),(1088,108208048433055081740124230),(1089,1135020363916157006),(1090,1085491220020134095),(1091,8117414155483744403483),(1092,14020088508102268911676),(1093,8486502188486216564870),(1094,123708951306390),(1095,14228807815),(1096,13577366650333239574576),(1097,127007486197902),(1098,85770296074299),(1099,122059884912775),(1100,999920627405652118),(1101,1288131758478589966),(1102,9150670557827942711496),(1103,15101272268),(1104,115462613680263),(1105,136904298930380),(1106,1139534415615615175),(1107,16644415640),(1108,102261762416683),(1109,1126029660623855691),(1110,121510196502728),(1111,1135044010866049236),(1112,122060287918103),(1113,14832787602),(1114,9187577558973267247304),(1115,16107823233),(1116,76171182131347189529133243),(1117,8486326530506415587462),(1118,14228807835),(1119,132506252378321),(1120,14564352146),(1121,138001998069906),(1122,170427993727014),(1123,1013431976446238880),(1124,576529479901216860),(1126,12987016787981636993041),(1127,136905573990569),(1128,132503030800430),(1129,8389599320),(1130,576514084792107040),(1131,70374918864922),(1132,576519582350196815),(1133,68725986967626),(1134,3099408829990284967942),(1135,10201341985),(1136,1121520017173266582),(1137,8191327261708763971719),(1138,247725469443735566),(1139,72543851211628798608523421),(1140,1135037413930541228),(1142,7140032177226189380179675566579744),(1143,13356005721448725102666),(1145,1121528813870252208),(1146,1013429227197423769),(1147,1558304301116940317),(1148,9298244509318241820880),(1149,1126034609567867050),(1150,9150422813660022513722),(1151,127007687565462),(1152,1558314197057093658),(1153,999913480378343563),(1154,122060287934535),(1155,576504186167099418),(1156,9187577559523358728417),(1157,9335178530411660304589),(1158,13577312604388730871887),(1159,1085494518957400233),(1160,9224218816401206624403),(1161,3408000),(1162,2914918868503589240846),(1163,9187577559523492823249),(1164,576493191252230170),(1165,999913480378728583),(1166,8191286724913869807751),(1167,1053969320358043852),(1168,576490992228941846),(1169,8486502191785020342472),(1170,9187577558973267321032),(1171,136904298954960),(1173,626446022704158281875865084041),(1174,1067476821644869837),(1175,13208413754460270772294),(1176,136904701657257),(1177,127008761110697),(1178,1121530463808970968),(1179,1121528814205796521),(1180,118757322809415),(1181,190221686227003),(1182,614085967522756282893936935095),(1183,9187514500330804592840),(1184,73752592536779443454320793),(1185,9224435015574619799756),(1186,76171588022775454071480489),(1187,127008090243279),(1188,1121528814205984976),(1189,1288072926284955665),(1190,2951834874649145196561),(1191,8634076139976448901318),(1192,76171219020329538498928782),(1193,2842752),(1194,4612167947020373565454),(1195,1013431975707648145),(1196,70370891874326),(1197,10552375358860546015254),(1198,307042983687456023622700843014),(1199,373842204814802950),(1200,9150521906047507890285),(1201,4722929496602325114972),(1202,100617260753031),(1203,114860719424489438734409757),(1204,3948017606372419125262),(1205,623997044324487282064853745838),(1206,9335178535359059812509),(1207,100953497265011768407810062),(1208,792729753094414482),(1209,76473782548158868056817868),(1210,33853944816845430664527933),(1211,111610229284998),(1212,86445058993882116544389152),(1213,76171477301772560941129816),(1214,9335178530960275210428),(1215,8670969627573507727499),(1216,441397848425512986),(1217,544757697290793403921059741836),(1218,999915678797578386),(1219,1765467133854670854),(1220,9224435015574619922637),(1221,100957333674368742474727496),(1223,179771359182854),(1224,139103053611165),(1225,14020088512500718198876),(1226,122060287934662),(1227,1085494518957547718),(1228,132506655146185),(1229,1842015679511912458),(1230,203424885801010),(1231,15772401851),(1232,136904701657289),(1233,132506990485703),(1234,132506990485680),(1235,999917877821104281),(1237,616566985868164852638689968280),(1238,122055857741895),(1239,1630361895557636173),(1240,74962256293718160435437736),(1241,1040453574210011271),(1242,9224214310052061986962),(1243,9335137990867584409801),(1244,1053968765232398374),(1245,1058449279075721355),(1246,84122774093958),(1247,10268893322),(1248,8892344075504718610592),(1251,14899880137),(1252,127008492945609),(1253,9298244509318174744777),(1254,122060286877719),(1255,127008090218646),(1256,9335137998013806002377),(1257,75264524642109965081100456),(1258,837770147146154130),(1259,132505379938449),(1260,16711885004),(1261,1121523315976560841),(1262,1040453574210281607),(1263,69520134529876093897367686),(1264,1135044010866090200),(1265,9298280541963484373208),(1266,1135044011470029001),(1267,8892389116998885998797),(1268,1139539913106604205),(1269,102814874558598),(1270,999917878626623689),(1271,1139547609687875765),(1272,9224218816401273946282),(1273,138555176919241),(1274,70376529608786),(1275,911193692718559914615343013959),(1276,842273746773524627),(1277,614091105900292574227858055366),(1278,1612416766616059942),(1279,108208048433055081739894822),(1280,1360182748199043086),(1281,138554572284025),(1282,1139539913106366621),(1283,16980467934),(1284,136901480054956),(1285,16711606444),(1286,2048129),(1287,1139547611097555113),(1288,1139547611365474472),(1289,136904298832075),(1290,76171514195260714266558664),(1291,1139514621654532253),(1292,139100905865373),(1293,123709555376326),(1294,70376529608754),(1295,8892389088408227872910),(1296,8892393620597372199057),(1297,9335178535360200933549),(1298,1288061932712230937),(1299,53199119357155448965939336),(1300,76473782561672416254722225),(1301,127558852821199),(1302,1612347497450889286),(1303,122059884773465),(1304,190221686292539),(1305,9335174029561080512725),(1306,76473745650164371560169672),(1307,74961665957367710313808022),(1308,932325396946477190),(1309,112443752373287389384835154),(1310,1139547611365736648),(1311,576527280341049432),(1312,1040453574210486479),(1313,76473782579684065045807309),(1314,72846414644858892733243558),(1315,1139544862318485724),(1316,122060287369351),(1317,8486502186283435180166),(1318,7261360160768925166130698052501575),(1319,123160135016604),(1320,10470252679),(1321,132503030849552),(1322,1612398074985767010),(1323,819750800968704143),(1324,121510599155912),(1325,8670969628123867521163),(1326,999917878626410643),(1327,9298244509318241714379),(1328,1121528813870244045),(1329,8670969628123868012742),(1331,203421664428114),(1332,34156139369260888915304480),(1333,1040450824826962066),(1334,2048207),(1335,1121523315976560787),(1336,127007485812883),(1338,9335178537559492624589),(1339,1139543212782157992),(1340,100067437764751),(1341,4612194984015327518779),(1342,111225898316026437949849648),(1343,1121528814205870288),(1344,134705007132872),(1345,9335178538108913000636),(1346,1117027412661928086),(1347,9335174021314206367904),(1348,247725469443760142),(1349,9335174027911947329752),(1350,2974031),(1352,579418204928159558188122193952),(1353,576493741612023834),(1354,8892375600151817486536),(1355,1121520016837714127),(1356,9187582063123053093072),(1357,626473226929692370600772370637),(1358,9298244509318174343337),(1359,1558296054108479517),(1360,116008611299462),(1361,116009685147786),(1362,118761148833927),(1363,6973711533054597242934),(1364,9224457533572421099693),(1365,69521204567146904996200595),(1366,1058448728716075162),(1367,113809520967815),(1368,123709890822301),(1369,8302034751047790559389),(1370,13429788193594314203180),(1371,8670969627573977735313),(1372,1126002723327918234),(1373,1040428282691068039),(1374,1085463728873414798),(1375,1058449279075868826),(1376,132503030833168),(1377,1085463729074946190),(1378,8191286724913870004363),(1379,8486322025257252274310),(1380,8633913992245169733770),(1381,1139540462862303419),(1382,9187564045425740357849),(1383,1085463728604979342),(1384,1044962122311000233),(1385,75566534713555746016280714),(1386,8670987641421523443850),(1387,8302034753246746378385),(1388,8117409665079062012051),(1390,7708187196958688130282974519984208),(1391,1040428282691272873),(1392,1126003273486385299),(1393,1139543210836074669),(1394,157232310493198),(1395,96218677100583),(1397,1634898480936575074),(1398,131951059410991),(1399,8486502194534000738504),(1400,12987052816778924777545),(1401,134702389682331),(1402,999917877820973194),(1403,9335169526511208620205),(1405,98416425255046),(1406,9224214310052397531275),(1408,8523413684433464967302),(1409,170428262178854),(1410,127008761307302),(1411,8523413689381267292294),(1412,9298240005718076661856),(1413,1062978720112394410),(1414,576487143736950822),(1415,124808462950539),(1416,23575750664013640577925126),(1417,1841985993033465862),(1419,127008760782983),(1420,132505111232681),(1421,1121528813870399654),(1422,1013431426220679325),(1423,8302034751048059052192),(1424,8634121188615428358312),(1425,139103993340111),(1426,1121528814205796553),(1427,1126029114627170474),(1428,113259361722383),(1429,111225898279992691517685777),(1430,576504186167099414),(1431,15033565217),(1432,13356005721448725102671),(1433,8265078190510791786529),(1434,12322934001327489499150),(1435,113257281757265),(1436,9335178537559492362413),(1437,13824811023),(1438,17531121683048928624328710),(1439,56826413423925238221193362),(1440,842269349062525062),(1441,1058449279075877039),(1442,9224218816400871252141),(1443,9334894774494990540970),(1444,9335169523759611076788),(1445,8302034751047320412305),(1446,15033663521),(1447,16644464807),(1448,1126002722723938472),(1449,11745444009),(1450,72543851211626049359200400),(1451,9224214306203972616334),(1452,7969714102104837218440),(1453,1085495068646342832),(1454,6863013050369096958087),(1455,1130531065322496166),(1456,1008908581582118970),(1457,1139543212648366256),(1458,1504261104783188038),(1459,56826413423925238221193367),(1460,1035927977034801206),(1461,788210208870621318),(1462,9335178504020361101482),(1463,1121528813467541680),(1464,8191327261707488919698),(1465,123709286916241),(1466,96768768532615),(1467,1121528814205984944),(1468,9224457533572756398253),(1469,12987016787981905813536),(1470,8633913992795529773222),(1471,65289410570967669760229521),(1472,9187491980133442781341),(1473,576519581544865806),(1475,8892344075504718643412),(1476,626472924550663517102916993240),(1477,1139547610761887925),(1478,1558304301116940314),(1479,1121528812594897041),(1480,69521425955103986492752072),(1481,16108036313),(1482,13355929156955920621615),(1483,8892398125847945208020),(1484,1139548160517439581),(1486,1013423729169260689),(1487,114363102478478),(1488,9335151509361906786461),(1490,1117024664621293736),(1491,1080981022584717456),(1492,1135035757279961163),(1493,8597218688323234185422),(1494,96768768655499),(1495,16443400338),(1497,941344690761965702),(1498,8892344075503443116185),(1499,1085491219280551951),(1500,74962256293718159898493070),(1501,8633859946850014077069),(1502,1288059731944095769),(1503,75564800543955386132258950),(1504,8855364996965891448886),(1505,1013431975909359776),(1506,927841582420713487),(1507,1711436585662947388),(1508,14832787611),(1509,1121528814205788361),(1511,16711803081),(1512,8892375602350840471697),(1513,1612347497450889254),(1514,128106460790951),(1515,9335178533706839466141),(1516,7600761199081552486428),(1517,8744810635517526139046),(1518,623996742093032377854448730280),(1519,96768767614991),(1520,114912791191690),(1521,13356577678601401155626),(1522,96768768565387),(1523,130304208887976),(1524,138554170392762),(1525,8265069165717538734161),(1526,9150639029324163661929),(1527,1013431975908999321),(1528,1630361895557521450),(1529,100954161428872561093558286),(1530,127008761045127),(1531,85772310077578),(1532,1058442681200779430),(1533,68727597400093),(1534,62871780364736984255660168),(1535,8486502194534202065096),(1536,842273747645841542),(1538,1040455223880687773),(1539,842273747646120104),(1540,138554908500148),(1541,13872528070710125273191),(1542,1666385743230418971),(1543,1841985993033531402),(1544,106390195001530327400448017),(1545,75564763632450092364177547),(1546,6899906541816393212058),(1547,1139544861982556347),(1548,1062978719843836074),(1549,9150666052579115155622),(1550,111225787599529898527817745),(1551,1126003273486483626),(1552,76171551088751611135533226),(1553,1126002722925281450),(1554,1139513522210095258),(1555,576504187979350030),(1556,70372703862798),(1557,576504186972405777),(1558,9224218816400804126867),(1559,1008919573410086987),(1560,544988887400448032),(1561,1135043459364593742),(1562,544988887132012576),(1563,1288131758478589974),(1564,12483526683),(1565,1878059874660245533),(1566,100615448510598),(1567,1396172513293557807),(1568,28455182449),(1569,1504245711217672239),(1570,1288061932712206361),(1571,84122774159498),(1572,136901345599627),(1573,134705208270977),(1574,1008919572671488015),(1575,824256600089084042),(1576,222654258888719),(1577,4787230567801684267853193982386351),(1578,747786514375139103323181146126),(1579,96768432914478),(1580,708157923277882337214542905358),(1581,76171551088751611135475757),(1582,66498483964537087903039633),(1583,16711606296),(1584,9663946777),(1585,9224430507023834407051),(1586,569514684466392652439331405958),(1587,213858702778378),(1588,932341891634380939),(1589,1837524727892598790),(1590,623997044324487282614945054891),(1591,563012083009773610),(1592,1085466478122492072),(1593,132503232192687),(1594,1013428677307007121),(1595,8597218666330316988586),(1596,1414228696466153519),(1597,1288072926284922897),(1598,8302034753247350784207),(1599,1558298802887548957),(1600,112443752373287389384572978),(1601,1585329197751664657),(1602,9187564039927511089312),(1603,1013431976714248337),(1604,576493741612130330),(1605,1693419988130340967),(1606,70372703862806),(1607,1878034033922203674),(1608,1288059732145324039),(1609,891425031574052344718489354278),(1610,1085489020795486384),(1611,71333523232276441975726225),(1612,9298280541963484332243),(1613,66496823744058005491163275),(1614,932356183070220359),(1615,9187491980683266064544),(1616,8486344547653704114310),(1618,9335174032310597722319),(1619,222655064268806),(1620,72846082666535204345479328),(1621,1139543212648169648),(1622,2029376059480614297610),(1623,70370489188366),(1624,1085495068646301872),(1625,9335065933273479315616),(1626,1126029113016328365),(1627,11585037196439035723823),(1628,4787193422950786419182440184782988),(1630,1504246261309030447),(1631,1139544861981777981),(1632,1135030259520807008),(1633,576519582752784426),(1634,1010267275345448851108805279782),(1635,1288072928097067040),(1636,190230343270459),(1638,9187491980684071370912),(1639,65591900352349801517555852),(1640,138544975380512),(1641,1135043453593067613),(1642,103916399558813),(1643,12987084357369814777888),(1644,8228094636420488208523),(1645,78623671582742),(1647,950361788238839958),(1648,12987084341975443939360),(1649,75264229273503114548084790),(1650,96768164479022),(1651,3288653839),(1652,9335174030110903435477),(1653,1121528813870252205),(1654,66497856824778177679360139),(1655,1121528813870096557),(1656,576504185160384529),(1657,927837189340135446),(1658,932341341542989959),(1659,9187527987483609186358),(1660,1121528812259319953),(1661,842269349196734606),(1662,16711360566),(1663,139100906021032),(1664,9187564045425672847533),(1665,4482848325663525781442146834940040),(1666,9224430497679931949226),(1667,62871780292669494613074056),(1668,100616858042521),(1669,12282331289),(1670,4722875442959758254112),(1671,9335178533709792370861),(1672,36558171682014199202284711022618157201),(1673,8228094636420958159018),(1674,12765561273608269152262),(1675,1134986277444886544),(1676,238046415110158),(1677,7637740269920173834383),(1680,7674566190327541407759),(1681,10200817681),(1682,9298244509318241558704),(1683,1135035756072149085),(1686,100615448576138),(1687,98967926169768),(1688,16912425077),(1689,1040455772025577647),(1690,9187564043226247192749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2498006,get4 s2498006 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2498006 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217663a885d0fd1 0x164c4a4829701c1 0x217440c873102fe 0x6dc11f823d0e3a) (w 0x1ec2e185630abe 0x283403085a90b56 0x22dc2a581651092 0x312c2fe85d481c3)) (q (w 0x1842b1823f02fe 0x38424f881919f2 0x22dc03d81651092 0x9ec10984028bfb) (w 0x17142de817f05ea 0x9bc2fe853f0a7a 0x38424f881919f2 0x2124506806100f6))) (q (q (w 0x2762070c8b702ca 0x18407082138a7a 0x206453f88b71032 0x9be07088b71092) (w 0x22dc030866901c1 0x205448f45fd84de 0x1ec13784a30bfa 0x212450680610b52)) (q (w 0x9be07088b702ca 0x71c21e81590429 0x1d1c38e8073024a 0x8f41c788190e62) (w 0x29643f48991045a 0x3844db826f192a 0x28342d585a9116e 0x1840b2807b1092)))) (q (q (q (w 0x3863388b8c80f7 0x1bc2137c07b0e81 0xf9c2478649073e 0x32041598b8d08b2) (w 0x8dc323817f04d6 0x14c438e86a3047a 0x2d945f881c5038e 0x198433886970d66)) (q (w 0x16c425c868d0d0e 0x152c40c859300c2 0x12ac137833b0f76 0xf7412c89808567) (w 0x72c0e2895c873f 0xae465f8b8c891f 0x1a7430086710bfb 0xe7c2478bf10d3e))) (q (q (w 0x15ba323c33b0b62 0x1a6434d82a907de 0x123c3fb8bf107b2 0x191c09481270bd2) (w 0x16c415982f905f6 0x9bc3dd854b00c2 0xfbc35a42b38956 0x1a64154844d1476)) (q (w 0x72c2fe43ef8a02 0x49c1cf41298252 0x11641f78452824f 0x17d4360864d07b2) (w 0x5c17c8129024e 0x1b2433884bb0972 0x1a7c34c869d0c02 0x167c27882b30a02))))) (q (q (q (q (w 0x14f42b1855f09a2 0x16c425589d906a2 0x20642c987bb00c2 0x1d143a3826f0676) (w 0x2a6c1b086548253 0x4a42d486a70a66 0x4a63dd881900c2 0x20642af859f0701)) (q (w 0x4a439882130f76 0x4a63dd881900c2 0x18409482131291 0x2ca2094c7bb1032) (w 0x189c3a3421380f6 0xace13780610b52 0xe0603081650ff1 0xe0439882b30bb5))) (q (q (w 0x4a4116839502ca 0x206421789d68567 0x1f021c0c1290f76 0x141a1cfc5d50b3e) (w 0xcec0e3837b151a 0x1cc40f187470956 0x82c13787bb00c2 0xb4408a87aa83c7)) (q (w 0x141c2b881bf049a 0x196c3d886970d66 0x12ac19d837b0cc6 0x15dc2cf8b630e8e) (w 0xe7c0f185ab0b9a 0xd9c5bb8745095e 0x184159838107a2 0x9bc3dd881900f6)))) (q (q (q (w 0x4a4193877b072a 0x78c1c0821283c7 0x84e50384b083c7 0x2ddc2768b8b18e1) (w 0xace3dd881900c2 0x8dc11d8b8b02fd 0xfbe3dd881900c2 0x6041bd86890975)) (q (w 0x21cc226c22500e6 0x113411344818902 0x2fc45758bac889b 0x120422681bf03d2) (w 0x10cc3a384ab0676 0x1584268859f148e 0xacc3a283ef073e 0xe041e883670426))) (q (q (w 0x1dec19381e30e3a 0x1eec1378129072a 0x1ec03081651032 0x12ec5ef837a8253) (w 0x1a6434e86c90cc2 0x78e19d84ab17e2 0x12ac0f181bf0899 0xf0444f41e38676)) (q (w 0x10b409442138252 0x71c04282148567 0x16ac398807b0e82 0x128c0ab85a90e8e) (w 0x158c116812902ca 0x11b210ac21300c2 0x10dc33a816f026e 0xdec1ec83130c92)))))) (q (q (q (q (q (w 0x25a4405865f08b2 0x1e43068611122a 0x122403085b11296 0xe060ab833b0252) (w 0xe7e0fb81f10571 0x1d1c03d83810e81 0xacc43e82f506a2 0x128c2b1823d0dda)) (q (w 0x1c74094821302ca 0x49403085a9042a 0x4a444f84730a7a 0x181403085ab0e62) (w 0x4a4159821300c2 0xace44f8128842b 0xacc1a8c47314e9 0x8560948061042a))) (q (q (w 0x29fa159c1291146 0x18410a82b30a7a 0x49439842138426 0x4a41098878842b) (w 0x84e46786b68253 0x1d1a159c747066a 0xaa42b784ab140e 0x1840b284550cda)) (q (w 0x250c3a343818232 0x53c306880b171a 0xe041eb841701ce 0x169c2bb85bf0b92) (w 0x1d14191811902ae 0x265438784af150e 0x11cc23b89c71392 0x59422d87e908de)))) (q (q (q (w 0x1eec094807b00c2 0x161415943819022 0x197c5b98b6506f2 0x53c43886110dda) (w 0x105c20980e705ee 0xe54408874900c2 0xe042508157093e 0x4643dd81650252)) (q (w 0x204409482128567 0x5fc5b985b48427 0x27a410985870b0a 0x128424f881100c2) (w 0x84e3dd81650252 0x2dcc376890510e1 0x4a41c0849f0e92 0xf4608c87bb02ca))) (q (q (w 0xe3422c83350425 0x2eb4004421380f6 0x1c844d9871d0336 0x5445de80e7010a) (w 0x84c33987b1029e 0xf7c051816d0e02 0xf5c1e88ba71466 0x18409b81190566)) (q (w 0x55c24f881100f6 0x59409483810942 0x24144a641378f76 0x239c0ab849f072a) (w 0x1c3c0b586ed00f6 0x4a41c084a1026e 0xbd2109c7bb02ca 0x16ac4e385d3125a))))) (q (q (q (q (w 0x84c09286770e62 0x127c09b870f11ce 0x1842d881650702 0x4de3dd812900f6) (w 0x32ca109cbab0b4d 0x9cc0bf42b38fba 0xf462c28b908703 0x12e422c82fb194d)) (q (w 0x160c36486710d7e 0x140435a86990d3a 0x9ac4f787310956 0x5fc3a283e307e6) (w 0x13bc27884e505ea 0x4dc03085b109a2 0x1d1c19d88190b26 0xd8449b862c8867))) (q (q (w 0x16a4289897306be 0x113640c807b00c2 0x2522236c8bf0abd 0x27443b14481917e) (w 0x1ec22d87e9093a 0x4dc40c82b302ae 0x12760b280610252 0x160e3a387c5148d)) (q (w 0xbdc32f837b0676 0x464572894d0c22 0x1e403082b302ae 0x59424f8395170e) (w 0x127440c81370252 0x5a4376870f00f2 0x4a409b82b302da 0x16d640c816500c2)))) (q (q (q (w 0x2f4438e80850939 0x1fa40b789950646 0x2064159846f08ee 0x5940308129026e) (w 0xbdc2c1449d8b6a 0x197c1bd837d0676 0x2e1c0ab87bd0c22 0xacc3fc8731072a)) (q (w 0x206424e8129093e 0x1e40b28061026e 0x127424f83cd0dda 0x59409481371032) (w 0x1bd451e8a46893b 0xf041e383cd00f2 0x13440f143c1893e 0x291c2d387450e8e))) (q (q (w 0xe544eb858519d2 0x8f424e812900c2 0xf5c2194583826e 0x2eac28e853f0a7a) (w 0x23cc2b285631956 0x4a403d806102ca 0x2bba219c49d026e 0xf2c4eb858319d2)) (q (w 0x1c74376823d0866 0x1840b2808500f2 0x127409b812900f6 0x169c2e4846c8867) (w 0x11b623787e909de 0x1bcc268855d03c5 0x22fc2c28ce90b4e 0xf345db871d00f2))))))) (q (q (q (q (q (q (w 0x11b424f83c1072a 0x4a403081650866 0x159a0f1c49d026e 0x237c3a143c19516) (w 0x24c450784b08867 0x54c409837e88db 0x1c843a380ed0676 0xa844ca870105ee)) (q (w 0x59450788cf0b0a 0x4a409b829b03c6 0x10ca2c1c061093a 0xacc2c1849d0542) (w 0x1840b2858302ae 0xaca2c1c1370252 0x4dc094806102ca 0x8fc2b045b582ae))) (q (q (w 0xa7c2fec17f0a7e 0x160c24e813700c2 0x18162da8433165e 0x14fc5d08585171d) (w 0x181427786410c4f 0x16d45978b4d0866 0x160c24e813700c2 0x1ef428e87e28b6b)) (q (w 0x1d1c39885d50676 0x312c43489ef05ca 0x189c3a2860582fe 0x4dc03084ef09ca) (w 0x16d42c181e3093a 0x183e094860e8c5b 0x4dc030862d0bfa 0x1c722fec583093a)))) (q (q (q (w 0x1cc411683ef0cba 0x281423f85ab0ac2 0x184307817f0a7e 0x17f42c1849d026e) (w 0x2e841e88baa87df 0x1ec03081650a7e 0xfbc27284ef0252 0x1d14302849d026e)) (q (w 0x4dc03083ef09ca 0x16d42c181e3093a 0x141c4d7848e87df 0x1a5c17d81270a02) (w 0x18344b489150956 0x1cc419d87bd024a 0x16c443489ef0e8e 0x16d40f1854b00c2))) (q (q (w 0x127409b84e50e8a 0xdec1ca8ae2824f 0xf5c1e880b90baa 0x11343a3833b1246) (w 0x49c0bf853f095e 0x134427784e50e8a 0x4a403d806102ca 0x160c0f1849d026e)) (q (w 0x49e08c870e8173 0x4a40b289051229 0x16d40f183ef024e 0xcec4f4874687a3) (w 0x169c2c283d1066a 0x2e424e812900c2 0x1cc412a8a888173 0xa5c4f787010e42))))) (q (q (q (q (w 0x18405c817f053e 0x16d42c181e3093a 0x127409485a68173 0xcd441d85c687a3) (w 0x16a429984570b9e 0x25a430687471016 0x13bc4c8812702a2 0x4dc094806107a2)) (q (w 0x116c2da81e3093a 0x16fc50641278172 0x2e605c8061024e 0x8fc0b781090cdd) (w 0x2e1c1e0845b08ee 0xbc427783c70fba 0x2e40f1812902ca 0xcec09b8061093a))) (q (q (w 0x25a40928a90824f 0x174c23f83cd05c2 0x1ec0b287e9093e 0x2e42da81e30252) (w 0x13ec09b80610a7e 0x2e242e6407b824e 0x4a40b2807b08b6 0x18429f849d0172)) (q (w 0x21544bc407b826e 0xa7463b871d106e 0x8040fd85a702de 0x16d42e082e719de) (w 0x18403d85ab093a 0x1ec409b83cd0942 0xdec32d86970cc6 0x59405c849f072a)))) (q (q (q (w 0x1ee0f1833b0252 0x59403d8b890ba9 0x14fc05c849d0252 0x49c3f48061026e) (w 0x2c9203dc0b900c2 0x49e23787e9117e 0x4dc05c853f093a 0x323c39443c180c2)) (q (w 0x2b9439c829d0c1a 0x1c5c2d582d30232 0x2e842e685d502de 0xbc42c283cd148e) (w 0xacc1e08b87093e 0x1840b2853f00f6 0x2e42da81e30252 0x175203dc137093a))) (q (q (w 0x78e5c385850f16 0x155c0bf85870b4d 0x49c0f1c49f03c6 0x17243eb82f4824f) (w 0x78c2378473024e 0x12742c180b900f6 0x5940308129026e 0x49433587bc80c3)) (q (w 0x2e6674848080f7 0x9ba093c9170ba9 0x33ac0bf406180c2 0x11b42c3874110b6) (w 0x2842094c93519d2 0x157c2d3853f0712 0x4dc2788a76826f 0x4dc278817e82cb)))))) (q (q (q (q (q (w 0x9be243890283c7 0x1efc39885ab059e 0x1d1c03b85d70fd6 0x184004871d0dda) (w 0x219411b823f045a 0x78c0fc8ae3095e 0x2972159c1650ac6 0xe2654185d9103a)) (q (w 0xe3c0398c550e61 0x175407b8417115a 0x13c427785a10546 0x175c3f58563045a) (w 0x1c7a151c5d900c2 0xf0662a87370fe2 0xacc1c482a30e39 0x12bc4328137046e))) (q (q (w 0x158c0f181f915c6 0xd845cf42a382ca 0x173c2e9858505ea 0x1fac1e080730546) (w 0x8b427780610bae 0x4dc15983890e3a 0x2b8c2578865046e 0x5942b181e303f2)) (q (w 0x4dc1598389168e 0x2b8c2b1823703f2 0x1e720b2c16503c6 0x78e5978653145a) (w 0x29b20b2c7a302c9 0xb5c62c42a38b56 0x184039808b02c2 0xb5c0f18c588567)))) (q (q (q (w 0x17fc159817102c2 0x2436e87b70d92 0x100c38e82f707be 0x170c522894f110a) (w 0x5f426880610bb6 0xbd42ac827904f6 0xa8c29984ef0a7a 0x161c14b84f10346)) (q (w 0x4dc0b2829f037a 0x1b543a14171890e 0x26440ac80610e62 0x1e8c0b885d508b6) (w 0x161c13c829f00e2 0xa8c09b84ef02ca 0x1843704071890e 0x1c60948070826f))) (q (q (w 0x2cbc03087930e85 0x1c41df83bb072a 0x1c740f9810482cb 0x8042d38b6118ee) (w 0x164c0bf82e103f6 0x285c22d8a470a96 0x49c1dd8279119e 0x1d0a082c45b194a)) (q (w 0xa6c0bf82e703e6 0x49c13c83bb020a 0x4a40b2845b194a 0x14cc4be407180e2) (w 0x144c1af8942820b 0x4a611b8b44824f 0x219455481fb0ba5 0x1c43a041658a7e))))) (q (q (q (q (w 0x6f6242874082e3 0xa1a0f1c5df0eb1 0xa1e12a81f380c2 0x244a151c0610f6d) (w 0x2140aa42b38bf2 0xe2617b84cc85af 0x158a1e0c4af15a9 0xb405643d1877e)) (q (w 0x2ac422040ad811a 0x17fc15143ef976a 0x58a220c14f0807 0xf1405741638676) (w 0xffc07243c580d6 0xffe21385a681cb 0x109e28f85df0da1 0x113610382031685))) (q (q (w 0x8611380210449 0x2d2a240c0d104c9 0x141e3f4849d888a 0xe8424d4557990e) (w 0x160e03086028937 0x346222cc56d08b1 0xcec282456d80e6 0xfba2c3c5d710de)) (q (w 0x29e41c843ef82d2 0xf9402086448b43 0x1e5454f893b016e 0x17fc0a8800d0ce2) (w 0xc6408b89590f6e 0x1d121f2c79311aa 0x71442745b5925e 0x54415c803f001a)))) (q (q (q (w 0x18dc3db85ff12b2 0x227c442403f9226 0xe441908a58838b 0x10d45ff42b9871e) (w 0xda190c483124e 0x6bc04e8019021e 0x129419984cd0722 0x121422184eb0606)) (q (w 0xde58b88208033 0x1d2a04ec0611225 0x107c3f3874d11a6 0x1c72087cc75088e) (w 0x14fc41841af846e 0x95448c430382f2 0x110e2ef87b68667 0x5c2275c23b15bd))) (q (q (w 0x16a41a645c18d4e 0xd240ef851a8b8f 0x17e60b38b7e8b93 0x1eca2fec8e7079d) (w 0x18160ee8227035a 0x183e2e888fb1a25 0x2440448adf0781 0xf0630281dd0472)) (q (w 0x3252316c12b027d 0x12ac50e46478ef6 0x1956412875a8ca7 0x2ac44ab816b1999) (w 0x4cc54b8a328cb7 0x198e1af8d048cbb 0x1462334c411099d 0x4b464d466d868e)))))))) (q (q (q (q (q (q (q (w 0x19ce0ab8b4d165e 0x19d63778beb0ebd 0x2960ab80a5165d 0x1a1e5828b0f1125) (w 0x2822235c06108d5 0x77460c468984ba 0x58e23081628d1b 0x1c72312cb290c49)) (q (w 0xe941be4699846a 0x6f41de84748d37 0x220a0dec37302d6 0x6445be469d8b56) (w 0xd7c1c8469f82fe 0x78c3aa435f8726 0x1d1c329874483c7 0x5f45a3465380c2))) (q (q (w 0x13c627885648d4f 0x1ad61b989d900e1 0x56e387815b0dd9 0x6235bc2f313cd) (w 0x146504019876a 0x1b462f38c108d7f 0x126a36ac5e119ad 0x17940f0449b8bce)) (q (w 0x2fe21f80be83c3 0x43a21fc5ab1289 0x1134346410f82da 0x17962d48972889b) (w 0x2aaa141c0610505 0x120c5e146e181a2 0x78e0f185ba8f17 0xf0a2ddc5df12c5)))) (q (q (q (w 0xbc401a43c38906 0x177e0b38d10806b 0x3ca2fec2f10bf9 0x280c4bd40f382ce) (w 0x158426185168f2b 0x14dc56180551616 0x1e7611b81d5044a 0x782113c1dd044d)) (q (w 0x16a40b241e18b26 0x178e2f18a3e82cb 0x1b823d5c0611371 0x177446446e18192) (w 0x179e2f38d0c8bbb 0x41201ac3cb0069 0x16ac30741058b52 0x17f617985fc8c1f))) (q (q (w 0x1e523ddc06119e5 0x2b0c38e47958b26 0x6460c8871c8f7f 0x1f1608a87c7042d) (w 0xdcc617812510f5 0x2f8428c47c78de2 0x7543ce82370ac6 0xcdc2af45378a6e)) (q (w 0x2c9c29a81270ac6 0xcde0348146824f 0x4d4098804b0291 0x67c0d68a9c8097) (w 0x2b440db8ade8263 0x6b667d871c833f 0x4d20dbca230b99 0x1f1c39a479d80a2))))) (q (q (q (q (w 0xd3a3e3c74f0eba 0x1c04c434f80aa 0x2c242c347d7800a 0x1ae635c874f0eba) (w 0x2d323eec4610b75 0x16623f1c157028a 0x205c3af87610efe 0x49e09385e48ebf)) (q (w 0x2d620c9c2390325 0x30ac398477f8f12 0x1f9e03087410dda 0x51a3f5c0f701a5) (w 0x50a408c0490f3a 0x346c115404b8096 0x144c5f3851a9027 0x2a40b3801c902b))) (q (q (w 0x2a0424f48178156 0x1adc4848acd0032 0x6627284850776 0x116c2308a470e99) (w 0xfe43bd8a948d6f 0x206659b874887f3 0x109a278c23b09e1 0xf2432d44278af2)) (q (w 0x127452c43c988ea 0x12145ce8c75190e 0x127606a862c88eb 0x289a2ddc5770b75) (w 0x17f232dc08d005a 0x227c1de8b73079a 0x17522fec9570f16 0x170c47c481d9532)))) (q (q (q (w 0xfe44f148258abe 0xebc3f3483189ca 0x128456580a302ae 0x80c2e985d9093e) (w 0x28f45d243af8402 0x2112194c1790652 0x17541d78329017e 0x80c2e985d9093e)) (q (w 0x4cc3f348378402 0x28c0ab8acb106e 0x174c2ec849f0942 0xbd241bc2010406) (w 0x302c3a5483b938e 0x180c36287490e8a 0x29f43a5484980c2 0x215603087490e8a))) (q (q (w 0x1f3c41d80bf1091 0xebc1948837048e 0x16a425885d50aee 0x176424f84a10146) (w 0x91e10082030ba6 0x60454280e70c49 0x2fc38e89230996 0x8dc1e383bb07ea)) (q (w 0x8b41238b870aba 0x16a425885d502fa 0x127c25080a302ae 0x80410185d30bb2) (w 0x2fe405809c8147 0x286a123c33b08a6 0x28c23787e90646 0x1c3c61d87408653)))))) (q (q (q (q (q (w 0x14521d7c0611226 0xebc3a34625895e 0xc0423b845b0c4a 0x120c4ca87e9060a) (w 0x80c19485a70b7e 0x28e051846f03f2 0x44a182c9531719 0xa64390432984f6)) (q (w 0x1cc0428c56875f 0xc40d980ae88df 0x175c43785008b7f 0x189603087470676) (w 0x12e241bc5ab0ff5 0x2bb460e483b949a 0x1ff2424c7490dda 0x21cc68447fd84fa))) (q (q (w 0x118c03083e490bb 0x1e5c2318bd887cb 0xd6c280487191aa 0xd9c479487986a6) (w 0x81c0bf487b96ee 0x12ac39b487d84f2 0x2da439448838e72 0x22de010801a913f)) (q (w 0x185a3dac1c70f69 0x1a4c27148c980c2 0x1a4e31081ce89c7 0x16a429989890bc9) (w 0xef41dd8aec9197 0x1bb41f78d2291d7 0x23ee1a48ac491e3 0x2952082c1050f99)))) (q (q (q (w 0x23c40ad47cd89a2 0xa4c0dd8c06920b 0x177623085dc9213 0x17aa48ac00516b9) (w 0x230445045eb803e 0x22860028aa501fe 0x1d0c37688cd0e91 0xc04989de919b)) (q (w 0x74411b8224922f 0xf0c252491f8332 0x10dc241815b02ae 0x3ec1e1cb4d02b2) (w 0x120c5f7492982b2 0x5640878b4c9263 0x1bf402e410f82b6 0x22c481834500c6))) (q (q (w 0x18e241855680bb 0x14521a2cc1b0995 0x23d425045498a92 0x15742d045578946) (w 0x16861848a2b160a 0x2c1c52b8025155d 0xd7c17a48f5960a 0x24de21a84a49207)) (q (w 0x240a4a2c9ed1245 0x10341ff49038612 0x87c1c4837c92a7 0x1964595438980e6) (w 0x7ec6778c768cb3 0xc2411086d892bb 0xc143a74963960a 0x46c38c43058eba))))) (q (q (q (q (w 0x17f60b585fc8e33 0x7742a48c211685 0xe6c32645498b5a 0x108c46a879708ba) (w 0x25a63db87d919c2 0x25624b9cca90945 0x1edc338811f0342 0x1ede10d88408343)) (q (w 0x2566012801f0f65 0x1fca4bcc5ad13e1 0x16c36c497b84e6 0x2c4c211497d8726) (w 0x26062728c6c8847 0x15941148bd50721 0x26361008c229313 0x2d424d4c55918ed))) (q (q (w 0x66c11284eb046e 0x8944c682ca9367 0x13443d4498d8336 0x8c1d284cd06f6) (w 0x8d430d83350dda 0x6cc6038201196a 0x8b43d9807300c2 0x98c4098741044a)) (q (w 0x16b44d987490336 0x7742d6898d03ba 0x1ea6028886284c7 0x156440f84110bb5) (w 0x1fcc28c8cb50496 0x2245a9819b044a 0x5d2208c82100aa 0x9ec09f8811180a)))) (q (q (q (w 0x124044829504f2 0xe2626883888a33 0x8dc3a483a51656 0x259c387851902fe) (w 0x202c3fa86ad0cbe 0x55430686110c6e 0x17642d4874d024a 0x2243a086ed0822)) (q (w 0x1cc403080090126 0x1cc5a980e704c6 0x1ea40cd8225045a 0x1fcc07e87f31042) (w 0x10440ef8c4e8823 0x2132208c9650336 0xe242aa451980c2 0x180c2eb86ab0cbe))) (q (q (w 0x10421c4c22d074a 0xe243a043818702 0x1bb413480d111fe 0x8dc11a82670e92) (w 0x184410838102fa 0x99e13181b30822 0x34bc12f8d2d13a9 0x66c0d9826703be)) (q (w 0x303212fc41104c6 0x244c48c8c270d66 0x1d04254881f05ee 0x5fc47f89330376) (w 0x6fc0ea807319be 0x894114826904e6 0x1cc4208824d04be 0x1c740cd806104c6))))))) (q (q (q (q (q (q (w 0x1d0419d837e84bf 0x34cc17b825f0e8e 0x175c32f8b050e3a 0x12c4039819b00c2) (w 0x31ea131c71d04be 0x1ec4380815f82be 0x2c143a0861701f6 0xa5c27c823d0dda)) (q (w 0x34bc00389d501ce 0x24cc13182291592 0x97c258819b00c2 0x65c5ba42638e3a) (w 0xb0c6038909177e 0x98c0e882c5057a 0x97c25887cf0336 0x76c62742638e3a))) (q (q (w 0x2407a88a684cf 0x1ec40af40f583d2 0x2c1438087410c2e 0x34bc11e82950dda) (w 0x1841a280f5175a 0x9c499826701ce 0x12c469982630fe6 0x3d638e819b04be)) (q (w 0xa5c6978bad189d 0x12c413189330336 0x3d607a871d04be 0x3ec49488f102c1) (w 0x24c3a0866919e2 0x1bb4073882100c2 0x12c40cf84f9047a 0x66c07a822504be)))) (q (q (q (w 0x12c401b8c3d0e3a 0x57e38e80f504be 0x1bb4131c6590d35 0x2404980890e82) (w 0x57c2c987d101fa 0x134425980610502 0xdc69982f70f9e 0x2084039825f0962)) (q (w 0x66c07a8225045a 0x2c143a040378e3a 0x8d43a486ed04c6 0x1fcc139817f18e6) (w 0x67c039822d006e 0xbdc07a8821044a 0x12c43e78d3309a2 0x97c38e819b00c2))) (q (q (w 0x3d667782e8806f 0x192412983db0ae9 0x17dc35086a30bd2 0x7d40d5854d0a62) (w 0x2c3418b80410022 0x185c3148bd30432 0x244c35985d70f32 0x57e2558cc306ae)) (q (w 0x2d920fac9a31329 0x11dc25042538fb6 0x98e2558b3084bf 0x99e03c896f18f5) (w 0x9a658186310569 0xad61bc849108ad 0xaf622e845f0fed 0x123421084dd15b9))))) (q (q (q (q (w 0x15e446985990926 0x180c36786c50cf2 0x1e439142c38bc2 0x6fc4f843818dd2) (w 0xf6e07687008713 0xe3a208c483126d 0xedc4fd448d8776 0x336a1dbc4f70646)) (q (w 0x2e0c3b7449180c2 0x16cc4fa449380c2 0x175c437850111b2 0x94a254c0610676) (w 0x187c17d86490636 0xcec66181cd167a 0x73603086dd0d92 0x161c1ca83a512c1))) (q (q (w 0xc6e030876f0926 0x21b2046c08d16d5 0xdb456c449387be 0x4ac16d80db027e) (w 0xdb60ab815b02fa 0x1d343a384270e91 0x235c367856a89bb 0x14c603086030d02)) (q (w 0x1d3416a811708ca 0x2d340ac815b00c6 0x18448342d58e1e 0x8d411c817e8a9b) (w 0xb5616a87308473 0x1eb22aac0611659 0x319438e456b80c2 0x7660ec89788bc3)))) (q (q (q (w 0x1d222fbcbed0ed9 0x8dc5fc45b58b6a 0x95410889208c07 0x2c82306c0610666) (w 0x18424b46118b52 0x1676030859c892f 0x16622cbc0610b2d 0x1842a9459980c2)) (q (w 0x153e030854e8aa7 0x12622dbc0610b6d 0x18424a449980c2 0x185e03088d4892b) (w 0x1b7230fc0610f21 0x1842eb464980c2 0x196603089188baf 0x1e5a334c06112cd))) (q (q (w 0x1845c146a180c2 0x1ab6030879a8d47 0x1e4a36ec06113e9 0x1843c6479180c2) (w 0x1b6e03086da8f1b 0x309a340c0610d01 0x184586479380c2 0x1e6e03087f08f2f)) (q (w 0x2a4a0b9c06102e5 0x18464447a980c2 0x1f460308c288f5b 0xf23edc06111d9) (w 0x184646403d80c2 0x1fbe03087ee8fe3 0x3382408c06111ad 0x184199481380c2)))))) (q (q (q (q (q (w 0xfe030803e8667 0x330a309c0610c25 0x1842c3481f80c2 0x20860308cae8b0f) (w 0x58a159c0610565 0x184438416380c2 0x4ee030813a909b 0xc12311c0610c45)) (q (w 0x1843dc430580c2 0x218e03089688f73 0x57a0d0c0610341 0x184129415f80c2) (w 0x94e3bc8a0080c3 0x1d1a3bcc4830941 0x1d120e0c7310382 0x38415143398672))) (q (q (w 0x15e42cc40e188ca 0x105c1ef88ae88cb 0x21c602b8cec90db 0x7a42d582750599) (w 0x14f42c5427582fa 0x1c8a2c5c5d30ba2 0x12ac28145d18b0e 0x1d443a985038bae)) (q (w 0x6fc28e8586914f 0x14740df850b114e 0x235e5c8892291ab 0x235a30fc41f0c3d) (w 0x23543a348d78bb2 0xa5c4d848d58a16 0x24cc1148be70ab2 0x14c258819b0f9e)))) (q (q (q (w 0x236628581ff03ca 0x51a476c1250665 0x142c3a348f181b6 0x2c6c10d8980920f) (w 0x1ede3db84ca9213 0x1cca489c50b0b5d 0x156426547338b0e 0x1ee4391491997b6)) (q (w 0x14743dcc7330b0e 0x604490c907037e 0x79425889190336 0x246646a850b03fe) (w 0xf0c33a884d0f8d 0xec20688710152 0x169c122827b083e 0x14c02680030992))) (q (q (w 0x13b45f385bd0b8a 0x79410d88d50962 0x244c2e1892703fe 0x142c48c854506ce) (w 0x33dc53487248b7b 0x10f408046758e46 0x16f45ea8995083a 0xbcc1f080030bb2)) (q (w 0x66c00389190a8a 0x142c0ff81e511aa 0x19d447687328b7b 0x107c14f8b708ceb) (w 0x249c2ec87e30cea 0x2f9c2de84cb11b2 0x12c40df851d09da 0x15c48388d50966))))) (q (q (q (q (w 0x17140ff81e5009a 0xbcc1f083670b86 0x244c28589190a8a 0x66c3dc45bd800e) (w 0x24642de8bb90302 0x235425881bf0a3a 0x7fc0f28053120e 0x1f3c49045bd8a16)) (q (w 0x235425884cb0302 0x134428581ff03ca 0x205c59445bd8b7a 0x176421b849e8b87) (w 0x107c3f186168b8b 0x39c3f187ba8ceb 0x30bc33a84170e47 0xa9a33ac5d91072))) (q (q (w 0x17161f086750b8a 0x14643ab831b0df1 0x1f6c617849f083e 0x37440b85c302ae) (w 0x17642e28145028e 0x141415187d90b56 0x2f9c38e85d710de 0x132c26884e90ab2)) (q (w 0x14744b581311602 0x241c46a84b1037e 0x13402b80070006 0x23a40ed82c100a6) (w 0x150c2a3836705e6 0x7fc28585bd0b56 0x2d7c0c087968263 0x1c74054822d0ab2)))) (q (q (q (w 0x14c02681bf02de 0x127c01d89c103b6 0x243c47485d906ce 0x150c46a84b10262) (w 0x16ac2a382f30006 0xa5428581ff0b7a 0x12c4098890f17ce 0x16f42d5854311aa)) (q (w 0x2f9a01dc1ff0a16 0x12c4098890f052a 0x16f42d5854311aa 0x28da18dc1ff0a16) (w 0xec18d85d90e46 0x23a4160804d00ae 0xa5c00382f307c2 0x151c098890f17ce))) (q (q (w 0x76c0ff85ab0a86 0x142c25888d50b7a 0xec13d81468077 0x150c098890f17ce) (w 0x16f42d582c111d2 0x12c40ff8057009a 0x2ea201dc8d50a16 0x16ac2cc869d0af2)) (q (w 0x1342c38756809b 0x175c3c3886f0a0a 0x241c0df851d0c92 0x79c3db84d11212) (w 0x16ac2a188d50962 0x7fc285803b03d2 0x1362e887288077 0x1c5a02bcae50e29))))))))) (q (q (q (q (q (q (q (q (w 0x15c25c84ab0c26 0x23242eb87b10f32 0x13c45f388f106da 0x1cc17b836f11d2) (w 0xb0416380090122 0x87442084d11236 0x1bf40f481e7071e 0xbcc1b182770762)) (q (w 0xec0ff85470bb2 0x6ec1db40578a16 0xe3c10e884100ae 0xec437e81e706c6) (w 0x142c01d85d90a8e 0x79c258896303fe 0x17642a383b10dfa 0x15e01d81ff0a16))) (q (q (w 0xec28680531125 0x7fc02b85ab03d2 0x2eb40c087ab0a16 0x1bf41c9864f05ee) (w 0x7a40f2850d00a6 0x142c2ec80570b56 0x7a2029c03b03fe 0x150c1b385ab0dfa)) (q (w 0x7fc01d80530a8a 0xaca01dc5d90a16 0x18041288cb704e2 0x4d40a240539192) (w 0x134c5e940578182 0x4c63bd85d48183 0x6ee39082550ca5 0x1d143a3852b0e41)))) (q (q (q (w 0x79e12a813a83cb 0x345213bc08302a9 0xa8c33887d915e2 0x43608680a68637) (w 0x175a174c20105d1 0x2014133436d8cbe 0x16cc3c844e98c16 0xe8c56085668a0b)) (q (w 0x142e2778791072a 0x210a1e5c3cb1441 0x343a28cc1790502 0x20942ea45438b56) (w 0xb9c19683271672 0x5f4435853f1742 0x5f41708b48864f 0x32144048a86865b))) (q (q (w 0x13bc1e5454582ae 0x2d34597853f0c4e 0x120c2a243cb8a32 0x2e1a1e5c5190796) (w 0x17542c288bf103a 0xb9c29f848308ee 0x1d743da875a8a8b 0x232435086290e6a)) (q (w 0x8b411b871d0c22 0x167c40e86af072a 0xf2c0bc8281083e 0x14fc2a185d50b0a) (w 0x17644e388d68a87 0x8dc4e9454786e6 0x235a2acc17916ee 0xdcc2ac8547164a))))) (q (q (q (q (w 0x1614258854302e2 0xa042ea847f140a 0x11fe2a282e70a7e 0x5c429f850b0e85) (w 0x116c2a283cb1322 0x11fc23d89d908fe 0x2ce42d4832688ff 0x265a193c47f05ce)) (q (w 0x16a425889911346 0x14fc23f82e71672 0x1cc407387f08a17 0x176419683cb082e) (w 0x163c1fa83271672 0x142c2ea847f02fa 0x1d12193c53f05ce 0x18a43a387310f6a))) (q (q (w 0xc0c38e822d1192 0x2ce42d4832715ee 0x11fc173853f065a 0xc9e03b879a8607) (w 0x1d1a23fc1d318d1 0x14b4419450b8b52 0x150e2eb833310de 0x150c0b8859f0261)) (q (w 0x5e4010895d037e 0x12c428c85590606 0x158c28582810b52 0x14aa098c53f0ac2) (w 0x79c32488330d92 0x158426881310e3a 0x12c428c85590606 0x142c140853f0b52)))) (q (q (q (w 0x20cc0c587968263 0x8dc38e81e7038e 0x15641818131045a 0x14fc2d484b10a32) (w 0x16ac398850b0502 0x5e40e880208263 0x17941b985c083cf 0x2f2c1fc416582ca)) (q (w 0xe245f8450b8b3e 0x1dec2af43898e8e 0x794268838902e2 0x2b2c25581290e3a) (w 0x594398874705c2 0x4c429f817d0502 0x21bc32486c9095e 0xcb439841298bae))) (q (q (w 0x142c3a843898a7e 0x305c22d88f702e2 0x1d9438a82e11596 0xe240b281290e6e) (w 0xc0c29f809d1016 0x15dc0dd4129895e 0x6fc16988650b9e 0xa0408d83330f5a)) (q (w 0x4a425781310a7e 0x156208dc3030e1e 0x173c59c8577133a 0x1fa43a141298a7e) (w 0x16620b2c45b0f22 0x1c640b281b70aee 0x15844d2839509a2 0x33bc1008ae31002)))))) (q (q (q (q (q (w 0xa0412a812905a6 0x4c418183cb0a7e 0x1e1c46486010236 0x293a094c6490552) (w 0x12c408285d3078e 0x1564272894919de 0x4a439841058a7e 0xa0408d8105065a)) (q (w 0x41609883030a7e 0x1dfa08dc7d10e3d 0x55c59789910066 0x2ba094c47b0866) (w 0x2d32098c23f00d2 0x311c08941298252 0x1e720b2c13d00be 0xca409f80f913d6))) (q (q (w 0x9040bf82e501ba 0x4c40b28b3301e6 0x275c0ab84330066 0x11ec09482f5165e) (w 0x22079cb4d08f2 0x10ec0794129803e 0x11ec23c843305ea 0x11dc21940f3969a)) (q (w 0x56c241850702b2 0x13343a24131969a 0x1344129869b096e 0xa8c2b586290cc2) (w 0x1c742a58aed1192 0x1a6a0b2c6ed074a 0x6842f4417185ee 0x2ac02f80088403)))) (q (q (q (w 0x94e11e80ad815a 0x9a2181c5a310d5 0x11ac01b426984aa 0x24d413e817e865b) (w 0xffa1c4c23b046e 0x334c3b043c788da 0x1d345fd870e8797 0x11b626e874a88d7)) (q (w 0x27223cc8950e99 0x12de444847b8fea 0x1eb2266c33b1885 0x3fc48a44dd824a) (w 0x132c0c08b028a0f 0x8ce11983268997 0x2cba193c2f70999 0x1f7c24c44cd9472))) (q (q (w 0x28e424383928a17 0x14662048aa50196 0x121c0ab8b1f165d 0x146420480e7026e) (w 0x39c09b454380e6 0x56a2a3c0730a8b 0x1242a381570282 0xfcc1fb851900a2)) (q (w 0x2a9406580090a86 0x1dc09b45198812 0x121c28c83928a87 0x151e092866a8a33) (w 0x1bb22acc6eb12b6 0x318438045438a86 0x39c07d85430abf 0x151e2a387808a87))))) (q (q (q (q (w 0x2402d82910455 0x1c740658409154a 0x32c4bb85190a86 0x146628c8409154a) (w 0x150e2048aa51541 0x1d0a2b0c4a50865 0x1a1c1fa88b50506 0xef43d783bf0772)) (q (w 0x102455284870722 0x150c28c808b0522 0x13c02c81408a33 0x150e2a38734809f) (w 0x326a28cc40f0a31 0x11e4398456782ce 0x1bc468b849888f3 0xe5419a850a8b0b))) (q (q (w 0x7c01385eb0726 0x30e43c6402788c2 0x5d410288390a86 0xf5c0738959026a) (w 0xcd4080800302c2 0x4d60658baf148e 0x1dc03d80270e7d 0xcd407385430ab2)) (q (w 0x584207801f0726 0x121c06585190202 0x4d438e899f07ae 0xe4c1ca83d5148e) (w 0x1464080801f0f46 0xfdc17980cb175e 0x1024207899507e6 0x1adc24c407b890e)))) (q (q (q (w 0xe5430586790e86 0x82c03b881b02a6 0x586243899e826b 0x81641c8c3908a9) (w 0xe5433c81350b09 0x82c4ad881b0c16 0x23ec0044135975e 0x121c0b081350e3a)) (q (w 0xf542488390826b 0x121c4ca813502c3 0x4d45238160826b 0x39c03d80f9165e) (w 0x26541f980cb175e 0x1ee2438409081e 0x185209ac0cb188d 0x150c0738441004e))) (q (q (w 0xe4c19a899f01ce 0x4d4080840f003e 0xf5c24380cb0a32 0x2c1428485cc804f) (w 0x23f20b0c5a91466 0x39c35085470ff2 0x7c2438393066a 0x12443fc85428923)) (q (w 0xe4c19a802702c2 0x23c00f8395077e 0xf5c07381350202 0xfcc0658baf0a32) (w 0x121c204840f132a 0x10ca00fcaa300f6 0x1ec4bf801f026a 0x31a200fc40f090e))))))) (q (q (q (q (q (q (w 0x2c1c2d0809312fa 0x2b1a013c4b1090e 0x9c0d2809312fa 0x1102013c48715ea) (w 0x2c1c0d2407b9872 0x1e84624817e811f 0x23c48b8195065e 0x2d3403d408f804a)) (q (w 0xe4c02c8567011e 0x253c01383d50116 0x39c57a80250202 0x7c25880cb0a32) (w 0x26541f983f705e6 0x962438409081e 0x9e049897d0455 0x1ee4ad8567186d))) (q (q (w 0x50402780490725 0x11543068b608093 0x1c840248c3902aa 0xe4a027c07b02ae) (w 0x19c4027805100b2 0x9c38e82a30bfe 0xf5c07380030202 0x26541f983f70196)) (q (w 0x942438409081e 0x2472012c519003e 0x941a68009090e 0x103c4ca82f30196) (w 0x9600f84870812 0x39c09b80730725 0x103c4ca82f3069a 0x7e00f84870812)))) (q (q (q (w 0x7c00480f90865 0xcd41c9401f8196 0x19c441c8452804f 0x16ac4da404f8546) (w 0x45419a805b009e 0x4dc03983930882 0x13c0848048809f 0x4043398441022a)) (q (w 0xfcc012801f0006 0xf5c073899507ee 0x102424385190196 0x32c094401f881e) (w 0x103c24386d9004b 0x121c459849e8093 0x13e065801f0812 0x8ac028c5110bb5))) (q (q (w 0x1662438393090e 0x16e582850f14d9 0xeec1ca88eb10a9 0x16c49285830d56) (w 0xeec1fa80590e3a 0xe4c1af83b50266 0x2a8c02480250722 0x9600f840f090e)) (q (w 0x4cc1f981090ef1 0x40400f8409009e 0x32c28c80250006 0x96241801a803f) (w 0x12603384df0289 0x322a027c0e71041 0x8d464b40598af2 0x158c1b1878880b7))))) (q (q (q (q (w 0x273a033ca410fca 0x276400fc947003e 0x1e642eb407b94c2 0x32e21a801e811f) (w 0x4a600f877b0fc9 0x1e9a09ac9bb0679 0x1214184801f085a 0x1fc091815082c3)) (q (w 0x3a60748c0e832b 0x53c09b811f1335 0x696431819501d2 0x1ec43a187010866) (w 0xb6c488432f9192 0xd7e2d684b0867b 0xd8e27d8249103d 0xe4e25c89390ae9))) (q (q (w 0xed63d986050345 0x18145ab8ab902fd 0xf7c06c43d583ba 0x11f41f9889881b3) (w 0x1d1c2bc87dc8813 0x1e92207c74b0e9a 0x16b409a442d81ce 0x12e418a8596826b)) (q (w 0x232c434449189b2 0x137e2d5863889b3 0xe6c0ca8c670579 0xa8c35086170bfe) (w 0x2b5442f8afc8a13 0xc54030450b8bb2 0x122e24582bd0a1f 0xdfc2f6839b130d)))) (q (q (q (w 0x4dc33080f106f6 0x48c08f85118546 0x49e26c81268a33 0x13660bf8c0716d9) (w 0x150e00f843d0f41 0x2d621b6c36d1979 0x6e621b81690372 0x1f5a0ecc2df03b1)) (q (w 0x2ba1e0c6050782 0x1db2057c395045a 0x111455845478956 0x2c7425044458aae) (w 0x5a60b48445094a 0xe4177832b0f15 0x2b5a01ccb590372 0x120c2fe4445890a))) (q (q (w 0x1e2c23984a28aaf 0x120c47044738906 0xc0e13e83028947 0x25b21eac5ad07a9) (w 0x16a43e945598b56 0x12162428c7c8b3f 0x32122d0c4870b41 0x16ac26c447188e2)) (q (w 0x7660be81d889b3 0x49a2d1c3bb0cb9 0x5741f241278b52 0xf96535801e82bb) (w 0x1cc438784030c95 0x16ce4828b2e8807 0x1cc42dec7ad0e41 0x56c23a81588b87)))))) (q (q (q (q (q (w 0x208a23ac157169a 0x2aba2e2c5e3135a 0x7c459e45cd812a 0x174619d8bf10a02) (w 0x267a047c08f17a5 0x17ae07f89150906 0xeb207fc0ff155d 0x17a4332807500fe)) (q (w 0x117422f82bd05da 0x11764548746875b 0xdf222fc23d0e91 0x197c31788590296) (w 0xcb462086490e42 0x106417b830f105e 0x1cc407b843107be 0xdcc46f82f10912))) (q (q (w 0x52e002874d0742 0xfcc0bf82610fd5 0x4ac316814300d2 0x37c0ab8489165e) (w 0xb4c0a5818911be 0xccc31882848bdb 0x8f4390862f04aa 0x20bc012832d0c92)) (q (w 0x10c41ef8419061e 0x142448b2f01ee 0x237c178812506e6 0x237c0ab80ac804b) (w 0x1224597808d0312 0x62628f8586815b 0x299a0afc15f0a05 0x313c390448988a2)))) (q (q (q (w 0x21ec4ec89348bfb 0x142c26187fe8c17 0x18362ec8c628987 0x1912308c27d0c15) (w 0xd4c02083d9084a 0x24ec63f84970932 0x17fc33887d902a2 0x604142435388c6)) (q (w 0xb944c8858a850b 0xa8c2ff81a488c7 0xdec1aa8790834b 0xd561518661072e) (w 0x31aa0d2c1a50b35 0xcb2074c0eb01d2 0xbec1bf40eb8906 0x69462f432d8106))) (q (q (w 0x162e11a87e686ff 0x1594237860d17e5 0x5fc00481d30b16 0x185617b82a30cc2) (w 0x217438d80730ec5 0x186c004882705c2 0x176430a8d0b089a 0x6043d54615852a)) (q (w 0x2fca313c2f713f2 0x189c2c5856508de 0x189e17b82a30cc2 0x1e405486ef0b09) (w 0x1f2c2b28bf300e6 0x205431381f903fa 0x1854003817f0696 0xbc418f83250b1e))))) (q (q (q (q (w 0x176433e830f05de 0x160c33c84af0036 0xbdc14a82a30cc2 0x66401182ea8153) (w 0xa5400d80a9122a 0x113412485748047 0x259448a817f049a 0x12bc14c80fb0036)) (q (w 0x2a632482a90906 0xb8466a846b0e95 0x1764685861b05a6 0x15bc2bd81cc85d7) (w 0x1cdc44187390e7a 0xa8c2ff8195024a 0x2cc0e6c6490552 0x17fc09b835502a2))) (q (q (w 0x345c22a43258546 0x204c10281cd09fa 0x2405880cf018a 0x7f40e9858d0b9e) (w 0x1e4237885d17ce 0x82c2ec832500e6 0xa8c33885830cf2 0x5fc2c581eb07ae)) (q (w 0x183456940c58036 0x162c062881503aa 0xf5c05482eb02fe 0x12bc14a80230832) (w 0xdfc2cd84870bb2 0xa6407d84830036 0x8d4667402381d6 0x20e468b816700d2)))) (q (q (q (w 0x116c00d85d9036e 0xe8c14a886b02fe 0x107c3508617072a 0x166c24182990046) (w 0x8e0d2870106fe 0x4418a85e90579 0x47c227837906f6 0x1e442cd80a9832a)) (q (w 0xa8c33085ff0d42 0x15ac22f86ec818b 0x12f40c08ce70452 0xde42258a3b095a) (w 0x122c2348315063a 0x1a1436086bd057a 0x1cc03f85f50bd2 0x5444a580f101de))) (q (q (w 0x1c0400d80c50882 0x19e4241859b034a 0xa8c33085ff0b06 0xfac32482a90d92) (w 0x132062c6a10f22 0x174c0df81dd0a3a 0x116c2ec8aa70c1e 0x1a0443382b281d7)) (q (w 0x1c7c00080b507ba 0x11040a8808301d6 0x1af40ca80a90e5e 0x1c0400d85d9018a) (w 0x121c2cd81a50046 0x19842ff86a10906 0x63c8845b0546 0x1cac2b2829f19c5)))))))) (q (q (q (q (q (q (w 0x139c231817e818b 0x6fc38589a909d6 0x32ac394804d0c56 0xa8c33885dd0e5e) (w 0x15942ec80c50e5a 0x6c11e85630a3a 0x120c24381a50e02 0x1cac1ca83a30dd2)) (q (w 0x8c2cd80010742 0x27c4237811a809b 0x1340be81ff040e 0x1cac374823d0ac6) (w 0x8c380801b0bb2 0xe841ca8483034a 0x1362cd80010746 0x2f5c2ee85371751))) (q (q (w 0x226c39e873b0a32 0x11bc25987d102a2 0x81c10189f1116e 0x17640be817903fe) (w 0x147415185ff0036 0xe5411d8b18818b 0x31400d874902fe 0x293c13a40eb8742)) (q (w 0xb740b383e1019e 0x26fc5ee83290832 0x121c25788290a16 0x20d4178817b0042) (w 0x46e241801b047a 0xf5c52787fd0409 0x1764194841902ce 0x17ec4df41b78906)))) (q (q (q (w 0xcc408d81b701f2 0x5ec27b88350646 0x46e241801b047a 0x30dc039816704a5) (w 0x6c07380f7026e 0x41ca81a50e02 0x6de24182a30bfe 0x59c004808904a5)) (q (w 0x1f542ee873c839b 0xf7c20c41d38fa2 0x2f540358b970f12 0x11bc56780ab03d2) (w 0x73400381d300e6 0x17fc2ec816708c6 0x46c55d84e70a3a 0x31407583950aca))) (q (q (w 0xa8c33880010742 0x1c0400d823d009a 0x121c2cd81a50046 0x2d820dbc1b70906) (w 0x11bc22b81bf0666 0x17fc61c889b06ea 0x8f40db82a30ce2 0x1c0402680010036)) (q (w 0x6de241859b034a 0x45419d833d0e2d 0x65430981510a22 0x73605882a30bfe) (w 0x1fdc0e9c4210c2d 0x6fc2c3876f075a 0x734041846f0bd2 0x130c41480090162))))) (q (q (q (q (w 0x46c2598abb036e 0x6c2ec823d0aca 0x19c41cb839b072a 0x147415185ff032a) (w 0x13407583a1018a 0x8c0d287010002 0x2c624384830b36 0x12ac23189990de5)) (q (w 0xcec31585010dce 0x1bec29986f70962 0x176405886f90bba 0xa8c33883a30742) (w 0x3ac28e85d710de 0x6943808001009a 0x121c241859b0046 0x142421087f68163))) (q (q (w 0x2c43a440c598ce 0x2c62cd80010742 0xa8c2ff81950189 0xeb40e9864c818b) (w 0x1104041811f0bea 0xe843b980c5026e 0x17fc0ca83970736 0x294c2b140eb8546)) (q (w 0x1c0400d80b101d6 0x41d18395034a 0x136241804d0b36 0xa8400d82370c81) (w 0x120c0d28701009a 0x26a414f8be68163 0x2c42b1856511e6 0x41ca801b0542)))) (q (q (q (w 0x6940118701009a 0x41d087490906 0x624187430b36 0x2cba011c4830e85) (w 0x19fc166404d846a 0x2c600285d904c2 0x354316806b0efd 0x5fc5a68b2f0062)) (q (w 0x55c2ec8c2d0162 0x120c00d80230002 0x64c32d817e8163 0x2d3459780090472) (w 0x292075c01b02ae 0x1e24015806b0436 0xa541948c1f0816 0x2d3400480f9005a))) (q (q (w 0x17640758b2f011a 0x120c00d800102ae 0x33645a6402b8162 0x120c00d80010056) (w 0x3e401683288057 0x24ec5cc874c811b 0xccc0df88ab1202 0x154c28e82950e42)) (q (w 0x160c15186ab0ce2 0x8e43a483a1024a 0x1d042ec822d047a 0x6c3988b2f090e) (w 0x401580230906 0x11843fe874c8163 0x46e01185d908b6 0x17e413e894105e9)))))) (q (q (q (q (w 0x50c03580cf0f12 0xac0ab80570096 0x26fc5a680dd165e 0x1d220c9c4830002) (w 0x9639885ed004a 0xbd436f82c30e91 0x1d2c3a68635004a 0x17e4004829f1322)) (q (w 0x2cbc3a08157011a 0x374135817b0162 0x9544df8125169a 0x1cc424382950e42) (w 0x64c08d802b0906 0x1d22012c0010046 0x9420f86470dae 0x8c3a0811b0326))) (q (q (w 0x1d2a012c0b1090e 0xc43bf411b8da6 0x55c034806b02fe 0x940758b2f169a) (w 0x21120bdc4830002 0xc3c3a487f313c6 0x1e2423e84190296 0x33c00284870e82)) (q (w 0xc40bf84fd019a 0x3dc68180331322 0x15c59780d50162 0x3ac0ab802b02f6) (w 0x8c00d8b4d004a 0x17f20a5c4830002 0x2ac0df82210666 0x52c1b583650412)))) (q (q (q (w 0x454066803102fe 0x5ec27e80571a06 0x9407580f701aa 0x1cc45978b4d02ae) (w 0x401584830036 0x37c17a40258162 0x4fc3f183650066 0x2245f280ad014a)) (q (w 0x2c4012800700be 0x40ab8b4d165e 0x96241801b0046 0x2cbc00d82790471) (w 0xae0008483004a 0x1cc40bf8269075d 0xb4c00d82e305ce 0xac2418001169a))) (q (q (w 0x1804319802504f2 0x1d342308846815b 0x23242c186cf015a 0x8e011802505a6) (w 0x95411286330509 0x5fc39881fb1192 0xa74150872119aa 0xac13c80230e96)) (w 0x120c00d8025169a 0x1b8002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1826848),(12,9187564045425673248975),(13,1826969),(14,109412682498185),(15,15503917263),(16,8486322025807343861928),(19,999912930018443339),(23,65289410570967669760229511),(26,72845750544066088493457553),(27,15503646766),(28,557138305576345566531099426950),(29,16846266539),(30,74962256289212361784475745),(31,264937304471315608136763785234),(36,507612241893141447603477659787),(37,66497856892333821558685842),(38,1008903635055517729),(39,10133651470),(40,129207516094635),(41,481930244065239087),(43,66497856892333821558620298),(44,1693422187489140839),(45,8707705472140105195665),(46,8191291231262745960587),(48,58829241442374),(49,139103321661585),(51,72846304027456941967409305),(55,16912425048),(56,9335174030109896728654),(61,136905372786895),(70,7969808679346279424135),(71,58830852251686),(75,1121496923335000208),(78,416),(81,9335174021313803460781),(82,8264934056631018258465),(84,6775032938642011780032444294758427),(87,5903611202507966652465),(92,76473745654671270729228504),(93,28110587807869520008265734),(95,347),(96,13208413754460539248678),(98,299610808873115558086973849623),(101,136904701649103),(108,7859114700806605160595),(112,563008782595235866),(114,995394484165582994),(116,3763460089244259901450),(121,1139543211910078497),(122,76171514199764861837590708),(127,113811735560327),(130,139104395567159),(134,537328847096122236276697055372),(135,13892812833),(141,136347831205948),(142,224854087524358),(144,27179311110),(147,1139543212648317134),(148,127008425763018),(152,139103053250593),(153,123709286916303),(154,71031328720404924974973062),(155,2147663886),(157,481917599077490714),(172,10470228001),(173,10470162465),(174,6510043165),(175,37480648475195075696345126),(176,127008694198414),(177,563008783803605009),(178,59848248285538505636569102),(180,1013431975841865881),(184,12323321319691535917070),(185,7707625169460437423097580949741640),(187,222104838832168),(194,31131758528153741401669642),(195,13208413748962376736809),(196,563012083009577002),(200,100616656707630),(202,157235464634379),(203,1040455771018895529),(207,1040455770481967273),(208,4966318099),(212,891425031574052344718489616454),(214,842268247806033966),(215,132503030833198),(218,594274089419844137426158207116),(220,1013402835428253843),(221,1053968768856653883),(222,1121520016166199441),(224,1414258938337443887),(226,1085491220020060364),(236,1058448728984494237),(240,8486502173637977514081),(241,940910601039015841510602686524),(242,13208922725544895512623),(243,8486344547104082747565),(249,3691397142),(250,8892393615100351250633),(256,1751940939124916230),(263,6494001589552519897103),(265,75264635318068610969780430),(266,1523739),(275,1058448728581857422),(281,508963386433069073),(284,98967926202513),(290,16711516313),(291,58830046773327),(292,15705358435),(301,17531416866987303042629638),(303,9335065933273478987933),(305,13356005721448725143631),(307,827030392630063659850926391313),(311,114363102093451),(315,1288072925882269703),(319,9335178537559157080276),(321,9150621010532305518689),(323,3959873558),(337,428),(339,16644489368),(340,3449203),(345,7785300018),(346,856755456070445147123125329946),(348,8191349783555661750414),(350,213311766110280),(362,12483526689),(363,1288072927291588630),(372,1135011022429913265),(374,216059672625224),(385,2007257),(386,8634085146068742012954),(397,4464548965584403120134),(400,9187514500330670375112),(403,1504311684130005039),(404,7969808679346279465096),(406,1504258905692782599),(407,15033630799),(409,32439284351002),(411,66497856833785376934101137),(412,1630429522770616362),(416,32039633624114613744893962),(418,1117024664487215270),(423,128656686538895),(424,9335178537559492665549),(425,8701453330774701659486484342915078),(428,1504253408134668358),(431,16846184635),(433,126451018448938),(438,43985767284783),(448,927841588460568591),(449,9335174030110903509197),(452,9187564043225642967215),(454,1558374127755739162),(457,916183835901705949704637661234),(463,1414190210337841178),(469,12987070839973862440977),(474,71032878246906568029356166),(475,614091105900306089425726202024),(480,8670897558982810214547),(481,10470211617),(482,72845344589573134576918664),(483,626472924403049035414726164632),(484,9187491980680044454033),(485,1135043460572577885),(488,1085497266461343889),(490,1058448728514576526),(493,10200997911),(498,127007485771922),(503,1085491220153868441),(508,1085495068377948360),(509,1135041811171410055),(510,76171514195260714602135752),(511,9187523502580377649304),(513,102265050628110),(514,119311173279886),(516,9298167941526768418966),(519,1135043461243609185),(520,136904298856608),(529,29319734988387194905903110),(531,563016481458970684),(532,1630431723405295658),(534,127007485706263),(537,15033630753),(543,9261387053816064991401),(544,2147696662),(545,28723617905),(546,1013430876330262673),(556,1558299901862240282),(558,128655343083563),(562,206716575621224),(563,1837537373954220104),(564,12987052816778052313120),(565,138548935073852),(566,1135043461647253564),(568,9187564039927510597789),(569,139103322112160),(570,113811198804001),(572,138550948626493),(573,381),(575,932341891634405515),(576,116010692018355),(578,1013430876934668495),(580,1666430274995052571),(581,14315155339691296497743),(582,8892344075503846113422),(583,2515296122368783587787465577086982),(584,113652235457531251960594505),(585,8191313747611145674899),(586,1585320401323098192),(587,1585320401323098144),(588,1585320401323032608),(589,12987016787981637378080),(590,56826413324833400894414988),(593,136904298872982),(596,563008783870738511),(603,563012083009683516),(607,1085468127255675049),(613,11438026287822232051767),(614,8265073670418691309601),(620,9334894775044209459368),(622,4027015223),(623,1139513521673158810),(625,15053083657681976754216),(628,124829782202400694608330769),(629,1085494515534741673),(630,1121523315976298665),(632,1121528812326477993),(633,14899339399),(634,8855486620552498839702),(636,9150666051479267508390),(641,59380809392170),(642,4612212999513684181024),(643,102266863739015),(644,3579064710501262163991),(646,130305752514731),(647,481934093765435465),(660,1116992771535577142),(661,13208350699117684908079),(662,1630361895893065770),(663,61147003124512628533347499552801423432),(664,563000534983204890),(672,9187564032779745624237),(673,1080990919330226329),(674,10133700622),(675,1080992560946405475),(676,9298240006267967332527),(678,43433863675930),(679,1657386792527921232),(680,13577348635934797389872),(681,1657386792527724592),(682,43433863675926),(683,15100780689),(684,1139544860908806301),(685,15101190345),(687,10201727009),(688,8191327260606500896801),(691,66496713050082214595928203),(694,238053864243226),(697,1085463728873414795),(705,413),(714,75564800543959785588080774),(715,1693419988130267224),(716,206716307144808),(718,206716307046488),(719,1139543212648317130),(720,8892371099300633428145),(721,9335174024063186772175),(729,132506050494497),(730,13208949747138566045766),(731,1711436585663037500),(732,72845418363038630533013646),(733,1103450635766685788),(734,100059585142810),(735,7674606730971398152332),(736,9335174030111171772494),(737,102266795687962),(738,108207051885484510320320550),(739,1139548708125892746),(740,9224430507025914781835),(742,113811198754951),(744,7342497225311909192203862630547462),(747,424),(750,68727597793377),(751,4462667441652123926058495919726737),(752,569514684466392648589430013998),(753,66528037625944),(754,9335137998015013961932),(755,508960090113040416),(756,213856219643910),(757,1058469619772547207),(759,218254266155014),(760,213308745809960),(761,222652312666118),(762,224851335921670),(763,9150666053128802877545),(764,65289410557456870878118033),(767,3514655),(768,3547451),(769,1085496714558021798),(770,1058448728514699406),(772,71031291808897980798419078),(773,1121530463808970928),(776,1121528813870031024),(777,2147721230),(779,53332488683552),(780,3187015),(782,17531343052985563827470346),(783,14563614836),(785,481918149437284378),(786,128650109009999),(788,3547439),(791,3449143),(793,3547447),(795,3416379),(797,13208332681418425950255),(800,136900741759129),(801,122060287918215),(803,132505983983792),(804,420),(805,1288061931168702478),(806,224306009833544),(808,36573585112556085078188038),(809,128658296438834),(810,1053968771675086944),(811,32039412254177976394006534),(812,32438948806682),(816,3514703),(817,1126029113486319786),(820,14021083914122044071965),(822,9224435015573210218635),(823,67103352657642288665149454),(824,3514715),(825,8265132239754171080737),(827,12684591131),(829,544750442739634438176733528204),(832,32989308665882),(833,8892384612848361922736),(836,1121499123834839212),(837,13355929156954645553199),(838,1062978719843836079),(841,14905446625006609326090),(842,37783396483988588098945098),(843,3416427),(844,97318390079534),(847,70729023460508926341406892),(848,53332220182560),(849,58829241442318),(850,200666509836360),(851,1139513522277163178),(852,68725987016736),(854,58830784872486),(856,13577312604388663763017),(857,3416435),(858,1139547611097325772),(860,76171182126842490523484202),(862,68725986951200),(863,1035930730914758803),(865,623996742093032377856596467912),(867,137451504312474),(868,3449191),(869,623996742093032377856596476104),(870,1414199006430904349),(872,12987016787981905428497),(873,68727597662268),(874,1585335794821431328),(875,508960090381549647),(876,8634076139426088599690),(877,68727262249052),(878,7785431122),(880,1035946674974253203),(881,1058469622054510795),(882,9298240005716868702286),(894,999913480378474635),(943,113648177709826071799431264),(956,123709823844512),(957,14832836817),(958,8634076139426289926282),(959,7526992244335807979656),(961,8670969627573977489550),(962,8191286726563405881489),(964,14564294809),(967,4462635249165255837419295248351370),(968,53332488618016),(969,43435675926542),(970,1135039062928728152),(971,26391433527334),(972,3481959),(973,463901001410535438),(974,102264984453263),(975,544999334170386520),(976,1117024664487215311),(978,127007485771918),(980,32989308600346),(981,128658296061990),(982,32989308706842),(983,116562259992721),(984,3547423),(986,91277847448039477437923375),(989,113261374865430),(990,157234122457102),(991,1085462629361762350),(992,132506722082992),(993,999920627405693078),(994,5718706861473148436494),(996,1288082823433101326),(998,1612416773058781282),(1000,3959685134),(1004,3514721),(1008,3099395317540793450536),(1009,8265132240304329556001),(1011,113262181089312),(1012,139103322218696),(1013,7748434236364347834515),(1014,247725469443768342),(1015,463901001343385614),(1016,3959685142),(1017,1040432131183337622),(1018,3416445),(1019,213310893555784),(1020,16980361403),(1021,2048225),(1025,16779059407),(1027,93469629595694),(1029,3416411),(1030,136901479989416),(1031,13208332673172088709158),(1032,6174687258),(1033,1585320400450592800),(1036,131955220553809),(1039,58830449360938),(1041,13208413754460270542886),(1042,9261351021170822717648),(1044,842269899086766219),(1045,932347939015483531),(1046,999917878827737235),(1047,122060086124691),(1048,9298280541963484373192),(1050,132505715417264),(1051,16980385979),(1052,138553498763357),(1053,886396504000112935318688727112),(1054,623994324020014200917109104779),(1055,6494024117452704669832),(1056,9298244509318241452204),(1059,1711436585998450748),(1060,111230030490288337657126959),(1061,7969930299079226892424),(1062,7600761199081552543776),(1063,1918659564040838266886),(1064,32340684347767820887670790),(1065,11142315338119445266446),(1066,13577920662914648899632),(1067,1053944579265749130),(1068,170428262178838),(1069,132505379938511),(1071,1126029114626760843),(1072,1126029114626662539),(1074,1139543212648317098),(1078,76171514159227519200575635),(1079,3481963),(1081,103915594293390),(1082,96218677321870),(1083,76473708761179823500034248),(1084,1630361895557537869),(1085,1121528813870227632),(1086,15906349224),(1087,1117021358502240355),(1088,108208048433055081740124230),(1090,1085491220020134095),(1091,8117414155483744403483),(1093,8486502188486216564870),(1094,123708951306390),(1095,14228807815),(1096,13577366650333239574576),(1099,122059884912775),(1102,9150670557827942711496),(1103,1053968768856514614),(1104,13893034119),(1105,136904298930380),(1106,1139534415615615175),(1107,8634112167667311427626),(1110,121510196502728),(1111,1135044010866049236),(1112,122060287918103),(1114,9187577558973267247304),(1116,76171182131347189529133243),(1117,8486326530506415587462),(1118,14228807835),(1120,14564352146),(1121,138001998069906),(1122,170427993727014),(1123,1013431976446238880),(1124,432),(1126,12987588814957059964960),(1127,136905573990569),(1128,132503030800430),(1129,8389599320),(1131,9261301471677974692040),(1133,68725986967626),(1134,3099408829990284967942),(1137,8191327261708763971719),(1138,247725469443735566),(1139,72543851211628798608523421),(1143,13356005721448725102666),(1145,1121528813870252208),(1146,8523413689381267292328),(1148,9298244509318241820880),(1151,127007687565462),(1152,1558314197057093658),(1153,8523395677733214814350),(1156,623997044324487282064853688491),(1157,9335178530411660304589),(1158,13577312604388730871887),(1162,837770147750133895),(1163,8486434621845811880075),(1167,8892172917275381571719),(1169,8486502191785020342472),(1170,9187577558973267321032),(1171,136904298954960),(1173,626446022704158281875865084041),(1174,1067476821644869837),(1175,13208413754460270772294),(1176,123709018079385),(1178,1121530463808970968),(1181,190221686227003),(1182,614085967522756282893936935095),(1183,9187514500330804592840),(1185,9224435015574619799756),(1186,8486502191785020367054),(1189,1288072926284955665),(1190,2951834874649145196561),(1191,8634076139976448901318),(1192,76171219020329538498928782),(1193,75264192456577260037800087),(1194,4612167947020373565454),(1195,1013431975707648145),(1199,373842204814802950),(1202,100617260753031),(1205,623997044324487282064853745838),(1208,792729753094414482),(1209,8892344075503913009312),(1210,33853944816845430664527933),(1213,1040432131384664214),(1214,8634076139426088837262),(1217,544757697290793403921059741836),(1218,999915678797578386),(1220,596754201993319784273983955086),(1221,100957333674368742474727496),(1223,179771359182854),(1224,139103053611165),(1225,14020088512500718198876),(1226,122060287934662),(1231,15772401851),(1232,136904701657289),(1235,999917877821104281),(1237,616566985868164852638689968280),(1239,1630361895557636173),(1242,9224214310052061986962),(1243,9335137990867584409801),(1246,84122774093958),(1247,10268893322),(1248,8892344075504718610592),(1251,14899880137),(1252,127008492945609),(1253,9298244509318174744777),(1254,122060286877719),(1259,132505379938449),(1260,16711885004),(1261,1121523315976560841),(1262,1040453574210281607),(1264,1135044010866090200),(1265,9298280541963484373208),(1266,1135044011470029001),(1269,102814874558598),(1273,138555176919241),(1275,911193692718559914615343013959),(1277,614091105900292574227858055366),(1278,1612416766616059942),(1279,108208048433055081739894822),(1283,16980467934),(1285,16711606444),(1289,136904298832075),(1290,76171514195260714266558664),(1292,139100905865373),(1295,8892389088408227872910),(1298,1288061932712230937),(1300,76473782561672416254722225),(1301,127558852821199),(1303,122059884773465),(1304,190221686292539),(1305,9335174029561080512725),(1306,76473745650164371560169672),(1313,76473782579684065045807309),(1316,122060287369351),(1317,8486502186283435180166),(1320,10470252679),(1324,121510599155912),(1325,8670969628123867521163),(1327,9298244509318241714379),(1329,8670969628123868012742),(1335,1121523315976560787),(1336,127007485812883),(1338,9335178537559492624589),(1339,1139543212782157992),(1341,4612194984015327518779),(1358,9298244509318174343337),(1366,1058448728716075162),(1368,123709890822301),(1369,8302034751047790559389),(1370,13429788193594314203180),(1371,8670969627573977735313),(1372,1126002723327918234),(1374,1085463728873414798),(1375,1058449279075868826),(1379,8486322025257252274310),(1382,9187564045425740357849),(1386,8670987641421523443850),(1392,1126003273486385299),(1395,96218677100583),(1398,131951059410991),(1401,134702389682331),(1402,999917877820973194),(1405,98416425255046),(1406,9224214310052397531275),(1409,170428262178854),(1410,127008761307302),(1413,1062978720112394410),(1416,23575750664013640577925126),(1419,127008760782983),(1421,1121528813870399654),(1425,139103993340111),(1427,1126029114627170474),(1428,113259361722383),(1431,15033565217),(1432,13356005721448725102671),(1434,12322934001327489499150),(1437,13824811023),(1438,17531121683048928624328710),(1439,56826413423925238221193362),(1440,842269349062525062),(1446,15033663521),(1447,16644464807),(1449,11745444009),(1450,72543851211626049359200400),(1452,7969714102104837218440),(1453,1085495068646342832),(1455,1130531065322496166),(1459,56826413423925238221193367),(1463,1121528813467541680),(1468,9224457533572756398253),(1469,12987016787981905813536),(1472,9187491980133442781341),(1475,8892344075504718643412),(1478,1558304301116940314),(1479,1121528812594897041),(1480,69521425955103986492752072),(1481,16108036313),(1482,13355929156955920621615),(1487,114363102478478),(1491,1080981022584717456),(1492,1135035757279961163),(1493,8597218688323234185422),(1495,16443400338),(1497,941344690761965702),(1501,8633859946850014077069),(1504,8855364996965891448886),(1506,927841582420713487),(1507,1711436585662947388),(1508,14832787611),(1511,16711803081),(1521,13356577678601401155626),(1523,130304208887976),(1524,138554170392762),(1527,1013431975908999321),(1529,100954161428872561093558286),(1530,127008761045127),(1531,85772310077578),(1534,62871780364736984255660168),(1535,8486502194534202065096),(1536,842273747645841542),(1539,842273747646120104),(1540,138554908500148),(1545,75564763632450092364177547),(1546,6899906541816393212058),(1554,1139513522210095258),(1558,9224218816400804126867),(1559,1008919573410086987),(1560,544988887400448032),(1561,1135043459364593742),(1562,544988887132012576),(1563,1288131758478589974),(1564,12483526683),(1567,1396172513293557807),(1569,1504245711217672239),(1570,1288061932712206361),(1574,1008919572671488015),(1575,824256600089084042),(1576,222654258888719),(1577,4787230567801684267853193982386351),(1579,96768432914478),(1581,76171551088751611135475757),(1582,66498483964537087903039633),(1583,16711606296),(1587,213858702778378),(1591,563012083009773610),(1593,132503232192687),(1595,8597218666330316988586),(1596,1414228696466153519),(1600,112443752373287389384572978),(1601,1585329197751664657),(1602,9187564039927511089312),(1605,1693419988130340967),(1608,1288059732145324039),(1609,891425031574052344718489354278),(1612,9298280541963484332243),(1614,932356183070220359),(1615,9187491980683266064544),(1618,9335174032310597722319),(1622,2029376059480614297610),(1624,1085495068646301872),(1628,4787193422950786419182440184782988),(1632,1135030259520807008),(1634,1010267275345448851108805279782),(1635,1288072928097067040),(1636,190230343270459),(1640,138544975380512),(1642,103916399558813),(1647,950361788238839958),(1650,96768164479022),(1651,3288653839),(1653,1121528813870252205),(1655,1121528813870096557),(1658,932341341542989959),(1660,1121528812259319953),(1662,16711360566),(1663,139100906021032),(1664,9187564045425672847533),(1665,4482848325663525781442146834940040),(1667,62871780292669494613074056),(1680,7674566190327541407759),(1682,9298244509318241558704),(1683,1135035756072149085),(1687,98967926169768),(1688,16912425077),(1690,9187564043226247192749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2498006 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c00084830865 0x2ac200dc4f30003 0x10dc25084a5138e 0x3e401740238002) (w 0x15e42cb40258876 0x105c06f83e08057 0x5fc183884a805f 0x2b6035806905ea)) (q (w 0x40168a49014d 0x129459740b182ae 0x15840ab80010162 0x1582058c1570002) (w 0x92075c1570002 0x962538ab1027a 0x23408980df0159 0x3e40128b2f005a))) (q (q (w 0x960ab80b101d6 0x401284a51699 0x6c053402582ae 0x1e240358157005a) (w 0x9421b8b2f169a 0x5642ab855e804b 0x94056c433011b 0x10dc55884a0804b)) (q (w 0x42af8b2f02b6 0x2c6012832b02ae 0x3ae219855702b1 0x34ba016c0b1005a) (w 0x2c6114822b0366 0x128455883e111c5 0x44c002800101be 0x55c046843701f2)))) (q (q (q (w 0x394250413d805a 0x10dc1948113027a 0x55c000808d01f2 0x190a072c02d000a) (w 0x3e408980df111e 0x45a68433005a 0x2612016c0e502ae 0x142f18745061a)) (q (w 0x10f43a5841f01f2 0x10c400089d70e92 0x10cc0168025165e 0x374174402581ca) (w 0xb602f8567028a 0x18a41be80af042d 0x2be15188c90cc2 0x3960ab80010949))) (q (q (w 0x2eca07cc55705a9 0x940ab8b590372 0x13c20a4113886e 0x231c1e983e1063e) (w 0x1bb403c8ba70002 0xfbc21b8157042a 0x42af815b0226 0x24aa027c0f90e82)) (q (w 0x107207ccb59019e 0x44d341138002 0x52e111871c827b 0xd940a080cf082d) (w 0x2d642fc80a105ea 0x35407b81570002 0x170c1b6803682f7 0xe5401282f7061e))))) (q (q (q (q (w 0xb4c21d82150e82 0x1e241b4877b0292 0x2d3421980d502ae 0x24f42e14193809e) (w 0x50416980cf0326 0x1e243bd83690292 0x3540bd843b087a 0x2d3421981570002)) (q (w 0x5ee0278b2f042a 0x12c2ea80dd0b1d 0x11842e1874d05a6 0x446086d7127a) (w 0x8543a18b4d02ae 0x10cc21e843b083e 0x5ec3a089d70e92 0x1e241b3877b165e))) (q (q (w 0x198a0c9c04f0866 0x1c743a681df0b52 0x1841b684610e8e 0x1e240c982f70dae) (w 0x1d042198395083e 0x2cbc4eb87490e86 0x94027817b0012 0x3ec14387208327)) (q (w 0xf8420b81a581ce 0x5ec39884330002 0x12a0bdc193009e 0x55c000800717fe) (w 0x124c0044193969a 0x4f42e182d30326 0x8540128001061e 0x37c21882f305e2)))) (q (q (q (w 0x23720c9cb4d0866 0x39c1ee842504ee 0x28c422b84950e96 0x116c07989e30812) (w 0x6de3ec85ff0002 0xf5c20b80fb0b85 0x1cc421980011462 0xc412080a48373)) (q (w 0x6e4230874d1432 0x12c0a082d30f3a 0x8543a1843302ae 0x2d34012800900be) (w 0x6dc15140a5965e 0x8543a18731014a 0x40c9882f017e 0x10c41f182f30e82))) (q (q (w 0xf3c5a6843301be 0x13c0bd82f105e6 0xff4025404f872a 0x1d34230853105a6) (w 0x55c0008a33105e 0x2d3421980df0e62 0x2c2a052c2150e86 0x1d342078901066a)) (q (w 0x2843bf40bf8e86 0x2fc4c8804b0292 0xccc169851d037e 0x134c39085c30a9e) (w 0x19c4052874b007a 0x1d242c182a30d56 0x55c0008743042a 0xefc3988395004a)))))) (q (q (q (q (q (w 0x2d343d780df0772 0xecc3c4801f0e8a 0x2860278433165e 0x56a052c5771169) (w 0x2841de855f02d2 0x2cba027c001009e 0x55c000855f17de 0x2fe02780e48143)) (q (w 0x2af2072c0910e39 0x5ee048889d0a1a 0x8ac37e805110ad 0x284048838f0452) (w 0x208c0c0804f0002 0xe4417b817b0e92 0x19243648091071e 0x1d2c000804f0142))) (q (q (w 0x1b8445d40518e8a 0x5ec61f872082f7 0x94266817b81ee 0x1c743a288c90c66) (w 0x1c74012817a8327 0x3ec63c88ba82f7 0x1d1c11687b50e42 0x2402f8a5b0156)) (q (w 0x14438e819302f6 0x232431b86290c66 0x940ab8001013a 0x1cc45a6804f0142) (w 0x22028c0bf0e8a 0xbbc0198d070efe 0x55c05f8b4d00a2 0x14602780a1004a)))) (q (q (q (w 0x9400081e10e85 0x5ee02884370e96 0x8b426887c10e91 0xbdc3cd8823097a) (w 0x1b243c18a6300e6 0x214a0c9c18b0c92 0x64c3a387b51a42 0x18a40bd87210316)) (q (w 0x55c000871d1192 0xbd403587450e62 0x13c050843b0862 0x14421b874b169a) (w 0x1d3434a874882f7 0x13402b817f05ca 0x1d1c19a8031047a 0x1e1405380ab0572))) (q (q (w 0x1740bd8091156e 0x1d1420f81570002 0x10c417a806b0e96 0x2d3402780a10876) (w 0x2840758051086e 0x55c498404d809e 0x15e056804f00a3 0x7d2050c5dd0e85)) (q (w 0x3ae000889d05e2 0x3ac0bdcc8b0e91 0x14742bc86c5009e 0x1d2c3a285830142) (w 0x22743a4419380ae 0x64c20f843b0f3e 0x1d342bc80a10a3a 0x1d143a580ad009e))))) (q (q (q (q (w 0xd3c573419380ae 0x1ac3a483710182 0x10ec3c488771322 0x2244de41b78862) (w 0x60417b822b0836 0x3ac3a480c1125e 0x71c28e871d036e 0xcec2968501037e)) (q (w 0x42d487470956 0x1d2c5978b4d004a 0x1924364809d0d2e 0x1f82075c7410e8a) (w 0x61c2b8857d0af6 0xbe409e872104aa 0x1484291892f05ee 0x4f632486c90956))) (q (q (w 0x26fc18780f90829 0x250c1a382ef0012 0x940ab80010a26 0x140207ccb2f169a) (w 0x4f6255833b027a 0xfb421582ed0ccd 0xe641ce85e30b32 0x3e428e890d0a9e)) (q (w 0x40c269813d0e8e 0x1b14355874b095e 0x27435986970b06 0x64c07587410e8a) (w 0x13405680570e62 0x227207cc749009e 0x140428e827f05e2 0x17943a384ab0676)))) (q (q (q (w 0x1a5c25780f314ea 0x3ce3a08745013a 0xb941a782390155 0x147438e8cb906e2) (w 0xcec2968501038e 0x1cc40ab87470956 0x2d34597806b0e82 0x10ec3c489911486)) (q (w 0x3ac07980f90862 0x1d1404e86970326 0x13c02b8b4d0e62 0x1d22026c0ad009a) (w 0x16e43a688b50b76 0xc4019817f1322 0x22c52d8d070e8e 0x2cbc5a6843302ae))) (q (q (w 0x2e3c320405788b6 0x15a075c001105e 0x33e40758009053e 0x45e7899107fa) (w 0x10f45978b4d004a 0x15e0ab84110866 0x1dfc075c1a51495 0x15c5ff82ef0066)) (q (w 0x2cbc5a680250002 0x55c2088433087a 0x9400080ea8067 0x222c2fc8b9080af) (w 0x15c07b80d5105e 0x2cbc5a680250002 0x317202bc433087a 0x20bc20b82f5019e))))))) (q (q (q (q (q (q (w 0x3ae00080f701aa 0x106c5d782f71101 0x1b240858001082e 0x341c3a384ab0c92) (w 0x2f3c075800914b6 0x2d34012800100ae 0x10cc21e8745165e 0x55c20887310066)) (q (w 0x2aa019c04f009a 0x12c2b382e90f3a 0x1304436404d80be 0xa9412387470a2e) (w 0x7ec055809b0fe6 0x4fc13c817f05d2 0xc41eb80cf01a2 0x45ac84170836))) (q (q (w 0xcc027802502ae 0x1d0406a80f7000e 0x15e430f874a80af 0x15c055c43d0e96) (w 0x1ac1b583610252 0x20bc4c882f50e9a 0x15e22d80010066 0x6d2079c43b0bf1)) (q (w 0x28404d874d0a7a 0x81c3d687210fe6 0xb4c01281570a3a 0x19c415a8c4c8137) (w 0x28615187930cc2 0x28438e87f30b79 0xbdc04d8371066a 0x1cc43a5841d0e82)))) (q (q (q (w 0x33c0668a7105a6 0x52421b843d022a 0x15c03580eb0282 0x13c0ab80f305ea) (w 0xcc41780f7000e 0xe202bc0d50002 0x55c02b8b2f086e 0xe607b83c3004a)) (q (w 0x55202bc5730e39 0x20c2ff83d71162 0x1d2c18d82a31022 0x145a04dc7430002) (w 0x104c19a851d0982 0xf5c3a384570a9e 0x29ec0df86710d56 0xccc15185831022))) (q (q (w 0x2784268829d0e42 0x26c41887491032 0x26443a68743042a 0x2d34000845b1392) (w 0x7c05f87410e62 0xbc0a4409b8066 0x1eb414382d301ce 0x1c8409281570002)) (q (w 0xe4004805f0e62 0x26c5978b4d004a 0x2864026402f817e 0xf8406f804b04f2) (w 0x407d8299082e 0x2cbc5a6804f02ae 0x9401c80bf0012 0x1c72017c02f0136))))) (q (q (q (q (w 0x1e74086404d847a 0x2d340ab87e30292 0x4c057409b965e 0x1d0c10a82d70636) (w 0xa8c20e85ff05ee 0x1e7438e813f020e 0x44405380730112 0x2964094874107c2)) (q (w 0x55c000809b08b6 0x10ec2188033009e 0x2402f843d0e96 0x2cbc5a680250072) (w 0x1d32009c02f086e 0x2d3422d8991108e 0x14e434587468067 0xdc42ef802d0a3a))) (q (q (w 0x27434b87f50066 0x2d3402f873102ae 0x1e743a0871d165e 0x13c26680550112) (w 0x1d2c218843b05ea 0x9401c8009087a 0xb4c0178437165e 0x44405340138026)) (q (w 0x2cbc004805f0026 0xe40178437169a 0x2b4027802502ae 0x37416d813e8027) (w 0x1cc19d8792805b 0x17402482f70e82 0x11f446187470f86 0x137c07d813507c2)))) (q (q (q (w 0x4fc06f8b3f1826 0x2409681d7028a 0x5e403482df093a 0x940ab800102fa) (w 0x2cbc5a684330026 0xb414c8b3e805f 0xf12019c1570026 0x2ac21940398482)) (q (w 0x2d3400982e30e9a 0x147423d85b68093 0x109c3a385ad0cda 0x233c3a5404f8af2) (w 0xc401c8749009e 0x2cbc017817f0866 0x16440098157169a 0x46a01cc74d05e6))) (q (q (w 0x10cc33982a108b6 0xbd418f85be809f 0xe43a6804f01be 0xcc16982e30092) (w 0x2cbc003802f02fe 0x10cc5a6812d005a 0x1d7a02ac1570026 0x15e436989c908c2)) (q (w 0x1d2a02ec0010b26 0x160c362805d0542 0x37c17a8055006a 0x1d340248039009e) (w 0x2cbc01982d305c6 0x4b4016817f000e 0x55c0098433169a 0x6cc41f4033805e)))))) (q (q (q (q (q (w 0xb40bf80310066 0x10cc0098157025a 0xce0178b2f169a 0x5fc01881b31a05) (w 0x3dc06a802d0282 0x55c01980090256 0x2d342198013004a 0x362016c02f165e)) (q (w 0xc417a817f04c2 0x4ac07b80d50bf2 0x1ac00487890efe 0x2cbc017802d00be) (w 0x940ab8433169a 0x40c04640258026 0x155c012402d804a 0xb40288700805f))) (q (q (w 0x267c3a34031804a 0xef43a0811901c2 0x1d3400980010062 0x1c0401780630e1e) (w 0x56a009c025005a 0xb438080130046 0x1072009c157004a 0x8e000841b080a)) (q (w 0x422089cd1021 0x1fc440980c4804b 0x472016c5830cf2 0x44356402f8106) (w 0x11440f400f801e 0x74438e40118086 0xce48f871c8063 0x1c7201ac6050e39)))) (q (q (q (w 0x1aa4384403987aa 0x13e00881508093 0x79a028c4f10e39 0x179c3b34055846e) (w 0xea4350405d8ea2 0x1bb40b8816480bf 0x60415186610e92 0x18a438e8aed042e)) (q (w 0x331c3a040699192 0x2262778ab080d7 0x2360cd897b0161 0x26e3c8837508ad) (w 0x54407380730119 0x23615185ff0882 0x802050c41f04cd 0x65439487f70676))) (q (q (w 0x281a053c2a30bfe 0x1cc21640ab8002 0x2b639887f10fa2 0xc641ad842112e9) (w 0x1af435485dd178e 0x1534046871c815f 0xb42128508811b 0xf841fb804a805b)) (q (w 0x59c20b89c901d6 0x5ac222404b8002 0x1cc3e840bf88ee 0x1f440398160819b) (w 0x11e4558804a81b3 0x1d0c03184371392 0x289401682d30e02 0x1ec407387210b86))))) (q (q (q (q (w 0x23243f8808d0fce 0x439882150e82 0x364398402d815a 0x1d2c009802c8097) (w 0x1ec433080a0805b 0x446482a30d42 0x28600085da811b 0xd62046c3a30119)) (q (w 0x110206cc35d13ee 0x17d2017c137005e 0xbe01780f101de 0x252c380816d0dd9) (w 0x157a06fc117188a 0x40ab8169088a 0x3ce28381e081d7 0x207c28081a1091d))) (q (q (w 0xd743f887d1001a 0x3ca07bc5011276 0x6042e240f38002 0x4283888b19be) (w 0x3ee2d4890a81f3 0x2dec23484210a5d 0x2ba081c3a10bce 0x153a057c5830d9e)) (q (w 0xfba083c8790a42 0x33242e9410b8002 0x167c19a85a90a66 0xb4c10a87a8821b) (w 0x12bc43281bf021a 0xb415186710e62 0x1cc410a839e821b 0x2d4128803e8223)))) (q (q (q (w 0x167201fc4410d02 0x17cc0bb84db145e 0x342be83d7016e 0x544329857501ce) (w 0xac40f782af0882 0x1cc42808503008e 0x17fc2c186c50e8a 0x1a5c32482a90546)) (q (w 0x43a38249013a 0x2ad421086a4808f 0x1e4430b88790632 0x1b7422580f68237) (w 0x46c22d85d50aee 0xb4c023851d03ee 0x19c43a6854b0e62 0x92404e86970546))) (q (q (w 0x39c48a40478e8e 0x8542e1844103c2 0x1a5c3988b950e3a 0x43a38249013a) (w 0x3412c848e823b 0x11043d4868102a2 0x44408d89af042a 0x1d2c3988047023a)) (q (w 0x180415185ff0a96 0x92404e86971192 0x1d340868747005a 0x12343128740808f) (w 0xcd4158815100e6 0x17fc3a285010a06 0x92404e86970546 0xce2088c0010e8e)))))))) (q (q (q (q (q (q (q (w 0x3dc19a84ff091a 0x44410a815100e6 0x19c42ff854b0e62 0x92404e86970546) (w 0x1d340868747005a 0x11e00080470e86 0x1cc26d8ae7011d 0x54401f871d037e)) (q (w 0x11c10a86230f52 0xa8c2ff810d0e8e 0xb43a2874b0e62 0x3341c8403f8e9a) (w 0xd7432840478002 0xe546188c350a9e 0x12ec17b8017008e 0x1d2c3a484d30b6a))) (q (q (w 0x1b242c186ab0e8a 0x3363a087430c92 0x6fc10a84590cb1 0x1cc42898515066a) (w 0x54207bc2a30ce2 0xbdc10a882319ce 0x15442a78395008e 0x1d0406680f70a3a)) (q (w 0x1cc425787430206 0x1d143a5874909a6 0x17fc2c186ab0cf2 0xfc32486c90546) (w 0x1d342d484fb005a 0x1bb40b58402819b 0x1d041d2837708e6 0x1d3439882f7008e)))) (q (q (q (w 0xe54066803f0e92 0x544039820e808f 0x60411682a30bfe 0x153c0238823042a) (w 0x1d2c3a484d30aa2 0x1b242c186ab0e8a 0x11e016803f0c92 0x1041ab895f0681)) (q (w 0x204449d831107b2 0x1d342e9845b0fd2 0x10628e82a30ce2 0xb4c3d481bf0a29) (w 0x11040a8800d0082 0x334023851d042a 0x1cc425784fb0b52 0xb415185ff0e9a))) (q (q (w 0x1c7407987208083 0x1d0459d8469018a 0x320a023c5830cf2 0x17a415e8b11084a) (w 0x68449d81c70396 0x19c42c1867906c6 0x11c1b980270546 0x1a5c3a381070e62)) (q (w 0xbdc2c186ab013a 0x134c12484bb002e 0x1cc32486c90e8a 0x9c1b140478002) (w 0x16d2013c00100e6 0x19243648749008e 0x92410a81510882 0x29a023c2a30bfe))))) (q (q (q (q (w 0x18c1f380f907b6 0xe3417c8b8d0e3a 0x19c43a08b3b0fce 0x1aac04e8697020e) (w 0x134c25d80170b06 0x54432486c90e8a 0x110407382a30bfe 0x5e1248747042a)) (q (w 0x9c0df81c7100d 0x54403982f7002e 0x60415185ff042a 0x192436484d30976) (w 0x1d1c39887450492 0x9242da80470e86 0x1d2432486c90082 0xb43a5874d007e))) (q (q (w 0x5c2bc80ae802f 0x9e2a584fb0e96 0xe3c371888d1565 0x1c3c2ab87e70776) (w 0x160c36787310cd2 0x39c46486010ce2 0x17fc0a880730882 0x85401fc0010546)) (q (w 0x5ec00b80270e86 0x1d2c00b85790e8a 0x9e01685830d8a 0x9c00085b117d1) (w 0xc640b94017802e 0xe42013c499092e 0x1c72020c00110b6 0x1b0c24640478b9a)))) (q (q (q (w 0x41dd89510002 0x1aa420f802480c7 0x8f41e8402588c2 0xa8c338809a814f) (w 0x16d204dc7410fa2 0x4c00b40af8492 0x3160418c90802f 0x278a066c03b0ac5)) (q (w 0x105a079c8310872 0x21ec30589d91812 0x134404740f78002 0x43621c89e481f3) (w 0x107c21e80490e09 0x1cc3de86fe8093 0x3b400f87a5087a 0x10bc481411181ce))) (q (q (w 0x112208dc001003e 0x23fc1f8885b00ce 0x19e000801f106a 0x18fa08ec00102d1) (w 0x135c42741258be6 0x15c41c980b704e2 0xaa436482b70aea 0x39c46486010c92)) (q (w 0x4ae012876a8253 0x1240c383cb0c2d 0x9c409485f1083e 0x7bc0e5857118ce) (w 0x1eb412a83330956 0x3c432482a90d92 0x21a024c44101da 0x181c2338b7b0da2)))))) (q (q (q (q (q (w 0xb62043c5ef0bea 0x18f435d8c8106a6 0x72c2b88c6704e2 0x95419984ab03de) (w 0xa8c32482a90f5a 0x4a622080f101de 0x17a096c4211075 0x2444c4405f884a)) (q (w 0xbf2048c001077e 0x4d607880ef131e 0x20412b824f10a1 0x192431781370516) (w 0x7b42f98692827b 0x5343f7879b0086 0x2cd2021c0ef01e2 0x11603f8151008a))) (q (q (w 0xaea03fc43707b5 0x1804128805308a2 0x410940539192 0x122c30c898a8283) (w 0x55635e872e8293 0x106a0adcbcf0235 0x420941618002 0x5a6000849e82cb)) (q (w 0xe420b6c0010715 0x420b41718002 0x5e6000882e82e7 0x239a0bdc001112d) (w 0x449141938002 0x6ce0008956834b 0x1fe20dac0011329 0x44e041b78002)))) (q (q (q (w 0x71e00089c68373 0x24b20e5c00113b9 0x44db41cd8002 0x74e000894e83a3) (w 0x267a0eac0011565 0x457a41d78002 0x79e0008baa83bf 0x1df20f4c001170d)) (q (w 0x41fd41f58002 0x7ee000878283ef 0x7820fec00118a5 0x401e41e18002) (w 0x7fe00089fa807b 0x292a100c0011079 0x414142038002 0x826000866e840b))) (q (q (w 0x1b62107c00109e9 0x45c842138002 0x88e000882c8437 0x2512112c0010791) (w 0x464242298002 0x8d600083b68457 0x25ca11bc00112f9 0x464f42398002)) (q (w 0x8f6000848c8477 0x99a120c00108e1 0x427442478002 0x94e0008b5484a3) (w 0x97a12bc0010b65 0xf5c0d240018002 0x97e08e870e834b 0x1c720eec1dd0e39))))) (q (q (q (q (w 0x25438e41998332 0x6760ce871c812b 0x1c72121c20b0485 0x66c38e41db83b6) (w 0x886110871c8337 0x1c7210fc21f0e39 0x87438e40938126 0x99e415871c843b)) (q (w 0x1c72134c8730e39 0x2b1c38e426b90ea 0x9de10588ba84eb 0x1c7213ecafd0e39) (w 0x2d4c38e427f92e2 0xa1656a871c8507 0x1c72143cb790e39 0x2af438e429592ca))) (q (q (w 0xa865fe871c8533 0x1c72152cc2d0e39 0x82c3dd42af99ea 0x7f60fe871c8563) (w 0x1c7215ac20b0d7d 0x80438e42b7897e 0xae62ca871c8403 0x25aa15dc6090e39)) (q (w 0x13b438e42bd8416 0xb5e5fa871c8587 0x1c7216dc20b1775 0x287c38e42dd989e) (w 0xb9e63b871c85cb 0x1c72174cabf0e39 0x1a3438e42eb955a 0xbbe2e4871c85db)))) (q (q (q (w 0x1c72010c0210e39 0x89c38e42fd89d6 0xc1e34f871c844f 0x1c72186c8290e39) (w 0x67c38e431198e6 0xc5610588f4833f 0x1c7218dc9170e39 0x180c38e431f8a92)) (q (w 0xca65a0871c864b 0x1c72195c3890e39 0x11fc38e405580aa 0xcce484871c8663) (w 0x1c7202dc05b0e39 0xf0438e433d876a 0xd1e23a871c8683 0x1c72034c20b00d1))) (q (q (w 0x17ac38e40b18162 0x246048871c8417 0x1c721a5c5070e39 0x16bc05040a7814e) (w 0x40988778869f 0x276451a400182ae 0x30fc3a24131979e 0x91e1d2824686a7)) (q (w 0x228c2af81b302b1 0x22d2000c001088e 0xacc2bb81610602 0x1c0421e817307ae) (w 0x18cc42c80e701da 0x6ce12a80171192 0x1d0440c85051219 0xacc2ba84b50366))))))) (q (q (q (q (q (q (w 0x1c0421e817307ae 0x2c0c42c80e701da 0x18cc2c186ab04aa 0x5c32482a91192) (w 0x2ac3a687490e8a 0xd4a159c7310e86 0xc0639888c90c66 0x1cc2159c0130565)) (q (w 0x91c37641b38366 0x892123c4350aae 0x91c3a0435382d6 0x1b3438781b306ab) (w 0x17fc39882550566 0x1d343a484430cc2 0x5c46486010156 0x27cc1fe42b38026))) (q (q (w 0xd5e21a84110ef2 0x128c49283f51429 0x55c5c080ea86b3 0x1d3410a802481d7) (w 0x1c0421e807106b7 0xdcc15987f101da 0xd863a18731002e 0xd961b980fb0b81)) (q (w 0xec41a181fd0ac5 0x13404841fd8a6a 0xd0e00983608123 0x1fb41b0c0e70945) (w 0x30e41f9873104aa 0x17044f281d505ea 0x8ec0ab88a3110a 0xd0c1dd837303fa)))) (q (q (q (w 0xffa11dc0170566 0x8ea044c16f0112 0x118404d423b8602 0x1cc43a182150e9a) (w 0x8ec15984af024e 0x107c668409b8026 0xc841e687e68603 0x26c15980ab021a)) (q (w 0x13721a1c0170476 0x12bc093873108f2 0x55c12082b30476 0xacc00b809b0686) (w 0x5a211dc02d0137 0xd6c3a142418fd2 0x1fc21a1c0ab0567 0x23243d8809b0222))) (q (q (w 0x44600987310476 0x23243d88045005d 0xd0a1adc2a30cc2 0x3ac16a43678026) (w 0xd1e075834685ab 0x198436682470e1d 0x232415187b10c02 0x1d343a4874104aa)) (q (w 0xd9c055823b0e62 0xd8447243698222 0x1d04376825500f2 0xf3464c81110e62) (w 0x2b3405589e102d2 0xda411d809b09ca 0x4a203cc01306ce 0x1d143a18747042a))))) (q (q (q (q (w 0x26e39885b100f2 0x1d2410a80490e8d 0x1cc403c87450e86 0x1d92024c0130136) (w 0x1db43b787530206 0x160c35586790eba 0x4462a387668207 0x1f82094c4350281)) (q (w 0x24bc0c3857d05f2 0xf5c1f481290e96 0x15d42bb85230a42 0x1d1c12481bb0c4a) (w 0xa043a287490e82 0x192415482550d92 0x1e402487310366 0x1d0413187468093))) (q (q (w 0x4a63a2874d0e92 0x1220a0c347002d 0x394466402d805a 0x46e00f811b083e) (w 0x6ce2c1867913b6 0x364287835b0c99 0x206424d8b7b07d6 0x19e43a181b30e82)) (q (w 0xa8c33085830d56 0x37c38740d98e92 0x10d43f48779048e 0x198446487b11342) (w 0x36406587410546 0x124258802d0e92 0x4c03c87470e62 0x107c17b8160805b)))) (q (q (q (w 0xbc18e846681b3 0x243424d8b7b008a 0x19e43a1811b0e82 0x23243d885830d56) (w 0xbe3a482a30cc2 0x268401780cb06a9 0x147c00b86cd0e1e 0x12c43a687490e8e)) (q (w 0x18043d8802d0092 0x95415186611192 0xb600980790e62 0x180439882550381) (w 0xb603c802d1192 0x26c27284b10995 0x1cc4464863300f2 0x5ca017c017005a))) (q (q (w 0x9242ba83d700fe 0x1924154802f00f2 0x18cc42c80e704aa 0xf1a024c7311192) (w 0x13941c188a3048a 0x414140802f0092 0xb60098017005a 0xbe3a58d310ca5)) (q (w 0x23243d88075009d 0x13e0d785408093 0x8602880cd0041 0x2e7c17b89fd14bd) (w 0x8e2020c85b0082 0xd3a03ac3cd009a 0x3da016c079005a 0x10d430889ab0212)))))) (q (q (q (q (q (w 0x10d419584e516b6 0x272c25888310456 0x1fe016872080f3 0x5d43d786990541) (w 0xbcc036801d1306 0x4c4011829d1322 0x1cc3878269179e 0x1fc43e8815d01ce)) (q (w 0xa6c398874302fe 0xd3c00b807f052e 0x924477401d8686 0x1d24011c7470e9a) (w 0x33619883068137 0x7406fc03700fd 0x88c50a401d8026 0x24084c435179e))) (q (q (w 0x7405582010416 0x33208dc07f002e 0x200c45185c70146 0x168c0bf8b9f1426) (w 0x16bc08d801d052e 0x74401829b0236 0x1c3423b89268147 0x902066c5a30c26)) (q (w 0x6ce21a8bcf0b46 0x1cc00e87d10199 0x16bc03f80170146 0x50408d801d1006) (w 0xb9200ec0df003a 0x1fc00e829b052e 0x276411182f48147 0x24c00480cd821a)))) (q (q (q (w 0x7f405588a10146 0x28e03f801d002e 0x203204bc1d5012d 0x13c406411b8f7e) (w 0x7435a842f0762 0xa6c1b9801d00e2 0x2842d7807f002e 0x6bc68040a38146)) (q (w 0xa6c58d817f0962 0x66c00e8017052e 0x4c200ec07f0146 0x5c15980a381f6) (w 0x28c00b40fb895e 0x2b407d40a3895e 0x1bb40de870e81f7 0x180403b880b0cd2))) (q (q (w 0x23243e8809d0d9e 0x7400b874d0b06 0x3ec05181418e62 0x28c02580fa8147) (w 0x3ee14e84328147 0x28c0cdc07f002e 0x28e00b80a305aa 0x96416c80810249)) (q (w 0x5743e8833f0a46 0x140c311813b00a6 0x1d0c1248215103e 0x1d243a2874708ba) (w 0x16c400e80a30e62 0x6cc029c0ad0566 0x12e029804b002e 0x12e025814100a5))))) (q (q (q (q (w 0x5c08780eb0336 0xd943a6404b8096 0x14e00b84af0096 0x5c02583650565) (w 0x1cc5cf40a3895e 0x1a8419a8151072a 0x11743a18363042a 0x7415185ff0e8e)) (q (w 0x12c038841f0146 0x28e1598373002e 0x33ac6778ca50ba9 0xfe414d817f0a7e) (w 0xdcc038829703a2 0x1ec051407189ca 0x2e7a051c0170096 0x27c12140ad94be))) (q (q (w 0x75461c803e813f 0x6cc1dd8435021a 0x5c02580a300a6 0x544039823c807f) (w 0x11741b18215066a 0xa8c2ff801d0e8e 0xfe01f804b0146 0x65c11e809f0455)) (q (w 0x1c452f88f90962 0x139469a801911e6 0x5c00e807f007e 0x6602580a30776) (w 0x5c00c82d50336 0x76180801e8033 0x179c1b680e701b1 0x643a082b1007f)))) (q (q (q (w 0x342118c5e8097 0x5c10a844102a2 0x198434b89af008a 0x1a8404e87910bfe) (w 0x1d2401b82490546 0x6440c87470e82 0x1d243a188190096 0x3600c834300fe)) (q (w 0xbdc0c080ab0f55 0x58466f83df115e 0xa6c251820f0406 0x5c03f834b086a) (w 0x22ba025c00d0032 0x155c0c9825303ce 0x640068435186e 0x249c23b8c3680a7))) (q (q (w 0x14c51983e10452 0x1ec402580e701fa 0x10d400c807f1192 0x1c3a025c00d002e) (w 0x643988b3b0c96 0x64035873080a7 0x12c035c2a30bfe 0xd4c034404b81be)) (q (w 0x343a08b3b00a6 0x12c00b82a30bfe 0xa740ac400d8032 0xa742af404b844a) (w 0xb40068721002e 0x3407d872080a7 0x14c0258017005a 0x34390801702ae))))))))) (q (q (q (q (q (q (q (q (w 0xb467e400d805a 0x643a0832f002e 0x641a987e6805b 0x2dbc190404b802e) (w 0x252c376804d079a 0x34025870f022e 0x1ec43a08731005a 0x1ac00b80191192)) (q (w 0xa6c53b80b88097 0x14e14b83831146 0xbdc03288871299 0x1bb40b7800901ea) (w 0x100414b817f02ca 0x32641ca83cd0446 0x249c0f489350536 0x3cc21a81cb0456))) (q (q (w 0xb403f8053053a 0x12c00c8741001a 0xab4006c013002e 0xe5409686a0802f) (w 0xcd417b810702da 0xd8c2da805f09a6 0x1d243a187450492 0x160c35587470e96)) (q (w 0xdcc2eb886f0f32 0x1da463787768033 0x1dc42fb8464805b 0x12e2c186c50ede) (w 0x32016c02d0ee5 0x984006405384ba 0x1ae2d6800c80cb 0x32038c1dd0019)))) (q (q (q (w 0xb2c006407f858e 0x28e167800c813f 0x3205cc2cd0019 0xb8c00640d98b56) (w 0x3ae168800c81bf 0x73a079c2c90019 0xb0400640f5802e 0xc6018800c81f7)) (q (w 0x32083c1db0019 0xafc006410f858a 0x496170800c822f 0x32096c2df0019) (w 0x6dc006413b84ce 0x5660eb800c8283 0x320aecae10019 0x9f4006416d9172))) (q (q (w 0x65e00b8b3c8327 0x320cdcb670019 0xa1400641b3967e 0x6ee363800c836f) (w 0x320decb5f0019 0x305400641c1980e 0x73e00b861c8397 0x320e8cc250019)) (q (w 0x33fc00641d7854a 0x6b60d6800c83b7 0x320eec9eb0019 0xae400641e7856a) (w 0x7f615d800c83d3 0x32100c2e90019 0x10fc006420b85d6 0x85666a800c841f))))) (q (q (q (q (w 0x32112c2ed0019 0x1a240064035806a 0x89e113800c8457 0x3211cc9b50019) (w 0xc34006423b8d4e 0x90641b800c847b 0x32121c5590019 0x5c12d42478636)) (q (w 0x95618f800c84a7 0x32019c0330019 0xca400642599572 0x15602a800c84b7) (w 0x3202dc05b0019 0xd7c006425d9802 0x99e19e800c84c3 0x3201cc0390019))) (q (q (w 0x1364006426989be 0x7660ec800c84fb 0x1742006c3410019 0x5c0214285802e) (w 0x7b440c8552802f 0x10e2c186ab0a46 0x2d405b889f0ae9 0x10c0cb40b581de)) (q (w 0x2de04a80fe8087 0x232207fc12504f9 0x14a42b741ed8ada 0x1da213ec89f0e5e) (w 0xa410942a190fe 0x77c460817a854b 0x1400d8ce50052 0x1c9c637872e800b)))) (q (q (q (w 0x175c43781288053 0x1d3427f85dc82f7 0x1d2c43780190136 0x12bc12a85d70096) (w 0x33043af40198026 0x1d2c2c186c50032 0x12bc12a817a8033 0x2e7a00cc1410032)) (q (w 0x2f040aa42ad81ca 0x6fc03886b882ab 0xad603f80a08567 0xae63b3852d0ea9) (w 0xaee035885f036d 0x64e15d8193036d 0xe842f380a916f5 0x160c33c88c90f62))) (q (q (w 0x22f2054c2a30cc2 0x285215fc1731466 0x1c24004843d02f2 0x12dc0f7819682f3) (w 0xf5c46d865718de 0x11841d3841f02e6 0x11c0bc86bd0d52 0x4dc3e480e701e2)) (q (w 0x47c46487b106e6 0x113c36842c18246 0x12ac007881f1622 0xb162c186790ee2) (w 0x63c46d880f0515 0xea45cf8087066a 0x6fc16286bd072a 0x84c17b830b04ea)))))) (q (q (q (q (q (w 0xdcc1608073029a 0x19e44648633048e 0x9542eb87990b06 0x48c08f8bcf095e) (w 0x1b6c20f80a4810f 0x1dac28f86a908c2 0xab437440a58eca 0x1af41d58335072a)) (q (w 0x1ca444f872f11de 0x160c33c80a5010e 0x12bc12a85d710de 0x1a3c0d44087979e) (w 0x5366338135014b 0x84c2f482f70149 0x53409b8073001e 0x1db435e86a90632))) (q (q (w 0x1d9c39581110eea 0x164c08f8123010e 0x175c3cc824706e6 0x5e2007c4af04aa) (w 0x39c397804701da 0x2f3c007814f004a 0x6446487b1048e 0x684142400f8282)) (q (w 0x12ac02280c50033 0x1dac3b887591752 0x1ec425782550eea 0x21bc15186611192) (w 0x1b9445340478bae 0xe8415c876c810f 0x135c41d40a5810e 0x7bc138857f039e)))) (q (q (q (w 0x1d4c0f186db0956 0x2a41d387510dca 0x160c36784af04aa 0x118435e85d70f32) (w 0x314142414f8246 0x53c08887550eda 0x954012811f0246 0x21bc46487b1095e)) (q (w 0x1af418c80a50bae 0x19e443780470daa 0x9542c185d702aa 0x4c0a0800f095e) (w 0x12bc0c9400f8e86 0x14943f0404780d6 0x93c21284210a4e 0x1d346688503030e))) (q (q (w 0x1d143a38249005e 0x73a052c5d70f32 0x93c2ee80490a4e 0x1d3437680a5030e) (w 0x1d143a38249005e 0x1d2c04885d70f32 0x1541738840814b 0x504052800e8223)) (q (w 0x2b2052c72102b2 0x4dc03982130f9a 0x1af418c814d072a 0x1d343768cd10092) (w 0x152c3a287470492 0x91c2eb879906e6 0x50405285930122 0x1d0c390800f02b2))))) (q (q (q (q (w 0x3e0078091165e 0x3140d081f1032d 0xcec312852d032a 0x1d043a287470492) (w 0x21bc46487b10e42 0x3e0ac800f0bae 0x31425483dd0509 0x1d041248747032a)) (q (w 0x21bc46487b10e9a 0x12ac00c40498bae 0x21bc3b587711752 0x23243d881950bae) (w 0x1260248720814b 0x812007c013001d 0xc10240c5816e 0xd208fc0c5036e))) (q (q (w 0x9540ed861300e6 0xadc43e4035895e 0x27c5a68713006a 0xbbc0fe825d03ba) (w 0x1c4035800f016e 0xe201ac4af044a 0xd40db82bb10c2 0x1ac00784af023e)) (q (w 0x3c0628742806b 0x1140d08042818b 0x1ec43a0833b0a5a 0x21bc15186611192) (w 0xf400587490bae 0x2dec1d081488087 0x10c3a8805d0676 0xa8c330867900be)))) (q (q (q (w 0x62021c5830e92 0x1d5c150833b008a 0x198446487b10086 0x1d242eb886f0546) (w 0x40c005c03d0016 0x349c5bd40198b62 0x6400580438ea6 0x4c3a485830cf2)) (q (w 0x1446881c08017 0xe0198003052a 0x3c005874b03c2 0x1e4a005c0c5006a) (w 0x654142808305f6 0x30bc3a780130342 0x2c3ad875d0caa 0x23242eb87b110de))) (q (q (w 0x2032005c035018a 0x6614d80e5035a 0x19e43a683ab0dd9 0x660a080190b06) (w 0x1d22019c27901e5 0xec62b40198032 0xd602680e5014e 0x12e41ec8569004d)) (q (w 0x134419a82f708a6 0x152c0568b9f02e2 0x160c36786790ee2 0x175c3cc82a30ce2) (w 0x5fa013c791072a 0xa6c14b8223009e 0x24c027c009008b 0x185c1ca841f004e))))))) (q (q (q (q (q (q (w 0x9e0a088a10f22 0x176049829b0235 0x17e14d80311019 0x5043b28d27004d) (w 0x2c0ac80130032 0x1f340b84027801e 0x1740044083815a 0xec4066805d84b6)) (q (w 0x3492053c1411142 0x3cc022821f0b4a 0x39c08a80090526 0x1ec40a0813702a2) (w 0x97402f80731192 0x20a049c8a10126 0x11402e40838956 0x20c3b586a9083e))) (q (q (w 0x175c3cc80a70126 0x640a088a102b2 0x87c07c8d248033 0x45414980f30302) (w 0x1ec409b815101ce 0x9a022c0731192 0x3c00580130032 0x39c15f40198e86)) (q (w 0x45407540278882 0x176073828f0882 0x52c15f83031451 0x66400d80ff04d2) (w 0x17c02e82031416 0x6e06c81590536 0x3640bf812503ad 0x6e14d82970036)))) (q (q (q (w 0x21c01286b1029d 0x160c35587590dca 0x18417d80a480bb 0x12ac02e83a11662) (w 0x19e402185d710de 0x2a409540438b06 0x1d2400d80430ea2 0x3c00581590032)) (q (w 0x11414880b08037 0x58402f828f0396 0x45408c841f0e22 0x1d4c3ac80250d52) (w 0x504086830f0ea2 0x13a012c1590006 0x1341ca841f047a 0x349c37a87910c2e))) (q (q (w 0xcb414240438282 0x692022c33b0956 0x1dac35488db083e 0x10c19d81a1008a) (w 0x1ec4012808d032a 0x21bc15186611192 0x50408681590bae 0x3c005801b0006)) (q (w 0x65402240038032 0x175c2ff866110de 0x30bc3a782a30342 0x4c001875b0eba) (w 0x32c2001c1590032 0x2c8c12a831105ce 0x1ac038804704b2 0x22940e9400b895e))))) (q (q (q (q (w 0x3641dd8351038a 0xc06c8802801f 0x12144568b9e8033 0x6e1ef84050266) (w 0x1e6411b82f7015d 0x6fc025802d0bae 0x184c12f83da804b 0xa4012807302a6)) (q (w 0x1d2415185ff0096 0x2c0a081bf0006 0xec3fd40258006 0xeec031821d0ac6) (w 0x504001800b004a 0xa61ed870a804b 0x175c43781bf0851 0x96001800b004a))) (q (q (w 0x17fc0a986130051 0xa9415740298546 0xbe126802e805b 0x11b4169803b81e6) (w 0xc00580250482 0x221420f806e8087 0x1241dd823511f2 0x10c0a0811111a2)) (q (w 0xc00580250e96 0x5c2012c2b50017 0x2eba021c0950616 0x2fc1254049819e) (w 0x99c135822714a2 0x91c01682748097 0x4540ac81ed005b 0xa027c0250016)))) (q (q (q (w 0x11c0bd405d8482 0x2942030c05d009e 0x23441ed81a30216 0xa644038c570702) (w 0xc220815100e6 0x18415185ff022a 0x2e0058025009e 0x4bc57984770485)) (q (w 0x95a012c15d013e 0x2a027c15700ea 0x172c0b4400b8026 0xe41008061870a) (w 0x12c03080248073 0xd24451853b0072 0x2c9c112804704aa 0x2c03580710a36))) (q (q (w 0x5ba012c4af0006 0x96c3f583bd0f1e 0x7dc17983f5124e 0x28541fe85890802) (w 0x10d45e78357124a 0x91c018810f01f6 0xc00580191006 0x2f3c07383588073)) (q (w 0xb40398137086a 0x2c00180190072 0x86c1144019804a 0xfd44924039838e) (w 0x10d40e382290072 0x278419181b48073 0xe4190892705e2 0x1a5c0944039886a)))))) (q (q (q (q (q (w 0x9404e80190282 0x45421a80268033 0x9e00c800b0006 0x249c016838702c9) (w 0x24941fe807f0092 0xe421a8bcf1006 0xc0128019004e 0x6c3f540198016)) (q (w 0x5fc12d810f01ae 0xcc0bf4025843a 0x5cc1f983e10dc2 0x9401680730a8a) (w 0x128a012c1590006 0x840128bc917ee 0x10c3fd808903aa 0x10d45e789270822))) (q (q (w 0x144048824700aa 0x6400580030776 0x178408380048043 0x169c467855d05ce) (w 0x24fc46b83cd07ea 0x10d44f287fb0642 0xc00580190282 0x2c1a380058042)) (q (w 0x409440198006 0x11c02785d710de 0xc00580050032 0x1c3c070874c8003) (w 0x7a2002c7470e82 0x11b2005c0d901be 0x36c069401985a6 0x64411082ab0036)))) (q (q (q (w 0x47416e80fd0ab6 0x2dc12d81070006 0x640f4810f0002 0x405b81590016) (w 0x2dc00580190076 0xa005c1590002 0x9ec0bf40219006 0xb7400d819101a6)) (q (w 0x1cc22081f501ce 0x43c12d86130232 0x2dc0018031020e 0x2c010870f02b2) (w 0x64079400b8002 0x2c017801981b2 0x2e0ac802101b2 0x2c200dc05f0001))) (q (q (w 0x128c0b28291070e 0x28545d789270b12 0x4245e7892507fa 0x860018141086a) (w 0x2e00980010016 0xb74007822100c5 0x2dc083825d0006 0x1034149400f8002)) (q (w 0x20940318885043e 0x6bc0e080eb01b2 0x3c15b82350aca 0xc1dd800103fe) (w 0x2f3c04b8410801f 0x28401a83bb086a 0x2c00780010006 0x1740bd400b82b2))))) (q (q (q (q (w 0x112007c1590016 0x1d0419d81950342 0x19842ff87450e8e 0x962eb886f0546) (w 0x3c02781590016 0x3e15a800b8006 0x24137839510a9 0x405b827f045a)) (q (w 0x1e5420f8172804f 0x2c01380c7019e 0x1d2c2c186ab00ba 0x21bc02e8129001e) (w 0x92007c1590bae 0x9040a8807300c6 0x2c08a82a30bfe 0xc0ac800f009e))) (q (q (w 0x4a40008021001f 0x56412085d710de 0x1cc08d40218006 0x45415185ff02a2) (w 0x84027801b0536 0x4001800b001e 0xe25887a08003 0x2005c0010416)) (q (w 0x1d1a007c4b10f42 0x504236401b97c6 0x1d32010c20b05a6 0x963a387410312) (w 0x1d2401080b901b2 0x2e105800b037e 0x82c005801901d5 0x2c08780a08017)))) (q (q (q (w 0x8ec12c817e8033 0x2d3c27c402181b2 0x56400584b10002 0x8da005c0190506) (w 0x1c41848b050442 0x6600080710962 0xa9a013c8d11539 0xf5c3f5402d8216)) (q (w 0x1d0419d832f11b6 0xb43a3874d0e86 0x504013817f01b6 0x96c00580310032) (w 0x1c4258800105ae 0x1c3c08c8004805b 0x640a0802d005f 0xb5c12d402d80e2))) (q (q (w 0x12c4013817f00ca 0xb401880010016 0x44a013c0710282 0x5fc1928287098e) (w 0x96411c80d10192 0x2c17e806b0416 0x11aa016c0270002 0xbf43a582d3042a)) (q (w 0xbf401080f30002 0xce01380010016 0x4ec1dd8afb00cd 0x416b85a10d06) (w 0x2643238336806b 0x1c06187bf02e6 0x12040bf83110336 0xe600082fd04ca)))))))) (q (q (q (q (q (q (w 0x1bb43a081630e85 0xee02b87470e9a 0x42c39083db03e5 0xe403280090076) (w 0x45c12682fd0042 0x9c050803505ae 0xb425880330002 0x8401a802f0016)) (q (w 0xb401984b105fa 0x2e000800b004e 0x5640074021856a 0xb5c0ee8004801f) (w 0x2c08a8001000b 0x5040ac800f0962 0x4538827e801f 0x3c2d0800b0042))) (q (q (w 0x3e0ac84b10002 0x12c400781410009 0x2c08a800102b2 0x2e13080a0800b) (w 0x1600080370009 0x3e2648b9302c1 0x3c2628407115d 0x77a007c0d307be)) (q (w 0x254a010c4c91726 0x9ec0078021098a 0x1940e88107048a 0x1c425882c302fe) (w 0x3e00280310002 0x5543e48bf30e05 0xa8c15985ff0cc2 0x914014835300e2)))) (q (q (q (w 0x339417b80730132 0x41c00c800f099e 0x5fc12d806503a2 0x1403884b10586) (w 0x12007c0310002 0x4007821d02b6 0x3c0128748801f 0x6fc12d806503a2)) (q (w 0x1c425882c302fe 0x3e0188001000a 0x1c425882d70001 0xd1c14f84328033) (w 0x3c3a48025000a 0x5fc0df81410032 0x1403884b10586 0x3e15a80310002))) (q (q (w 0x661f285430201 0x62010c27301e5 0x3c000823904c2 0x45378004804b) (w 0x9601281590962 0x76411c800d02fd 0x8540d9400d80d6 0xdac02d8174804f)) (q (w 0x10d4036813f028e 0x140b9843d13b2 0x66c24080c3025a 0x9c0bf812d01e6) (w 0x400684b1033e 0xba006c025001e 0x56400680250282 0x3413c8020801b))))) (q (q (q (q (w 0x29c400c400d801e 0x3400081590962 0x5640ee802e8033 0x3600680190282) (w 0x674403800b162d 0x2e000800f001a 0x3dc0cd80c704fd 0x83c0bf8cef035e)) (q (w 0x2840a084b10666 0xc12006c00102b2 0x1e45978839109a 0x3cc08a81dd00f6) (w 0xcac026841f04e6 0x340be82791082 0x12c40de8333033a 0x2c27281590142))) (q (q (w 0xdc00080050282 0x1643a640018002 0x160c36287450e96 0x542002c1410e92) (w 0x4c2005c137002e 0x2c0398b3b03f6 0xa8c2ff800509f6 0x3600087210e8a)) (q (w 0x3b4380843d02c1 0xbdc0af813d01ce 0x1d1c0f287ab09ae 0x8cc0c586ed001a) (w 0x16c400287450e42 0x1d2400085d70f32 0x8bc4628176801b 0x192431787970462)))) (q (q (q (w 0x316c07a400f8316 0x3144310800f037e 0x7ec0b683350342 0x1bb40398b3b00fa) (w 0x12bc3a282330016 0xa8c2ff806b09f6 0x98c09a400f8e42 0x135426b81c9027a)) (q (w 0x7940c58c6f0d5a 0x1e643a2874d0e8e 0x27434b87210bae 0x40068749001e) (w 0x194a007c013001b 0x3c4428824f0afa 0x1ab40af813d016a 0x1d1c0f2818b09b6))) (q (q (w 0x1e643a2874b0e42 0x2ac32482a90bae 0x49a00bc0010b62 0x319c347401986ca) (w 0x69c09e81c91926 0x41431d817f02be 0x1c843a382490316 0x1e642d8854b0e8a)) (q (w 0x5c2c980190bae 0x5e00784af0002 0x2e15185ff0015 0x7240e18cad0279) (w 0x12ac356818702be 0x23142eb87990ee2 0x66324862f0316 0x12ac2f9818702ed)))))) (q (q (w 0x2d407881c90386 0x1e6409b87ef0016 0x62c46282a90bae 0x3312010c6490c5e) (w 0x3c40d581c90bea 0x4dc3cd87ef016a 0x62c25d86490552 0x1a42012c5d70f32)) (q (w 0x166418e84e10242 0x160c362818311a6 0x1662013c0f10af2 0x85c10c88510356) (w 0x13c027118a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,1117024664688582863),(2,16644964582),(5,3911173644627768246286),(6,131956831862816),(7,16108011702),(8,58830448975883),(9,33),(11,1139537161777217568),(12,623992506535616636819299754016),(13,13356577745122257289258),(14,1135034113582702624),(15,15503917263),(16,4746653354683151522562576901996558),(17,13356577745130109149258),(18,2609500278248021241536251017621714909687709710),(19,18883422540508457941350593579413783707465103060394705156161542),(21,1693422187489067096),(23,138554170261660),(30,9150666050926625734753),(31,34155733432794977891778583),(32,7261726632733512506316498951528486),(41,12282405043),(49,623996742093032377857737351310),(52,1080943080708104206),(61,136905372786895),(65,7261726632733512488302100442079335),(71,58830852251686),(77,13356577748428913426506),(78,416),(80,250),(81,137451571331226),(93,28110587807869520008265734),(96,13208413754460539248678),(101,136904701649103),(108,2072827),(116,3763460089244259901450),(121,103366039781530),(123,76171514199764861233528982),(133,132506251927705),(139,16845873331),(147,1139543212648317134),(154,2878016373708214689802),(155,2147663886),(160,253),(166,59485386977857125768589656700469043210),(172,235),(176,14497136790),(185,14497235094),(194,31131758528153741401669642),(202,157235464634379),(217,6936795525814429106322),(220,1085491220020101280),(221,16778698906),(230,130307229155533),(242,13208922725544895512623),(243,126456119320623),(255,74962293200719307437891782),(258,1117019163707097185),(260,7969669030369468956686),(277,136901480046764),(288,2072801),(292,15705358435),(296,15237983426389368635409),(297,1992482575180009390086),(315,8486326530504804843567),(318,916151800548456154392152391734),(337,428),(340,3449203),(344,113252852039702),(350,623997044324487282064853745711),(365,8633846428353745231919),(394,8523413689381267243055),(403,1504311684130005039),(407,15033630799),(412,1630429522770616362),(418,1117024664487215270),(425,136904298438801),(544,2147696662),(563,1837537373954220104),(566,1135043461647253564),(580,1666430274995052571),(584,113652235457531251960594505),(625,15053083657681976754216),(660,1116992771535577142),(661,13208350699117684908079),(678,43433863675930),(682,43433863675926),(685,15101190345),(705,413),(731,1711436585663037500),(747,424),(762,224851335921670),(767,3514655),(788,3547439),(791,3449143),(793,3547447),(804,420),(809,128658296438834),(816,3514703),(827,12684591131),(829,544750442739634438176733528204),(843,3416427),(849,58829241442318),(854,58830784872486),(868,3449191),(869,623996742093032377856596476104),(873,68727597662268),(878,7785431122),(972,3481959),(981,128658296061990),(984,3547423),(994,5718706861473148436494),(1060,111230030490288337657126959),(1096,13577366650333239574576),(1102,9150670557827942711496),(1103,1053968768856514614),(1104,13893034119),(1124,432),(1194,4612167947020373565454),(1223,179771359182854),(1225,14020088512500718198876),(1260,16711885004),(1279,108208048433055081739894822),(1285,16711606444),(1301,127558852821199),(1410,127008761307302),(1421,1121528813870399654),(1428,113259361722383),(1437,13824811023),(1479,1121528812594897041),(1487,114363102478478),(1492,1135035757279961163),(1506,927841582420713487),(1523,130304208887976),(1540,138554908500148),(1561,1135043459364593742),(1569,1504245711217672239),(1591,563012083009773610),(1614,932356183070220359),(1640,138544975380512),(1655,1121528813870096557),(1660,1121528812259319953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2498006 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x9243d584910269 0x175c3cc85830d8a 0x1f404285790316 0x18bc00c82890042) (w 0x1d143a5818b0c92 0xd7405d40198002 0x94c13686d30b6e 0x543564021817a)) (q (w 0x5440088021031a 0x1b3c15185ff026e 0x124432482a90ae2 0x160c36285d70f32) (w 0x9b423386d28043 0x18c12985f50e4a 0x1cc040807d178a 0x15c424880bd0042))) (q (q (w 0x227c39685290e52 0x64393827d0e5e 0x192436287990552 0x40ac85830bae) (w 0x27fa014c017001e 0x5cc0b08c0905ee 0x40c580e713b2 0x1d4467c86f2805b)) (q (w 0x92018c08500ee 0xa22005c00b0956 0x1e6402082f3005a 0x62c324862f0bae) (w 0xa22012c00100e6 0x14ac3568317029a 0x1f401287530956 0x152c0c5800b010a)))) (q (q (q (w 0x18bc2eb87990b26 0x792012c0010c92 0x5cc60485a709a2 0x39c0768707087a) (w 0x42eb8799026e 0x1c1a6402d804a 0xbcc1038be70366 0x8fc5c78b9f0ac6)) (q (w 0x1d44379817f077e 0x1cc04280770062 0x5640008025005a 0x1e0078029002e) (w 0xc5c0d585f509c5 0x1ab40478217002a 0x561df8082801f 0x1e00980070e41))) (q (q (w 0x6ea00bc3170269 0x54376402581b2 0x1dc0398b3b0e8e 0x1e642a5800b002b) (w 0x3400c85930bae 0x94000874502b2 0x1e0098721000e 0x1d1c29580170d59)) (q (w 0x1d140c585d70f32 0x11042a6815100fa 0x446487b1022a 0x1e3908159000e) (w 0x1c0421e832702c1 0x415186610e8e 0x56409b80e701da 0x2e0008b3b0e82))))) (q (q (q (q (w 0x37406a82db0365 0x1c3c0b38143028a 0x264c169845b0272 0x1d24380884908da) (w 0x1d3408a874b0e8e 0x3b42c186cf0d56 0xa8c2ff8151026e 0x2c59d87410002)) (q (w 0x2e0ac80010282 0x654189898f05fd 0x12cc5d48c4306f6 0x3c407780010cc2) (w 0x3615185ff026e 0x1d2c3a38579004d 0x18a42c186c50c66 0x5e07880ef1192))) (q (q (w 0x3200cc41f0411 0xaf42a584b3002e 0x17fc09b800102a2 0x1d5a006c4b10546) (w 0x1d4c3ac8c33004e 0x54407780f1001a 0xa8c2ff84b3026e 0x1b1446486330c52)) (q (w 0x12c415e854b0b06 0x1c0058b3b0002 0x2e0ac80010282 0x2c1451581b10629) (w 0x1c00581590962 0x1552003c7210002 0x1d043a183a1007e 0x1c3a005c7490002)))) (q (q (q (w 0x4042835312aa 0xe94128400d8e8e 0x3442486ed0d56 0x4120874d086a) (w 0x1d040ac800b0e8e 0x5e120800a801b 0xb6c079828d0689 0x4e4387816b028a)) (q (w 0x11b44c982d308b6 0x45436780170e9a 0x1d2c2a680690b06 0x43a08b3b0e8e) (w 0x3400581590962 0x160068005000e 0x1d22005c0210db9 0x1f140794005800a))) (q (q (w 0x8b411f81f91652 0x33bc148828d01ee 0xa6c0c0829702fe 0x56425881411636) (w 0x360008005000e 0x1c3a0829d065d 0x93432940178482 0x6040c282930b02)) (q (w 0x39c00880b3001e 0x23242aa854d0c52 0x9243a68a0b03d6 0x2142c987470e8a) (w 0x1d04000854b02b2 0x14003800d002e 0xcec2308018801b 0x1554073874d19a2)))))) (q (q (q (q (w 0x5643a18747010a 0x3a2008c0010282 0x198462187010626 0xcec35181230216) (w 0xbc15882a30a9a 0x2140a084b30e8e 0x1400881590002 0x19dc05140118e82)) (q (w 0x45434b8339037e 0x49c3a3854d013a 0x4257874d01b2 0x92400540178e82) (w 0x5c2bc81590e8e 0xa0459d87450e96 0x440008005000e 0x743a14005801a))) (q (q (w 0x122413b400b8196 0x17fc09b815101ce 0x3632482a90546 0x8343d58c9d1121) (w 0x31bc00680730422 0x26c3a28249066a 0x228400087490016 0x27434b85830d56)) (q (w 0x612005c7470e9a 0x8ac32981eb0b02 0x48c13b800f049a 0x4dc0a880e70166) (w 0x18a415185ff0b26 0x1d143a3874d1192 0x152c03d8745002a 0x56445080010016)))) (q (q (q (w 0x1c00286490d92 0x564001400b8282 0x32001c00b000a 0x904011801b0422) (w 0x1d2412487430182 0x1b243a587470e8a 0xf404e86970c92 0x2c00181590002)) (q (w 0x1c00288a1000e 0x1d2c015874c8007 0x7c515841f09a2 0x1b140ac84b10282) (w 0x36002800b0b06 0x19ea007c2050e85 0x14c08b808b01c6 0x10dc08a82770012))) (q (q (w 0x7340a881b9081a 0x1cc179836b06de 0x28436581ff113a 0x3c1dd80630ab6) (w 0x40f388a10282 0x3415185ff0006 0x56400380050016 0x26)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h107 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2498006 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1113 82),(R u98 Z2163 98),Z3339⟩,⟨(R u15 Z317 15),Z1341,(R Z2380 u109 109),Z3763⟩,⟨(R Z559 u79 79),(R u107 Z1777 107),(R (R Z2721 u55 55) u61 61),(R (R Z3925 u32 32) u96 96)⟩,⟨Z917,Z1985,(R u57 Z2972 57),Z917⟩⟩,⟨⟨(R u65 Z126 65),Z1167,Z2235,Z3524⟩,⟨Z392,(R u92 Z1440 92),(R Z2484 u128 128),Z3810⟩,⟨(R u15 Z632 15),(R u98 Z1827 98),Z2756,(R (R Z4035 u32 32) u96 96)⟩,⟨(R Z966 u81 81),Z2019,(R u92 Z3112 92),(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),Z1227,Z2262,Z3613⟩,⟨(R u65 Z437 65),Z1482,Z2623,Z3849⟩,⟨Z719,(R Z1875 u33 33),Z2795,(R (R Z4067 u32 32) u96 96)⟩,⟨Z1025,Z2051,Z3210,Z1025⟩⟩,⟨⟨Z276,Z1267,(R u45 Z2332 45),Z3686⟩,⟨(R Z506 u66 66),Z1535,(R Z2670 u50 50),Z3885⟩,⟨(R u15 Z784 15),(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128),Z4139⟩,⟨Z1069,(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3267 63),Z1069⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1126,(R u107 Z2200 107),Z3427⟩,⟨Z329,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2435,Z3787⟩,⟨(R u92 Z597 92),(R u107 Z1789 107),Z2732,Z3939⟩,⟨Z934,Z1993,Z3007,Z934⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1180 u95 95) u119 119),Z2242,Z3543⟩,⟨Z402,(R (R u92 Z1445 92) u96 96),Z2488,Z3823⟩,⟨(R u45 Z638 45),(R u98 Z1837 98),Z2767,Z4045⟩,⟨(R u18 Z974 18),Z2028,(R u127 Z3152 127),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1233 u96 96),Z2275,Z3635⟩,⟨(R u65 Z446 65),(R Z1494 u95 95),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z723,Z1894,(R Z2805 u114 114),(R (R Z4075 u32 32) u96 96)⟩,⟨Z1039,Z2055,Z3220,Z1039⟩⟩,⟨⟨Z287,(R (R Z1287 u81 81) u121 121),Z2343,Z3733⟩,⟨(R u15 Z513 15),(R Z1548 u96 96),Z2680,Z3901⟩,⟨Z816,(R u98 Z1944 98),(R u57 Z2920 57),Z4156⟩,⟨(R Z1074 u81 81),(R u34 Z2125 34),Z3317,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1141,(R u107 Z2214 107),Z3464⟩,⟨Z336,(R u92 Z1375 92),Z2450,Z3799⟩,⟨(R u92 Z611 92),Z1799,Z2746,Z3949⟩,⟨Z948,(R Z2009 u119 119),(R (R Z3016 u114 114) u121 121),Z948⟩⟩,⟨⟨Z184,Z1189,(R u107 Z2253 107),Z3577⟩,⟨Z406,Z1455,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3831⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1841 98),(R Z2779 u50 50),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u82 Z1000 82),Z2040,Z3177,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u57 Z1242 57),(R u45 Z2294 45),Z3644⟩,⟨(R u65 Z452 65),(R Z1499 u95 95),Z2647,Z3874⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1905,(R Z2881 u55 55),Z4108⟩,⟨Z1051,Z2059,(R Z3226 u128 128),Z1051⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1306 18),Z2368,Z3739⟩,⟨(R u15 Z529 15),(R u98 Z1736 98),Z2691,Z3909⟩,⟨(R (R Z826 u79 79) u96 96),Z1955,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4161⟩,⟨(R u18 Z1083 18),(R u98 Z2145 98),Z3323,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1155 u31 31) u55 55),(R (R u107 Z2220 107) u123 123),Z3495⟩,⟨(R Z348 u79 79),(R u92 Z1428 92),(R Z2459 u47 47),Z3805⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z1810 34),(R Z2750 u119 119),Z3959⟩,⟨Z960,Z2014,(R (R Z3093 u28 28) u59 59),Z960⟩⟩,⟨⟨(R Z190 u66 66),Z1214,(R u107 Z2257 107),Z3595⟩,⟨(R u1 Z423 1),(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨Z681,(R u45 Z1860 45),Z2787,Z4060⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2044,(R Z3200 u61 61),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z238 65),(R u57 Z1254 57),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3680⟩,⟨Z489,(R Z1526 u32 32),Z2655,Z3881⟩,⟨(R u15 Z778 15),(R u34 Z1916 34),Z2898,Z4113⟩,⟨Z1058,(R u57 (R u45 Z2070 45) 57),(R u127 Z3255 127),Z1058⟩⟩,⟨⟨(R u15 Z309 15),(R u92 (R u82 Z1325 82) 92),Z2374,Z3758⟩,⟨(R u107 Z547 107),Z1752,(R Z2699 u114 114),Z3916⟩,⟨(R u82 Z906 82),(R (R Z1979 u47 47) u55 55),(R u57 Z2966 57),(R u82 Z906 82)⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3331,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1115 82),Z2166,Z3341⟩,⟨(R u15 Z318 15),Z1355,(R u127 (R u107 Z2414 107) 127),Z3764⟩,⟨Z565,Z1778,(R (R Z2722 u55 55) u61 61),Z3928⟩,⟨Z922,Z1986,(R Z2991 u50 50),Z922⟩⟩,⟨⟨(R u65 Z127 65),(R Z1176 u95 95),Z2236,Z3536⟩,⟨Z399,(R (R u92 Z1441 92) u96 96),(R Z2485 u128 128),Z3813⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1828 98),Z2757,Z4038⟩,⟨(R Z967 u81 81),Z2020,(R u92 Z3113 92),(R Z967 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1229 u96 96),Z2266,Z3620⟩,⟨(R u65 Z440 65),Z1490,Z2624,Z3854⟩,⟨Z720,Z1881,(R Z2801 u114 114),(R (R Z4070 u32 32) u96 96)⟩,⟨Z1027,Z2052,Z3211,Z1027⟩⟩,⟨⟨Z277,Z1273,(R u45 Z2333 45),Z3688⟩,⟨(R Z509 u66 66),Z1536,(R Z2673 u50 50),Z3886⟩,⟨(R u15 Z786 15),(R u98 Z1937 98),(R (R Z2909 u119 119) u128 128),Z4140⟩,⟨(R Z1070 u81 81),Z2117,(R u63 Z3269 63),(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨Z88,Z1129,(R u107 Z2201 107),Z3460⟩,⟨Z330,(R (R Z1367 u31 31) u59 59),Z2446,Z3789⟩,⟨(R u92 Z599 92),(R u107 Z1790 107),Z2735,Z3944⟩,⟨Z935,(R Z2005 u119 119),Z3010,Z935⟩⟩,⟨⟨Z139,(R (R Z1181 u95 95) u119 119),(R Z2245 u43 43),Z3559⟩,⟨Z403,(R (R u92 Z1446 92) u96 96),(R u57 Z2499 57),Z3826⟩,⟨Z650,(R u98 Z1838 98),Z2768,Z4046⟩,⟨(R u18 Z983 18),Z2031,(R u127 Z3154 127),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1234 u96 96),(R u45 Z2281 45),Z3639⟩,⟨(R u65 Z447 65),(R Z1495 u95 95),(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R u15 Z729 15),(R (R Z1900 u97 97) u109 109),Z2859,(R (R Z4077 u32 32) u96 96)⟩,⟨Z1043,Z2056,Z3223,Z1043⟩⟩,⟨⟨Z288,Z1288,Z2345,Z3735⟩,⟨(R u15 Z517 15),(R Z1552 u96 96),Z2681,Z3902⟩,⟨Z818,(R u98 Z1948 98),(R u57 Z2922 57),Z4157⟩,⟨Z1076,(R u34 Z2128 34),Z3318,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1151 u31 31) u55 55),(R (R u107 Z2217 107) u123 123),Z3465⟩,⟨Z342,(R (R Z1393 u95 95) u123 123),Z2453,Z3800⟩,⟨Z613,(R u34 Z1800 34),(R Z2747 u119 119),Z3952⟩,⟨Z949,(R Z2010 u119 119),Z3071,Z949⟩⟩,⟨⟨Z185,Z1192,(R u107 Z2254 107),Z3579⟩,⟨(R u1 Z417 1),Z1464,Z2594,Z3835⟩,⟨(R (R Z668 u79 79) u109 109),Z1850,Z2781,Z4053⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2041,Z3194,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z232 65),(R u57 Z1245 57),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3651⟩,⟨Z455,Z1500,Z2652,Z3875⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z1906 34),(R Z2883 u55 55),Z4109⟩,⟨Z1052,Z2060,(R Z3227 u128 128),Z1052⟩⟩,⟨⟨Z300,(R u92 (R u82 Z1316 82) 92),Z2369,Z3741⟩,⟨(R Z536 u43 43),(R u98 Z1739 98),Z2692,Z3912⟩,⟨(R (R Z827 u79 79) u96 96),Z1958,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4163⟩,⟨(R u18 Z1087 18),(R u98 Z2148 98),Z3325,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1156,(R (R u107 Z2221 107) u123 123),Z3496⟩,⟨(R Z352 u79 79),(R u92 Z1429 92),(R Z2460 u47 47),Z3806⟩,⟨(R u45 Z628 45),(R u34 Z1811 34),(R Z2752 u119 119),Z3960⟩,⟨Z961,Z2016,(R (R Z3094 u28 28) u59 59),Z961⟩⟩,⟨⟨(R Z191 u66 66),Z1215,(R u107 Z2258 107),Z3596⟩,⟨(R u1 Z424 1),(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨Z701,(R u45 Z1866 45),Z2788,Z4061⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2045,(R Z3201 u61 61),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1256 u17 17),Z2329,Z3682⟩,⟨Z491,Z1532,Z2656,Z3882⟩,⟨(R u15 Z779 15),(R u34 Z1917 34),Z2901,Z4135⟩,⟨Z1063,(R u57 Z2074 57),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z1063⟩⟩,⟨⟨Z310,(R u92 (R u82 Z1328 82) 92),Z2375,Z3759⟩,⟨(R u107 Z548 107),Z1765,Z2700,Z3917⟩,⟨(R u82 Z907 82),(R (R Z1982 u47 47) u55 55),(R u57 Z2968 57),(R u82 Z907 82)⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),Z3333,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1119 82),(R u107 Z2197 107),Z3382⟩,⟨(R u15 Z320 15),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u127 Z2416 127),Z3774⟩,⟨(R u92 Z594 92),(R u107 Z1780 107),(R (R Z2724 u55 55) u61 61),Z3931⟩,⟨Z924,Z1988,Z3003,Z924⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1177 u95 95) u119 119),Z2240,Z3540⟩,⟨Z400,(R (R u92 Z1442 92) u96 96),(R Z2486 u128 128),Z3816⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1829 98),Z2761,Z4041⟩,⟨(R Z969 u81 81),Z2021,(R u92 Z3117 92),(R Z969 u81 81)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1230 u96 96),Z2267,Z3632⟩,⟨(R u65 Z441 65),Z1491,Z2630,Z3858⟩,⟨Z721,Z1882,(R Z2802 u114 114),(R (R Z4073 u32 32) u96 96)⟩,⟨Z1032,Z2053,Z3212,Z1032⟩⟩,⟨⟨Z281,(R (R Z1285 u81 81) u121 121),(R u45 Z2339 45),Z3690⟩,⟨(R Z510 u66 66),Z1545,Z2678,Z3895⟩,⟨Z790,(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128),Z4153⟩,⟨(R Z1071 u81 81),(R u34 Z2119 34),(R u63 Z3270 63),(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1132,(R u107 Z2205 107),Z3462⟩,⟨Z332,(R u92 Z1369 92),Z2448,Z3791⟩,⟨Z606,(R u107 Z1792 107),Z2736,Z3945⟩,⟨Z936,(R Z2007 u119 119),(R (R Z3013 u114 114) u121 121),Z936⟩⟩,⟨⟨Z172,Z1182,(R u107 Z2250 107),Z3574⟩,⟨Z404,Z1447,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3829⟩,⟨Z652,(R u98 Z1839 98),(R Z2776 u50 50),Z4048⟩,⟨(R u82 Z997 82),Z2034,(R u127 Z3165 127),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1235,(R u45 Z2283 45),Z3641⟩,⟨(R u65 Z449 65),(R Z1496 u95 95),(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨(R u15 Z735 15),(R (R Z1903 u97 97) u109 109),Z2872,(R (R Z4078 u32 32) u96 96)⟩,⟨(R Z1044 u17 17),Z2057,(R Z3224 u128 128),(R Z1044 u17 17)⟩⟩,⟨⟨Z293,(R u18 Z1293 18),Z2355,Z3737⟩,⟨(R u15 Z518 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2682,(R (R Z3903 u32 32) u96 96)⟩,⟨Z821,(R u98 Z1949 98),(R u57 Z2932 57),Z4158⟩,⟨(R u18 Z1077 18),(R u34 Z2131 34),Z3319,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1153 u31 31) u55 55),(R u107 Z2218 107),Z3467⟩,⟨Z345,(R u92 Z1423 92),(R Z2456 u47 47),Z3801⟩,⟨Z618,(R u34 Z1801 34),(R Z2748 u119 119),Z3955⟩,⟨Z950,Z2011,Z3085,Z950⟩⟩,⟨⟨Z186,Z1211,(R u107 Z2255 107),Z3589⟩,⟨(R u1 Z420 1),(R (R Z1469 u31 31) u61 61),Z2598,Z3837⟩,⟨(R (R Z670 u79 79) u109 109),Z1852,Z2782,Z4056⟩,⟨(R u82 Z1008 82),Z2042,(R Z3198 u61 61),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u57 Z1248 57),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3661⟩,⟨Z486,Z1510,Z2653,Z3876⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1910 34),(R Z2884 u55 55),Z4110⟩,⟨Z1053,Z2063,(R Z3229 u128 128),Z1053⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1319 82),Z2370,Z3745⟩,⟨Z541,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2696 u114 114),Z3913⟩,⟨(R (R Z828 u79 79) u96 96),Z1962,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4164⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),Z3327,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1158,(R (R u107 Z2222 107) u123 123),Z3517⟩,⟨Z384,(R u92 Z1430 92),Z2476,Z3808⟩,⟨(R u15 Z630 15),(R u34 Z1813 34),Z2753,(R (R Z4019 u32 32) u96 96)⟩,⟨Z962,Z2017,(R (R Z3096 u28 28) u59 59),Z962⟩⟩,⟨⟨Z194,Z1218,(R u107 Z2259 107),Z3598⟩,⟨(R u1 Z426 1),Z1478,(R (R Z2619 u55 55) u59 59),Z3845⟩,⟨Z715,(R u45 Z1867 45),Z2793,Z4063⟩,⟨(R u82 Z1012 82),Z2046,Z3208,(R u82 Z1012 82)⟩⟩,⟨⟨Z244,Z1262,(R u45 Z2330 45),Z3683⟩,⟨Z497,Z1533,Z2664,Z3883⟩,⟨(R u15 Z781 15),(R u34 Z1922 34),Z2904,Z4136⟩,⟨Z1064,(R u57 (R u45 Z2083 45) 57),(R u63 Z3265 63),Z1064⟩⟩,⟨⟨(R u15 Z314 15),(R u92 (R u82 Z1329 82) 92),(R Z2376 u109 109),Z3760⟩,⟨(R u107 Z554 107),(R (R Z1768 u33 33) u43 43),Z2706,Z3918⟩,⟨(R u82 Z910 82),(R (R Z1983 u47 47) u55 55),(R u57 Z2969 57),(R u82 Z910 82)⟩,⟨(R u82 Z1108 82),(R u98 Z2160 98),Z3335,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1120 82),(R u107 Z2198 107),Z3385⟩,⟨Z323,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u127 (R u107 Z2425 107) 127),Z3786⟩,⟨Z595,(R u107 Z1781 107),(R (R Z2726 u55 55) u61 61),Z3934⟩,⟨Z926,Z1991,Z3004,Z926⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1179 u95 95) u119 119),Z2241,Z3542⟩,⟨Z401,(R (R u92 Z1443 92) u96 96),(R Z2487 u128 128),Z3817⟩,⟨(R u45 Z637 45),(R u98 Z1836 98),Z2762,Z4044⟩,⟨Z970,Z2025,(R (R Z3118 u123 123) u128 128),Z970⟩⟩,⟨⟨(R u1 Z213 1),(R Z1232 u96 96),Z2268,Z3633⟩,⟨(R u65 Z443 65),Z1493,Z2636,Z3860⟩,⟨Z722,Z1888,(R Z2804 u114 114),(R (R Z4074 u32 32) u96 96)⟩,⟨Z1038,Z2054,Z3213,Z1038⟩⟩,⟨⟨Z282,(R (R Z1286 u81 81) u121 121),Z2341,Z3726⟩,⟨Z512,Z1546,Z2679,Z3896⟩,⟨Z814,(R u98 Z1943 98),(R Z2911 u128 128),Z4154⟩,⟨(R Z1072 u81 81),(R u34 Z2122 34),(R u63 Z3272 63),(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1135,(R u107 Z2211 107),Z3463⟩,⟨Z333,(R u92 Z1370 92),Z2449,Z3793⟩,⟨(R u92 Z608 92),(R Z1795 u97 97),Z2743,(R (R Z3946 u32 32) u96 96)⟩,⟨Z937,(R Z2008 u119 119),(R (R Z3015 u114 114) u121 121),Z937⟩⟩,⟨⟨Z176,Z1186,(R u107 Z2252 107),Z3575⟩,⟨Z405,Z1452,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3830⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1840 98),(R Z2778 u50 50),Z4049⟩,⟨(R u92 (R u82 Z998 82) 92),Z2039,(R (R Z3175 u109 109) u121 121),(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z227 65),(R u57 Z1239 57),(R u45 Z2285 45),Z3642⟩,⟨(R u65 Z450 65),(R Z1497 u95 95),(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z1904 u97 97) u109 109),(R Z2880 u55 55),Z4105⟩,⟨(R Z1048 u17 17),Z2058,(R Z3225 u128 128),(R Z1048 u17 17)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1297 18),Z2367,Z3738⟩,⟨(R u15 Z524 15),(R u98 Z1735 98),Z2690,Z3906⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1950 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4160⟩,⟨(R u18 Z1081 18),(R u34 Z2134 34),Z3321,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1154 u31 31) u55 55),(R (R u107 Z2219 107) u123 123),Z3488⟩,⟨(R Z347 u79 79),(R u92 Z1424 92),(R Z2458 u47 47),Z3803⟩,⟨(R u15 Z621 15),(R u34 Z1802 34),(R Z2749 u119 119),Z3956⟩,⟨Z952,Z2013,(R Z3092 u59 59),Z952⟩⟩,⟨⟨(R Z188 u66 66),Z1212,(R u107 Z2256 107),Z3591⟩,⟨(R u1 Z421 1),(R (R Z1470 u31 31) u61 61),Z2604,Z3840⟩,⟨Z671,(R u45 Z1854 45),Z2783,Z4059⟩,⟨(R u82 Z1009 82),Z2043,(R Z3199 u61 61),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u57 Z1251 57),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3670⟩,⟨Z488,Z1520,Z2654,Z3880⟩,⟨Z777,(R u34 Z1911 34),Z2897,Z4112⟩,⟨Z1057,Z2064,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1057⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1323 82),Z2371,Z3756⟩,⟨(R u107 Z542 107),Z1746,(R Z2697 u114 114),Z3914⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1965,Z2965,Z4167⟩,⟨(R u18 Z1094 18),(R u98 Z2152 98),Z3328,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1161,Z2223,Z3521⟩,⟨Z387,(R u92 Z1436 92),(R Z2482 u128 128),Z3809⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1826 98),Z2755,Z4034⟩,⟨(R Z964 u81 81),Z2018,Z3111,(R Z964 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),Z1224,Z2261,Z3603⟩,⟨(R u65 Z434 65),Z1480,(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z718,(R u45 Z1872 45),Z2794,Z4064⟩,⟨Z1023,Z2047,Z3209,Z1023⟩⟩,⟨⟨Z275,Z1264,(R u45 Z2331 45),Z3684⟩,⟨Z498,Z1534,Z2665,Z3884⟩,⟨(R u15 Z782 15),(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),Z4137⟩,⟨Z1065,(R u107 Z2094 107),(R u63 Z3266 63),Z1065⟩⟩,⟨⟨(R u15 Z315 15),(R u82 Z1332 82),(R Z2377 u109 109),Z3762⟩,⟨(R u107 Z558 107),(R (R Z1770 u33 33) u43 43),Z2710,Z3924⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1984 u47 47) u55 55),(R u57 Z2971 57),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),Z3337,(R u82 Z1109 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
