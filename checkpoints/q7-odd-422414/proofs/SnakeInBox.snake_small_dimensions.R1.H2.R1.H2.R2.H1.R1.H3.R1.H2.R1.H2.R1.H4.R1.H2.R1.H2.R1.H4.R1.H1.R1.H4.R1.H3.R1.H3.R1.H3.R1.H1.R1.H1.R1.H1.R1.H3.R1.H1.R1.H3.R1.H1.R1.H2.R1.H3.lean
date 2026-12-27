import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2500204 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 100066027552796) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1044936279962468488) (lf 44535523139655) (lf 203416228479026)) (node (node (lf 3154239495) (lf 15369453626) (lf 3154239495) (lf 3154239495)) (lf 1466419) (lf 6241820755) (lf 3227907)) (node (lf 118207768879239) (lf 833265998702641304) (lf 9150593986187843240088) (lf 3547567)) (node (lf 270353) (lf 125358554317000) (lf 66528037642281) (lf 3457393))) (node (node (node (lf 11208302727) (lf 12482723875) (lf 11208302727) (lf 11208302727)) (lf 102816082649227) (lf 113813011087502) (lf 1117027413064843444)) (node (node (lf 79724190736521) (lf 15369617486) (lf 79724190736521) (lf 79724190736521)) (lf 3825639475) (lf 52232641470535) (lf 3490077)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 12839366271999003951132) (lf 3457359)) (node (lf 123156108083344) (lf 117661167575174) (lf 129758144315562) (lf 3187075))) (node (node (node (lf 900812294115631238) (lf 16643981347) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 123709085573325) (lf 16712016057)) (node (node (lf 5570453523) (lf 136354475212896) (lf 5570453523) (lf 5570453523)) (lf 16443220149) (lf 53332287348809) (lf 3244331)) (node (lf 12550627467) (lf 8389107741) (lf 123709622460577) (lf 3342681)) (node (lf 1876137) (lf 15638012041) (lf 132507057873101) (lf 10939924496))) (node (node (node (lf 86321394720907) (lf 102266795671606) (lf 86321394720907) (lf 86321394720907)) (lf 11745443982) (lf 8855446076609906966728) (lf 139104597409980)) (node (lf 1677910035) (lf 3825655849) (lf 119311441764505) (lf 3473719)) (node (lf 1812127759) (lf 466977) (lf 1908965) (lf 3178857)) (node (lf 100617059360903) (lf 1679437) (lf 7584194641) (lf 95667712540696)))) (node (node (node (node (lf 1204363) (lf 117658213859356) (lf 1204363) (lf 1204363)) (lf 58827831877675) (lf 12322848423588720623686) (lf 8121131061)) (node (node (lf 81605370723237347941498886) (lf 138550948364346) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3959857203) (lf 5973385237) (lf 3350935)) (node (lf 963870386017198226) (lf 1116994424494424216) (lf 14161633435) (lf 3260741)) (node (lf 2214830097) (lf 5839069255) (lf 132506789159081) (lf 3391859))) (node (node (node (lf 13355835527) (lf 13825761358) (lf 13355835527) (lf 13355835527)) (lf 6862972516324592599178) (lf 53331750412361) (lf 16644751542)) (node (node (lf 720655664502898824) (lf 138552290541646) (lf 720655664502898824) (lf 720655664502898824)) (lf 3825639445) (lf 12617996333166656798742) (lf 3473695)) (node (lf 1946378259) (lf 1548349) (lf 794719) (lf 3211601)) (node (lf 417827) (lf 7047028807) (lf 68727060930667) (lf 3416479))) (node (node (node (lf 2885804043) (lf 100067235512366) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 132505178595529) (lf 68727329366109)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 31339772796951) (lf 48934106505241) (lf 3440943)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 15101198496) (lf 3318163)) (node (lf 1026919682631073954) (lf 58829174300683) (lf 130307900154029) (lf 9664225296))) (node (node (node (lf 918828892453707914) (lf 123157516910646) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583686701) (lf 1728595) (lf 8658067569)) (node (lf 47832447000599) (lf 66524279136281) (lf 136903762043081) (lf 3359035)) (node (lf 1288081172622163990) (lf 614467) (lf 7047241767) (lf 3359083)) (node (lf 1384489) (lf 6241787981) (lf 132506990739664) (lf 113259898847256)))) (node (node (node (node (lf 1105927) (lf 128653330300956) (lf 1105927) (lf 1105927)) (lf 58827831861259) (lf 114912858300615) (lf 68727597867061)) (node (node (lf 113809185431687) (lf 1876035) (lf 113809185431687) (lf 113809185431687)) (lf 3691405331) (lf 14295916693) (lf 3514795)) (node (lf 88520954929301) (lf 32439015923739) (lf 1654938) (lf 3211591)) (node (lf 6509830161) (lf 5839052807) (lf 59930564976683) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 15033720928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 62127843434513) (lf 66528305946681)) (node (node (lf 936836693155233928) (lf 128657222615126) (lf 936836693155233928) (lf 936836693155233928)) (lf 12416622771) (lf 14564384967) (lf 3195173)) (node (lf 3959644171) (lf 8389107771) (lf 1843297) (lf 3293523)) (node (lf 1466531) (lf 14027399367) (lf 68726792478765) (lf 3408255))) (node (node (node (lf 5033517067) (lf 117659421818926) (lf 5033517067) (lf 5033517067)) (lf 3154468879) (lf 132505178595473) (lf 14020102025498824769596)) (node (node (lf 7748434236364146507923) (lf 16912449637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501730326) (lf 66526426865689) (lf 3162419)) (node (lf 846764701413228692) (lf 139100905906333) (lf 876643) (lf 3490145)) (node (lf 30239724199943) (lf 129206509478091) (lf 139104127393965) (lf 9664503824))) (node (node (node (lf 1140973575) (lf 131953610063926) (lf 1140973575) (lf 1140973575)) (lf 925743) (lf 12470386349580669698066) (lf 8658034785)) (node (lf 3691175943) (lf 8120639513) (lf 123709622493337) (lf 3506491)) (node (lf 1318945) (lf 696397) (lf 196819561267238) (lf 3539307)) (node (lf 466985) (lf 14027432139) (lf 132506990739664) (lf 15369175064)))) (node (node (node (node (lf 2617434119) (lf 11677319203) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 114363102478534) (lf 139104933028021)) (node (node (lf 783705509597364358) (lf 16912449603) (lf 783705509597364358) (lf 783705509597364358)) (lf 102816619585683) (lf 1761367) (lf 3211543)) (node (lf 119309428007061) (lf 1414162721943142426) (lf 68725987057741) (lf 3342667)) (node (lf 123705863905425) (lf 118210990497927) (lf 1630361895557480490) (lf 3424633))) (node (node (node (lf 110511187370119) (lf 15704342563) (lf 110511187370119) (lf 110511187370119)) (lf 499757) (lf 53331750363153) (lf 13872528070710125068344)) (node (node (lf 3422740499) (lf 15033213024) (lf 3422740499) (lf 3422740499)) (lf 12685090997) (lf 972895731106496662) (lf 3326245)) (node (lf 102814874558603) (lf 4094074909) (lf 106390194929471084095537232) (lf 3473751)) (node (lf 1417379) (lf 15638077641) (lf 110016382146554406048989228) (lf 3539327))) (node (node (node (lf 13624270987) (lf 128654538260526) (lf 13624270987) (lf 13624270987)) (lf 96218744414351) (lf 132506252353737) (lf 139104597409980)) (node (node (lf 117108525703317) (lf 138554169589866) (lf 117108525703317) (lf 117108525703317)) (lf 12282290327) (lf 103971162662587912732344344) (lf 3391797)) (node (lf 2214813719) (lf 499769) (lf 860261) (lf 3408231)) (node (lf 88858040197222780681601030) (lf 13893197963) (lf 9298240007367613317292) (lf 136349106503696))) (node (node (node (lf 43433863553039) (lf 113262180548666) (lf 43433863553039) (lf 43433863553039)) (lf 335889) (lf 14430134419) (lf 1056865)) (node (lf 84023517546404981246148614) (lf 136901614297257) (lf 136904298930329) (lf 3375425)) (node (lf 6509830173) (lf 1876169) (lf 7584161865) (lf 3342701)) (node (lf 11342766217) (lf 14027432077) (lf 6644457523) (lf 138548666662936))))) (node (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 44535523139599) (lf 2007157)) (node (node (lf 5301723143) (lf 128655343566906) (lf 5301723143) (lf 5301723143)) (lf 32439284441139) (lf 7852433491) (lf 3260675)) (node (lf 118209782161559) (lf 1116994424628740264) (lf 9150562459341049888920) (lf 3178821)) (node (lf 6509830161) (lf 1630279) (lf 108807751488355205353373736) (lf 3482023))) (node (node (node (lf 13355786375) (lf 12483584058) (lf 13355786375) (lf 13355786375)) (lf 129205167055019) (lf 1712209) (lf 2040023)) (node (node (lf 114908697059469) (lf 128656685744206) (lf 114908697059469) (lf 114908697059469)) (lf 4094074931) (lf 47834326425623) (lf 3359007)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 12839492372788570325020) (lf 3490127)) (node (lf 1335331) (lf 1646665) (lf 1062978719843958954) (lf 3219847))) (node (node (node (lf 900812294652502150) (lf 16644333688) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 132505178595533) (lf 136905641238745)) (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (lf 16443154581) (lf 66526963769431) (lf 3260715)) (node (lf 837755303000948874) (lf 95509714816837451367415836) (lf 15101264080) (lf 3244381)) (node (lf 1482925) (lf 8560262142083443769480) (lf 132507057873069) (lf 95667175669776))) (node (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 11745411214) (lf 8265082710607389065360) (lf 1056863)) (node (lf 1677910023) (lf 3825655833) (lf 123709622509769) (lf 3506487)) (node (lf 6375563287) (lf 1056825) (lf 1941733) (lf 3260777)) (node (lf 819750800968704162) (lf 5436448843) (lf 7584161873) (lf 100065759117336)))) (node (node (node (node (lf 1335435) (lf 123155772080156) (lf 1335435) (lf 1335435)) (lf 32438747488267) (lf 12322848423588720623630) (lf 8389566549)) (node (node (lf 96216999387275) (lf 13825065027) (lf 96216999387275) (lf 96216999387275)) (lf 3557187603) (lf 7852499029) (lf 3416479)) (node (lf 963870386017198214) (lf 1531963) (lf 1720522) (lf 3293509)) (node (lf 6509830173) (lf 5839118407) (lf 1080992018976014504) (lf 3424627))) (node (node (node (lf 11208417415) (lf 14362001443) (lf 11208417415) (lf 11208417415)) (lf 8633913991695816810658) (lf 62127843434569) (lf 2039929)) (node (node (lf 7674566190327676371080) (lf 123159664394326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852204085) (lf 12617996332616565440534) (lf 3490079)) (node (lf 1946378251) (lf 4094124085) (lf 6376054863) (lf 3260753)) (node (lf 811043) (lf 5973352521) (lf 62129722712141) (lf 3473789))) (node (node (node (lf 5033287691) (lf 102266258800686) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 114912858284177) (lf 68727329366077)) (node (node (lf 12013756563) (lf 16108003440) (lf 12013756563) (lf 12013756563)) (lf 30239992635415) (lf 66526426882073) (lf 3457327)) (node (lf 103914654638235) (lf 139100906021037) (lf 123709555343520) (lf 3375457)) (node (lf 1368103) (lf 12175202411205714526218) (lf 139104396091597) (lf 113259361976336))) (node (node (node (lf 1171471) (lf 12214640694) (lf 1171471) (lf 1171471)) (lf 385065) (lf 5839167571) (lf 8658067553)) (node (lf 3691175955) (lf 3825639449) (lf 119311441666201) (lf 3391803)) (node (lf 1288081172622163982) (lf 680003) (lf 6644359207) (lf 3391851)) (node (lf 335911) (lf 7315529805) (lf 16175169768) (lf 117657945423896)))) (node (node (node (node (lf 1543626759) (lf 131951865233436) (lf 1543626759) (lf 1543626759)) (lf 90067113590792198824411146) (lf 114912858300559) (lf 66528305913909)) (node (node (lf 113811198713999) (lf 15704342595) (lf 113811198713999) (lf 113811198713999)) (lf 3959840787) (lf 16443449557) (lf 3547567)) (node (lf 101715094462613) (lf 1414163272303001642) (lf 14094516378) (lf 3342663)) (node (lf 88521223381137) (lf 98530627489893313900199942) (lf 1630362445917470794) (lf 3342709))) (node (node (node (lf 84122371432583) (lf 1876003) (lf 84122371432583) (lf 84122371432583)) (lf 368683) (lf 62128917192781) (lf 66527500640313)) (node (node (lf 936836693155217544) (lf 131955757547606) (lf 936836693155217544) (lf 936836693155217544)) (lf 12685058227) (lf 14430134471) (lf 3227941)) (node (lf 10404224881745549475850) (lf 33539064504349) (lf 53332555800657) (lf 3359063)) (node (lf 1859747) (lf 14564270279) (lf 59930564993069) (lf 3441023))) (node (node (node (lf 13624254603) (lf 123156980039726) (lf 13624254603) (lf 13624254603)) (lf 3154436111) (lf 132506252353741) (lf 14020102025498287898684)) (node (node (lf 46732801122323) (lf 16913309820) (lf 46732801122323) (lf 46732801122323)) (lf 1396146124410372118) (lf 66526963769417) (lf 3277107)) (node (lf 846764701413228684) (lf 851282596235411612) (lf 15302680738) (lf 3514795)) (node (lf 3691372583) (lf 15772262603) (lf 9298240007368016167116) (lf 15369109520))) (node (node (node (lf 43431850270727) (lf 136351656640566) (lf 43431850270727) (lf 43431850270727)) (lf 7583686673) (lf 14430150867) (lf 1056889)) (node (lf 5838659591) (lf 94300641405253634983526424) (lf 136903762026649) (lf 3522875)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 196819158614054) (lf 3178861)) (node (lf 860201) (lf 15906480331) (lf 7852548179) (lf 128653061865496)))) (node (node (node (node (lf 4764917767) (lf 11678277678) (lf 4764917767) (lf 4764917767)) (lf 129204361732267) (lf 936862535504150670) (lf 139104664330421)) (node (node (lf 927820697673220230) (lf 117661569302606) (lf 927820697673220230) (lf 927820697673220230)) (lf 819754100241744018) (lf 48934106587207) (lf 3277079)) (node (lf 6789122479188201341064) (lf 103916399648939) (lf 53332555702301) (lf 3359055)) (node (lf 88521156264080) (lf 118211393151111) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 15704809578) (lf 92919001391241) (lf 92919001391241)) (lf 368653) (lf 62128917192721) (lf 13872528070709319761976)) (node (node (lf 5570224147) (lf 15369764960) (lf 5570224147) (lf 5570224147)) (lf 12416622741) (lf 1777753) (lf 3162407)) (node (lf 10537361547) (lf 8389107765) (lf 106390194929471084095537184) (lf 3490135)) (node (lf 1482915) (lf 14027399305) (lf 110016824868412175078228012) (lf 83572547584016))) (node (node (node (lf 11476885643) (lf 131953073193006) (lf 11476885643) (lf 11476885643)) (lf 96218677297294) (lf 123709085524113) (lf 16980541628)) (node (node (lf 810733705035423890) (lf 136355548954736) (lf 810733705035423890) (lf 810733705035423890)) (lf 828762948696850582) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 2214813711) (lf 4094107681) (lf 893029) (lf 3424615)) (node (lf 100617059377319) (lf 129206509461643) (lf 1974385) (lf 138548129792016))) (node (node (node (lf 3154239499) (lf 117660227125306) (lf 3154239499) (lf 3154239499)) (lf 925737) (lf 117661972979858) (lf 3162371)) (node (lf 100615582834835) (lf 136901614297241) (lf 136903761928345) (lf 3408193)) (node (lf 2214797329) (lf 1745101) (lf 8121032777) (lf 3285391)) (node (lf 15637749927) (lf 15906480269) (lf 203417436569682) (lf 10469269532))))) (node (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 44535523106831) (lf 8389599349)) (node (node (lf 43433863536647) (lf 131953878499386) (lf 43433863536647) (lf 43433863536647)) (lf 3691421747) (lf 6241853525) (lf 3293443)) (node (lf 819738705199775878) (lf 1116994424628740248) (lf 9150593986187843141784) (lf 3195205)) (node (lf 794657) (lf 47834058006599) (lf 136905372803273) (lf 3539313))) (node (node (node (lf 10134610055) (lf 1335363) (lf 10134610055) (lf 10134610055)) (lf 129204361715851) (lf 53331750412365) (lf 2039991)) (node (node (lf 114909770817679) (lf 131955220676686) (lf 114909770817679) (lf 114909770817679)) (lf 7852171315) (lf 12617996333166656897094) (lf 3408159)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 6510338135) (lf 3539279)) (node (lf 319523) (lf 5436416071) (lf 129207784521898) (lf 3375485))) (node (node (node (lf 1138699) (lf 16912449571) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 114912858316945) (lf 1121530463204868280)) (node (node (lf 10403111059) (lf 15704342629) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 53332287348761) (lf 3309867)) (node (lf 1286173) (lf 103916399665309) (lf 123709555343520) (lf 3277149)) (node (lf 1876141) (lf 1663051) (lf 139104127639757) (lf 100065222246416))) (node (node (node (lf 112710479126669) (lf 113261912113206) (lf 112710479126669) (lf 112710479126669)) (lf 96218677297294) (lf 8855378520966094717072) (lf 25636634718)) (node (lf 3691192343) (lf 8120639543) (lf 136904298930391) (lf 3522871)) (node (lf 6375563279) (lf 1441222253529727008) (lf 2007269) (lf 3309929)) (node (lf 783718705347707014) (lf 6241755211) (lf 13577380161132188991568) (lf 102264782405656)))) (node (node (node (node (lf 1335443) (lf 10469810204) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 12322848423588720590862) (lf 8389566517)) (node (node (lf 113809185431691) (lf 14362001475) (lf 113809185431691) (lf 113809185431691)) (lf 32439284424723) (lf 14564368595) (lf 3449251)) (node (lf 963870385950048390) (lf 33539064487979) (lf 14094516378) (lf 3342661)) (node (lf 53328528744465) (lf 47834057990151) (lf 1117020815994978472) (lf 3178869))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (lf 8633859947400709554314) (lf 62128917192783) (lf 66528306077785)) (node (node (lf 936828446616682632) (lf 14362124374) (lf 936828446616682632) (lf 936828446616682632)) (lf 7852236853) (lf 119311441748167) (lf 3522847)) (node (lf 3959660571) (lf 4094124077) (lf 778327) (lf 3162451)) (node (lf 1368227) (lf 7047094345) (lf 62129722712109) (lf 3359103))) (node (node (node (lf 2885902347) (lf 11677491246) (lf 2885902347) (lf 2885902347)) (lf 1433647) (lf 132506252353743) (lf 14020102025498824900700)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 66526963769429) (lf 3522863)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 123709555343520) (lf 3408225)) (node (lf 3154452519) (lf 12175328511995280900106) (lf 139104396091565) (lf 117657408552976))) (node (node (node (lf 1140973579) (lf 15369420854) (lf 1140973579) (lf 1140973579)) (lf 7583686697) (lf 5704933395) (lf 1056893)) (node (lf 5838659603) (lf 8120639541) (lf 136903762043033) (lf 3440955)) (node (lf 1288081172622131214) (lf 811075) (lf 196819561496646) (lf 3441003)) (node (lf 3825541159) (lf 5436448781) (lf 16175169744) (lf 123155503644696)))) (node (node (node (node (lf 2617368583) (lf 136349911810076) (lf 2617368583) (lf 2617368583)) (lf 90068884478223274941366282) (lf 114912858267791) (lf 112434676557187076642734132)) (node (node (lf 113811198697611) (lf 16107044931) (lf 113811198697611) (lf 113811198697611)) (lf 92484965266054652776169490) (lf 14564368533) (lf 3383707)) (node (lf 101715631349911) (lf 1414163272303001626) (lf 68725987057749) (lf 3162443)) (node (lf 123705863938201) (lf 118211393167559) (lf 1630362445917470762) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 1335397) (lf 92918464454791) (lf 92918464454791)) (lf 4094009387) (lf 53331750395921) (lf 13872528070710125199448)) (node (node (lf 1204243) (lf 136353804124246) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 118211661586583) (lf 3260709)) (node (lf 102814874558611) (lf 68723570860077) (lf 53332555800609) (lf 3408215)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 68727060930637) (lf 3473791))) (node (node (node (lf 10403045515) (lf 11677769774) (lf 10403045515) (lf 10403045515)) (lf 25841409253391) (lf 123709085556881) (lf 139104664527037)) (node (node (lf 86321931657363) (lf 131957099724906) (lf 86321931657363) (lf 86321931657363)) (lf 100617327796375) (lf 53332287234073) (lf 3309875)) (node (lf 846763051944411276) (lf 1135011022429913260) (lf 1876069) (lf 3539297)) (node (lf 3154436103) (lf 13758980235) (lf 8855504637150434525356) (lf 128652524994576))) (node (node (node (lf 3154255887) (lf 138550679928886) (lf 3154255887) (lf 3154255887)) (lf 368657) (lf 118211795902611) (lf 8657969249)) (node (lf 5838921751) (lf 101717107974297) (lf 136904298930377) (lf 3277117)) (node (lf 2214830097) (lf 1679561) (lf 1908841) (lf 3244397)) (node (lf 7046897705) (lf 13758980237) (lf 7852548147) (lf 131951596797976)))) (node (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 102815948431499) (lf 114363102478478) (lf 1135043461982748884)) (node (node (lf 927837190347636870) (lf 123159127523406) (lf 927837190347636870) (lf 927837190347636870)) (lf 837768498751226002) (lf 48934106587159) (lf 3244315)) (node (lf 7969714099905612644488) (lf 103916399583387) (lf 68725987057693) (lf 3408207)) (node (lf 123156108116120) (lf 117661570236615) (lf 129758144512202) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 16107044899) (lf 110511187435657) (lf 110511187435657)) (lf 892973) (lf 101553901283135817486237712) (lf 16712114393)) (node (node (lf 3422773267) (lf 128657893703776) (lf 3422773267) (lf 3422773267)) (lf 16443187381) (lf 53332287348821) (lf 3211559)) (node (lf 12550643867) (lf 4094009373) (lf 106390194929471084095471648) (lf 3539287)) (node (lf 1417385) (lf 15638143177) (lf 110016824881924623227781164) (lf 85771570872336))) (node (node (node (lf 13624369291) (lf 136351119769646) (lf 13624369291) (lf 13624369291)) (lf 11745444006) (lf 132505178546321) (lf 16980476092)) (node (node (lf 954862087250813074) (lf 138554572243056) (lf 954862087250813074) (lf 954862087250813074)) (lf 1515577) (lf 123709622509781) (lf 3408183)) (node (lf 2214780943) (lf 499745) (lf 958565) (lf 3457383)) (node (lf 96218610196615) (lf 15772246155) (lf 62129722695761) (lf 85772107743256))) (node (node (node (lf 5301723147) (lf 123157785346106) (lf 5301723147) (lf 5301723147)) (lf 925713) (lf 1744981) (lf 3187075)) (node (lf 118207768879251) (lf 136901614280857) (lf 9150593986187843240136) (lf 3440961)) (node (lf 270361) (lf 1876173) (lf 8121032745) (lf 3375473)) (node (lf 15637881001) (lf 1062963875027697804) (lf 203417436569650) (lf 10940022812))))) (node (node (node (node (node (lf 1335431) (lf 113260167282716) (lf 1335431) (lf 1335431)) (lf 58827026571307) (lf 43435743043599) (lf 8121131093)) (node (node (lf 5301985295) (lf 136351925076026) (lf 5301985295) (lf 5301985295)) (lf 32439150206995) (lf 7852466261) (lf 3326211)) (node (lf 963853893275631750) (lf 1116994424628641944) (lf 9150593986187708924056) (lf 3227973)) (node (lf 2214830105) (lf 5302198343) (lf 136905372803241) (lf 3359091))) (node (node (node (lf 11208351879) (lf 13825064995) (lf 11208351879) (lf 11208351879)) (lf 129205167022219) (lf 62127843434573) (lf 1761463)) (node (node (lf 114908697043081) (lf 136353267253326) (lf 114908697043081) (lf 114908697043081)) (lf 4094107701) (lf 12617996333166656897046) (lf 3440927)) (node (lf 1269787) (lf 102816283967642) (lf 6510338127) (lf 3178833)) (node (lf 352291) (lf 5973286983) (lf 1941613) (lf 3391869))) (node (node (node (lf 1812062219) (lf 16912769148) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 123709085573321) (lf 2072701)) (node (node (lf 12013723795) (lf 15705350250) (lf 12013723795) (lf 12013723795)) (lf 31339772796967) (lf 66526426882121) (lf 3408175)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 15101264032) (lf 3342685)) (node (lf 1876149) (lf 58829174317131) (lf 139104127639725) (lf 102264245534736))) (node (node (node (lf 918828891648401546) (lf 117659958689846) (lf 918828891648401546) (lf 918828891648401546)) (lf 385069) (lf 8855446076609772716176) (lf 8658067577)) (node (lf 5838675991) (lf 66524279136297) (lf 123709622509721) (lf 3211577)) (node (lf 1288047087359016974) (lf 581699) (lf 7047241799) (lf 3342697)) (node (lf 819747502366670982) (lf 7315497035) (lf 132507057856721) (lf 10201096216)))) (node (node (node (node (lf 89070240874630) (lf 15369207836) (lf 89070240874630) (lf 89070240874630)) (lf 58827026554891) (lf 12322848423038629232654) (lf 68727597867093)) (node (node (lf 96216999387271) (lf 15033172035) (lf 96216999387271) (lf 96216999387271)) (lf 3959873587) (lf 16443416787) (lf 3482023)) (node (lf 1253401) (lf 33539064487963) (lf 1720474) (lf 3162439)) (node (lf 6509830169) (lf 5302181895) (lf 1925227) (lf 3277173))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (lf 8633913990596238000266) (lf 53331750412305) (lf 66528306077753)) (node (node (lf 936836693155233932) (lf 15369683030) (lf 936836693155233932) (lf 936836693155233932)) (lf 93091568025198314593337364) (lf 14564384979) (lf 3178789)) (node (lf 3959644179) (lf 4094124061) (lf 778319) (lf 3277139)) (node (lf 1400995) (lf 7047159881) (lf 68726792478797) (lf 3383707))) (node (node (node (lf 5033385995) (lf 113261375242286) (lf 5033385995) (lf 5033385995)) (lf 3154468903) (lf 123709085573265) (lf 14020102025498824900668)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828630) (lf 53332287332377) (lf 3211569)) (node (lf 720662262378037388) (lf 139100905971869) (lf 1859683) (lf 3440993)) (node (lf 3691323431) (lf 13893214411) (lf 132507057627309) (lf 123154966773776))) (node (node (node (lf 43431850270731) (lf 128655075131446) (lf 43431850270731) (lf 43431850270731)) (lf 385041) (lf 5839151123) (lf 8658034801)) (node (lf 47832446984211) (lf 8120639529) (lf 136904298930389) (lf 3473723)) (node (lf 1288081172219478030) (lf 630857) (lf 196819561496614) (lf 3457387)) (node (lf 7046766631) (lf 7315628109) (lf 16175136976) (lf 10201374744)))) (node (node (node (node (lf 4764852231) (lf 138548935098396) (lf 4764852231) (lf 4764852231)) (lf 90068884532266470469812234) (lf 113813078204559) (lf 139104933028053)) (node (node (lf 113811198697607) (lf 16643981379) (lf 113811198697607) (lf 113811198697607)) (lf 102816619602099) (lf 1098997070630109332) (lf 3244303)) (node (lf 119307280490633) (lf 1414163272302936090) (lf 53332555767837) (lf 3244363)) (node (lf 123705863938193) (lf 113812943986823) (lf 1630362445917274154) (lf 3375481))) (node (node (node (lf 92919001325703) (lf 1876131) (lf 92919001325703) (lf 92919001325703)) (lf 7315234859) (lf 62128917192777) (lf 13872528070710125199416)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 16443154611) (lf 14430134423) (lf 3309861)) (node (lf 10537361555) (lf 68723570860061) (lf 53332287299617) (lf 3424599)) (node (lf 1384611) (lf 14564335817) (lf 68727060930605) (lf 3506559))) (node (node (node (lf 11476787339) (lf 15369355310) (lf 11476787339) (lf 11476787339)) (lf 1360112928808026126) (lf 132505178579089) (lf 16980541676)) (node (node (lf 99516339658901) (lf 136355146301546) (lf 99516339658901) (lf 99516339658901)) (lf 12282388647) (lf 66526963769369) (lf 3326259)) (node (lf 846764701413179532) (lf 1135011022027194524) (lf 827491) (lf 3359079)) (node (lf 3691307015) (lf 15772278987) (lf 9298226494919463764140) (lf 131951059927056))) (node (node (node (lf 5301739535) (lf 12482797626) (lf 5301739535) (lf 5301739535)) (lf 925741) (lf 14295916691) (lf 1056881)) (node (lf 47832446984199) (lf 101717107875993) (lf 123709622395033) (lf 3350935)) (node (lf 270365) (lf 1745097) (lf 8121098345) (lf 3309933)) (node (lf 12416524455) (lf 15906513101) (lf 7852417075) (lf 136349643374616)))) (node (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (lf 129205167038635) (lf 114363102445710) (lf 1135043461982748852)) (node (node (lf 1187857) (lf 13825253454) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 48934106488855) (lf 3293467)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 68725718491165) (lf 3440975)) (node (lf 123156108116112) (lf 113263121064070) (lf 129758144512170) (lf 3539321))) (node (node (node (lf 110512261243017) (lf 16107462768) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 101553901350691461164236816) (lf 16712016089)) (node (node (lf 5570256915) (lf 131956428636256) (lf 5570256915) (lf 5570256915)) (lf 12685058197) (lf 66526426882133) (lf 3162411)) (node (lf 12550627475) (lf 8389107757) (lf 106390194929471083827036192) (lf 3211609)) (node (lf 1482921) (lf 14564270217) (lf 139104396091627) (lf 9663963152))) (node (node (node (lf 13624500363) (lf 138550143057966) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 132506252353681) (lf 139104597409980)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 3825655861) (lf 136903762043093) (lf 3424567)) (node (lf 6375612439) (lf 8657543201) (lf 1876195) (lf 3506535)) (node (lf 100616656707719) (lf 1053955576194228362) (lf 7584194665) (lf 10200834072))) (node (node (node (lf 43433863536651) (lf 12483076154) (lf 43433863536651) (lf 43433863536651)) (lf 11216124825265393434640) (lf 5973385299) (lf 3195139)) (node (lf 100615582834823) (lf 136901614182553) (lf 8265118743802991411352) (lf 3522881)) (node (lf 6509830169) (lf 1876181) (lf 66528037642313) (lf 3441009)) (node (lf 15637749897) (lf 1695823) (lf 203417436438578) (lf 95667980976156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23863e7827310a5 0x1f0a471c55b0b75 0x1022472c27d04e2 0x15b2473c42d0a4e) (w 0x15ba474c36706da 0xe02475c1a50356 0xec420e48ed876e 0x1ebc3ab48ef8842)) (q (w 0x23c63d786a28eaf 0x2302364c79b0d91 0x135c3fa48f38aee 0x107247ac8db117e) (w 0x23e604988f7888a 0x1e6237fc6930dfd 0x23f637e88fb8f36 0x23fe3cc879b0efd))) (q (q (w 0x1d3a275c4eb0701 0x14fa3a7c7990f36 0x24060c287998a52 0x1992481c5770c69) (w 0x1e5a482c6950f5a 0x1ebc3d649078f5e 0x2426332874b0f5b 0x1d5c3cb490b8a7e)) (q (w 0x24362bb89030ada 0x1d72374c7af0dd1 0x24462b9890f8d1e 0x19943d6c7ad0f2d) (w 0x24563cb86369227 0x142a483c9070db5 0xfc4476491787ae 0x24663d7877c91db)))) (q (q (q (w 0x246e222844b0701 0x247620983bb0061 0x1dd248fc6930d59 0xdcc2dd87070f2a) (w 0x248611182648b77 0x1ee2491c7b70cc9 0x1ab635686650d26 0x107a492c32f1025)) (q (w 0x6043e749278706 0x113c20f4929830a 0x1b463d086d09257 0x10a496c2e50599) (w 0x91432c492f8042 0x1ba437c49318482 0x24d62df85e89267 0x151c2a4848d11d9))) (q (q (w 0x1c1a49bc5110a1e 0x14841b987430f2a 0x24ee2df859c9273 0x3a49ec34d0645) (w 0xbdc08d493f905a 0x1d463a987509283 0x1fb2390c7830e41 0x1d4c39149438cf2)) (q (w 0x251634686de8e47 0x251e09b813b001d 0x1a94375c7a90dd5 0x252e33c887c9293) (w 0x251a4a6c66d1185 0x3a4a7c13d1046 0x20c40074951908e 0x208e411800e92a7))))) (q (q (q (q (w 0x1ae41b986890e19 0x1ece3d9866492ab 0x13c41c084410a91 0x14424abc54709ee) (w 0x13842754959879e 0x256e34786ca89d7 0x22da4aec4410701 0x14b444d495f8a5a)) (q (w 0x20dc00749618a5e 0x1ebc36d48378702 0x18e448382d08db7 0x18e2483c8c110d2) (w 0x1b6c37c496391fa 0xb4434886e292cb 0x195a4b3c1670d56 0x1cda4b4c5630aca))) (q (q (w 0x25ae35387378f36 0x1ebc399496d8952 0x246648c86a28e67 0x3a4b7c9450d4d) (w 0x1e0c3da481f903e 0x1b2e33286cb12e3 0x22d2366c6930d99 0xb4a4b9c86705ca)) (q (w 0x130c4394975851e 0x1d2a4bbc86910ce 0x1ea43d349798e66 0x1a4634886aa92f7) (w 0x1aae43482e51181 0x6d437387a30d61 0x22bc41681c88dcf 0x25f63818372905b)))) (q (q (q (w 0x211e46988470391 0x1a260da86890d71 0xaa61b982a90e1a 0x1ae634587890bfd) (w 0x9724bfc3d90a21 0x1bac36e49818446 0x261614783149307 0x1d2c38dc7af0e35)) (q (w 0x26264b78166930f 0x1aa24c5c6731169 0x263e206898d8e42 0x264633786751181) (w 0x264e33c86731181 0x1b7a4cac90f0e71 0x263c0b646c98d92 0x213a4ccc8a5132f))) (q (q (w 0x14b44284997932e 0x106402c80989337 0x14b4457499d883e 0x25b64b6816c933f) (w 0x1e6c38f49a190a2 0x2696297884e9347 0x205a4d3c3d90a15 0x217a4d4c331065e)) (q (w 0x23624d5c7ff0682 0x15c24d6c8110682 0x14bc45349af8aee 0x26ce29688b49363) (w 0xbce46686e705e5 0x3a373c81b001d 0x14a4455481b9052 0x154445e48298a5a)))))) (q (q (q (q (q (w 0x22ea4dbc529136b 0x14a441849b98a52 0x25411082609377 0x7960d681e4937b) (w 0x17b42f583b90b19 0x1ede3a987b6937f 0x236a4e0c6ad02d9 0x26464c888bf0ce2)) (q (w 0xedc4e1c3bd0bdd 0x1e063478780938b 0x271e42884c310b9 0x272612082490b41) (w 0x272e2b183f70bb1 0x1e5c4e6c7af0ed1 0xc1c0df8304939f 0xe0c23484b8860b))) (q (q (w 0xc94065829a860f 0x1e6c3c549d18642 0xc542fe86ed13a7 0x175a4eac337051e) (w 0x17ac12e83f7048a 0x74c45f88530bde 0xb342ba88f30396 0x1a2c3cb86dd0c6e)) (q (w 0x17f43c387890d2a 0x22f42a888bb0cc6 0x275e46088c30c0a 0x18da4ecc4bb0971) (w 0x16a44798595139e 0x1e1a4edc8c10cc6 0xfdc2eb47af8f5e 0x7040fe85ef0bd6)))) (q (q (q (w 0x277e302865093bb 0x12e24f0c68b0f4e 0x144c1e7841709d6 0x1df24f1c47901fa) (w 0x1ea436e49e58f5e 0x17f416689e78f12 0xe6c21049e9851e 0x27b60fe83c293d7)) (q (w 0x175a4f7c7970c75 0xae419149f18ac6 0x98c42942b18562 0xd924f9c1cb03a6) (w 0x24cc18a49f58df2 0x27de198828f06ca 0x83412b86c90599 0x12842b946c9851e))) (q (q (w 0x1a3c3c4875d0c02 0xb3436e86e10d16 0x27e6120822c8943 0x27e24fdc323064e) (w 0x27e6191832700ae 0x1abc4fec7a10cf5 0x83c4ffc1b50002 0x9bc3e74a01840e)) (q (w 0x22744a980911407 0x27e402a852f027e 0x1ac41886c910fa 0x18e2364c281049a) (w 0x14a436448318c0e 0x281629488bc8d93 0x128445546c98d92 0x22f44eb85510c46))))) (q (q (q (q (w 0x104c2f744a18d92 0x128629484a08d93 0x11e44ebc13f0a1d 0x28263d48788940f) (w 0x254c50389e910f9 0x181444e8097012a 0x230c42988c10a5e 0x20a431189b70a52)) (q (w 0x279c16744a18942 0x17b445f49e78bfa 0x80c12089db0bae 0xa3c43e8323064e) (w 0x104c07289e70502 0x278c28987ed079e 0x230430288bd1372 0x254c23c88c30c46))) (q (q (w 0x14bc44e8095012e 0x20a44db852910a6 0x21f22ebc4a103a6 0x251c09f880b13aa) (w 0x2544a985d7024e 0x14bc302889d012e 0x14a446188531182 0x20a44dd8623136e)) (q (w 0x95a250c4a103a6 0x189c41445d7841a 0x1286250852910d2 0x1aaa4eac2e90fd9) (w 0x128441486270c46 0x276e17288d68943 0x12824f1c28105b5 0x19ec00044a18a52)))) (q (q (q (w 0xec41d0467b8cfa 0x27a6016841e8cfb 0xb4a505c6050bfd 0x1072506c3131306) (w 0x1b1a33ec4210cfa 0x99442946c78f52 0x284614782ce941f 0x1fda509c32906c9)) (q (w 0xc5a50ac2e305ca 0x6b40f149339266 0x221c106885c83c7 0x28661728848942f) (w 0x11242c985a9117d 0xf3c34683810eda 0x108420f878b078a 0x11a425984730bf6))) (q (q (w 0x286e31188c10c0a 0x12ec27589d50c71 0x99403a885293ab 0x287606f802b02ce) (w 0x241c03a81cb141d 0x1fb407282e902ce 0x287425c84bb09d6 0x230431388690cc6)) (q (w 0x14bc44e839b0c46 0x214c0e982d0920f 0xac3f6826505d2 0x275425c80df0202) (w 0x1a5434687970dbe 0x5d448386a30d4e 0x16a445f84510f9e 0x198c2cc85930406))))))) (q (q (q (q (q (q (w 0x2304302862710d2 0x10841e2841f0c46 0x1a8e297889d0736 0x1fb417489f305a1) (w 0x275425c80df0202 0x1a5434587970dba 0xf3c35187690ed6 0x202c4a9839b0842)) (q (w 0x49c09f813d0282 0x189c43486630a1e 0x286c31188c10c0a 0x12e2345c52f113a) (w 0x251c131839b0056 0xcdc106880b10a6 0x22f409383150632 0x189c434887d051e))) (q (q (w 0x1a8e1e78420866f 0x143c19b84b113aa 0x1a5434687970dda 0xa3c2fe87870f16) (w 0x227450d868b10fa 0x21a446086050a5e 0x128433188c3117a 0x26ec4dc86230c4e)) (q (w 0xcde2948829136e 0xc62250c4490701 0x74c12b44b1851e 0x1a4e34986f28d17) (w 0x226c34ac623114d 0x1da617288a68de7 0x154a3c3c1d30ae5 0x1692483c1b30abe)))) (q (q (q (w 0x142a4eac05b00ba 0x22741eb89f38966 0xcdc41485290a5e 0x286e239850a941f) (w 0xfdc4e584490702 0x16741228a0f0832 0x241c44e83d70b4a 0x22ec19b88290a5e)) (q (w 0xf5c28843378a52 0x283e21185ee9397 0x169250ec52f1139 0x167a50fc05700b2) (w 0x180c2fe4a218b7e 0x28762948a1c9447 0x180c32b4a2587ae 0x28a60178262944f))) (q (q (w 0x196a515c22304c1 0xb32516c6030652 0x16fc32b4a2f9306 0x28ce29487ec9463) (w 0x20a431185290d55 0x188c4334a35858a 0x14a44344a378c4a 0x28ee14786009473)) (q (w 0x119a2a9c1b30aa5 0x28f6210841d072a 0x28fe09f84790a25 0x28744f9c9f30841) (w 0x22fa520ca251052 0x24404b852911c2 0x16742df8a41143a 0xcdc51289b90aa6))))) (q (q (q (q (w 0x290e4dd800e91c3 0x238452184790a15 0x26e42a985a500ae 0x23865128a411052) (w 0x28960e186211261 0x24c4520c4930c41 0x31411784b90386 0x24c623c8623027e)) (q (w 0x29164148a071485 0x25961b28965059d 0xb3a4a3c9470a1d 0x262617480e51312) (w 0x291e27580fd0971 0x1aba4c4c12d1311 0x29260da872d0f42 0x202c0b9828f1311))) (q (q (w 0x14a443488c110fa 0x105c5228a471466 0x189c50e89b9079e 0x11e44a3806b0c46) (w 0x142c4dd8a431052 0x105e4148a4308f2 0xc844e882b70cb5 0x14a45018852928f)) (q (w 0x262650e80970122 0x19744a382450459 0x105e4c4841693a3 0x180434586c70f11) (w 0x21f4429828f041a 0x26dc29488bd10d2 0x17ec2d38a268d8f 0x2626512822c8f13)))) (q (q (q (w 0xc94513c3470535 0x144c23486c713f2 0x15402b809500b2 0xcdc03584170012) (w 0x189c50e89bb11c2 0x289c4a344179052 0xf6428489fb1312 0x12cc23c84730842)) (q (w 0x1752363c6230c4e 0x18841c086570892 0x26262948a02928f 0x26224fcc52910a5) (w 0xf3c32b85d508a2 0x105c1cd841f0842 0xcdc47089b9143a 0x15d410049899052))) (q (q (w 0x1b84347875d0ade 0xac00f82d1060a 0x124c25c80df0202 0xf3c4a38a351312) (w 0x290c1cd8421083e 0xd2c0e4850f027e 0x74c4db8623068e 0x1b1c4fc86271472)) (q (w 0x26e44dd8a1d082e 0x7e19b88e11052 0x290a182c6030cb5 0x20a420f839b13ae) (w 0x2742347c417143a 0x20a44dd8627003e 0x144a00fc33711c2 0x1b1c00f814107b2)))))) (q (q (q (q (q (w 0x26e441488e1066e 0x7e20b8a1d1376 0xf6421084b3134d 0x260e4c183128d8f) (w 0x1bbc3b7c7830edd 0x83425885990f07 0x143c093852910fa 0x28e44db850b078a)) (q (w 0x238450288290c4e 0x251a00fc01f13f2 0x24740f181bd037e 0x107c52183cf0702) (w 0x12cc23c84730842 0x189c470801f096e 0x287420b86c70c46 0x7e19b88291372))) (q (q (w 0x247632e82c10cad 0xe0422489470baa 0x251c5128260928f 0x12cc2398947883e) (w 0x251a4c4c3cf0c46 0x251e3118381072a 0x9824dbc24504c1 0x27464db865d0482)) (q (w 0x12e24fcc02b04c5 0xc74015865b0926 0x98c498822f1486 0x1b1c4dd841104c2) (w 0xf3c4a389890a1e 0x238441489b9143a 0xcdc20b801f13a2 0x1a3c11782609263)))) (q (q (q (w 0x1b1c4dd89d11262 0x287420b801f1312 0xcdc47088291372 0xcde15b8620803f) (w 0x287420b801f13e5 0xb04310401f9052 0xc5a20bc65d0cae 0x1daa347c5970f06)) (q (w 0x1e0e36e876b8f52 0x107a414c48f08f5 0x169c32e48e18892 0x1e2c3cd876c9263) (w 0xc4a3c5c5fb0b32 0x1b7c16649478d26 0x169c2c9468d8d1a 0x26262d385e88dbf))) (q (q (w 0x1c0c396c7a10e59 0x26ee1b984711373 0x1c0c38ac7a10e29 0x22a2501c3730796) (w 0x11342a14a058c0a 0x28961eb8512943b 0x27ee19381af13f5 0x11ea513c6170cb5)) (q (w 0x28ce288850b027e 0x28d642d826f0fad 0x28d251cc24d04e2 0x16a43294a3591ca) (w 0x138c1e783809487 0x1e6c3ad4a4589ba 0x292e1ca84188f37 0xe02526c4930701))))) (q (q (q (q (w 0x17b2527c4dd09c6 0x13d41c04a51889a 0x295652784b894a7 0x164a52bc4cb0c71) (w 0x180c31b4a598f12 0x29761eb841894b7 0x10624aec44712b9 0x27f43814a5f889a)) (q (w 0x27fa381c3730002 0x3a141c283051a 0x11641c041b7836e 0x29861dc838093fb) (w 0xdd41bd85030a8d 0x25564aa81b494c7 0x29962a483b70a8d 0x195a533c3290cb9))) (q (q (w 0x123423d4a698926 0x29b61e9851094d7 0x5a2537c0750f89 0x18e2538c52d01ce) (w 0x18143d6c6650f5a 0x29d6484853a94e7 0xf7a53bc2490cad 0x29e6287850b00ba)) (q (w 0x29ee167896f02d9 0x29f6336834106c9 0x29fe339896306c9 0x150c2a3819708c9) (w 0x1802540c37b06ee 0x18d2541c5990622 0x164a542c5750c06 0x25e429f4a878b52)))) (q (q (q (w 0x13c41c049798952 0x15d42f74a8989ee 0x2a36178863b1517 0x27f2529c4ef14a5) (w 0xb0419049fd88a6 0x4b40b44a8f856e 0x17402a841c9523 0x2a562e2859c9527)) (q (w 0x2a5e2bc84370bc9 0x102254cc17106c9 0xb3a4c3c53f130e 0x17924b7c16912de) (w 0x10a429f4a9b885a 0x19943db873a953b 0x1ec433247b78952 0x2a8628e8a74953f))) (q (q (w 0x19943d387a90f61 0xdca3d8c64d0f4f 0x1e94327470d8e1a 0x19944b8875c9547) (w 0x1d7642d85770ada 0x1eda39dc7530e75 0x3d44cb47b781ea 0x66421187c300ee)) (q (w 0x213c2a3854302e2 0x265e34987b892e3 0x1792552c6650632 0x1b9247fc90311fe) (w 0xb3c3dc86e58e02 0x63c53a47018cca 0x10740148418954f 0x1522555c44d1553)))))))) (q (q (q (q (q (q (q (w 0x1b941694aad82e2 0x106455483a0955f 0x2ace27285429563 0x5a2489c9131205) (w 0xfdc2a14ab581ea 0x2ae60cc87e0956f 0x1e5c31d88e505e2 0x2af62bb856c9577)) (q (w 0xdca55fc1990f85 0x26ac1b247078e0e 0x2b0e1e9850a9583 0xd92385c70b06e5) (w 0x16ea562c2f1030e 0x1d3c31a45bb847a 0x15cc0f785828e9f 0x26e41b941ef8ada))) (q (q (w 0x265e4cb86649373 0x216a563c0f5059d 0x239442d4ac99226 0x265e4cb83149597) (w 0x2b3631d88fd06c9 0x108c2188abf0a89 0x1d6e4d1875a8863 0x17aa4d1c65710bd)) (q (w 0xe2c4734abf8aea 0x2b4603b816a959f 0x263e03b898f02d5 0x24ba569c0770f85) (w 0x6c414e492f83f2 0x18762b2861c853b 0xa6a310c5650c41 0x6bc114429b8362)))) (q (q (q (w 0x8ae0d7822a8453 0x8b2117c1af045d 0x6b40f3422d835e 0x187e2b2861e83cf) (w 0x162a2eac5630ba9 0x158c2ec458b8ac2 0x174e2b185d28bb3 0x29022c6c5610b19)) (q (w 0x159419b4a418aca 0x8560d38214866f 0x2402481c66f1205 0xda41e649018cf2) (w 0xf2e1b483ca879b 0x160a10bc1a7042d 0x157430a45838ab2 0xa560d482948c2b))) (q (q (w 0x16f20ecc1a503b1 0x156c2dc45bd8ab6 0x11c61b584708b73 0xe4a109c1a70425) (w 0x19bc486439386ce 0xbce42082f2921b 0x25e2500c1a71401 0x149c4c349798a4a)) (q (w 0x263e297898e930f 0x24d0c99b1341 0x1a1c00046858d0a 0x19fe33f80008d0f) (w 0x2340c6810001 0x1abc0da40018d06 0x1abe35881b48d07 0x6d2358c6b30369))))) (q (q (q (q (w 0x1adc0da46b38d6a 0xabe36c82ae836b 0xdca35ac70506e5 0x1ee433243738e12) (w 0x19963da86648d6f 0x1a82157c7a9055d 0x1e8438746a18ea6 0x1aee3d086ba8db3)) (q (w 0x19fa35fc7a10d7d 0x1e8c357467f8f46 0x1ad63d186b48d5f 0x1ac2340c7950d01) (w 0x1e5438346b18f2a 0x1b0e3bd86c28e0b 0x1d8a383c77b0e55 0x1dec00047098ef6))) (q (q (w 0x1ace3bd86b28003 0x1a7a1b9c77b06e5 0x1d24398469f8e92 0x1a163a486848e1f) (w 0x1b5a385c7490e15 0x1bdc34346d78dee 0x6b60d6800e8d0f 0x3a0ddc1bb001d)) (q (w 0x68c00741b38366 0x6be0d7800e8347 0x3a0d8c1b1001d 0x209400741b98372) (w 0x1cae41a800e8def 0x3a398c83f001d 0x210c00747498ffa 0x1d8e41d800e8ea7)))) (q (q (q (w 0x722007c7c1001d 0x2c0e44007800e 0x3600681c88017 0x2ad20e4c48f066d) (w 0x14b43db43378a5a 0x1e564ca856c8ef7 0x1e8626384bf0e15 0x17ba3d1c3830831)) (q (w 0x1ea64f881bd0b1a 0xd6431b47b58bda 0x25ec3cb87b78c9e 0x6c23dcca9f120a) (w 0xd923e0c00b000e 0xeac4aa47fd865e 0x15ec2be8954904b 0x2406689fa906b))) (q (q (w 0x20fe48286f89077 0x17b2421c3cf1561 0x1dbc33249958b96 0x2ad642c885b150e) (w 0x196c56ac2490ba9 0x2b66076868695af 0x1a2256dc16d01e6 0xe143814add867e)) (q (w 0x2b4c2054adf871a 0x1522569c42308be 0x2b8e22a8ae1832e 0x1b9a572c1f30d11) (w 0x2b9e005800d000e 0xf2a574c06b02d5 0x4f44254aeb80a2 0x29f41b287ff0662)))))) (q (q (q (q (q (w 0x143a576c2f102fa 0x2bc60938aef88d2 0x2bce0738a71094e 0x2bd649186910e76) (w 0x29c257bc3f10a15 0x1a440b44af98d5a 0xe3c2064afb9246 0x1bfc560407380e6)) (q (w 0x2bf60728afa9583 0x107a57fc83f06c9 0x2c0602c80030742 0x196a581c19711c9) (w 0xa3c4b74b05891e 0x169412285d892df 0x2bf44244b078b3a 0x2c2601381ac95fb))) (q (q (w 0x1d92585c2f114e5 0x28b431c4b0d8e16 0x1ccc37f879706ca 0x1c2c3bb4b0f8e7a) (w 0x273c5434b118b72 0x273e30285511206 0x132c3f0819911c9 0x20fc5764b1390b6)) (q (w 0x1f843138afc962b 0x5c42a184650332 0x37c57d4afd8a8e 0x49c57e841114aa) (w 0xe04239850b0a1e 0x151c0b8854310ae 0x1cf45878ac094ab 0x49c2878469094e)))) (q (q (q (w 0x1f8407382f115f2 0xe042328a810332 0x2144589817110ae 0x29562a3854314aa) (w 0x1082560c44f1469 0x49c1c1816b00d6 0xf5c2104af9894a 0x150c5608a5495fb)) (q (w 0x2a4c55486e694ab 0x295442e4ac18a12 0x5c43568ad094ab 0x1c8c5694b0f824e) (w 0x14441e2884f1246 0x151c50e884f161e 0x29542a1845f0f86 0xca40be8afe94ab))) (q (q (w 0xbc458a885f0cb6 0x5ec5384ad38a1e 0xbc44b18aec961f 0x29e4518885f0c0a) (w 0x2b4c3f049638a1e 0x295424684f10926 0x295642e88570702 0x2b4e50e844f1595)) (q (w 0x266a576c543134a 0xe0452a8aed09ba 0x4b45684a5590ae 0x1b3c3a3827f0a42) (w 0x16a42d786af0d12 0x193c0f8823d05da 0x247c19883650ca2 0x241435b86f90f4a))))) (q (q (q (q (w 0x5c4298881910aa 0x16d44aa45218c0a 0x2b5c32b4aed8b6e 0x143a589c61715af) (w 0x49c2884b15824e 0x195a58cc3c5162f 0xf142854b1b8c2e 0x102458fc469163b)) (q (w 0x248c39b87230956 0x1f840748b218f66 0x108c427838b12e2 0x189442484ef0a86) (w 0x2c1a4b8c62310a2 0xc741144b0787ae 0x150c56989709647 0x215c1c08a5509de))) (q (q (w 0x25c4311899a92e3 0x18144d1497194aa 0xb0432e49a38c06 0x2c96160862095a7) (w 0x2c9e09382810645 0x2c9632b8b250cb9 0x164a573c85715cd 0x61429e4b298aa2)) (q (w 0x1de2596c42d1657 0x29a45924b2f8d12 0x63e0c783649663 0x16e2599c5a90c99) (w 0x8fe3268651047e 0x26222dcc7750b71 0xee42f54b358aea 0x4c2074b378bda)))) (q (q (q (w 0x29e21c6c38d0952 0xffc59cc5bf0b96 0x1c2c19f81b49677 0x193c0fa857b054e) (w 0x14643028a730c6a 0x21542d38b3b10be 0x25ec47d8819109a 0x12942408469153e)) (q (w 0x2cee1c587b30e6e 0x2cf61f483e50811 0x195c3018abf0c69 0x108c2f64b3f90ba) (w 0x12c00986869683 0x2d045a1c40d0812 0x271c25484a50176 0x213440c88510716))) (q (q (w 0x181431a857b0e1a 0x2cec59e8b3f10be 0x23ec39184a50902 0xe2c3d989230e6e) (w 0x214442e884d10aa 0xfcc1ef4b3b938e 0x2d1616482949683 0x148a5a3c5bf1649)) (q (w 0x12923a1c7050e86 0xe2c481875d0be6 0x1cdc4e3885110ba 0x2cec42d87b311f6) (w 0x17ec06084709677 0xf4c2ce4b498bfa 0x8f43274b4b8b82 0xbb40da833f169b))))))) (q (q (q (q (q (q (w 0xf325a7c81910aa 0x2d4620684090096 0x15f42bd870b169d 0x215453986050c6a) (w 0x25ec3d988fb109a 0x217428a8519153e 0x14fc201816a969f 0x14443a181270316)) (q (w 0x164c30383c5078e 0xe041d185510bf6 0x216453c846908e6 0x2cfc2d385bf0b96) (w 0xffc426885510ae 0x1adc48f8b3b10ba 0x1dac3d988fb13a6 0x217c4918751153e))) (q (q (w 0xd843d64b3f969e 0x2d3e49187510a7e 0x268c2d385770bc9 0x10b43328781169e) (w 0x268e42e8b3f10b6 0x159c31b86271431 0x1c5c299855116a2 0x133442688550e0a)) (q (w 0x2d24302851909a6 0x248c4e988fb0e46 0x18144be872d0f66 0x126442688550a32) (w 0x16ea50cc4cd09a6 0x16ee2bb85e507de 0x9041ee8b230a1d 0x19742ce859f091e)))) (q (q (q (w 0x216c2df8a31164a 0x213442a858f0b76 0x2c8e483885f10ba 0x180c3188a130cb5) (w 0x21544be872d1692 0x164a59fc551109a 0x21725a7c3ef07ca 0x1adc37f8499167e)) (q (w 0x2d3c42c87b313a6 0x1e0459188590aa2 0x217c54f86650ed6 0x13342698b3b1432) (w 0x21744d185330a6a 0x268e34487668a6b 0x14d450cc18514e9 0x1c2c3bb823e9677))) (q (q (w 0x8fc2128b2a847f 0x134c42688550b1e 0x8fe30285db099a 0x16bc59fc9b91691) (w 0x193411f88590aa2 0x248c4e9897b0ea2 0x215430287b3153e 0x133426184d3109a)) (q (w 0x8fe42e8b3b0a6a 0x197418e82410451 0x11cc5924b538a1e 0x16742cf83dd16a6) (w 0x164a5a9c5bf120e 0x2d5634183c70b66 0x16642d980490425 0x10941e3840b0b26))))) (q (q (q (q (w 0xa3c39786c306e6 0x213442a85fd1692 0x2d565aa897c8d87 0x1b9c14880450cf5) (w 0x37c07e81010e02 0x2c925abc819109a 0xf242c98b598b4e 0x11cc30082910cf6)) (q (w 0x2d545ab84b908d2 0x15bc1c1838f039e 0x18b431886090ada 0x154431388490d86) (w 0x1e6c4e9876b0e46 0x21643d98a9f1246 0x2064426885516a6 0x133426184d30976))) (q (q (w 0x2cec26b87e1138e 0x8fe11f885f10ba 0x14d449187511659 0x2cca11fc23f10b6) (w 0xf7428845358c0a 0xc9c1a5822c8d87 0x2cce09e8322965b 0xc9459dc2b30535)) (q (w 0xef449a4b53864e 0x33423d4b55876e 0xf4c5618b578a22 0x258c3f04b5b86f6) (w 0x27f42a184bb09ee 0x2b224b1c37710ae 0x214c52a89630c0a 0x2d761ff885d047e)))) (q (q (q (w 0x1f84218838b0811 0x2d74218c4bb0996 0x258c42d89230e46 0x21441ff850b078a) (w 0x8fc4298a5510ba 0x2c2e58587e092c7 0x27f42a184bb09ee 0x8fc429885d10ae)) (q (w 0x10c45644b5d86ee 0x2d7442d89230e46 0x11ec0668511078a 0x29541bb861d12c6) (w 0x214411f885316b6 0x10c642e885f0c0a 0x129230ec9fd0a91 0x148425d846b0716))) (q (q (w 0xdec229861d0a86 0x1cdc42e885110ae 0x148611f88530f66 0x21642908b5d14a9) (w 0x193a290c23f10a6 0x148442d85a90662 0x2a7c4bd885d0c0a 0x212c42f843110b2)) (q (w 0xd644c4864e8863 0x12ec31a87ad0aea 0x114c42e86050a86 0x25ec3d988fb12e2) (w 0x2d7411f8853153e 0x18c4328452190be 0x140c0ca89aa9097 0x28ca4b1c5490a86)))))) (q (q (q (q (q (w 0x16a4327896307e2 0x217c3028b5b10b2 0x214c4b8837b10ba 0x2a7c4bd8431047e) (w 0x2b22218c52110b6 0x258e30285430976 0x33c41d498990be 0x28ce22d8aca9077)) (q (w 0x8fc42984311312 0x2b12218c85d0a42 0x239455c87ff1356 0x239613b81b48a43) (w 0x1844307827b15d9 0x1482307c6530ca2 0x16d42f245219606 0x139c5854611884e))) (q (q (w 0x114c4b849898976 0x151a4d5c54308b2 0x26244d5885b0a42 0x214c21886b70dfe) (w 0x10c642e885f047e 0x148628784690bfd 0x2c924c4c3c50a21 0x15244b883f706f6)) (q (w 0x8fc429843114ca 0x1c2c30488e494ab 0x16042bf88310f5a 0x213442a8abb05e2) (w 0x1ecc47d89051032 0x12ec23d84e70fc2 0x144442d8543019a 0xfcc2e583f70a16)))) (q (q (q (w 0x8fc4298431164a 0xf841bd8a5510ba 0x239611f885312e2 0x214c4d58a330a85) (w 0x14424d5c8e5047e 0x240668a3387be 0xd9255cca7908f6 0x2b163d68abb945a)) (q (w 0x2b2635b86ff05e2 0x1f840b8843110ba 0x214c4d584bb09ee 0x8fe4728a55047e) (w 0x852218c2dd06c9 0x14f2472c6b10d82 0x1c544be49099212 0x19242c949ab96a2))) (q (q (w 0x2b2e256850c94ab 0x2962581c5cb0cad 0x143c2888469078a 0x11bc07684aa94b3) (w 0x2d762c283809617 0x137e27484df0701 0x16942e4805b0451 0x13cc1c044e98b3a)) (q (w 0x2c5419b44fb89f6 0x2c84255853708d2 0x189442480f50ef6 0x1ecc39b823f0716) (w 0x214229bc9230d22 0x214c11f85370c46 0x17265ab850a8a6f 0x1dee2e389c90cb9))))) (q (q (q (q (w 0x143a4e4c33106c9 0x29545a44b21826e 0x10060f7838b0802 0x2a5252ac76503dd) (w 0xd2c32e4a9587a6 0xd1c32d4b578b8e 0x32c14d4b5f8c32 0x17225b0c321064a)) (q (w 0x10241bb8b63878a 0x21445ad838b12e2 0x108c49187230c46 0x2d9629b823f0a86) (w 0x1f404186870e31 0xe2c585840d16a2 0x1a0c35f821296a3 0x2d9e31185c88427))) (q (q (w 0x8fc2a1837b07e2 0x274c2fd4b698a6e 0x188c55c4b6b8f66 0x2d945b4897106ee) (w 0x2d9629b823f07fe 0x23b42a4817115e5 0x1f8427784bb0b92 0x248c39d869109f2)) (q (w 0x2d94272885110ae 0x48a11fc537047e 0xdec4b845378076 0x3a44244af386ee) (w 0xbe617c82ff0fc2 0x142a5b2c0e502d1 0x18c0544b6987e6 0x2dbe2e6865896db)))) (q (q (q (w 0x17223d1c3c50f45 0x17225b8cb0706f6 0x1445014b73891a 0x10641d98ab09407) (w 0x2dde246891696eb 0x5aa5bcc3cf0b91 0x12942348513024e 0x106420e838300d6)) (q (w 0x2df6122822896f7 0x2dfe13f86af0d9d 0x2e06048808d0dcd 0x17ec30082a50c29) (w 0x2e1624789169707 0x2de25c3cb130701 0x2c6c1c04b8986f6 0x1d2c2f1853c9637))) (q (q (w 0xf5c5b84b8b920a 0xb4011812096e3 0x49c5744b8d8742 0x2ac41bb85c8971f) (w 0x2caa5c9c3d71723 0x2cae21189050e96 0x188c11f884f1726 0x1e3c5c14b9390a6)) (q (w 0x12f42b683730936 0x2e5629e853b0bba 0xe0c0c28b8b0ad9 0x1e6c11f884f0832) (w 0x6145ca4b8b8f66 0x169c2d58b1b0746 0xf3c55a859310be 0x215c42d8b8b078a))))))))) (q (q (q (q (q (q (q (q (w 0x8fc427884d10aa 0x1e6c2a888510c56 0x2a7c3b587b313a6 0x2e2e42c89050e96) (w 0x6d430682850bf9 0x11f442f85af0e16 0xe0458d81cf0712 0x15d42c2856f0ada)) (q (w 0x16642d382370bd2 0x2e441e283cf0b26 0x213442a88571716 0x214411f884f1032) (w 0x1ecc4e9879b0aa2 0x2cac42c8a9f0ed6 0x189431188491726 0x17145924b2b90a6))) (q (q (w 0x15c20e4b8b8702 0x2e4e1ed85a51723 0x16fc5aa8a6909f9 0x2e5e0e4865e972b) (w 0x2e661eb8b8f0a21 0x2aa41148a3f0dcd 0x16742d282451726 0x3345604b9387ae)) (q (w 0xf5c48b85111583 0x14442348af89737 0x1ad257cc3d7122e 0x1c425cec7110866) (w 0x2e741c94b9f8d6a 0x108c5c94b9d8a7a 0x9dc13d86889727 0x6145c9853c9743)))) (q (q (q (w 0x8fc42789050e96 0x154e42988570aa6 0x15bc00e81851739 0x215442d875d0aee) (w 0x154424c823f109a 0x1ecc3cd89050e96 0x1d7650c84cd09a6 0x2e4e2be81cf0add)) (q (w 0x2e762b782c70c6d 0x15d40c28a0f0a79 0x1e5c3a585fd173a 0x1ecc4e9879b0eba) (w 0x189c4248551120a 0x16cc11985948ebb 0xe4c38886b50d5e 0x18b42b6856f003a))) (q (q (w 0x13345c9875d0c12 0x1e6c3b58a1909a6 0x21642a887b3153e 0x126431388490aa6) (w 0x8fc40c884d10aa 0x154e595885d10a6 0x28622d9c0f502d9 0x214c5958553138e)) (q (w 0x1b9c1ed841c8aa7 0x112c20f83971702 0xf4447b46e79702 0x215c3738b810702) (w 0x15bc00e83928dcf 0x128622184a08ebb 0x112447bc5850bdd 0x11245254a0f8702))))) (q (q (q (q (w 0x292e05e867a9433 0x16fc5aa8a690701 0xdd41bd84fc9657 0x17b41f987a896ab) (w 0x2e0636982948f53 0x1e042ca8a971405 0x2a7c3328ab50ed6 0x8fc42688550aa2)) (q (w 0x280e42c885b0b52 0x107c1c18a8b0ad9 0x241c2748b06956b 0x280c1eb8511027a) (w 0x14743ff85190a2a 0x213c429855310be 0x1ccc57c44e9847e 0x14fc3aa874b123e))) (q (q (w 0x213c5cd842310a6 0x170c1144733847e 0x4ec483859d0b4a 0x1ffc1eb8511027a) (w 0x213c42985530a3a 0x11cc50747ff847e 0x49c288850f079e 0x280e55a806b02d6)) (q (w 0x18d45a483ad1371 0x108c501885d0c0a 0x1a44504879b0a7e 0x2a7c3d9874b0f2e) (w 0x215c2a889051246 0x146428a884d10aa 0x216442f88530aa6 0x26e611f884f10a2)))) (q (q (q (w 0x217430284d3167d 0x154454f8a090c46 0x213442a88511372 0x214c2a985190a2a) (w 0x25f24dcc85910be 0x1242b6867b075a 0x2bec0b580f30946 0x304234850f024e)) (q (w 0x164c32485fd0bf6 0x108c5bd83c50b32 0x1dac504879b0a7e 0x1ecc3a586910e76) (w 0x15444828923153e 0x145440c884d10aa 0x213c42985530a32 0x1ffc4dc8859047e))) (q (q (w 0x292a501c4e910be 0x18044e08afb008e 0x7bc24d849f0722 0x2a7c3d98a090f36) (w 0x25f438587650aa2 0x26e450184c30982 0x13a42ed87ff10b2 0x145440c884d10aa)) (q (w 0x217c42985530a32 0x13a630f84968937 0x18d23ffc2110b31 0x1d3c29f49b98f2e) (w 0xdec2e58b248e9f 0x292e07a84a69407 0x177457cc5e910b5 0x169c1c1856d0aea)))))) (q (q (q (q (q (w 0x2e3c2c98423083e 0x1a443b5879b0a7e 0x248c54f87b30e96 0xf1442c8551120a) (w 0x214c285850f122e 0x2b025bdc23f109e 0x282429f8a590846 0x241454f874b0ed6)) (q (w 0x2e3a5cec8590aa2 0x12cc3aa8421123e 0x108c28888510a7e 0x214c5cd83d70e66) (w 0x2e745bd823f109e 0x213c24d885316f6 0x24645cc44b3847e 0x188c1d18a3d1646))) (q (q (w 0x2e1441483810dce 0x16fc114831d0cb6 0x16942ce89d5019a 0xf5c54a877b0a22) (w 0x213c3238857122e 0x14cc483849b047e 0x154c259848510a6 0x1cce1fb83808dcf)) (q (w 0x2d24316875d0ad9 0x134c4be86d90e5a 0x2154428862310ba 0xcdc424475d909a) (w 0x1d7424c89c70c4a 0x1e6c5a78a59024e 0x1ecc348876b1412 0x21642a88923153e)))) (q (q (q (w 0x126c11f88530dce 0x126e2a984b3090a 0x196c32b83f715a9 0x154e1bd85d48967) (w 0x23ec29f85e30c75 0x14fe49187b30ea2 0xf3c4ac8ac10a15 0x1d761cb841e8dcf)) (q (w 0x126e42981850935 0x26823bdc60514fd 0x214420c80e70706 0x215c52984e5079e) (w 0x1ab45c748558976 0x5c4256850d1233 0xf3c2a48419083a 0x126c579895d149e))) (q (q (w 0x268642b823f109e 0x1f8420e806b10a9 0x257452984f9079e 0x8fc427849b15e6) (w 0x217242ac17110ae 0x25742a4885512c6 0x8fc427849b15e6 0x25c242ac85f10ae)) (q (w 0x215c579895d1386 0x2bcc4d0885516f2 0x150c11f884f0936 0x213c24d8af312ba) (w 0x172242ac857047e 0x2654529496389ca 0x215c579895d1343 0x8fc427849b10aa))))) (q (q (q (q (w 0x924310865a938f 0x294c59285d50386 0x12b448c841a947b 0xf3c4ac85c90a16) (w 0x15240b88543147a 0x2bcc4ae88551736 0x8fc427849b10ae 0x2a2456487e09233)) (q (w 0x24644e386e710ba 0x15240b885430976 0x215c579895d10aa 0x8fe11f884f0936) (w 0x195a24dc6190cb5 0x1a4c18b463d8c7a 0x1f8637282d08dcf 0x21561c0848d14f1))) (q (q (w 0x8fa48cc5cb0b7e 0x33c23d49c78cf2 0x190c33b8af8947b 0x13bc2e483f30cae) (w 0x217c42b8a5309ca 0x271c429823f0cda 0x215c48c8b309583 0x2b26339885c9233)) (q (w 0x1722560c23f1582 0x294c27284ef07e2 0x2464337885a95ab 0x2b041db8ad510ba) (w 0x271c429866d10be 0x2de248cc23f10ae 0x214c52984e509de 0x246411f88570cf2)))) (q (q (q (w 0x271e2208a529233 0x2b22560c67910a5 0x217a48cc23f1232 0x214a42fc23f0cda) (w 0x8fc56ac6790a86 0x2b0411f4af39232 0x2be633b885a9583 0x1a143c84b23847e)) (q (w 0x1cc5c1829100de 0x1c8450482cf081a 0x1cf439c87350dca 0x212457382f90956) (w 0x154423482dd0572 0x29e432286250716 0x21442e685e710b2 0x2c6c3e1865b1462))) (q (q (w 0x116423e86170c46 0x2c8c4fe845308be 0x18ac42f86471582 0x246440c884d10ae) (w 0x2b245798423109e 0x113457c406f847e 0x1bc33c885315aa 0x17a2037c23f1232)) (q (w 0x8fe2e586570c86 0xbe629d89e10e99 0x18da39ac3f500cd 0x88419247398d56) (w 0xfb424482a88e9b 0x5240a381f10476 0x5261788872828f 0x98211dc223064d))))))) (q (q (q (q (q (q (w 0x160457642a98406 0x181443943ed8afe 0x4bc09886868913 0xbb419d83648b03) (w 0xd9415586508f23 0x9ac34147c38676 0xbac1b2481984ce 0x9ac0da484f8656)) (q (w 0xacc193485384ce 0x2c40f4857864a 0xc9242cc86d001a 0x1c42c485f827a) (w 0x2466047826290b3 0x196a4f0c1fb0b19 0x3342854ac18566 0x39c4b64ac98a22))) (q (q (w 0x2b56246850e92db 0x140628083770a09 0x1522282c86d10b1 0x2b8c5444859889e) (w 0xd3409a815095cf 0x2be633c892295e7 0xc82591c1fb03cd 0x19a5bcc3250196)) (q (w 0x2dee0a78151048e 0x106a5c7c48f0c41 0x107a5ccc39b0122 0x15ba5cdc39b0122) (w 0x270c3d44b9d8f36 0x27964f285e49387 0x1c5a5d1c2070d11 0x6f44df4ba58d62)))) (q (q (q (w 0x15bc1278594974f 0x1eae3d5890f0ede 0x259633182e312c9 0x193a063c0c70361) (w 0x8845a94ba98b62 0x6bc0d682649757 0x2ebe02f8260975b 0xa3c1664bb1883a)) (q (w 0x28be51783149767 0x2df62d28b7d0b39 0x23025dac3d70b49 0x7344ff4bb79206) (w 0x15442fd41cd83aa 0xd9c5cf83929773 0x2eee2ba856e973f 0x2ef61b6855713fd))) (q (q (w 0x17625dfc3c50b31 0x181431b4bc18492 0x2cb659683229787 0x23825e2c2f10fd5) (w 0xed420f48e1872e 0x143a1dac4490bde 0x174432e4b05960a 0x2f262a88594978f)) (q (w 0x271e2a389c70a91 0xacc14e4bcb803e 0x2f3e1d983a0979b 0x17a25e8c5510bf9) (w 0xfcc2d24bd38b0a 0x1d43e54bd58b3e 0x26940374bd7810e 0x2f6e1c5840c97b3))))) (q (q (q (q (w 0x21a25eec0871381 0xd044054bdf83a6 0x4b44034be19186 0x4b44094be390f2) (w 0x4b44054be5910a 0x2fa628e853a97cf 0x23725f5c5c30b3d 0x10b42054bed8cee)) (q (w 0x22941c5840e97df 0x2a6e33a8a9a97e3 0x2f542cf8bc10649 0x251e4a386b69783) (w 0x9041174bf38662 0x2c003882297eb 0x6b412e4bf79102 0x2fe60058007035e))) (q (q (w 0x98412e80551611 0x2fde0068bf69613 0x2c225fdc221035d 0x345fc4bfd96f2) (w 0x2ff65fe832497f3 0x17ac2f783f713e1 0x3006067851297ff 0x2d82601c1f704b9)) (q (w 0x17345d34c058696 0x86c2e3859e980f 0x187e32e861e9813 0x302e217843b1149) (w 0x170e0e285c3137d 0x303640a84d70fb9 0x17aa607c9fd0bdd 0xae432d4c118b7e)))) (q (q (q (w 0x305602d822e9827 0xc9a60bc0cf0a1d 0x18143ed40c7818e 0x306e1c588649833) (w 0x2a405883f900d1 0x30761a3832087f3 0x98a60fc1b1064d 0x88c2d24c2183ee)) (q (w 0x309625d85469847 0x77448c4c278c72 0x30ae047825a9853 0x13e42a34c2d83ba) (w 0x115422d8380985f 0x116e01289f888ab 0x20924fcc21b17d5 0x8e40f882a707d2))) (q (q (w 0x19a4327864d0bca 0x209609d85108c9b 0xe2c0f74c3187ba 0x30d6216853c9867) (w 0x300c1318057045d 0x217a61bc1f7037a 0x2e45a2485f869a 0x1b643414b458542)) (q (w 0x16fc5698a308db3 0x30e602e814295a7 0x30ee30c83470cb1 0x14c400f8679154d) (w 0x30f64fe8542954f 0xe0261fc5e70cad 0x4f42874c4188ba 0x1d6e3ad856c9887)))))) (q (q (q (q (q (w 0x1072622c20d0b29 0x24c20e4c4787ae 0x19e44a64c49889e 0x15444888664929b) (w 0x1f8c31387ea9223 0x130c26587ec9897 0x1fdc26288c0989b 0x135c3f54c4d989a)) (q (w 0xdec2324c4f9156 0x313c45a4c5186ee 0x189c49f4c4d989a 0x22f426287f2989f) (w 0x15e02b825c98a7 0x31561bd85d50cc1 0x98a5d8c0951761 0x117c5eb405780ae))) (q (q (w 0x7ec1314bd7889a 0x31662c38bfe98af 0x21925b2c17316c9 0x152a62dc871085a) (w 0x21c4324c5d949e 0x318630d838098bf 0x1f0239ac0530e69 0x11245e947c1801a)) (q (w 0x277e33389de8893 0x292a521c6691485 0x7146034a4b8a5a 0x2b462978ad0980f) (w 0x1e42585c52d1615 0x14b42d947918cce 0x2be62948af88b67 0x30d25dec1ab1779)))) (q (q (q (w 0x19e40c74c358cea 0x170e0de85c2831f 0x244a62cc1bd18b1 0x199c53949138cde) (w 0xe36295838c94e7 0x2bb2421c3751085 0x15641f64aed8ab6 0x1f0e33687c287db)) (q (w 0x20d20e6c1a50399 0x14b44b648358ab2 0x1d3e338874e92db 0x258a56dc52d15b5) (w 0x199c3dc496389de 0x2a363398a8c8f73 0x42a5a8c52f16a1 0x2a5a084c109000a))) (q (q (w 0x19a4308410b8cea 0x2a5e2938bee8c23 0x14d25f7c5271869 0x7145d345358cde) (w 0x2eae0048baa974f 0x16ea5f9c66d17e5 0x9142ea45bb8cde 0x1a0434b8088986b)) (q (w 0x1a5e4408bf68113 0x2fde00180050285 0x21c2631c3d71891 0x15442b74c658aee) (w 0x31a60178b2298cf 0x1f6a635c01d03b1 0x201a636c8a9085e 0x8ba637c7bd085e))))) (q (q (q (q (w 0x166c02f8c71848a 0x31d6234850c98e7 0x31c612e805718e1 0x17aa63bc37513e1) (w 0x15b40e5857518e2 0x15842b185ea98f3 0x31f61c588a898f7 0x26fa63fc1bf03c9)) (q (w 0x2f3416d4c8183b6 0x16325e6c005004a 0x17c33e4c7798ee 0x32161e285129907) (w 0x237a643c55111b1 0x11942a14c898aee 0x107a645c37706f6 0x17c1144c8d8126))) (q (q (w 0x32462cf8c8f8b3a 0xb6a649c6bd03b1 0xecc2a1429d853a 0x167c5ea85d8992b) (w 0x32662bb88d6992f 0x1c005800d0ea5 0xf6c33e4c9b919e 0x181445b43db8006)) (q (w 0x327e1f887a8993b 0x2b2650c3fb00d1 0x76c16d4ca38126 0x3140f282da994b) (w 0x173432e4ca7800a 0x173430f8b6e9953 0x2dbe22985f08c3f 0x32ae467860511a5)))) (q (q (q (w 0x343a9860512a1 0x32b665580070016 0x2372657c2970f81 0x8d41094cb18c0a) (w 0x1bd635986f49967 0x28a604b8a290841 0x2dd265ac5511579 0x15dc31b45418a82)) (q (w 0x4fc6008322996f 0x32ee1118bfc9973 0x32f609581290d0d 0xc9265fc13d0a21) (w 0x33061938caf0692 0x1c32661c0c5064d 0x154c3104cc59742 0xaf42a9c65b0cba))) (q (q (w 0x7841324cc78cb6 0x332e3578c929993 0x277a63bcc7717fd 0x2c223d3c6670f4e) (w 0xf5c5584ccd827e 0xfb42638634999f 0x193a1f6c66715da 0x19a430285770f56)) (q (w 0xd1c19147ab8b52 0x334e29787e899a3 0x1d8a53bca770cb5 0x231c006800b000e) (w 0x335e10c8b7899ab 0x33660068007035d 0x3400580071035 0x74c4324cdb9142)))))))) (q (q (q (q (q (q (q (w 0x337e27d864499bb 0xb32347c20d0d1d 0x15440e98c450f06 0x120c5864783851e) (w 0xea40f9858307ce 0x15cc2cc86010bfa 0x154410687830ade 0x2824370876f121e)) (q (w 0x74c14782cd0dba 0x3d407287ea8f07 0x2184106886e961b 0x338e338890899c3) (w 0x2c006800712a5 0x339e338890a99cb 0x9c674c22f04c1 0x39c4334ceb8006))) (q (q (w 0x3a676cb0d0fc6 0x22ec6724cef8016 0x33c60e98bb299cb 0x1992679c4510bdd) (w 0x21c2074cf58cd2 0x3d41684cf78716 0x33ee0bb833699f3 0x33f6171817d06c9)) (q (w 0x2dc67fc28d05a5 0xc5402682149a03 0xfec2ec4d038626 0x7b415581b487f7) (w 0x4040d74d058aba 0x18644c94d0781fa 0x21c44e4d09929a 0x34362b48bb29a17)))) (q (q (q (w 0x343e4b0812d132d 0x344633b867311b5 0x25ba689c4930a05 0x98a4b7c86719da) (w 0x19b43294d1583ba 0xe041d98c3c9a2f 0x1c2a68cc8af14be 0xcec56e4d1b8a2a)) (q (w 0x3476302890295bb 0x258268fc6051225 0x16ec29e4d2196e2 0x1334269870d0866) (w 0x34961248bfc9a47 0x349e28c85150e19 0x2a72694c3dd0b49 0x146468d4a9d89a6))) (q (q (w 0x34ae1d686349a37 0x311a696c13d1395 0x11a42fd4d2f80d6 0x34ce0498c469a63) (w 0x10b421d889b0f9a 0x12044dd4d358846 0x34de1778aec9377 0x15ba5dfc203177d)) (q (w 0x31ae2bb8abd18d6 0x31aa69cc22504c1 0x34ee34187570d76 0x165269ec09312c1) (w 0x2541304d3f8ede 0x350e1eb8ac89a83 0x351626684d315d9 0x98a524ca4908e1))))) (q (q (q (q (w 0x352604b8d4783c2 0x14426a5c3d71551 0x10725dfc327177e 0x19ea046c08d07b2) (w 0x32746134d4d8262 0x19b432388b512e6 0x16e635885b8984f 0x19b44b98a99184d)) (q (w 0x258450e8d209533 0x241c31484f90d6e 0x19b467e87eb0c8e 0x2fca613c8670662) (w 0x1a4c37c8c27003e 0x22c414783130dd2 0x309e101833110ce 0x353e2d48d3f19e9))) (q (q (w 0x24da373c6e70d6d 0x2bfa6a8c809032a 0x1ada57fc529030a 0x25cc508836502be) (w 0x57e43383310cda 0x2b240ca805b0285 0x25841e28bcb0a22 0x16a45f98597003e)) (q (w 0xc4c377876f115e 0x2f2e43d82030662 0x169c22684491561 0x165400f8961078a) (w 0x22cc2a88bf30b32 0x33f43f5815f1796 0x1a4c3b789450df2 0xc4c37786ed0dd2)))) (q (q (q (w 0x219c1018c27051e 0x57e43d83310cda 0x113455883771a31 0x17041e885a08ddb) (w 0xf441eb86ec87a3 0x19b41988aff1156 0x2c8c22f85ee87a3 0x9840c080270f9a)) (q (w 0x241437c836504ba 0x2bfc45583d112c2 0xc521e8c66d0662 0x24140b1ca1102c6) (w 0xcc433686db0dd2 0xf5c4b045a1851e 0x152e227854a8ddf 0x2f2e4cb81590e01))) (q (q (w 0x8cc35886c11a05 0x7c35b8bf30d26 0xcc4336882b115a 0x34845e583648d63) (w 0x191c2d083d10df2 0x219c14783310cda 0x4b46a843d1920e 0x1bbc4cb86c1824e)) (q (w 0xb7c17186b10fd6 0x241c2d283d105c2 0xcc4336824d115e 0xf46433828f1162) (w 0x152a358c27d0f99 0x2a242a34ae795ce 0x152c3e64bcb95c6 0x309e22786b08a97)))))) (q (q (q (q (q (w 0x340e3e68bcb1011 0x1fac0b8818102ee 0x1be44558cfd06ca 0x19b445785a115fe) (w 0x1cbc23845a18662 0x17f430086b30c16 0x265c5048209025e 0xcc43368a9f17e6)) (q (w 0x22cc61385429a33 0x7c4b084f9143a 0xb7c17187eb1a32 0x15442d0897305c2) (w 0x219c147882b115a 0x1be40ac83648b43 0x309e48289970e02 0xa3c36d86e902c5))) (q (q (w 0x60427c854a82c7 0xd9454c87eb02e2 0x58c37c879719fa 0x2bfc4558c2712c2) (w 0x219c14783310cda 0x57c2d083d08a97 0x5c4617415f90f6 0xf4667e83650fd6)) (q (w 0x6040bb8d031155 0x16864578171030a 0x2a664cb82c915f5 0x16860be85a10fd5) (w 0xc5c617c06b0551 0x11044214d0382d6 0x247c3498d029a33 0x80c0e58a0c9a07)))) (q (q (q (w 0x96a506c26104c6 0x3c433d4d518396 0x3556101825e9aa7 0x355e1a783511059) (w 0xeee1e083bb0bdd 0x33121e0c0d50219 0x340c35b4d598866 0x356e0138b229a07)) (q (w 0x303c41681fb18e1 0x19744578ca90b7e 0x2bec18787009abb 0x35861fb8a889abf) (w 0x33f26b1c95d0a85 0xb8c6768d5f107e 0x18526afc8670fd6 0x1aec34146158906))) (q (q (w 0x25840ca89568d77 0x17aa6b2c8af003e 0x359e6ab86550b0e 0x19ec0eb80f105a5) (w 0x4c418982330d06 0x1bac37282df025e 0x2a7c35b8c27132e 0xa3c41588ad111a)) (q (w 0x161c3224d6983d2 0x22d445984f905fe 0x19e433986771156 0x355c32d4d699ad2) (w 0x49c2904d579ad2 0xa3c54f89971412 0x3572290c60310ce 0x22cc30c86171ace))))) (q (q (q (q (w 0x19cc33b88ab116a 0x35946ab85210cf2 0x21ec433815f116e 0x166c09b8b088a43) (w 0x1544458850b0a1e 0x28242fe85ff08d2 0x196c301865d153e 0x355e1948867051e)) (q (w 0x22cc30c86171ab9 0x19cc33b88ab116a 0x22dc32d8d570cf2 0x1484194887b02be) (w 0x1ac445945219aca 0x13e44ab8a1d0332 0x343c1b2801f12e6 0x1be437588af153e))) (q (q (w 0xa3c09683150dd2 0x1532687c32f10ce 0x355e3e6819908be 0x13e450e889b15a2) (w 0x19dc45588b51166 0x1a4468786790ce6 0xcbc09683150de2 0x219c14785211012)) (q (w 0xa3c43d452190f6 0x1ac50646f190ce 0x33b44b282e314f6 0x22c24b2c7eb10ce) (w 0x258428583d70aa2 0x283458a896e941b 0x180c2fe85ff08d2 0x284436e8a090cb6)))) (q (q (q (w 0x33b417189650652 0x219c43d85210fd6 0x57e378815f116e 0x57a290c4550a99) (w 0x13bc2a3415f8b42 0x12540ab46f18c3a 0x15242788454892b 0xa3c4cb49658a8e)) (q (w 0x35763378cb6941b 0x19ec04080f102d9 0x2064348812f0262 0x61457f8af91532) (w 0x2a6416f8afe9533 0x22b4446801f1156 0x19b442888671056 0x152a54cc8b70662))) (q (q (w 0x355c459454b92e6 0x357c138826f09f2 0x22dc2a585a10cda 0x57c43d8a9910a2) (w 0x210c5298a1c95f3 0x9bc45987cd08be 0x152c57c896104e2 0x214443d88af1532)) (q (w 0x160a2a5c8b702be 0x2a662b785730752 0x1b941468d01132d 0x260c166428d8d6e) (w 0x2be610688b09307 0x3532680c40b1135 0x355e3418d4d825e 0x169c2d48a511165))))))) (q (q (q (q (q (q (w 0x354e0758d5294a3 0x22ca4a3c20d128d 0x15c413885751822 0x8140da86850036) (w 0xc4c16988b10416 0xb8416f828f128e 0x1bac372879b19e2 0x2a7c35b87b3051a)) (q (w 0x7c41588ad111a 0x219c0e988ab0cf2 0x152c0af885110f6 0x33c630b84a0851b) (w 0x18562fe86150c01 0x1b946afc3591765 0x19e400f81d30d6e 0x219c43d828d1156))) (q (q (w 0x2922146c15f10a2 0x1ec3424a498906 0x16fc2f64d658102 0x22cc3e6845f1acf) (w 0x2be46b4c27104de 0x260e0e9828f1306 0x22cc3e681970c39 0x2be6457827104de)) (q (w 0x16fc6b5c2711165 0x117c2a44d6d8cba 0xc640b2868a9adf 0x1adc6b688b1041a) (w 0x1b74372895b0dd6 0xca4147892d0dc2 0x59633981d31306 0x1a0a345c1710a8d)))) (q (q (q (w 0x117c57046dd9aa6 0x21ec4b981649307 0x152c0af885110ce 0x5ba0b2c8b5051a) (w 0x288a6b6c9610d5a 0x16fc51086590a9e 0xc64101820d1162 0x2cc218cc6eb1412)) (q (w 0x288e2a485471ac2 0x1b726b0c44d0bdd 0x2a946b6820b040a 0x258441588ad111a) (w 0xf42102c89b010e 0xa3c61381630df2 0xf460ca854682c7 0xcbc4048a2715f1))) (q (q (w 0x58e43381630652 0x28ba360c8af0d81 0x1b7614786c103a6 0x1f344048197126d) (w 0x25bc03a8127025a 0x1fac676817d14f6 0x25be433828f115e 0x6540b58bd70a99)) (q (w 0xd7c18c88090d4a 0x1b0436e8329065e 0x19dc459896f09f2 0x219c14781630cc6) (w 0x654687880882c7 0x22bc10289570b42 0xd8c3608867051e 0xb8416f82e30fd6))))) (q (q (q (q (w 0x2144433887b02c6 0x594146854b02be 0x58e47685c882bf 0x22ac0b2c67915fd) (w 0x81643d88b70662 0xa362d2805b0a21 0x242a18ccd1b10a5 0x1a2469384d31a56)) (q (w 0x1e5c3d2864f047a 0xcc433c87a7120a 0x20ac456888d030a 0x22d443d88ab003e) (w 0x81417782ed193a 0x20b2102c8b7116a 0x1cfc26d435f8b0e 0x173c5ae43638d6a))) (q (q (w 0x310226dc5ed0bde 0x136e26d854b88ae 0x10222e7c20d0625 0x1c341e683870852) (w 0x189410246dd8e32 0x6c6a6420582be 0x1ac341816d02d6 0x24442b782610afa)) (q (w 0x16540e582030412 0xa7c4df85a718e2 0x1dac35b891f037e 0x15443d9879b153e) (w 0x1ac2098d008e7f 0x30444df842318ae 0x16fc2ce83c51ace 0x25be4918723115e)))) (q (q (q (w 0x28be02b822f04b9 0x1cfc4168a7b83b6 0x241c603896f1162 0x20ac45788ad111a) (w 0x22ac33c801f10f6 0x81445a88b302be 0x2be6312815e8e7f 0x1a24691473f8e7e)) (q (w 0x18ec13d82770656 0x309e69a890a96bb 0x31aa620c0fb127d 0x9ec13b832b0d76) (w 0x1be43cd83650aa2 0x20ac45689050f66 0x22d433c815f058a 0x2d7457f46bb90f6))) (q (q (w 0x1e5c3be874b0aee 0x309a57fc679120a 0x2bfc1768ba11a46 0x163c41588ad111a) (w 0x19e4482877d0e96 0x191c455801f10f6 0x31aa57fc8b510a2 0x9dc35786bd0aa2)) (q (w 0x57c162882b115a 0x1ecc3cd82ed05de 0x1aec4558679003e 0x22c445a88ab003e) (w 0x214439f820515fe 0x323c51046bb95f2 0x16fc12681c3120e 0x187a39fc6bb040a)))))) (q (q (q (q (q (w 0x167402f82290482 0x93439f89071442 0x35ac10285bf0d76 0x2cbc2de473f8d76) (w 0x11f41c3870495ff 0xe043ba856d1136 0x16f42ba845108ae 0x17ac2f68b370f9a)) (q (w 0x169c1f3826f04ce 0x176c2a88c450b32 0x191c45788ad111a 0x1e6c54f876b041a) (w 0x19e443d801f0f66 0x2cbe4588d6b1156 0x2cba5aec3e70b79 0x81635d82050e7e))) (q (q (w 0x16f235dc4571635 0x166434483e70ef2 0x1894102473f988a 0x1dac2cc420582be) (w 0x812597c551153e 0x2a62102c8ab030a 0x31ae3448c278ece 0x65c1788bcb0fd5)) (q (w 0x9f437c87cd06ca 0x19b410288af120a 0x16e2647c87b0662 0x1e9c32783ef047a) (w 0x1e441b282ef193a 0x176c48286f90f4a 0xcc4336882b115a 0x34062c7887b116e)))) (q (q (q (w 0x32740cc8c251225 0x29f43e682f10fd6 0x2414404827d0df2 0x81468088b3191e) (w 0x15b2647c8b70cda 0x6d441a870b070e 0x29442d884811136 0x15443278b4f0bf6)) (q (w 0xd941778c9d0f4e 0x1dac504879b0f22 0x2a7c3d986f90f4a 0x223464788b1120a) (w 0x19b4102882b115a 0x22d443d88b70662 0x323e377859c94a3 0x2d6c37786ed12c1))) (q (q (w 0x29444838d21040a 0x15b41d386348ddb 0x2d3c2d888351376 0x193c24080c10512) (w 0x23ec5dc8bd113be 0x1d5c4e687af12f6 0x154437c86fb0dfa 0x34645448a1c8df7)) (q (w 0xbc43f58961115e 0x223464e86fb06ca 0x19b4102882b115a 0x22d443d88b70662) (w 0x1bf637688b114a2 0x9ec3d282771a75 0x154437d864f0f22 0x1bf445985a9193a))))) (q (q (q (w 0x22b444686ed1162 0xcc433682c51056 0x57c45a887b116e 0x170e2e18c908dfb) (w 0x117c3f581990a91 0xd9445987cd05e2 0x154437d87ab04de 0x19b441588ad111a)) (q (w 0x327437688b10662 0x81445b88b50dfa 0x2a242a146ed90f6 0x57c31286ec8df7) (w 0x22d4339896e8ddb 0xd943608bc48dfb 0x19cc48286f91a06 0xd6452d865a8d83))) (w 0x22cc2bb86c10652 0x1bb448287970dfa 0x22d4339887b040a 0x6c1920e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,1835103),(43,11745411211),(55,11677712430),(57,12322848423588720156679),(68,1582191371073917348503010435743750),(70,114363102011531),(99,6899847980176555196550),(132,117659959230615),(133,1657386792527863881),(163,25942769225122153660684405521167855158816384720922),(164,1116992766971658265),(175,117660227911766),(177,1026940026415120593),(178,6510051384),(199,1441205211099496473),(209,80273610948643),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(228,136355885244595),(230,247607957051772773401360482314),(236,10846928735012546469894),(241,100067236446375),(242,95668787273862),(243,100066833784966),(247,891425031574052343069222174790),(258,123159665131606),(265,2028384577127457100133599765872650),(266,10994736874783114616842),(267,10994736881380184383498),(276,837765199746654346),(277,1053944579064430763),(278,1053937981860438154),(279,1053944578930204810),(285,1058448728716075162),(287,9335174030109963845837),(321,16616688732438838669006218255830958086),(326,129207784521867),(330,11289668611578937106450),(333,100067639189650),(334,56221839838157080735432850),(340,11745214507),(343,126034796609696959604080660),(344,102816753819802),(377,614054529363309102598229131288),(380,2596457950850820294415753547317280),(386,16980082805),(387,972895727079022663),(396,2535548817784198423396314243260450),(411,1288077325875019802),(431,75264524651110567131840598),(433,2434136767347830231678982132613144),(441,14794739153262386675778),(454,103375480398456633684475911),(457,12027664488512367419398),(474,132505044328590),(477,16174882953),(480,64684246671374755394920582),(485,1486230763086635018),(486,1486246156249423882),(488,123709554925721),(493,1058463574068936843),(502,4192710258614144095408718211193115768867061794),(508,51989713904173907562283144),(509,1135039063398908045),(512,18582440459704435528984244091115613803768489633749681914372168),(523,1139547061006139604),(536,1441253594174554144),(548,1121528814205788361),(554,1026944424327389329),(557,11745288327),(568,1522263958689046546),(580,1116992771535577142),(586,8006846298075407032460),(589,139104932561077),(592,1085492868750647503),(600,1414162722278686746),(601,1139544862251368657),(621,9187564041576107057297),(623,1121521666105204940),(628,76171477193676829538812052),(629,1026940026482163865),(637,1121521666105114777),(640,1117015867454570648),(642,819754099772031030),(656,8412728726289198088337),(666,14020088512500718198876),(667,65288783422205408773849233),(671,316949224232501754411876810784),(672,8302012231950074986657),(677,1085492868750647441),(681,76473708756678421285077164),(704,15089733922307694616582),(705,13282196226605859799080),(709,131957033337000),(710,136355079848104),(720,14362001441),(729,1288077325875019790),(732,2271899778577775211286597128749090),(733,500916249596007452945072035872107003445314),(734,13429788193594314162220),(737,74962293209729256679489710),(740,14363033802),(743,11585037196439035723823),(745,1135039063399416012),(746,1080994218401956012),(747,11142315338119445266446),(748,1135039063399170220),(775,517250467903359839220105896527952827875362),(776,13577366650333038239821),(778,112443752373287389384572978),(782,1085492869623087264),(783,9335169526508390088877),(784,136355885252788),(798,139104932954329),(806,34714767393885933500583382057903757640672481845282),(818,28455207006),(829,14351864145614343323654),(830,963884133267914886),(831,14499438098204019736582),(832,14647012050793696149510),(833,14315123789751604543522),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,15101263905),(838,1896046233139953702),(839,32644945066126123295170586),(840,3514655),(841,3547451),(842,118211325395022),(843,837768498281513018),(847,3318043),(848,3514653),(849,113813212414094),(853,1117015865104793657),(854,19261292638),(855,14499591230488700059682),(856,117657408774230),(857,14794739135668052885538),(858,14499591248083033849922),(859,28992077918),(860,229255959691314),(861,626472924403067048163498590353),(863,3186987),(864,614089291773495205105934975008),(865,15771844747),(867,118211392684171),(868,1085495067438309519),(869,20335034462),(870,3547439),(872,3186995),(875,3350835),(876,12064621012759039246370),(877,3383607),(878,555396320233978627924774726153220278206474),(879,1630433364417462346),(882,3547447),(883,4722789854223926640666),(884,3383611),(885,3416379),(886,1135024766324490272),(887,129206979223647),(888,1121528813669064864),(889,113257751429198),(890,11695686131284848214050),(891,80273610948675),(893,1026944424058912921),(895,3547457),(896,4722789852024635015190),(897,2028448957264014187361744988487686),(898,14647165200672710262850),(899,3285329),(900,3285353),(901,14942313105852063088706),(902,15052993570294320398402),(903,3318099),(906,3187019),(909,3383631),(912,3481935),(913,3514703),(917,80273610948709),(918,3187027),(920,1080944184179867760),(921,1067478470241165512),(922,111611974123661),(923,3449175),(924,7626800096939074717809861051875424),(925,3514711),(927,33067857343278268256500813882572209388418291269666),(929,307039356319737415769300418588),(932,702641815480746012),(934,846779546028163211),(935,299616552193190518950048956448),(936,3514721),(937,1116972981198831736),(941,184175177777222),(942,936862535436583047),(945,1053922586415644778),(948,1117005962520502327),(949,3416427),(951,3481963),(957,4612231002364838346784),(960,3481969),(961,2434166483349455696831334649880623),(963,1612342547366469679),(964,1666470957663666258),(965,4280126564142317912106),(968,1441220608355901472),(970,188573224288326),(972,12987084341976047943712),(973,3449191),(976,122408203798455938494070850),(977,114363101438023),(979,563016480183779388),(980,76171477306278364961136840),(982,4722911482202540408888),(983,3383667),(984,4722929496601989464156),(985,28186771550),(986,76171477306278364961145032),(987,940948073606862283417062309992),(988,4612231017761222754398),(992,1026919683100868776),(993,14020966716625668972576),(1008,1950089428668301334),(1022,11806492700365767835677),(1023,13355924648406880313355),(1036,1747451634491187234),(1037,927821796849270862),(1039,819735405792378934),(1041,837749804301860922),(1042,13557276811),(1044,134704537428114),(1046,963869287847886934),(1048,13872528070708245995576),(1050,299613226909222224783682666530),(1051,7822338331537795268742),(1053,1053958323832209555),(1055,21542994014),(1057,117661704511693),(1059,1135006073687965820),(1061,940873120095347681622732800057),(1063,11806492700365566509081),(1065,1819509228529115170),(1066,8634103166521948340424),(1067,102816485294234),(1068,123708950970513),(1071,139100771664029),(1136,1085481323139809415),(1137,13429788191944845393964),(1138,2150183021712667094620374800023562),(1139,12322934001327489499206),(1140,24025825347),(1141,24025825315),(1142,1026940026280878283),(1143,113813011112078),(1144,3383583),(1145,1117015860474355808),(1146,9150666047626010296409),(1147,136905372598473),(1148,932357836364963985),(1149,3449209),(1150,3088705),(1151,316949224343254284145827446864),(1152,193520556769360),(1153,1693419988130340952),(1154,27717009502),(1155,227),(1156,4722803383716721328160),(1157,4722803383716452892704),(1158,4464634545523470827590),(1159,3481959),(1160,576519582484316198),(1161,544999334170312792),(1162,15200693644017212915768),(1163,15772303567),(1164,96218408689799),(1165,1026937277300465809),(1166,16980476085),(1167,3547423),(1168,1058448728514674830),(1169,28723642462),(1170,1080949679992578107),(1171,114363101986887),(1172,15033565217),(1173,1013423728900579470),(1174,1396182408629731366),(1175,109962371203209),(1176,16980082797),(1177,1445688469694529562),(1178,1139543212648366288),(1179,125359426371738),(1180,247617025508219547944967749660),(1181,1139543212648317130),(1182,1139513522008596634),(1183,963850593868234838),(1184,55314591967526261657600136),(1185,123155503915032),(1186,3449143),(1187,38689574254271261716135983),(1188,2580767),(1189,123157785616442),(1190,16913268865),(1191,86322065752122),(1192,1134987379708313724),(1193,1008886590141939808),(1194,2028448957264014187371642338213922),(1195,1026944423991443609),(1196,13893214362),(1197,3481903),(1198,1026944424327389391),(1199,138552827412575),(1200,14362984543),(1201,136904298930378),(1202,1026944420837269649),(1203,16926990787607296267698190),(1204,2072805),(1205,2810143),(1206,3247018808625516978190),(1208,8301953677456122576942),(1209,1117010367546572857),(1210,1396148323769171990),(1211,9150593984536427307062),(1212,316941969755201819257287737366),(1213,3416445),(1214,14315123807345938333762),(1215,13892796555),(1216,129205167055014),(1217,132506251927697),(1218,1414163272303042586),(1219,316941969755170293510409076768),(1220,1261643),(1221,136353804197974),(1222,2744607),(1223,2951834874649145196561),(1224,136355549806721),(1225,16644833409),(1226,139104395854029),(1227,4722789854223926706202),(1228,4868288370025977775842528279576590),(1229,117659421892654),(1230,7674777888649368436870),(1231,15369683039),(1232,76473745654666872279998672),(1233,13318999609771288756258),(1234,113261375381550),(1235,14094557323),(1236,138548934582331),(1237,454634856505791655805331191643960242651202),(1238,1135035759427665981),(1239,1612355194635993126),(1240,136353267253343),(1241,136353804124255),(1242,128657893646432),(1243,130303873360014),(1244,15200693644017212915800),(1246,113812004266123),(1247,1117025214578589864),(1248,576512431497592846),(1249,76171477306278365565157579),(1250,16175014089),(1251,1121521666642010272),(1252,11806492736649853075488),(1253,15772278938),(1254,3383659),(1255,4612231016111888072778),(1256,139099966382222),(1257,3449203),(1258,129207784136843),(1259,14094393491),(1260,968389381894357081),(1261,1117021357562339383),(1262,9298244509315087302825),(1263,1711436585998450748),(1264,136355079848103),(1265,828762947891413043),(1266,13688060625574446301264),(1267,4280086008654115258390),(1268,936862532081139847),(1269,968387732895285383),(1270,65289669010057027776749704),(1271,15200693644016407478328),(1272,1135037413930401964),(1273,118211393175694),(1274,1855553419247812640),(1275,38690238179429729010188314),(1276,1085496717980590253),(1277,8633918497494601515146),(1278,1085492869623087313),(1279,2028404384168011861222355525255174),(1280,2170465435547780508135207559380998),(1281,139104865886413),(1282,1135020363916157006),(1283,14429937811),(1284,3416435),(1285,1666400589724663858),(1286,4722789854223926747162),(1287,9187564041576107335884),(1288,1396148323836420118),(1289,1441255793197776928),(1290,136349642858551),(1291,9150422825756194070571),(1292,1085485721589465289),(1293,14430150858),(1294,132506252411087),(1295,129207784038539),(1296,1139543212648317098),(1297,9335169519364047372441),(1298,129206710821018),(1299,139104932765884),(1300,113813010899079),(1301,129205167054990),(1302,16979501117),(1303,1053944579131539622),(1304,139104597450987),(1305,1053955576193826954),(1306,16107552912),(1307,16710811702),(1308,16107307055),(1309,1666385743700254775),(1310,117661972979891),(1311,118211057508499),(1312,136355885293748),(1313,14020088508102268911676),(1314,8412728726839155613899),(1315,68916704763853643288092819),(1316,2373289537630070031098943830769682),(1317,1540279456911474743),(1318,1103507267595632840),(1319,1026944424662982860),(1321,1121521666642092236),(1322,1000363755031165807260345106502),(1323,113643749955257344492765209),(1324,13652221056708732870754),(1326,129206576603334),(1327,1085491219147604166),(1328,1049464071731683532),(1329,9150598488137598763160),(1330,15101141152),(1331,16980475965),(1332,139104060383445),(1333,119311374639250),(1334,15772262554),(1335,819734300642893839),(1336,1288077324331466777),(1337,563016480183746616),(1338,4722803383716721393696),(1339,16980541613),(1340,128656954998988),(1341,8633913996643820470441),(1342,1441220603993653277),(1343,4464634531777025081376),(1344,8855450584058294812829),(1345,916185040805901156987932467227),(1346,13873055053439984148568),(1347,13356005721448725102666),(1348,1026944424662892697),(1349,16174940265),(1350,13873037025297109286937),(1351,134702725243050),(1352,10551960980964577091606),(1353,114363102093451),(1354,139103993348301),(1355,12322934001327489499150),(1356,108816532174566936275124262),(1357,13577312604388730871887),(1358,871548477747684348346489184288),(1359,27918336094),(1360,38690238350587407785787421),(1361,15200693646216236204092),(1362,4722789853673566847002),(1363,53332488683545),(1364,114363102478471),(1365,1085491219147604103),(1366,15101198369),(1367,1950088878576943126),(1368,963884683359764680),(1369,136904298914000),(1370,13208954238649337233506),(1371,130307229155533),(1372,1053959974777635020),(1373,11807055688256434143264),(1374,1612355194636222534),(1375,16175169641),(1376,139104596959411),(1377,15772303565),(1378,792358094423645471338249256992),(1379,1396163716999209010),(1380,1654931),(1381,977399330197004442),(1382,38690090808156715087233056),(1383,12322934001328026411082),(1384,1288072926284955665),(1385,139104396075189),(1386,14564368538),(1387,1139544862251368652),(1388,123615875086320927223398406),(1389,1012721393541574235948188811274),(1390,15089999657227509891106),(1391,16617114724944771795730637837180223498),(1392,123709018054801),(1393,123708816728209),(1394,15089909585234358534178),(1395,68917073685200126589739153),(1396,1288108114817843226),(1397,1486230763086635051),(1398,2535581007851665260734022372622370),(1399,1261651),(1400,679963),(1401,9334894762398818926739),(1402,4722789869618968395801),(1403,14094573773),(1404,136903560478806),(1405,576512431497625622),(1406,129206509420686),(1407,2515296122368525333366585419956258),(1408,7896143326083259367563),(1409,139104597450957),(1410,139102516641946),(1411,9298240006267967496396),(1412,96218677207186),(1413,188022327394323),(1414,117657945169943),(1415,1288077323928805393),(1416,2271899778577775247328590166507564),(1417,9335174029561348923596),(1418,1720347),(1419,1654811),(1420,614427),(1421,9335174027361922941128),(1422,1720395),(1423,680011),(1424,14094147731),(1425,128105319817350),(1426,139104865845460),(1427,103366642786331),(1428,199018853261386),(1429,9335137998015148269772),(1430,76473192009122789901680778),(1431,576519582484348970),(1432,139104865845465),(1433,103366643826845),(1434,132505110683753),(1435,16175169737),(1436,1139543212782403790),(1437,103916064104594),(1438,12322848430735546228806),(1439,7504778785666993704644188555509826),(1440,1067481768373346442),(1441,67963555842068352477073370509482319890),(1442,1378133375638200343),(1443,1139547061341741268),(1444,13652112894997371207764),(1445,132506923581645),(1446,14020102025498824507437),(1447,1630361895557636173),(1448,6937411060434858232601497146245154),(1449,842273197286178962),(1450,1117015867454570701),(1451,139103993028781),(1452,139104865648749),(1453,15772336333),(1454,13429788193594314154028),(1455,139104932552885),(1456,846779546498138282),(1457,14363033675),(1458,10551960978765352484889),(1459,16711844042),(1460,15906521293),(1461,576524530555273298),(1462,6383294111765278867592),(1463,1085497268139466957),(1464,9298240006267967553743),(1465,119311374639306),(1466,977398780843909322),(1467,129207180632271),(1468,103366643761299),(1469,61661120465599488792330378),(1470,8670987639222433071242),(1471,277328793864084120747364335632),(1472,14757656497436332810258),(1473,112443752373287389384835154),(1474,134705946730703),(1475,76473745650166571388731592),(1476,14362992845),(1477,9335169523212539822280),(1478,65289890366482862352572564),(1479,136355885244596),(1480,936862535503929483),(1481,1612355193629237289),(1482,76473708761182573084483798),(1483,9335169523761154588851),(1484,7933036814230610911367),(1485,968388282986668167),(1486,231454177771558),(1487,247614002861602096447494873094),(1488,1842034376712814626),(1489,1012667294590698783961849856034),(1490,12212194965348715659298),(1491,136355617013933),(1492,114852675792886373519163437),(1493,842273197621723275),(1494,788210208669253766),(1495,111612175433867),(1496,114363102257291),(1497,1396148323836420134),(1498,129207784562858),(1499,113648177637705798149472344),(1500,203417436643410),(1501,196828218540070),(1502,29922832695026112912244742),(1503,13356284980362904166498),(1504,76171182131347188388020378),(1505,13872528072909483999288),(1507,139101979771053),(1508,199018853261354),(1509,8412728695499181465745),(1510,57128607994349596349423751),(1511,119311374540934),(1512,203417436643378),(1513,1121528814205796553),(1514,129207784546474),(1515,1085491219280551951),(1516,13825851438),(1517,12322848427437078470670),(1518,4722789864668481716246),(1519,1008906378531954727),(1520,1135030261869445181),(1521,927843788289327131),(1522,1080966175620202523),(1523,1008892084880891931),(1524,871548477895258300936769241117),(1525,1085496717980573866),(1526,138554572284028),(1527,12987016787981905813536),(1528,827016489392373914592583696398),(1529,563001634427650090),(1530,1053946229137170570),(1531,102265051635847),(1532,1026919682832433320),(1533,842269349062525062),(1534,103366643802282),(1535,1135039612953886892),(1536,111062688153747),(1537,101716571013289),(1538,9334894774494990540970),(1539,139104865886381),(1540,1139539913509036205),(1541,1080977166776803345),(1542,9150287705671201398812),(1543,1085495068847775956),(1544,139104396075240),(1545,139104596992181),(1546,1053944578930204827),(1547,12013748371),(1548,1134986279055695888),(1549,927841584635502646),(1550,1139513522210095274),(1551,6899847980176219652230),(1552,101716571005070),(1553,1058470170803527855),(1554,15100805209),(1555,123323642009942486371598374),(1556,96218610016391),(1557,788223404419457159),(1558,788223404620783751),(1559,11744403471),(1560,15771869323),(1561,7302553858654636794423069062586440),(1562,1080994218401956011),(1563,1053944579802652841),(1564,914332989407846546),(1565,1139547610761617589),(1566,1085492869623120084),(1567,1139544862318469329),(1568,64684283546847403920375894),(1569,14094393501),(1570,13355929156955920621615),(1571,129206576603278),(1572,1013423729169260689),(1573,83568655515672),(1574,1117015867252736089),(1575,824239005419749462),(1576,1080981022584717456),(1577,8634085116382599127127),(1578,76473561182725833286451372),(1579,128104850071694),(1580,1135044011470176425),(1581,8855364996965891448886),(1582,8412728725739174199456),(1583,927841582420713487),(1584,9335156008563756302517),(1585,1058469621383159953),(1586,1080963974248079414),(1587,196819762872358),(1588,128106460790951),(1589,59485386977856219074107836744107081762),(1590,9298086833846011830353),(1591,7600761199081552486428),(1592,1067481767030939814),(1593,130305752514731),(1594,13557252179),(1595,76171477306280015973154984),(1596,886437914542878050476154732583),(1597,1974501),(1598,1135020364117237831),(1599,99517480624262),(1600,74962293209725405503021223),(1601,7896138802688328556678),(1602,14094123083),(1603,138554169589859),(1604,1135043453861634153),(1605,8855450584058294812816),(1606,936862535235526801),(1607,1062978719844057183),(1608,8707921672960638042284),(1609,14462490573459618586630),(1610,123709018415303),(1611,9298240006267967209642),(1612,1117021358032502889),(1613,1116991675178483832),(1614,1135024761962668118),(1615,76171477306278364759810248),(1616,1067447680156934282),(1617,7674777876003038527624),(1618,6789226075725204103318),(1619,55617340012340322191499411),(1620,139104395690157),(1621,138555109974133),(1622,9298276004824792498293),(1623,8412557571359201657000),(1624,1135039055613829232),(1625,2028392006581302911773276692037642),(1626,1612355194636296262),(1627,13872528070710125273144),(1628,111063292403859),(1629,129205234262191),(1630,15089733908563463725062),(1631,13557522589),(1632,68915671624569631903293594),(1633,842270998262898835),(1634,279804675123381625398302769186),(1635,76473708756678421285118124),(1636,824254950485901447),(1637,2028374673607142817089751238328326),(1638,102816082641051),(1639,1058463574136578248),(1640,1139513522210095258),(1641,113259898986520),(1642,1053941280395296874),(1643,846779546028318867),(1644,8412526040113959207050),(1645,927840490828922958),(1646,927841584031326247),(1647,75264635327079107953885337),(1648,8633913996085943459883),(1649,4464548966684787605536),(1650,1008905284121591904),(1651,4464548966684519170080),(1652,8633913992245572386954),(1653,8633913992245572591751),(1654,117659959230487),(1655,564555065922452710034360025104),(1656,76473745672688417816322255),(1657,132506722099345),(1658,233104854622302),(1659,12322848427437011320879),(1660,1396163716999208998),(1661,1288077325874995226),(1662,1441222253529718809),(1663,11437247068317056942099),(1666,14905496164052754554914),(1667,968367938397724810),(1668,134705208270977),(1669,1008919572671488015),(1670,11437454258090581360695),(1672,16644964481),(1673,9150688561780017922200),(1674,96218609991815),(1675,1711436585126035516),(1676,123709421117645),(1677,122408351372412926619615298),(1678,1693422187489140824),(1679,563016481458864216),(1682,1067455927769473194),(1683,123315045737123898500644930),(1684,129207784259723),(1686,129206509330589),(1687,129206576603151),(1688,203423812059234),(1689,1058460275534323857),(1691,20771641885508747572701023550583504930),(1692,129204361478283),(1694,963866537256673375),(1695,1914089222441812010),(1696,113811198918795),(1697,15772278931),(1698,20771641885508748052392930660361502754),(1699,100617059156103),(1700,113811735830663),(1701,129206576603271),(1702,14351864159359312551942),(1703,4612194984015730294826),(1704,96218677100583),(1705,14351864157160289263626),(1706,96218408665131),(1707,2028404386283927211470834052063238),(1708,2292159902540046377451316576682018),(1709,128105319817359),(1710,1693419988130340920),(1711,1396149423549374502),(1712,132506722246863),(1713,1026944424595849423),(1714,14942159963120948363279),(1715,139104396075216),(1716,9335110970918885310511),(1717,131955757334575),(1719,132506251952273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac13089d11829 0x282452c812702d6 0x248c54f86910ed6 0x1bb436088b10aa2) (w 0x214a360c8b50ce6 0x16241c046fd9aca 0x142c41486568eaf 0x31141e285a71592)) (q (w 0x2a7c3b58551165e 0x35a4458887b041a 0x22d433986c110a2 0x1b0657c86ed040a) (w 0x29e23d5c907191d 0x2c9450e896f891e 0x1eac59886571406 0x104c62847ab840a))) (q (q (w 0x52c1a989d11a7a 0xb04247850f0a16 0x195c59285430a8e 0x8143d58b310cba) (w 0x29e23d5c6c10dda 0x241c5c78a1d0b86 0x195c1608b311406 0x1eac4288d6b0cba)) (q (w 0x2a32160c6ed040a 0x170e2c9876d11f6 0x2dd454483c50fd6 0x22bc2268a1d0976) (w 0x172c458855112c2 0xb042d388b50b7e 0x1eae37686c1040a 0x150a4ddcc630d61)))) (q (q (q (w 0x24fc5208ac90826 0x92404a80970cb6 0x26ec2ea81c3136e 0x1eac4b088b31712) (w 0x1bb416086c1040a 0x21443d58d6a840b 0x8160af8625040a 0x2592160ca530a8d)) (q (w 0x28b431b46c18332 0x8162d082048ddb 0x20023d5c605102d 0x8645ff496585ca) (w 0x26ee09e8cc0936f 0xd5a528cb27059d 0x296e19183270482 0x1a76340869d0265))) (q (q (w 0x108c0564af9817a 0x2f1604b8262964f 0x3056282858710e1 0x323e1b3836b0955) (w 0x72c129826300dd 0x1bd41a14d0180d6 0x1bd61c587868687 0x1a72681c2df0d05)) (q (w 0x25e2687c07d0106 0xe161c284c10852 0x9924bcc0771381 0x1d43de4d21812e) (w 0x1f2c21687d69a47 0x130c46d4c0b9816 0x34ae29e853b0876 0x114469ac5870bdd))))) (q (q (q (q (w 0x35a603283809a77 0x52650a81490fc5 0x39c6b6c08702d9 0x35ce0ed82629ae3) (w 0x242a66cc00b19b1 0xd2c6544d75885a 0x1f6417287c49aef 0x35ee2c485ee9af3)) (q (w 0x2d0602f859b1681 0x23726bec1c30535 0x1dca6bfc8130682 0x145c3864d818cf6) (w 0xce43444d838a36 0x361e33c88aa9b0b 0x228a654c3511951 0x18d26c4c8a51ace))) (q (q (w 0x54a6c5c55d0ab2 0x9c46bf4d8d80c6 0x32bc6684d8f86ca 0x2b746934d918016) (w 0x1c0068cee9b27 0x3656032814e99df 0x46a6cbc3511b19 0xd3c0a84d9981ae)) (q (w 0x285c46b4d9b81ae 0x14de17b8536942f 0x95a34cc69901f1 0xa8417946cb8d96) (w 0x367e2c48cf29b3b 0x254a6d0c29f10a5 0x193a6d1c139026a 0x6443de4da58556)))) (q (q (q (w 0xe2c2b941918316 0x36a602486849b4f 0x36ae45185a91149 0x20526d6c3451059) (w 0x1da4432496592ca 0x14141728c9a8ed3 0xd441a786969b5f 0x13cc06c811e9b63)) (q (w 0x1304214890a9b67 0x1c00687309b6b 0x22544aa400b8016 0x53a6dbc83d1192) (w 0x1c0a123c355048e 0x10a40ea835588d6 0x244425283c9078e 0x130c67b8bdb1616))) (q (q (w 0x1cdc33287210716 0x241c50f43c78f66 0x36ee0e98c669b73 0x1eb26dec12d02d5) (w 0x32dc4434dbf8986 0x83446a4dc1910a 0x5e45484dc3910a 0x37160ba880a82f3)) (q (w 0x371e3e3812d0f79 0x229a005c8cb0015 0x1eea6e4c7e909ae 0x372421787d909ae) (w 0x33ba6e4c53b0a7a 0x1d43e34cef8fa6 0x1fe426b88de9b97 0x1fa45f18a709b9b)))))) (q (q (q (q (q (w 0x374628e88149b9f 0x374e46e851d1025 0x37563fc84c5116d 0x22a26e8cdd111bd) (w 0xf5c5be4dd79b56 0x13140bf8af49bb3 0x2bd62df8c9082ff 0x28f21edca1f07b5)) (q (w 0x4f46218323160a 0x28f62c38200943f 0x2372283c37b0a0d 0x83446c4c9194e6) (w 0x133c3864ddb9112 0x5426eec433086e 0x189445a4ddf8652 0x324446d4de18c4e))) (q (q (w 0x1f5c60c89029bc7 0x24144f74c198fb2 0x25ba6f2c57713df 0x196c32e86210ba2) (w 0x23546588bd08ba3 0x379e2a88a5892df 0x37a6093812d1022 0x169229ac51d0a69)) (q (w 0x14746374deb835e 0x29d44858c6d98da 0x314e62988b098df 0x13163ee84c51011) (w 0xfea650c24b1941 0x694682424b8496 0x34161a68db087f7 0x5e25edc52b17b5)))) (q (q (q (w 0x9c5e641798a52 0x2f362958cf68a53 0x26fa54ec5271539 0x70c30f49bf98f6) (w 0x322e2468c8a8c3f 0x32ca109c1a70425 0x32c6534cb3834e 0x2c462ad8b10994f)) (q (w 0x2b9a2dcc55b0b71 0x64c5e54ae78326 0x14ae2958d709797 0xa0a57fc55b15fd) (w 0x71426d42838352 0x2f762978bdc89b7 0x287a292c5251a55 0x19dc3074a1f869a))) (q (q (w 0x2a763388a9c8c1f 0x2f6a293c5270db9 0x281448146dd885e 0x25bc46d4cf7914a) (w 0x306621d8c1892df 0x143c23d837b1465 0x22cc6588a569a57 0x336252bc7f511b6)) (q (w 0x181c4aa4d71848a 0x196c5018c609b63 0x16a445e4ded838e 0x37c62ba85f09bdf) (w 0x37ce3ec84cb0f75 0x18842a18b8518a1 0x2a42310c65b1482 0x1c845ed4df581ce))))) (q (q (q (q (w 0x298c23285489bef 0xacc63f82da88cb 0x27bc5398c888567 0x125624a854694c7) (w 0x152263fc4691885 0x13c430e416382c6 0x323c4464df98a8e 0x37ee1248c96991f)) (q (w 0x32426fec2990361 0x130c43e4a6394c6 0x45c0487b90f6 0x37fe30287f89703) (w 0x26fa700c64d0c6d 0x14743d549bf98ee 0x1023d5c6530c9e 0x1dc4b640418776))) (q (q (w 0x1f6c3fc88a918fa 0x37143e743bb916e 0x37d440a41918322 0x31de45a87f7110e) (w 0x222443e8aa11005 0x230c26188b69b8b 0x15bc00e8b9e9c07 0x381e38983929c0b)) (q (w 0x202a704c0510425 0x2bb43264c0d981a 0x382e09683148c9b 0x36f64448dbd102d) (w 0x20b464d84c319c9 0x22cc26188be9c1b 0x1ab463b4e0f91b6 0x31de43d88868d5b)))) (q (q (q (w 0x38461c181cb1221 0x242a709c1cb04c5 0x30663d988fb1832 0x38564448d1f1109) (w 0x2f0a69cc08b1a71 0x373447a87970aee 0x325a47aca63120a 0x7e40f24bc3835e)) (q (w 0x1fd468e87f883f3 0x9245bc4d1d8f2e 0x24141788d1c9b9b 0x189c2988c4d11ea) (w 0x347668f895091eb 0x29d268fc27100dd 0x15ec0c28e178632 0x241417687970c6a))) (q (q (w 0x232446e8cb11922 0x1bc68f883d112a 0x1e5c4de8cf69923 0x2f0270cc9051aea) (w 0xe0c4d74bc193aa 0xb6c04981cb083e 0x1e6c16e842319ee 0x339c60c8d750f2e)) (q (w 0xa6448287b314c6 0x324470c8d1d01f6 0x2daa47ac18511ea 0x2a842a8881318fe) (w 0x8845e04c1991aa 0x325c6e687309783 0x2f065e082230b3e 0x32c45e081851831))))))) (q (q (q (q (q (q (w 0x241c64888f511ba 0x2f063138e0e91eb 0x15dc3dc8d370c6d 0x20ac4468c9d0f22) (w 0x1be43cb86271c06 0x13342618531120a 0x189c2d04c1989a6 0x23d45e084c31832)) (q (w 0x189c10248f58a62 0x331263fc4c31833 0x23ac4898c918916 0x10dc6c5857711d2) (w 0x1e5c3cd82ed0866 0x1ecc5318ce714ea 0x20d267bc185120a 0x347631a864f047a))) (q (q (w 0x1e9417685190a2a 0x241453187a70f2e 0xcc46588895107a 0x23d470a8cf711ba) (w 0x364247ac8f518fe 0x364267bc3250696 0xe0210eccf7043a 0x31a1cac39512b2)) (q (w 0x6ba063c0fb035e 0x33de19283230532 0xf1a620c1031881 0xf6446a88a5010e) (w 0x20f4459851107ba 0x1bc31388c9112a 0x166c32b43c79a3e 0xbc453f86030a22)))) (q (q (q (w 0xe2c593898694ff 0xf141eb88a5013a 0x29b40348a391592 0xbdc07d82db03f2) (w 0xd2c66c8a7f0fea 0x22cc7078329069a 0x33dc596832719a2 0xf1c39882990c4e)) (q (w 0x232c47a806f0a62 0x4fc398409d9a3e 0x2741e3c14103f3 0x3204ec1851a3e) (w 0xec6cb8151069e 0x129c102498781aa 0x95c2b5840e94db 0x370c4528599010e))) (q (q (w 0xf141ee83d911aa 0xcbc12886e694ff 0x1442593c81302d6 0x1c8c366876b14fe) (w 0x1bc49186b7153e 0x2c9a53fcd1f013a 0x1bc49186910276 0x347c53f8127110a)) (q (w 0x370c5974a7f813a 0xe0c4528a5d11aa 0x11e410284a5179a 0x144428783c508d2) (w 0x1cec3918ce70846 0x2c9e3988c7f1246 0xbc42f984a501f1 0xe944f786350ada))))) (q (q (q (q (w 0x1c9c34d843d0af6 0x20403d867b0002 0x2bec0b58075010e 0x1a4439d879b07d2) (w 0x1ecc6738a750f2e 0x225441e89051246 0x2c9c63f8127016a 0x1bc1628a7f0e62)) (q (w 0x2760c28d1f013a 0x10dc07ccba11b05 0x362c413888b100e 0x1e5c6ba8ce714ea) (w 0x3e45f7469b920a 0x2024415888d115a 0x130c26986271136 0x26f41b282ed0d36))) (q (q (w 0xd3448286f90e96 0x3e611083250652 0x379448982ed1921 0x1e6c2bb88e911d6) (w 0x24143cb8d8b0f66 0x339c53a8433086e 0x3e4393cc7f0d37 0x29fe1128d2881f3)) (q (w 0x3e604e80f911e9 0x3e607c81410e4d 0xd9400682dd1949 0x310466883290696) (w 0x1fac457829919ee 0x135c3138b27927e 0x241437c869b0986 0x3e404e88f50e4e)))) (q (q (q (w 0x88c14c8326979b 0x329606489d69923 0x329416d82dd1599 0x313a566c4c30532) (w 0x3e409f869b0986 0x3e60c28727179a 0x1a6e10e81db00ad 0x25f400980b90cf5)) (q (w 0x5e428b816b132e 0x20f44098be5065e 0x248c34888c9112a 0xf40554179910a) (w 0x1eb417887f50326 0x1d0c23e848b0702 0x302c54e8179028a 0xf6402983d5114a))) (q (q (w 0x108c1f4851100b2 0x232444a8a7519ce 0x24143a580451196 0x191c298869b1782) (w 0x31c16d40ab9196 0xb7417881db0fea 0xd1c1a581650016 0x23d467b82990652)) (q (w 0x31e07c8731013a 0x1ac2a88a8302d5 0x22941eb841f11aa 0x22cc25283830716) (w 0x143c1e2846908f2 0x1a4467384231592 0x28243b589230e76 0x22143988c7f153e)))))) (q (q (q (q (q (w 0x27447a80ab018e 0x2ae0a0809d81f2 0xbbc05c823313fd 0x5944cb86e705da) (w 0x4c09d8813065e 0x248c57d869102d6 0x20f402280ab110a 0x49c07c88c9112a)) (q (w 0xca421840ab813a 0x6d40098da8818f 0xbbc119816b02f3 0x594373869105da) (w 0x204c197892315f6 0x2d409f8885026e 0x225441e80ab0e62 0x27409380f91192))) (q (q (w 0x9c446d409d830a 0x3e604e885d0157 0x76c10e8cc11ba1 0x229c0458bef04b6) (w 0x1d2c13e89bd0fb2 0x27446d88cf120a 0x3210ec0f90442 0x3ec14f82db03b6)) (q (w 0x22d40bf87f705e6 0x9dc13d82dd0c4e 0xc9c194821906ca 0xb1448286f919ee) (w 0x1d4c14c88db119e 0x5fe07c809d043a 0x14441e28acf1bc1 0x10c66d28364843b)))) (q (q (q (w 0x26ac19885a91742 0xe2c59e87430e1a 0x1c8c3d286f91b6a 0x2fbc242842d1246) (w 0x1a6e6ba89050e96 0x1c8c4bf821d114d 0x87604e88db1246 0x107c46b8e1104c5)) (q (w 0x1c9e3ec8093188e 0x1d2c48485250846 0x10ec3934525920a 0xa845d047278846) (w 0x4b46c18165132e 0xf5c5fa485d865e 0x64c33e826102a2 0x35413e87d90126))) (q (q (w 0x3134260885d102a 0x14c429287271216 0x3e446688971082 0x221c45a821d0ea6) (w 0x3e604e88db02fe 0x36d434d885d17dd 0x24143a580f9114e 0x233444b8841116a)) (q (w 0x2740bf888711b6 0x5fe0a080f98c4e 0x87613b827b1b39 0x29c4197899702ca) (w 0x248c348813b102a 0x189c4438127116a 0x27446d82c502fe 0x4fc3a9417f81f2))))) (q (q (q (q (w 0x3e404e817f0a4b 0x265c087821c8d37 0x205419786ad02ca 0x1a6c09b8627110e) (w 0x236c162817f0ea6 0x61407c8127013a 0x6a40d58600813b 0x5fe02f8b9081f3)) (q (w 0xaca10ec08b04c1 0x88c60f469b8562 0x20fc59346ad9922 0x385a393c4c309ae) (w 0x18143c886350af6 0x241437c87b311f6 0x6a45528820907f 0x26541c0485d834e))) (q (q (w 0x28c4542893491eb 0x1ecc67388fb0846 0x2884120861e9357 0x110c47a461f95ea) (w 0x1e4468e4a8586f6 0x1be428a86050662 0xfa448287a50f2e 0x9725c8c90b14ea)) (q (w 0xd646df4bc183b6 0x2f36194865b0c06 0x2b1648286f91589 0x2bd6510824115e9) (w 0x33da5fac05f0a21 0x1b0c356474d8e9a 0x1ecc4e98a0a9817 0x324663e84a4983f)))) (q (q (q (w 0xc9c1408c1f116e 0x248c39d83d900be 0x1bdc41f8950983f 0x11a441d8c1f0346) (w 0x1e5c28785111b16 0x2eba60fc06f120a 0x193a5d7c51100b2 0x2cd63028635166a)) (q (w 0x241421187970f4a 0x1d34194809d1216 0x15443b58bbe9983 0x254446c8a9f0532) (w 0x2efe60f8baf1982 0x2fd667b8bf50649 0x1cac0d186f7107d 0x7940fd85ea8e57))) (q (q (w 0x1444064859b05b6 0xc9c3bd82dd0a1e 0x1cae037872b0532 0x144423483d71921) (w 0x22dc491873b0a1e 0x2fd419486c30e56 0x189c04e8bbf1816 0xca418c86508d87)) (q (w 0x22344568c9d0f22 0x14c47018bf51056 0x1e9437c84d30986 0x1b0c0378627120a) (w 0x15445778b6a8633 0x130c3138c9d1162 0x88c69446c38d86 0x241c36183190d5a)))))))) (q (q (q (q (q (q (q (w 0x1a242938d888633 0x18040d5836d0aa2 0xf6402f83270502 0x2cb2293c723008a) (w 0x11f429346c38362 0x36c2293c46908f6 0x18042ff81ab06da 0x149c23983810746)) (q (w 0x17c193828104ce 0x20ec17682ef0d86 0x25a45628d8b08d2 0x274c28785111406) (w 0x1ecc1f484230f2e 0x29d448589051246 0x27418c806f0bb6 0x149e18c809d1356))) (q (q (w 0x15442118d671161 0x1cb46c18b491212 0x18c417688190d12 0x9ac37c89d306ca) (w 0xca448287b304ce 0x20ac4468809115a 0x13342618bf5143e 0x149c037862709a6)) (q (w 0x6da293c09d0632 0x2c9c2ba81fb159a 0x1be417885ef17f2 0x242c4828ac50846) (w 0x189c1948baf068e 0x149c603874d12d2 0x2ebc393809d0632 0xc6618c85270c4e)))) (q (q (q (w 0x1a22293c3770f51 0xdb46938add169a 0xeb42348b6b0356 0xbbc31a8d8b0a1e) (w 0x29cc3cb87a505da 0x18144828a751216 0xd941778afe8c63 0x164c304830d0412)) (q (w 0xf145b586010b32 0xfa4287851108d2 0x154437c89d30ed6 0x1ecc54f8a751216) (w 0x211444488d9120a 0x812361c5db0c62 0xf5c4a884791922 0x143c288846907ba))) (q (q (w 0x1b0c31889230e76 0xc6463f809d0632 0x1b0e6f387f28c63 0x40e06f810314d9) (w 0xacc3a1814506a5 0x195c32d847d0b9a 0xace323882908f6 0xb6c47a8d7b03c9)) (q (w 0xe9415980cf08ee 0x189c10284a506ce 0x11a44b483e90846 0xace15b8ac083cb) (w 0xbc4361810303c9 0x143c562846905ba 0x1e5c53a890b1b16 0x274c491873b120a))))) (q (q (q (q (w 0x187c54f876b0f66 0xc6404e8631120e 0x552081c31918fe 0x33546f48155869e) (w 0x2f04061816b0e6a 0x8bc3b1806b0126 0x220c45183d9083e 0x1444287838b1bce)) (q (w 0x143c23484a50706 0x1cec4e9876b0846 0x2a7c4d5890b0d22 0x130c60389230f66) (w 0x40c3188627040a 0x1062081c319013a 0x14743d341e58942 0x5043a489510682))) (q (q (w 0x204215bc13d027e 0x1b9c1068ddb1542 0xc662988dc51352 0x242c63784231525) (w 0x4ec18c806f043a 0x2e4210ec12700b6 0x208c4a886f70346 0x1ac59a8dbc8347)) (q (w 0x26a4373820304c2 0x1e5c3d286910846 0x24144918dc51216 0x4dc18c806f0a62) (w 0xadc093821d0346 0x40c04e82b718fe 0x147426182f8843b 0x189c4a8893f0682)))) (q (q (q (w 0x275409e813f0e92 0xade10e89070206 0x9fc44c8d651b79 0x6d42dc86cf0f56) (w 0x8cc15082ef0d5e 0x1b9c4cb8365013e 0x362c48b89a918da 0x1e5c3d2869107d2)) (q (w 0x29d44858dc50df2 0x14c442e89051246 0x2d406681370b1e 0x241c4ea81270346) (w 0x176c10e82b718fe 0xb6a066c103013a 0x2b140d881ad05ba 0x313c2618afb01be))) (q (q (w 0x40c093813f0282 0x2f3437341a3819a 0x8763b18823041a 0x17341a9870b1b41) (w 0x195c32d8367074a 0x11a4414847d094a 0x17409d850b0b92 0x49c42e8205043a)) (q (w 0x242c1f489230e76 0x24143cb8d8b14ea 0x2a4c5748bac843b 0x2784638427f824e) (w 0x2ae41bb85ed0bde 0x280c10e806f04fe 0x248c48586910846 0x68c066809d0206)))))) (q (q (q (q (q (w 0xb6c0fd85ee843b 0x32e06280cb194e 0x98213fcac505ba 0x9fc603822f15d2) (w 0x248c48586910846 0x40c093821d0012 0x8760d180cd013a 0x9fe02e80550cf9)) (q (w 0x68c63f86270439 0x197409b8352843b 0x27545d381af15a6 0x68c10e85bf1442) (w 0x40c04e8907019a 0xf3c28640cd830a 0x68e04982608207 0xd5210ec451083d))) (q (q (w 0x114404642b788de 0xbe629688b0811b 0x11ea18cc3cf14a5 0x29ac28743559916) (w 0x1b0e29682048c63 0x266a367c14b0cb5 0x1bde29688b304e2 0x2cc43f585a70b85)) (q (w 0x267c50e84bb1512 0xf1422686251366 0x170e00f89611556 0x17bc29383bd1879) (w 0x14b42a885c30f6a 0x267c37b8aab089a 0x258468c82f90c4a 0x2e3c2874527803e)))) (q (q (q (w 0x197432b831d068e 0x25846a485268b87 0x2c1c18e865a8a4f 0x241c37bc3d70b4a) (w 0x11044ae8511170a 0x149c1eb8aab1552 0x7c4cf89610d86 0x1c9e29788a08a4f)) (q (w 0x2f42395c17d0fd1 0x14bc452472d940a 0x149e31385268e6b 0x22a23b1c52f1035) (w 0x14b449f477b8a5e 0x206e29688b28f57 0x170a41fc2991659 0x4fc14c8327186a))) (q (q (w 0x1b0c31289611712 0x38022e1c5270f56 0x273447d877d0f4a 0x273c54384d10eda) (w 0x15442d485770cc6 0x23ec3d287b68d87 0xf14543876d139a 0x14b464e85511592)) (q (w 0x15dc2e1895f0b52 0x198c17c86251366 0x350c29387ab1036 0xbe64b085270f56) (w 0x14422e1c82915ad 0x9fc28847b78282 0x258429382f907b2 0x9242e842f98c4e))))) (q (q (q (q (w 0x11cc59285d50386 0x154454345d194f2 0x16a42f2877d139a 0x14bc451485d8cc6) (w 0x1ebc2348bb892bf 0x17941e2877d0a16 0x198c2bb860510ba 0x24324cdc95f0b52)) (q (w 0x32ac2a889cf0f46 0x16a447f47a3918e 0x198c46388d31956 0x27945dc48ff8aee) (w 0x196a486c6630b52 0x2cc40e182491482 0xdec1f985c89357 0xf6454985109367))) (q (q (w 0x113429387ab139b 0x32a3d5c2f9003e 0x23d42c68ad503fa 0x32e4ce8cf3138a) (w 0x2f0406181550019 0x287c09b822f0a1e 0x32c69e80670336 0x2cac4d58bcf083e)) (q (w 0x28742a48a531512 0x1134421899f0a4e 0x1eac00482f9003e 0x150437789c28197) (w 0x1134421899f14a6 0x11342a44155803e 0x28722c6c01f0a4f 0x7c065858d02aa)))) (q (q (q (w 0x138c47a40cb85f2 0x12b4285415589ba 0x17ba17cc01f14be 0x11340aa458d8ac2) (w 0x258431380ca82ab 0x14bc43c40cb8c4e 0x1eae29787ca8ddf 0x267653c83dd0a15)) (q (w 0x139452783f71661 0x14b629687cc9357 0x14be065852f10c9 0x2ee423487a90a15) (w 0x181431c87970f5e 0x12ec3318a030ef6 0xba43938a4f09c6 0x26c42a184e719a6))) (q (q (w 0x14bc4b0801f1566 0x88c5ec463992be 0x275657b8a789387 0x7c5928ab70ba1) (w 0x2786172852e8ba3 0x12bc39a8b1d139d 0x7c2a186390976 0x257c4b086231362)) (q (w 0x11cc4fe87348c73 0x18e421189d51336 0x188c4d88727003e 0x12bc5b4463992c2) (w 0x188c00f8a4f1662 0x11cc4fe85d092bf 0x1dec4af854313aa 0x188c393801f0c72))))))) (q (q (q (q (q (q (w 0x12bc56145d192c2 0x31425c4639949e 0xe7e4b0839f0ec6 0x49c0b8866313ed) (w 0x257e13789a48ec7 0x117c3d5859b199a 0x88c4af459b803e 0x1d8c377859b0b3e)) (q (w 0x150c297845f0f56 0x142c287854713c2 0x9c44d2459b803e 0x80c25886ef0446) (w 0x1e042f285a70b3e 0x18dc3cf879d0d26 0x49c2cd87350aee 0x108c29786630a1e))) (q (q (w 0x181400f89e10a86 0x1bbc4e1859e8b37 0x179414785a704e6 0x1e743d787811416) (w 0x1eac2bb86370f2e 0x11cc4fe84550e6a 0x198c302859b08d2 0x108c297872712c2)) (q (w 0x166e00f89e10a86 0x197418e814b17ed 0x11642df8a21073e 0x1bb44c2439f803e) (w 0x1e143bf869311f6 0x9041a946ed8cc6 0x195c32e8a810c36 0x17942d38b250b3e)))) (q (q (q (w 0x108c331830b0dda 0x18da376c01f0a86 0x1dfc37f88fb1576 0x19723b1c6630f0a) (w 0x17942d3859f063a 0x15dc37686ef0ec6 0x2674093839f0e6a 0x108c29786630a1e)) (q (w 0x151c4f081710a86 0x18e42cd877b152a 0x188c4d8801f0e4e 0xe7e2e88961120e) (w 0x115439a827d0f55 0x150c1cf847313fa 0x258439385d10c72 0x23fc465439f803e))) (q (q (w 0xbe42c68a448a5f 0x1e8c46742f9803e 0x12ec52288cb11a6 0x12b420c459b803e) (w 0x2acc2cd85d18a16 0xbe61cf82f9003e 0xbe44b48a450ba1 0x245a17cc39f003e)) (q (w 0xe7c17c8a5d095a 0x18a217cc01f0a86 0x7c5c48a530196 0x150c1cf82f9133e) (w 0x2c1c29742f9803e 0x1394527855f119e 0x28d2256c01f0976 0x654082802b04c6))))) (q (q (q (q (w 0x314065801f0286 0x1f8c24486c28a5f 0x21d4431881d10d6 0x166e065887110de) (w 0x18e60e9807512cd 0x247c000806d02cd 0x166423887710e5e 0x216c13282030f16)) (q (w 0xba44f382910c72 0x22543fa87d70aa2 0x25c2361c8d5107a 0xba431c86ed84c6) (w 0x15dc42e87f30faa 0x257231cc01f0cc6 0x18e446586c308fa 0x113c22684230c0a))) (q (q (w 0x18e600f8441088e 0x23743ed82730dd9 0x113c22686630c72 0x166c00f8441088e) (w 0x32c08280110056 0x9ce06f801f089a 0x4440dd84e9106d 0x1d437641118202)) (q (w 0x2a1c3b8891f02ce 0x237c46b85510fb2 0x414139802b11b6 0x12e406f80c50222) (w 0x49c1e284130822 0x198c4d3850f0a16 0x1264223844f0196 0x5c42118441095a)))) (q (q (q (w 0xe7c00f82f9089a 0x231c2bb890c818b 0x232c46988cf1956 0x314234847312ba) (w 0x7c17c844d0846 0x157c4ae40c5873e 0x113448b8b0708e6 0x188c06240cb8882)) (q (w 0x113422084ad0a8e 0xe7c17c80cb0846 0x98451a40c5803e 0x14bc621819b1a0e) (w 0x11344d38547089e 0x142c20884b90826 0x2574239850f1356 0x7c17c80c512d2))) (q (q (w 0xf643db40c5873e 0x113413e881a8197 0xe7c17c844f0a5a 0x293a00fc0c5003e) (w 0x31650e85ed0b82 0x24b2082c3411485 0xa14496411183a6 0x446088887082cf)) (q (w 0x9ce0d981b91785 0x283a088c11110b5 0x41445b42f98b1a 0xe7e40488b11166) (w 0xf7a082c10510e1 0x232c1c0444187e2 0x15841808644895b 0xc060e381c10aca)))))) (q (q (q (q (q (w 0x372274c2dd0c89 0x2bbc505452d8186 0x166e1fb859c8a5f 0x237231cc01f1209) (w 0x17b2331c66f0cce 0x5dc3de46c398e2 0x1dc3ed46ed8302 0x65c13e87c68ddf)) (q (w 0x1cd60c2889c8e4f 0x1fb23b1c1851179 0x5f43ee477b82fa 0x5944bd884a8eff) (w 0x1e1600f8a9f14ea 0x1b2e00f81d30d95 0x22fa3bfc1770efd 0x19cc453478b9bde))) (q (q (w 0x6140bb880a8f3b 0x1eae2df8b368f47 0x1ebe336867311bd 0x1b2a3f6c177102d) (w 0x74c3e2481b810e 0x228c6d58594906f 0x1e2c461484b9152 0x216e3368bec8f17)) (q (w 0x21761b2832917f9 0x21c247fc18115a1 0x206c438490583a6 0x24360c288c09037) (w 0x197248bc18510d1 0x2814453495f8b7e 0xb440358d5092c3 0x7c48f86e502da)))) (q (q (q (w 0x5a600f816892cf 0x12920b6c01f02d9 0x7c29d44a5803e 0x5ae00f816a8a77) (w 0x14f20b7c01f02dd 0x7c29c453d803e 0x12a600f84a88a73 0x129a255c01f0955)) (q (w 0x7c20544a7803e 0x103600f840c8817 0x103a204c01f0811 0x7c4e0440f803e) (w 0x266600f899892e3 0x29ca4cdc01f14e9 0x7c548499d803e 0x1c0600f8700933f))) (q (q (w 0x1ee23d6c01f0f59 0x7c35b47b9803e 0x1ece00f87b28d6f 0x248a4d2c01f153d) (w 0x7c3324923803e 0x269e00f8b428ccb 0x2bea4d8c01f1549 0x7c03949c1803e)) (q (w 0x270e00f8b3c80e7 0x2fc2037c01f00dd 0x7c48549cf803e 0x275600f8bf29217) (w 0x2daa488c01f1221 0x7c3a749e1803e 0x242600f89088e9f 0x2d92489c01f1225))))) (q (q (q (q (w 0x7c3d849e5803e 0x1e9e00f87a68f63 0x339a4cbc01f132d 0x7c67149e7803e) (w 0x281600f8cf493ef 0x251a535c01f1a9d 0x7c5974947803e 0x29ce00f8d0094db)) (q (w 0x25e2373c01f0dcd 0x7c6e44979803e 0x283600f8a0c94eb 0x3792531c01f14c5) (w 0x7c6f14a91803e 0x2a5600f8df49527 0x27ba54fc01f17d1 0x7c55049ef803e))) (q (q (w 0x2a9600f8c8e9543 0x272066c01f0199 0x7c6ba409d803e 0x14fe00f853e9567) (w 0x2b1255dc01f1ad9 0x94664401f803e 0x2b0e39d84a89583 0x1292562c66d116d)) (q (w 0xc623cacc7d0f2a 0x13942268b750b1a 0x2ba63368874959b 0x234a57bc66d0ff1) (w 0x1e43ed4afb8cda 0x103a593c66d1152 0x22a23adc38b0eb6 0xe2c2554b2d8cda)))) (q (q (q (w 0x2cd633687da965f 0x1c9459bc91f02d9 0x9c0f34b3d97b6 0x15c04d82629687) (w 0x356c1304b4d83ce 0x1d43e64b6584ba 0x2e3e03b816c96d7 0x1c325c8c07502d9)) (q (w 0x1032267c4cf09aa 0x26342064baf810e 0x2efe096816a9773 0x102c693804f0d0d) (w 0x2fc3814bc38a7a 0x2b7421847038902 0x17b2218cd270d12 0x247c35b4bcd8b9a))) (q (q (w 0x183a5e8c16f179f 0x19b419886390f4a 0x53c08b80b28c1f 0xefc021411780ca) (w 0x2f6610689b08087 0x29722a6ca890a99 0x2b721d9c3b70766 0x34825f4c36503d6)) (q (w 0x2540d84bed83c2 0xa6466141b19a42 0x2fce09f81ac97e3 0x102222ec45d0d75) (w 0x154446b46bb8846 0x8145af882c97eb 0x139425d83ba9817 0x1ac4b643bb89f2))))))))) (q (q (q (q (q (q (q (q (w 0xc6452f841d0706 0x2b8c0b883bb12db 0x139456284bb0a92 0x294c22984f915ee) (w 0x253442d8afb0f5e 0x2b1425d896c8777 0x2bec529845309ca 0xeec40b818710b6)) (q (w 0x25343d784f915ee 0x25344b187ae8777 0x1246c085bc92c7 0xe342c98599046e) (w 0x1d64391873b0ed6 0x15b43ad846f0ebe 0x15442f485750f2a 0xf8425d85db11b2))) (q (q (w 0xf145968899108a 0x114c4b183f318fa 0x2b1442d8afb14a6 0xeec4a687af09ca) (w 0x1ebc52984e516b6 0x8de336894d15f6 0x8dc4a68a1d10b5 0xeee3368888871b)) (q (w 0x1d6611b85431299 0x12ac07a862515d1 0xe2c5ed871f0e6e 0xe345968ac50f5e) (w 0x1d6e3ac806b0846 0x102c392891f02d5 0x142c28783c5024e 0x5c43ad84690e4b)))) (q (q (q (w 0x2cb411b894d0a8e 0x1ac3ac8423071a 0x102458f84aa8eb7 0x1b8437187210e76) (w 0x1b8e131806e8dc3 0x1b8416981cb03a6 0x108c1c68b2d051e 0x2ba407a875b0eb2)) (q (w 0x1d7e56287af0c4a 0x49c204898d066d 0x1e56285850f078a 0x2c9c44cca2b00dd) (w 0xe345968ac517b6 0x253442d845f0846 0x12ac234879492c7 0xeec4b1871f0e6e))) (q (q (w 0x189457480f50ebe 0xe345968ac50f5e 0x5c43ad87590846 0xe2c4a682370a8e) (w 0xeee1c68b2d158a 0x12ac39e891f171d 0x5c43128ae901ea 0x1ebc53c854708d2)) (q (w 0xe345968ac5046e 0x1d6422f8b3508a6 0xe2c1dd894d10b6 0x8de1c68b2d158a) (w 0xe3603b8bb9171d 0x8de3d78623046d 0x107405680531941 0x1c7e33c8ce48777))))) (q (q (q (q (w 0x1cf633c8677117d 0x223c45e878310d1 0x1d6603786791172 0x71c0e081c50e3d) (w 0x16340aa8a1c8eb7 0x188c4c98d11089a 0x19cc443475f846e 0x264c50e8d108f2b)) (q (w 0x12b633b84ac8f5f 0x8bc00180951905 0xbf466c485b8456 0x11343ad488f85fe) (w 0x19e445e494d8b1a 0x2f3415c871e92c7 0x8345e4496d846e 0x21a252fc94b12c6))) (q (q (w 0x2f3438f4ac58cf2 0x2212574c237123a 0x28a41144af7851e 0x2b242d286f7035e) (w 0xf6c1eb85c70a22 0x12b45c38b1b0c2e 0x150c68c8969088e 0x1d7c48382370e7a)) (q (w 0x6a45d142298f5e 0x16542ae82a50f26 0x15442fd8b830c02 0x5a4352876b1412) (w 0x33344948ced00de 0x49c11b8647063a 0x252c61b8758854b 0x11a415243db85ba)))) (q (q (q (w 0x125a152c50b0a22 0x36e09f850901b6 0x143c4fd84771675 0xa94209826301b6) (w 0x7dc1ed8a1f0196 0xae438f81e905fe 0x189431585e70c8a 0x196c23e875f0bb6)) (q (w 0xddc58d85a714ee 0x28c44b1894d06f6 0x8a450e87af0c2e 0x33b425540db846e) (w 0xf6e20f8383054b 0x1ac4948ced02d9 0x361c3d7862507b6 0xf6e3af8229143a))) (q (q (w 0x107c012819f023d 0x247c39b83db171a 0x6ec52f87710eda 0x2d94234847700de) (w 0xafc1a7885b092e 0x25b438f864516be 0x169c06d89cd1a6a 0x2c6c32d8a771462)) (q (w 0x18941bb837b0c2e 0x28744a687af0ebe 0x191206dc2370452 0x23dc1c042fd85fa) (w 0x36c2e484a1079e 0x1d7c114894d0f5e 0x344427a873c81b7 0xf6e33988d68453)))))) (q (q (q (q (q (w 0x8a22e3c6731935 0x25b237bc0db138a 0x5a23acc9931a6a 0x1d7c312892919da) (w 0x13ec277850f024e 0xf3c4a68381091a 0x2ca23b8c0db0dee 0x258c3b886a50ed6)) (q (w 0x169c1eb83c509de 0xf3c4a6838114d2 0x1a9611b80db0dee 0x1524544814b0335) (w 0x196c3528993089a 0xe04246850f0926 0x1bdc4a680db079e 0x25a452946a5846e))) (q (q (w 0xf3c3528d110e7a 0x142a352c23701b6 0x1a9406d875f16e6 0x6dc0dd85c681b7) (w 0x25ac25346a58372 0x1d7e33b88848def 0x25623b8c6770fe9 0x19dc45947af824e)) (q (w 0x1a3c651806e929b 0x2342858ca1078a 0x6fc021496d8b4e 0x1e541a98bf712da) (w 0x173406d8199032e 0x196c19483db14d2 0x152428781270926 0x12344b4837b1656)))) (q (q (q (w 0xd4e68882370a86 0x171c04880350775 0xd4c4eb83470d4a 0x29a4580865b0b9a) (w 0x65c1bb8493091a 0x25a40aa854101b6 0x15242a18d11046e 0xd44e28502806b)) (q (w 0x8dc4b48d1102aa 0x36c2a481990a86 0x11a418c850a806b 0x29c43538737094e) (w 0x1dc44a687af01ce 0x13d427789a1095a 0x5c40cc803509ca 0x36c2a185490976))) (q (q (w 0x97a01ac23712d2 0x1bc02180210126 0x143c093868f12da 0x189467640438b4e) (w 0x10c25d8469094e 0xf142c9876d0e6e 0x137c6c38b7510b6 0x172c2d3896909f6)) (q (w 0xd3c1948b5f1296 0x196c2df89630aa2 0x2ba42e6871f1a12 0x36c39e8d3b046e) (w 0x107a021c0351326 0x6ec04883bb0046 0x2ac424b8b0108ee 0x19142c286230702))))) (q (q (q (q (w 0x1d641a782bf0086 0x172c38f8d090cb6 0x1cf469d8ae90b9a 0x25a406d80351326) (w 0x113c39e4035846e 0xd601a80db08a2 0x10e01a86791139 0x215206dc7730b79)) (q (w 0xd411b89c5047e 0x5563ad873d1326 0x55418cc23f1655 0x1d6c39e8993046e) (w 0x8b402f87b682ab 0xd4e01a8ab880bf 0x29e227ac6790f9d 0x1a3e24685419656))) (q (q (w 0xd411b854b08ae 0x1a963ad81550e7a 0xfdc2f586431605 0x5541db86a508c6) (w 0xd411b89930e7a 0x8dc1bf854082ab 0xfde0aa8453006a 0x8da231c9fd02a9)) (q (w 0x12341fb454192d2 0x1a3a1fbc54108c6 0xd411b837f06f6 0x5545278ab888c7) (w 0x7142e34541806a 0x15022e3c1c70382 0x8dc2e38a031656 0x118c1a9454188c6)))) (q (q (q (w 0x8fc0aa854109ca 0xd4e2a083f7046e 0xd4c49a86431461 0xd4e2a083f7046e) (w 0x5a21fbc17d0a55 0x11a409384a712d6 0x18f41f98b690a22 0x253425d80e702fa)) (q (w 0x12b427c877109ca 0x5541148d1109de 0x22920aac23706a6 0x151a114c0350cee) (w 0x18646094353832e 0x72c490875e88c7 0xb8c1688a1100de 0x26643b886e1010e))) (q (q (w 0x2e1c0cc80a519da 0xd41bb837b18a2 0x5c42a184231196 0x8dc39e81550a8e) (w 0xe2c33b862510e2 0x2966888623129a 0x11543eb80f50719 0x21c44a6838b014a)) (q (w 0x108c0b886250c46 0x34440aa85430a8e 0x29633b88cb0e7a 0x2b421c6c45f0a85) (w 0xf14093840b131a 0x108c239850b0a1e 0x1dc0b88543187a 0x151c0cc86730fb2))))))) (q (q (q (q (q (q (w 0x264c0aa80a50b8e 0x13be33987d8895b 0x143c59c814b0cb9 0x30f422f819b08e6) (w 0x151c01a84ad0a86 0x55405289930b8e 0xe2c4c744ad846e 0x13bc256898b024e)) (q (w 0x151c0b8842308be 0x12b605281551326 0x1c743b58a091bcd 0x12b428883c50816) (w 0x1c942478a3107b6 0x5542a3842302e2 0x171c05289fd046e 0x5544c985431326))) (q (q (w 0x1dc1c684ee87b7 0x2940aa899307b6 0xae46108bf8871b 0x17342f3865b0c8a) (w 0x27f458d806f0c2e 0x25a4229845917ae 0x33e21edc06b0a86 0x1b842f3861709d2)) (q (w 0x3d4211845d0a96 0x2fe45af8cea895b 0x17bc6b385871646 0x361c0e5838b095a) (w 0x188c4e88263158a 0x13d43ad806b0c4a 0xf6c043806f00ee 0x29411b8155071a)))) (q (q (q (w 0x17e02f822a87b7 0x103a115c6250719 0x1cdc39084ab163e 0x16cc07a86a70d52) (w 0x12b41158ac4895b 0x103a115c3db0716 0x188c6c344ad878a 0x250a115c38d0456)) (q (w 0xac1e044e982fa 0x188c10081250246 0x161c31282ff0076 0x34241a7865a89df) (w 0x32a427484ef0e3e 0x8ac0b889290f46 0x8dc1c680a502aa 0x141407a8b3c8457))) (q (q (w 0x5c421183db1816 0x2ce42398a770a8e 0x19142318625006a 0x114c22c8b1b0bce) (w 0x55461e86170a86 0xe341158969014a 0x2cf41024463846e 0xbfc676819b069a)) (q (w 0x1914239862508c6 0x2c6c32d85e71672 0x116422f81710c2e 0x151c61e842308a6) (w 0x8dc4b4822b0a86 0xe340528155006a 0x108c20540a587b6 0xe3661f86448457))))) (q (q (q (q (w 0x18642a1865b0572 0x114c22c8b1a87b7 0x55411b88a10a86 0x8a401a879d0086) (w 0x30dc0374459814a 0x118e16e830b0f06 0x300c02b831d1465 0x118c43c826f00de)) (q (w 0x191431281f710ca 0x11642e685e719b6 0x1f2c518865b1146 0xf6c22f84530c2e) (w 0x222c44f8543187a 0x22843ce86770ce6 0x2941148043006a 0x5aa01ac23702aa))) (q (q (w 0x252418b404380ea 0x29601a897080af 0xa920aac4491635 0x1f12114c383171a) (w 0x107c03580910b66 0x1cdc348826f0452 0x2d9403787b31246 0x19143d1849708d2)) (q (w 0xae41a782bf045e 0x163401a800716be 0x302c32d85bf143a 0x8a62e686171a6a) (w 0xafc0dd8477092d 0x3d40c28970846f 0x1ac11b850519ca 0x302c11483a1083e)))) (q (q (q (w 0xf6430b865b1a6a 0x287401a8ab10702 0x210c0aa85cd0c4a 0x2920aac58d0c46) (w 0x23dc0aa422980d6 0x8de31c89f482ab 0x159467842a5806a 0x113449482a48743)) (q (w 0xe3416e832908a2 0x5560aa83a10cb6 0x180c2348b390cad 0x274c14785fd0c02) (w 0x55431288650f66 0x49c67d43a1806a 0x274c50f880714b2 0x1a444d2876b0f66))) (q (q (w 0x189443280351246 0x18ac37983a110f2 0xe862a8862302aa 0x5541d08a311145) (w 0x336c2c38c1087b7 0xf6c30c865d0482 0xe8445185bf1442 0x15b21d0c90702aa)) (q (w 0x39c25343db8712 0x5f453844498996 0x118e39d84aa88b3 0x248a24bc34b178d) (w 0x5dc40344e9806a 0x13d635c89a489df 0x15060d381ab0b31 0x19922e3c08702dd)))))) (q (q (q (q (q (w 0x17b230cc40b0e42 0x2dac0b5467788a2 0x1a9e01980b08d4b 0x3fc4a046b9811e) (w 0x4f41024037806e 0x1bce1a48dac8dc3 0x57a38ec8af1795 0x28c0a7471f827a)) (q (w 0x1cf66ef83648147 0x37c0b688f10df2 0x1684092811d05ba 0x35aa3acc06b006a) (w 0x2cc428875b8a96 0x22bc0db80610116 0x1c7c3ac80d501b2 0x35a23afc1930076))) (q (q (w 0x7f43ad80b30786 0x9401488510246 0x1d6406c875f011e 0x1c7c01d8193115e) (w 0x46c06c84fc8053 0x17ba1dec1fd077a 0xef410081190146 0x28f208cc03b0326)) (q (w 0x9c4459811905fe 0x23c012802710a2 0x46638f803b0e3a 0x115e03284570165) (w 0x64c05180d90a95 0x37c59b879e8eb3 0x17bc2ba83bd0c76 0x13ec45a89730eb2)))) (q (q (q (w 0x64c2d088af08ae 0x1c7c01a803b0e3a 0xef601484bb00d6 0x22d44b985a10a7d) (w 0x22ac457806509f6 0xa425d80350e3a 0x21423acc3bd1166 0x6dc045875b84e2)) (q (w 0x1d6405980a301aa 0xec0c983bd1166 0xa601481190e3e 0x802051c0d5029d) (w 0xec40ee80310226 0x3541c081b70772 0x14fc45a411981b2 0x46409282dd05fe))) (q (q (w 0x1684457827100de 0x36439e4119806a 0xedc27d838112e6 0x24043aa86ff0232) (w 0x2a4211806100ca 0x64c2d088af0162 0xd401d871d1156 0x284a08cc0290e3e)) (q (w 0x22bc27d815112e6 0x1b8a0eec0350b42 0x4740fb80df1576 0x1bfc48f81dd024a) (w 0x240406c889b0eaa 0x2c4211854b08a2 0x22bc08c88b308ae 0x1c7445581930b42))))) (q (q (q (q (w 0x466014871f0076 0xb4400a804715f1 0x1b6c0b68169059e 0x37c39e86f911e2) (w 0x20ac092811d05ba 0xc2c43385a1111a 0xd401d8193028a 0x46425d871f02be)) (q (w 0xe041d8803083bb 0x2a40308065036e 0xec0c9811303ee 0x2982089c0d501b2) (w 0xac054820100ca 0x22bc0898123021a 0x12ec014803b0326 0x77406a80d90232))) (q (q (w 0xec0c980290162 0xa437981508053 0x44e0c986e102be 0x44c06b8d8d1059) (w 0x1b840af80290de6 0x1dbc33240298326 0x19a431c8aa281af 0x2d0c12e41138b52)) (q (w 0x18e43a5411984c2 0x7de6ee853c83bb 0x14f2100c0cf0535 0x88c42e43b18876) (w 0xee62168798876f 0x168425d84f91156 0x115e515815e877b 0x325a36dc0350c71)))) (q (q (q (w 0x6f408c46e1920e 0x1d6c2ed82230dc2 0x15445dd46e182be 0xd6432746f38c8a) (w 0x1ecc3cd86f30c06 0xd437088b10b52 0x1b6c3d2897305ba 0xf3c65f46e1916e)) (q (w 0x22ac44d8a9f1012 0x12ec27c84fb077a 0x16840af88b70dc2 0x1fac4b98035115e) (w 0x1b6c3a5886705c6 0x2e1c04b8456877b 0x17245648377127e 0x32c3ad85db115e))) (q (q (w 0x2cfa22bc15f1712 0x1ecc1d1860313a6 0x22c45c38ad70aa2 0x22b45c4845707ae) (w 0xd42ed88af111a 0x1de448888e288af 0xe9c54d823d1742 0x10b43cc8363075e)) (q (w 0x145c28d84571136 0x1684446882b115a 0x191c3be82df05ca 0xb8c36d874b077a) (w 0xebe01a897310ce 0x107c45883831221 0x108c3e68093188e 0x2fbc29e83b11136)))))))) (q (q (q (q (q (q (w 0x1d6c2d088ab075e 0x202436d874b006a 0x196c30b895c875f 0x1b0435843bd8a86) (w 0xb8c3f588af075e 0xa435843af90ce 0x219c17187eb075e 0x1ecc151868c875f)) (q (w 0xd9411c827b0686 0x22b40a286390df2 0x191c18585a11056 0x354c0258a6c88af) (w 0x1684446882b02d6 0xc8c1908203024e 0x1a4416682d10502 0x1a0c3d98923128a))) (q (q (w 0x8e419c827b1162 0x1be41b283b70652 0x20242d0882b115a 0x1d6c01a83af08ae) (w 0xd431c815f10ce 0xb440148cec88af 0x9f437288090f9a 0x18e437c86b714fa)) (q (w 0xd41d78457116e 0x1b021d7c8670b42 0x14741cf4457915e 0x18521cfc809116e) (w 0x22ac1cf86470aa2 0x1f343c9802908ae 0xb1c13e8ba10fd6 0xd9417182e505be)))) (q (q (q (w 0x168441588ad0652 0x163c1d785db10ce 0x1ecc4e987a50df2 0x24c42ca468d806a) (w 0x1dbc5b086e18406 0x154401a815f0cca 0x10cc4fb46f38936 0x6d4344870b1b06)) (q (w 0x9dc26684d30672 0x25cc29f836504f6 0x223441588ad116a 0x2a9a219c0350b42) (w 0x13543cc41f783ee 0x1bcc21944d5886e 0x1c02219c68d0df2 0x1bce1a182a319da))) (q (q (w 0xb8c1b2827b04ee 0x10cc40480290fd6 0x219c2d0882b115a 0x1be401a815f0616) (w 0x10c2219c6b10c8e 0x9ec13b81f709aa 0xa43f582e317d2 0xe7c2d4827d0f9a)) (q (w 0x20ac4568433116e 0x176c43385a1111a 0x1be42c78035075e 0x4ca0fbc7a50e96) (w 0xb3c4e080bd008e 0x6d434f8ced02da 0xb8c1b28a7d0676 0x168441588ad0fd6))))) (q (q (q (q (w 0x1a440af830b10ce 0xd435b86e51246 0x1be422b827704f6 0x1ac445b81f71156) (w 0xb8c22b87ea8267 0x29444f2443190ce 0x1fac0af886719da 0x9dc22b86f308ae)) (q (w 0x1f34218836504f6 0x22ac099864704fa 0x1a44372868d03ee 0x20ac45689230d6e) (w 0x57c18588670b42 0xd431c86f9006a 0x72c4c0815e8267 0x1d6c09988b1075e))) (q (q (w 0x7de093816a8267 0xebe1a38a8f0cb1 0x18a2218c2231441 0xca437044338c56) (w 0x1be43b7836510ba 0x25cc2a886390cca 0x22c42d0862b006a 0x57c09988b30862)) (q (w 0x30ec1af85ea88af 0x80c10c85950b4e 0x195466f87ea86bf 0x300c2f582e30b96) (w 0x2ff408c8b6510ba 0x22bc43385a106be 0x1dbc31c86f902be 0x4cc45980350cca)))) (q (q (q (w 0x115c45a88b10aa2 0x4cc459815f0862 0x17ac6928bfe86bf 0x115e0ca8df88863) (w 0x18ac4b986391229 0x19561638a9889ab 0x104c1e286191135 0x17bc03585a50846)) (q (w 0x4645b2826118b2 0x5b230cc1331166 0x15bc2fe8a730596 0x15d448f890f13a6) (w 0x154435b86650f66 0x88c10c88b117fe 0x219c2d080350c32 0xd7c09988b302be))) (q (q (w 0x22aa219c433116a 0xe1c484889b089a 0x17b4344870d0846 0x169c2d886490b5e) (w 0x15b42b78595039e 0x19942ba890f0ede 0x8644588bff0aa2 0x57c30c82030446)) (q (w 0x1684446882b115a 0x183409988b310ce 0x181445a80350c16 0x241c1af8433116e) (w 0x12845c28a3086bf 0x186617487ac8867 0x8da32cc1270d49 0x2b740c7468d85ca)))))) (q (q (q (q (q (w 0xa43f582e3099e 0x22b428c851d1012 0x63e433888d1056 0x185c32d80c70719) (w 0x20246c28d82818f 0x313454e83650052 0x22dc06388b512e6 0x22b41358267031e)) (q (w 0x21442d0888d1056 0x117c45588af0a96 0x1be425d81331166 0x242c48486390e96) (w 0x4cc459845f1156 0xa61af84230b42 0xf142d086590a21 0xa43e680790816))) (q (q (w 0x1adc491891f0e46 0x108c1af88511136 0xd7c13788508053 0x22cc01484510f9a) (w 0x359c45940298266 0x327426a40c78266 0x1fac0198030831f 0xb3416982e301be)) (q (w 0x2ef405a8291127e 0x1e413582670f9a 0x15bc035807f010a 0x1b2c1ce81e3053e) (w 0x161c2c2882d03a6 0x219c2ba818f116a 0x1adc37281331166 0x214444d8665121e)))) (q (q (q (w 0x87c2f7807986be 0x22cc0af8203044e 0x57e01480c70266 0x31c2f783dd00f1) (w 0x4cc4598beb0052 0x1e6483815f0b4a 0x194c2fa83590599 0x102c38583e90f62)) (q (w 0x18e43d2825110a6 0x248c39186b70dca 0x15c42b7847d070e 0x20b40e98381053e) (w 0x63c45a85870b0a 0x223441588ad0aea 0x4cc45988af10ce 0xd7c4288665121e))) (q (q (w 0x31c03c85ef116e 0x22cc5f580291136 0x16941e28bd50266 0x241c0af859f0b4e) (w 0x17bc2ba8dba80f3 0xa409988b310ce 0x1e4332890f1162 0x22ca03cc35f10a2)) (q (w 0x31e01481330bde 0x22c46dd879b0f65 0x15c41c18a5c8267 0x4cc03c8665121e) (w 0x219c0e980c70aea 0xd41af88510052 0x5b40788cbc8053 0x26dc218407982d6))))) (q (w 0xd241a28bf8818f 0x4c10489fe8267 0x27040b583170092 0x269437589230d22) (w 0x12f4260870c82bf 0x31f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1080962878159519856),(6,1026919682631073939),(7,657604719695413264),(15,9334629028575696060448),(20,14362787926),(26,129),(27,6752269527285920596103),(32,1085459878837821574),(33,1288055334098911249),(43,1292566082363932698),(47,128654538801323),(55,1425454),(57,1504246261308596231),(60,1012721392766761445256486690830),(68,1582191371073917348503010435743750),(70,132505043869835),(78,9150666025084814098529),(81,5903665253401217884300),(82,2147663886),(85,136355548954671),(98,72846451628440475794014415),(99,9298244509318241542319),(101,13893066891),(102,9150409292967616389217),(107,2973824),(109,14315231909132372639788),(124,24830951459),(129,115462614130842),(130,940906972121243738287561424925),(132,117659959230615),(133,1657386792527863881),(136,93700606277039939438641202),(137,563013732679901244),(139,537328848756360732506598875281),(140,100067303571624),(153,8412566580757211185309),(163,25942769225122153660684405521167855158816384720922),(164,136351656902713),(170,1139547611097399503),(175,1427393350175690777636576004053539818221813778),(177,8412728726839088545952),(178,6510051384),(179,1396182408629755942),(180,157232310468630),(181,157232310468622),(182,157232310435854),(183,157231907782670),(188,16616688715104353277841031299877453839),(191,114363102224523),(199,123314123386405015691821122),(200,123155772473377),(209,113811198918801),(214,91819019944070),(215,94018043199622),(216,62568515887658852229988495),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(228,136355885244595),(230,247607957051772773401360482314),(236,10846928735012546469894),(238,2891904),(242,8892357580805170086086),(243,100066833784966),(247,891425031574052343069222174790),(251,157240564908046),(252,8855279413732316332144),(256,116010692018355),(258,14362820694),(265,247605539200129040543652315146),(266,10994736874783114616842),(267,10994736881380184383498),(270,1085481322938507406),(276,9596829718),(277,1504317179809054734),(278,1053937981860438154),(279,1053944578930204810),(283,70372771168288),(285,1058448728716075162),(287,9335174030109963845837),(291,623978908407807981102010941588),(293,138554573168781),(313,9298240006262598221958),(319,963884130113773702),(321,2028404386284037923462673126735878),(326,129207784521867),(330,11289668611578937106450),(333,100067639189650),(334,56221839838157080735432850),(338,4026990624),(340,11745214507),(343,126034796609696959604080660),(344,102816753819802),(345,16980025523),(347,2028456387020017684960776139390982),(352,1121521666641985696),(377,614054529363309102598229131288),(380,9187564032779745878220),(382,9187577554574280925337),(384,1121522215793639576),(386,16980082805),(387,972895727079022663),(396,76473745654670720772022480),(411,1288077325875019802),(417,2515266397298923014271456770277404),(425,123709554925713),(426,72543851175597252340236432),(433,2434136767347830231678982132613144),(441,14794739153262386675778),(450,38689205287875036433350678),(457,12027664488512367419398),(458,8412683688093565903002),(463,940910601039015845912944320598),(464,1139547611097399374),(471,1139540460647653546),(472,106390195001530327400448017),(473,129207180583113),(474,132505044328590),(475,96722736381154323641860128),(476,106390195001530327132397600),(477,71636529590032336279421064),(478,76473745596118427252678844),(480,64684246671374755394920582),(483,1080966725309087856),(485,1486230763086635018),(486,1486246156249423882),(488,123709554925721),(493,1612345847780663369),(502,4192710258614144095408718211193115768867061794),(507,1288077327485755417),(508,51989713904173907562283144),(509,1819518574713471015),(512,18582440459704435528984244091115613803768489633749681914372168),(516,1504246261309063238),(517,1504246261309063182),(518,1504246261309030414),(519,1504245711217672206),(523,1139547061006139604),(537,9335137998015148204239),(544,1053957225595887754),(548,1540297598853333017),(554,1026944424327389329),(555,1085492869622636697),(556,157236001456153),(557,11745288327),(558,76473745654671270527770769),(561,1932092074401251350),(562,5030631860934444735308793803636880),(568,1522263958689046546),(580,1116992771535577142),(586,8301994203254759858316),(587,139101979762861),(589,139104932561077),(592,1085492868750647503),(594,1540279456911474758),(595,1540279456911474710),(596,1540279456911376406),(597,1540278906820018198),(598,1504313881274138638),(600,1414162722278686746),(601,1139544862251368657),(610,7895909108658951888924),(615,123314123386405014953541657),(621,1121528812594897041),(623,1121521666105204940),(628,428),(629,1026940026482163865),(631,113260167282721),(634,70376529477682),(637,1121521666105114777),(640,1117015867454570648),(642,819754099772031030),(643,9150593986187239162008),(656,8412728726289198088337),(658,9150427318911669158008),(659,132506252337312),(660,6973707030560253272199),(661,10551929466763308433433),(662,954879131560116373),(663,1666416532912021554),(666,114852565094405883485233181),(667,65288746528717261354746001),(668,12987084341976316444752),(669,12987084341976316444704),(670,12987084341976316379168),(671,38690090848694061414940704),(672,199018785882147),(677,1085492868750647441),(678,8412728721890614706329),(681,76473708756678421285077164),(704,15089733922307694616582),(705,13282196226605859799080),(709,131957033337000),(710,16175112400),(717,1058470171273437386),(720,14362001441),(729,1288077325875019790),(732,277331515939561726010775109666),(733,500916249596007452945072035872107003445314),(734,13429788193594314162220),(737,76473413581740650595451026),(739,1288072927291588630),(740,14363033802),(743,11585037196439035723823),(744,977399330599723210),(745,1135039063399416012),(746,1080994218401956012),(747,11142315338119445266446),(748,1135039063399170220),(775,2535600816101810032318700660940834),(776,13577366650333038239821),(778,112443752373287389384572978),(780,4722911482202137485337),(782,1085492869623087264),(783,76473708761182573218447534),(784,626472622134714151108481548432),(792,119311374172306),(796,3383424),(798,139104932954329),(806,2329668603827925542803029412029136331589442111276283396130),(810,7302553858654636785393327671762984),(817,138554572284025),(818,3473536),(827,132506990534801),(829,14351864145614343323654),(830,963884133267914886),(831,14499438098204019736582),(832,14647012050793696149510),(833,14315123789751604543522),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,15101263905),(838,576527276783886368),(839,76473450448208849652007116),(840,3514655),(841,3547451),(842,118211325395022),(843,837768498281513018),(844,118477903405421912725274630),(845,467997858884264306003884032134),(846,163425615864559321056148537350),(848,3514653),(849,113813212414094),(851,7674566194725924225159),(853,1117015865104793657),(854,71031291808897980798419078),(855,14499591230488700059682),(857,14794739135668052885538),(858,14499591248083033849922),(859,3539072),(860,7674633752569162375303),(861,1504317179809054790),(863,3186987),(864,125359426314385),(865,8892384600202501546150),(867,118211392684171),(868,1085495067438309519),(869,576490992027648014),(870,3547439),(871,1139544856949137563),(872,3186995),(875,3350835),(876,12064621012759039246370),(877,413),(878,12322861938235892965390),(879,1630433364417462346),(881,11141234734),(882,3547447),(883,576493741612023834),(884,3383611),(885,3416379),(886,10470162465),(887,1134986279256711183),(888,1121528813669064864),(890,13208310157373579124783),(891,1292581477406097430),(893,1026944424058912921),(894,30225580694796480456835087),(895,3547457),(896,576491542320398358),(897,16617236416925606785221221818539524102),(898,14647165200672710262850),(899,3285329),(900,3285353),(901,14942313105852063088706),(902,15052993570294320398402),(903,3318099),(906,3187019),(909,3383631),(912,3481935),(913,3514703),(914,945799907514777614),(915,8301872591221212192826),(917,113259898847265),(918,111834936401174399147425842),(920,1080944184179867760),(921,1067478470241165512),(922,123159127375905),(923,3449175),(924,7626800096939074717809861051875424),(925,3514711),(927,33067857343278268256500813882572209388418291269666),(929,307039356319737415769300418588),(932,702641815480746012),(934,6936818045462168944774),(935,36574286156395326617550880),(936,3514721),(937,1116972981198831736),(939,8892380107599735521449),(942,936862535436583047),(945,128657893703713),(948,1117005969499996217),(949,3416427),(951,3481963),(957,123155503644705),(959,10470228001),(960,3481969),(962,38690238458675448378785824),(963,1612342547366469679),(964,1666470957663666258),(965,9298240005718076661856),(968,1441220608355901472),(972,12987084341976047943712),(973,3449191),(976,122408203798455938494070850),(977,15033663521),(979,68727597662268),(980,76171477306278364961136840),(981,139104396075209),(982,576527280542253112),(984,576529479565672540),(985,3440768),(986,76171477306278364961145032),(988,563016481660305512),(992,1026919683100868776),(993,14020966716625668972576),(1008,1950089428668301334),(1014,138548935098401),(1022,11806492700365767835677),(1023,13355924648406880313355),(1036,1747451634491187234),(1037,72542264368242911015723050),(1039,819735405792378934),(1041,837749804301860922),(1042,13557276811),(1044,134704537428114),(1046,963869287847886934),(1048,13872528070708245995576),(1050,299613226909222224783682666530),(1051,819734300173066256),(1053,1053958323832209555),(1055,626468388938756412872705859722),(1057,117661704511693),(1059,1135006073687965820),(1061,896344759624742151614636867626),(1063,11806492700365566509081),(1065,1819509228529115170),(1067,102816485294234),(1068,123708950970513),(1070,96720965439677303217389600),(1071,139100771664029),(1085,8265105217604838694970),(1095,9187505471138766872729),(1100,129205166784558),(1136,1085481323139809415),(1138,2150183021712667094620374800023562),(1139,12322934001327489499206),(1140,24025825347),(1141,24025825315),(1142,1026940026280878283),(1143,113813011112078),(1145,1117015860474355808),(1146,9335137994165783757000),(1148,932357836364963985),(1149,3449209),(1150,3088705),(1151,157235464585233),(1152,193520556769360),(1153,1693419988130340952),(1154,1080963973643624487),(1155,227),(1156,576514084792041504),(1157,576514084523606048),(1158,136354475212833),(1159,3481959),(1160,70375925399590),(1161,66528239034456),(1163,123157516566561),(1164,96218408689799),(1165,1026937277300465809),(1166,16980476085),(1167,3547423),(1169,3506304),(1170,1080949679992578107),(1171,114363101986887),(1172,15033565217),(1173,1013423728900579470),(1174,1396182408629731366),(1175,109962371203209),(1177,1445688469694529562),(1179,125359426371738),(1180,247617025508219547944967749660),(1181,1139543212648317130),(1182,1139513522008596634),(1183,963850593868234838),(1186,3449143),(1187,4722848401019082522671),(1191,86322065752122),(1192,1134987379708313724),(1193,1008886590141939808),(1194,2028448957264014187371642338213922),(1195,1026944423991443609),(1196,13893214362),(1197,3481903),(1198,1026944424327389391),(1199,139104396075196),(1200,1135043459364593742),(1202,1116992773615460380),(1203,130872677099352133174820886),(1204,2072805),(1207,111834936590391012961943602),(1208,70370891841550),(1210,1396148323769171990),(1211,9150593984536427307062),(1212,576504185160384529),(1213,3416445),(1214,14315123807345938333762),(1215,13892796555),(1216,129205167055014),(1217,132506251927697),(1218,1414163272303042586),(1219,5132014178744612506526785484234889),(1220,1261643),(1224,136355549806721),(1226,139104395854029),(1227,576493741612089370),(1229,576514084792107040),(1230,68727597629496),(1231,1288061931168702486),(1233,13318999609771288756258),(1234,3408000),(1235,8296332496021207130562548075782162),(1236,138548934582331),(1237,9335079445721696100561),(1238,1135035759427665981),(1239,1612355194635993126),(1240,576493191252230170),(1241,15906554061),(1242,128657893646432),(1244,15200693644017212915800),(1245,8412557571358597644445),(1246,113812004266123),(1247,9298276038364057927848),(1248,70370891874326),(1249,1504253408134668358),(1250,16175014089),(1251,1121521666642010272),(1252,11806492736649853075488),(1253,15772278938),(1255,100954161302780018401296398),(1257,3449203),(1258,68723436568618),(1259,14094393491),(1260,968389381894357081),(1261,1117021357562339383),(1262,9298244509315087302825),(1263,1711436585998450748),(1264,70376529608786),(1265,828762947891413043),(1266,1288059731944095769),(1267,544988887132012576),(1268,936862532081139847),(1269,968387732895285383),(1270,65289669010057027776749704),(1271,576527279736946744),(1272,1135037413930401964),(1273,118211393175694),(1275,544988887400448032),(1276,1085496717980590253),(1277,8633918497494601515146),(1278,1085492869623087313),(1280,2170465435547780508135207559380998),(1281,139104865886413),(1282,28455182449),(1283,14429937811),(1284,3416435),(1285,1666400589724663858),(1286,576493741612130330),(1287,9187564041576107335884),(1288,1396148323836420118),(1290,136349642858551),(1291,9150639005139001606187),(1292,1085485721589465289),(1293,14430150858),(1294,132506252411087),(1295,139102583742621),(1296,1139543212648317098),(1297,9335169519364047372441),(1298,129206710821018),(1299,139104932765884),(1301,129205167054990),(1302,16979501117),(1303,1053944579131539622),(1304,139104597450987),(1305,1053955576193826954),(1306,16107552912),(1307,16710811702),(1308,16107307055),(1309,1666385743700254775),(1311,118211057508499),(1312,136355885293748),(1313,14020088508102268911676),(1314,8412728726839155613899),(1315,68916704763853643288092819),(1316,2373289537630070031098943830769682),(1317,1540279456911474743),(1318,1103507267595632840),(1319,1026944424662982860),(1321,1121521666642092236),(1322,1000363755031165807260345106502),(1323,7626810007715084128178996790558776),(1325,9298001285247925452954),(1329,76171477301716485378080824),(1330,15101141152),(1331,16980475965),(1332,139104060383445),(1333,563012083009732650),(1334,70375925432362),(1335,819734300642893839),(1336,1288077324331466777),(1337,319503),(1338,7140022261010161706786314215194656),(1339,16980541613),(1340,128656954998988),(1341,8633913996643820470441),(1342,1441220603993653277),(1343,129207784300683),(1344,8855450584058294812829),(1345,916185040805901156987932467227),(1346,9335137994165448188104),(1347,13356005721448725102666),(1348,1026944424662892697),(1349,16174940265),(1350,13873037025297109286937),(1352,576527280340926520),(1353,9298276037806114144312),(1354,10551929455767185498137),(1355,12322934001327489499150),(1356,108816532174566936275124262),(1357,13577312604388730871887),(1358,12987052816778052313120),(1360,4722929486155286315037),(1362,188030850195478),(1364,114363102478471),(1365,1085491219147604103),(1366,15101198369),(1367,1950088878576943126),(1368,963884683359764680),(1369,4722875442959758254112),(1370,13208954238649337233506),(1371,130307229155533),(1372,1053959974777635020),(1374,1612355194636222534),(1375,16175169641),(1376,824254950485975175),(1377,1932092624492609558),(1379,1396163716999209010),(1380,1654931),(1381,977399330197004442),(1382,1121528813467672783),(1383,12322934001328026411082),(1384,1288072926284955665),(1385,139104396075189),(1386,14564368538),(1387,1139544862251368652),(1388,123615875086320927223398406),(1389,1012721393541574235948188811274),(1390,15089999657227509891106),(1391,16617114724944771795730637837180223498),(1392,123709018054801),(1393,123708816728209),(1394,15089909585234358534178),(1395,8412728721337704718481),(1397,1486230763086635051),(1398,2535581007851665260734022372622370),(1399,1261651),(1400,679963),(1401,9334894762398818926739),(1402,76473450479738993235148974),(1403,1080966172666945587),(1406,129206509420686),(1407,307042983687456028022492430370),(1410,139102516641946),(1411,9298240006267967496396),(1412,96218677207186),(1413,188022327394323),(1414,117657945169943),(1415,1288077323928805393),(1416,277331515939597768003812868140),(1417,9335174029561348923596),(1418,1720347),(1419,1654811),(1420,614427),(1421,9335174027361922941128),(1422,1720395),(1424,14094147731),(1425,128105319817350),(1426,139104865845460),(1429,9335137998015148269772),(1431,1540278906820091926),(1432,139104865845465),(1433,103366643826845),(1436,1139543212782403790),(1437,103916064104594),(1440,130305953980587),(1442,1378133375638200343),(1443,1139547061341741268),(1444,13652112894997371207764),(1445,132506923581645),(1446,7600878309719059595398),(1447,1630361895557636173),(1448,6937411060434858232601497146245154),(1449,842273197286178962),(1450,1117015867454570701),(1451,139103993028781),(1452,139104865648749),(1453,15772336333),(1454,13429788193594314154028),(1455,139104932552885),(1456,846779546498138282),(1457,14363033675),(1458,128105319882922),(1459,16711844042),(1460,15906521293),(1461,963849490866233359),(1462,6383294111765278867592),(1463,1085497268139466957),(1464,9298240006267967553743),(1466,977398780843909322),(1467,129207180632271),(1468,103366643761299),(1469,61661120465599488792330378),(1470,8670987639222433071242),(1471,277328793864084120747364335632),(1472,1338782651207984607975840436797446),(1473,112443752373287389384835154),(1474,134705946730703),(1475,76473745650166571388731592),(1476,14362992845),(1477,9335169523212539822280),(1479,1288072926284922897),(1480,1288055334098878481),(1481,1612355193629237289),(1482,76473708761182573084483798),(1483,9335169523761154588851),(1484,7933036814230610911367),(1485,968388282986668167),(1486,231454177771558),(1487,247614002861602096447494873094),(1488,1842034376712814626),(1490,12212194965348715659298),(1491,136355617013933),(1492,114852675792886373519163437),(1493,842273197621723275),(1494,788210208669253766),(1495,1504246261309030447),(1496,114363102257291),(1497,1396148323836420134),(1498,129207784562858),(1499,113648177637705798149472344),(1502,29922832695026112912244742),(1503,1288061931168702478),(1504,100617059385513),(1505,17678365996683880259305353872605144617234569127132264407351302),(1506,113811198886023),(1509,1026944420635943057),(1510,139104395853997),(1511,2351232),(1512,70370489188366),(1513,1121528814205796553),(1515,1085491219280551951),(1516,4722848400468722704410),(1517,1504250109666910222),(1518,576504186167099414),(1519,1008906378531954727),(1520,1135030261869445181),(1521,927843788289327131),(1522,1080966175620202523),(1523,1008892084880891931),(1525,1085496717980573866),(1526,932345739925078151),(1527,12987016787981905813536),(1528,842273747041968275),(1529,842264949942206598),(1530,136355146301539),(1531,102265051635847),(1532,1026919682832433320),(1533,842269349062525062),(1535,1135039612953886892),(1536,111062688153747),(1537,101716571013289),(1538,9334894774494990540970),(1539,139104865886381),(1540,1139539913509036205),(1542,9150593952648576835612),(1543,1085495068847775956),(1545,139104596992181),(1546,75264229273503114548084790),(1547,12013748371),(1548,12483747926),(1549,927841584635502646),(1550,1139513522210095274),(1553,1058470170803527855),(1554,15100805209),(1555,123323642009942486371598374),(1556,96218610016391),(1557,788223404419457159),(1558,788223404620783751),(1559,11744403471),(1560,15771869323),(1561,7302553858654636794423069062586440),(1562,1080994218401956011),(1564,914332989407846546),(1565,1139547610761617589),(1566,1085492869623120084),(1568,6752197464743073595478),(1569,14094393501),(1570,13355929156955920621615),(1571,129206576603278),(1572,1013423729169260689),(1573,83568655515672),(1574,1117015867252736089),(1577,8634085150470546735193),(1578,76473561182725833286451372),(1579,128104850071694),(1580,1135044011470176425),(1581,8855364996965891448886),(1582,8412728725739174199456),(1583,927841582420713487),(1584,9335156008563756302517),(1585,1058469621383159953),(1586,1080963974248079414),(1587,196819762872358),(1588,128106460790951),(1589,59485386977856219074107836744107081762),(1593,130305752514731),(1594,13557252179),(1595,9150593984536695742522),(1596,886437914542878050476154732583),(1597,1974501),(1598,1135020364117237831),(1600,74962293209725405503021223),(1602,14094123083),(1603,138554169589859),(1604,1135043453861634153),(1605,8855450582408893153424),(1606,936862535235526801),(1609,14462490573459618586630),(1610,123709018415303),(1611,9298240006267967209642),(1612,1117021358032502889),(1613,1116991675178483832),(1615,76171477306278364759810248),(1616,130302598029450),(1618,12550594707),(1620,139104395567261),(1622,9298276004824792498293),(1623,8412557571359201657000),(1624,1135039055613829232),(1625,247606446115881703097323814922),(1626,1612355194636296262),(1627,13872528070710125273144),(1628,111063292403859),(1629,129205234262191),(1630,15089733908563463725062),(1631,13557522589),(1634,279804675123381625398302769186),(1635,76473708756678421285118124),(1637,2028374673607142817089751238328326),(1638,102816082641051),(1639,1058463574136578248),(1640,1139513522210095258),(1642,1053941280395296874),(1643,846779546028318867),(1644,1026919682631098536),(1646,927841584031326247),(1648,8633913996085943459883),(1650,1008905284121591904),(1652,8633913992245572386954),(1653,8633913992245572591751),(1654,117659959230487),(1655,810742502202146832),(1657,132506722099345),(1660,1396163716999208998),(1662,1441222253529718809),(1663,11437247068317056942099),(1665,117269494108169190139822114),(1666,1139514620849135674),(1669,1008919572671488015),(1670,11437454258090581360695),(1671,195614475623089175148057739279),(1673,9150688561780017922200),(1674,96218609991815),(1675,1711436585126035516),(1676,123709421117645),(1677,122408351372412926619615298),(1680,932341341542989959),(1681,702640709861343247),(1683,123315045737123898500644930),(1685,8634040110076361064586),(1686,129206509330589),(1687,129206576603151),(1688,203423812059234),(1689,1058460275534323857),(1690,136905372598441),(1692,129204361502859),(1693,1121528812259319953),(1695,1914089222441812010),(1696,113811198918795),(1697,15772278931),(1698,20771641885508748052392930660361502754),(1699,100617059156103),(1700,113811735830663),(1701,129206576603271),(1702,14351864159359312551942),(1704,96218677100583),(1705,14351864157160289263626),(1706,96218408665131),(1707,2028404386283927211470834052063238),(1708,2292159902540046377451316576682018),(1710,1693419988130340920),(1711,1396149423549374502),(1712,132506722246863),(1713,1026944424595849423),(1714,14942159963120948363279),(1715,139104396075216),(1719,132506251952273),(1720,1067478468093370536),(1721,100617059377294),(1723,139104395681965),(1724,1116992772810154000),(1726,100067572031634),(1727,1135039057962598461),(1729,123314123386407213708361757),(1733,1693423836756484184),(1735,792357796324418884868403224608),(1737,2535548817784198423396314847182882),(1738,7563885732483294199953),(1739,9334831712004035788945),(1740,55617266144289887205113992),(1741,9334867740801054752921),(1743,1085481323140030609),(1745,8264983604474263158880),(1747,1612342548507516966),(1751,9150404814659709632569),(1753,75263491412736369298186390),(1755,594245071879327059109264850984),(1756,15771754635),(1757,1612347497450496047),(1760,931005871798696969020778168376),(1761,8855491099955487432747),(1763,837755302261776400),(1765,837748699420811279),(1767,708163969013839111175342243872),(1768,9298275991627162722397),(1769,9298239962829606887517),(1770,9298122867041077305433),(1771,9298240005716868702286),(1772,8670987641971212140682),(1773,9298212957725321977899),(1776,12281905238),(1781,8670987639219748421766),(1782,9335169526509195460789),(1784,132506990542953),(1785,9150269686874108518416),(1787,1914077675757625358),(1789,76171182140359338062487722),(1790,842273747645841542),(1791,1134990677102207000),(1793,9298167937122211668057),(1794,59485062429591394799044395789080657991),(1795,15052930516600733884422),(1796,247610677356250354299502420008),(1797,1414163272303001629),(1798,74961665921321318558793817),(1799,9150666047630171045977),(1801,11745214503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c320f1c7971519 0x5aa113c42b084e 0x1474484435f979e 0x2b0c491438d8cd6) (w 0x13a21eec38b073b 0xd448544278e76 0x10c630287b08857 0x13562858c390a1d)) (q (w 0x1cc22b8c1770ff9 0x7843a68b790282 0x196411081f88cb3 0x2a0fcc1e10e9a) (w 0x76c0fc83470696 0x34423489e083f3 0x88446a87310aa2 0x278232cc3270476))) (q (q (w 0x154448889c10946 0x49c18e8c9711aa 0x236c65881770cb2 0xd431289071166) (w 0xd1415f86271026 0x72c4658caf0016 0x7e60fc81e103b6 0x19660fc82411999)) (q (w 0xc9a34fc1771025 0x90432c82d785ae 0x7843a641f983f2 0x4e439841f983f2) (w 0xf1c0fc4135826a 0x7e612e813983c2 0x1ecc2a989d312dd 0xa044c0825d0636)))) (q (q (q (w 0x86412e43c7837a 0x4e431283c70016 0x1a7a14bc035052e 0xbdc1b28a57069a) (w 0x18e400586f90f2e 0xb7419480350572 0x4e4313862505b6 0xae614b81f90432)) (q (w 0x2e17a82f70015 0x1fd42658cc71525 0x88c10c82b90016 0x189c46d88b303f2) (w 0xa5c16d82dd0c4a 0x5f44b8400b8272 0x2b0402a87308273 0x27020fcc00b04ca))) (q (q (w 0x4d4409803502ee 0xc9c09381f903c2 0x4d60058bf101be 0x2c09a82d504b9) (w 0x2c16c8262826b 0x1fd401a813883f3 0x1ac012873101f6 0x2c11080df03f2)) (q (w 0xd44d2400b826a 0x25c209cca09026b 0x35c2cc41f98302 0xa5e0bb881081af) (w 0x205215cc2e5110d 0xfbc2dc42d582ee 0x196655786b6878f 0x44a352c6050bf9))))) (q (q (q (q (w 0xa3c4d846b18662 0x1eec17487d88dc3 0x19a6334892285d3 0x1a0a379cb2b0741) (w 0x5846a983150656 0x1c046a68d028e3b 0x1a4c141871d1382 0xf1a141c0350d6e)) (q (w 0xf5c14643c7847a 0x11865408460851b 0x11ec06480c30241 0xfc27d82ff0c46) (w 0x197201fc37706ea 0x3fc62042ff869a 0x13c427b8b8a8e3b 0x13de043840e89e3))) (q (q (w 0x1eca38fc1811721 0x6143bd473d973a 0x1d664d9865c8eab 0x1ecc39b8aef094d) (w 0x2b8c0cb82c08eb7 0x2b4121822c8583 0x1db613888a48ebf 0x167a3b8c1851175)) (q (w 0x2efc40b477b8446 0x247c0b447839112 0x1e760cb88588f2b 0x1e7e1d283a90bc9) (w 0x2fe213fc00304fd 0x49c0a747af94f6 0x1d46f98b6a8f6f 0x189c689865a8f97)))) (q (q (q (w 0x2026226858c8fd7 0x2ae2415c4690949 0x33321deca53077a 0xacc14d4851863a) (w 0x216e0e18c0490ab 0x30f23abc757181d 0x30f2433c381138a 0x216c2ea489b949e)) (q (w 0x35f411648e3986a 0x25c1cd86a2845b 0x23de261853a91e3 0x58a48ac4730a1d) (w 0x151c2a484931356 0x2b4019819c82c7 0x24447040af815e 0x24862b18d708927))) (q (q (w 0x29e2498c27100dd 0xd34599493588d2 0x87e10f8bea9283 0x27220b9c1731529) (w 0x19d41d8466d8cda 0x250e0cb8d948763 0x3321dcc6750771 0x2441f40cd8ce2)) (q (w 0x31622680c48ce3 0xfa41fc1a711c9 0x13e4278403f8382 0x174e47185d289e3) (w 0x1c0a471c66b1541 0x64c08b470386d6 0xade1b582b6822f 0x14fa230c37708c1)))))) (q (q (q (q (q (w 0x19e43c2453f8cf2 0x198e3318a628cf3 0x2f0a00fc673003d 0x18ac06646738cd6) (w 0x1e163378a90819b 0x2aca218c6670861 0xdec23046758cea 0x198e315866288c3)) (q (w 0x239634e80470b65 0x3452124c24913e1 0x3d45974949812e 0x23bc399841c9297) (w 0xcd619a8ba88e67 0x1a3a44dc4731135 0x15244b4861d08a6 0x187603b8cee88a7))) (q (q (w 0x242c6ea838d0989 0x14444a78802898b 0xe2c256468f8a3a 0x1cf64da873c895b) (w 0x542159c2b30f81 0xbc44434247848e 0x2404d47c18fca 0x10bc484409b800a)) (q (w 0x54c3d1494d8306 0x23cc39c494f82e2 0x1ce64c888bf1182 0x236a15cc2b910c1) (w 0x236a4b1c87105ca 0xb94336496b8cea 0x25ce04388a492db 0x3420eec03503b9)))) (q (q (q (w 0xd0444440fd81fa 0x12924c5c9a91006 0x6c4132498d8716 0x167449085a48363) (w 0x263e1ec88249243 0x22920bfc44d02fd 0x292c60d49918716 0x10a46934993894a)) (q (w 0x1a0a4ccc53b0f32 0x7c432987c3047a 0x8cc41f465386ca 0xc54189804d1343) (w 0x51e1d581469353 0x19724d5c13d126d 0x181408949b19942 0x27261f78938936f))) (q (q (w 0x118622a845f08c1 0x27361a98a651499 0x3174527844f08c1 0x2b342a1446195c6) (w 0x27d61c58cb493a3 0xaee09182bb0239 0xd43fa83b71261 0x284e197880693ff)) (q (w 0x1a444328ad10f89 0x28a64e0892301ea 0x1b9a0f1c4cb03c5 0x6043e24a3d841a) (w 0x185c31383bc9497 0x2d5c53b8497038a 0x333451a43bd8696 0x2d5c24b8a79089e))))) (q (q (q (q (w 0xc840e483250b9a 0x150c1a5865d048a 0x70c53b83bd1482 0x125e702856c877b) (w 0x230215ec2bd1825 0x360a4b5c8a712d6 0x290629e89010982 0x2062526c2f10fb9)) (q (w 0x1fc3654a5185be 0x3bc67f420b8416 0xf8c1f5859281df 0x7d40f6856e87d7) (w 0xcbc499857083db 0x19ae33587b09267 0x21ba3d8c5511105 0x130c4854a578aa2))) (q (q (w 0x1dc6fb86a894b3 0xe02354cb8f085e 0x1ada1d9cb770766 0x1d9c2c14a5d806a) (w 0x2986391840e94bf 0x1b7a531c6c5042d 0x6043eb4a7b878a 0x1eec3e984569503)) (q (w 0x2a360be81810fa7 0x98a547c2dd1339 0x6344854a919902 0x1ec56c418d885e) (w 0x1ef452089c102d6 0x4f43e784230dda 0x14445558aa9024e 0x1efc3e487d10022)))) (q (q (q (w 0x2afc2b747c98f9a 0x29b42c9824f0b4e 0x9bc2a887c9078a 0x13a43a886911472) (w 0x1bc332876f121e 0x1f523e6c0351a92 0x352403787cd04de 0x1d43e48a348f9b)) (q (w 0x13a4348875102d6 0x1bb4093806f006a 0x1f341eb8511027a 0x2e1432d47c99a92) (w 0x2dc42b18733063a 0x241c228859d0b4a 0x2441eb8c470a22 0x170e2e1850a8e67))) (q (q (w 0x236c45f8e0f13cd 0x11442228ad68f9b 0x1e5c4858bb693cf 0x784498490b8c72) (w 0x313407f80330062 0x1e8c3e6890b152b 0x279c30188291886 0xd422784230122)) (q (w 0x1ccc2288445170e 0x10442e1444b8896 0x111422887330896 0x2d8c543444592d2) (w 0x231c46588d30aa2 0xdfe332876f06fe 0x130c09082fb1ba1 0x13141cf80ff0066))))))) (q (q (q (q (q (q (w 0x1e942858cbf0922 0x1e6425d89090c72 0xbee01a89230ea2 0x1e643128a950f99) (w 0x104401a89230ea2 0xdfc48d809105f6 0xd42118451089e 0x1bc1018bec85f7)) (q (w 0x22f44da82710b2a 0x4721cfc78b117e 0x310c06c8411891a 0x1d543d180ff0066) (w 0xdfc48d82fb02e2 0xd4332876f073e 0x1ccc2228451089e 0xdfe318854485f7))) (q (q (w 0x4f41bf86a70ea9 0x1dfa1bfc1710122 0x2440b8837f0d4e 0x24c21bfc7c905f6) (w 0xa044b7839f84c6 0xd44d28a090122 0x111413189fa888b 0x244312841f005e)) (q (w 0x124c31287a88897 0x1ccc09e85110896 0x1072225c7c905f6 0x24424986250f52) (w 0x1ccc3da84448a8b 0xbec5548397079e 0xb6c31280050f92 0x111601682dd005e)))) (q (q (q (w 0x29b417782ed1401 0x22cc46a88db1616 0x17b22e1c8951192 0x24c42e143bb8776) (w 0x1b8c491873b049a 0x18942228a1f0776 0xd41c1802f0046 0x24417d87330022)) (q (w 0xaca011c0050f92 0x8c20f402f92d2 0x24417d8aa9078a 0x1ba011c0050f92) (w 0x1adc37f8d8f1a8e 0xd41bf844b0a8a 0x1ccc17d80230122 0x1bf21bfc0050006))) (q (q (w 0x204c076816b0672 0x2254464883d1166 0x1bc09382710f2a 0x1a41218d21064a) (w 0x1e8c11b8329015e 0xc17d80230122 0x1adc49186911712 0xbfa121c005006a)) (q (w 0x1ccc121885f186a 0x2ba121c37f1712 0x90c2f68a1f1942 0x1400182fb0122) (w 0xca411b424386fe 0x2cc42ea84930fd6 0x150c4b4817114a6 0x90c2a483bd0332))))) (q (q (q (q (w 0x1ccc17d8023006a 0x90e1bf8b89000a 0xd9419489b10159 0x1adc05886ff02e2) (w 0x784010875f10be 0x8c17d837f0486 0x1401a80910e66 0x1fda011c7c90006)) (q (w 0x61445f40b182fa 0x9c445f424384e2 0xbfe6a68a7085f7 0x36621bfc02513d1) (w 0xe5c27e43bb85ea 0xdc29b803101b2 0xeec5b6800703be 0xcc31387a30ee2))) (q (q (w 0x18940b889290122 0x124420841df81fe 0xe5c01c83c28777 0x77e0ef87548073) (w 0x1d221dec177101d 0x1b043d143c382ee 0xef61de86ed0efe 0xbb417786330c99)) (q (w 0x14e42ee84308823 0x244a222c6390e96 0x134c208444b8c0a 0x18e43be87a50896) (w 0x19bc40287fb101a 0x32da225c5150c0a 0x19bc22586390f2e 0x112e40588150c0a)))) (q (q (q (w 0x14de20886051ab9 0x203431c877d0f4a 0x181433788050ff6 0x133426986390f2e) (w 0x14e640588150cde 0x14e431c84451371 0x1814337880b0896 0x9f43de4445902a)) (q (w 0x1114225c80f0d82 0x11145268cb6888b 0x181433786390f2e 0x37ec2cf4445902a) (w 0x151613e87d48a73 0x5b40b480711a99 0x11860cb846080e3 0x177c2f08d450e9d))) (q (q (w 0x12540318c548b87 0x15245718455139a 0x12564278d5688ab 0x175611185391975) (w 0x53a2eec28d1bb1 0x64c06a811d0142 0x8dc35081468143 0x147449188e3071a)) (q (w 0x18c65a0865c828f 0x3944e0830f059d 0xe32326c6b70dca 0x72c51746a1885a) (w 0x10b424f840c8d4f 0xaac11b440d8cea 0x1cce5d08add0226 0xaca346cadd0d19)))))) (q (q (q (q (q (w 0xa7416d81bf0386 0xace00280ff03c2 0xeac26682ad12a9 0xd944f786370472) (w 0x18e437c87b311f6 0x1c2c266899a8757 0x10e421a81b51a36 0x1be43c8827904ea)) (q (w 0x78406647498c72 0x98c634841e8e9f 0xe6c04b84208ebf 0x1d7c2f7479587ae) (w 0x9c59186c88ebf 0x9e4c08a2b1846 0x270411b830f0e01 0x132c00f46c9806a))) (q (q (w 0x18bc11b47b585e2 0xd44f747c9806a 0x1fae0bd8b8e8f9b 0x11a428883c51505) (w 0x2a1a402c1270a1e 0x11b430048d39312 0x1dd433d87050516 0x177c2de8aff0ee6)) (q (w 0x12c00b823d03e6 0x1b3463382570752 0x2824332890f0d6e 0x154406b83e7134a) (w 0x11b647281688517 0x1fc45c58dff1225 0x137427184bb0fee 0x169c20b470589ca)))) (q (q (q (w 0x1fe424b8abd0f3e 0x1814303877d121e 0x15dc48986390cca 0x12ec24c87ef0cde) (w 0x13743f88a4f07c2 0x20d220bc4e50fee 0x193c2ca82a7046a 0x1e5c3d2876f0c6a)) (q (w 0x278431c86650902 0x1814333899d0862 0x2a142f687f90b4e 0xf843f887e70fbe) (w 0x1fd224bc5510fee 0x12ec2a88497082e 0x257452784e509c6 0x1fcc26e87f10fd2))) (q (q (w 0x31438287f4882f 0x3163f887e9082e 0x1fd44fe85c10bd9 0x13743f88a4f0e0a) (w 0x2af41c38cc4882f 0x244c3cd82ab0c0e 0x1f9c3ef87b313de 0x293c1f084bb0fde)) (q (w 0x15dc33780c50fe2 0x154427287f70fea 0x293a062c4170fe6 0x1fc406284e51406) (w 0x189c0a487ac818b 0x12ec3fb87f90cce 0x1fe430284e5018a 0x31627287f7018a))))) (q (q (q (q (w 0x105e06287f11879 0x5c403b84730e49 0x28743f484230a8e 0x105c2a1845f0f76) (w 0xa3c6254417818a 0xc1465b44978932 0xca419887970ff2 0x137601a8a0d0c72)) (q (w 0xe9c26c8ba10e81 0x1f7c3f985510ada 0x1e142bb85310fde 0x181c3048665121e) (w 0x28543d988fb196e 0x1fd401a84991896 0x136631187f7082e 0x1bfc26c868b13fd))) (q (q (w 0x285401a80c50d6e 0x105c24c8c4b0c46 0x8dc51687f8818b 0x1e5c0ac866d196e) (w 0x18e426e87010df2 0x285406287e5092e 0x12643118c4b0fee 0x31601a84170fea)) (q (w 0xc4a11bc3610c6d 0x105e1478bb3049e 0xa3c3708af109e9 0x1f1403b8864892f) (w 0x1f6403b88a689b3 0x1f640c188c089bb 0x25c40968dca8307 0x138e4b88d231382)))) (q (q (q (w 0x114e29384530a8d 0x1072293c0e50189 0xa2418a4667889a 0x3d401443338666) (w 0x149e2938b0c8cdf 0xc9a35bc9bd0a49 0x25c3a9813f182e 0x972382cd4104c2)) (q (w 0xc940028b3b03c2 0x1d0460b87528e83 0x274c57786008e83 0x29fc46b85510f66) (w 0xd448382810e82 0x1dd61118741864e 0x1dd4382809b1611 0x23c29247e78446))) (q (q (w 0x14963ba80550fce 0x16cc16e82db10e5 0x2823bac03506ca 0x2c448689431512) (w 0x1be4348877505aa 0x18e4491832904b2 0x30c45a8323064e 0x143c6528479019e)) (q (w 0x233c035813f0136 0x22c3a9409b806a 0x26ac40a408b811e 0x233c0b8818302ea) (w 0x262406b40a18fb2 0x49c3a085510406 0x235c491869115a2 0x2843ec8525114e)))))))) (q (q (q (q (q (q (q (w 0x22e01a809b0116 0xb6c17b82f519b1 0x39c43987f70532 0x26e06f88cf01ea) (w 0x1c3440a82d500f1 0x236c068857901aa 0x17f42f884690906 0x15b416585750c02)) (q (w 0x1ac1c184150ae6 0x1d4c42088cd112e 0x1fdc06f8095012e 0x11d452340a181ca) (w 0x9f446d81e50886 0x1f6446780a10832 0x3943fb86b70126 0x274c3cd862710e6))) (q (q (w 0xf1449186910f66 0x1dbc2ca83e70b4e 0x22d42a880d70cca 0x25404b87530136) (w 0x149446b82590432 0xd404587050406 0x154406b83c51802 0x1c1410188d70d6e)) (q (w 0x22c04a80970ea6 0x1f640fc80350a4a 0xd4035808b0126 0x15fc1b089ee8117) (w 0xb9c576409b806a 0xd4043835e8143 0x60e11e85b882eb 0x7960c0817d0f75)))) (q (q (q (w 0x22120fccc9911a9 0xb7c4d442e7957a 0x19621afc1f1051e 0xd4370828f04aa) (w 0x105601a879884ab 0x18ea23ac0350a75 0xd431a4483806a 0x14ee01a86368a4b)) (q (w 0x193a2bfc0350bc9 0xd429e45e5806a 0x18d601a86508a7b 0x20c21b2c03506c9) (w 0xd44cd4637806a 0x18ee01a87008c73 0x1eca327c0350f59 0xd43324651806a))) (q (q (w 0x199601a89c08cb3 0x244235bc035109d 0xd44f04701806a 0x1e6601a89088eeb) (w 0x33f23d6c035132d 0xd44a347b3806a 0x20c601a8a6c8fcf 0x2f72427c0351b15)) (q (w 0xd437348b5806a 0xe1601a83848dcf 0x29d2472c03512f1 0xd46e04909806a) (w 0x244601a8a0c9217 0x1b2a04ec0350139 0xd442e46cb806a 0x206e01a881a90bb))))) (q (q (q (q (w 0x1b822b8c0350ae1 0xd40af46e1806a 0x1ff601a87fc82bf 0x35a1eec03507b9) (w 0xd41db40d7806a 0x23de01a88f6876f 0x2f423adc0350eb5 0xd41ce4923806a)) (q (w 0x1e7e01a879e873b 0x1cf2262c0350989 0xd427a473d806a 0x250e01a8d8e89eb) (w 0x28a219ac0350669 0xd45ec4947806a 0x186601a861892ab 0x29024b7c0351331))) (q (q (w 0xd43294971806a 0x82e01a820a8ca7 0x25324bcc0351479 0xd424a494d806a) (w 0x63601a818c892b 0x24ca0a3c035028d 0xd43264933806a 0x1cce01a87328c9b)) (q (w 0xeaa346c0350d19 0xd43a443ab806a 0x265e01a8a588e93 0x8da145c0350515) (w 0xd424b4237806a 0xd601a84e2892f 0x2772271c9251109 0x181429d4925837a)))) (q (q (q (w 0x266e17182a49333 0x31824d2c28f0c75 0x71c32e865b0b96 0x19642a88d3e9363) (w 0x17924dec8a31373 0x1c0444149c18662 0x173c15684f4939b 0x173e52e86930512)) (q (w 0x21824eec57718cd 0x35624f0c8831b76 0x19d443c49e7886e 0x21924f4c88510fa) (w 0xb8c4d249ef8cea 0x25524ffc7f510e2 0x20c0b74955851e 0xede1db806e941b))) (q (q (w 0x238c0a484e710d1 0x21cc40084bb133a 0x23c4503881e942b 0x10ac43284231762) (w 0x21a443884bb0cea 0x21b427584e71406 0x20040bb8a1510ea 0x28ae0a4801e9453)) (q (w 0x5dc50a88751452 0x188c40084bb10e6 0x21c450188749453 0x28a40378271142a) (w 0x139c06281870c46 0x28f6400886d149e 0x12ec43684eb1455 0x9c44384a4190e6)))))) (q (q (q (q (q (w 0x21d45208a03148f 0x28f4434818b142a 0x2004514806f0c46 0x279c50188709453) (w 0x18e421582ed0a2e 0x20744358873054a 0x218419784bb10c6 0x21c251ec8010316)) (q (w 0xbac4f38423047e 0x207443582a50856 0x62c19784bb10c6 0x1f8c40088610a2e) (w 0x18e45148a3d09da 0x28f640084bb0316 0x3140a481870549 0x28f443484e509ce))) (q (q (w 0x28a44308801065e 0x62c1524a3d90ea 0x137c27588690292 0x2004197886d149e) (w 0x238a514ca2910c2 0x200425d8a418316 0x29665148a3d149f 0x139c06281871429)) (q (w 0x28f452c886909ca 0x141a50ac8011452 0x19d4438450786ea 0xe942f984a49453) (w 0x1a242ba8d830a4a 0x165c2c982330bde 0x108c246850b078a 0x13a439d86db0f2e)))) (q (q (q (w 0xbb417786590ede 0x164a51ec4bb003e 0x172452cc3c514ae 0x21bc32c876f147a) (w 0x21cc5988b950b4e 0xa4431881d10d6 0x10544008531142a 0x295c36f4a3d8976)) (q (w 0x17241c083c517a6 0x1b7e4378b8910da 0x29a428585a714b1 0x19643b786df091a) (w 0x21b45c483b310de 0x295c61946df942a 0xa443586510f36 0x1d94432862b142a))) (q (q (w 0x1b7c43284290e16 0x145c28d886310d6 0x108c4388a3d0632 0x21b440084bb082a) (w 0xf142f085928633 0x2e1c1bb85c914ae 0x21bc5c485db10da 0x279a36fc6590ede)) (q (w 0x1b7c439853f05da 0xee44328b890766 0x207443584150632 0x285425d886d10c6) (w 0x62c0ee88010a2e 0x62c31c41dd9002 0x7760ee88010976 0x1ed44d98a890fc5))))) (q (q (q (q (w 0xa443688731662 0xc660ee8869142a 0xc621dcc4f919d9 0x2a243f18801030e) (w 0x21a450a8b311366 0x18f218cc86d03ba 0x21a418c8a531366 0x77650a886d03ba)) (q (w 0x11a428781270cc9 0x13e43f18187094e 0xa425d84e90e76 0x21a218cc801142a) (w 0x12ec18c863d9482 0xc660ee88751002 0x21d440084bb0c79 0x28540ee83190772))) (q (q (w 0x169c5b788708633 0x15d41a085e50bbe 0x293c43a43b99512 0x5244ce463d83ba) (w 0x21d418c86df90e6 0x21a41dc84bb03ba 0x21cc24485250c7a 0x1b6c3cb87a50632)) (q (w 0x21b440081dd10ea 0x159c3ba41dd8976 0x1b6c3cb85250946 0x218218cc4bb0c0a) (w 0x310c43788710d62 0x12945ad846908ae 0x1e9a1dcc02910da 0x11ac386893915ba)))) (q (q (q (w 0xee41d48319094e 0x139c544802907c2 0x21b4431881d10d6 0x1cec29881dd028a) (w 0x1e5c29281f509d2 0x12ec4ce86050db6 0x277c4e485e48633 0xc640a443b98c0a)) (q (w 0xc6625d862b133a 0x1fac093810310c9 0x11a416087c5161e 0x13a4348873b094e) (w 0x13e40148ced0fc6 0xc6443984e514a6 0x40e0ee84bb10da 0x294c0528b8909b1))) (q (q (w 0x13940ee886d0582 0xb0467687c502f6 0x1f8c0ee886d09ca 0x143c09384588633) (w 0x1a4439d844908d2 0x21cc3f1802909d2 0x12ec51544498632 0x1f140bd831910e6)) (q (w 0x21d4436844908c2 0x5ee3f181dd0206 0x5ec27c81951445 0x774436810310ea) (w 0x37415a83228207 0x77409e81510186 0x12ec36f40c3891a 0xa4676875a81bb))))))) (q (q (q (q (q (q (w 0x3741fa84de82f7 0xd1443a852d029e 0x310c24680c3069a 0x77409e886d197e) (w 0x77409e84bb02f6 0x14946f888708187 0xd3443a8489136e 0x21bc0a987970652)) (q (w 0xf4c1f983f50db6 0x13b4288887307e2 0x4f425d886d09d6 0x21d20a9c0c303ba) (w 0xefc579811b151e 0x123423d84fd01aa 0x12ec3ad80df1886 0xa40ee813d0206))) (q (q (w 0x5ee0a980c310e6 0x144423d83f50145 0x5ec27d84f30a1e 0x21b409e80c302a6) (w 0x244c43840a383ba 0x30e439862f0976 0x1b9c18985f51009 0x148a0a9c209065a)) (q (w 0x21bc0a986b30e8a 0x21d44f388711462 0xbbc30186070c0a 0x21ac241852505da) (w 0x7740a28863103a 0x274c3cb887310c2 0x1dbc52e86930ca2 0x240431c83e90cb2)))) (q (q (q (w 0x61436d874b0976 0x2b920a9c10310d2 0x18243e4870d065a 0x17bc061417b8c0e) (w 0x15d41d6817b0c9e 0x18e421183e902a6 0x1b6c3a581851202 0x218c40e886b10e6)) (q (w 0x218408188690976 0x17b443840c38146 0x21a421584230cea 0x10520a9c4bb0206) (w 0x1b6c37c417b8e96 0x61c36087e28633 0x62c43481890f8a 0x245a0c4c86d1002))) (q (q (w 0x6260c4886d1796 0x15320c5c0d90a41 0x292a053c065014e 0x62c08e41898312) (w 0x19620c5c0651512 0x5f43f143bf8e42 0x40c1a941898312 0x11265328d1287eb)) (q (w 0x62443a83310549 0x40c2a3445990c2 0x13ce13e87c48947 0x128e43884a3032e) (w 0x1a4456881271229 0x136405284e919da 0x21b450e8c3d10ca 0x6541fa87c50312))))) (q (q (q (q (w 0x40c2a384a30206 0xa9416385fc87eb 0x1e6c44187b118ce 0x31d2251c65113a6) (w 0xa3c48885ff024e 0x13f40c884a289fb 0x32a45e684db07e2 0x15d432889d30c06)) (q (w 0x288461e85851636 0x19741948241120e 0x71430b8d770b9a 0x17342f58a770c86) (w 0x195430a4241980e 0x1acc344878f0ece 0x31aa1f8c2df05c2 0x86408c44a384d6))) (q (q (w 0x23f41b241bd837a 0x248a27ec2e50a76 0x9b4341425584aa 0x1bdc0b6426d9aa6) (w 0x263c564881e8a43 0x7742a6caa90a5b 0x110c2a64567879e 0x14922a6c1dd079e)) (q (w 0x137c43984891516 0x194447d84bb10da 0x19246988c428c2f 0xf14418859319c2) (w 0x274c3b5861716ea 0x295c31c8651026a 0x21a40ee84bb0312 0x15341d9886f0206)))) (q (q (q (w 0x108c215454d90da 0x624438854d0c2f 0x153608188690976 0x21a425d81890c2d) (w 0x8441e546178206 0x218452b89b90b26 0x7741c0848d1886 0x21b41d9886f0b52)) (q (w 0x25f438a81350ed6 0x18e41f48515086e 0xffc25d81890856 0x218c435810310d2) (w 0x26e457585928c5f 0x1c542d4886f14ae 0xe8c17c897d10e2 0x2194431886b06ee))) (q (q (w 0xbfc4be42f990de 0x295c2b683890722 0x310c43085ef0aea 0xe04317848d10e2) (w 0x21ac43283b305f2 0x185c0ee8863103a 0x19443cd842b07d2 0x13a434881350ed6)) (q (w 0x13ec3f184df0052 0x21a431c851510da 0xbe60c484bb0206 0x12ec0148ced07b9) (w 0xbe443684fb09be 0x2634235874285f3 0x12ec214886310d6 0x40c43481dd028a)))))) (q (q (q (q (q (w 0x21b426f802907d2 0x219443683b285ff 0x194439b82f905fe 0x40c43486390856) (w 0x1dd217fc1890976 0x1d0c1c4c46b0916 0x21ac21b82ff14ae 0xfa40ee814510c6)) (q (w 0x12ec0c4842b0c72 0x137c014810310d2 0xf6a17fc2f910da 0xe243a18391875a) (w 0xbfc4388b2b14ae 0x137c01482f910ea 0x514436886310d6 0x10ac31c83e903ba))) (q (q (w 0x40c43484bb0312 0xa5217cc6510f36 0xa842378835066a 0x1b543ba85fd0a4a) (w 0x1d0c3858489133a 0x21ac52b83890722 0x7740a28863103a 0x624215863907d2)) (q (w 0x23ec08188690976 0x25ec32889d30f36 0xbfe4378873026a 0x18dc3e683ad0e85) (w 0x218c43580dd0292 0x194447d81dd028a 0x21a431c842b07d2 0x21cc0c484bb0206)))) (q (q (q (w 0x37617c886d09d6 0xbfa061c2f90185 0x1f1421788650766 0xa428080c30326) (w 0x10ac0ee886d01ba 0x40c43484bb0312 0xd343ac40c385f2 0x20c206ec0c303ba)) (q (w 0x21bc67082f9878a 0xdec06e8b5b0b92 0x37606188751092 0x2e6429642ff8c46) (w 0x108c43287c5079e 0x21c421586750876 0x62425d82ff1406 0x77443a810310d2))) (q (q (w 0x54a06ec0dd0186 0x62421688710b96 0x54e061810310d2 0xdcc39785511691) (w 0x21cc47d8525075a 0x218c1f0886b0856 0x18e428a865113a6 0x62425d88690912)) (q (w 0x40c0618b550932 0x21bc5a58c6485ff 0x1cbc5a4854f05fe 0x274c29283ad06e6) (w 0x1944215851511f6 0x2d5424484990c72 0x218c43584bb10e6 0xf8408188690312))))) (q (q (q (q (w 0x27ba17fc0dd0186 0x10ac21180c30ace 0x40c43484bb0312 0x153c5a58a568723) (w 0xeb61c888710186 0xbfc315840110dd 0x1dac32889d30f36 0x346c3b283ad026a)) (q (w 0x219421483730e5e 0x10ac42483910a9a 0x12ec31c851510d6 0x37408188690312) (w 0xbfe43180c307c2 0xbfc1e985c107f9 0x219421787c500ca 0x108c1c888710a9a))) (q (q (w 0x7740c484bb0856 0x2124061810310d2 0xf3c47c40dd81ba 0x141c31184fe85ff) (w 0x30c1bd83750206 0x108c42180c286e7 0x21a425d81890856 0x1d2443a43918206)) (q (w 0xe442768873150a 0x10bc21d886510e2 0x207443584bb0856 0x21a4436818910c6) (w 0x1f1406183750206 0x28c0ee83730326 0x4dc09d881e8147 0x64c08b86b906e7)))) (q (q (q (w 0x10ac211842f0f8a 0x219208bc4bb0312 0x3740ee81171712 0x30c1bd837509fe) (w 0x21d21c8c10310d2 0x1f40a9868712de 0x4447880e110ca 0x49c1b9816b02d2)) (q (w 0x774431881d10d6 0x13b43f180dd0186 0x12ec0c4842b0722 0x1b6c3a5810310d2) (w 0x2b20a9c4e90d22 0x136c117825f125e 0x21c4032808f1696 0x21940c686750f8a))) (q (q (w 0xdec1ba800311e2 0x62421584230fc6 0x2d2c0f386c2815b 0xbfc432425f9a6a) (w 0x62412f88710cea 0xf3c565841884bf 0x97c3e2842f10ca 0x108c4838153015a)) (q (w 0x12ec1c884ed0856 0x40c43481dd0312 0x28e05180dd0186 0x45c43283cf0ba1) (w 0x141c5aa80dd03ba 0x28c21584230186 0x40c43484bb0312 0x219451488688147))))))))) (q (q (q (q (q (q (q (q (w 0xb941b240ad8312 0x37623184e88187 0x4d2081c2010a1d 0x203a08bca4312f6) (w 0x151c0b8819514fa 0x191416e86250602 0x1bfc42385650ac2 0x7140e081c714ba)) (q (w 0x2c742c9415392d2 0x232c46385a90aa2 0x129c4048b0708d2 0xf7439b876b1142) (w 0x25a44238651026a 0x12ec27c87f101d2 0x1894014886d02a6 0x7042af81c70c46))) (q (q (w 0x3572074c37d038a 0x32b432888fb05ca 0x233c0e281c1038e 0x131c29b415381d2) (w 0x23ec4bd8781097e 0x194409a86591226 0x21b43138cad105a 0x2244419855502a6)) (q (w 0x70442380e9119e 0x102a0a9c1c7038a 0x157c49083c50c3a 0x71c0e081c51142) (w 0x1dd20eec6590e42 0x7744638551126a 0x117c4048423195a 0x71c0a988cb0bd2)))) (q (q (q (w 0x15841be81c50382 0x3a64b480e90ac6 0x11d4215851513cd 0x191463d84bb1196) (w 0xa943a582dd05be 0x15842aa85650db6 0x3a445d88911066 0x7040e38969108e)) (q (w 0x54e312886d038a 0x24c20eec5a91371 0x232c0ee88c70ef6 0x22045b0820318f6) (w 0x157c0a983290662 0x7144b488470ac6 0x54e31281c70382 0xf145678b071141))) (q (q (w 0x22ec1be855f1242 0x25a432c872101d2 0x97e46581c1038e 0xf142168ab11141) (w 0x97c4638551150e 0x3a445d83791196 0x4d43b5882d108e 0x7140e081c712d2)) (q (w 0xa9c050425f8846 0x13346ae89df0cd6 0x244c47d897b0a66 0x20cc6568651026a) (w 0x7044b488471122 0x10dc46781c7038a 0x22ec211858d1196 0x14ea050c15301d2))))) (q (q (q (q (w 0x36bc153c68d0afa 0x134c386862710da 0x145428c88fb115e 0x27dc32889970856) (w 0x22444198555195a 0x25a442380e91176 0x71c0e08153119e 0x2844364153838a)) (q (w 0x97a050c1530c4e 0x54c05084230b1a 0x28407487708143 0x3a6211857e8143) (w 0x3320a9c4bb0a49 0x130c29f41c19a92 0x279c3cc41c585ca 0x97e05086c0838f))) (q (q (w 0x129a17fc18512a5 0x9c44424301884e 0x1f2c2278c4c86f3 0x2943288737094e) (w 0xdfc1028d4900de 0x37c08386250046 0x41e25b80c908d2 0x129c22786251c19)) (q (w 0x1ac39b800f083e 0x11a4052865104de 0x6e60dd81b9036e 0x1ba114c2291759) (w 0x3fc38e82290372 0x12dc06480df020e 0x1dfc3ce81e4820f 0x2b9c00741b98eaa)))) (q (q (q (w 0x6e407f83c312a6 0x32408381850302 0x2844ab41078142 0xf6441283bc8373) (w 0x14c02e814e8453 0x37c58b866480a7 0x17608383d90452 0x37c06580dd0409)) (q (w 0x17425a838308d2 0x11a406e893e820f 0x12d401681070706 0x17606f80c900ba) (w 0xf3c37d41078c52 0xd20a7c0a10836 0x315c51a403594b6 0x123c08a86450b16))) (q (q (w 0x111c4ae844d0a8e 0x41c27c86c1029e 0x434012802d0212 0x53e050805d0192) (w 0x1c7c3e28dbb0fa9 0xa6c5bd80348453 0x15d432282fd022a 0xc08480df0452)) (q (w 0x1e6c2748691021a 0xac49486e30ca2 0xffc1d0810d004a 0x42427d84210a12) (w 0x119c2488afd1052 0x53c1bf847b06ee 0x43401680250d46 0xd6050805d0192)))))) (q (q (q (q (q (w 0x8a65a9822d13f5 0x45412387a31285 0x45632282fd05ba 0x9c446a890518cd) (w 0x1bc11481150aea 0x194437f879b04c6 0xd42288b8714ba 0x11ec41483770922)) (q (w 0x53c57e802b0006 0x13ec210850906fe 0xb401286a30212 0x28402e80c9021a) (w 0xd670188de805b 0xb625b802d020d 0x14e0b880530f45 0x17605084731ac5))) (q (q (w 0xd2064c0a108c1 0x41e29d84830c0a 0x23b2084c0a10701 0x284275410d8142) (w 0x53e0508936822b 0x27f2114c0a112b9 0x284529422d8142 0xbf60508a88848f)) (q (w 0x1a006c0a10019 0x28450740078142 0xdfe0508b1a86fb 0x2e1a1c0c0a109bd) (w 0x28459543918142 0xf0e05084fa875b 0x12821e9c0a11879 0x28464043db8142)))) (q (q (q (w 0x10060508a2287fb 0x2f2a20cc0a115cd 0x28466c441b8142 0x10ee05088f4884f) (w 0x29121cac0a10729 0x28422e44478142 0x1186050888e88bb 0x26ea231c0a10a95)) (q (w 0x28409944678142 0x115e05084568267 0x10ca23ac0a11235 0x28437944338142) (w 0x128605087568917 0x58a25ac0a10f5d 0x2844e341638142 0x136e05084f0896f))) (q (q (w 0x26aa26fc0a11135 0x28416044eb8142 0x13b60508d628583 0x1152278c0a11521) (w 0x28437844558142 0xece05083b289f7 0xaca27fc0a110cd 0x2844c342b38142)) (q (w 0x29e05080a68a03 0x26fa050c0a10315 0xd7c336418b924a 0xca44af45078662) (w 0xdb451d45098186 0x17ba09cc13906d6 0x4e443b822316ca 0x4e443b452d858a))))) (q (q (q (q (w 0x222c1df84088273 0x241c1b48367004e 0xb1429681390846 0x4e64878658804f) (w 0x9c42681d30ae6 0x2a92013c36d06ce 0x2afc2b6452d8c46 0x169c1b386510f36)) (q (w 0xdb432c876f0b26 0x9e1b480271126 0x180444b82cb0a59 0x1e6c4e98abd0ae6) (w 0xdb41b386510e6e 0x9e013889506d6 0x28921b4c32f1c15 0x37c0168169024e))) (q (q (w 0x9c31388628a5b 0x129431688e88a67 0x1dd4328873b0f36 0x2234312889709d2) (w 0xdac1b683670a66 0x1ab2013c02710c6 0xd9e0f08a7f17e6 0x195c6458c731855)) (q (w 0x1444313882908f6 0x17b21b5c0050a1e 0x7940b5436d88c6 0x1802299c06b011e) (w 0x2212183c56d060e 0x166c6a545378016 0x14f22a5cb0707ae 0x1c6c0bd454d884a)))) (q (q (q (w 0xf5c4f9417b8816 0x144456481428a9f 0x155650d81088287 0x157e3bf80c903c9) (w 0x5a22b0c4511735 0xd740e3456380ae 0xf1456441c7804e 0x2bfa1aec55101ae)) (q (w 0x159611e827104d6 0xa920c3c1870ff9 0x19ea2b3c27112c6 0x1fe013808500fe) (w 0x9c0ba804d1aa5 0x206403f8257010b 0xb4416680b90546 0x20f4438890512c6))) (q (q (w 0x25143b682711192 0x159c32c895b0ca2 0x95c026816a80ff 0x20644298d531aca) (w 0x44416880b90546 0x159c4a2895b0d22 0x2414328865909d2 0x21c441e88c9049a)) (q (w 0x446013896311b6 0x14922c6c17d0fe9 0x15ee2bd856d074e 0x369a2cdcb411649) (w 0x229a2e8c1a50356 0x1a4427445e9932e 0x18760138ade8c2f 0x2a040c2841b117d))))))) (q (q (q (q (q (q (w 0x18f61df8bae8c5f 0x2efa321c4e30549 0x5e45df464984a2 0x1a44144823303e2) (w 0x19943d686e70c86 0x2214464883d09d2 0x9c34f84e31026 0x4fc09380b502f3)) (q (w 0x2c4fd4643826e 0xe74202842a8cab 0x19ae321850e880b 0x258c549468d819e) (w 0xfec0eb86848d47 0x9c07a8ac705a6 0x5e65f2817887f7 0x1952356c9cb12e5))) (q (q (w 0x272004c0090532 0x198446e46558c4a 0xf142cb85a70c96 0x11a427a85110c06) (w 0x1964194876f0cd6 0x190c46a8dc30fce 0x350c0378885051e 0x28242a886008c97)) (q (w 0x272c46a8469026a 0xaa441846b98c86 0xf1432189cb11aa 0x80c41842a980d6) (w 0x190c15485108d83 0xc9c1e286c08553 0x33c14788850a22 0x1ae432189cb11aa)))) (q (q (q (w 0x2a0423a841e8d83 0x1a44380816b0706 0xd7427481cb0622 0x1b04438853704c6) (w 0x11dc4e588d50d72 0x5aa1aec2a90c86 0x1a443b78a09100a 0x15442748659026a)) (q (w 0x1ae46a188d48d73 0x24c15485371502 0x2a0405246b986ba 0x3d41ae80930552) (w 0x11e445986b910e2 0x190c4e5883a8553 0xaa451a435d8552 0x2b8404e88be8d73))) (q (q (w 0x1bf42eb46c18c4a 0x1b0e013865912b6 0x2d400286c102f1 0xd7423b86b908ea) (w 0x1ae432588708d73 0xaa6335835d0552 0x275a1aec62f0b19 0xf144e7458d819e)) (q (w 0x13a439188b30a22 0x11e411d806f12e6 0x18be32182a90cd6 0x21c407a89910955) (w 0x22cc234862f0012 0x13a439d866b08f2 0x2634686430552 0x13d2317c55111a9))))) (q (q (q (q (w 0x1a1452a464b95de 0x4c404185f90cd7 0x37426484cb121e 0xf7432c8665014a) (w 0x2294464883d1322 0x19aa35cc02701ce 0x243c09880830be6 0x37432584c90996)) (q (w 0xf7432c8665014a 0x20f405a89910d72 0xaa445286431192 0x22cc0738009110a) (w 0x132601387f502fa 0x2d40bc8195029d 0x282335c0090c86 0x19ac26440a1814e))) (q (q (w 0xe2c4e18798814f 0x1014343818f084a 0x199405281310106 0x132601384e90e46) (w 0x232441e80b5030a 0xaa405388bf114a 0x22cc07a8009110a 0x19ac32a88708cd7)) (q (w 0x29e00280a7117e 0x3944ff46558c4e 0x5e2072c8710fea 0x195407280fd01aa) (w 0x244428643016a 0x29e05384790d1a 0x2802072c1950371 0x9c3d040fd804e)))) (q (q (q (w 0x190e01386808373 0x1a12000c0270001 0x9c3434655804e 0x1a060138ada8cd7) (w 0x1d0a2ddc0270b75 0x9c3854685804e 0x1a36013897c8d0f 0x1ad235cc0270e19)) (q (w 0x9c33d46b5804e 0x19fe013867e8cf7 0x2d42360c027134d 0x9c49c46df804e) (w 0x1bce0138aec8de3 0x7322c0c0270b01 0x9c41a41cd804e 0x1bee0138cbc8def))) (q (q (w 0xfb237ec0271621 0x9c68d43ed804e 0x1c360138d268e17 0x354a38ac0271ac9) (w 0x9c6a6471b804e 0x1c7e0138d828e3b 0x343a34ec0270d39 0x9c267472f804e)) (q (w 0x183e013860e899f 0x57a339c0270ce5 0x9c141415f804e 0x1e601380788507) (w 0x63a1b1c02706c5 0x9c113418f804e 0x2260138088844f 0x25ba3a1c02713cd)))))) (q (q (q (q (q (w 0x9c4b84745804e 0x104601384108eaf 0x170a24ac0270929 0x9c5c045c3804e) (w 0x51e01381468eb3 0xeaa038c02700e1 0x9c14543ab804e 0x1d2601387488517)) (q (w 0x364a236c02708d9 0x9c1dc476d804e 0x9e013826c8773 0x1bc48287e114b9) (w 0x254398426d90e2 0x1e766758a2e8ee3 0xf6424c827f0a21 0x24a454686ec8f43))) (q (q (w 0x32c3d08c188f5f 0x1e8609686e68197 0x1ed6376825f0efd 0x16e04a805b04c1) (w 0x2561b2827d1af1 0x16e1ec805b0a21 0x21c443483b10f89 0x220c4b688d68f93)) (q (w 0xa323e5c8d910de 0x20dc38047e1920e 0x13a434880430faa 0x108433381910706) (w 0x49c06583d9011a 0x1f844bf80550276 0xf2a046c05b00de 0x311406b87190b56)))) (q (q (q (w 0x21c467088610cd6 0x3b440e8a5710de 0x64609a876b01ea 0x1564bf80550d8d) (w 0x19ac2bc8e070e01 0x221441089e103a6 0x15401443d992aa 0x1a440b580130322)) (q (w 0x1141ff84e90cca 0x23402d806f024e 0x32c4bf81410fc2 0x64613f897e80ab) (w 0xf6413fc29105a5 0x248c441808103a6 0x1e6c52e86e504aa 0xccc01342558ca2))) (q (q (w 0x2314441881104d2 0x3ac07883d91072 0x1e6c0c8849904aa 0x1a7c52e86510d26) (w 0x1f8404680550312 0x1bc065804507fe 0x50409d812700b6 0x350c6f5402792fe)) (q (w 0x2b2401381b3004e 0x23440af88d8808b 0x12f43424055908a 0x1e6448089c30982) (w 0x1b6c3a586590e42 0x2360c288c280b7 0x319a065c4e70a8d 0xefc5ed41398272))))) (q (q (q (q (w 0x22dc217809f0dde 0x6464e1818e813f 0x6ce1d283e90e05 0x20c38e86fb0e5d) (w 0x1a3430b816d02d2 0xf840c283850d72 0x234427c83c31186 0x5a6237846b108a)) (q (w 0x2941ce807d0c39 0x12ec42288d107c2 0x956454846f08d6 0x12ec134c4050149) (w 0xc021c2c17d1152 0xe14461824704aa 0x95625d87f902fa 0x230c0c284050a41))) (q (q (w 0x22a412a84f902d2 0x72c38041698976 0x21e41fb87e484ab 0x1f1c13e85368603) (w 0x1f6c13e88dc870b 0x300c101838513aa 0xc3c152439d8612 0x7941ce8533070a)) (q (w 0x297448f800705ee 0x1f6a1cec08f05ba 0x9f40f283850cda 0xf141ce89cf05ea) (w 0x97410d85d90b3a 0x814047806b03c2 0x13a439186db0df2 0x119210dc2dd012e)))) (q (q (q (w 0x1c0a582f714ca 0x30245fb82bd0c42 0x25c047821b06d6 0x189c4838b5b0c4a) (w 0x654299414b83c2 0x143c26a812702ae 0x70c15a8067000a 0x52c29482db053a)) (q (w 0x297448f8b5b0006 0x940f0862706aa 0x96002808f012e 0x49c3f484ad0a21) (w 0x247c052816b01ce 0x794274872314ba 0xe2c207414b88ae 0x21e45df88068437))) (q (q (w 0x2fdc28883c50436 0x247c391814b0dda 0x52e1028a5d09d2 0xd9418a82dd13c5) (w 0x189c0a580248437 0x2604035808f012e 0x960f0826303c2 0x23e1c58b0b0e5d)) (q (w 0x1ffa0a5c127029d 0xa1c157429d8792 0xcac176861301a6 0x1af433f86b50d5e) (w 0x15944dc40d383b2 0x16f20ecc3310656 0x15a42428c450c6a 0xbb4309853b0c9e)))))))) (q (q (q (q (q (q (q (w 0x19ec0e687730d1a 0x1e943f38979017a 0xa1e32c876f0db6 0xcac157c71b0d05) (w 0xbd641e88c9110a 0xc56189804d0629 0x19921aac35d0d3d 0x20fa1aec7ad0592)) (q (w 0x19ec341436b8092 0x352c1eb8044870b 0x18c1a88156873b 0xd4606f84b882af) (w 0x10fa145c28b1371 0x51a1dfc6b50e52 0x298427441478682 0x2bdc43843c38716))) (q (q (w 0xf861a789b087b3 0x109420583e50f31 0xd921fbc4e90e46 0xa5417584058546) (w 0x119633f8698887f 0xcac19681eb16fd 0xaea235c0c3125a 0x1f3215dc1010066)) (q (w 0xba63ec82e909ae 0x12b623c81371449 0x204a26bc67f0e21 0x32222c817088a) (w 0x2ca0abc0d502ae 0x1e8c0b8811500ca 0x2ab43aa89290066 0x1c1cc89ec822b)))) (q (q (q (w 0x2cc03280630212 0xaec08e812301b2 0x24a40808033022a 0x5c455687550f46) (w 0x1960c2887c80c7 0x5c40f280cb1251 0x1d54064877e8167 0x157a059c0b30066)) (q (w 0x1ba065c1710196 0x188c1818c290486 0x118c09182bb0c4e 0x5c4080811d01b2) (w 0x24a43d187550166 0x142a059c0630196 0x1d5405984e1021a 0x2cc25780630196))) (q (q (w 0x2ce19489b680c7 0x40623c81370a19 0x18c080882505fd 0x11e459041018f46) (w 0xf4054410d8f46 0x1641ea80d90212 0x43417f806100a6 0x1e8c3aa806302e2)) (q (w 0x14e06581011252 0x200a030c4750839 0x29c398406382ee 0x24441ad89a48153) (w 0x406049806e8197 0xde2086c6890d71 0x456171899b0c9a 0x90e32187170799))))) (q (q (q (q (w 0x63c25483a50829 0x160215dc5190e1a 0x384c16943038106 0x297405286e500d6) (w 0x181432d88d886b7 0x34345a443a58c06 0x1a24387871f0686 0x15a42fe43cd836a)) (q (w 0x1db41e68285125a 0x20e41d2853b03e6 0x282436d8797118a 0x134c52e86e5026a) (w 0x8e419484c3099a 0x178c2f788d4874b 0xf36211853b0aea 0x1b9449685f50add))) (q (q (w 0x18b4328879b14ba 0x10d40e98b7e87ab 0x71c1ea81eb0756 0x1e641e6862d0c12) (w 0x13341528239074a 0x1b6c3cb88c51072 0x5400b8700874b 0xdbe1b783ca879b)) (q (w 0xf56026804f01ad 0x1056076849f0d81 0xa9210cc21900dd 0xcc44cd441d85ba) (w 0x11e642e806e886b 0x5aa270c2110cf5 0x209c0d9450d87aa 0x9a431c842b113e)))) (q (q (q (w 0x19940528047002e 0x12a4274873b094e 0x13a41ee873b113a 0x5ac02783c2802f) (w 0x10a44c682b700fa 0x247c39b87211386 0x196431c842b01e6 0xe2c1ee8a5d0ca2)) (q (w 0x10a6611806e8367 0x28441afc35906bd 0x21fc41081b28953 0x1486443887910f6) (w 0x1b7a294c0f512e9 0x2fbc216838b1386 0x19d429bce0f0a67 0x13a439d87230ba2))) (q (q (w 0x6ca2afc6510f36 0x17442af85371192 0x1e6c274873b0e46 0x136436e45378ca2) (w 0x1f4426444d98f8a 0x174426c80f50d52 0x194409787230f36 0x12a226cc94709d2)) (q (w 0x21f4434855f81ea 0x1b9409a86eb1172 0x148410245d994ba 0x8840a087408a43) (w 0x6cc43245e38ea6 0x3d443580f5103a 0x3744e182b68c27 0x23345f7838b0106)))))) (q (q (q (q (q (w 0x1d2c70788a71082 0x130c27487230db6 0x29433280470982 0x1e6c2e881b28c2f) (w 0x6445f7461d8ca2 0x2334216849f082a 0x383c30b88a71082 0x13a439186db0e96)) (q (w 0x180c3ba41918986 0x184e3098016893f 0x15b433d85590d19 0xf245ed85510106) (w 0x10b429989c31616 0x17445f7838b159e 0x185e21b842a8793 0x141a310c67b0ec1))) (q (q (w 0x4d437586db0df2 0x95a316c2710a0f 0x229a327c1a7034a 0x63a33fcbef11ee) (w 0x1e4440c4415882a 0x1a7e19889788d33 0x61a354c84f1199 0xa3c235418785e2)) (q (w 0x1af612f85268d6b 0x21cc46f83311309 0x1b1e12f87c68d83 0x229c432896d1151) (w 0x267444446dd90f2 0x13ba36fc8870572 0x13be395873508ae 0x1bc046869f0ec5)))) (q (q (q (w 0xae429f887c8d3f 0x195436a46eb910e 0x1bee04b87708ddb 0x14f621285190a79) (w 0xbac34484cf0e89 0xa2417984cf8a7a 0x28c4247850e8e23 0x1c6650187ab0212)) (q (w 0x209c454871d0d31 0x1a660438081113e 0x1b12394c71b00e1 0x63a10ac2150caa) (w 0x20c3a585810a7a 0x29413486db0cca 0x1f4041828284d3 0x1b16052827704f6))) (q (q (w 0x1b3a219c4330739 0x13b42888143170a 0x50e01383d70a8e 0x62435580f51349) (w 0x1cae01983ba8d9f 0x1cde0b88d6f0f5d 0x27da3b8c25f0fc9 0x221c43e8885085a)) (q (w 0x19fc46d47e190f2 0x234435a467f91ee 0x2a6a35ac875108a 0x1bf23f5c5590ab6) (w 0x168237ec515047a 0x1b3e02980650d9e 0x2a7435c84cd0e89 0x82418947458a7a))))) (q (q (q (q (w 0xcbc1ae85708fe3 0xd7636d86f9025a 0x1d6a3ffc0f102d9 0x20f23adc665024e) (w 0xc0c332480984e2 0x3ac3354303814a 0x1ba407c30301e2 0x20960358bd709e2)) (q (w 0x5ac327871d1031 0x5b434c8664905b 0x13a434886db0df2 0x58c25985488d33) (w 0x26dc43a416388a6 0x2e40af44b38186 0x267c435881d0542 0x7c4096835d06d2))) (q (q (w 0x1a444c582a512ca 0x20ce52e869309d2 0x5c4072885903c9 0x5d45098978906b) (w 0x1dc217817a906f 0x246431387c718ee 0x21f443080cd0e9e 0x1e820bdc879110e)) (q (w 0x49c373442f865e 0x197424783290a1e 0xf140bd8b471462 0x187c510859d0406) (w 0x14820bdc9070b7e 0x123e43e88610c4e 0x2a740ec81d5050d 0x2034133820d0bae)))) (q (q (q (w 0xfdc3278811102a 0x5d4043812d0262 0x1b3436d87970e96 0x2f8c41b41d994ba) (w 0x7645f342879146 0x6ca0ecc28702ea 0x205440682878986 0x231414347a1825a)) (q (w 0xfac0c7428791ae 0x20540d987570aa2 0x174436d874b119a 0x98a41bc6510f36) (w 0x19ac14388370e9e 0x3cc076806b00fa 0x17443d0866502d6 0x19443cd84e90d22))) (q (q (w 0x86a143c627040a 0x373c066874f01fe 0xa1c4538a1317c6 0x13a434886db0df2) (w 0x4d43b58a5d0d26 0x15ca10dc627040a 0x202c1c58bbf14e6 0x81410d89b5113a)) (q (w 0x176c0ec806f0c4e 0x19443cd84e90d22 0x20620ecc17b091e 0x19ec46688d70b9e) (w 0x13dc001801b019a 0x4bc28883c507be 0x22d40ba81270262 0x274c07c84e90e46))))))) (q (q (q (w 0x1e244dc421b8ca2 0x86c451820d0aa2 0x29e4234865113a6 0xddc1f084b48437) (w 0xa1e65486271572 0x173c2eb81d51059 0x86c45e88b91a16 0x29e4234828700de)) (q (w 0x1b34274869103b2 0x280c0bd848f14ba 0xbbc188815e83b3 0xca42d381651372) (w 0xa24301865b0cae 0x11a430085fb0526 0x20744378a5714f2 0x764434886b10e6))) (w 0x5ec32889d3091e 0xc64284417b9406 0xecc17b110e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(4,131953945895024),(5,1080966727188471920),(6,98967590600851),(7,657604719695413264),(11,8265069134929467801622),(15,1139477232084254752),(17,963884132261617799),(18,1058469619772547207),(19,1695883),(20,14362787926),(22,14161666199),(23,139100234809512),(26,9298276029016866521177),(27,6752269527285920596103),(28,70125667467950870095929479),(31,1121512319182250137),(32,1085459878837821574),(33,1288055334098911249),(34,129206509453446),(41,1761313),(42,41875428258099370294367663538965790738),(43,1292566082363932698),(45,2515266408180325428079427529736220),(46,1013428677844295887),(47,128654538801323),(48,954876934013198478),(49,102265050841121),(50,123157785034785),(55,1425454),(56,117578587760863920963895313),(57,1504246261308596231),(60,123623216840922668328001550),(63,9150666037732418379808),(66,963141228878316783730038145047),(68,193132550029904561722414415878),(69,1116995523670302840),(70,138553498501153),(71,846777283922623517333624414223),(74,96723215973965198516518944),(77,544997683224977441),(78,1117024661265236065),(79,9298122851646102429713),(80,68007981018575742337949837),(81,14564114486),(82,2147663886),(83,16107331696),(84,131950657454192),(85,136355548954671),(86,8855446074959027961910),(87,67707520446595162950434951),(88,136349643374625),(89,851249057170858091),(97,1441218405239021600),(98,123709487775768),(99,9298244509318241542319),(100,123709487816849),(101,265742616799428630),(102,100614307520609),(105,312047499297970129331802322202770304161591971738107910),(107,58830449360938),(109,14315231909132372639788),(110,47834259308566),(114,123708950945945),(116,1657439569421631592),(119,11437373171306787553299),(124,24830951459),(126,264949393471234821048244518918),(128,113809185431598),(129,100067639189658),(130,940906972121243738287561424925),(131,931007081019835672894481694776),(132,14228750536),(133,1657386792527863881),(134,247613398103517349159771635746),(136,9150666024533581226016),(137,563013732679901244),(138,8855274855150999830553),(139,563012083009683516),(140,100067303571624),(153,851283145655648413),(154,416),(156,7181500454),(161,9335110970919020519610),(163,37782621648639761320222746),(164,136351656902713),(165,15100805147),(167,15100805274),(169,1693472765024043112),(170,1139547611097399503),(171,626452067739111748440538898577),(175,17780452833154253255857309269333590034),(177,139103926231200),(178,6510051384),(179,1396182408629755942),(180,76171514091664722522464278),(181,157232310468622),(182,157232310435854),(183,157231907782670),(185,1288077326143430681),(186,43433863675930),(188,1080966175620202514),(189,626472622171558089214503862304),(191,1085491219147350155),(193,33853944816841031007141922),(195,1441218405171699737),(196,12214255649),(197,9298276038364058034348),(198,436897547668365329),(199,15052993577442018517068),(200,5030631860632213280348506895867936),(209,113811198918801),(214,91819019944070),(215,94018043199622),(216,7637758287067730985106),(217,30226724555080630286958624),(218,14905419600110310195234),(219,92918531571846),(220,14942407690241203429452),(221,99515601338502),(222,102816552444077),(224,932345739924676705),(226,4464621025927757226016),(227,279804675603069035505523261474),(228,136355885244595),(230,30225064163442769520640010),(236,5132063720829809776290634517659680),(238,68727060914218),(239,1008920128266493985),(241,15201202598604196995097),(242,10201727009),(243,100066833784966),(246,196819158507561),(247,891425031574052343069222174790),(251,157240564908046),(252,1117024664687558761),(256,116010692018355),(258,14362820694),(261,355816809846661131),(265,247605539200129040543652315146),(266,262457192598933338477446643718),(267,10994736881380184383498),(268,102815948431406),(270,1085481322938507406),(271,1085496717980688557),(275,15053052125886106181711),(276,123709286916303),(277,1504317179809054734),(278,132506252378321),(279,1053944578930204810),(283,1693419988130267169),(285,1058448728716075162),(287,9335174030109963845837),(288,139104395567159),(289,32039338462675541940060166),(291,136904298930380),(292,1135037413930401981),(293,138554573168781),(298,11208056902),(303,15100747921),(308,2535548817783977093988777621454870),(310,8855256906177794474006),(313,9298240006262598221958),(319,1396146123604934675),(321,16616546745664767841152858178443100166),(325,307041472198117595662201962530),(326,129207784562827),(330,11289668611578937106450),(331,128653330300961),(333,100067639189650),(334,13355924648407215857675),(338,4026990624),(339,67964407780036381137769967234001944608),(340,131955288072304),(343,247604632505755320172889169930),(344,102816753819802),(345,76471421108183663748784263),(347,247614305056154502556540813318),(348,1116994974383554617),(349,67797768039999964398932169738355474454),(350,16980058293),(352,136904298438801),(362,136349911810081),(363,842273747042099354),(371,108207716130400749442613306),(372,614064203979824693178206986256),(377,614054529363309102598229131288),(378,4868238852423188762918383685656586),(380,13623975978),(381,131956428505135),(382,123709622419609),(383,1008886590141939745),(384,86445796998757453740326959),(385,15089792469102850474006),(386,16980082805),(387,916183835901998708969251291186),(394,1414163272303001611),(409,1414162722144362522),(410,14020088509751536082989),(411,1288077325875019802),(417,2515266397298923014271456770277404),(424,972895731106496535),(425,123709554925713),(426,16107044897),(429,788160174715306006),(430,32439284269085),(431,94904587999884418795102254),(433,297135835857889432578000748568),(434,175925887434784),(435,8670987630975894544551),(436,172627285393437),(437,262473513392659557448776220687),(438,132506990575761),(439,1486230763019509770),(441,819741454247182390),(444,131953878057007),(446,1121528812595175628),(447,1139547610761756872),(448,136903762043084),(450,247603725516224686323537100806),(452,53882311598165),(454,563003285104230429),(456,9335174029561348849864),(457,12027664488512367419398),(458,968390482010366106),(462,15772287183),(463,11141234801),(464,1139547611097399374),(466,579392512302747952907630862368),(469,20106683054462959648310726339823157280),(470,1139543212648243404),(471,1139540460647653546),(472,12987016787981905428497),(473,129207180583116),(474,132505044328590),(475,11806974655894640771104),(476,7707625170971151930717703263191068),(477,7859263322892843270280),(478,1277985),(479,277328795487568756363026300944),(480,64684246671374755394920582),(481,47834058014734),(483,33853944816850376855978018),(484,487342842400009478528807588689463179018272),(485,1486230763086635018),(486,7180771335),(488,123709554925721),(489,132506252411092),(490,58830448975883),(492,1080966177365033011),(493,132505379938511),(494,48384350740502),(496,1139543210299138205),(501,1630361895557537869),(502,511805451490984386646572047264783700131874),(504,503677388511116231226955227608861504798754),(506,123707273224246),(507,436892599731879950),(508,51989713904173907562283144),(509,6287836681397376554078439800455178),(510,9150670557824788324519),(512,1139547060267384985),(514,1441182670641324064),(516,1504246261309063238),(517,1504246261309063182),(518,826978101976098343806891646990),(519,1504245711217672206),(520,4237642504136567911247601883830629527078772770),(522,55497297305167872291720338552861769751),(523,94912114091322507130232879),(524,1013423726149181585),(525,123705595469969),(526,12415631392),(531,98967590625448),(532,1058470170803527726),(533,53332220182560),(535,3959767069),(536,68727597793372),(537,139104396075215),(538,562982392705581081),(541,1139543211104665800),(543,792374110107909430037184716818),(544,1053957225595887754),(546,1135043461646614556),(547,1013429227600077003),(548,74962440734132354044657816),(549,1013395688333910044),(553,139104395993248),(554,626470204061668936626499461265),(555,132506251927705),(556,1135009372893020214),(557,11745288327),(558,9335174030111238922385),(560,1121498023584948377),(561,132505379938449),(562,212942008510136900825406062598),(563,842273747042107549),(565,3568541202006726980068712615176941253043683344),(566,47521665562563928693284526450299518982),(568,1522263958689046546),(570,116562259992721),(572,11806758473766678151200),(577,1693419987324829752),(580,1116992771535577142),(581,9335174030111171772494),(585,1085481323139833991),(586,53171148218447224378777976373453725702),(587,63775634284586),(589,139104932561077),(591,16442474578),(592,1085491219483164841),(593,59485386977856219074107838393642958882),(594,1540279456911474758),(595,1540279456911474710),(596,777520040333399082426136117270),(597,1540278906820018198),(598,1058464123824873619),(600,1414162722278686746),(601,792357794184438938088222720032),(602,8633913996644156039340),(603,136904298848416),(610,76170222544830296958304288),(612,2028481147029839834080958077911058),(615,479138343840596640478122039811007288967193),(618,115461204443282),(619,1472695771055865862),(620,510086307623468329112152006688),(621,1139539913442271385),(622,1117005966950203407),(623,1085491219684548812),(624,117571983826490480880926726),(625,1080966175620202557),(628,428),(629,123707608793245),(630,123709555376335),(631,132504976212001),(632,9150670557824788324494),(633,100065222729782),(634,7785300018),(635,1504245711217672239),(637,136905372737696),(638,4464634540573118095392),(639,132506252378316),(640,626446022704158281875865084041),(642,819754099772031030),(643,37782843023093190155943968),(644,96723400707168341942788128),(646,10552019549200209526795),(656,614085967227581342915766992928),(658,1693419988130267224),(659,123705259122711),(660,1396163717200535590),(661,10551929466763308433433),(662,1288158699936997408),(663,1666416532912021554),(665,58492969225598849587237278143412977696),(666,114852565094405883485233181),(667,58491062446396930620597499196359696416),(668,9298240006267967348906),(669,1693419988130267192),(670,12987070831176561827872),(671,4464621025927824343072),(672,199018785882147),(674,128652525052010),(677,9298240006267967496327),(678,12986944727638216384544),(679,129207046365326),(681,76473708756678421285077164),(682,118211191849160),(687,777520040333399097819567415342),(688,1085485721588998279),(689,2213875024315052933142),(690,4575283464424284086306),(691,9150666024530091565088),(696,175925820325917),(701,13873563898624420364361),(703,1657386792527921232),(704,1842004685469474822),(705,13282196226605859799080),(709,131957033337000),(710,12550824083),(717,9335169510566679634091),(720,14362001441),(729,1288077325875019790),(732,277331515939561726010775109666),(733,61147003124512628533333988753919311944),(734,13429788193594314162220),(737,20771641892937597656682705807592407072),(739,1288072927291588630),(740,14363033802),(743,481930244065239087),(744,196818420490275),(745,8855504637148823773366),(746,9298240006267967332527),(748,67706708906928066477613102),(750,1058470171139063982),(753,9150427329907322306680),(754,1711436585663037500),(756,74961001311562375147143200),(775,309521583996802982460778831906),(776,13577366650333038239821),(777,67707446776686066520481824),(778,112443752373287389384572978),(779,508960090112991264),(780,544999332492271641),(782,3689785712290116001824),(783,76473708761182573218447534),(784,1625818158386462726),(790,37783101304554360110768160),(791,131957099724899),(792,1139523969047036075),(794,1711436585662906428),(795,1693419986251063352),(796,53332488683552),(797,30790016974870),(798,43985767284783),(801,1787947744971800582),(804,10551803348381287579677),(805,10335715378),(806,2250768520160596983833),(807,166029410197518),(808,420),(809,7870515857365382719099762496520224),(810,1823976541990764550),(812,424),(817,1135039055613591608),(818,2147696662),(819,1085491219147604110),(820,28723617905),(821,1841990940500246534),(822,1441220604195176480),(823,117659958435863),(824,76473192009125538680750227),(825,263428181326936634102202956220395304184451595774312454),(826,508960090113040416),(827,132506990534801),(828,4612231007314788188192),(829,1751918947952836614),(830,963884133267914886),(831,871584749913088770774127009824),(832,123623216985037856403734538),(833,14315123789751604543522),(834,37480390175749196260900892),(835,1824012830304206920),(836,15089887040847405711394),(837,15101263905),(838,1747451636638908488),(839,61057616682885269330567226),(840,3514655),(841,3547451),(842,118211325395022),(843,837768498281513018),(844,76169927239248000000983062),(845,467997858884264306003884032134),(846,17530678889124769464139782),(847,76170960720850112078946330),(848,4612194978516896579613),(849,9298276037810811961432),(850,1666400589724794930),(851,1053944579131539495),(852,206724829847640),(853,1117015865104793657),(854,8855495585962928758799),(855,14499591230488700059682),(856,563013732679901243),(857,14794739135668052885538),(858,435612942355255766498880369845958852476944),(859,1441184319908610073),(860,1837523629186318408),(861,1504317179809054790),(862,123704789360663),(863,3186987),(864,94909975115754311028006938),(865,264949393729511758277204262930),(866,279804674938837614119545470998),(867,1013412181007876112),(868,265743168031686678),(869,30239724224526),(870,3547439),(871,9150593969143264575521),(872,3186995),(875,3350835),(876,12064621012759039246370),(877,413),(878,792357796619792001923417751584),(879,9298276008123997814842),(880,32439284351002),(881,11141234734),(882,3547447),(883,32989308600346),(884,3383611),(885,614085966194455548264196816928),(886,1382623778508455942),(887,1134986279256711183),(888,30226687684108831536250908),(889,309519165997517732022256468002),(890,13208310157373579124783),(891,36573880237942165171699746),(893,8855369496720516964464),(894,309518863766161921303412047944),(895,3547457),(896,7181221926),(897,2028471242300489109506482273075206),(898,9150517408498885935224),(899,3285329),(900,3285353),(901,14942425704640249831496),(902,15053106169082507141192),(903,3318099),(904,2157939308590392963786150591448464544592056082260860092448),(906,1823983689890152463),(908,1139547061341741210),(909,1751930493898776586),(910,1751932692922064902),(911,15052993577442286829597),(912,3481935),(913,3514703),(914,945799907514777614),(915,8301872591221212192826),(916,963203790937091817228587900938),(917,64383085141138172070207623),(918,111834936401174399147425842),(919,23878424912839258813906959),(920,1080944184179867760),(921,1012672735236750122825946513440),(922,123159127375905),(923,16175079457),(924,113648177709822770445975648),(925,3514711),(926,1053965465087115302),(927,33067857343278268256500813882572209388418291269666),(928,9150427329908933083256),(929,34155844189823364875321378),(930,1010265462141227400649450840096),(932,309521583517174119695584067601),(934,6936818045462168944774),(935,824254950284402785),(936,3514721),(937,1116972981198831736),(938,15033630753),(939,1010265461218782103424949551133),(940,143617366974359995321851920390),(941,48384350355478),(942,936862535436583047),(943,8892267506062165663886),(945,128657893703713),(948,1117005969499996217),(949,3416427),(950,309515236545922659105659748386),(951,3481963),(952,1013412180471005208),(954,7785431122),(957,1062978719843836079),(959,10470228001),(960,3481969),(961,86447494099214436525146126),(962,66528037503032),(963,1612342547366469679),(965,9298240005718076661856),(968,1441220608355901472),(970,1058464123825021063),(972,53332488618016),(973,3449191),(974,1053944579131539591),(975,1657386792527667271),(977,15033663521),(979,68727597662268),(980,76171477306278364961136840),(981,139104396075209),(982,32989308665882),(983,16174415905),(984,128655343509562),(985,175925887426585),(986,15100772385),(987,720662261975318555),(988,563016481660305512),(992,1116994972370288697),(993,14020966716625668972576),(996,871582331471045670604538036256),(997,792357796619918102712984354848),(998,66527433523256),(1001,8892344039765488893968),(1008,614090803299794682906321305632),(1011,481918149437308975),(1013,1657386792058101839),(1014,138548935098401),(1016,11585037196439035723821),(1022,1441184320109936669),(1023,1288059732145324039),(1026,13652220976440625553435),(1028,16106512419),(1031,123615579906902096089448458),(1036,1747451634491187234),(1037,8855256872090719346730),(1039,819735405792378934),(1041,837749804301860922),(1042,74962293209723757980475407),(1044,134704537428114),(1045,1540347076943732806),(1046,6125995832230598145928760576294918),(1048,7181254698),(1049,623996740063656301879213121568),(1050,123708950945825),(1057,117661704511693),(1061,896344759624742151614636867626),(1064,103916399616155),(1065,1819509228529115170),(1066,139100436193426),(1067,102816485294234),(1068,123708950970513),(1069,1139513522277163178),(1071,139100771664029),(1100,129205166784558),(1114,43433863675926),(1129,13356136332435391340642),(1136,1085481323139809415),(1137,563003285641101341),(1138,43432856961041),(1139,12322934001327489499206),(1141,24025825315),(1143,113813011112078),(1144,968387733096882311),(1145,1117015860474355808),(1147,12987052816778924843040),(1151,157235464585233),(1153,1693419988130340952),(1154,1080963973643624487),(1155,227),(1156,871584748658467005220858331168),(1157,113648177709801875295387704),(1158,136354475212833),(1159,3481959),(1160,32989308706842),(1161,66528239034456),(1162,14430150810),(1164,96218408689799),(1166,16980476085),(1167,3547423),(1171,114363101986887),(1172,15033565217),(1173,1013423728900579470),(1174,1396182408629731366),(1176,1425521),(1177,265743167159246874),(1181,1139543212648317130),(1182,1139513522008596634),(1184,139100771729565),(1186,3449143),(1187,7600878292671192629274),(1188,113811198910599),(1189,1540278906820091959),(1190,53332488609809),(1191,1008909680959914017),(1192,1134987379708313724),(1193,1008886590141939808),(1194,481917599413035034),(1196,13893214362),(1197,3481903),(1199,139104396075196),(1200,1135043459364593742),(1201,1117024661197946937),(1202,1116992773615460380),(1203,130872677099352133174820886),(1205,74962256262181963698995232),(1206,11806479223651947700256),(1209,1080977167783157775),(1211,9150593984536427307062),(1212,481918149437284378),(1217,132506251927697),(1220,1261643),(1221,138550948626493),(1224,1080977167783485511),(1225,12618500788002036047954),(1226,139104395854029),(1227,544988887064903712),(1228,1693422187489067064),(1229,32989040082969),(1230,68727597629496),(1231,1288061931168702486),(1232,32040223802814887316750346),(1233,13318999609771288756258),(1236,6368939089060312379133258704994344),(1238,1135035759427665981),(1239,1612355194635993126),(1241,15906554061),(1242,128657893646432),(1243,563016481458970684),(1244,7248633898),(1246,1053955569750753322),(1247,9298276038364057927848),(1248,1711436585663037499),(1250,16175014089),(1253,15772278938),(1254,1053944572084174886),(1256,1121528813467599055),(1257,3449203),(1258,68723436568618),(1259,14094393491),(1260,968389381894357081),(1261,1117021357562339383),(1262,1612355194636296230),(1264,108207494769505400435195951),(1266,1288059731944095769),(1268,72543814246066556087255072),(1269,968387732895285383),(1272,1135037413930401964),(1274,13208413754460539117647),(1275,544988887400448032),(1276,1085496717980590253),(1277,8633918497494601515146),(1281,139104865886413),(1282,28455182449),(1283,14429937811),(1284,3416435),(1285,1666400589724663858),(1286,1288072925882269703),(1288,1396148323836420118),(1291,9150639005139001606187),(1292,1085485721589465289),(1294,132506252411087),(1295,139102583742621),(1296,1139543212648317098),(1298,129206710821018),(1299,139104932765884),(1302,16979501117),(1303,1053944579131539622),(1304,139104597450987),(1305,1053955576193826954),(1307,16710811702),(1308,16107307055),(1311,118211057508499),(1313,14020088508102268911676),(1315,131953609588783),(1316,2373289537630070031098943830769682),(1318,702645112874147868),(1320,14315123792501121867810),(1323,128655075074102),(1325,9298001285247925452954),(1326,432),(1327,15053083657681976754216),(1329,14905446625006609326090),(1331,16980475965),(1333,563012083009732650),(1335,819734300642893839),(1336,1288077324331466777),(1337,319503),(1340,128656954998988),(1341,1630433370859987042),(1342,1441220603993653277),(1344,131951059927073),(1345,916185040805901156987932467227),(1347,13356005721448725102666),(1349,16174940265),(1355,12322934001327489499150),(1356,108816532174566936275124262),(1357,13577312604388730871887),(1358,12987052816778052313120),(1364,114363102478471),(1368,963884683359764680),(1370,13208954238649337233506),(1371,130307229155533),(1372,1053959974777635020),(1374,1612355194636222534),(1379,1396163716999209010),(1380,1654931),(1384,1288072926284955665),(1385,139104396075189),(1386,14564368538),(1387,1139544862251368652),(1390,15089999657227509891106),(1393,123708816728209),(1400,679963),(1402,76473450479738993235148974),(1406,129206509420686),(1407,307042983687456028022492430370),(1410,139102516641946),(1412,96218677207186),(1413,188022327394323),(1417,9335174029561348923596),(1418,1720347),(1419,1654811),(1420,614427),(1426,139104865845460),(1432,139104865845465),(1436,1139543212782403790),(1440,130305953980587),(1442,1378133375638200343),(1445,132506923581645),(1446,7600878309719059595398),(1447,1630361895557636173),(1449,842273197286178962),(1452,139104865648749),(1453,15772336333),(1454,13429788193594314154028),(1455,139104932552885),(1456,846779546498138282),(1459,16711844042),(1460,15906521293),(1464,9298240006267967553743),(1468,103366643761299),(1470,8670987639222433071242),(1471,277328793864084120747364335632),(1473,112443752373287389384835154),(1474,134705946730703),(1476,14362992845),(1479,1288072926284922897),(1481,1612355193629237289),(1483,9335169523761154588851),(1487,247614002861602096447494873094),(1488,1842034376712814626),(1490,12212194965348715659298),(1491,136355617013933),(1493,842273197621723275),(1497,1396148323836420134),(1498,129207784562858),(1502,29922832695026112912244742),(1503,1288061931168702478),(1504,100617059385513),(1506,113811198886023),(1513,1121528814205796553),(1517,1504250109666910222),(1519,1008906378531954727),(1520,1135030261869445181),(1521,927843788289327131),(1527,12987016787981905813536),(1530,136355146301539),(1531,102265051635847),(1533,842269349062525062),(1535,1135039612953886892),(1539,139104865886381),(1542,9150593952648576835612),(1546,75264229273503114548084790),(1548,12483747926),(1550,1139513522210095274),(1554,15100805209),(1555,123323642009942486371598374),(1558,788223404620783751),(1559,11744403471),(1560,15771869323),(1562,1080994218401956011),(1565,1139547610761617589),(1569,14094393501),(1570,13355929156955920621615),(1571,129206576603278),(1572,1013423729169260689),(1577,8634085150470546735193),(1580,1135044011470176425),(1581,8855364996965891448886),(1583,927841582420713487),(1585,1058469621383159953),(1587,196819762872358),(1589,59485386977856219074107836744107081762),(1594,13557252179),(1595,9150593984536695742522),(1596,886437914542878050476154732583),(1598,1135020364117237831),(1602,14094123083),(1603,138554169589859),(1604,1135043453861634153),(1606,936862535235526801),(1609,14462490573459618586630),(1610,123709018415303),(1613,1116991675178483832),(1615,76171477306278364759810248),(1618,12550594707),(1624,1135039055613829232),(1625,247606446115881703097323814922),(1628,111063292403859),(1631,13557522589),(1635,76473708756678421285118124),(1637,2028374673607142817089751238328326),(1638,102816082641051),(1639,1058463574136578248),(1640,1139513522210095258),(1642,1053941280395296874),(1643,846779546028318867),(1646,927841584031326247),(1648,8633913996085943459883),(1650,1008905284121591904),(1652,8633913992245572386954),(1654,117659959230487),(1657,132506722099345),(1660,1396163716999208998),(1666,1139514620849135674),(1674,96218609991815),(1675,1711436585126035516),(1676,123709421117645),(1685,8634040110076361064586),(1686,129206509330589),(1687,129206576603151),(1689,1058460275534323857),(1690,136905372598441),(1692,129204361502859),(1693,1121528812259319953),(1697,15772278931),(1700,113811735830663),(1701,129206576603271),(1704,96218677100583),(1706,96218408665131),(1710,1693419988130340920),(1711,1396149423549374502),(1712,132506722246863),(1715,139104396075216),(1721,100617059377294),(1724,1116992772810154000),(1727,1135039057962598461),(1739,9334831712004035788945),(1741,9334867740801054752921),(1743,1085481323140030609),(1745,8264983604474263158880),(1747,1612342548507516966),(1753,75263491412736369298186390),(1755,594245071879327059109264850984),(1756,15771754635),(1757,1612347497450496047),(1761,8855491099955487432747),(1763,837755302261776400),(1769,9298239962829606887517),(1771,9298240005716868702286),(1773,9298212957725321977899),(1776,12281905238),(1782,9335169526509195460789),(1790,842273747645841542),(1796,247610677356250354299502420008),(1799,9150666047630171045977),(1801,11745214503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7645188603092d 0x5ec4838a210406 0x1a1c38f854c83b3 0x86e19c81b50d12) (w 0xd0c30482a30bf9 0x2e4c11c84cd0436 0x1ec40618a9d003e 0x21e4443887d0572)) (q (w 0xb14323887f1042 0x1e6c36d874b0df2 0x276a143c65113a6 0x196c19482a50aa2) (w 0x11a430085ff0c06 0xa3c32889d314f2 0x5ec0ec8a03050e 0x17b20ecc43302f7))) (q (q (w 0x15842498ab114f6 0x1bc13787c708a2 0x220c44380cd1a92 0xc6650c8554850f) (w 0x19742d38593078a 0x30c00f832918ee 0x280c14388610572 0x297409a86ff0ed6)) (q (w 0x221c43e88830f62 0x1ba143c1d902f6 0x247464d43df9aaa 0x285c2d38bc1180e) (w 0x235c06b85930406 0xe0c1b781ee891f 0x190c21087610e2e 0x3b4035804b0cf6)))) (q (q (q (w 0x2c5c332816b01e6 0x176c1e28319040a 0x1a4442088cd07fe 0xdbe328879b09d2) (w 0x21cc1f88a670549 0x164c24782090b4e 0x274c3b5836f01ae 0x154432881350f36)) (q (w 0x191c466884111ae 0x33521b7ca030bb6 0xf840c980d9006e 0x12943f9846909aa) (w 0xe0c26181e30b9a 0x107c21d82050bda 0x11442b080910926 0x3524037826f0faa))) (q (q (w 0x1b6c43780cd000a 0x2a0a01bc4e90e76 0x28c52b84b908d2 0x1ac0b680df0c4e) (w 0x24541ed8395083e 0x274c2748691024e 0xa4c23240d98ca2 0xdca0c3c369030e)) (q (w 0x247448a85051a2a 0x2e9c0c38801164a 0x83410885a700de 0x189c52b80d70b26) (w 0x19940b5801300d6 0x1b6c37c849901b2 0x297434984e90d22 0x82441840d98a82))))) (q (q (q (q (w 0x165a0c3c71d0d06 0xcb457f868309c2 0x3cc076818702be 0x7c3ad82ed05de) (w 0x130c47b83e90d52 0x150406c8205132e 0x1e5c3a585db0c8e 0x207a01bc0370db6)) (q (w 0x108c5548ac9019a 0xf1418c8205132e 0xde0138a03006e 0x164c2cb82111779) (w 0x8142d38319078a 0x7ac32e83a501d6 0x7c3648ac70032 0x24b4194832b065a))) (q (q (w 0xdc14780c305ca 0x4d437c89450ed6 0xdbc50186db0ca2 0x660bd81d9050e) (w 0xde0138c0719d1 0xcb41f387770b79 0x25e4622871501ae 0x3b401b806f041a)) (q (w 0x176c3238627040a 0x4d43b5882f117a 0x1a440b5806b0cca 0x3544037403789d2) (w 0x25545d9822f01b3 0xdc43486ab0482 0x1dac402816b00d6 0x4d4348894513a6)))) (q (q (q (w 0x26d445e84e90ca2 0x76414380270032 0x1f40b5401982f6 0x1a0c38d871d006f) (w 0x9ec07882a50656 0x21cc362835f04ee 0x2ac29982050c4e 0x221c42088cd114e)) (q (w 0x1a4436d874b11b6 0x1a4c274873b0e46 0x352404e40ab94ba 0x80c370887302f7) (w 0x17741eb85a5162e 0x241c44388c10156 0x134c2dd41878b1e 0x1f8433a877d099a))) (q (q (w 0x21e4216887f0db6 0x61c2c78647110a 0x108c69941d98032 0x1df413e857f0f8e) (w 0xf5c2ce85a70db6 0x22142bb81d90bba 0x76600c8187120e 0x11920f1c5370409)) (q (w 0x4c417a42118d6e 0x11ac19681cf15a2 0xf6406186c91766 0x189c03f887112c6) (w 0x229441e88c903c6 0x1a4436d874b0df2 0xa1e328894509d2 0x39c16e82b30fd1)))))) (q (q (q (q (q (w 0x78c26180170f0a 0xace0668627040a 0x2fbc54e84cd0b75 0xc663f5842d0cea) (w 0x134c0e387430b75 0x30c29f832b099a 0xc6444f88650ed2 0x1bc159857711d6)) (q (w 0x163c323828704e2 0x1d2c37c8019030e 0x19443cd86db0efa 0x383c41541c783b2) (w 0x27ac2858383040a 0xaa437d873115fa 0x265a0ecc3d7004e 0x189c6a582050846))) (q (q (w 0x49c4e542b3819a 0x15fc211839c86df 0x169c0ec857706e7 0x71c2ee83d70b3a) (w 0x1b6c274877d0e76 0x71e00c8187120e 0xf1406e81610785 0x49c287851108d2)) (q (w 0x29cc0b541d98716 0x8141c589af03b2 0x1e6c27486910c4e 0x15fa1cac89d0ca2) (w 0x197c5d085a7044e 0x180c30486070652 0xe5443487390186 0x15dc45c882f113a)))) (q (q (q (w 0x1be400c88bf030e 0x71c36d87970efa 0x16742d38372844f 0x15dc3be822707ae) (w 0x61c0e388bf0db6 0x8120c3c019120e 0x71e4b586270322 0x189c707861d0409)) (q (w 0x1a12113c8a51192 0x1aa448181450c0e 0x130c5fb83e9086e 0x814695867f132e) (w 0x140e382270c4e 0x1d2c323809d0006 0x640c386db0f2e 0x9dc10d8684838f))) (q (q (w 0x2d3c0618b93099a 0x1f8443089e9153a 0x220c44287b110f2 0x1be443f8821110e) (w 0x19443cd86db0e96 0x148c4078746844f 0x12141ae829d169e 0x25ac439855117de)) (q (w 0x210446b88db114e 0xbd21b9c6db0e96 0xa945c9829d065a 0x258c43885510d92) (w 0x19443cd88a511aa 0x34a17ac1350ed6 0x2d3c13b827b003a 0x2a745f78abd053a))))) (q (q (q (q (w 0x21944358a5713ba 0x1dac36d874b10de 0x19443cd857711d6 0xe942a8830681a7) (w 0x14fc10280df0976 0xb940e282cf053b 0xbd42bb80d3051e 0x71c03f822706e6)) (q (w 0x274c3cd89450c8e 0x61c09a876b0ca2 0x173c2b2407f8032 0xf141f3850b08d2) (w 0x370c2a880d70b2a 0x1dac323883d11aa 0x1bc1bc8271026a 0xe4a069c09d1a92))) (q (q (w 0x7413b82ad0db2 0x30c0e2890b09a6 0x1bac17389dd1726 0x22143d888610572) (w 0x21fc41088871106 0x1e6c36d87970df2 0xf3c56b41c78ca2 0x180430184690a16)) (q (w 0x21cc2a8828f0bfa 0x89e32889d311ae 0x1bc5d980971c25 0x4444b188710e62) (w 0x9c32889450552 0x134c5a78b9e8553 0x10ac4cb89f708fa 0xab61ff842308ea)))) (q (q (q (w 0x741568c8d1261 0x295c4ee8abd0706 0x1dac437886b0f8a 0x19443cd827d026a) (w 0x71414e86c8855b 0x15dc156828f05ca 0x34c0e382270552 0x274c3cd807f07fe)) (q (w 0x1fe00c81870ca2 0x5ac0e5806b073d 0x230445f880513ba 0x1fc4da88bd10fa) (w 0x1a443cd89d30ed6 0x61c2748651026a 0xae415340198032 0x18143a2862710c2))) (q (q (w 0x221c44488790a42 0x1e5c3a5887f1042 0x81203fc0190db6 0xb6c31381cb1b4e) (w 0x37c1348c1881a7 0x61e4538841119a 0xa042fe860d1351 0x19444e9879b01a6)) (q (w 0x1792069ca5d0d26 0x26a42fa81c58306 0x27541018bc0838f 0x71c14f82891936) (w 0x9344fc818701a6 0x1e942ed858f120e 0x21044668a5d0d26 0xcc43a588a70a7a))))))) (q (q (q (q (q (q (w 0x1be433681f105ba 0xa2432540d38db6 0x49c26782f30c1a 0x34c037817504ce) (w 0x237c453866d03e2 0x1d2c37c88cd1082 0x1f6a069c2c50db6 0x1d3c3138919013e)) (q (w 0xf0c108409f819a 0xf14098812f105a 0x2df434c8175010e 0x2344422809f00de) (w 0x1b342748691120e 0x3340088003058a 0x61e36d86f914ba 0xcc431a86fd0bc9))) (q (q (w 0x2a740c386050a7a 0x1e943a585db0b1e 0x14640c141878db6 0x1e4431a85e505de) (w 0x22a44b083310cda 0x163c0698187104e 0x1b6c3d286f90bb6 0x22d4042881881a7)) (q (w 0xa3c28382df13aa 0x210446f88730cda 0x21636d86f9119a 0x2dfc341871d15a1) (w 0xcb40eb81eb03a6 0xa3c061892d0656 0x61e43a88d1108a 0x179440e82ef0305)))) (q (q (q (w 0x14f4198866d0f22 0x2140c3860512da 0x176c03f80d30dba 0x1b6c3d2874b0df2) (w 0x19444a284e90d22 0xf1a03fc58f0032 0x1e4431a85e505de 0x230c30283310cda)) (q (w 0x21643e882f1182 0x1b6c37c87a500fe 0x1fe2ed858f0032 0x141c4398d490089) (w 0x237c2ee83d7049a 0x34e2c788cd110e 0x14ec218857d0ed9 0xae42d384d30186))) (q (q (w 0xacc2ce86df10c2 0x2084444860507ae 0x1e5c37c890710fe 0x1c7434141878db6) (w 0x9d419580f1038f 0x30c25484b104f2 0x234442288750d6a 0x84430289c08423)) (q (w 0x16742d285a70406 0x17741eb82b3049a 0x163c48380d3030e 0x251436d87a50df2) (w 0x21452e86930ca2 0x6436d86f90f4a 0x1fe03f85db0b1e 0x1be43748b17062d))))) (q (q (q (q (w 0x12b43ca8822810b 0x104429d40d3804e 0x1e5c3d284cd09a6 0x181436d89130efa) (w 0x221c44288890aee 0x9ca0c3c87f1042 0x2dc42ee80270f2a 0x1df418c88a91a86)) (q (w 0x237c46e86db0e96 0x2aa108c58f120e 0x18b4037887302f6 0x2ae46688db04e2) (w 0x178410281e30bd1 0x1d2c3d285e50c4e 0x3342a582870db6 0x2ac3028331120e))) (q (q (w 0x163c03f81870422 0x134c208417b8032 0xb94489886b103a 0x1df43d2851512c6) (w 0xcc436d8679054a 0x844055817b0c0a 0x1fc2c78019030e 0x5ee1f68c188157)) (q (w 0x1e5c13d848505da 0x1b6c3d382a510d2 0x15dc19887b909fa 0x22fc46186051226) (w 0x2ac43e882f1182 0x10f203fc01900fe 0x10c43cc85af0e92 0x1b5c383870b0e8a)))) (q (q (q (w 0x1e62055c6d30daa 0x1db426686f707d6 0x2e4c36f853b067e 0xa5416282e50186) (w 0x15ec2fe80c10156 0x1e6c4e9876b0f22 0x176c37f87510f2e 0x1dd436d8651026a)) (q (w 0x61c52e860509d2 0x221c44188890f62 0x22a2055c87f1042 0x16f204fc1c1013e) (w 0x5d438e877304ce 0x22a42288aa8830f 0x1f6c1f383c5030e 0x376c1378c4501ae))) (q (q (w 0x334008809f00de 0x23642a888450bb6 0x292204fc1350ed6 0x17f4195832d01d6) (w 0x2e4c31d8ac70c02 0x21d414782e50186 0x1b943cd89d3013e 0x29742a886510dfe)) (q (w 0x237c468884511b2 0x27e00c807f0156 0x233419a87110bf9 0x16c42ca41c19082) (w 0x183417941e38412 0x210446681c1099e 0x81407382ba8383 0xa2431382f30d12)))))) (q (q (q (q (q (w 0x210446685fd0c6a 0x38c0384211858a 0x1a0c5bf815f0e3a 0x2d4108860d05e6) (w 0x23341268d490ea6 0x7c432889d31082 0x7343614211858a 0x1f9c098812f0512)) (q (w 0x2104466806f12f2 0x9c108422791ae 0x274c16281c1114e 0xcc415281f10ca2) (w 0x1a0c3948b7e8383 0x21cc36082df0262 0x78c113824d0382 0x1e94349876b03e2))) (q (q (w 0xa94348873b0ea2 0x1b6c2a88a5d026a 0x233442088d709d2 0x2ac04f83310bb6) (w 0x7120e0c01900fe 0x1e9428c82ed05de 0xcc436d8679054a 0x2e9c51741c59072)) (q (w 0x6a41c242118e9e 0x25e43f38131025e 0x8f40e2821100de 0xbbc2f285a70ab6) (w 0x1b6c15287a505da 0xcc42ed80cd0022 0x20742bd810c8423 0xbbc19a8a5710d6)))) (q (q (q (w 0x146428a82e505da 0x7143cb87a50f36 0x1b6c3288679054a 0x181410886050662) (w 0x2ac2ed809f0382 0xd204fc01900fe 0x3fc01841c18c4e 0x22a43fc80910066)) (q (w 0x704241867505e2 0xc664488df019a 0x41c06f846913b1 0xb9431d86010a7e) (w 0xe0c0188875051e 0x277455e87db0396 0x23742a88c8904fa 0x1b6c3cb88df11b2))) (q (q (w 0xc632889d30f36 0x1ccc2d4810b0e19 0x210446b88db1486 0x1b6c3d2877d119a) (w 0x235441c85c28123 0x36dc2a8857a81ff 0x145411e80ff136e 0x1e4433c85e50a32)) (q (w 0x19b40f880910c0a 0x1e943cd80310662 0x1b6c32886f90f2e 0x1fc00c80ab013e) (w 0x2d3c240810c8063 0x1e442bd833503e2 0x1e6c3b582a50f4e 0x1dd437c87970f4a))))) (q (q (q (q (w 0x1b6c32881350662 0x22e446088c30c0a 0x26d445e887d105e 0x6600c807f0062) (w 0x150c26e822b114d 0x1c8c40a8353143a 0xeb41e284e9085e 0x2884501859d0406)) (q (w 0x35a018c9070b7e 0x1854186859516ba 0xcb434487790f26 0x1fe32889d30656) (w 0xa4c1448b1502bd 0x23343ba85fd08d2 0x24632889d31082 0x27e104823d0b29))) (q (q (w 0x1d9c60386a71531 0xaac04f8689044e 0x23340f6807f0122 0x235c2a885db1082) (w 0x237c01886510f36 0x7ac09c40ab910e 0xa9403f81f301ff 0x1dac05581078aa2)) (q (w 0x176c01888d7026a 0x221c42088cd0032 0x65c0a7403191be 0x29c40b98127102a) (w 0x21cc12f8de10fee 0x9c413e835f0fb2 0x13a43488887119a 0x2ae2c78a5d0d26)))) (q (q (q (w 0x65c06484490cb5 0x1f6440a825f06a6 0xa9413e87fd0652 0x1b6c37c88870156) (w 0x4c02586548157 0xc34332816b01ae 0x1e4c30a8293061e 0xcac1968689036a)) (q (w 0x19444e984e90d22 0x57c58c8a828193 0x1e4c30a82930bee 0x32404882ab1742) (w 0x1e6c42088cd03da 0x2462a8865113a6 0x244152827b0191 0x1dac05588d70aa2))) (q (q (w 0x237c01888db026a 0x644668841110e 0x11dc03b87248063 0x8b441188790f8e) (w 0x94211844d08be 0x1be428488611ace 0x241c51082250db6 0x1b9c09387188123)) (q (w 0x257c1948a210406 0x64483861f0122 0x2ae036816a8123 0x38c07084950caa) (w 0x6d43418b7f00e2 0x1f6c25d835281c7 0x15f413c87cd0217 0x9bc4c187da821b)))))))) (q (q (q (q (q (q (q (w 0x1fe4178810d01c6 0x262c195832d08ae 0x211446888890bb6 0x13a434886db0df2) (w 0x94402489a0821b 0x115c40b8783085e 0xbb417882ef0ff2 0x13a4348810d054a)) (q (w 0x28420e0c8d11112 0xbf409041c58a4e 0x163c04881c083d7 0xf4a048c0190062) (w 0x49c5018b0505fa 0xbf450e41c195a2 0x21e4104c44d132a 0x1a4412f87c70382))) (q (q (w 0x38242c9421189d2 0x319c2d3857d1372 0x21fc51781cb07fa 0x8ba112c24d1106) (w 0x23944b38be302fe 0x2e4c29389e516fe 0x200c19c822510c2 0x13a43488a5d0bb6)) (q (w 0x208443f86510f36 0x9343e082390fca 0x12d414f822482ff 0xd0c151863a844b) (w 0x8944308b930a4e 0x1e6c603817f028a 0x1ec4410887f0ca2 0xca410887c10472)))) (q (q (q (w 0x280c26f8a7882ff 0x8be1808205045b 0x169c09c824f1371 0x8bc6b086770aea) (w 0x5fc037826f0f8e 0x13a434883290422 0x301c112417f9106 0x1f1c137827500de)) (q (w 0xa9415c87c104be 0x6401887b102fe 0x1dac328879b0122 0x824403417f826a) (w 0x70612f87bd0382 0x15f407f420988ae 0x1fec40687dd01c6 0xddc6f640ff9022))) (q (q (w 0x8461fe85cb09fe 0x3fc1fa84b5145e 0x1b6c37c85db038a 0x19444a284e90d22) (w 0x1a441048c07049a 0x83439f40ff89d2 0x1fec40682098aa2 0x1f44104420d9022)) (q (w 0x8344c187d50f7e 0x3fc037826f04d6 0xcbc195832d06b2 0x176c01880190652) (w 0x5fc09a876b0122 0xda4149815e81ff 0x1fcc3f787df025a 0xbb452e8693149a))))) (q (q (q (q (w 0x82615282ef05e2 0x10406f85cb03d5 0xafc341807107fa 0x1ef43ce8a2f037e) (w 0x154412f84b5013e 0x1fec40689650382 0xb7427486911022 0x30bc5df4041980e)) (q (w 0x13a43488041085e 0x834324842e8083 0x824020806f04ce 0xbb427486910bb6) (w 0x842020c2a505de 0x301c25a8a2f069e 0x1f4a038c01907ea 0x260c038806f04de))) (q (q (w 0xa9406182f10082 0x1be43b5817f01fe 0xc400c86db026a 0xa4c02a40418122) (w 0x115c40b812d06d2 0xbb417882ef0ff2 0x2974349810d054a 0x6404880411112)) (q (w 0xc1448540418062 0x1f0413e86c680ab 0x1541ac8071854a 0x6444280710652) (w 0x15636d87970082 0x3062038c4db07a1 0x1f7440087850996 0x28e4071409189c6)))) (q (q (q (w 0x20f446487f50afa 0x12ec6ae853b06a6 0x24432d801f0c06 0x1b6c3cb86f9038a) (w 0x19444a284e90d22 0xcb4195832f0652 0x3fe22584e28123 0x3fc0ca8c25003d)) (q (w 0x24619783590122 0x1a44217836b177d 0x169c074410d89d2 0x65c598854901d3) (w 0x1eec0868a4d06a6 0x15dc13e827104ee 0x1b6c3be87f50fde 0x5fe17782f105da))) (q (q (w 0x8520e0c44b1025 0x8cc02480130526 0x2efc1b481a704a2 0x13a4348842f133e) (w 0x7020f5ca5d0d26 0xa940bf81eb00e2 0x104018858f0122 0x58a038c0550032)) (q (w 0x746494091832a 0x1544357856d02ff 0x15dc138827b13ba 0x138c40887fb101a) (w 0x8260cb8454832b 0x28e43eb827901c5 0x20f446487f50412 0x150c07486608413)))))) (q (q (q (q (q (w 0x1e146ae84bb0c06 0x7140ca82090aee 0x1b6c3cb877d0df2 0x1e6c4a284e90d22) (w 0xcac19783290ca2 0x3fa074c359065a 0x3a619780e90122 0x9c4357817f1579)) (q (w 0x1f7c2a889dd013e 0x3fe3f987f50fde 0x5e40bfc1cb13b9 0x1ac149806f04b6) (w 0xda40f589790406 0x704096842f177e 0x19443cd84e90d22 0x3fc0488a5d0d26))) (q (q (w 0x30c17682f105de 0x15403880e9054a 0x1be402080310032 0x1dac328879b0db6) (w 0x9f40854055826a 0x23744c583590cc6 0x1f6c20d844480e3 0xbc413e81eb0ff2)) (q (w 0x642c78071054a 0x15446e88890062 0x16ac2bf40718082 0xe9c35c409187d6) (w 0x198c6ae8ba1090e 0x1b6c3cb832b06b2 0x2af442288d11112 0x19443cd88d90aa2)))) (q (q (q (w 0x9dc66540e991ba 0x30c13882ed05de 0x7404880e9054a 0x23642a889dd157a) (w 0x211446e8c8900e2 0x1e6c3b5805511a2 0x194409a86f90efa 0xc602080310db6)) (q (w 0x38a020c3b30285 0x260c3ec826f04ea 0x205422b87f70d6e 0x221c33681f103d6) (w 0x1be42ed88cd1082 0x15627486910db6 0x1dc21883e50815 0x1f1c21188790b4e))) (q (q (w 0xd4c2f78d610bd6 0x12ec26885750dee 0x267429d898b067e 0x191c3e087e5054a) (w 0x13a439187970032 0x1b6c37c87910c0a 0x60a038c8210062 0x1e9c2f282ef0a3e)) (q (w 0x115c4c58803054a 0x176c323882100e2 0x1543c886050f4a 0x1b6c37c80190b1e) (w 0x15d447540718062 0x8f41f785eb0b72 0x1e9c2f281f10b4e 0x1e4403883310cda))))) (q (q (q (q (w 0x1e943cd80550c0a 0xc436d86510df2 0x1562c780190bb6 0x1c60f882eb01c5) (w 0xb14096833305e5 0x1fdc22b8833102a 0x27c113824d00e2 0x1a4437c86930ed6)) (q (w 0x297409a82a503e2 0xcc427486db0aa2 0x2334420888711ae 0x176c01886470032) (w 0x16c4359407180aa 0xa544c586d30bca 0x1f0417282ef08ae 0x27e410887f0c8e))) (q (q (w 0x1bdc2d78b4f0861 0x267429d833f08fe 0x17f4060809f054a 0x1e944e9876b0f22) (w 0x4d43ba86f90f2e 0x220c3d886db0ca2 0x1ae204fc6051042 0x1a24102857b0712)) (q (w 0x1fcc3ef80c50aa2 0x19443cd86db0f2e 0x3a641c85b881c7 0x17c42a1857502a5) (w 0x2f6c039846481ff 0x1fec40387bd0262 0x2945df816b016e 0x1c8c3488833104a)))) (q (q (q (w 0x117c226842309d2 0x42e273820480e7 0x3a407f845700e5 0x156c1f7823d01c6) (w 0xbb417885e50b4e 0x1e5c3d281f105ca 0x191c36d82a50f4e 0x27c19886050bb6)) (q (w 0xc400c805500e2 0x20c63188a680ab 0x29c40738495014a 0x21044668627040a) (w 0x7c436d86f9110e 0x1eb2038c06f054a 0x35414480a10f6e 0x1c43fb82f301f6))) (q (q (w 0x65c0128d390ea6 0x7ac283844510e6 0x1bc46686470b1e 0x7c413e87d904e2) (w 0x221c13b8331054a 0x1e7c2b6407191b6 0x2d3c30586b90af2 0x154408b81130e66)) (q (w 0x7c403888d70b52 0x1a443c0890f0ede 0xcc43348a05054a 0x2334420888711b6) (w 0x6d40dc8c1880e3 0xae417785b50b6e 0x1e5c29d87b90f22 0x244c36d85770df2))))))) (q (q (q (q (q (q (w 0x181443f8821110a 0x27e41e85b880e7 0x240c475848502f5 0x11141fa809f0aee) (w 0x1e6c3cb864703d6 0xbb417281f10ca2 0x8f43d383ef054a 0xcc436d87a50bca)) (q (w 0x36da04fc0710c0a 0x15443ba857b0902 0xfbc11e809f0b52 0x1e6c0f882ed0bca) (w 0xa943d387970f4a 0xcc430286db0ca2 0x15400c807100e6 0xa240af40198062))) (q (q (w 0xc633287ad0172 0x18142f2830f0a5d 0x12041dc4055824e 0x1c6096830f0f4e) (w 0x1f5a039c0f50d91 0x27e43888bf0d7a 0x199a020cd190081 0x28622683b50f52)) (q (w 0x1be43c8871510a5 0x13c12140e38db6 0x39e5ed840f07c6 0x156c2f240e981e6) (w 0x2f439740ff8aba 0xcda089c63b014a 0x12fc208411786de 0x54e1b087848287)))) (q (q (q (w 0x14c2d084c70135 0x57e3b887c68137 0x5c42a384bb02a5 0x1bc4242815282f7) (w 0x1df404d86110c1e 0xbfa0a9c5770db6 0x7f423a81090072 0x47409183bb01aa)) (q (w 0xec013802d0976 0x339439a83cf094e 0x365c0ec851108d2 0x16840b8850f1b36) (w 0x1d54274873b00a6 0x56409389290f46 0x12fc1f183be8073 0xf745ed83c3098e))) (q (q (w 0x1c8c02985a102a6 0x15ec038403b89d2 0xe744da87750bfa 0x1b6c3d287970c0a) (w 0x114432889d30f36 0x23401d87351252 0x22e40ac815b0072 0x6040bb8185105e)) (q (w 0x2dc43b14071921a 0x2340298907136e 0xec39a8071117e 0x56c01c808d0662) (w 0x24340bb818102b2 0xee0c288b9105e 0x1bc2348b3909e1 0x5bc2e384ab00d6))))) (q (q (q (q (w 0xbfa038c73b0d22 0x142c1dd813b0066 0xf142e485111592 0x1c406f815d0786) (w 0x1d5427481710d9e 0x21f401d89290f46 0x16840c2889d0716 0x8da019c01900a6)) (q (w 0x14c2d084ab0be6 0x13a439d86db0f2e 0x142c39582fe80e3 0xf0c1e285c91592) (w 0x30c403880df02ba 0x1e8c3aa8171136a 0x2af42bb81851252 0x16841c586510f36))) (q (q (w 0x227401988bf00a6 0xce00c8185121a 0x366c08d82f702ad 0x4dc06a850101f6) (w 0x1d540b881df05fe 0x1b3c01389290f46 0x640c2808d0066 0x1f426382b68067)) (q (w 0x5bc1ee8a0d0956 0x168c3b140718716 0x5741e183c50b22 0x17941f785a700e2) (w 0x168448386050f4e 0x1a4436d87a500a6 0x20bc10184e90e76 0xcc437381851172)))) (q (q (q (w 0x350c0d1869e80e3 0x24a436781df05fe 0xcc437382030c8e 0xcc0388735004e) (w 0x61443e890d0076 0x100446f40338032 0xd5201dc1710162 0x1c60b8845302f6)) (q (w 0x1f6c3fc841b0fd9 0x5f40c0803b00e2 0x1f6207dc0330032 0xb54058c0b10836) (w 0x46e01980190302 0x242c04d81431225 0x1e5c3be887f110a 0x1e6c2e886db0f4a))) (q (q (w 0x26e02985a10ca2 0xcc407f815306a9 0x6142d085d10136 0x19443cd86db0f4a) (w 0xcc0bb873700a6 0x46c07d86050032 0x131c25f86f28137 0x357448987b905da)) (q (w 0x2294413827b0aee 0x1e5c2d086050136 0xcc39b80530db6 0x26e08d80fb0032) (w 0x1c43ed84190ff1 0x1f5201dc7b50076 0x216454087c70d62 0x191c5b880b10c0a)))))) (q (q (q (q (q (w 0x14c0b889070076 0xcc39b809b0f6a 0x6600c817d0302 0x39a019c0830ffd) (w 0x189400c403b8e46 0x26e57a895e80e3 0x6ca02bc05702d5 0x103405240b1831e)) (q (w 0x2c2073c4e90e46 0x39c07985811192 0x1a441fb80a502d6 0x109402d40e789d2) (w 0x23240bc80b1028a 0x13a439d838b1616 0x1fac3ab805a81f7 0x1df43a580fb085a))) (q (q (w 0x2c202dc38b0db6 0x16c198853d01fe 0x39c041807d0cd6 0x1e943a5838b1616) (w 0x16e274873b0db6 0x1e3423484bd1705 0x58438e850f002e 0x274c4138879024e)) (q (w 0x13da00bc6470ca2 0x44c3324083878a 0x16fc22e8d6681cf 0xadc212875681f7) (w 0x37403e808f0cd6 0xcdc01984c11616 0x184c1c580f50b66 0x21fc410887910c2)))) (q (q (q (w 0x1cec34886db0e96 0x155c30a408f89d2 0x4bc16f87930992 0x3d419b8ac70606) (w 0x25142748691051e 0x1c02089c65113a6 0x21bc52b838b18f2 0x174426c80fb0226)) (q (w 0x191c328879b0c56 0xe8425d86128237 0x31140798186823b 0x21bc52b88b507ee) (w 0x44c037809b18be 0x23c08e85d10236 0x18ac3238623040a 0x1dac328879b0bb6))) (q (q (w 0x640388907026a 0x231428388d88237 0xcc407f8268823b 0x1b6c3d280f50226) (w 0x160401b866a81ff 0x9a40c78b0b01e6 0x21d4309838b0a7a 0x1d2c2e880ff10d6)) (q (w 0x13a439d86910db6 0xf7a01bc6510f36 0x275403581cb19ba 0x22a414785b30a52) (w 0x814047803710ca 0x1a444a2811b0c46 0x6431584e90ca2 0x188c00c411380e2))))) (q (q (q (q (w 0x24145288bb28237 0x5d4138871d1192 0x1a440198651128a 0x2da432b413789d2) (w 0x1804301846915ae 0x207402d413b8bfa 0x1544254405b90ca 0x3fc00b889f19ba)) (q (w 0xcdc29481a5002a 0x23c02d80f50b66 0x2514349811b040a 0x13a43288a5d0d22) (w 0x44c03880190c56 0x20e45358844802f 0x105202dc1a70356 0x2b462d82690a7a))) (q (q (w 0x21ac430881d10ea 0x1c8c36d874b10ca 0x8cc0e340ad89d2 0x275448882e105be) (w 0x232446e83310cda 0xcc36d86f9107a 0x50e14784e90d22 0x11c097827d0111)) (q (w 0x209c452801519ba 0xdc29485b3066e 0x188c102808f015a 0x13a43288691128a) (w 0x643158113002e 0x31d4300403780e2 0x7745438311078a 0x852023c12714ae)))) (q (q (q (w 0x3ac0d38049046a 0x5ac00989110dc2 0x22d466e82d28027 0x23e26986168093) (w 0x2b60ba85dd10c9 0x24e22880930ebd 0x4be03785dd0091 0x16720a2c499146d)) (q (w 0x16042d3801b0106 0x2c202ac74500aa 0x21cc0a282050d02 0x317c45a83f700aa) (w 0x21ac09885dd10ca 0x1b6c3d2874b103a 0x1a44483809b10ea 0x19444e984e90e46))) (q (q (w 0x1bc48380ad00de 0x20e19486e680ab 0x319c1d883a90e3d 0x224335869d139a) (w 0xd6c13182910396 0x1b6c3a5882110fe 0xf5412686510f36 0x2941e6806b0f62)) (q (w 0x221a044c3ff1106 0x26e44189dd0c46 0x3c407584d70725 0xa1407e40ad81ea) (w 0x29416980810522 0x298a058c651128a 0x1b2c02682330caa 0x51607580f102c2))))))))) (q (q (q (q (q (q (q (q (w 0x1f40b5804f152d 0x2ae09580aa80fb 0x2194400812d02e9 0x2f8c5c78dc682a7) (w 0x55e27486910cca 0x42e29380f50215 0x27820acc5e11a2d 0x1cb4453415d9516)) (q (w 0x11a464280d682c3 0x5be32889d30c02 0x1ef4606818d100d 0x11344e841778fba) (w 0x5ee0ed806e82f3 0x1ba0bec22300dd 0x25c037418383c2 0x2661268098812f))) (q (q (w 0x1ba0c3c25d00dd 0x884037418d84ca 0x65612c806e831f 0x1ba0d1c26100dd) (w 0x30b403741ab9756 0x6e6584806e8367 0x1ba0e0cc4900dd 0x1e7403741c588b6)) (q (w 0x76e66b806e83b3 0x1ba0f0cccd00dd 0x9342ee41fd9ae6 0x8363a6806e8413) (w 0x27ea108c24d0d35 0x2d340374215849a 0x17e126805e8443 0x19c2111c23b00dd)))) (q (q (q (w 0x4cc0374225849a 0x2e005806e8267 0x1ba113c77b00dd 0x31c03741198232) (w 0x8be68a806e818f 0x1ba11ac85100dd 0x2524037423791e2 0x6c60d8806e8477)) (q (w 0x1ba11ec5d500dd 0x1d040374243978a 0x22e045806e84b3 0x1ba12dc70500dd) (w 0x1d3c037425d8f2a 0x98e5fd806e84c3 0x1ba0dec1bd00dd 0xd9c0374265945e))) (q (q (w 0x9b6126826c84d3 0x1ba139c35b00dd 0x9403742879232 0xa4e2f1806e804b) (w 0x152044c08900dd 0x24c0374055849a 0x4be126812e8127 0x1682037c0d300dd)) (q (w 0x241c10440d380a6 0xa762288c46849b 0x242a153c0530c51 0x45a154c8890c0a) (w 0xb140148a5d123e 0xab608b80288557 0x188c15542b3858a 0x21f215bc0190557))))) (q (q (q (q (w 0x5c2ec42bb802e 0x163c162811b0052 0xe40654017856e 0x194069818501ea) (w 0x93400bc0170073 0x15742ab85fc856f 0x3bc07b867a859f 0x294410586230052)) (q (w 0x22941ec8bb305a6 0x20f44648885120a 0x297437282c504e2 0x5e00c8017056e) (w 0x2414105c3611765 0x643118040856f 0x2bc406e4041802e 0x297448f80f5066e))) (q (q (w 0x10416ac8790716 0x106162811b0052 0xcdc00a81a5038d 0x1ca173c5b30a52) (w 0xb3c52e869306be 0x1ce32889d3051e 0xb1408d80290082 0x91c34540418b1e)) (q (w 0x10241e2859d0b8a 0x12dc06988790716 0xbbe0b885490846 0x91c0f28ae30efd) (w 0x1040f2c68b09f2 0x57a020c0170032 0xa208ac11504de 0x9bc04f42f18c46)))) (q (q (q (w 0xa3c138890505a6 0x5c29882c5022a 0x27e0208a5d0dca 0x13a439182ef002d) (w 0x5e04f89070032 0x27c00b8271056d 0x10452e86e5058a 0x21f41558036802f)) (q (w 0x1c7400940418032 0x8e419580f10d06 0x297448f81650d92 0xa3c32889d3059e) (w 0xdc31182b28027 0x274c16785071186 0x163c52e8651123e 0x10414780170032))) (q (q (w 0xf5c2a580448083 0xbec1268036808b 0x92c4a740418082 0x80c093859f0a72) (w 0x23419889d51222 0x241c00b8065051e 0x241c02240418082 0x6643e3409f802e)) (q (w 0x262c4cd87e504fa 0x52c19b41158e4e 0x1a4408a86230052 0xb1444488850cd2) (w 0x45600c8041002e 0x9f40a5c3530fb5 0xd7436288170216 0x141c42288dd1152)))))) (q (q (q (q (q (w 0x27c32889d3059e 0x5c2c78115051e 0xb043e340178082 0x151a031c0630302) (w 0x5c45ad809f848e 0x10600c804100a6 0x4dc4524017802e 0xb141268271107a)) (q (w 0x5e020801706f2 0x9c256825d12a1 0xb141ae8817055a 0x27a020ca5d123e) (w 0x1a3c68b409f9a32 0xa4037825d1316 0x22242ce85a7022e 0x5c162843307ae))) (q (q (w 0x297448f86db0f4a 0x102037c90710fa 0x1061ff8b4b0916 0x1be483820900dd) (w 0x241c2c785070081 0x274c14782cf002e 0x1bc10480190ca2 0x4043714041920e)) (q (w 0x170422185ec80df 0x93404989288217 0x10616280170082 0x10408ac1790031) (w 0x44c43e4041802e 0x16fc3d5837e8227 0x3fc46141179696 0xa428388a9108a)))) (q (q (q (w 0x274c16781170c46 0x18ac2c782c50ca2 0x64089828f120e 0xf0a07fc0170082) (w 0x80c2d283c502b6 0x23419889d51222 0x24a439a828f01f6 0x6407f80d300ca)) (q (w 0x3ee4838041002e 0xdfc1e286bb17a5 0x3fe5a585bf1276 0x1fe4171864d0f65) (w 0x4ba09bc6db0df2 0x1b94311802901ea 0xa3c162801914ba 0x241c0208113025f))) (q (q (w 0x6140adc0fb002e 0x21f45ef820a82cb 0x1b94162815b02ca 0x21e207dc0fb14ba) (w 0x266c3f2415b8dea 0x11b43e3834104be 0x3d40198b0b171e 0x13a439d8a5d123e)) (q (w 0xe2c07f88891042 0xb1443c86230052 0x241c07d8041002e 0xce00c84e90e46) (w 0x297434986e50abd 0x19444e9828f059e 0x163c01986230052 0x4ba020c2c50032))))) (q (q (q (q (w 0xce0208033120e 0x3ec019817109f5 0x105a00bc019002e 0xce19886e50d26) (w 0x10607b81d105a5 0x19407dc03710f9 0x4be41a83bc81ff 0xcda0b2c0f504e5)) (q (w 0x221443e80f50112 0xa400b8a5d123e 0x22616280190c46 0x2240b2c28f02c9) (w 0xb1400c86230052 0x2240b280fe8113 0x6416286230052 0x15440f186148113))) (q (q (w 0x4c416f878d0506 0x16cc19b8ac70e3a 0x1dac52e86e5123e 0x274c14782cf026a) (w 0x4c406540ff8ca2 0x3d429481a507f6 0xa3c0698a5d0dca 0x4d43b581e30197)) (q (w 0x1544300846f0bfa 0x34c147865113a6 0x4c409d808c8263 0x1d8c0328551051e) (w 0x5c32889d30112 0x235c18c88a28113 0x1df43a588bd11aa 0x127c56b41658db6)))) (q (q (q (w 0x616287895908d2 0x199401482cb0135 0x297448f82c5066e 0x49c00b86510f36) (w 0x1ec409d8885030a 0x26e00b865113a6 0xb1400c82d505e1 0xcec659409b8136)) (q (w 0xb7c13b8212830b 0x2a1c0288185054a 0x9ec04d888903ba 0x21fc3d88883110a) (w 0x14600b81350ed6 0xb1400c807305e1 0x19444e9813b0aa2 0x1ce028828f002e))) (q (q (w 0x31404dc2e70051 0x4dc21a81e30c1a 0x2974372891f058a 0x17f416781350ed6) (w 0x4de147865113a6 0xb7c31182770135 0x97c4c582a5012a 0x1b9448f82c501ca)) (q (w 0x274c14782cf14ba 0x1b6c37c827b0ca2 0x2562a8827b026e 0x7c400881c71221) (w 0xcc433681e30c1a 0x25441e88dd0152 0x1b6c37c85510bfa 0xb3c04481350ed6))))))) (q (q (q (q (q (q (w 0x9c32889d3051e 0x14400b8073023a 0x26e311866e812b 0x16cc294801501fd) (w 0x16c13d86230052 0x2974372891f058a 0x229200ac62b023a 0x5c00c80150286)) (q (w 0x5604a807300a2 0x5c4044801702c5 0xae41544051802a 0x1e5c1628063110e) (w 0x14400a80890db6 0x60416087d480b7 0x5a40a54063852e 0x60407a87b50262))) (q (q (w 0x4bc00c806301a6 0x54028805b0112 0x1461bc8015802e 0x5c00a827111a9) (w 0x1f9c0e98d5e80b7 0x14402d8063851e 0x5600a8a5d0dca 0x11ea028cb890721)) (q (w 0x143c0a8849101aa 0x1ce0e5826480b7 0x34d434b8d050935 0x55425d842b0846) (w 0x3ec00a80190482 0xa141a1408990fa 0x79c16681e9012b 0x8e413281d90396)))) (q (q (q (w 0x191c00b82c5054a 0x5443f88210482 0xa206aca5d0dca 0x1a341c0871b0eb6) (w 0xfac21c8517047e 0x10ac31c80ab0846 0x55404984bb0f8e 0x208416287b10576)) (q (w 0x21f400b888310fe 0x247c0448803002a 0x6409a876b14ba 0xea44d185828113) (w 0x79c4e68c6703d2 0xce413281d90396 0x9042ed82a5067a 0x220c43f88210c56))) (q (q (w 0x6400b86510f36 0x252055c2c5002a 0xa94166823904d6 0x128a04aca5d0dca) (w 0xfc415280950672 0x191c00a85db0f62 0x74c43f88210c56 0x99c32889d30f36)) (q (w 0x224072c0170032 0x41c00988bc8113 0x1b945d981a5039e 0xb3c09a876b14ba) (w 0x4e32889d3051e 0xb3c52e869306bd 0x4c32889d3051e 0x191c00c862b0112))))) (q (q (q (q (w 0x3ee00b80150bb6 0x32407fc7f107e1 0x1e6c52e86930aa2 0x19444e9828f059e) (w 0x1c2454c40c985c2 0x32430a81a50f1e 0xb7c17080fb0aa2 0x191c2ed80170026)) (q (w 0x19444e9879b0c56 0x2241478019002a 0x5c0398bb28027 0x5452e86e50482) (w 0x154403f80fe80e7 0x1dac3cd8a5d0d26 0x274c14782cf026a 0xbc203fc2e10ca2))) (q (q (w 0x1b9416281d30a52 0xd6418a40c994ba 0xa407b80ef0cf6 0xb4c41c8a510c46) (w 0x1b9416281d300c6 0xa3c1678a5d0d26 0x22207bc65113a6 0x4e00980190192)) (q (w 0x22607280ab01a9 0xb8c1f8827502bd 0x208443f87b10112 0x191c00a85db002e) (w 0x274c3cd80130c56 0x1cc009c0190ca2 0x29743728bb303a6 0x1fc25440738026)))) (q (q (q (w 0x1b9429480f5034a 0xa3c1678a5d0d26 0x188c014865113a6 0x1cc00a85db058a) (w 0x191c00c862b0026 0x5c009807301ee 0x114c01c80138032 0x4e0098171002a)) (q (w 0x297448f806d0a19 0x1c6c148863a8073 0x1d9c54c81d70caa 0xcfc56e81b50d06) (w 0x1b6c37c83650676 0xfea036c6510f36 0x188c014846f04ea 0x1b9416285fd0c02))) (q (q (w 0xe432889d314ba 0x2a641e6862080e7 0xa4416482c702da 0x9e401c806d00e6) (w 0xb1408980930f8e 0x1e6c52e891f0bb6 0x5400c862b0ca2 0x1ec4441887f1042)) (q (w 0x2260098889002e 0x46203fc84500fd 0x1fc4ea820318b2 0x19b4422810680ff) (w 0x4d43b586db0df2 0x19444e9828f059e 0xa3c08e807f80fe 0x542ed82c50112)))))) (q (q (q (q (q (w 0x6431580170026 0xd9419d84a28113 0x19443cd86db0df2 0x3261708c6a8157) (w 0x74c13380ab05be 0x208443f87b11112 0x19443cd80150bb6 0xca06ac0170026)) (q (w 0x18c46c80e581ee 0x64315808901aa 0x5c0098a5d0dca 0x32a032c0650113) (w 0x78c2fe860108de 0x1d8c069808d0aa2 0x1dac32889d30112 0xa3c00b8013026a))) (q (q (w 0xe4036406580ca 0x13ec0cb87c704f2 0x542ed83651316 0x21fc41086db0df2) (w 0x4c44480171106 0x192036c0190c56 0x1ca044c015022a 0x97c3e381570592)) (q (w 0xb8c3f284570112 0x54032801900da 0x5c3d888831042 0x64315807e80db) (w 0x47400a85db058a 0x5c009806d051e 0x5427d801880e7 0x1ce039817100ca)))) (q (q (q (w 0x18c46c80e50f95 0x1b6c37c82c500da 0x5c0098a5d0dca 0x11340ae406d80e6) (w 0x19416287b102b6 0x5c328879b002a 0x5603680d300e6 0x294418a80ef0cf5)) (q (w 0x2364019833103a6 0xb3c02080631072 0x1b40698015051e 0x1b9434989d300e6) (w 0x5c0098a5d0ca2 0xf6c421837c8027 0x289c0938082802b 0x1f1408080611396))) (q (q (w 0xf5c2d2820304fa 0x4c4308871008a 0x6431289070032 0x4e42ef8592802f) (w 0x1b8c47781cb078a 0x1a32019c1350ed6 0x3cc38e8b4f0712 0x404052816b0f92)) (q (w 0x4241d1803300d6 0x188c51b8b891626 0x21c4435881d10c2 0x1d44348801310de) (w 0x6409a876b09d2 0xce00b801314ae 0x11c018c1ed0061 0xcc43a84590662))))) (q (q (q (q (w 0x21bc438886b103a 0x1e6c009886114ae 0x4d43b5865113a6 0x2c4a019c071002e) (w 0x1c40c4404186f6 0xce0098033008f 0x18600981eb10c1 0x8cc13d82a10219)) (q (w 0xcbc21787ad054a 0x163c0304063825a 0x164c2ef856c80c3 0x40449583c50706) (w 0x1dac13e87c50382 0x154432881350f36 0xcc009887110de 0x191200bc071002e))) (q (q (w 0x2e1416e8ccf0bce 0x2141be866d06ee 0xf5c5da859d0406 0x122c43a83310c46) (w 0x5c00c83ff0216 0x4c051890710c2 0xf2c1448ba48067 0x26e42cc83130b5e)) (q (w 0x80c08c406583c6 0xcc40f88c5900ca 0x21d422c86930ed6 0xe8452e81350072) (w 0x207443080a314ae 0x64009886f10d6 0x5c1ff80930f8a 0x11c03880330026)))) (q (q (q (w 0x4c52380178026 0x218402a80168067 0x1f1202ac0130312 0x26e42d3826f0cee) (w 0x154437801719c2 0x62403040558026 0x15443483f51002 0xbac1c240618026)) (q (w 0x9ac040807b01c2 0x15c2b1893304ce 0x97c3f1806119c2 0xcbc096826f0f8a) (w 0x15443483f51002 0x207443581890066 0x189400b801310c2 0x9c05440178032))) (q (q (w 0x1560098a468067 0x5c009803710d1 0x1544018403780e2 0x4b42b8832f121e) (w 0x200432c86f900c6 0x207443583f50db6 0x64312801310c2 0x18944384031806e)) (q (w 0x15400c80310026 0x4c02380190c4a 0xa845688b7e8063 0x1eb448f823303e2) (w 0xcbc52e842f054a 0x21ac4328801025a 0x5c0098861103a 0x115c31280310bb6)))))))) (q (q (w 0x11e00c80370062 0x5c009815310c1 0xdc312803108ae 0x1f8a00bc019008e) (w 0x21841fa880102e6 0x297448f86250026 0xdc00b8019040a 0x18940c440178236)) (w 0x4e00b80190026 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(4,131953945895024),(5,1080966727187955758),(6,98967590600851),(7,657604719695413264),(9,186),(10,1121528812729434319),(15,1139477232084254752),(17,963884132261617799),(18,1058469619772219438),(19,1695883),(20,14362787926),(22,14161666199),(23,139100234809512),(25,131955287965808),(26,9298276029016866521177),(28,481939038346027019),(29,71282001424809546464822456326100729862),(31,1121512319182250137),(32,1139547611030438101),(33,1288055334098911249),(34,1135039063265132751),(36,767585090751508492140681625622),(40,76473745650166570449232072),(41,1761313),(45,7896053228249101320345),(46,1013428677844295887),(47,128654404575279),(55,113810594734126),(60,123623216840922668328001550),(62,100955857984391787460165643),(69,1116995521522630702),(70,138553498501153),(71,544997683828957216),(72,111234531356220838533414989),(73,1085481321864765486),(74,20605062319244532744983659039758221340),(75,113809051148334),(76,648596970684858415),(77,136901411921943),(78,1117024661265236065),(79,1121520016636371104),(80,76171477306278366102020238),(81,14564114486),(82,2147663886),(83,16107331696),(85,170161124152283498707373851946904822497312),(86,23576710133417695477161994),(87,67707520446595162950434951),(88,2170465432223050018738192322396182),(89,851249057170858091),(97,1441218405239021600),(98,123709487775768),(99,9298244509318241542190),(100,487304290122598146655275915594655682838562),(102,100614307520609),(105,704545),(107,58830449360938),(108,93468018196519),(109,14315231909132372639788),(110,47834259308566),(113,309521583516948913875557957647),(115,195612057697757548485915410454),(116,55497418974863670474089747485607215118),(124,24830951459),(126,264949393471234821048244518918),(128,113809185431598),(129,100067639189658),(130,940906972121243738287561424925),(132,14228750536),(136,9150666024533581226016),(139,1139547611097555170),(153,851283145185796142),(154,416),(156,7181500454),(162,32038674289824043748253719),(163,37782621648639761320222746),(164,136351656902713),(167,15100805274),(170,1139547611097399503),(172,14020088508101262188604),(176,111834936590372312741167154),(177,139103926231200),(178,614090803668810640171069161504),(179,1396182408629755942),(181,157232310468622),(182,157232310435854),(183,693613173064220714),(186,43433863675930),(187,614085966932208239066502406172),(188,136905372737743),(189,100616656707630),(190,129205167022126),(191,1612380483940655211),(193,100616522227758),(195,11409866798),(196,12214255649),(197,9298276038364058034348),(198,93469629595694),(199,102815813951534),(200,5030631860632213280348506895867936),(202,94019452526638),(209,11409670190),(213,842273196212314158),(214,91819019944070),(215,94018043199622),(216,7637758284318683316270),(217,765704855117422638),(218,14905419600110310195234),(219,92918531571846),(220,93468891430958),(221,99515601338502),(222,102816552427566),(226,10134544430),(228,136355885244595),(230,30225064163442769520640010),(237,846779545893888046),(238,68727060914218),(239,1008920128266493985),(240,102815746973742),(242,16711950369),(243,100066833784966),(246,196819158507561),(247,891425031574052343069222174790),(251,157240564908046),(252,1117024664687558761),(254,100616656502830),(256,116010692018355),(262,6936818045460759494702),(264,467997858884264295008499187759),(265,247605539200129040543652315146),(266,8633918497493259206703),(267,10994736881380184383498),(268,102815948431406),(269,3925067284006751415210772587647460635234795549),(270,1085481322938507406),(271,1085496717980688557),(272,7600878305869158203438),(273,1058448728715903022),(274,76473192009125537338515503),(275,1062978719843835950),(276,123709286916303),(277,1504317179809054734),(278,76473708761182023395762382),(279,92918263111726),(282,103916399452206),(283,968387733096554542),(285,113810795978798),(286,9298240006267967332398),(288,139104395567159),(289,113810594652206),(291,136904298930380),(292,1135037413930401981),(298,11208056902),(300,9150427327159079993390),(301,9150517408498549981230),(303,15100747921),(304,824250549150687278),(305,842267148361449518),(308,8670987630975894478894),(310,8855256872089175842838),(319,1396146123604934675),(323,91269196996654),(325,307041472198117595662201962530),(326,129207784562827),(329,9150427313963598282798),(330,11289668611578937106450),(333,100067639189650),(334,1085496716705276046),(338,4026990624),(339,16644489249),(343,247604632505755320172889169930),(344,102816753819802),(350,16980058293),(359,24831107122),(363,842273747042099354),(372,614064203979824693178206986256),(376,16711598166),(377,614054529363309102598229131288),(380,13623975978),(411,1288077325875019802),(424,972895731106496535),(426,16107044897),(433,297135835857889432578000748568),(434,175925887434784),(438,132506990575761),(446,1121528812595175628),(450,247603725516224686323537100806),(454,563003285104230429),(457,12027664488512367419398),(464,1139547611097399374),(469,20106683054462959648310726339823157280),(471,1139540460647653546),(475,11806974655894640771104),(480,64684246671374755394920582),(481,47834058014734),(484,487342842400009478528807588689463179018272),(486,7180771335),(489,132506252411092),(490,58830448975883),(493,132505379938511),(504,503677388511116231226955227608861504798754),(507,436892599731879950),(508,51989713904173907562283144),(512,1139547060267384985),(514,1441182670641324064),(526,12415631392),(531,98967590625448),(532,1058470170803527726),(533,53332220182560),(536,68727597793372),(543,792374110107909430037184716818),(544,1053957225595887754),(546,1135043461646614556),(547,1013429227600077003),(560,1121498023584948377),(561,132505379938449),(562,212942008510136900825406062598),(563,842273747042107549),(568,1522263958689046546),(570,116562259992721),(572,11806758473766678151200),(580,1116992771535577142),(589,139104932561077),(592,1085491219483164841),(601,792357794184438938088222720032),(610,76170222544830296958304288),(628,428),(629,123707608793245),(630,123709555376335),(631,132504976212001),(633,100065222729782),(634,7785300018),(635,1504245711217672239),(642,819754099772031030),(658,1693419988130267224),(659,123705259122711),(661,10551929466763308433433),(662,1288158699936997408),(665,58492969225598849587237278143412977696),(666,114852565094405883485233181),(669,1693419988130267192),(674,128652525052010),(679,129207046365326),(681,76473708756678421285077164),(690,4575283464424284086306),(691,9150666024530091565088),(701,13873563898624420364361),(703,1657386792527921232),(709,131957033337000),(710,12550824083),(717,9335169510566679634091),(729,1288077325875019790),(732,277331515939561726010775109666),(745,8855504637148823773366),(754,1711436585663037500),(777,67707446776686066520481824),(780,544999332492271641),(784,1625818158386462726),(791,131957099724899),(792,1139523969047036075),(795,1693419986251063352),(798,43985767284783),(807,166029410197518),(808,420),(809,7870515857365382719099762496520224),(810,1823976541990764550),(812,424),(818,2147696662),(821,1841990940500246534),(825,263428181326936634102202956220395304184451595774312454),(826,508960090113040416),(827,132506990534801),(829,1751918947952836614),(830,963884133267914886),(833,14315123789751604543522),(838,1747451636638908488),(840,3514655),(842,118211325395022),(848,4612194978516896579613),(849,9298276037810811961432),(850,1666400589724794930),(853,1117015865104793657),(854,8855495585962928758799),(863,3186987),(869,30239724224526),(870,3547439),(872,3186995),(877,413),(881,11141234734),(886,1382623778508455942),(887,1134986279256711183),(895,3547457),(896,7181221926),(897,2028471242300489109506482273075206),(902,15053106169082507141192),(903,3318099),(906,1823983689890152463),(908,1139547061341741210),(909,1751930493898776586),(911,15052993577442286829597),(912,3481935),(913,3514703),(920,1080944184179867760),(922,123159127375905),(924,113648177709822770445975648),(925,3514711),(926,1053965465087115302),(930,1010265462141227400649450840096),(936,3514721),(937,1116972981198831736),(938,15033630753),(940,143617366974359995321851920390),(941,48384350355478),(942,936862535436583047),(945,128657893703713),(948,1117005969499996217),(951,3481963),(954,7785431122),(959,10470228001),(963,1612342547366469679),(965,9298240005718076661856),(968,1441220608355901472),(973,3449191),(977,15033663521),(979,68727597662268),(983,16174415905),(986,15100772385),(993,14020966716625668972576),(1013,1657386792058101839),(1028,16106512419),(1036,1747451634491187234),(1037,8855256872090719346730),(1039,819735405792378934),(1044,134704537428114),(1048,7181254698),(1057,117661704511693),(1061,896344759624742151614636867626),(1065,1819509228529115170),(1066,139100436193426),(1067,102816485294234),(1069,1139513522277163178),(1071,139100771664029),(1100,129205166784558),(1114,43433863675926),(1129,13356136332435391340642),(1136,1085481323139809415),(1137,563003285641101341),(1139,12322934001327489499206),(1141,24025825315),(1143,113813011112078),(1145,1117015860474355808),(1151,157235464585233),(1154,1080963973643624487),(1155,227),(1156,871584748658467005220858331168),(1158,136354475212833),(1159,3481959),(1162,14430150810),(1167,3547423),(1171,114363101986887),(1172,15033565217),(1174,1396182408629731366),(1182,1139513522008596634),(1184,139100771729565),(1186,3449143),(1187,7600878292671192629274),(1189,1540278906820091959),(1190,53332488609809),(1193,1008886590141939808),(1196,13893214362),(1197,3481903),(1200,1135043459364593742),(1201,1117024661197946937),(1202,1116992773615460380),(1209,1080977167783157775),(1211,9150593984536427307062),(1220,1261643),(1224,1080977167783485511),(1225,12618500788002036047954),(1228,1693422187489067064),(1238,1135035759427665981),(1241,15906554061),(1242,128657893646432),(1243,563016481458970684),(1244,7248633898),(1246,1053955569750753322),(1247,9298276038364057927848),(1250,16175014089),(1253,15772278938),(1257,3449203),(1259,14094393491),(1261,1117021357562339383),(1262,1612355194636296230),(1272,1135037413930401964),(1274,13208413754460539117647),(1281,139104865886413),(1283,14429937811),(1284,3416435),(1285,1666400589724663858),(1295,139102583742621),(1296,1139543212648317098),(1298,129206710821018),(1299,139104932765884),(1302,16979501117),(1305,1053955576193826954),(1308,16107307055),(1311,118211057508499),(1315,131953609588783),(1323,128655075074102),(1325,9298001285247925452954),(1326,432),(1327,15053083657681976754216),(1335,819734300642893839),(1342,1441220603993653277),(1356,108816532174566936275124262),(1357,13577312604388730871887),(1358,12987052816778052313120),(1368,963884683359764680),(1370,13208954238649337233506),(1371,130307229155533),(1372,1053959974777635020),(1374,1612355194636222534),(1380,1654931),(1384,1288072926284955665),(1385,139104396075189),(1386,14564368538),(1407,307042983687456028022492430370),(1419,1654811),(1426,139104865845460),(1432,139104865845465),(1440,130305953980587),(1442,1378133375638200343),(1449,842273197286178962),(1452,139104865648749),(1455,139104932552885),(1456,846779546498138282),(1459,16711844042),(1460,15906521293),(1468,103366643761299),(1471,277328793864084120747364335632),(1473,112443752373287389384835154),(1476,14362992845),(1481,1612355193629237289),(1483,9335169523761154588851),(1498,129207784562858),(1502,29922832695026112912244742),(1520,1135030261869445181),(1527,12987016787981905813536),(1530,136355146301539),(1535,1135039612953886892),(1546,75264229273503114548084790),(1550,1139513522210095274),(1555,123323642009942486371598374),(1562,1080994218401956011),(1565,1139547610761617589),(1569,14094393501),(1577,8634085150470546735193),(1580,1135044011470176425),(1583,927841582420713487),(1587,196819762872358),(1598,1135020364117237831),(1603,138554169589859),(1610,123709018415303),(1613,1116991675178483832),(1615,76171477306278364759810248),(1618,12550594707),(1624,1135039055613829232),(1628,111063292403859),(1631,13557522589),(1635,76473708756678421285118124),(1637,2028374673607142817089751238328326),(1640,1139513522210095258),(1642,1053941280395296874),(1654,117659959230487),(1657,132506722099345),(1660,1396163716999208998),(1676,123709421117645),(1685,8634040110076361064586),(1686,129206509330589),(1687,129206576603151),(1693,1121528812259319953),(1724,1116992772810154000),(1727,1135039057962598461),(1739,9334831712004035788945),(1743,1085481323140030609),(1745,8264983604474263158880),(1753,75263491412736369298186390),(1755,594245071879327059109264850984),(1756,15771754635),(1757,1612347497450496047),(1769,9298239962829606887517),(1771,9298240005716868702286),(1776,12281905238),(1782,9335169526509195460789),(1790,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2500204 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159200bc0cd12a5 0x238c454401985da 0x1c02018c89d100e 0x4a01bc8d918fa) (w 0xe2c1b140478616 0x146c28b83a90c66 0x19d45f7810f0fd6 0x1aac4b28a9b11ce)) (q (w 0xedc4b187690292 0x1be43a5877d0e42 0x1e8c00986db0cb2 0x169c42f83c507ae) (w 0x241c113823d0b4a 0x61a02ac01302fa 0x1540be890704d2 0x241c21440558026))) (q (q (w 0x215202bc01307ae 0xc9a030c0130b1a 0x8f40308321046a 0x1894009817d120e) (w 0x174c592405580aa 0x18a44ac891500c7 0x8dc03140658026 0x196c2a981af0c36)) (q (w 0x63c10c831d027e 0xce457f40638026 0x1b619e80d707ce 0x154314806300c9) (w 0x7242e9866080cb 0xd344a0850f12b2 0x1c7a038c013027a 0x1ce5f7840700f2)))) (q (q (q (w 0x245403fcb591371 0x186c101807e8107 0x20c18e865b0aa6 0x30a03fc0130406) (w 0x21a44608739145a 0x184a041c7970df2 0x20c03f80290322 0x1fe32381650db6)) (q (w 0x25042878b41172d 0x4c09e834d197e 0x154032807e810b 0x212032c0130432) (w 0x15403287a300e2 0x277408080d880cb 0xb9413e886f0f8a 0x1b6c37c847912c6))) (q (q (w 0x96c3d18659121e 0xbb466540718026 0xca415280c304f6 0x156c2d683af16c2) (w 0x4c36d86f90b4e 0x227c3b483aa80ff 0x1fc2bf8a9b04f6 0x2af44758091003a)) (q (w 0x1b6c3be857713ba 0x154432c876f121e 0x215460e8c9a803b 0x23fc14987d90366) (w 0x9644538127027e 0x247c00e801310b6 0x133410d401d94ba 0x2e4c54e801f067a))))) (q (q (q (q (w 0x204c4b1862f0186 0x20f446488a511b6 0x1be4041801d10e2 0x196448786db0e96) (w 0x217c3d1864702ca 0x19442f80710026 0x6ba00ec01300aa 0xe0c2108a3f012e)) (q (w 0x154406b8abd078a 0x63c1018659121e 0x77446f401f8026 0x7e44ed899880cb) (w 0x1e5c43788d711b2 0x7c03240718db6 0x16bc6db401f8406 0x26e43c88b93067e))) (q (q (w 0x18bc06184cd09a6 0x1a8c45f88db11ba 0x18a4038801f10e2 0x196448786db0df2) (w 0x1ca00fc2a70406 0x2af42ad8875108a 0x26e40ee884b01ae 0x247c36d874b0aa2)) (q (w 0x19643b7890f14ba 0x100c03c4073811e 0x18bc3a2838d01ae 0x20f446488a511ba) (w 0x1b6c3a5807310e2 0x236a03cca5d123e 0xb2c0b7407f80ca 0xb942a889dd01ce)))) (q (q (q (w 0x196448788751152 0x1dd2041c1dd008e 0x3e4041862f1962 0x111409e850f08d2) (w 0x1fc32889d300f2 0x26e203cc01300e2 0x27d41aa40838f16 0x20c03c80d30e6a)) (q (w 0x80c00f807100fe 0x6c200fc659121e 0xca41908b7902fe 0x243c36d86f90966) (w 0x7c12d80710cb2 0x74314805300aa 0x258c23c40798026 0x1be4314805300f2))) (q (q (w 0x7402a801f0db6 0x1f410940798026 0xd04461807304f6 0x11141678161067a) (w 0x2d8409e8281053e 0x12cc19483250642 0x297448f86db0df2 0x19444e986590e42)) (q (w 0x4c0238071003e 0x34c4fa873480e7 0x1c432c890f00e6 0x4f4350844480e7) (w 0x243445388c111be 0x4c00f807304b2 0x2d4c09e8d7e80e7 0x2446d83550186)))))) (q (q (q (q (q (w 0x7c03c807310e2 0x15436d86f9003a 0x2c5c19b401d8026 0x20c40ee83c510ea) (w 0x1c6c3c6401f8052 0x49c23486651706 0x35c1e285110a16 0x2fbc03e8551090a)) (q (w 0x21d442288a90cea 0x297448f86db0e96 0x19444e986590e42 0x40c193407383ba) (w 0x143a03cc01310ae 0x49c3ad8c53007e 0x247c437833701ea 0x1e8c311802914ba))) (q (q (w 0xfe0098219084e 0x23bc288806b03ed 0x297448f8831078a 0x144101803f0f46) (w 0x2e242e98c3b143e 0x4c00e80550c46 0x48c1cb83c0807f 0xf40c9841f024a)) (q (w 0x36ca01ec37708ea 0xf40848c43005a 0x144423083cf0326 0x1d6c03584bb18a6) (w 0x188c01480f50b66 0x86452e891f027a 0x56201ec01310de 0x26b4408838d0a3a)))) (q (q (q (w 0x235446c8545007a 0x7a01ec6db0f4a 0x144200fca5d123e 0x80c09e805185f2) (w 0x188c00f407d8026 0x4a433d40898406 0x51c1ea80110ca6 0x1cc44098dd31afe)) (q (w 0x20f446488dd0c5e 0x1e9437c80890012 0x4c03e818f0db6 0xfc00e8055007a) (w 0xf604188bc8013 0xd543b181dd0119 0x15401f803d0012 0xd1c00940098406))) (q (q (w 0x20e1a28012807f 0x4a044c17d0025 0x4fc009408f8282 0x2a609e80128123) (w 0x4a065c31f0025 0xd3400940d58646 0x386193801281b3 0xa52072c047042d)) (q (w 0x86400940e7808e 0x3de0c7801281df 0x4a07dc2990025 0xd2c00940ff8636) (w 0x41e1a480128207 0x4a085c31d0025 0x275c009410d96be 0x4560d580128227))))) (q (q (q (q (w 0x4a08cc0471689 0x217c009411b9886 0x4961588012823b 0x4a094ccb90025) (w 0x76c009412d99a2 0x4c60f08012825f 0x4a09bcda30025 0x844009413b841a)) (q (w 0x4fe52d8012827b 0x4a0a0c2150025 0x88c0094143997e 0x5266528012828f) (w 0x4a0a5c4670025 0x4cc0094151844a 0x54e69680128267 0x4a005c00b0025))) (q (q (w 0xb5c00940c7818e 0x5662e9801282af 0x4a0adca070025 0x2d4c009415d9282) (w 0x58610f801282bf 0x1d620b2c4eb0025 0x8f40094169808e 0x8e011801282e7)) (q (w 0x4a0bec2590025 0x22c009417f90ae 0x60612d80128117 0x4a0c2c2630025) (w 0x9a4009418f837a 0x64e6fe80128323 0x4a0cbc8990025 0x11c21f4013927a)))) (q (q (q (w 0x51602381448333 0x22c2023c0470129 0x20e445185330c46 0x1b6c3a588bd11aa) (w 0x13a439d86590e42 0x256004801d00aa 0x154406b83c516cd 0x15402080950406)) (q (w 0xf140a141a5803a 0x2dfa0d5c0d70287 0x29f43e1894d05c2 0x16c40d588131ba6) (w 0x229446e862f1372 0x1cc438883d1192 0xf436d87a50df2 0x18ac02a8095034a))) (q (q (w 0x260048203003a 0x1d8c3d181431061 0x2602a82030012 0x16cc01ec4f310e1) (w 0xa40d1806b0202 0x1ce52e891f0c46 0x130425e83c910c9 0x1b6c3a58613066e)) (q (w 0x243c3908a5d123e 0x256274873b0cb2 0x2e405d8a570c01 0x254178414381d6) (w 0x1e8c0398079024e 0xcdc1784073823a 0x297448f8869012b 0x1cc04a8870834b))))))) (q (q (q (q (q (q (w 0x49c52e891f034a 0x1ce08e87a300f2 0x5fc07082010235 0x1ac0d140958152) (w 0x1474082417f8b66 0x21a443a886f1002 0x254311802902fe 0x297448f86db0f4a)) (q (w 0x15400e800900e6 0x204435088a2812b 0x1544469410591b2 0x1d8c3d1808d0152) (w 0x24039809506aa 0x15432c876f003a 0x7633a80308013 0xb6a018c6270045))) (q (q (w 0xa9428982dd005a 0x35c0e58329078a 0x23cc4da873d01aa 0x2740c98091117a) (w 0x80c0058031030a 0x189c695407381ee 0x27400280f7012b 0x6ae66382da834b)) (q (w 0x42c0d580df0cc9 0x3bc0d281270196 0x1920d5c09d0306 0x7408280350a6a) (w 0x6940548627088a 0x2c36d87a50356 0x189c455401d8406 0x243c01ac8bd13ea)))) (q (q (q (w 0x74460889d0cb2 0x24005805500e6 0x5c04880e0803b 0x9c0c080310326) (w 0x1ce035816a80cb 0x49c0c68a5d123e 0xc0028183012a 0xd444e4105813a)) (q (w 0x196448781051182 0x2400e80650016 0x76004862500aa 0x57406a80b30119) (w 0x24343d180a90016 0x1cd41018064806b 0xa042a889f502de 0x1d8c005890d006a))) (q (q (w 0x196448787a30152 0x154004801d01a6 0x18a2004c0090c4a 0x18a200ec18502b6) (w 0x14441e78109122a 0x2400e809711c2 0x15635582a4806b 0x25dc261894b114d)) (q (w 0x28ca046c0291326 0x2ce07b80891406 0x16242888c9f0211 0x11cc0418427018e) (w 0x35405980890a1e 0x12242fd4105831e 0x26fa0adca5710ea 0x6fc1ab415d8112))))) (q (q (q (q (w 0x234059810502ba 0x143c23484e90e76 0x3541948055006a 0x199201ac009031e) (w 0x108c21584bb06a2 0xe6c084841f08e6 0x23843148097046e 0x152046c009012e)) (q (w 0x1c6f6808d17c2 0x63c04b823b11c2 0x118c05740078012 0x1da403580771af2) (w 0x1b6c37c836502d6 0x1eea03bca5d123e 0x86c13c81f305d2 0x8e40bb89090a2e))) (q (q (w 0x155c52b819d07f2 0xb0c07c85fb0242 0x196c15e84690c06 0x169c25c8021137a) (w 0x19740e289c50dc6 0x274c36d874b0406 0x1dc1cc83a30ca2 0x1a46f683770c52)) (q (w 0x42c003818f1406 0x3dc04881af0112 0x1cc00481270152 0x1e0938a5d123e) (w 0x109c034c073045d 0x297448f818f000e 0x49c07b8091035e 0x297448f8068800f)))) (q (q (q (w 0x240c78007137e 0x49c07b8091035e 0x2e4c03640078112 0x15440589b914fa) (w 0x20bc45e86ab136a 0x243c00388691182 0x2a436d86590df2 0x80c00485db006a)) (q (w 0x210c08440078112 0xd604b83db11c2 0x61402ac0cf0225 0x26d40b74069800e) (w 0x6fc017406d917a 0x321a017c0050536 0x18040178bf50c0a 0x11a432884f513a6))) (q (q (w 0x2240c780690a1e 0x1e00380cb0502 0x1e2017c05502bd 0x51a003c0070262) (w 0xa9c003402f805e 0xbe044802e800f 0xdf202ac0890262 0x1a64ac815515aa)) (q (w 0x47c03bc4c50e79 0x23604182bf033e 0x4840d0814d0989 0x35414082b500da) (w 0x79c0158021011a 0x190420986e30396 0x109c21185110aea 0x63c62c85ed0bd6)))))) (q (q (q (q (q (w 0x1e410180930c46 0xdec56a89f100ce 0x188c0c78069002a 0x1c049802700aa) (w 0x48c03b40158012 0x19040e58021033e 0x90c21185750c7e 0x24c2f685eb038a)) (q (w 0xd41bd8a2713e2 0x188c0c7810b035e 0x9c003800900aa 0x4c400a80910152) (w 0x240498929002a 0x2b241f98ab8802b 0x4b400685870bd6 0x26cc08440218c46))) (q (q (w 0x31c110858506da 0x11dc010800518b2 0x454695850f019e 0x24010c18f0c46) (w 0xae02a8015000e 0x207c1c58255050d 0x251c19b886f10ca 0x24401aca5d123e)) (q (w 0xa40158127011e 0x15400a80070c46 0x1e8c05480208057 0x1c02a80150056) (w 0x241c0c840078012 0x22f200ac089030e 0x2b2406683c51062 0x340bd86e30116)))) (q (q (q (w 0x80c0c98015025a 0x189403281af01de 0x1bb2010c0270062 0xa9408c803901e6) (w 0x1b43e788ab014a 0x33441788bd136a 0x1bc371806b0116 0x26fa015c6250062)) (q (w 0xca4101802b02f6 0x189c01080b50276 0x1940778027035e 0x2431280150062) (w 0x4040fe4021800e 0x843d189290266 0x8600380310276 0x2cc015c157030d))) (q (q (w 0x5ec16d40398c4a 0x3ec0a489bf0316 0x3dc02ac6271a56 0xe4312801501de) (w 0x26d435288c280cb 0x3840c382610502 0x274c01c806502fa 0x8400a86250ca2)) (q (w 0x1b8a004c0070012 0x6140c1801580e6 0x2a43d181270372 0x240488a5d123e) (w 0x5c3a94007800e 0x12cc06188708013 0x860ee8874802f 0x1c6c056876103dd))))) (q (q (q (q (w 0x1966eb89bc8073 0x4ba033c5511569 0x34aa034c00d0206 0x41c213406d800a) (w 0x1e2037c14b0106 0x174287401d803a 0x1c3148511088e 0x1e62cd851080ef)) (q (w 0x354140855102dd 0x1c403f80170652 0x1e436d86f90406 0x224695850f08e6) (w 0x1403b811502be 0x11cc25783d3003a 0x4540448d2b0a1e 0x1dc00e800502be))) (q (q (w 0x1d740844005800e 0x11042a140178452 0x7ec371401d8a22 0x56203bcbff137e) (w 0x22432e80631366 0x8443840638216 0x17425c402190de 0x149c01484e70736)) (q (w 0x1a4433280df066e 0x18c02ec02109d2 0x49c0038091030a 0x18e0448203000a) (w 0x1e604b839b083d 0x18a403c80910309 0x140038063089a 0x31430c8bf480c7)))) (q (q (q (w 0x12ec05184e70bf6 0x26cc5b48ab708d2 0x196c32e860302b2 0x1f5203cc65113a6) (w 0x97c37787d703ba 0x5ac3328ad10a4e 0x8403284e90d22 0x1ac03b406580f2)) (q (w 0x8b4274869102d6 0x49c00380650c52 0x1408580ef0406 0x68a031c08900c6) (w 0x49c274869100e6 0x4c2002c063000a 0x97c67640638112 0xa409389470cca))) (q (q (w 0x16153800480cb 0x5ca039c0a90f69 0x13b2030c14700c2 0x7fc2c540418082) (w 0x20a424886450242 0x5c1bb850f005a 0x188c68c8247030a 0x5e0778461000e)) (q (w 0x5c053801f0a89 0x80c01085b300d6 0x10401484e90d22 0x1843118d19048e) (w 0x5e003825f120e 0x1a4400b817f0079 0x97c311802909d2 0x150a00bc005000e)))))))) (q (q (q (q (q (q (q (w 0x188c68c8247089e 0x151446a401f800e 0x68c00f819b00fa 0x13a4348816d00d6) (w 0x33b44838061013e 0x140038623002e 0x13944c98028802f 0x11a400e801f8976)) (q (w 0x454274873b0a1e 0x1400b890700c2 0x5e40024017800e 0x7c1e9403d800e) (w 0x13a423484770e76 0xf4017850f1a56 0x1408a80170c46 0x1740c24017800e))) (q (q (w 0x5c04881270406 0x188c68c82470082 0x6e4003800500ae 0x19200fc0170122) (w 0x1400b801f0c46 0x5e401a401f800e 0x7c03186230052 0x5c0938091011e)) (q (w 0x140f28007000a 0x36e40c94005800e 0x1c0128197028e 0xb6a00bc063000a) (w 0x46c0bd802d083a 0x64c09d832900de 0x7e0028031004e 0x9628784771649)))) (q (q (q (w 0x8a40848c95083d 0x34416d8477032a 0x3840c286271a32 0x49400380270326) (w 0x14018813b057e 0x5b403586e2805b 0x1401680df05b2 0x346461a8025027e)) (q (w 0x189c2748691000e 0x9c0c980e1030a 0x5c00f80050062 0x7c0b8814e803f) (w 0x7e00280070c4a 0xfc03484770941 0x9242f640258a1e 0x38468c8185004a))) (q (q (w 0x9c09d81930c4e 0x1c22680050062 0xb63128004804b 0x7e00b8025003d) (w 0x2cc2012c6270009 0x1c288801d1682 0x26dc3ea402f81ee 0x43c12f82f30fb6)) (q (w 0x76281801c806b 0xd400e83751571 0xb6c0bd8427053e 0xb740f8827704fa) (w 0x2c1628007054a 0x5240c980ef004a 0x3dc287818508ee 0xbc002813b0652))))) (q (q (q (q (w 0x5c40b287b48017 0x5c00f80070016 0x7c01280f700da 0x1640d1400b802e) (w 0x38407d85111a56 0x5c00f80250016 0x2e0028625000a 0x7600b801f005d)) (q (w 0x3dc07780550009 0x5c00f800b003a 0x2e01680050056 0x6140c180730029) (w 0x2c09380070122 0x4c400284e90d22 0x4c3da40058016 0x24404781ba800f))) (q (q (w 0x1e00387a28017 0x36400385670009 0x18c2003c32901fe 0xa6c1008129144a) (w 0x159a003c00701aa 0x9142a940138652 0x1e8a009c0130cba 0x5c40b1805f1b2e)) (q (w 0x1e00280070026 0x1e0038a390009 0x114138881b1149 0x4e1018005120e) (w 0x1c200ac2710221 0x1c101801300a2 0x2940a2816a800f 0x143c10080e08027)))) (q (q (q (w 0x9c40024007800e 0x1a443568012802f 0x14438883d09d2 0x3f200ec58f002e) (w 0x9ac0a180f10672 0xfc4023826d054a 0x2824487828b04ce 0x235409a86590e02)) (q (w 0x21c4482801d0c5e 0x191c00b883d1192 0x7e003862b000a 0x9614282df0599) (w 0x163c009804512e5 0x324055402b907a 0xac016c62f04ce 0x1a444878945004a))) (q (q (w 0x241427486590ca2 0x20f4464887111ba 0x14483801f04e2 0x16a003c0070c56) (w 0x14c3d1801f81b2 0xae0f281710eaa 0x12017c20301c1 0x5c1aa403583a6)) (q (w 0xf638c8007800e 0x214c49682910e29 0x10641c88d7118a 0xf141458421104d) (w 0x4e406b83830ab2 0x21c02085510e02 0x251401286cb00d6 0x156407e40418ca2)))))) (q (q (q (q (q (w 0x50c078826b0272 0x13a434880a50026 0x19444a2802513a6 0x104023c251034e) (w 0x1432380350083 0xca400c8364806b 0x35c2d383e70cba 0x1b6c37c86471372)) (q (w 0x1b4c0cc85fc8033 0x3f400084650c12 0x50c00d838b00a3 0x94467980a510ca) (w 0x19444e986db0df2 0x83c40e826f0f8a 0x15f42ba857310de 0x295c435824f0ade))) (q (q (w 0x21bc00c8659121e 0xd440e8a5710e6 0x1c01e8019800a 0x335469d88a2806b) (w 0x19dc3df403d8faa 0x156414585a7104e 0xf46dd87011372 0x74c365808700ea)) (q (w 0x196448781d3008e 0x36a01ec6470482 0x35c0ea83e70cf6 0x19644ad82571372) (w 0x2a641c78620808f 0x99c023824f0e02 0x21c05b83d504d6 0x21bc1d08175116a)))) (q (q (q (w 0xf440e80a314ae 0x243c31586470bb6 0xd408b803d8cb2 0xd60038907000a) (w 0x206202ac9cb18bd 0x94168807b0e36 0x211446882e50026 0x2514274869111be)) (q (w 0x4a02bc1d30ca2 0x256c27486910c9e 0x1c6c16840138cb2 0x227c41380251032) (w 0x21c32889450ed2 0x4c0e989cb00f6 0x1da2012c0050b1e 0x13c29d84f7144a))) (q (q (w 0x21ac0e685690ad6 0x134072405990e6 0x11a402c805b84ae 0x1b4407384f50bfa) (w 0x2dc13388190d7e 0x20742c780a502d6 0x13a4391869110d6 0x19644ad86db0f2e)) (q (w 0x16602a865113a6 0x122436d86f90f22 0x14012887510e6 0xabc0584025806a) (w 0x2e4c145820f040e 0x234446c85510e02 0x59c32c890f108a 0x176328894503a6))))) (q (q (q (q (w 0x19545c985590369 0x83c10385511b76 0x1b2c009814301e2 0x243c4ad80a50c9e) (w 0x74c0b389d30cb2 0x309a02fc651128a 0x3c40f9820f0cd6 0x274c05286cb0286)) (q (w 0x243c0e9856f0ca2 0x156429d40618cb2 0x1e5c0a182e501c6 0x181432889d30db6) (w 0x1144493405f80be 0xb340d4805e80c7 0x251402e82e505a2 0x229a02ec1d30ca2))) (q (q (w 0xe0c0358087043a 0x9bc3c380610fb2 0x1744208bf511ae 0x17632c890f0bb6) (w 0x12c1c2405f800a 0x26e406b83cd0b62 0xfbc381404b8d96 0x5a415187a70bca)) (q (w 0x6c38040658182 0x5ac1ea806503aa 0x1e942748691014a 0x15ec32889d30bfa) (w 0x1b6c3cb8659121e 0xa8c38687a680cb 0x2840b4866b10d2 0x1ac040807b18be)))) (q (q (q (w 0x17f42bd80c100ca 0x295c439848910de 0x2074435815b10ea 0x1e5c48789d300be) (w 0x9436d86590ca2 0x9601a8007000a 0x25140e9809b05a5 0x33e2034c0050ca2)) (q (w 0x2a641d4839303ea 0x1b60e987870ade 0x2062037c0dd05e1 0x1d94389806d0aae) (w 0x176c38a866b0cf6 0x21c03d80810c56 0xa14148858f0026 0x251432c890f00d2))) (q (q (w 0x1a40d480050ca2 0x182038c007004a 0x256c32780130aa2 0x18c03740618cb2) (w 0x1b42a885f90faa 0x1c5433587650e26 0x26c03481a90522 0x1964487862b0bb6)) (q (w 0x2040358651128a 0x1403a807b010e 0x7b407e804a80c7 0xb4416980bd0542) (w 0x1c041d480390cca 0x227c41385511b76 0x1ec03188a31152 0x74c0308081010e))))))) (q (q (q (q (q (q (w 0x1964487862b0bb6 0xe60028651128a 0x1c012803500e2 0xe1c00d86728097) (w 0x108c22f863d10d2 0x2940b580b70bde 0x13a43a887230d22 0x2074435826f0f8a)) (q (w 0x1f1469d886518be 0x5842828c1504de 0x46420240638bb6 0x8c40e6860d0bfa) (w 0x274c36d86f910d6 0x75400086d30ca2 0x31642824001903a 0x7cc3358a5e80d3))) (q (q (w 0x1c0409c801b0752 0x1c4000806880e3 0x2940b5814307aa 0x21d440e862b0bb6) (w 0x19444e984e90d22 0x19a000c86f14ae 0x1ac62f8a6f08a2 0x18c437800100cf)) (q (w 0x12c43a8659121e 0x241c0028035004a 0xbc3654001800e 0x1ebc10e84ee804b) (w 0x1b42fc806f0706 0x1c5433587650e26 0x1ac040808700f6 0xa44153862b004a)))) (q (q (q (w 0x251416981a90502 0x74c32c8651121e 0x62407a85db000a 0x6003800101a6) (w 0x52003c3a90159 0x2372012c03f0936 0x9c441e88c9005a 0x74c01280150c56)) (q (w 0x291c32c890f053e 0x560008005003a 0x1c5438d82910091 0x209c44f88531032) (w 0x2514000829f1396 0x4c03d80870ca2 0x9fa00ec0050b1e 0xf0c014402581d6))) (q (q (w 0x20040a988650c46 0x140e6812b009e 0x5ac05b805b10d6 0x13a4348858f014a) (w 0x154002865912b6 0xa7c40c82670d7e 0x74435881d0002 0xa7c02c402d800a)) (q (w 0xb443a8489000a 0x4569801d0002 0x15d45ff401d802a 0x9ac1338bbd0ade) (w 0x94030808100f6 0x243c2ed829f0386 0x74c32889450cb2 0x54000805f0c56))))) (q (q (q (q (w 0x102012c005003a 0x74c0128647021a 0x96002801d0002 0x21bc32c890f00cd) (w 0x1c413381cc805b 0x20742ed829f0c56 0x1224032402f90d6 0xf54017887302b6)) (q (w 0xb4052816b0286 0x274c274869110ea 0x295c435881d0ca2 0x6c2b9402d90de) (w 0x50c1ea8655039a 0x13a434880a502d6 0x19444e98659121e 0x9441458572805f))) (q (q (w 0x99c429802f04a6 0x295c437802d0c8e 0x243c012881d10d6 0x1400a801d0cb2) (w 0x33e2000c001053e 0x74c328894506c2 0x40c480d3000a 0x1f4407187d88003)) (q (w 0x15c14e80750f7e 0x163c009806b0136 0x56002866501d6 0x227c41380e30d29) (w 0x3ac01480151152 0x5d4009866501ea 0x163c0008127000a 0x1144697816a8027)))) (q (q (q (w 0x13a443287c50d22 0x14009817504de 0x25ca009c001024e 0x5ac022801584e2) (w 0x1a440008127120e 0x4e002801309d2 0x28842df810b0cb9 0xa2012c907003b)) (q (w 0x1ac33280f50a9e 0x49c274869102d6 0x1a440b580150002 0x49c002802509d2) (w 0x21c200ac0130002 0x40098025002e 0x1c2b74013802a 0x243c41e862f0f0e))) (q (q (w 0x172003c1d30cb2 0x5600280130072 0x54003c271000d 0x5d4332816b00f6) (w 0x13a43488001024e 0x1c0200ac0050026 0x43401e40258516 0x1c0e986470082)) (q (w 0x19940ba816b00f6 0x1452e891f024e 0x1e0098001002a 0x9c443881550031) (w 0x49c0ba88650146 0x1c00980050002 0x661288020802b 0x5400c84511569)))))) (q (q (q (q (q (w 0x5ac3e2886500d6 0x1c52b804302ea 0x2974328891f0f36 0x140008013024e) (w 0x4e042811c800f 0xd9200ac627000d 0x1a00cc2ed0672 0x3b407440218c4a)) (q (w 0x22cc052816b1322 0x20241388973114a 0x1427486910e46 0x18da014c0150b1e) (w 0x1a0c34682ed099a 0x2741ea80110cf6 0x9ac05b8a9d0c5e 0x5d43a8879704ce))) (q (q (w 0x13a436d83f7014a 0x22fc46a802111b6 0x232441e8973114a 0xa40028007002e) (w 0x189c29588b28023 0xa6002825f0fea 0xa2016c0650ee9 0x22942748a390d22)) (q (w 0x140038011002e 0x11c12780708023 0x193c05b855107aa 0x3a2014ca5d0d9a) (w 0x39412b402f8716 0x2fc05e8a0a806b 0x274c33280a501c6 0x2ec27a40398ca2)))) (q (q (q (w 0x7438c403d8172 0x3cc076803a803b 0xe2c45a817509d2 0x744228627116e) (w 0x163c0028907010e 0xec00e88a88077 0x241c0108011000e 0x235c1338028803b)) (q (w 0xa60438175116a 0x54406680030129 0x1c02001c175024e 0x11c0e680fd071e) (w 0xf5400c826704d6 0x22e445e89b51016 0x193c37f80130006 0x2dc52e86cd010e))) (q (q (w 0xe01488b502ea 0x12341e2822b0a85 0x8b42878ab90a22 0x13a439180031406) (w 0x176c0ba8127010e 0xe3c0284003800a 0x11c1278701006e 0x1544133826b07aa)) (q (w 0xa400188d111b2 0x22d40ba864f016e 0x1bfc2ed82c5010e 0x19444e98a5d0d9a) (w 0x182407e4003800a 0x1c04140801b0bfa 0x11c101824f01c2 0x2dc1ea826704d6))))) (q (q (q (q (w 0x1a44052816b024e 0x154432889d309d2 0x94412980248027 0x209c45388a30026) (w 0x1c00e8003113e 0x8400280110bb6 0x4e05b802e8007 0x14043858f1bc2)) (q (w 0x1b3432784e90e46 0x297404388b502ea 0x16e42184019800a 0x282c23883710902) (w 0x206438786d101ce 0x193c133826b10a6 0x6e37f87910d9a 0x4c00d86271159))) (q (q (w 0x274c2748723058a 0x1b34043864f0ca2 0x22d40ba80b714ba 0x73435f80348027) (w 0x1b3432782671032 0x176c0098018803b 0x1492009c58f000a 0x282c2fe849d0ad2)) (q (w 0x1b4400d825701ce 0x5ac00e8819009a 0x1e5c36684e90d22 0x1e4432889d30db6) (w 0xe401e8a5d0dfe 0xe401e80e30033 0x227c41388a712c2 0x176c162858f0026)))) (q (q (q (w 0xa92009c647000a 0xcec36a85fd0232 0x7540e686550c1a 0x2fd41ea826700e2) (w 0x19444e988cd11ae 0x297436680870c9e 0x6e45a8175016e 0x193c00c85510059)) (q (w 0x663028a5d0d9a 0x319c1ea81d502d1 0x15642ab88c5059e 0x2dc00d87910032) (w 0x21c45a81750c9e 0x1e6c52e86cd0dfe 0x38a00dc65113a6 0x258400c8039007a))) (q (q (w 0x6c44f8827114e 0x8400186470026 0x176c00382c5000a 0x64c0a040038022) (w 0xca008c005004e 0xc0188003002e 0x367c0064013800e 0x4a4228813d1562)) (q (w 0x19f40d780990122 0x141eb852d176a 0x189c146802302c2 0x13a434889070026) (w 0xc22006c0070006 0x37c00782db04be 0x10c0d681b70012 0x49c048800b0cca))))))))) (q (q (q (w 0x1401380110326 0x5401184e90d22 0x840018007001a 0xac05487a28007) (w 0x2a400f400783ca 0x10040b2877e8013 0x1d52005c00302e2 0x5c400587a30012)) (q (w 0xc003800300a6 0x21c4c483c2800f 0x34c3d187350152 0x1400187b50013) (w 0xc0b8800902ca 0x77c0084005800a 0x2a44838001008a 0x1c00280030f46))) (q (q (w 0x59400187b5000f 0x1e003800302e2 0xc3d180a90001 0x4dc4e580108003) (w 0x1e8c312890d019a 0xc002800103be 0x5c43d784510a92 0x280070006)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h24 h31 h32 h51 h55 h57 h59 h61 h79 h95 h96 h97 h109 h110 h111 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u115 := (R u51 Z2594 51)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3944,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1021 u88 88),Z1959,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R u15 Z317 15),Z4058,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1235,(R u34 Z2122 34),Z3321⟩,⟨Z547,(R Z1441 u96 96),Z2272,Z3620⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2665,Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3985,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1063,(R (R Z2010 u111 111) u119 119),(R Z3015 u121 121)⟩,⟨⟨Z380,Z4107,Z380,Z380⟩,(R u18 Z1290 18),Z2181,Z3456⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),(R Z2351 u45 45),Z3684⟩,⟨(R (R Z828 u79 79) u96 96),(R (R Z1796 u97 97) u115 115),(R (R Z2750 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4013,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),Z2039,(R u123 Z3106 123)⟩,⟨⟨(R u1 Z426 1),Z4139,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1332 82),Z2228,Z3521⟩,⟨(R u109 Z664 109),(R u32 Z1516 32),Z2479,Z3732⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),Z2782,Z3899⟩⟩,⟨⟨⟨Z275,Z4034,Z275,Z275⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2058,(R (R Z3229 u110 110) u128 128)⟩,⟨(R u15 Z513 15),(R u32 Z1399 32),Z2253,Z3577⟩,⟨(R u15 Z735 15),(R u32 (R u24 Z1623 24) 32),(R u98 (R u82 Z2583 82) 98),Z3793⟩,⟨Z960,Z1905,(R u24 Z2875 24),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3950,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1032,(R Z1979 u55 55),(R u57 Z2969 57)⟩,⟨⟨Z323,Z4064,Z323,Z323⟩,(R u57 Z1242 57),(R u34 Z2132 34),Z3328⟩,⟨(R Z561 u79 79),(R Z1446 u96 96),(R u109 Z2320 109),Z3637⟩,⟨(R u32 Z791 32),(R u51 Z1754 51),Z2692,Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1070,Z2016,(R u123 (R (R Z3068 u115 115) u121 121) 123)⟩,⟨⟨(R Z400 u88 88),Z4113,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u18 Z1302 18),(R Z2195 u59 59),Z3464⟩,⟨(R u15 Z619 15),Z1500,(R u63 (R u15 Z2392 15) 63),Z3690⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2755,Z3875⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4017,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),Z2043,Z3194⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1344,Z2232,Z3539⟩,⟨Z695,Z1534,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3756⟩,⟨(R u82 (R Z916 u66 66) 82),Z1868,Z2789,Z3904⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4041,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u24 Z1186 24),Z2064,(R u63 Z3266 63)⟩,⟨Z522,Z1404,Z2257,Z3589⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 (R u1 Z1666 1) 34),(R u51 Z2598 51),Z3801⟩,⟨Z970,(R u34 Z1916 34),(R (R Z2906 u119 119) u128 128),Z3928⟩⟩⟩,⟨⟨⟨⟨Z88,Z3956,Z88,Z88⟩,Z1043,Z1985,Z2978⟩,⟨⟨Z333,Z4088,Z333,Z333⟩,(R u57 Z1251 57),(R u98 Z2152 98),Z3337⟩,⟨Z592,Z1464,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3644⟩,⟨(R u32 Z797 32),(R u51 Z1766 51),Z2710,Z3848⟩⟩,⟨⟨⟨Z139,Z4000,Z139,Z139⟩,Z1076,Z2021,Z3087⟩,⟨⟨(R Z404 u88 88),Z4119,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u82 Z1316 82),(R u123 Z2204 123),Z3489⟩,⟨(R u15 Z632 15),(R u32 Z1504 32),Z2435,Z3704⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),Z2762,Z3882⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4023,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u24 Z1132 24),Z2047,(R Z3200 u61 61)⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,(R (R Z1366 u31 31) u59 59),Z2239,Z3553⟩,⟨(R Z720 u110 110),Z1546,(R u57 (R u51 Z2499 51) 57),Z3762⟩,⟨Z934,Z1881,Z2799,Z3910⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4046,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u32 (R u24 Z1191 24) 32),(R Z2086 u45 45),(R u63 Z3270 63)⟩,⟨(R u15 Z529 15),(R u32 Z1413 32),Z2262,Z3595⟩,⟨Z777,(R u34 Z1723 34),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3809⟩,⟨(R u24 (R u18 Z981 18) 24),(R u98 Z1932 98),(R (R Z2911 u88 88) u128 128),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3981,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,(R (R Z2005 u111 111) u119 119),Z3004⟩,⟨⟨(R Z347 u79 79),Z4101,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1273,Z2170,Z3424⟩,⟨Z607,(R (R Z1473 u31 31) u61 61),Z2343,Z3670⟩,⟨Z821,Z1781,(R (R Z2726 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨Z176,Z4007,Z176,Z176⟩,(R u24 (R u18 Z1087 18) 24),Z2029,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4133,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1325 82),(R Z2218 u111 111),Z3496⟩,⟨Z652,(R u32 Z1512 32),Z2456,Z3721⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),Z2776,Z3886⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4029,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1167,Z2054,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z498,Z4161,Z498,Z498⟩,(R u123 Z1387 123),Z2245,Z3564⟩,⟨(R u15 Z725 15),(R u32 (R u24 Z1617 24) 32),(R u34 (R u18 Z2557 18) 34),Z3786⟩,⟨Z938,(R u109 Z1893 109),Z2805,Z3916⟩⟩,⟨⟨⟨Z310,Z4053,Z310,Z310⟩,(R u32 (R u24 Z1199 24) 32),(R u109 Z2103 109),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z536,Z1429,Z2268,Z3614⟩,⟨(R u15 Z781 15),(R u98 Z1737 98),(R u51 Z2653 51),Z3817⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R u57 Z2932 57),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3945,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z1962,Z2965⟩,⟨⟨(R u15 Z318 15),Z4060,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1236,(R u34 Z2125 34),Z3323⟩,⟨Z548,(R Z1442 u96 96),Z2273,Z3632⟩,⟨(R u15 Z786 15),Z1746,Z2673,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3986,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1064,Z2011,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z383,Z4109,Z383,Z383⟩,(R u18 Z1293 18),Z2185,Z3460⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),(R Z2354 u45 45),Z3686⟩,⟨Z830,Z1799,(R Z2751 u125 125),Z3868⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4014,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),Z2040,Z3111⟩,⟨⟨(R u65 Z441 65),Z4140,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1334 82),Z2229,Z3522⟩,⟨(R Z665 u79 79),Z1525,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3745⟩,⟨(R u82 Z910 82),Z1850,Z2783,Z3900⟩⟩,⟨⟨⟨Z287,Z4036,Z287,Z287⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2059,(R u63 Z3235 63)⟩,⟨(R u15 Z517 15),(R u32 Z1400 32),Z2254,Z3578⟩,⟨(R u15 Z737 15),(R u32 (R u24 Z1624 24) 32),(R u98 (R u82 Z2586 82) 98),Z3797⟩,⟨(R Z965 u115 115),(R u34 Z1906 34),(R u24 Z2878 24),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3952,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1037,(R Z1982 u55 55),(R u57 Z2971 57)⟩,⟨⟨Z329,Z4079,Z329,Z329⟩,(R u57 Z1245 57),(R u34 Z2134 34),Z3331⟩,⟨(R Z563 u79 79),Z1447,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3639⟩,⟨(R u32 Z793 32),(R u51 Z1763 51),(R Z2696 u115 115),Z3837⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3995,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1071,Z2017,Z3071⟩,⟨⟨Z401,Z4115,Z401,Z401⟩,(R u18 Z1303 18),(R Z2196 u59 59),Z3465⟩,⟨(R u15 Z620 15),(R u32 Z1501 32),(R u63 Z2399 63),Z3692⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2756,Z3877⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4018,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),Z2044,Z3195⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1355,Z2233,Z3540⟩,⟨Z700,Z1535,(R (R Z2486 u111 111) u128 128),Z3758⟩,⟨Z917,(R Z1874 u45 45),Z2793,Z3906⟩⟩,⟨⟨⟨Z300,Z4042,Z300,Z300⟩,(R u32 (R u24 Z1187 24) 32),(R u57 Z2067 57),(R u63 Z3267 63)⟩,⟨(R u15 Z524 15),(R u32 Z1406 32),Z2258,Z3591⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 (R u1 Z1668 1) 34),(R u51 Z2610 51),Z3803⟩,⟨(R u24 (R u18 Z971 18) 24),(R u34 Z1917 34),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3957,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1044,Z1988,Z2981⟩,⟨⟨Z336,Z4093,Z336,Z336⟩,(R u57 Z1254 57),(R u98 Z2157 98),Z3339⟩,⟨Z594,(R (R Z1469 u31 31) u61 61),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3651⟩,⟨Z814,Z1768,(R (R Z2721 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨Z172,Z4002,Z172,Z172⟩,(R u24 (R u18 Z1077 18) 24),Z2025,Z3091⟩,⟨⟨(R Z405 u88 88),Z4120,(R Z405 u88 88),(R Z405 u88 88)⟩,(R u82 Z1319 82),(R u123 Z2210 123),Z3491⟩,⟨(R Z643 u45 45),Z1506,Z2446,Z3716⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),Z2763,Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4025,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u24 Z1135 24),Z2051,(R Z3201 u61 61)⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,(R (R Z1367 u31 31) u59 59),Z2240,Z3559⟩,⟨(R Z721 u110 110),(R Z1547 u96 96),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3763⟩,⟨(R u51 Z935 51),(R u109 Z1886 109),Z2800,Z3911⟩⟩,⟨⟨⟨Z307,Z4048,Z307,Z307⟩,(R u24 Z1192 24),(R u109 Z2091 109),(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u15 Z530 15),Z1418,Z2265,Z3596⟩,⟨(R u15 Z778 15),(R u34 (R Z1729 u2 2) 34),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3810⟩,⟨(R u24 (R u18 Z983 18) 24),(R u98 Z1937 98),(R u57 Z2920 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3982,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1053,(R Z2006 u111 111),Z3010⟩,⟨⟨(R Z348 u79 79),Z4103,(R Z348 u79 79),(R Z348 u79 79)⟩,(R Z1285 u121 121),Z2172,Z3427⟩,⟨Z612,Z1478,Z2344,Z3680⟩,⟨(R (R Z824 u79 79) u96 96),Z1790,Z2736,Z3861⟩⟩,⟨⟨⟨Z184,Z4008,Z184,Z184⟩,(R u24 (R u18 Z1088 18) 24),Z2031,(R Z3096 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4134,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1328 82),Z2223,Z3498⟩,⟨(R u109 Z653 109),(R u32 Z1513 32),Z2458,Z3722⟩,⟨(R u82 Z903 82),(R u98 Z1838 98),Z2778,Z3895⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4030,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1176 u88 88) u95 95),Z2055,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z506 u66 66),Z4163,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1388 u95 95),Z2247,Z3572⟩,⟨(R u15 Z726 15),(R u32 Z1618 32),(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨Z948,Z1894,Z2859,Z3917⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4054,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u32 (R u24 Z1200 24) 32),(R (R Z2114 u97 97) u121 121),Z3317⟩,⟨Z541,Z1430,Z2269,Z3615⟩,⟨(R u15 Z782 15),(R u98 Z1739 98),(R u51 Z2655 51),Z3823⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,Z1965,(R u57 Z2966 57)⟩,⟨⟨Z319,Z4061,Z319,Z319⟩,(R u57 Z1239 57),(R u34 Z2128 34),Z3325⟩,⟨(R Z559 u79 79),(R Z1443 u96 96),Z2274,Z3633⟩,⟨(R u32 (R u15 Z787 15) 32),Z1751,Z2690,Z3832⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3991,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1065,Z2013,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z388,Z4110,Z388,Z388⟩,(R u18 Z1297 18),(R Z2191 u59 59),Z3462⟩,⟨Z617,(R (R Z1497 u95 95) u125 125),(R u63 Z2388 63),Z3688⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨Z194,Z4015,Z194,Z194⟩,(R u82 Z1109 82),Z2041,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2230,Z3524⟩,⟨Z671,Z1532,(R (R Z2483 u110 110) u111 111),Z3746⟩,⟨(R u82 Z912 82),Z1852,Z2787,Z3901⟩⟩,⟨⟨⟨Z288,Z4038,Z288,Z288⟩,(R (R Z1181 u95 95) u119 119),Z2060,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z518 15),(R u32 Z1401 32),Z2255,Z3579⟩,⟨(R u15 Z739 15),(R u32 (R Z1629 u31 31) 32),(R u98 (R u82 Z2587 82) 98),Z3799⟩,⟨(R Z966 u115 115),(R u34 Z1910 34),(R Z2880 u55 55),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3953,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R Z1983 u55 55),(R u57 Z2972 57)⟩,⟨⟨Z330,Z4081,Z330,Z330⟩,Z1247,(R u98 Z2145 98),Z3333⟩,⟨(R Z564 u79 79),Z1452,(R (R (R u109 Z2324 109) u110 110) u111 111),Z3641⟩,⟨Z795,Z1764,(R Z2697 u115 115),Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3996,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1072,Z2019,Z3085⟩,⟨⟨(R Z402 u88 88),Z4116,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u18 Z1306 18),Z2198,Z3467⟩,⟨(R u15 Z621 15),(R u32 Z1502 32),(R u63 (R u15 Z2401 15) 63),Z3697⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z2757,Z3880⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4020,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1129,Z2045,(R Z3198 u61 61)⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u31 31) u59 59),Z2235,Z3543⟩,⟨Z718,Z1536,(R (R Z2487 u110 110) u128 128),Z3759⟩,⟨(R u51 Z924 51),(R Z1877 u45 45),Z2794,Z3907⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4043,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u24 Z1189 24),(R u57 Z2074 57),(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u15 Z525 15),(R u32 Z1407 32),Z2259,Z3593⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 (R u1 Z1669 1) 34),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3805⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3959,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1046,Z1991,Z2991⟩,⟨⟨Z342,Z4095,Z342,Z342⟩,Z1256,(R u98 Z2158 98),Z3341⟩,⟨Z597,(R (R Z1470 u31 31) u61 61),Z2341,Z3661⟩,⟨Z816,Z1777,(R (R Z2722 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨Z173,Z4003,Z173,Z173⟩,(R u18 Z1081 18),Z2026,(R Z3092 u59 59)⟩,⟨⟨Z406,Z4122,Z406,Z406⟩,(R u82 Z1322 82),Z2211,Z3493⟩,⟨Z650,Z1509,Z2448,Z3718⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),Z2767,Z3884⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4026,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1141,Z2052,Z3221⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,Z1381,Z2241,Z3560⟩,⟨(R Z722 u110 110),(R Z1548 u96 96),Z2541,Z3764⟩,⟨(R u51 Z936 51),(R u109 Z1887 109),Z2802,Z3913⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4049,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u32 (R u24 Z1196 24) 32),Z2094,(R u63 Z3272 63)⟩,⟨(R u15 Z531 15),Z1423,Z2266,Z3602⟩,⟨(R u15 Z779 15),(R u98 Z1735 98),Z2647,Z3813⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),(R u57 Z2921 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1057,(R (R Z2008 u111 111) u119 119),(R Z3012 u121 121)⟩,⟨⟨(R Z352 u79 79),Z4105,(R Z352 u79 79),(R Z352 u79 79)⟩,(R Z1286 u121 121),Z2174,Z3445⟩,⟨Z613,Z1481,Z2345,Z3682⟩,⟨(R (R Z826 u79 79) u96 96),(R (R Z1793 u97 97) u115 115),(R (R Z2747 u119 119) u125 125),Z3862⟩⟩,⟨⟨⟨Z185,Z4009,Z185,Z185⟩,(R u24 (R u18 Z1089 18) 24),Z2034,(R u123 Z3100 123)⟩,⟨⟨(R u1 Z423 1),Z4136,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1329 82),Z2224,Z3500⟩,⟨(R u109 Z654 109),(R u32 Z1514 32),Z2459,Z3724⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),Z2779,Z3896⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4032,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2056,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4164,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1394,Z2250,Z3574⟩,⟨(R u15 Z729 15),(R u32 (R u24 Z1620 24) 32),(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨Z949,(R u109 Z1898 109),Z2871,Z3918⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4056,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u32 (R u24 Z1202 24) 32),Z2117,Z3318⟩,⟨Z542,Z1436,Z2270,Z3616⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1740 98),(R u51 Z2656 51),Z3826⟩,⟨(R u82 Z1011 82),(R Z1955 u110 110),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,Z1971,(R u57 Z2968 57)⟩,⟨⟨(R u15 Z320 15),Z4063,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1241,(R u34 Z2131 34),Z3327⟩,⟨(R Z560 u79 79),(R Z1445 u96 96),Z2275,Z3635⟩,⟨(R u32 Z789 32),(R u51 Z1752 51),Z2691,Z3833⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3993,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1069,Z2014,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z392,Z4112,Z392,Z392⟩,(R u18 Z1299 18),(R Z2193 u59 59),Z3463⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R u63 Z2390 63),Z3689⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z2753,Z3874⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4016,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),Z2042,Z3177⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1343,Z2231,Z3538⟩,⟨Z694,Z1533,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3749⟩,⟨(R u82 Z914 82),Z1855,Z2788,Z3902⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4039,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 (R u24 Z1184 24) 32),Z2063,(R u63 Z3265 63)⟩,⟨(R u15 Z519 15),Z1403,Z2256,Z3582⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 (R u1 Z1663 1) 34),(R u51 Z2597 51),Z3800⟩,⟨(R Z967 u115 115),(R u34 Z1911 34),Z2897,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3954,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1039,(R Z1984 u55 55),Z2977⟩,⟨⟨Z332,Z4085,Z332,Z332⟩,(R u57 Z1248 57),(R u98 Z2151 98),Z3335⟩,⟨Z565,Z1453,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3642⟩,⟨(R u32 Z796 32),(R u51 Z1765 51),Z2700,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3999,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1074,Z2020,Z3086⟩,⟨⟨(R Z403 u88 88),Z4117,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1311,(R u123 Z2199 123),Z3488⟩,⟨(R u15 Z630 15),(R u32 Z1503 32),(R u63 (R u15 Z2402 15) 63),Z3703⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),Z2761,Z3881⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4022,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u24 Z1130 24),Z2046,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1364 u31 31) u59 59),Z2236,Z3546⟩,⟨(R Z719 u110 110),Z1545,Z2488,Z3760⟩,⟨(R u51 Z926 51),(R u109 Z1880 109),Z2795,Z3909⟩⟩,⟨⟨⟨Z304,Z4045,Z304,Z304⟩,(R u32 (R u24 Z1190 24) 32),(R u57 Z2080 57),(R u63 Z3269 63)⟩,⟨Z528,(R u32 Z1412 32),Z2261,Z3594⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 Z1719 34),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3806⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3960,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1048,Z1997,Z3003⟩,⟨⟨Z345,Z4099,Z345,Z345⟩,Z1262,(R Z2166 u110 110),Z3385⟩,⟨Z606,(R (R Z1471 u31 31) u61 61),Z2342,Z3665⟩,⟨Z818,Z1779,(R (R Z2724 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨Z175,Z4004,Z175,Z175⟩,(R u18 Z1083 18),Z2028,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z417 1),Z4123,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1323 82),(R u123 Z2212 123),Z3495⟩,⟨(R u109 Z651 109),Z1510,Z2453,Z3719⟩,⟨(R u82 Z901 82),(R u98 Z1836 98),Z2768,Z3885⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4027,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1155 u31 31) u55 55),Z2053,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,(R u123 Z1382 123),Z2242,Z3561⟩,⟨(R Z723 u110 110),(R Z1552 u96 96),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R u51 Z937 51),(R u109 Z1892 109),Z2804,Z3914⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4051,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 (R u24 Z1197 24) 32),(R u109 Z2097 109),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z532,Z1428,Z2267,Z3613⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1736 98),(R u51 Z2652 51),Z3816⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R u57 Z2922 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3984,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1058,(R (R Z2009 u111 111) u119 119),(R Z3013 u121 121)⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,Z1288,Z2179,Z3447⟩,⟨Z614,Z1490,Z2349,Z3683⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z1795 u97 97) u115 115),(R (R Z2748 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨Z187,Z4010,Z187,Z187⟩,(R u18 Z1094 18),Z2037,(R u123 Z3105 123)⟩,⟨⟨(R u1 Z424 1),Z4137,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1331 82),Z2226,Z3517⟩,⟨(R u109 Z663 109),(R u32 Z1515 32),Z2460,Z3726⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),Z2781,Z3898⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4033,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1178 u88 88) u119 119),Z2057,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,(R u32 Z1395 32),Z2252,Z3575⟩,⟨(R u15 Z731 15),(R u32 Z1622 32),(R u98 (R u82 Z2577 82) 98),Z3791⟩,⟨Z951,(R Z1901 u97 97),(R u24 Z2872 24),Z3920⟩⟩,⟨⟨⟨Z316,Z4057,Z316,Z316⟩,(R u24 Z1205 24),(R u34 Z2119 34),Z3319⟩,⟨Z546,Z1440,Z2271,Z3619⟩,⟨(R u15 Z784 15),(R u98 Z1742 98),Z2664,Z3828⟩,⟨(R u82 Z1012 82),Z1958,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3943⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
