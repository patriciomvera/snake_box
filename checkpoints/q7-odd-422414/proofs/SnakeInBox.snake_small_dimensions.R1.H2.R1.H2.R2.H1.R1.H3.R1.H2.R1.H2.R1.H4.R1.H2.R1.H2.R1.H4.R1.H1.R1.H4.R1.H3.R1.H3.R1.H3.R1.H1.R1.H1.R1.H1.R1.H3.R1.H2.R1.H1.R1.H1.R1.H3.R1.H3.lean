import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2260881 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 6510288983) (lf 128653061865496) (lf 9518817198302440800262)) (node (lf 118208171532435) (lf 8781695141208057757862) (lf 14362001486) (lf 118208171532435)) (node (lf 25841409253391) (lf 1711438235534524508) (lf 25841409253391) (lf 25841409253391)) (node (lf 12175328511995280900106) (lf 3424599) (lf 12175328511995280900106) (lf 12175328511995280900106))) (node (node (lf 109961364447366) (lf 14832722075) (lf 1015836) (lf 109961364447366)) (node (lf 10404224881745549475850) (lf 1630362445917470762) (lf 1015909) (lf 10404224881745549475850)) (node (lf 3959873587) (lf 3293443) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 3342701) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 87420906365063) (lf 6510338135) (lf 14362001443) (lf 87420906365063)) (node (lf 18144022470681) (lf 16040943791) (lf 18144022470681) (lf 18144022470681)) (node (lf 172627285327898) (lf 3359023) (lf 172627285327898) (lf 172627285327898)) (node (lf 5839151123) (lf 3219847) (lf 5839151123) (lf 5839151123))) (node (node (lf 14161436819) (lf 7181492323) (lf 126456051843126) (lf 14161436819)) (node (lf 30239724199943) (lf 203417436569650) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023044231) (lf 3506491) (lf 127008023044231) (lf 127008023044231)) (node (lf 52232641470487) (lf 100065222246416) (lf 52232641470487) (lf 52232641470487)))) (node (node (node (lf 9799024774) (lf 5973385241) (lf 286748) (lf 9799024774)) (node (lf 118209782210711) (lf 1908841) (lf 16107044942) (lf 118209782210711)) (node (lf 1360112928808026126) (lf 2023663) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 128656552321162) (lf 3490145) (lf 128656552321162) (lf 128656552321162))) (node (node (lf 10403045515) (lf 14765670554) (lf 10603675678) (lf 10403045515)) (node (lf 1302559) (lf 130857656139978) (lf 131957099724906) (lf 1302559)) (node (lf 1499191) (lf 3449251) (lf 1499191) (lf 1499191)) (node (lf 62127843434513) (lf 3482023) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 783705509597364358) (lf 6376054815) (lf 16107044899) (lf 783705509597364358)) (node (lf 53328528793625) (lf 62129722695729) (lf 53328528793625) (lf 53328528793625)) (node (lf 680003) (lf 3522863) (lf 680003) (lf 680003)) (node (lf 117661972979858) (lf 3441021) (lf 117661972979858) (lf 117661972979858))) (node (node (lf 17044108140563) (lf 827491) (lf 548922) (lf 17044108140563)) (node (lf 127005875364007) (lf 958517) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028807) (lf 3178821) (lf 7047028807) (lf 7047028807)) (node (lf 135804250415315) (lf 123154966773776) (lf 135804250415315) (lf 135804250415315)))) (node (node (node (lf 4764917767) (lf 123709622509769) (lf 548892) (lf 4764917767)) (node (lf 972861642219094152) (lf 7047274537) (lf 128657222615126) (lf 972861642219094152)) (node (lf 130853629116558) (lf 8658067553) (lf 130853629116558) (lf 130853629116558)) (node (lf 14027432139) (lf 3359079) (lf 14027432139) (lf 14027432139))) (node (node (lf 25840603766799) (lf 68725987057749) (lf 10604027934) (lf 25840603766799)) (node (lf 10551960966121102983190) (lf 68727060930667) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 1396146124410372118) (lf 3383707) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 123709085556881) (lf 3252619) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 13959831688) (lf 106390194929471084095471648) (lf 123156980039726) (lf 13959831688)) (node (lf 53328528777233) (lf 13577380161131920359472) (lf 53328528777233) (lf 53328528777233)) (node (lf 1745097) (lf 3408183) (lf 1745097) (lf 1745097)) (node (lf 14564368595) (lf 3408255) (lf 14564368595) (lf 14564368595))) (node (node (lf 30238650327059) (lf 1892455) (lf 827450) (lf 30238650327059)) (node (lf 126456052375686) (lf 135805122822326) (lf 126456052375686) (lf 126456052375686)) (node (lf 14564335817) (lf 3211591) (lf 14564335817) (lf 14564335817)) (node (lf 1108004270019068102) (lf 10200776728) (lf 1108004270019068102) (lf 1108004270019068102)))) (node (node (node (lf 13355835527) (lf 977398781112287384) (lf 827420) (lf 13355835527)) (node (lf 32437673631771) (lf 15638249672) (lf 126458870415456) (lf 32437673631771)) (node (lf 1466419) (lf 3162371) (lf 1466419) (lf 1466419)) (node (lf 12322848423588720623630) (lf 3391851) (lf 12322848423588720623630) (lf 12322848423588720623630))) (node (node (lf 43432789794827) (lf 68725987057693) (lf 10604216350) (lf 43432789794827)) (node (lf 10671571094) (lf 16175194347) (lf 10671571094) (lf 10671571094)) (node (lf 1491096) (lf 3522847) (lf 1491096) (lf 1491096)) (node (lf 1080978823225868432) (lf 3449251) (lf 1080978823225868432) (lf 1080978823225868432))) (node (node (lf 10403111059) (lf 15101296856) (lf 12214452278) (lf 10403111059)) (node (lf 811043) (lf 132507124957392) (lf 811043) (lf 811043)) (node (lf 56630687948871) (lf 3359035) (lf 56630687948871) (lf 56630687948871)) (node (lf 1761367) (lf 3539327) (lf 1761367) (lf 1761367))) (node (node (lf 87421443301511) (lf 1612345848116068390) (lf 1015866) (lf 87421443301511)) (node (lf 58827831861259) (lf 206716776906840) (lf 58827831861259) (lf 58827831861259)) (node (lf 14564270217) (lf 3490127) (lf 14564270217) (lf 14564270217)) (node (lf 1108003719927611542) (lf 10201186328) (lf 1108003719927611542) (lf 1108003719927611542))))) (node (node (node (node (lf 1138823) (lf 53332287348761) (lf 131951596797976) (lf 1138823)) (node (lf 118209782145171) (lf 9076843046387410583718) (lf 15033172046) (lf 118209782145171)) (node (lf 1360113478899417126) (lf 1711438235534458972) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 15772262603) (lf 3490135) (lf 15772262603) (lf 15772262603))) (node (node (lf 5033287691) (lf 14161633435) (lf 10603487262) (lf 5033287691)) (node (lf 10671579283) (lf 1630361895557480490) (lf 128658296356966) (lf 10671579283)) (node (lf 3691405331) (lf 3326211) (lf 3691405331) (lf 3691405331)) (node (lf 53331750412361) (lf 3375473) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 96217938927759) (lf 6510338127) (lf 15033172003) (lf 96217938927759)) (node (lf 18144022470673) (lf 16040911023) (lf 18144022470673) (lf 18144022470673)) (node (lf 1414162721943142426) (lf 3408175) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12470386349580669698066) (lf 3375485) (lf 12470386349580669698066) (lf 12470386349580669698066))) (node (node (lf 29139004497941) (lf 106993846205060452603936802) (lf 128655075131446) (lf 29139004497941)) (node (lf 56628540203047) (lf 203417436438578) (lf 56628540203047) (lf 56628540203047)) (node (lf 117661167575174) (lf 3522875) (lf 117661167575174) (lf 117661167575174)) (node (lf 12617996333166656897046) (lf 9664151568) (lf 12617996333166656897046) (lf 12617996333166656897046)))) (node (node (node (lf 1105927) (lf 6510288969) (lf 11677319196) (lf 1105927)) (node (lf 118209782145159) (lf 7584161895) (lf 1015886) (lf 118209782145159)) (node (lf 15973343398) (lf 2015470) (lf 15973343398) (lf 15973343398)) (node (lf 6241755211) (lf 3514795) (lf 6241755211) (lf 6241755211))) (node (node (lf 13624270987) (lf 14765605018) (lf 10603839518) (lf 13624270987)) (node (lf 18144022454295) (lf 15973834954) (lf 15704490090) (lf 18144022454295)) (node (lf 170427993702438) (lf 3482023) (lf 170427993702438) (lf 170427993702438)) (node (lf 62128917192777) (lf 3359091) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 82209907429036952849072136) (lf 6375989279) (lf 1015843) (lf 82209907429036952849072136)) (node (lf 53328528793617) (lf 13577380161132188991568) (lf 53328528793617) (lf 53328528793617)) (node (lf 811075) (lf 3178801) (lf 811075) (lf 811075)) (node (lf 6241820755) (lf 3539325) (lf 6241820755) (lf 6241820755))) (node (node (lf 30238650343447) (lf 860261) (lf 639034) (lf 30238650343447)) (node (lf 127005338427527) (lf 16577781975) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027399367) (lf 3227973) (lf 14027399367) (lf 14027399367)) (node (lf 119311441748119) (lf 128652524994576) (lf 119311441748119) (lf 119311441748119)))) (node (node (node (lf 9597689991) (lf 123709622509721) (lf 639004) (lf 9597689991)) (node (lf 1269787) (lf 7584161865) (lf 131955757547606) (lf 1269787)) (node (lf 62125695688745) (lf 1056881) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832738507) (lf 3424615) (lf 14832738507) (lf 14832738507))) (node (node (lf 43432789811215) (lf 53332555767837) (lf 126454441230366) (lf 43432789811215)) (node (lf 10551960966121102983182) (lf 68726792478797) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12282290327) (lf 3522833) (lf 12282290327) (lf 12282290327)) (node (lf 132506252353737) (lf 3375481) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 5570256915) (lf 106390194929471083827036192) (lf 11677958190) (lf 5570256915)) (node (lf 53328528744465) (lf 132507124957392) (lf 53328528744465) (lf 53328528744465)) (node (lf 1745101) (lf 3424567) (lf 1745101) (lf 1745101)) (node (lf 14832804051) (lf 3441023) (lf 14832804051) (lf 14832804051))) (node (node (lf 30238650327047) (lf 57731273482279) (lf 15435874362) (lf 30238650327047)) (node (lf 7046832169) (lf 7852597337) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 3162443) (lf 15638077641) (lf 15638077641)) (node (lf 972895731106496662) (lf 86871619387416) (lf 972895731106496662) (lf 972895731106496662)))) (node (node (node (lf 11208417415) (lf 1008925627771322520) (lf 15435874332) (lf 11208417415)) (node (lf 32437539397651) (lf 16108036296) (lf 128657893703776) (lf 32437539397651)) (node (lf 32439284441139) (lf 3187075) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322848423588720590862) (lf 3457387) (lf 12322848423588720590862) (lf 12322848423588720590862))) (node (node (lf 25840603750407) (lf 68725718491165) (lf 12214255651) (lf 25840603750407)) (node (lf 10671571086) (lf 16175194343) (lf 10671571086) (lf 10671571086)) (node (lf 32439015923739) (lf 3309861) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728595) (lf 3473785) (lf 1728595) (lf 1728595))) (node (node (lf 14161207443) (lf 15101296848) (lf 117659958689846) (lf 14161207443)) (node (lf 1315106070263562274) (lf 16175136976) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 98531217821732469624815622) (lf 3391803) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 52232775721043) (lf 83572547584016) (lf 52232775721043) (lf 52232775721043))) (node (node (lf 118208171548823) (lf 1612345298024710182) (lf 14362001475) (lf 118208171548823)) (node (lf 10994520702000933650442) (lf 206716776808536) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1663051) (lf 3162451) (lf 1663051) (lf 1663051)) (node (lf 1777753) (lf 117657945423896) (lf 1777753) (lf 1777753))))) (node (node (node (node (lf 1204359) (lf 5973401625) (lf 10201563160) (lf 1204359)) (node (lf 100615985488007) (lf 9076870068535266164902) (lf 15435874382) (lf 100615985488007)) (node (lf 1360113478899417102) (lf 1056863) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 13758980235) (lf 3318163) (lf 13758980235) (lf 13758980235))) (node (node (lf 2885902347) (lf 14765670602) (lf 95668115193886) (lf 2885902347)) (node (lf 10671579275) (lf 130857656139978) (lf 131956831289446) (lf 10671579275)) (node (lf 1466514) (lf 3350935) (lf 1466514) (lf 1466514)) (node (lf 62128917192783) (lf 3408241) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 96217938911371) (lf 6510338079) (lf 15435874339) (lf 96217938911371)) (node (lf 53328528793629) (lf 1080995317913796782) (lf 53328528793629) (lf 53328528793629)) (node (lf 581699) (lf 3440943) (lf 581699) (lf 581699)) (node (lf 14430150867) (lf 3391869) (lf 14430150867) (lf 14430150867))) (node (node (lf 14228299922) (lf 1884387) (lf 131953610063926) (lf 14228299922)) (node (lf 56628540137479) (lf 203416228479026) (lf 56628540137479) (lf 56628540137479)) (node (lf 126457260597382) (lf 3350935) (lf 126457260597382) (lf 126457260597382)) (node (lf 12617996333166656798742) (lf 9664315408) (lf 12617996333166656798742) (lf 12617996333166656798742)))) (node (node (node (lf 2617368583) (lf 6510288921) (lf 12214255644) (lf 2617368583)) (node (lf 1253401) (lf 62129454243913) (lf 123159664394326) (lf 1253401)) (node (lf 15973343374) (lf 1056893) (lf 15973343374) (lf 15973343374)) (node (lf 7315497035) (lf 3309923) (lf 7315497035) (lf 7315497035))) (node (node (lf 13624369291) (lf 14094516378) (lf 117658348077086) (lf 13624369291)) (node (lf 18144022454287) (lf 15772434634) (lf 16107143280) (lf 18144022454287)) (node (lf 170427993702422) (lf 3514795) (lf 170427993702422) (lf 170427993702422)) (node (lf 62128917192721) (lf 3391859) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 9731948680) (lf 1843297) (lf 11677581358) (lf 9731948680)) (node (lf 18143888220177) (lf 13577380161132188991536) (lf 18143888220177) (lf 18143888220177)) (node (lf 11953940565911115726914) (lf 3391797) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 7852433491) (lf 3359103) (lf 7852433491) (lf 7852433491))) (node (node (lf 47830836387863) (lf 893029) (lf 14362001466) (lf 47830836387863)) (node (lf 127005875298439) (lf 16577781943) (lf 127005875298439) (lf 127005875298439)) (node (lf 14564270279) (lf 3293509) (lf 14564270279) (lf 14564270279)) (node (lf 119311441649815) (lf 131951059927056) (lf 119311441649815) (lf 119311441649815)))) (node (node (node (lf 10134610055) (lf 123709622493337) (lf 14362001436) (lf 10134610055)) (node (lf 17044376608787) (lf 7584161833) (lf 14362312790) (lf 17044376608787)) (node (lf 62125695688721) (lf 1056865) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832771277) (lf 3457383) (lf 14832771277) (lf 14832771277))) (node (node (lf 43433863553039) (lf 68725987057741) (lf 128653464518686) (lf 43433863553039)) (node (lf 10551960966121102950414) (lf 68727060930637) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1107986125593821334) (lf 3244315) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709085524113) (lf 3408249) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 5570453523) (lf 123709890961617) (lf 12214288438) (lf 5570453523)) (node (lf 319523) (lf 16175186152) (lf 319523) (lf 319523)) (node (lf 14228750536) (lf 3506487) (lf 14228750536) (lf 14228750536)) (node (lf 14832836821) (lf 3473791) (lf 14832836821) (lf 14832836821))) (node (node (lf 47832447049751) (lf 1612345848116297798) (lf 15704342586) (lf 47832447049751)) (node (lf 32438747488267) (lf 1693423836420964440) (lf 32438747488267) (lf 32438747488267)) (node (lf 14027399305) (lf 3342667) (lf 14027399305) (lf 14027399305)) (node (lf 1108004270019068054) (lf 100065759117336) (lf 1108004270019068054) (lf 1108004270019068054)))) (node (node (node (lf 13355901063) (lf 14832787659) (lf 15704342556) (lf 13355901063)) (node (lf 32437673615379) (lf 1925227) (lf 131956428636256) (lf 32437673615379)) (node (lf 3959857203) (lf 3195139) (lf 3959857203) (lf 3959857203)) (node (lf 12322848423038629232654) (lf 3178861) (lf 12322848423038629232654) (lf 12322848423038629232654))) (node (node (lf 43433863667727) (lf 15101305045) (lf 475171) (lf 43433863667727)) (node (lf 10671538318) (lf 16175194287) (lf 10671538318) (lf 10671538318)) (node (lf 172627285393450) (lf 3326245) (lf 172627285393450) (lf 172627285393450)) (node (lf 5839167571) (lf 3539321) (lf 5839167571) (lf 5839167571))) (node (node (lf 12013756563) (lf 15101264080) (lf 123157516910646) (lf 12013756563)) (node (lf 1368103) (lf 7852417075) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 3440955) (lf 127008023060679) (lf 127008023060679)) (node (lf 48934106587207) (lf 9663905808) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 118207768879239) (lf 9076870068535266394310) (lf 16107044931) (lf 118207768879239)) (node (lf 10994736881380117200906) (lf 14020102025498824900700) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 58829174317131) (lf 3293523) (lf 58829174317131) (lf 58829174317131)) (node (lf 53332287348821) (lf 123155503644696) (lf 53332287348821) (lf 53332287348821))))) (node (node (node (node (lf 1204363) (lf 6510288981) (lf 10603446300) (lf 1204363)) (node (lf 118208171532423) (lf 9076870067985174806694) (lf 15704342606) (lf 118208171532423)) (node (lf 1360113478899384334) (lf 25636634718) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 15772246155) (lf 3375457) (lf 15772246155) (lf 15772246155))) (node (node (lf 5033385995) (lf 120960373571738) (lf 100066161770526) (lf 5033385995)) (node (lf 86871821664394) (lf 15973834978) (lf 15436054630) (lf 86871821664394)) (node (lf 1387172460461703188) (lf 3416479) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53331750412305) (lf 3457393) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 96217938911367) (lf 6376054863) (lf 15704342563) (lf 96217938911367)) (node (lf 18144022437905) (lf 1974385) (lf 18144022437905) (lf 18144022437905)) (node (lf 614467) (lf 3457327) (lf 614467) (lf 614467)) (node (lf 14430134419) (lf 3416479) (lf 14430134419) (lf 14430134419))) (node (node (lf 1237015) (lf 1917155) (lf 12214829110) (lf 1237015)) (node (lf 100617059360903) (lf 1024117) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973286983) (lf 3547567) (lf 5973286983) (lf 5973286983)) (node (lf 119311441748167) (lf 117657408552976) (lf 119311441748167) (lf 119311441748167)))) (node (node (node (lf 4764852231) (lf 123709622509781) (lf 475164) (lf 4764852231)) (node (lf 48929945346057) (lf 7047274569) (lf 126458199326806) (lf 48929945346057)) (node (lf 130853629116558) (lf 8658067569) (lf 130853629116558) (lf 130853629116558)) (node (lf 7315628109) (lf 3342691) (lf 7315628109) (lf 7315628109))) (node (node (lf 1171471) (lf 1810525) (lf 123155906297886) (lf 1171471)) (node (lf 17044242358287) (lf 130857656139978) (lf 17044242358287) (lf 17044242358287)) (node (lf 170427993604118) (lf 3547567) (lf 170427993604118) (lf 170427993604118)) (node (lf 132506252353741) (lf 3424627) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 13959831694) (lf 106390194929471084095537184) (lf 117659421818926) (lf 13959831694)) (node (lf 53328528777241) (lf 13577380161132188794928) (lf 53328528777241) (lf 53328528777241)) (node (lf 1679561) (lf 3359031) (lf 1679561) (lf 1679561)) (node (lf 6241853525) (lf 3383707) (lf 6241853525) (lf 6241853525))) (node (node (lf 47832447000599) (lf 958565) (lf 15033172026) (lf 47832447000599)) (node (lf 126455515504774) (lf 16577650871) (lf 126455515504774) (lf 126455515504774)) (node (lf 15638012103) (lf 3342661) (lf 15638012103) (lf 15638012103)) (node (lf 135804116164759) (lf 9664692240) (lf 135804116164759) (lf 135804116164759)))) (node (node (node (lf 11208351879) (lf 123709622395033) (lf 15033171996) (lf 11208351879)) (node (lf 17044376608779) (lf 132506789404873) (lf 15033213024) (lf 17044376608779)) (node (lf 1369155862660448272) (lf 8657969249) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12322848423588720623686) (lf 3359083) (lf 12322848423588720623686) (lf 12322848423588720623686))) (node (node (lf 25840603750411) (lf 53332555702301) (lf 131951999451166) (lf 25840603750411)) (node (lf 87421577519247) (lf 13429788193594314358860) (lf 87421577519247) (lf 87421577519247)) (node (lf 1499289) (lf 3490079) (lf 1499289) (lf 1499289)) (node (lf 132506252353681) (lf 3424633) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 10403094675) (lf 123709823844560) (lf 12214362166) (lf 10403094675)) (node (lf 352291) (lf 16175186128) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 3522871) (lf 1630279) (lf 1630279)) (node (lf 14832803989) (lf 3506559) (lf 14832803989) (lf 14832803989))) (node (node (lf 87421443301523) (lf 1612345848116297766) (lf 16107044922) (lf 87421443301523)) (node (lf 58827831894059) (lf 206716776906856) (lf 58827831894059) (lf 58827831894059)) (node (lf 15638143177) (lf 3457359) (lf 15638143177) (lf 15638143177)) (node (lf 1108004270018969750) (lf 10201022488) (lf 1108004270018969750) (lf 1108004270018969750)))) (node (node (node (lf 13356032135) (lf 14832787611) (lf 16107044892) (lf 13356032135)) (node (lf 32437673615371) (lf 1630362445917470794) (lf 15033401440) (lf 32437673615371)) (node (lf 3557187603) (lf 3227907) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 3244397) (lf 1712209) (lf 1712209))) (node (node (lf 87420906365067) (lf 15101305037) (lf 639011) (lf 87420906365067)) (node (lf 87421510402190) (lf 16040943847) (lf 87421510402190) (lf 87421510402190)) (node (lf 172627285393434) (lf 3309867) (lf 172627285393434) (lf 172627285393434)) (node (lf 5704933395) (lf 3187075) (lf 5704933395) (lf 5704933395))) (node (node (lf 14161240211) (lf 1859683) (lf 12214640694) (lf 14161240211)) (node (lf 56628540153895) (lf 203417436569682) (lf 56628540153895) (lf 56628540153895)) (node (lf 118210990497927) (lf 3473723) (lf 118210990497927) (lf 118210990497927)) (node (lf 52232775720983) (lf 86871082516496) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 100615985488019) (lf 9076870068535266394278) (lf 1015875) (lf 100615985488019)) (node (lf 1433647) (lf 1711438235534524524) (lf 1433647) (lf 1433647)) (node (lf 58829174300683) (lf 3342675) (lf 58829174300683) (lf 58829174300683)) (node (lf 53332287348809) (lf 126454038577176) (lf 53332287348809) (lf 53332287348809))))))
set_option maxRecDepth 65536 in
private def p2260881 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12be1f4811508a1 0x12c60d28243032d 0xe42259c17102a9 0xee41a24391879e) (w 0x12de1458498896b 0x100a25cc20d07fd 0x126225dc49d041a 0xee41db44b98972)) (q (w 0x12f60b8821a876f 0xbd225fc3cf0681 0xf3418344c18516 0xf3c1d944c38662) (w 0x131e1e783cc898b 0x94c264c307070e 0x13361e783588997 0x9ec1cac32b0729))) (q (q (w 0x131e26383b2899f 0x13141a744d1860e 0x540158008869f 0x12ce0c884b2898b) (w 0xf361e683cf0745 0xe8a269c32f0671 0xf5c18344bf897e 0xc1c19783d887af)) (q (w 0x3dc08243398672 0x5ac0b881f689ab 0x96c0e884b289af 0x1366115822904b2) (w 0xc2a26dc2ef0615 0x1ec05c44dd85d6 0x138603d80bc89bf 0xe22271c0450011)))) (q (q (q (w 0xea41bb43898716 0x13960d9825c86ef 0xd4a1bcc38b06f1 0xf1c1ad44e78652) (w 0x534192836e89d3 0xf4c18344eb867a 0x13b6195834687a7 0x90424044ef820e)) (q (w 0x91c24644f18906 0x13c627884f38486 0x92621582490901 0x92412582470859) (w 0x13d605280088493 0xcb41aa44f78146 0xe061dc838086ab 0xc1c1a383a907a9))) (q (q (w 0xd2227cc107068f 0x80422d4349865e 0xf1c1e244fb88ba 0xcb6196833689fb) (w 0xcf219bc3690299 0xb8a192c0db064a 0x2ea19ec327075a 0x1dc05c44ff808a)) (q (w 0x140e0e381f48a03 0x4fc282c4e906a1 0x142609085078262 0x2e2285c121027d) (w 0x143e03f850d8146 0x41c1a9c4b506a5 0x11341258424896b 0x3a41618284884b))))) (q (q (q (q (w 0x144e14582788a23 0x15e02b81d700c9 0x126a0ebc2610869 0x5cc14c451584c2) (w 0x106a28bc2d705aa 0x146623984330132 0xe9a28dc3390169 0xf3c1cb43a78656)) (q (w 0x147607b8140872f 0x147e12382410905 0x1272290c3b9075d 0xbdc14484b705aa) (w 0xb841d583310766 0x126413083050612 0x148e24f82e70936 0x148c292c12108dd))) (q (q (w 0x1234177845d05d6 0xf3c1d545238a3e 0xbdc14482d4879f 0x149e1d983050612) (w 0x8a411681930311 0x14a617383008327 0x14ae1d683c706a1 0x91612282430855)) (q (w 0xeca296c3b305f5 0x484235452f899a 0x149c244453185c2 0xcc41d982f70516) (w 0xb9c13085310756 0xbbc1758459090a 0x147c1828481090e 0x2228fc5230486)))) (q (q (q (w 0x14c604385278102 0x2ec02c808709e9 0x2042864059817a 0x90c28f848a8a1b) (w 0xd4c095451f8a46 0x148e09080f70212 0x121a299c3bf0631 0xbe229ac49b0486)) (q (w 0xf1c1d64537841a 0x10bc12584828a73 0x2e229ec2450a77 0xf3c1d9453f8102) (w 0xb84295812c8a83 0xbe40ef812c8a87 0xcc419383b306a2 0x77e18283ab075a))) (q (q (w 0x76c096834f05f1 0xc140ef82e303c2 0x77e279848283b7 0x78612082430901) (w 0x12521a7c0670171 0xbbc0ef43ab85ce 0x151603f80b8875b 0x151e170852b0261)) (q (w 0x10e22a4c2e70915 0xc64000454b85ce 0x38c28443198636 0x142627e83a48637) (w 0x76a2a6c28905b1 0xb8a0edc12105ce 0xf1c1a1454f85ce 0x484096455186b6)))))) (q (q (q (q (q (w 0x117412184588aa7 0x122c121849e8aab 0x15660fd82f88aaf 0x50a2adc0e3025d) (w 0x38c084455d8242 0xcbe19783628abf 0xd8e18282390601 0x7822b0c05b0391)) (q (w 0x9ea29fc2450a7e 0x131405c456381c6 0xbac13282af0a7e 0x147c184824503c2) (w 0xabc0c38531017e 0x147c18482eb04ca 0xf0a122c24503c2 0xd8c262c13f099a))) (q (q (w 0x24c23584130242 0x15542ab82e7048a 0x78612181e105de 0x15640f9801900b1) (w 0xb8c0dd848309e6 0xcc419483b3075e 0x48409f835906ba 0xeb2122c1e1060a)) (q (w 0x21c0ef432983c2 0x78405180a50012 0xd8c173824486c7 0x11bc004832908ba) (w 0x78424f80a3014a 0x9160f0853b0126 0x92c21785310171 0xca60f082450906)))) (q (q (q (w 0xca41b1c02b055d 0x147c18482eb04ca 0x1582194c1e103be 0x78429d41ef83de) (w 0x8ac0e981ee875b 0xca41d680bf045a 0x14c40ef41ef848a 0xeb405f81ef030e)) (q (w 0x147c0f082450652 0x77e14582fa817f 0x4aa0f0c35b0ab9 0x48417241ef8a0a) (w 0xca61768264848b 0xe6a1d6c0e30a45 0x16429e43a98752 0xe661e38398875f))) (q (q (w 0x4f21d7c3af09e1 0x12fc08244f3865e 0xd0c19381e0897f 0x1264121848483c3) (w 0x147a291c55f0a3f 0xefc1bd4531875a 0xdce1df837286f7 0xefe16c828905f5)) (q (w 0x77a0bcc17900a1 0xac4181453b860a 0x7d40b681648a7f 0xac4167455783f2) (w 0xe4e1dc83928ac3 0x8921dcc23f02a9 0x7c0fc4565847e 0x8440aa45678036))))) (q (q (q (q (w 0xafc1324569841e 0x9cc150456b855a 0xd0c1cd82cd0206 0xcc4193832b0746) (w 0x5041ac835b06be 0x9ce07b83050562 0xbe2195c23d0771 0x1414096439b840a)) (q (w 0x15b625f82ce8a0b 0x14122b7c0ef0269 0x15c607b855d0242 0x534000853306d1) (w 0x11342b8846a86d3 0x962299c459090e 0x5522b8c1f503a6 0x1ec09c45738366))) (q (q (w 0x15d627b80b90112 0x4e42bbc1250269 0x640fb82130612 0x1404380bd002e) (w 0x9622bac3090aea 0x8640cac25d032a 0x5522bcc14f02a6 0x1dc09c457b836a)) (q (w 0x1de05180b900fe 0x54412d84b304b1 0x2e400a80088afb 0xac2be82210aff) (w 0x13ac06d457d80ee 0x16060e4822c89d7 0x15f40a8857500ee 0x4540d4856c8afb)))) (q (q (q (w 0x124424982b101ee 0x15b618282bf0576 0x38c08c813508b5 0xd041ac8107027e) (w 0xa2c16883a30662 0xc2418281150352 0x9740bb82da8663 0x124a1acc1b30683)) (q (w 0x15b424783590662 0x5c020844f07ce 0x2424a846d008e 0xbc03b85750902) (w 0x15f405b80a50126 0x4d409084588663 0xc9c1ad813f0232 0x14ea193c3090686))) (q (q (w 0xfe409f82050a5e 0x116409a81370232 0x121c15f848501c6 0xc9c082810701ee) (w 0x24c0178309022a 0x113400b846b016e 0x2402083e5008e 0xc9e12380a500ee)) (q (w 0x91c19383590911 0x962193c57d0662 0x892198c25b02e2 0xd660a981910392) (w 0x8921adc25b0372 0xae40aa818903a2 0x1041ad452f835e 0x29429780770012))))))) (q (q (q (q (q (q (w 0xc9c12d825909b2 0xc9e193832b0aea 0xd6e24382470921 0x14be1f3824707c9) (w 0x14ee2268247089d 0x15b624982470911 0x15d412d807706b1 0x21418d845a86b3)) (q (w 0x91c27b846d091e 0x116218dc0670126 0x11ac245808503b6 0x14ec18d80090902) (w 0x8940c482bf0582 0x5c41ac815503a2 0x2f403b825b04b2 0x15d419380bb014a))) (q (q (w 0x121415f853286b3 0x1164090850701c6 0x1dc004846b010a 0x19c05d80a50126) (w 0x141e07f8327017a 0xa0c0bb817304b9 0x7415f815504ce 0x141c27b831b0036)) (q (w 0xc9c05d80bd0612 0xd6411f823d0aea 0xc0c09084c48037 0x214158845b0607) (w 0x91c27b849508da 0x116218dc093060a 0x122c04282b10606 0xd6c18d800908d6)))) (q (q (q (w 0x14ec15e82c10ada 0x2941ac822f0036 0xc9c05d80bd0126 0x6e182857500ee) (w 0x96a03bc16d02c5 0x131c17c43038362 0xc9e173831b860e 0x9921acc4c9049d)) (q (w 0xb40c444c585d6 0xa7a016c229044a 0x8540aa44c78562 0x6bc2b94507842e) (w 0x15ce04c80b08a67 0x15d61ed80c307e1 0x14402780130041 0xd561aa838280a3))) (q (q (w 0xc1a2bec1a304a5 0xf1c1e8458387a2 0xf4618383c5878a 0xdbc0a6458585fa) (w 0x161e1e182fe86df 0xf621c1c38b0705 0xc1c0a1838b865e 0xd5e1b383568b13)) (q (w 0x4b6183812d07b2 0x740fa458b80de 0xf1417f401d83e2 0xd5c09843c5860e) (w 0x740b281f08b1b 0x16460fd81f08b1f 0xc1a2c9c4d10981 0xa2c13a43cd879a))))) (q (q (q (q (w 0xdae1b5814c8b2b 0xbf6165850905f9 0x1592284c29b04f9 0xdb40a645658306) (w 0xdb61c58306829b 0x4fa1c5c2b905ad 0x75412e436d86da 0x564258459784b6)) (q (w 0x2e401480bc8963 0x166e01980b28b33 0x1302288c2ed0a21 0x5140ad44c18626) (w 0x56e0a38180828b 0xada07ec0d701f9 0x5240e1418184da 0x3ee06b80fa8387))) (q (q (w 0x14da131c0d904c5 0xc8400042b7862a 0xc8e19180008643 0x218ec31d0001) (w 0xcec06d4001863e 0x49e1a6812681b7 0xc1a18fc3d9060d 0xf1c093430787aa)) (q (w 0xcce1b38332824f 0x218ec3c10639 0xec41b540018762 0xd361c2837c8677) (w 0x532190c3850641 0xd94191414d870a 0x9a40a582628647 0xa3c14884ea84c7)))) (q (q (q (w 0x1402d856e84d3 0xac41e682ce851f 0x24c0dd8228859f 0x644112436583c6) (w 0xf5c19680b08323 0xdae15f830a86cf 0xc2a1bec3d10601 0x2f21c2c2bb05da)) (q (w 0xce42cd43b18082 0xad615a84ea8673 0xb2a1a7c093069d 0xac416543c1879a) (w 0xa3e030828e878f 0x7d20a2c3710289 0xc941d0437180f6 0xf5627e83008743))) (q (q (w 0xbfa1bec2e706f9 0x67c16d43d985ce 0x114c11c840a89d7 0xf6615883d88817) (w 0xb8416f80550385 0x65c011815a80ab 0xa2c17b41978336 0x63c0c5829e8a6f)) (q (w 0x13f42948452831f 0x7c214fc40b0b06 0x61c115440b82ba 0xa1c0b7827e8adf) (w 0x1676175836a8b37 0x167e175816103ed 0x7220afc15f02a9 0x159402fc22b00be)))))) (q (q (q (q (q (w 0x16860a9823f0306 0x96a2d1c50704b1 0xac417f45a58a66 0x16a611783008b4f) (w 0x16ae2d2820f04b1 0xa5e15d829705a5 0xb4e11481bb05c5 0x16b612c81fb064d)) (q (w 0x11422d7c17b0455 0x16a4229829f0b5a 0x114c173858309fa 0x16b615c830a853f) (w 0xcda2d8c4c904a1 0x15da0cbc19706e6 0x167a1b9c08501da 0x17c11245b38116))) (q (q (w 0x16d60cf825c80bf 0x16de1e9852105bd 0x17a1e3c1a5078d 0x37c13b405f83a2) (w 0x80412940df8522 0x3e607c82a28523 0x9f613e81770a11 0xb2284c32f0281)) (q (w 0x8fc2d245b983a2 0xa7c18684528b77 0x114e05280ba853f 0x84c0fb45bd807e) (w 0xa4c14a82b48b7f 0x27404f83228527 0xad60498140852b 0xc2a1dcc1d50771)))) (q (q (q (w 0x14ac09745c1817e 0x150416f452b85be 0x3dc25f45418982 0x143400444bf8ac2) (w 0x14f41d78045008e 0x71c2ab45c389e2 0x171e27b853c8b8b 0x89a2e4c2bd0615)) (q (w 0x48409541898312 0x5062a881408257 0x15520f7c1ef027d 0x15ac18545cb826a) (w 0x154409e45cd817e 0x14d407b8551820a 0x14942e184510b9a 0xaec29885348a4b))) (q (q (w 0x12bc24e830b0572 0xbc2e18451017e 0x24237803f0aaa 0x22404083af010e) (w 0x149429e84f10172 0x204004802b08de 0x2e40448555010e 0x14f41d7802f09e2)) (q (w 0x4941d685ca8103 0x127418582bb0a3e 0xbc2e18451095e 0x5c020846f0146) (w 0x20405b80bf0b8e 0x172a092c53d075e 0x13a40a1855d0232 0x3dc09281050686))))) (q (q (q (q (w 0x24c01785c308a2 0x2fc2e3801708de 0x14f41d78081016e 0x4160f081048233) (w 0x147c25780e3020d 0x114415c82bf093a 0xb9412f82af0b86 0xd7c1ae84ed0a42)) (q (w 0x15dc2aa8121027e 0x6ec11181190936 0x10400b801903f2 0x28c2e380b708de) (w 0xebc01780810126 0x20629e80bf09e2 0x38c2af83530261 0x122408a8550820f))) (q (q (w 0x3dc083851f0576 0x20412185c3089a 0x38c25a8130820f 0xafc244851f022a) (w 0x48408385350572 0x2401f83e508d6 0x13c40448555089a 0x90c2e1822d00b6)) (q (w 0x54033802f0102 0x1202083c53d0172 0x54083802b0a4e 0x90c120853d0172) (w 0x13bc1af41078102 0x147c09f811501c6 0x113415c82bf0912 0x20412183e50b86)))) (q (q (q (w 0x13b415d85228233 0x157408a835f0912 0x46429a80f7020a 0xf942bb85550242) (w 0x171c2358041002e 0x90c2e180bf089a 0x28c049802f0102 0x170429e8107016e)) (q (w 0x3bc2bb4081875e 0x2fe13082de816f 0x7da081c3490205 0xaba082c17702de) (w 0x5c2bb41078572 0x74c0e44119816e 0x1262092c22d0456 0x984170414381c6))) (q (q (w 0xd401e83de82df 0x10ac01883e483a7 0x5640cd403183a6 0x7860d482d083a7) (w 0x117216fc03d0a35 0x8fc11541438286 0x26420941838306 0x107a1a9c46b0856)) (q (w 0xd7e23b84370132 0xc7a1d6c1a50331 0xc8419f43af89e6 0x11c05e40fb81f6) (w 0x1402228c079089b 0xaf408544af8146 0x71e0e381f2896b 0x13b609a805d0a89)))))))) (q (q (q (q (q (q (q (w 0x13be0d381ad0911 0xc2a082c1050531 0x13dc05c44f18586 0x3c2280c08909e7) (w 0x147e086810b008e 0x10601f80410011 0xfba142c2bf0509 0x984230452385ce)) (q (w 0x2e402d81928a4b 0x7ec12c405b800e 0x6c42bd4193845e 0x14c6160810c8a4f) (w 0xb3229ac1a504a1 0x14cc14b42cd8516 0xaec16a429782a2 0xc3c15883c08a7b))) (q (q (w 0x15460bb829a8783 0x127a2aac0f70541 0xc1a2aec30d062a 0xfda267c261099e) (w 0x5cc14d455f840a 0x80410283fc8af7 0x123410683fa8b83 0x1fe03f84ec8b87)) (q (w 0x6e2276c2c10615 0x170a2e3c15102a6 0x141c27245c18b82 0x8bc114414f829e) (w 0x170e04c840c89cb 0x11622e5c56904b9 0x6c04045cd807a 0x158618785608037)))) (q (q (q (w 0x14fa294c30d0a51 0x1e41d8453f861e 0x1746040829e8b9f 0xdca29ac3170a69) (w 0xc5c1e34373800a 0x3ee06b80fa878f 0x164a02dc0a300b5 0xc3419345938626)) (q (w 0xbf618782fc864f 0x9a2149c26b0525 0x90c1d6426984d6 0xeb6121853484d7) (w 0x12fa1b9c2ed06e5 0x31421044bf861e 0x140534535893e 0xb0c26e40038006))) (q (q (w 0x9de1308276814f 0x137624581a707dd 0x174e1ee81a70825 0x43a13cc15904f1) (w 0x3a428b45d581ba 0xbb427840e9857a 0x9fc2cd829a8baf 0xa6e14584a684ff)) (q (w 0x14fa2cdc0830b89 0xe962b083a509fa 0xfa61f481a90905 0x12b22e2c04508a5) (w 0x25419145d985ce 0xaf40864095812e 0x15ae2b582aa812f 0x13922edc11507bd))))) (q (q (q (q (w 0xc341be45dd8376 0x2022efc23906fb 0x8fc2e545e184ba 0xc2a2f2c0810bc7) (w 0x38c22c45e78036 0x1ac1fd45e9890a 0x3dc23143fb80ea 0x19c0fa45eb88aa)) (q (w 0x17be18a85b08bdb 0xf6e06880cf07b5 0x116a2f8c3150995 0xfee1fd83f500da) (w 0xc1a081c103063d 0xf424145f3861e 0x17d607184a28907 0xb3a2fbc2b10aa9))) (q (q (w 0xbda167c30f0352 0x8c40a645f989a2 0x8d4118836e829b 0x17f60c382ae8bf7) (w 0x5322bec20b0af9 0xea4150414d846a 0x164e1d585928543 0x10522ffc37b00a9)) (q (w 0xa842f946018132 0x142418f42a18562 0x8e40d385b08a13 0x12bc0044603882a) (w 0x4c2302c047008a 0xc341b6460781ba 0x10b409086010492 0x2ea300c46d08b6)))) (q (q (q (w 0x432304c0930c0a 0x18241b646058c0a 0x48418686050036 0x116c300813908da) (w 0x181603983188c03 0xb4a304c0dd0969 0x160c1b685390126 0x2042e0831a85a7)) (q (w 0x96c10a85268c17 0x4841b6460d84b2 0x180630084948c1f 0xb4a308c23d0a65) (w 0xb4e090837d045e 0xb4a302c0710c09 0x9241d58495061a 0xdf2169c45b08da))) (q (q (w 0x6ec040809309ca 0x13a429c82e30a16 0x116c1d581210b06 0x1234188808108da) (w 0x3dc1d7448d892a 0x184e033812e89cb 0x184c05e46158172 0xad2309c109005e)) (q (w 0xbc1a880bb09d2 0xad607b81090c26 0x1852309c1150ac1 0xc7c1b683570126) (w 0x4c230bc5e701c6 0x13a4273850b069e 0x185a1a1c343068a 0x116c090827105e2)))))) (q (q (q (q (q (w 0x72c1a681c2868b 0xb8c294838d00a6 0x151c29c84fd04c6 0x2e430a806706a2) (w 0x125415a81ef0126 0x4f2029c3ab0242 0x26c20a42b58a0a 0xe3413185428137)) (q (w 0xad407a809b0642 0x11ec04980b900ce 0x96204dc1210882 0xf0c294822f0ab2) (w 0xad61ae84cd076e 0x26e186809b0a16 0x48407b82b50279 0xd0c02942b5861a))) (q (q (w 0x38404d40538242 0x116c1a282b500a6 0x12341d58495061a 0x1804227846d05a6) (w 0xec01b832080a7 0xee1fd842c806f 0x12d204dc0f70279 0x8bc1ac40e181d2)) (q (w 0xad601a819881d3 0x1352169c3a10301 0x10820a0c0f70282 0x80412742e385ce) (w 0x419a80a08687 0x2862e982908003 0x28411c84dd0521 0x6941f640a18686)))) (q (q (q (w 0x109a148c4ef07ca 0x1bc1f943358b9a 0x13e21a1c1d907f6 0x564267434581c6) (w 0x694265434d81c6 0x8dc119836e869f 0xb7c1a983668467 0xd460d685f0846f)) (q (w 0x9e21a3c3470211 0x56413d427981c6 0xd760cf83be84f7 0xda20f7c12103dd) (w 0x31420741bd837a 0xe86071827686d3 0xefe1f386030929 0xf9e239853708ed))) (q (q (w 0x10e21f6c5db086d 0xefc24044158a6a 0x110608a83ee877f 0x113e235803d0851) (w 0x10a421c84bf086d 0x122408a83e488f7 0xf8c04c83dc8903 0xd7e1af8115091b)) (q (w 0xfe225fc0990a11 0x34c1ee44cd841a 0x1012069c3db07e2 0x8341fb43db841a) (w 0x104c11c848a89ab 0x13340d284ba89d3 0x1336126824f04a2 0xc0624a83ab0601))))) (q (q (q (q (w 0xf4c1b3838106c9 0x153417a436580da 0x3a406483648757 0xd4a074c2030192) (w 0x2c605a80b1007a 0x80e03380c9046d 0xc9a113c17b044d 0x6221b2c4950b82)) (q (w 0x5b410d81d502a6 0x17403081f903ea 0x1762bb8135000e 0x7dc0e884bd05b5) (w 0x3bc082801f0ace 0x16b41b2805d070a 0x3a4101824d01fe 0x164c247405d811a))) (q (q (w 0x12b2030c5c10926 0x6942744105864e 0x834082824f04a6 0x17602e80c90992) (w 0x4d623c80f70955 0x130c0cf83b30755 0x170403082e70996 0xc2417782ed092a)) (q (w 0x324046824d00ba 0xb7c244405d81d2 0x15dc00f80b680c3 0x7e0fa81f7051e) (w 0x14b2046c5510505 0x3a614580c98986 0x10e2046c1ed0119 0x176106805d064e)))) (q (q (q (w 0x5b621b81a50855 0x62608a83cd03c1 0x74625485d902dd 0x129425383d90945) (w 0x4d609a84be83ab 0x4dc20285df07e1 0xb9c2fc405d80ba 0xe1c05083be83c3)) (q (w 0x174a0f6c0d30986 0x107a0fac4dd0472 0x132c11c83dd035a 0x12b20d6c0d306b2) (w 0x34c0d683ef06a2 0x7e61d38612835b 0x2f2101c0850761 0x122020c0410112))) (q (q (w 0x3bc03f420d8052 0x5d4010407f800a 0xd72010c04d009e 0x170426184cb0766) (w 0x13609b80d3049a 0x22405c820d0179 0x13c15d804c809f 0x6b407f805d06e6)) (q (w 0x3fc1b9804f0b82 0x13609b805d049a 0x2f2069c13703d9 0xbbc044807f0232) (w 0x3fc02680d301df 0x143c02e404d80ba 0x2401f802081a7 0x174026820301a6))))))) (q (q (q (q (q (q (w 0x4a41a14021826e 0x17612381d2809b 0xb32069c2430af9 0xd7c1f641198626) (w 0x6b613682d28253 0xd320e9c24b05bd 0x92c19c41ed848e 0x28612080a0841b)) (q (w 0x1292069c31501a5 0x17641cd41d183a2 0x15ca10dc4030926 0xf3408c406d80da) (w 0xb9c30541198562 0x4dc120c021093e 0x151401f80088487 0x80c27b82030176))) (q (q (w 0x9742cb8218807f 0x9362bc81b90433 0x123c24981190921 0x64c1934119892a) (w 0x134410d426d86fa 0xa6c10280c88437 0x16d42b0428f880a 0xe9c0fd82050802)) (q (w 0xa3c17385f30636 0x9b422041198232 0x11b208cc21b0232 0x15fc05d421b8abe) (w 0xc24110818700fe 0x93419882a7055a 0x3fc12181370232 0xac2c0407f84ca)))) (q (q (q (w 0x2ec126804902a2 0xdcc28784f5026e 0xfc121807f01fe 0x129c144853c807f) (w 0xb6c0bb82188093 0x12417d407f84ba 0xd424a820500ba 0x9b41f784050916)) (q (w 0xecc1bb807f033e 0x1fc0db84c3060e 0xd6121803f026e 0xfe06483270535) (w 0xfca024c0c707b9 0x304210407f8aea 0x108403680c78872 0x10e424a840508f2))) (q (q (w 0x9041eb832d04da 0x3042b94035806a 0x326283825c80db 0x183411e823f0a4e) (w 0xd609b80348233 0x12603f80c10091 0x1fe12c82150b49 0x1420bbc1a900b9)) (q (w 0x412028c25d02f2 0x9842a04179807e 0x11b4100846e842b 0x90629484048433) (w 0x90612082050601 0x5e2121c2c1054d 0x174409b85d70b82 0xf44120426d806a))))) (q (q (q (q (w 0x5e40fd8259045e 0xa7c2eb813704da 0x38414f4241806a 0x126a01ac0350482) (w 0x38624e849f07b2 0x127c17384b70bf1 0x8bc12c4241893a 0x152a147c37d04db)) (q (w 0x7dc033808900da 0x9842ca815705c6 0x784255840508f2 0xd4177828b05ee) (w 0xecc18f84d3026e 0x7ec1e983930986 0xf0c0ea41e182f2 0x8ec2c241d58986))) (q (q (w 0x474134841f0566 0x74423b82f70412 0x12b42ec84a90806 0x7540f0844908fa) (w 0x160c0bc83b30a72 0xdf208ec1370986 0xa3c12041d5845e 0x7860bc81fb0042)) (q (w 0x55c0ce85130909 0x4cc15481f702f6 0x434085802f01ba 0xe540f0829f0582) (w 0x7ec13285f306ee 0xd4177811d02f2 0x78414784ba83c3 0x5e609b817903f6)))) (q (q (q (w 0x1b40598069006d 0x10e406380db0132 0x112c14f80ef0226 0x11e421084a108fe) (w 0x9740cf82d10486 0x134c17b849f05d2 0xe8c1d981fb07b6 0x1014261803f063e)) (q (w 0x9940bc84ad0536 0xde09b811d006a 0xfb41ef82cf0855 0xc428d803f886a) (w 0x130c1e180e080d3 0xfac29185a680db 0x12c047840081b7 0x36c0d482cf064e))) (q (q (w 0xf0c059812906a6 0x130c01f84d30666 0x12e0348031063e 0x10e41f780990419) (w 0x12c23c84210916 0x10ac0d4847a8097 0xc421a83ed07be 0x10dc01f843880d3)) (q (w 0x97426b81b8807f 0x1840fd8067032a 0x102030c49d020a 0x22405c804f0146) (w 0x12c030404186e6 0xf1201fc03f0092 0x10e421a82b10a96 0x15a42b8404b886e)))))) (q (q (q (q (q (w 0xa3a027c1b10a4e 0x1440278133011a 0x13e133813705de 0x13c23c81350841) (w 0x1b4020803f0096 0xd409b803705de 0xbbc1b5829f0042 0xd40538037006a)) (q (w 0x6ec1134037806e 0x14742db82a30126 0xc7c197826101ee 0x10d40ea85830732) (w 0xfe17384290866 0xfc0588067003d 0xcb4177832703f6 0x2ca00fc29f07ae))) (q (q (w 0x11bc04c80c10906 0x4dc19683fd082e 0x86010842f07ae 0xfe21c81d50b55) (w 0x96a00fc049003d 0x4dc00f81b703aa 0xbbc2d680ef007e 0xd40778021006e)) (q (w 0xf4245401f853e 0x101404c80c70166 0xfc00f84790842 0x4dc01b83d7065a) (w 0xd414f80ef0042 0xbbc2e48037070a 0x140a00fc037006a 0xb042fe40218106)))) (q (q (q (w 0xde0fd85ec806b 0x6f2010c2ef0041 0xa6416a403f8382 0xabc1108331049a) (w 0x20409b83290406 0x1062f3830905da 0x15b424082730915 0x12623584850a2e)) (q (w 0x50408a85170ad9 0xd6c024824708da 0xbc023853b0082 0x14bc0428093017a) (w 0x179c17683090406 0x10612480850172 0x740fb81c502bd 0x121200ec0810ad2))) (q (q (w 0x5ba024c4330496 0x92c244404b8a92 0x39c2bb404f886e 0x1604582ef000a) (w 0x1416284db0081 0x54c2dd40058082 0x104177808b003a 0x1542002c0050102)) (q (w 0x99c14382830576 0x1407685b302c2 0x60a002c04105de 0x14040801d0006) (w 0x179c02082ef0116 0x122a001c04105de 0x722002c4390496 0x204116822b047a))))) (q (q (q (q (w 0x166c0018008803b 0x10612482ef0006 0xbd40ab81bb0b21 0xf3c1db8595017e) (w 0xc141e183c90722 0x14629f828b04c2 0x7ac2b481850449 0x98426340618102)) (q (w 0xac416583a3072e 0x92c243406d860a 0x6ec05f4083886a 0x5ec1d18225079e) (w 0xa2c173806d0596 0x1b604182b1060a 0x1b2042c1c50b1d 0x1240408257033e))) (q (q (w 0x184045c005009e 0x852046c0410492 0x22c047c1fb05ce 0xc04685570376) (w 0x14027824905de 0x142045c0490106 0x22c117805185ce 0x12402780050106)) (q (w 0x15aa045c24905de 0x106020808b030e 0x114c020408b8a1e 0x236001808b0012) (w 0x23400ec02b0039 0xc0458009014a 0x10400185010082 0x29400e80ba8057)))) (q (q (q (w 0x20200ec50f0012 0xc00e404184b6 0xbbc2cd401d8492 0x95c03080b68117) (w 0x22c00482ef0102 0x7401582bd0006 0x18600e80810bc6 0x18603084db0039)) (q (w 0xbbc29985690109 0x1840d781b3003a 0x11aa015c0810056 0x92c1a984810282) (w 0xc4041804f00d2 0x11ac125842880c3 0x2042f1801c80d3 0x92c1ef40858082))) (q (q (w 0x61c112408b87ca 0x7140108009005a 0x9240aa8569047a 0xc04081b3035e) (w 0x149c0304021810a 0x96415f8425041e 0xbb4040830b014e 0x92401080850056)) (q (w 0xe941b5808280c3 0x5cc2888425022a 0x149c0aa808b02ba 0x8bc11f823d000a) (w 0x204124804f00c2 0x2140cf802b05da 0xc27940218042 0xe00e80210112))))))))) (q (q (q (q (q (q (q (q (w 0xc213824b08b1 0xa2406e8282803b 0x5bc09080688043 0xb9c17c83b3079e) (w 0x95c0fd8305000a 0x124041801d0102 0xb60c8802c8057 0xbe421281f90775)) (q (w 0x12413e82e70586 0xc140fd808f03ce 0x96402781bb0492 0x14cc1338083033e) (w 0xb40e285270116 0x1404080410492 0x83c259856a80c3 0x18402082490102))) (q (q (w 0xaa030c08104b2 0xae124806105d6 0x1b40e28533009d 0x204015819f005a) (w 0x92403082eb0092 0x7a42b2402b800a 0x18401582590ad2 0xea015c0810492)) (q (w 0x8417b403b809a 0xf241ab83b7025e 0x7dc29f80670796 0xbac14b815d009e) (w 0xac1178081060a 0x141738083003a 0x1362f2802a8043 0x14aa010c2670041)))) (q (q (q (w 0xa1415280dd04be 0x6ec00e8021057e 0x8600282e703e2 0xb041ab855b0849) (w 0x20c17b82a5077a 0x12413280510516 0x19c10e82e70042 0x8bc18284d703e2)) (q (w 0x13c002801d04aa 0x5540b581730a66 0x204015823d047e 0xa9c041401d809a) (w 0xb9c14582fd0562 0xc2426282eb0092 0x14299804f003a 0x1340cf823d045e))) (q (q (w 0x16124802b0102 0xec200ec3050ab1 0x179c0024021810e 0x1041dc80808057) (w 0x87c05c40418bc2 0x136123848a8093 0x1782027c20507f1 0x14604080410422)) (q (w 0x1252030c0a50add 0xf541da404d809a 0xcc411782e7003a 0x10404083050bc2) (w 0x11aa00ec051009a 0x91c22c404183b6 0x7ca028c00308b6 0x20412a80050092))))) (q (q (q (q (w 0x9640404049803a 0x1b60f4802c80d3 0x1a2041c16b03e1 0x1364040406d80da) (w 0x1ec0018138810b 0x74195816b0092 0x7403680050102 0x3ac27140498056)) (q (w 0xe9408a853b021a 0x16c13382f10502 0x15b4297801b0056 0x14cc293817302d6) (w 0xc1ad804d0656 0x8bc024819f000a 0xae040823d003a 0x214111805f00d1))) (q (q (w 0x124015801d005a 0x7426282a6803b 0x14c1238040803b 0xe0018051009a) (w 0x142f3801b0039 0x46c09340038006 0xd8c05d400580c6 0x7602b80908037)) (q (w 0x130a015c0650121 0xc34256402d8006 0x540fb40418626 0xad41f740158032) (w 0x126001848b09ba 0x13600180e3068d 0x167a028c1b504b9 0x38c232405780fa)))) (q (q (q (w 0xc05a405b894a 0x18e001825280bf 0x2ca032c003049d 0xc12840698006) (w 0x1f600181e480db 0x662040c00303c5 0xc0cd40858006 0x22e001819c8113)) (q (w 0xd62046c0030a35 0xc193408f8006 0x2c6001812c8123 0xc6a059c0030b15) (w 0xc18f40b58006 0x2fe00183d2816f 0xf5a063c0030b05 0xc18340db8006))) (q (q (w 0x39e001858881c3 0x65a076c00306cd 0xc14f40ef8006 0x44e00184ca820b) (w 0x133a08ac0030781 0xc2d8411b8006 0x49e0018584823b 0xdb2094c00306f9)) (q (w 0xc2f8412d8006 0x4d600185ee8267 0x13920a0c0030541 0xc1d741538006) (w 0x40e001810282af 0x13320afc0030689 0xc30741618006 0x3a600180e882df)))))) (q (q (q (q (q (w 0x8da0b9c0030311 0xc00f41798006 0xe001834e803f 0x109a0c1c38300f9) (w 0x3c201dc3fb0076 0x2640344017802e 0x17ec013832281e3 0x2da0c2c06d010a)) (q (w 0x7412c418989a6 0x64607b80e6803b 0xdc40f982eb02c9 0x65e19e80c682cb) (w 0x14c24a830d003d 0x66e0fd80908333 0x5c4015419d84b2 0xea4070415182a2))) (q (q (w 0xc3c016858682e3 0x5c08541af8562 0xb41c34017821a 0x17c03980948363) (w 0x5ec042405f80d2 0x55419585b8812b 0xc4c0ef8460836b 0x6260c48068837b)) (q (w 0x71618882390239 0x60e0ac818301b5 0x726117812908cd 0x49a02cc04700b1) (w 0x5c4151412785ce 0x7562c680b682e3 0x154a073c12101cd 0x814037807d06aa)))) (q (q (q (w 0x77e01e808a83b7 0x2020f0c5150931 0x2fc1c0808f0bba 0xa441f4849c83c7) (w 0x79e0d4808883cb 0x7a0f4c06f00f9 0x16f400441eb8aba 0x5420f8c4af0b9e)) (q (w 0xaf416b415182ea 0x59603d816483ef 0x61201fc149007d 0xc4c07441858622) (w 0x49e186812681d3 0x7aa001c3170005 0x184400f80410682 0x10411f823d02aa))) (q (q (w 0x1020aac1eb003e 0x9620fcc01f070a 0x16ac09b8579036a 0x7c02081550662) (w 0xae416a413783d6 0x5541988299026e 0x7e40f5801f0082 0x44c0fa808e803f)) (q (w 0x32c0d3811c811f 0x47629b84328197 0xfa09bc1b102c1 0x69423b403f851a) (w 0x62c0a380ee82ab 0x18c0d185fa81df 0xb9c0d7406380ca 0xec102818280cb))))) (q (q (q (q (w 0x97201dc3f3085a 0x11ca0a3c5510af6 0x118a0b0c47504c2 0x80408941a78a4a) (w 0x3f619f80fc8227 0x20208ec54b0239 0x6bc13140818706 0x14dc05f852100aa)) (q (w 0xe341bd802d0766 0x804105814d066e 0x106411882350122 0x105c17383130822) (w 0x9b409440558252 0x15602a809103f6 0x45621c8115086d 0x22041c0830b1d))) (q (q (w 0x53605d84ff008e 0x1fe0a7832b00fd 0x53e11785af04d5 0x1f60ac820100f9) (w 0x7a20d7c1a50389 0x6fc17241b1840a 0xe7c18c833b023e 0xb240c081ad073a)) (q (w 0x5a4011800f01e6 0xd2413b81090206 0x14e40708395016e 0x9840b8818d018e) (w 0xc340fd80b48047 0x38620282e7080a 0xb41e185a904b1 0xb9c202830d01c2)))) (q (q (q (w 0xc3c09640e1880a 0xd5c304812a8207 0x6060908152823f 0x6361f0803308b1) (w 0x3820a8c07902a1 0x1fc09c406b80d6 0x1042ae80e1803e 0x6b600f81388083)) (q (w 0x5da0dac1b705ad 0xf40c441778066 0x10406d41898082 0x48408081d481b7) (w 0x24c033804101ce 0x39e01780bb017a 0xbda080c04105f5 0x10417f41b78082))) (q (q (w 0x1b6020806c837f 0x2c2046c0410119 0x10405940b18082 0xb6020802c8167) (w 0x2da0eac04105f1 0x10405f40b78082 0x31e02080c6817f 0x46a076c04101d9)) (q (w 0x104096411b8082 0x54e0208152825b 0x57a0abc04102ad 0x1040e9415f8082) (w 0x28602080a083a7 0xf9a0f4c04103d9 0x1040b741eb8082 0x5ce020817282df))))))) (q (q (q (q (q (q (w 0x1320bcc04102f1 0x1040c1404d8082 0x5c602081708307 0x23a0f1c04103c5) (w 0x1040cb408f8082 0x4de0208136832f 0x64201dc0410075 0x10405a41918082)) (q (w 0x18e0208062816b 0x472065c0410195 0x104089411d8082 0x8e02080228227) (w 0x5ba020c0410301 0x48405841818126 0x11d408d847283db 0x7e6145827683eb))) (q (q (w 0x11d423983a108a9 0x11bc001846a8407 0x31421a420588ee 0x4840c84209883a) (w 0x83610f81f28323 0x1034107c2390251 0x8760cd8466842b 0x109c1fa81f107c1)) (q (w 0x33e06280cf01a2 0x65210ac21508cd 0x33c22e4221843a 0x4e2067c40d0442) (w 0x168c22e413983e2 0xf8406680d107ea 0x336067840d0272 0xfd422e860d07c1)))) (q (q (q (w 0x109c06080c50186 0x3060e4840d019a 0x5ba066c22f0251 0xb9c0ea40cf8132) (w 0x10140ed84788273 0x1bc2a941d588ce 0x2fa0edc45d08de 0x3ac08841f18a42)) (q (w 0x10408240eb808e 0x7c22e849b0223 0x117408f80b68443 0x8862378221003e) (w 0x14341fe81db00a5 0x1140238009095e 0x154a022c0bf09ce 0x117405e804780ce))) (q (q (w 0x2fc273846f003e 0x127a022c01f008a 0x76e24d849d00ca 0x117420b809903dd) (w 0x11bc022842f003e 0x1160ed84b501ba 0x33e23780cf082d 0x7c40a4814b0489)) (q (w 0x7c22b414988d2 0xc0c2b441498292 0x62401286048297 0xa2c08041db8292) (w 0x36413d84448203 0x68c0a241ef81aa 0x1cc042808b063a 0x52406d808d06f2))))) (q (q (q (q (w 0x5160a483208117 0xcda0d1c1490645 0x5241b741f18292 0x89e0a48292844b) (w 0x3ea116c1490529 0x52430240fb8292 0x8ce0a482328463 0x612000c1490001)) (q (w 0x52402f41858292 0x18e0a4806280bf 0x5a011c1490045 0x2a40bc41498582) (w 0x101c0e2843882f3 0xb740404237885e 0x1bc05a80b101b6 0x2060bf80f880df))) (q (q (w 0x2d609e8025027d 0x4d207cc3610a15 0xde40d080850316 0xda4214408581b6) (w 0x19c0c080b8827b 0x4ae071812a827f 0x2e20bfc12907dd 0x2dc0498357008e)) (q (w 0x144195404782de 0x15a419583028303 0x60412c418b8422 0x1420c5c18b0303) (w 0x52c12c40518422 0x108402a841e8297 0x5fe061817e80ab 0x1540bf81290871)))) (q (q (q (w 0x6b41098259045e 0x5fc308825c82ff 0x4640d6821304b2 0xdc2a9417f835a) (w 0x83c20a40378122 0x846203817f085e 0x12d2104c2090935 0x41405583570c0e)) (q (w 0x4840a9812d016e 0x33c00f80c1027a 0x2ae00f80c10412 0xde404ac0950555) (w 0x104c0b780db015a 0x67c06780c5027a 0x84405582b90716 0x2ae0bf801f0182))) (q (q (w 0x2ac10880c500a9 0x5fc00f80c1019e 0x2428680ab8422 0x2ac26f84e10052) (w 0x66c00a4029835a 0x145c0b781ea815b 0xc24175802d0766 0x2b604982e7015a)) (q (w 0x108200ec2130039 0x841f7849f01a2 0x13840148013003a 0x6b405584df00f6) (w 0x138405684de8027 0x6b405580290026 0x10da009c01f0182 0x83c20e401d823a)))))) (q (q (q (q (q (w 0x175409840298956 0x2dc0468357005e 0x34007811a8157 0x940138170801b) (w 0x9e00f8148801f 0x6940fe81ff01dd 0x8142588159075a 0x11dc239846b08e2)) (q (w 0x3160d58132815b 0x34606b80d50211 0xe3a077c2190409 0x8d403641098346) (w 0x81c031406d8342 0x18e03680d3044a 0x4c2036c2c30209 0xb9c0df411b8276))) (q (q (w 0x4b60aa846a823b 0x77a09dc0a70209 0x504225414982f6 0x35e06b80d9088e) (w 0x16fc12c815d0655 0x366175806700d6 0xbac0bc84f10209 0x55206cc0d902ab)) (q (w 0x36606c821300d6 0x1ba0aac07503d9 0x57608c83f70abe 0x1d4046803307c6) (w 0x3640cc815508d6 0x3c40c0818c81b3 0x115406d840d065a 0x36600f80d9043a)))) (q (q (q (w 0x54c0ad40cf819e 0x8b404f83750116 0xf40688189010a 0x48405b83490276) (w 0x1cc038807504e2 0xb6414481b6807b 0x6140cf812d0576 0x34c21e847105ce)) (q (w 0x414227818908f2 0xe1c1d9837909e2 0x1c4054802d01b6 0x66401e82eb00e6) (w 0x4ba01ec0cf00ea 0x414161810f01ba 0x2340e984e7005e 0x42201ec03d017e))) (q (q (w 0x55c170826301ea 0x48421f854902a6 0x29c08280bf0a42 0x1d403880730332) (w 0x2c401e846b04e2 0xf601e846b0242 0x41419a80f10819 0xcb405482eb09e2)) (q (w 0x119a042c01f01b6 0x115404284fb0272 0x7c06c802d0766 0x554060403d807a) (w 0x2160098199003e 0x24423c408b807a 0x4c042809f8432 0x1bc1fb40a7807a))))) (q (q (q (q (w 0x4c0ae819880df 0x103a058c01f0182 0x29c05883e30186 0x6e201ec03d0116) (w 0x412045c25b0662 0x50423340a78216 0x69c23184650bd6 0xa6014849a8163)) (q (w 0xf401480410161 0xf1a020c105003e 0x11401484590516 0x7c23284610082) (w 0x119c01e802d0746 0xac408e4041803e 0xb41e1803d094e 0xb840e681c28163))) (q (q (w 0x2c413080c385ca 0x1d4039822d06fe 0x48404e80bf0a42 0x2fc273855301ae) (w 0x2fc290812103a2 0x5bc0208029007a 0x1d42a940418082 0x10401e80268163)) (q (w 0x35e04c8416819f 0x4c206cc16f08b9 0x98a07ac1d30bd2 0xe3c1bf80c30256) (w 0x34605780d1045a 0xd24290829d013a 0x3d403a8073016e 0x2fc27381210082)))) (q (q (q (w 0x7c01e80cf020a 0x53c1d6404182de 0x2a40498459066a 0x82c0624109820a) (w 0x42e0c48458818b 0x36c1c383790212 0x7c2328105005a 0x33c00f804108ba)) (q (w 0x38c08d804c8083 0x1060428040819f 0xdfc06182610a31 0x1d40398409045a) (w 0x264090803d0152 0x2fc29080ab013a 0x43204cc121057a 0x2ae1968069005e))) (q (q (w 0x25a061c01f0b85 0xcb40348109805e 0x3c204cc09901f2 0x36c196840d0212) (w 0xa4020801f0132 0x414061810a8133 0xa404c801f0222 0x2dc08f80408133)) (q (w 0x2ac06d40c38186 0x30c04c80410572 0x48403980d08157 0x2fc29084e7013a) (w 0x41204ec0b70692 0x1d404e40c381ea 0xa7405f84e70186 0x2ac0b78121020a)))))))) (q (q (q (q (q (q (q (w 0x27600f803d0132 0x8b400881490549 0xae422c81d300c6 0xb41c3843b08be) (w 0x36c1bc826508ce 0x274082810b020a 0xf400f80990156 0x10606b80118082)) (q (w 0x104008801f01b1 0xaf400b4011810a 0x8ca00bc03d003e 0xeb4000808902ce) (w 0x11c4235812d040a 0xde4016838708de 0x68c057847701b6 0x3c22a807100e6))) (q (q (w 0x10621e847502c2 0xb940b8812301f5 0x8a411581bb02f6 0x115423583ad045e) (w 0x1484016838708de 0x340b08477017e 0x11cc23a801f011a 0x3c020803d0022)) (q (w 0xf400f847502c2 0x3604980ff0022 0x63c11880d303e1 0x8141d68039039e) (w 0x11bc21e847108d6 0xe64016838708ea 0xcb40348477018e 0x115400680ed01b6)))) (q (q (q (w 0x4401e8161003e 0xe4c0fc8474801b 0x7c22a80e3017e 0x34082803d08e6) (w 0x2a409e801108ee 0x32a006c01108de 0x68c1a581170466 0x3c0ed80f30002)) (q (w 0x113c0c4804d02be 0x80c0fa816908d6 0x10f423880a901c6 0xe4c23a846f08e6) (w 0x58400682c7017e 0x11540388073007a 0x11e2000c01f0022 0x103c0fb819f038a))) (q (q (w 0x342378001020a 0x2a422740018022 0x3c04b8104801f 0x44000808d005e) (w 0x156c0824001801a 0x4c0cc801700ea 0x2fc273800d0002 0x7c22a803d08e6)) (q (w 0x51407e40018022 0x1cc057804d004a 0x18c23c400d80e2 0x103c21e847100be) (w 0x3c0178530801f 0xb41c3800108de 0x7c22a80db065a 0x622007c01108d6))))) (q (q (q (q (w 0x11ac0078105001a 0x115401e8473087a 0x414e801f0022 0x3c22781048003) (w 0x440548001011a 0x4423780a9027a 0x3601381048003 0x5d40b581c70055)) (q (w 0x9740ca85c70372 0x1ac0cc81190426 0x3e033800100ea 0x1224242804f0201) (w 0x7ec0c083e28023 0x11ac0c18177002f 0x1d4000847308ee 0x36c1bc80c10332))) (q (q (w 0x9601e801f0026 0xcc24681190359 0x2a4076808d06a6 0x7ec0de402b8002) (w 0x1034078818d0302 0xac007845508ca 0xb41d980db065a 0x3e01e801f0002)) (q (w 0x66406080b10049 0x2dc1ab800f0026 0x600080e1003e 0x3e23980e908ed) (w 0x158a012c1210135 0x4fc09840238046 0x19c0f1402b8242 0x8da019c0a30172)))) (q (q (q (w 0xe6000842f02da 0x143401ec0590011 0xd601a84ed05e2 0x10601c8265003e) (w 0x1540f281c50091 0xabc004817b0042 0x143408280db06f2 0x23c0fd80148093)) (q (w 0x560438021017a 0x99402483090012 0x12601c850d0082 0x18426f822f026d) (w 0x12601c8049014a 0x16c25381af0835 0x2b401580e30bd2 0x10408280490332))) (q (q (w 0xe241bc829d003e 0xe405b835701b6 0x50c01a81048083 0xd5c132801f0056) (w 0xe4020846f016e 0x10e41078406806b 0x106000842f0073 0x7ec111801903e5)) (q (w 0x8404780b9017a 0x14340838009010e 0x29400d401984ca 0xbc413282b90032) (w 0x6602085ad003e 0xd5c01581430019 0x10400c846f016e 0x812006c01f006a)))))) (q (q (q (q (q (w 0x10c087401989aa 0x2e422684f68037 0x2f40178094806b 0xe600080388087) (w 0xce10080330011 0x12605085cf0359 0x1c05281870249 0xe240248032800f)) (q (w 0x1c01c819901b6 0xce006859d0072 0xe3400580b50289 0xb8425782630012) (w 0xcbc29083fd0382 0x2dc05f80b3032e 0x1c09082e70886 0xcc24f842f08de))) (q (q (w 0xa74000859d0332 0x44a005c00d04e2 0xba4192400d82da 0x63c17081cf044a) (w 0xc1d680c501be 0x10cc21b812103ae 0x10c421184290856 0x14841c980db0712)) (q (w 0xce0638399017e 0x1ec07180350209 0x11cc23b801903f2 0x12602584848073) (w 0xf4025c0250209 0x64201ec0b7065e 0x41401784b9019e 0x171405d84df00ce)))) (q (q (q (w 0xc01e80a50b32 0xe409081d10092 0xe4c05b83570a1a 0xa401980bf0a42) (w 0x804001402f8002 0x3bc09081d10092 0x2fc290802f0332 0x1552001c00b0052)) (q (w 0x50c07b85f70046 0x11424c81e1020a 0x125c2378443093a 0x2fc1c98029003e) (w 0x2c00180c70732 0x137c02b84f68007 0x81400c80ef03f6 0x41200cc0010852))) (q (q (w 0x2dc19784f10136 0x9fa011c2eb0242 0xac08280dd0586 0xcbc1ab8267004a) (w 0x8c00c402f816e 0x8e00580290006 0xc2400d81e50225 0xac017810501ba)) (q (w 0x2dc1978357004a 0x66400680290032 0xc00580230002 0x11bc022804a8007) (w 0xa405b832f0006 0x16427b40038016 0x66286800d829a 0xbcc0c785ff03e1))))) (q (q (q (q (w 0x14840998135039e 0x13ac0638399017e 0x6408282030512 0x11c405f8393003e) (w 0x36c1c480d302c2 0xaf428f401b83b2 0x6c0144023803e 0x6e23580410442)) (q (w 0x1f408280670069 0x11cc00d819903d2 0x36c1c1802908d6 0x41200dc0410442) (w 0x10400d80250046 0x6e05b832f0052 0xfdc00a84f709bd 0x11e417582e7056e))) (q (q (w 0x6c0208221013e 0x41200ac02d0766 0x6e012802b0c12 0x2dc1ab832f002a) (w 0xc00580410052 0x2e10a845c8007 0xaa001c01f0006 0xcbc1ab80250bea)) (q (w 0xa2c1014015816e 0x7c00a847708e6 0x3a00ac0bf0726 0x6c4200400f8436) (w 0xb41d9801c8047 0x5c260401d8002 0x41414582e702e6 0x6423c847308d6)))) (q (q (q (w 0xc24153401788ee 0x15942b485cb0106 0x38c253854f0376 0x4840158019020a) (w 0x2dc1ab8265002e 0x2fc290802d0766 0xa2c13c4017803a 0x6623b847308d6)) (q (w 0x32400481510371 0xffc014c4af0232 0x48401580e30166 0x168427681050032) (w 0x5c0cc82f1000e 0xe4c05b8357003e 0x2200bc01d017e 0x5ac0dc401988a2))) (q (q (w 0x9640ca825d041a 0xbe03d821309be 0xcac0c582170075 0x6a412d825d07be) (w 0x10ac1458115033e 0x7c21b8433086a 0x4142e280188067 0x401984af002a)) (q (w 0x5400681048033 0x3600080330a1a 0x9d40be826f007d 0x131c04082e105ca) (w 0x75413081d101ca 0xd5c00f81210056 0x31c1cc8521016e 0x8c05f839303de))))))) (q (q (q (q (q (w 0x4406d838302b2 0xecc0068199001e 0x640008033005a 0x128c03284a6801b) (w 0x592006c00d094a 0x52c0288021043e 0x3e017821309be 0x17419585ab0331)) (q (w 0xc416b819f0366 0xae40da8027020a 0x36c1bc842b0866 0x102c0dc40118002) (w 0xbac0c585cb0ad2 0x464066808a802b 0x540cc80b307e6 0x4840cb81bb0aca))) (q (q (w 0x10e42a580010852 0x19421c40158002 0x660008435086e 0x240cf80790085) (w 0x1ba004c4af0192 0x11ac00480218436 0xde400385a10332 0x24c26c400981b6)) (q (w 0x10140948103045e 0x2409080b30806 0x168400380290332 0x662003c2bf0b3a) (w 0x3ac08240098042 0xc009809e8043 0x7c0058041008e 0x72005c0150007)))) (q (q (q (w 0xda008c0030022 0xfcc059842d05d6 0x4842a781bb00fe 0xd5c29080110016) (w 0xc21c80b7017e 0xa005c0010852 0x4600180e1002e 0x4400180e1000d)) (q (w 0x38400640078016 0x242005c003000e 0xac4006c1270326 0x1c23c847508ee) (w 0x1b405340118006 0x153c0ee80908027 0x12a425583eb03ce 0x4c01280e7090e))) (q (q (w 0x7c007811900a6 0x148419780db06f2 0xac06e8121017e 0x972007c0b706ae) (w 0xbac0b1807702d6 0x840a3827f0502 0x14113401380da 0x4a400681cb036e)) (q (w 0x31c00780550802 0x12a406a802d0766 0x2fc29081210a9e 0x4c01284ab05ce) (w 0xcbc133802b01ba 0x2c00c80b706ae 0x160088003000e 0x22006c07f0005))))) (q (q (w 0xa5c006832b0b56 0x2600180050016 0x2dc19783570035 0xcac0ce8438801b) (w 0x244255400f852e 0x3c12c800d03f6 0x1414b80010656 0x2400580070006)) (w 0x8740e482588003 0x1801f0002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2260881 : (runProg 5 (evenMask 217) (s2260881,get4 s2260881 0) p2260881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h55 h57 h59 h60 h61 h80 h86 h94 h95 h96 h97 h103 h109 h111 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u88 := (R u94 (R u86 (R u82 Z1113 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u118 := (R u94 (R u86 (R u82 Z1120 82) 86) 94)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u78 := (R u96 (R u94 (R u86 Z1540 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2260881 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u60 Z2229 60),Z3935,(R (R u1 Z18 1) u2 2)⟩,⟨Z551,Z2643,(R Z4103 u103 103),Z551⟩,⟨Z1141,(R (R Z3200 u30 30) u61 61),Z1141,Z1141⟩,⟨(R Z1877 u45 45),Z3719,(R Z1877 u45 45),(R Z1877 u45 45)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u109 Z2311 109),(R (R Z3960 u78 78) u126 126),(R (R Z191 u66 66) u84 84)⟩,⟨(R Z643 u45 45),(R (R Z2722 u55 55) u61 61),(R Z4151 u126 126),(R Z643 u45 45)⟩,⟨(R u57 Z1248 57),Z3325,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2013,Z3817,Z2013,Z2013⟩⟩,⟨⟨Z331,(R u63 Z2388 63),Z3995,Z331⟩,⟨Z778,(R u127 Z2847 127),Z778,Z778⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z3536,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2080 57),Z3868,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R u65 Z452 65),(R u57 Z2499 57),Z4044,(R u65 Z452 65)⟩,⟨Z934,(R (R (R u57 Z2934 57) u59 59) u61 61),Z934,Z934⟩,⟨Z1792,Z3595,Z1792,Z1792⟩,⟨Z2183,Z3901,Z2183,Z2183⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u60 Z2239 60),(R Z3941 u78 78),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z557,Z2647,(R Z4110 u103 103),Z557⟩,⟨(R (R Z1155 u31 31) u55 55),(R u127 Z3257 127),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1901 u97 97) u103 103),Z3762,(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z3965 u93 93),(R u65 Z231 65)⟩,⟨Z724,(R (R Z2749 u85 85) u118 118),Z4158,Z724⟩,⟨Z1341,Z3333,Z1341,Z1341⟩,⟨Z2021,Z3830,Z2021,Z2021⟩⟩,⟨⟨(R Z349 u103 103),(R u63 Z2401 63),Z4009,(R Z349 u103 103)⟩,⟨Z784,Z2872,Z784,Z784⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3543,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R (R Z2114 u97 97) u121 121),Z3876,(R (R Z2114 u97 97) u121 121),(R (R Z2114 u97 97) u121 121)⟩⟩,⟨⟨Z513,(R u34 (R u18 Z2551 18) 34),(R Z4051 u93 93),Z513⟩,⟨Z961,(R u60 (R u57 Z2969 57) 60),Z961,Z961⟩,⟨(R u34 Z1802 34),Z3632,(R u34 Z1802 34),(R u34 Z1802 34)⟩,⟨Z2199,Z3909,Z2199,Z2199⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2254,(R Z3947 u78 78),(R u1 Z103 1)⟩,⟨(R Z613 u80 80),(R u60 Z2656 60),Z4119,(R Z613 u80 80)⟩,⟨(R (R Z1181 u85 85) u95 95),(R u63 Z3267 63),(R (R Z1181 u85 85) u95 95),(R (R Z1181 u85 85) u95 95)⟩,⟨(R u98 Z1932 98),Z3784,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z308,Z2341,Z3973,Z308⟩,⟨(R Z747 u31 31),Z2755,(R Z747 u31 31),(R Z747 u31 31)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3341,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z2052,Z3854,Z2052,Z2052⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z2459,Z4025,(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z792,(R Z2884 u55 55),Z792,Z792⟩,⟨(R u98 Z1736 98),Z3574,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u98 Z2145 98),Z3882,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨Z524,Z2594,(R Z4057 u93 93),Z524⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z3068 u121 121) u124 124),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u98 Z1836 98),Z3644,(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨(R Z2217 u111 111),(R Z3918 u78 78),(R Z2217 u111 111),(R Z2217 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2273 u124 124),(R Z3953 u78 78),(R u65 Z127 65)⟩,⟨Z621,(R (R (R Z2697 u84 84) u114 114) u124 124),Z4135,Z621⟩,⟨Z1235,Z3317,Z1235,Z1235⟩,⟨(R Z1982 u55 55),Z3803,(R Z1982 u55 55),(R Z1982 u55 55)⟩⟩,⟨⟨Z315,Z2345,(R Z3980 u126 126),Z315⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u127 Z2834 127),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R (R u92 (R (R Z1444 u84 84) u90 90) 92) u124 124),Z3467,(R (R u92 (R (R Z1444 u84 84) u90 90) 92) u124 124),(R (R u92 (R (R Z1444 u84 84) u90 90) 92) u124 124)⟩,⟨(R Z2060 u103 103),Z3861,(R Z2060 u103 103),(R Z2060 u103 103)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4038 u103 103),(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2910 u88 88) u128 128),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1763,Z3589,Z1763,Z1763⟩,⟨Z2170,Z3886,Z2170,Z2170⟩⟩,⟨⟨Z543,(R (R Z2619 u55 55) u59 59),(R (R Z4064 u93 93) u126 126),Z543⟩,⟨Z1043,(R u60 (R (R Z3094 u28 28) u59 59) 60),Z1043,Z1043⟩,⟨(R u98 Z1840 98),Z3686,(R u98 Z1840 98),(R u98 Z1840 98)⟩,⟨(R Z2222 u111 111),(R Z3928 u103 103),(R Z2222 u111 111),(R Z2222 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2230,Z3936,(R u65 Z24 65)⟩,⟨Z554,Z2644,(R Z4105 u103 103),Z554⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z3201 u30 30) u61 61),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u109 Z1886 109),Z3722,(R u109 Z1886 109),(R u109 Z1886 109)⟩⟩,⟨⟨(R u1 Z207 1),(R u109 Z2320 109),Z3961,(R u1 Z207 1)⟩,⟨(R u109 Z657 109),(R (R Z2726 u55 55) u61 61),Z4153,(R u109 Z657 109)⟩,⟨(R u57 Z1251 57),Z3327,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2016,Z3826,Z2016,Z2016⟩⟩,⟨⟨Z334,(R u63 Z2390 63),Z3999,Z334⟩,⟨Z779,(R u127 Z2850 127),Z779,Z779⟩,⟨(R (R Z1473 u31 31) u61 61),Z3538,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2086 u45 45),Z3873,(R Z2086 u45 45),(R Z2086 u45 45)⟩⟩,⟨⟨Z471,Z2511,Z4045,Z471⟩,⟨Z935,(R (R (R u57 Z2935 57) u59 59) u61 61),Z935,Z935⟩,⟨(R (R Z1794 u97 97) u103 103),Z3596,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩,⟨(R Z2193 u59 59),(R Z3902 u93 93),(R Z2193 u59 59),(R Z2193 u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R u60 Z2240 60),(R Z3943 u78 78),Z88⟩,⟨Z558,(R u60 Z2652 60),(R (R Z4113 u103 103) u126 126),Z558⟩,⟨(R (R (R Z1177 u85 85) u88 88) u95 95),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R (R (R Z1177 u85 85) u88 88) u95 95),(R (R (R Z1177 u85 85) u88 88) u95 95)⟩,⟨(R u34 Z1910 34),Z3763,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z3969 u103 103),(R u65 Z233 65)⟩,⟨Z725,(R (R (R Z2750 u85 85) u118 118) u125 125),(R Z4161 u126 126),Z725⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z3335,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩,⟨Z2028,Z3833,Z2028,Z2028⟩⟩,⟨⟨Z378,(R u63 Z2402 63),(R Z4015 u126 126),Z378⟩,⟨Z786,(R Z2880 u55 55),Z786,Z786⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3545,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R u34 Z2122 34),Z3879,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩,⟨⟨Z518,(R u34 (R u18 Z2557 18) 34),(R (R Z4053 u93 93) u103 103),Z518⟩,⟨Z962,(R u127 Z3061 127),Z962,Z962⟩,⟨(R u98 Z1826 98),Z3635,(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨Z2200,Z3913,Z2200,Z2200⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2256,(R (R Z3949 u78 78) u103 103),(R u65 Z115 65)⟩,⟨Z618,(R u60 Z2664 60),Z4120,Z618⟩,⟨Z1189,(R u63 (R u60 Z3269 60) 63),Z1189,Z1189⟩,⟨(R u98 Z1936 98),Z3787,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z309,Z2342,Z3975,Z309⟩,⟨(R Z748 u31 31),Z2761,(R Z748 u31 31),(R Z748 u31 31)⟩,⟨(R u92 Z1375 92),Z3399,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2054,Z3858,Z2054,Z2054⟩⟩,⟨⟨(R u1 Z424 1),Z2460,(R Z4033 u126 126),(R u1 Z424 1)⟩,⟨Z795,(R (R Z2906 u118 118) u128 128),Z795,Z795⟩,⟨(R u98 Z1739 98),Z3575,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u98 Z2148 98),Z3883,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨Z529,Z2598,(R Z4059 u93 93),Z529⟩,⟨(R u18 Z983 18),(R u60 Z3085 60),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u98 Z1837 98),Z3661,(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨(R Z2218 u111 111),Z3919,(R Z2218 u111 111),(R Z2218 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2275 u124 124),(R Z3955 u78 78),(R u65 Z128 65)⟩,⟨Z624,(R (R (R Z2699 u84 84) u114 114) u124 124),Z4136,Z624⟩,⟨Z1236,Z3318,Z1236,Z1236⟩,⟨(R Z1983 u55 55),Z3806,(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩,⟨⟨Z317,Z2349,Z3983,Z317⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u127 Z2837 127),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1464,Z3495,Z1464,Z1464⟩,⟨Z2064,Z3862,Z2064,Z2064⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4039,(R u65 Z447 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1770,Z3591,Z1770,Z1770⟩,⟨Z2171,Z3895,Z2171,Z2171⟩⟩,⟨⟨Z545,(R (R Z2620 u55 55) u59 59),Z4081,Z545⟩,⟨(R Z1044 u22 22),(R u60 (R (R Z3096 u28 28) u59 59) 60),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1852,Z3697,Z1852,Z1852⟩,⟨Z2223,Z3929,Z2223,Z2223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z2233 60),(R Z3939 u126 126),(R u65 Z25 65)⟩,⟨Z555,Z2645,(R Z4108 u103 103),Z555⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 Z3235 63),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u109 Z1887 109),Z3756,(R u109 Z1887 109),(R u109 Z1887 109)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3963,(R u1 Z211 1)⟩,⟨(R u109 Z659 109),(R (R Z2747 u118 118) u125 125),Z4154,(R u109 Z659 109)⟩,⟨(R (R (R (R Z1286 u81 81) u90 90) u93 93) u121 121),Z3328,(R (R (R (R Z1286 u81 81) u90 90) u93 93) u121 121),(R (R (R (R Z1286 u81 81) u90 90) u93 93) u121 121)⟩,⟨Z2019,Z3827,Z2019,Z2019⟩⟩,⟨⟨Z340,(R u63 Z2392 63),Z4005,Z340⟩,⟨Z781,(R Z2855 u103 103),Z781,Z781⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3539,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R u109 Z2091 109),Z3874,(R u109 Z2091 109),(R u109 Z2091 109)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z4046,(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨Z937,(R (R (R u57 Z2938 57) u59 59) u61 61),Z937,Z937⟩,⟨(R (R Z1795 u97 97) u103 103),Z3613,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩,⟨(R Z2195 u59 59),(R Z3906 u103 103),(R Z2195 u59 59),(R Z2195 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u60 Z2242 60),(R Z3944 u78 78),(R u1 Z100 1)⟩,⟨Z565,Z2653,Z4115,Z565⟩,⟨(R (R (R Z1179 u85 85) u88 88) u95 95),(R u63 (R u60 Z3265 60) 63),(R (R (R Z1179 u85 85) u88 88) u95 95),(R (R (R Z1179 u85 85) u88 88) u95 95)⟩,⟨(R u34 Z1911 34),Z3773,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3970,(R u65 Z238 65)⟩,⟨Z726,(R (R (R Z2751 u85 85) u118 118) u125 125),(R Z4164 u126 126),Z726⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z3337,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩,⟨Z2031,Z3835,Z2031,Z2031⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z2435,(R Z4022 u103 103),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z788,(R Z2881 u55 55),Z788,Z788⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3564,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R u34 Z2125 34),Z3880,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨Z519,(R u34 (R u18 Z2560 18) 34),(R Z4054 u93 93),Z519⟩,⟨Z963,(R u127 Z3062 127),Z963,Z963⟩,⟨(R u98 Z1827 98),Z3639,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨Z2205,Z3914,Z2205,Z2205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2262,(R Z3950 u78 78),(R u65 Z125 65)⟩,⟨Z619,(R u60 Z2665 60),(R Z4123 u126 126),Z619⟩,⟨Z1192,(R u63 (R u60 Z3270 60) 63),Z1192,Z1192⟩,⟨(R u98 Z1942 98),Z3789,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z310,Z2343,Z3976,Z310⟩,⟨(R Z749 u31 31),Z2767,(R Z749 u31 31),(R Z749 u31 31)⟩,⟨(R Z1393 u95 95),Z3445,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2055,Z3859,Z2055,Z2055⟩⟩,⟨⟨(R u1 Z426 1),Z2472,(R Z4034 u93 93),(R u1 Z426 1)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2907 u88 88) u118 118) u128 128),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3578,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨(R u98 Z2154 98),Z3884,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨Z531,(R (R Z2615 u55 55) u59 59),(R Z4060 u93 93),Z531⟩,⟨Z1037,(R u60 (R Z3092 u59 59) 60),Z1037,Z1037⟩,⟨(R u98 Z1838 98),Z3670,(R u98 Z1838 98),(R u98 Z1838 98)⟩,⟨(R Z2219 u111 111),Z3923,(R Z2219 u111 111),(R Z2219 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u109 Z2307 109),(R Z3956 u78 78),(R u65 Z129 65)⟩,⟨Z630,Z2700,Z4137,Z630⟩,⟨(R u57 Z1242 57),Z3319,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1984 u55 55),Z3810,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩,⟨⟨Z320,(R u109 Z2356 109),(R Z3985 u93 93),Z320⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u127 Z2841 127),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z3496,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2067 57),Z3864,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4041,(R u65 Z449 65)⟩,⟨Z917,(R u57 Z2922 57),Z917,Z917⟩,⟨Z1780,Z3593,Z1780,Z1780⟩,⟨Z2172,(R Z3896 u78 78),Z2172,Z2172⟩⟩,⟨⟨Z547,Z2641,Z4095,Z547⟩,⟨(R Z1048 u22 22),(R Z3198 u61 61),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1855,Z3704,Z1855,Z1855⟩,⟨Z2224,Z3931,Z2224,Z2224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u60 Z2235 60),(R Z3940 u78 78),(R u65 Z28 65)⟩,⟨Z556,Z2646,(R Z4109 u103 103),Z556⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u109 Z1898 109),Z3758,(R u109 Z1898 109),(R u109 Z1898 109)⟩⟩,⟨⟨(R u1 Z212 1),(R (R u109 Z2324 109) u111 111),Z3964,(R u1 Z212 1)⟩,⟨(R (R Z665 u78 78) u93 93),(R (R (R Z2748 u85 85) u118 118) u125 125),(R Z4157 u126 126),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1311 u28 28) u30 30),Z3331,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2020,Z3829,Z2020,Z2020⟩⟩,⟨⟨Z343,(R u63 Z2399 63),Z4007,Z343⟩,⟨Z782,Z2859,Z782,Z782⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3540,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R u109 Z2103 109),Z3875,(R u109 Z2103 109),(R u109 Z2103 109)⟩⟩,⟨⟨Z512,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),(R Z4049 u126 126),Z512⟩,⟨Z960,(R u60 (R u57 Z2966 57) 60),Z960,Z960⟩,⟨(R u34 Z1801 34),Z3620,(R u34 Z1801 34),(R u34 Z1801 34)⟩,⟨Z2198,Z3907,Z2198,Z2198⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2250,(R (R Z3945 u78 78) u93 93),(R u1 Z101 1)⟩,⟨Z574,(R u60 Z2655 60),Z4118,Z574⟩,⟨(R (R Z1180 u88 88) u95 95),(R u63 Z3266 63),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u34 Z1922 34),Z3774,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z300,Z2329,Z3972,Z300⟩,⟨Z735,(R (R Z2752 u85 85) u125 125),Z735,Z735⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z3339,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩,⟨Z2051,Z3837,Z2051,Z2051⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z2458,Z4023,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z790,(R Z2883 u55 55),Z790,Z790⟩,⟨(R u98 Z1735 98),Z3572,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u34 Z2128 34),Z3881,(R u34 Z2128 34),(R u34 Z2128 34)⟩⟩,⟨⟨Z522,(R u34 (R u18 Z2561 18) 34),(R Z4056 u93 93),Z522⟩,⟨(R (R Z966 u81 81) u84 84),(R u127 Z3063 127),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u98 Z1828 98),Z3641,(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨Z2212,(R Z3917 u126 126),Z2212,Z2212⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2267,(R Z3952 u78 78),(R u65 Z126 65)⟩,⟨Z620,Z2679,Z4133,Z620⟩,⟨(R (R Z1208 u22 22) u32 32),(R u63 Z3272 63),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z1979 u55 55),Z3801,(R Z1979 u55 55),(R Z1979 u55 55)⟩⟩,⟨⟨Z314,Z2344,Z3977,Z314⟩,⟨Z761,(R Z2779 u22 22),Z761,Z761⟩,⟨(R u96 (R u92 Z1426 92) 96),Z3465,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨Z2057,Z3860,Z2057,Z2057⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2482 u111 111) u128 128),Z4036,(R u65 Z437 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2909 u88 88) u118 118) u128 128),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1746,Z3579,Z1746,Z1746⟩,⟨(R u98 Z2161 98),Z3885,(R u98 Z2161 98),(R u98 Z2161 98)⟩⟩,⟨⟨Z539,(R (R Z2616 u55 55) u59 59),(R Z4061 u93 93),Z539⟩,⟨Z1038,(R u60 (R (R Z3093 u28 28) u59 59) 60),Z1038,Z1038⟩,⟨(R u98 Z1839 98),Z3684,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨(R Z2221 u111 111),(R Z3924 u93 93),(R Z2221 u111 111),(R Z2221 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u109 Z2309 109),(R Z3957 u78 78),(R u65 Z130 65)⟩,⟨Z632,(R (R Z2721 u55 55) u61 61),(R Z4140 u126 126),Z632⟩,⟨(R u57 Z1245 57),Z3321,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2011,Z3813,Z2011,Z2011⟩⟩,⟨⟨Z328,(R u109 Z2357 109),(R Z3993 u103 103),Z328⟩,⟨(R (R Z776 u95 95) u111 111),(R u127 Z2843 127),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z3524,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2074 57),Z3866,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R u65 Z450 65),Z2488,Z4042,(R u65 Z450 65)⟩,⟨Z926,(R (R (R u57 Z2933 57) u59 59) u61 61),Z926,Z926⟩,⟨Z1781,Z3594,Z1781,Z1781⟩,⟨Z2177,Z3897,Z2177,Z2177⟩⟩,⟨⟨Z550,Z2642,(R Z4101 u126 126),Z550⟩,⟨Z1129,(R (R Z3199 u30 30) u61 61),Z1129,Z1129⟩,⟨Z1868,Z3706,Z1868,Z1868⟩,⟨Z2228,Z3934,Z2228,Z2228⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2260881 ok2260881)
