import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131956831289446) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 7315529805) (lf 132506990739664)) (node (lf 43431850270727) (lf 132503030849709) (lf 132505178546321) (lf 3350935)) (node (lf 5838659603) (lf 1515577) (lf 66526963769417) (lf 117657408552976)) (node (lf 2147696662) (lf 3758489632) (lf 57181517660198) (lf 13825851470))) (node (node (lf 9597689991) (lf 15637749897) (lf 44535523139599) (lf 134706483716307)) (node (lf 79724190736521) (lf 92487031301390908245950482) (lf 133604958691475) (lf 3309867)) (node (lf 963870385950048390) (lf 136901614297241) (lf 6510321741) (lf 117657945423896)) (node (lf 2214830097) (lf 56630151028807) (lf 66527500755017) (lf 126456051843126))) (node (node (lf 110512261177481) (lf 4094042157) (lf 62127843434573) (lf 1103514964915290292)) (node (lf 5570224147) (lf 4094107701) (lf 14295916693) (lf 3162439)) (node (lf 1269787) (lf 12685107379) (lf 53332555800657) (lf 123155772080156)) (node (lf 1400995) (lf 127008023044231) (lf 8855486620552901755048) (lf 16107044931))) (node (node (lf 11476787339) (lf 97318524477583) (lf 101553310987325458780586000) (lf 1982650)) (node (lf 86321931657363) (lf 31339772796967) (lf 118211594469526) (lf 3211625)) (node (lf 102264984453258) (lf 4094124061) (lf 126459139874978) (lf 14362632278)) (node (lf 56628540153895) (lf 15638012041) (lf 132507057627309) (lf 133055269191766)))) (node (node (node (node (lf 1204363) (lf 136355548954736) (lf 1204363) (lf 1204363)) (lf 3288670217) (lf 14832738507) (lf 1085497268139327664)) (node (lf 9961593089371192508422) (lf 132503030833297) (lf 8855446076609772716176) (lf 3211543)) (node (lf 84023517546404981246148614) (lf 8120639543) (lf 103971162662587912732344344) (lf 126453501706256)) (node (lf 1318945) (lf 811075) (lf 128108608643239) (lf 1876142))) (node (node (lf 10134610055) (lf 10994520700901422022666) (lf 43985767317518) (lf 1099011914909499570)) (node (lf 114910844559497) (lf 133602945179827) (lf 133055135768722) (lf 3162419)) (node (lf 3246879176145877778440) (lf 1116994424628740264) (lf 761933) (lf 126454038577176)) (node (lf 88521223381137) (lf 56630151012359) (lf 108807456308923179341512744) (lf 12482797626))) (node (node (lf 1006739467) (lf 11879686315) (lf 44535523123217) (lf 66527500640313)) (node (lf 10134659219) (lf 12416622771) (lf 1098999269653364884) (lf 3244369)) (node (lf 237595) (lf 12550824107) (lf 53332488683552) (lf 131951865233436)) (node (lf 10773348927599370633250) (lf 1646665) (lf 7315480619) (lf 123159127523406))) (node (node (lf 13624500363) (lf 792729753094504590) (lf 114912858316945) (lf 7785513052)) (node (lf 99516339658901) (lf 30790016974870) (lf 53332287348821) (lf 3342709)) (node (lf 103914386186389) (lf 499741) (lf 827491) (lf 1876131)) (node (lf 96218610196615) (lf 630859) (lf 1974385) (lf 126458870415456)))) (node (node (node (lf 1105927) (lf 12416524455) (lf 15906513101) (lf 64329148424243)) (node (lf 113809185431687) (lf 32439284441139) (lf 7718215763) (lf 3260709)) (node (lf 118207768879239) (lf 3825541145) (lf 6241738779) (lf 85772107743256)) (node (lf 6509830173) (lf 1745097) (lf 1044962122311188646) (lf 16644423800))) (node (node (lf 13355901063) (lf 102816082649227) (lf 114912858267791) (lf 7852679221)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 6241820755) (lf 3211577)) (node (lf 101715094462601) (lf 1531963) (lf 6510321693) (lf 10469269532)) (node (lf 88521156264080) (lf 98531217821732469624815622) (lf 132506789404873) (lf 12483076154))) (node (node (lf 2885902347) (lf 11879686285) (lf 62128917192781) (lf 66527433523256)) (node (lf 10403111059) (lf 12685090997) (lf 48934106488855) (lf 3342675)) (node (lf 3959644171) (lf 1548349) (lf 15101296848) (lf 1425571)) (node (lf 1417385) (lf 5973352521) (lf 7248363562) (lf 131955220676686))) (node (node (lf 112709673787531) (lf 1450033) (lf 132506252353743) (lf 3162371)) (node (lf 954862087519248530) (lf 101717107957911) (lf 66526963769431) (lf 83572547584016)) (node (lf 8117414157133615939732) (lf 103915929829532) (lf 1876195) (lf 16107462768)) (node (lf 100617059360903) (lf 113813212455051) (lf 62129454063665) (lf 15435874405)))) (node (node (node (lf 4764852231) (lf 11879653513) (lf 15906480269) (lf 63779392602162)) (node (lf 783705509597364358) (lf 63225878470707) (lf 7718199315) (lf 3211559)) (node (lf 819738705199775878) (lf 101717107974297) (lf 6174621722) (lf 100065759117336)) (node (lf 270353) (lf 1876181) (lf 1908841) (lf 117659958689846))) (node (node (lf 92919001325703) (lf 1417261) (lf 114363102445710) (lf 136905641320661)) (node (lf 1204243) (lf 1482805) (lf 7852499029) (lf 3227973)) (node (lf 828750302635278484) (lf 32989308665898) (lf 123160135106716) (lf 102265050841116)) (node (lf 352291) (lf 118210990497927) (lf 136905372803273) (lf 133053390143546))) (node (node (lf 10403029131) (lf 15906218125) (lf 53331750363153) (lf 136905574121656)) (node (lf 14161240211) (lf 16443220149) (lf 48384350666774) (lf 3162467)) (node (lf 102814874558603) (lf 499771) (lf 123709823778976) (lf 12483584058)) (node (lf 1876141) (lf 15638012103) (lf 893005) (lf 14362124374))) (node (node (lf 1171471) (lf 7583703081) (lf 123709085556881) (lf 3260675)) (node (lf 1677910023) (lf 101167352135846) (lf 66526426882073) (lf 11678122000)) (node (lf 2214813719) (lf 3825606689) (lf 1892455) (lf 16644333688)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 62129386946608) (lf 16241279077))))) (node (node (node (node (node (lf 1138823) (lf 133056342933606) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 7315628109) (lf 132506990739632)) (node (lf 5301739535) (lf 97318524493969) (lf 132506252353681) (lf 3244301)) (node (lf 3691175943) (lf 3825655861) (lf 53332287234073) (lf 123154966773776)) (node (lf 2147696654) (lf 581699) (lf 57181517430822) (lf 14362722390))) (node (node (lf 10134560903) (lf 8560118009301034123400) (lf 44535523106831) (lf 134706483585203)) (node (lf 88520417992841) (lf 92487031319405306755432466) (lf 133605092909203) (lf 3326251)) (node (lf 1253401) (lf 136901614280857) (lf 794717) (lf 123155503644696)) (node (lf 6509830173) (lf 56630687899719) (lf 66527500754985) (lf 131953610063926))) (node (node (lf 756688309946753158) (lf 7315267629) (lf 44535523155985) (lf 2039929)) (node (lf 3422773267) (lf 7852204085) (lf 16443482325) (lf 3211591)) (node (lf 1946378259) (lf 103916399583387) (lf 53332555800609) (lf 10469810204)) (node (lf 1466531) (lf 963883583378350214) (lf 9150634525732254580904) (lf 16241279043))) (node (node (lf 13624270987) (lf 96218744414351) (lf 101553901283135817486237712) (lf 7852630109)) (node (lf 99516071190675) (lf 31339772796951) (lf 14430126230) (lf 3342697)) (node (lf 3394471143134332141588) (lf 4094074909) (lf 1089997568963535010) (lf 15033172003)) (node (lf 56628540137479) (lf 1044949476249747592) (lf 131957302001868) (lf 136353804124246)))) (node (node (node (node (lf 1335435) (lf 136355683172466) (lf 1335435) (lf 1335435)) (lf 7046832169) (lf 15906480331) (lf 1990771)) (node (lf 96216999387275) (lf 132503030800529) (lf 1728595) (lf 3178789)) (node (lf 100615582834835) (lf 66524279136297) (lf 103972048106303450790821912) (lf 131951059927056)) (node (lf 2214830105) (lf 630857) (lf 128108608413863) (lf 15436464230))) (node (node (lf 11208351879) (lf 102816082665643) (lf 43985767284750) (lf 2007157)) (node (lf 114910844690577) (lf 102816485367955) (lf 133055269986450) (lf 3277107)) (node (lf 84122774184073) (lf 1116994424628740248) (lf 761885) (lf 131951596797976)) (node (lf 123705863938201) (lf 56630687883271) (lf 108807751456828358694338600) (lf 113262180548666))) (node (node (lf 1812062219) (lf 12684992683) (lf 62128917192783) (lf 66528238960728)) (node (lf 10403094675) (lf 12685058227) (lf 1761367) (lf 3260753)) (node (lf 3959660571) (lf 12550824091) (lf 53332488618016) (lf 133051376877596)) (node (lf 1384611) (lf 5436416071) (lf 6644391979) (lf 13825253454))) (node (node (lf 7453250302387237781643) (lf 96768768688270) (lf 123709085573321) (lf 7785513020)) (node (lf 117108525703317) (lf 30790016876566) (lf 66526426882133) (lf 3252619)) (node (lf 121506572181645) (lf 103916399665309) (lf 860261) (lf 15435874339)) (node (lf 127005338443943) (lf 647243) (lf 62129722695761) (lf 131956428636256)))) (node (node (node (lf 1006706695) (lf 11342766217) (lf 14027432077) (lf 63228563054643)) (node (lf 113811198713999) (lf 63225610018867) (lf 7718232147) (lf 3309861)) (node (lf 118209782161559) (lf 8120639529) (lf 5570650139) (lf 10200834072)) (node (lf 2214797329) (lf 1876169) (lf 1044962122311188646) (lf 102266795671606))) (node (node (lf 13356032135) (lf 837765199746654370) (lf 114363102478534) (lf 8121131093)) (node (lf 7674638256168252850316) (lf 6863008549520194945170) (lf 7852433491) (lf 3350935)) (node (lf 101715631349897) (lf 33539064422427) (lf 123709890928797) (lf 10940022812)) (node (lf 123156108116112) (lf 118211393167559) (lf 132506789404841) (lf 15369453626))) (node (node (lf 5033385995) (lf 15906250925) (lf 53331750395921) (lf 16712106216)) (node (lf 12013723795) (lf 12416622741) (lf 47834326425623) (lf 3211609)) (node (lf 221195) (lf 4094124085) (lf 15101296800) (lf 12214255651)) (node (lf 1482921) (lf 7047094345) (lf 6577274922) (lf 133054732320846))) (node (node (lf 95118293082253) (lf 3288702993) (lf 123709085573265) (lf 3187075)) (node (lf 954862087519273109) (lf 101717107859607) (lf 53332287348761) (lf 85771570872336)) (node (lf 8117414157133615939724) (lf 4094107697) (lf 1908965) (lf 16241279011)) (node (lf 127005875364007) (lf 13826097355) (lf 62129655578704) (lf 15436914790)))) (node (node (node (lf 2617434119) (lf 15637815465) (lf 8707854109071898132620) (lf 63228495937586)) (node (lf 927820697673220230) (lf 63225610002451) (lf 102158438002440724053245970) (lf 3309863)) (node (lf 963853893275631750) (lf 136901614297269) (lf 5503533082) (lf 102264782405656)) (node (lf 6509830161) (lf 125358554317000) (lf 66528037642343) (lf 123157516910646))) (node (node (lf 110511187370119) (lf 3288703019) (lf 113813011087502) (lf 136905641320629)) (node (lf 1812111379) (lf 3825639475) (lf 7852433429) (lf 3260741)) (node (lf 828746454143238280) (lf 32989308665882) (lf 123160135041180) (lf 10469531676)) (node (lf 417827) (lf 127008023109831) (lf 136905372803241) (lf 136351925076026))) (node (node (lf 11476770955) (lf 8707709976289488486540) (lf 62127843385361) (lf 16712007864)) (node (lf 14161436819) (lf 16443154581) (lf 47834259308566) (lf 3309923)) (node (lf 85772310036618) (lf 33539064504349) (lf 1859683) (lf 13825064995)) (node (lf 1876149) (lf 13490512009) (lf 892973) (lf 15369683030))) (node (node (lf 1140973579) (lf 7583703057) (lf 132505178579089) (lf 3285391)) (node (lf 3691192343) (lf 101167352135830) (lf 66526963769429) (lf 100065222246416)) (node (lf 2214813711) (lf 4026990640) (lf 57731273482311) (lf 12215238710)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 132507057856721) (lf 16242221170))))) (node (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 7315496973) (lf 132506990543024)) (node (lf 5301723147) (lf 132503030849705) (lf 8265082710607389065360) (lf 3244303)) (node (lf 5838659591) (lf 3825655849) (lf 66526963769369) (lf 9664503824)) (node (lf 2147663886) (lf 614467) (lf 56631426072614) (lf 15033811040))) (node (node (lf 11208302727) (lf 1400875) (lf 43435743043599) (lf 16309313747)) (node (lf 97316510998665) (lf 102816619602099) (lf 133055269994707) (lf 3178801)) (node (lf 48932092846103) (lf 136901614182553) (lf 6510321693) (lf 10201374744)) (node (lf 6509830169) (lf 56630687948871) (lf 66528037642313) (lf 133053121708086))) (node (node (lf 900812294115631238) (lf 7315365933) (lf 53331750412361) (lf 66528306077785)) (node (lf 5570256915) (lf 4094074901) (lf 14832803989) (lf 3342663)) (node (lf 1946378251) (lf 12685107371) (lf 53332287299617) (lf 15369207836)) (node (lf 1859747) (lf 1035941177416278150) (lf 9150666052578913616040) (lf 16643981379))) (node (node (lf 11476885643) (lf 792729753094504590) (lf 123709085573325) (lf 7852630077)) (node (lf 117108257235091) (lf 30239992635415) (lf 14430027926) (lf 3285391)) (node (lf 3394471143134332141580) (lf 499765) (lf 133056209641634) (lf 15033720928)) (node (lf 10847144904496058220550) (lf 1663051) (lf 131957302001836) (lf 15033213024)))) (node (node (node (lf 1335443) (lf 7046897705) (lf 13758980237) (lf 64329148555347)) (node (lf 113809185431691) (lf 1080961228892078224) (lf 5839167571) (lf 3195173)) (node (lf 118207768879251) (lf 3825639449) (lf 6241804363) (lf 133050571571216)) (node (lf 2214830097) (lf 11953940565911115726914) (lf 127558852821190) (lf 16107552880))) (node (node (lf 13355835527) (lf 96218878664843) (lf 43435675926542) (lf 8121131123)) (node (lf 6493974569610265067656) (lf 102816619585683) (lf 1744981) (lf 3309875)) (node (lf 101715094462613) (lf 1116994424628641944) (lf 6510321749) (lf 133051108442136)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 108807751488355205353373736) (lf 117660227125306))) (node (node (lf 2885804043) (lf 15906218155) (lf 53331750412305) (lf 66528238960696)) (node (lf 12013707411) (lf 12148170901) (lf 48934106587207) (lf 3162451)) (node (lf 3959644179) (lf 12550758555) (lf 53332220182560) (lf 136349911810076)) (node (lf 1417379) (lf 5973286983) (lf 7248560202) (lf 15369617486))) (node (node (lf 9887797121270329483274) (lf 96768768655502) (lf 132505178595529) (lf 7785381948)) (node (lf 117110136316053) (lf 30239925518358) (lf 48934106603545) (lf 3187075)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 893029) (lf 15436374118)) (node (lf 100616656707719) (lf 5302214667) (lf 62129722695729) (lf 133055940280416)))) (node (node (node (lf 1543626759) (lf 15637749927) (lf 15906611405) (lf 63779392733266)) (node (lf 113811198697611) (lf 63225878454323) (lf 5839151123) (lf 3326245)) (node (lf 118209782145171) (lf 8120639513) (lf 6174687306) (lf 10939990040)) (node (lf 270361) (lf 1745101) (lf 127558852591782) (lf 12214362166))) (node (node (lf 7305658333200028598407) (lf 783720904639398026) (lf 936862535504150670) (lf 8121131061)) (node (lf 7674638256168252850312) (lf 8929043885775664726162) (lf 6241853525) (lf 3178821)) (node (lf 6789122479188201341064) (lf 32439015923739) (lf 123709890863261) (lf 11678220316)) (node (lf 123156108083344) (lf 127007486189767) (lf 136904835915977) (lf 126456320278586))) (node (node (lf 5033517067) (lf 12684992653) (lf 62127843418129) (lf 136905574121656)) (node (lf 14161207443) (lf 16443187381) (lf 48384350765126) (lf 3342681)) (node (lf 483355) (lf 4094124077) (lf 123709823778976) (lf 12215148598)) (node (lf 1876137) (lf 7047159881) (lf 1941613) (lf 136353267253326))) (node (node (lf 112710479126669) (lf 7583703085) (lf 132505178595473) (lf 3195139)) (node (lf 1237015) (lf 100617327796375) (lf 66526426882121) (lf 9663963152)) (node (lf 8117414155484147122316) (lf 4094107681) (lf 1941733) (lf 16241680498)) (node (lf 127005338427527) (lf 13691871370) (lf 62129655578672) (lf 16107044965)))) (node (node (node (lf 4764917767) (lf 12416524425) (lf 1695823) (lf 16443662563)) (node (lf 1187857) (lf 63225878437907) (lf 133605092925651) (lf 3162411)) (node (lf 963870386017198226) (lf 101717107875993) (lf 1810525) (lf 10201096216)) (node (lf 794657) (lf 1630279) (lf 62129454243913) (lf 12214640694))) (node (node (lf 92919001391241) (lf 4094009387) (lf 1712209) (lf 136905641074869)) (node (lf 1812127763) (lf 4094074931) (lf 14832804051) (lf 3293509)) (node (lf 828750302635278472) (lf 32989308600346) (lf 121510263619740) (lf 113260167282716)) (node (lf 811043) (lf 118211393151111) (lf 132506789159081) (lf 14362001475))) (node (node (lf 13624254603) (lf 97318524510375) (lf 62128917192721) (lf 136905574121656)) (node (lf 7748434236364146507923) (lf 9002857885867424759956) (lf 118211661586583) (lf 3342691)) (node (lf 102265051635858) (lf 4094124085) (lf 7718363235) (lf 13825761358)) (node (lf 1026919682631073954) (lf 15638077641) (lf 7584194637) (lf 126458199326806))) (node (node (lf 43431850270731) (lf 11216124826914660876304) (lf 132506252353737) (lf 3293443)) (node (lf 5838675991) (lf 101167352037526) (lf 53332287332377) (lf 102264245534736)) (node (lf 2214780943) (lf 4026990624) (lf 57731273252903) (lf 12483674170)) (node (lf 8486322024707295297670) (lf 7315497035) (lf 132507057856689) (lf 16643981413))))) (node (node (node (node (node (lf 1335431) (lf 133057014022256) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 14027432139) (lf 132506722107568)) (node (lf 5301723143) (lf 132503030849681) (lf 8855378520966094717072) (lf 3227925)) (node (lf 5838921751) (lf 3825655833) (lf 66526426767385) (lf 15369109520)) (node (lf 1745010702) (lf 680003) (lf 128108608643271) (lf 1425509))) (node (node (lf 13355786375) (lf 3959791659) (lf 43985767317574) (lf 16309313715)) (node (lf 114910844559501) (lf 100617462112403) (lf 117661972979858) (lf 3211569)) (node (lf 3246879176145877778452) (lf 833265998702641304) (lf 761941) (lf 15369175064)) (node (lf 6509830161) (lf 47834057990151) (lf 66528037642281) (lf 136351656640566))) (node (node (lf 1138699) (lf 7315234829) (lf 62127843434569) (lf 66528305946681)) (node (lf 5570453523) (lf 7852236853) (lf 16443416725) (lf 3211601)) (node (lf 3959660571) (lf 102816351084699) (lf 53332488683600) (lf 126454307012636)) (node (lf 368681) (lf 1035945575462789254) (lf 7315677259) (lf 117661569302606))) (node (node (lf 13624369291) (lf 96768768688294) (lf 132505178595533) (lf 7315628093)) (node (lf 99516339626131) (lf 30790016974886) (lf 118211594469526) (lf 3309941)) (node (lf 86322065875085) (lf 499757) (lf 1876069) (lf 1876003)) (node (lf 100617059377319) (lf 5302231115) (lf 130307430383788) (lf 15369764960)))) (node (node (node (lf 89070240874630) (lf 11879653543) (lf 14832771277) (lf 64329148555315)) (node (lf 96216999387271) (lf 1466419) (lf 63227757764691) (lf 3227941)) (node (lf 100615582834823) (lf 8120639541) (lf 6241804315) (lf 136349106503696)) (node (lf 270365) (lf 1679561) (lf 127558852821158) (lf 16241770610))) (node (node (lf 11208417415) (lf 102815948431499) (lf 114912858300615) (lf 7852679253)) (node (lf 7674566190327676371080) (lf 133603213631667) (lf 5973385299) (lf 3326259)) (node (lf 101715631349911) (lf 1116994424494424216) (lf 6510321741) (lf 136349643374616)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 136905372803303) (lf 123157785346106))) (node (node (lf 5033287691) (lf 12685025453) (lf 62127843434513) (lf 66528238829624)) (node (lf 14161191059) (lf 16443154611) (lf 48934106587159) (lf 3277139)) (node (lf 221203) (lf 846779546229620890) (lf 123709890896033) (lf 1425443)) (node (lf 1482915) (lf 7047028807) (lf 7248560170) (lf 126457662455886))) (node (node (lf 86321394720907) (lf 96218677297294) (lf 114912858284177) (lf 7248511036)) (node (lf 954862087250813074) (lf 101717107957927) (lf 53332287348809) (lf 3219847)) (node (lf 8117288054694580748428) (lf 103916332548268) (lf 958565) (lf 16107044899)) (node (lf 127005875314855) (lf 614411) (lf 62129722499121) (lf 136354475212896)))) (node (node (node (lf 2617368583) (lf 12416589993) (lf 14832738445) (lf 63779392733234)) (node (lf 113811198697607) (lf 32439284424723) (lf 63227757748243) (lf 3162407)) (node (lf 118209782145159) (lf 94300641405253634983526424) (lf 6174687258) (lf 11678187544)) (node (lf 6509830169) (lf 1876173) (lf 127008761233574) (lf 113261912113206))) (node (node (lf 84122371432583) (lf 837764100167843978) (lf 114363102478478) (lf 112434528969722038816768052)) (node (lf 7674638256168252833928) (lf 8929061900174174208146) (lf 7852466261) (lf 3195205)) (node (lf 720660063086346376) (lf 270248416591036442) (lf 123160135106764) (lf 100066027552796)) (node (lf 319523) (lf 127008023060679) (lf 136904835915945) (lf 131953878499386))) (node (node (lf 9597722763) (lf 15906349229) (lf 62128917192777) (lf 16712106168)) (node (lf 12013756563) (lf 12685058197) (lf 48384350765078) (lf 3318163)) (node (lf 102814874558611) (lf 4094124061) (lf 15101198496) (lf 12482723875)) (node (lf 1482925) (lf 14027399367) (lf 925805) (lf 123159664394326))) (node (node (lf 918828891648401546) (lf 3288670225) (lf 132506252353741) (lf 3227907)) (node (lf 1677910035) (lf 828762948696850582) (lf 48934106505241) (lf 10939924496)) (node (lf 8117414157133615890572) (lf 4094042145) (lf 2007269) (lf 16643981347)) (node (lf 6715398561535624495238) (lf 1679437) (lf 62129655382064) (lf 16108003440)))) (node (node (node (lf 4765048839) (lf 15637881001) (lf 44535523139655) (lf 16443662547)) (node (lf 26939175854093) (lf 92484965266054652776169490) (lf 118211795902611) (lf 3244331)) (node (lf 963870386017198214) (lf 136901614297257) (lf 6510321749) (lf 113259898847256)) (node (lf 2214830105) (lf 47834058006599) (lf 62129454243881) (lf 15369420854))) (node (node (lf 110511187435657) (lf 7315234859) (lf 53331750412365) (lf 1117027414004498644)) (node (lf 3422740499) (lf 7852171315) (lf 16443416787) (lf 3342661)) (node (lf 828750302635262088) (lf 32438948806682) (lf 1843297) (lf 117658213859356)) (node (lf 1368227) (lf 127007486173319) (lf 136904835670185) (lf 1876035))) (node (node (lf 10403045515) (lf 97318524510351) (lf 101553901350691461298487368) (lf 1990843)) (node (lf 10182981059645284720658) (lf 1499191) (lf 14430126278) (lf 3178857)) (node (lf 102265051635850) (lf 4094124077) (lf 106994141352965631956762658) (lf 14362001443)) (node (lf 1368103) (lf 14027399305) (lf 7584194605) (lf 131955757547606))) (node (node (lf 1140973575) (lf 97318524526737) (lf 123709085524113) (lf 3326211)) (node (lf 3691175955) (lf 100617260679318) (lf 66526426865689) (lf 113259361976336)) (node (lf 1812127759) (lf 4026925088) (lf 57181517660230) (lf 1425475)) (node (lf 1384489) (lf 6241787981) (lf 132506789224625) (lf 16644874360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x109a406c27b0df1 0xe242bf480f8896 0x6f42c048118706 0xf5c21b4813836e) (w 0xe7426f48158876 0x20342fc48178afe 0x1fa42cd87ee9033 0x207628287289037)) (q (w 0x1414395481f8b36 0x602410c8090fd6 0x1eec0ce882382aa 0x201440e87e8904b) (w 0x209e0aa87ae903b 0x1ed2414c59b0c95 0x1b5c349482b82aa 0x20b61c681c90d7a))) (q (q (w 0x10e2417c2150b89 0xe3c1fa48318052 0x11a4237839a9067 0x20d61ab874888d3) (w 0x139241bc0f505f5 0x5540c148398222 0x206241ec19d1077 0x66438148198b36)) (q (w 0x19242fc483f833a 0x210e23984389083 0x1a2c354c6ed0d51 0xb9a422c1c90542) (w 0x162c2e148478612 0xd641bd484987b2 0x18d41ae866a9097 0x213e1eb84e4909b)))) (q (q (q (w 0xf5c1e284670735 0x65c07d818490a3 0xace16482b290a7 0x1a1a42ac5af0c05) (w 0x1ae2341c6830dd6 0x7cc2c746878dd6 0x21662d7865a90af 0x3a42dc4710aad)) (q (w 0x11f42ab485d8ec2 0x1d963b2800e90bf 0x10ca3acc759001d 0x240ae48618776) (w 0x11941cd415d82be 0x1da63b4800e82bf 0x1f8a3aac755001d 0xbfa431c7990612))) (q (q (w 0x13c43d3486583e6 0x1fba433c79b0f32 0x1a32434c79b0612 0x21ae0e486b10dde) (w 0x1a44151867b0d55 0x1f6c3b081dc8cf7 0x21b635a838c8ec3 0x1a060e486810d29)) (q (w 0x1a560df81c305fd 0x10e421980630131 0x10240ae806a8133 0x21c60f9859490df) (w 0x1a4439c1f304dd 0x25421c8437078e 0x21de1b4837e90eb 0x21e63a583570f71))))) (q (q (q (q (w 0x160a43dc3690e69 0x21ac18b487d8b36 0x1d44007486b8ffa 0x1a5634a800e90ff) (w 0x3c23aec75d001d 0x5243a04881859a 0x2216118826a9107 0x21443034887812a)) (q (w 0x222624f84e290a3 0x170a0fcc1bf03f1 0x222e302860307ba 0x22363da81470e8d) (w 0x223e2b985770ca9 0x22463c184f10f21 0x1222449c52b0e81 0xcaa44ac391072a))) (q (q (w 0xfd2195c32d03a6 0xcb621c843b080e 0xf8a44bc3690cd9 0x15d42f34899843e) (w 0x227637686709137 0x227e0e480010d16 0xbda450c2710c09 0x19c400048a3851e)) (q (w 0xf5c1e346718ce6 0x229601884388ce7 0x1862453c62b0cd5 0x19cc21b48a98c5a) (w 0x92411b46738876 0x22b6137826d1157 0x22be0df81c104dd 0xc2439748ad915a)))) (q (q (q (w 0x11b41cd48b1860e 0x22d6316866c9167 0x158e0e285710ac5 0xf8a45bc10d09c1) (w 0x93c13548b98b32 0x83c135424b8496 0x3c45787509177 0x22f614c833a915f)) (q (w 0x180245fc55d0ba5 0x1bb436648c18baa 0x16642bf46cd8d6a 0x231623885509187) (w 0x19ba463c80d0f19 0xecc27248c98bae 0x154421784e49197 0x232c271839b097a))) (q (q (w 0x233e2eb85f6919b 0xa32468c3b30865 0x86c2e148d383ae 0x228246ac6010c0a) (w 0xa3c17f48a18baa 0x23660e8832e91af 0x190246dc4bd0735 0x2376329865b05aa)) (q (w 0x170246fc5990cb5 0x23863298657043e 0x10ca0afc46b02bd 0x1c5400748e388e2) (w 0x444e86b48e2b 0xa5c44f46b5871a 0x12f42a9489d8522 0x72c00748e589c6)))))) (q (q (q (q (q (w 0x239e23e839a8397 0x23a6329857711b9 0x154a475c3dd0735 0x1582476c557081e) (w 0x1041cd45618ae2 0xe5429d404183aa 0x11742a645398a72 0x23be15782fe8a77)) (q (w 0x23c6329821f0cad 0x20b233dc67b0391 0xc4c25d8405048e 0x594336866f061e) (w 0x602123c37d02c6 0x18b4327440581fa 0x23ce29185148977 0x23d61f383ed0d69))) (q (q (w 0x63c1b48149048d 0x23e61b4837c91ef 0x15442a981ad090d 0x179a47dc3950722) (w 0xcd430d45e7882a 0x137426443358ba6 0x23fe2eb85cc91fb 0x1462480c5af0c0d)) (q (w 0x1a1c364490382aa 0x1ad2230c461071a 0x181a343c495091a 0xe0432882710b32) (w 0x11dc4734905862a 0xfac0a4851891cf 0x180412985e6920f 0x51c0c049098c0e)))) (q (q (q (w 0x24361dd84e69217 0x9ba487c5230a31 0x17c21b48bb9176 0x20341c0491180ce) (w 0x167422b85f29227 0x245e0418184922b 0x163a48cc44b0be5 0x153248dc1ef0b66)) (q (w 0x65c38b491d888a 0x24862918548923f 0xe32491c5230cd1 0x41c26c46bf8d7e) (w 0x249e1ac877c924b 0x109a494c1af0aad 0xc4271492b887a 0x6942a4492d89be))) (q (q (w 0x10dc0168432925f 0x24ce19086569263 0xcea49ac0290875 0xf1426f493786c2) (w 0x24c41e34939925a 0xc417e493b8866 0x12fc470493d8066 0x25060cd86f8927f)) (q (w 0x15424a1c1070301 0xe6a4a2c4150822 0x6bc38b493f927e 0x25262cd857e928f) (w 0x196a4a5c0d505f5 0x25362db858f0422 0xe324a7c1ef0b1d 0x62409c46b98d72))))) (q (q (q (q (w 0x163c01983c292a3 0xefc2cb49538b1a 0x16344178596877f 0x25562d78652905f) (w 0x1d44007810d123d 0x148c0ce854a8ea3 0x25660c4855692af 0x196c4adc2150b81)) (q (w 0x257e315866c92bb 0x113c2aa81ad0df1 0x1af41c64961887a 0xc540cf837c8d7b) (w 0x161410285ac833f 0x20c21442058afe 0x1b36366838c92c7 0x5d24b2c10705d1))) (q (q (w 0x20643c5496780ee 0xdf240cc4730f1a 0x6bc38b831510f6 0x15441ca88fb090e) (w 0x152a4b4c5530312 0xe94213496b8a46 0x203e1d2880e92db 0x18024b7c3bb09bd)) (q (w 0x20c0c149718b5e 0x25d6183838092e7 0x22024bbc0830df1 0x7142b04881819a) (w 0xade0e182b68ac3 0x7f20fbc1bf03ed 0x15dc31f41fd837e 0x19062bb86408c7f)))) (q (q (q (w 0xad22b2c1c50ac9 0x70411942b58386 0x8de0e082368467 0x7ea11ac1c10469) (w 0x15cc42441fb837e 0x17062b985c09093 0x178a2e2c5730b89 0x15d42f245e38aea)) (q (w 0x170e2b985c28bcb 0x22aa159c1c30565 0x15ac2d448ab8382 0xec61c183b08b53) (w 0x16b22d5c56b0b55 0x15bc31b45ad8ad6 0xa8e0dd82a28c6f 0xa7a150c1bb0541))) (q (q (w 0xe1c24d429f8376 0x8a60dc82288937 0xeba0f2c1b703c9 0xe0c1d643af8706) (w 0x157e0de855e875b 0x21124bcc10d1111 0x1ddc43548458376 0x23ee29988fa90d7)) (q (w 0x23d2437c53510dd 0xe1c34348f5870a 0x19f633e80008d0f 0x233fc67f0001) (w 0x19dc00046758cea 0x633c80008cef 0x72233cc68b0391 0x1a3c0e4468b8d1a))))))) (q (q (q (q (q (q (w 0x1a3e34881c88d1b 0xe320e4c6930391 0x1aec1c646918d6e 0x1a4e37686d8871b) (w 0x1a5a35bc6ed0d81 0x1bb434e46978dda 0x19d637786748d3b 0x1a42345c6ef0d15)) (q (w 0x1bac33b46918dde 0x1a36375868c8cef 0x1b2a35cc6eb0d71 0x1b9400046bb8dca) (w 0x1a3e372868e8003 0x19f21c6c6e50719 0x1b5c35e467d8dae 0x1a8e35986a28d7b))) (q (q (w 0x19fa357c6b30d5d 0x6fc007467f8d66 0x73e0e7800e837f 0x3a0e2c1c5001d) (w 0x70c00741c18382 0x7360e6800e8387 0x3a359c76d001d 0x1dc400746c18eea)) (q (w 0x1b5e399800e8d97 0x3a36cc779001d 0x1c0ee400f8dee 0x2e00581dc800f) (w 0x157a006c00d03b9 0x15920eec5690712 0x854424455f8ae2 0x1b9620b886e8acb)))) (q (q (q (w 0x1af2375c00310e9 0x10b2376c4f509d6 0x1bbe28d84db02fe 0x17ca37bc3eb12d9) (w 0x1db62cd87338bae 0x1dc63c6893f0f22 0x1cd43bac14b126d 0x212614787798a66)) (q (w 0x1db4437c43d0aa1 0x11c437b878090eb 0x170c3034937887a 0x24fe44d825303a2) (w 0x1e3449b896d91aa 0xe6c3c8884910ea 0x1e2c3c1877d0f12 0x24dc3bc85509093))) (q (q (w 0x1e2c3c1884911c2 0x1df414787890736 0x1db63b6878c9093 0x1de42a888c5087a) (w 0x1de6147878b0f22 0x195c43ac2f10565 0x138c49c80d30ef2 0x18a43c4839b1092)) (q (w 0x1de62b0865f0efa 0x1e0c49b881912d1 0x20662a8843d0f16 0x206449c88c50ed9) (w 0x130c3c88551087a 0xe6c3c587790c72 0xdcc32647798f12 0x21262fa866b1033))))) (q (q (q (q (w 0x12743c189370ee1 0x10f43c587890736 0xe6c3bc84bd0aa2 0x940fc47718f12) (w 0x2c00381c2804b 0x1c5c0aa840483f3 0x1db23bcc1890356 0x15543b6c43d08ee)) (q (w 0x1dd439a85350ef2 0x1e40c249698f06 0x6241f8843712f7 0x3d4069887f08ca) (w 0x138c496893911da 0x197c147877d12d2 0x1e2c3b885610c52 0x25f61ab837c92d3))) (q (q (w 0x14d428b814b0e69 0x1e443b685510a3a 0x25a432f877d0916 0x1db63b8878b0f22) (w 0xdfa4b4c3eb0a29 0x1df4138897f86c2 0x14d439a865f0c0a 0x62423b8551082a)) (q (w 0x1dc43c488ed11c2 0x1054302476d8eda 0x26061e8882c882b 0x20b24c1c3150701) (w 0x1e0a4c2c5a10b46 0x11943c089390dee 0x19b24c3c551087a 0x14d439a898986c2)))) (q (q (q (w 0x1dc43c589870a3a 0x197c3be876d0c56 0x17423b6c76d0c3e 0x19f435643338666) (w 0x261e0a489428ee3 0x10cc4c5c06307e9 0x94c44d498d8872 0x1e324c7c6010c0e)) (q (w 0xe74213499191fe 0x20342fb499389be 0x19fa4cac43d08e6 0x265e0c281050202) (w 0xdfa4ccc3670d01 0x14624cdc80d10f6 0x147429987350296 0x19ba4cec3eb0efa))) (q (q (w 0x20ba4cfc3610a56 0x26442ad8427073a 0x23ec39a49a18f12 0x1df43c685d7133e) (w 0x267e3c4839b0cbe 0xe7c295814b048d 0x1e443bc84270e6a 0x6243a7877f0f0e)) (q (w 0x2552123c78306b2 0x12744c947798c72 0x154c21e8779048e 0xe7c35a42478aa2) (w 0x25dc2144993874e 0x267a4bbc43d0906 0x1e041f5899d048e 0x1df43c4839b0eda)))))) (q (q (q (q (q (w 0x23243c642478cbe 0xcea4cfc361133b 0x263c2c38629051e 0xf944cf847111c6) (w 0xd8425e84c30a3a 0x238e29987350296 0x14624cfc27106fd 0x14cc39a814b11c6)) (q (w 0x12744b748e38a3a 0x1e342eb89949347 0x238c2a88995918a 0x1e241cd876d048e) (w 0x241a123c65f0efa 0x269639a88e38a56 0x147429a887b0cdd 0x25864b08734934f))) (q (q (w 0x1a1a493c65f124d 0x26a60428087088e 0x2c006800710fd 0x26b61f589629357) (w 0x11e423286f90f02 0x113c21449af887a 0x89c41649b18106 0x26d60a484049367)) (q (w 0xd844d385c90679 0x1cd40a585350e6a 0x52c28e85190a6a 0x1df412385350e6a) (w 0xfac4d049a78cbe 0x10f423b84650f02 0x269c2a882470eda 0x26864d7824688cb)))) (q (q (q (w 0xd844ce85af1211 0x1e2428e85350e6a 0x175c3c649a78aa2 0x11944d089a6935f) (w 0x91c3b6865f0efa 0x2041d4842a848f 0x1db624c88f488cb 0x18124d0c3a50afd)) (q (w 0x269e138866f0baa 0x1e344dbc5d70cd1 0x1e3c3c889b98c5a 0x18524ddc51d048e) (w 0x26fe24989bd8aba 0x1e3c3c889c18c5a 0x170a4e1c78b048e 0x23544c785e703a2))) (q (q (w 0x270c3c1893908e2 0x26ec3c4839b097a 0x11c448387809387 0x171c33449c58a3a) (w 0x23da4e3c5150c2a 0x263c2cc864b09ea 0x1dfc3c38783138a 0x14cc39a851d0e9e)) (q (w 0x91c3c787910c5a 0x26ee4dd87890736 0x26ec4b788e30f01 0x14cc39a84bd1386) (w 0x26724ddc7890736 0x270e39a851d06d2 0x18c00183c70871 0x272649d89c587ea))))) (q (q (q (q (w 0x157449b89a10f02 0x1e0c4e189550f16 0x1664123878f0a66 0xe6c26189bb0ca6) (w 0x26943c049378f12 0x270e3c488e112de 0x15fa308c6110cd9 0x27363c589cb8aba)) (q (w 0x137c1ce89c312aa 0x1e3c29984bd126e 0x26ec3298599048e 0x24de3c4839b0986) (w 0x225e316852b112d 0x6fa4ddc0f509c9 0xa3c41b49c38056 0xe9c1cf88f4906f))) (q (q (w 0x274608088f4939f 0x16a634586e10b51 0x10ea370c06310fd 0x64c20249d380f2) (w 0x275e1f5842693ab 0x20b24c4c52b1311 0x26924ecc5df0bba 0x1e241cd878111f6)) (q (w 0x19fc36283ae934b 0x27762d7895293b7 0xc044efc62b0cad 0xfac4bb49e18cda) (w 0x24dc2a88781134a 0x26961ac837e92ef 0x24dc2a8899512ed 0x5242958516926f)))) (q (q (q (w 0x2656476893692ef 0x6ac40689830e2d 0x1cd44c1c1ad0312 0x225c39a49e3912e) (w 0x1e3423b85510a6a 0x1e4449b899513c6 0x18024cac2470f1e 0x279632589e38b32)) (q (w 0x126a4d5c7891355 0x107c2a346cd8d9a 0xec24f3c4d50a2a 0x112c2a349e98032) (w 0x10a40bd854a93d7 0x26aa4f6c3eb0a32 0x18b44db49ef8512 0x1e444f9c52313e3))) (q (q (w 0x137c06a84a893eb 0x16c42c649f789ca 0x19fa4fcc3b70b63 0xe740a9842d010e) (w 0x14643a7877f09be 0x25a424c848b07d6 0x13ec4f6843f0d7e 0x1dfc3c388910a02)) (q (w 0x166446049fb8f22 0x10f4316864b0cd2 0x1e343c889fb0a8e 0x156c30b49f593ea) (w 0x27f608981f693f7 0x148c4fa49ff805e 0x280622589ec93eb 0xe340a786cf0935)))))))) (q (q (q (q (q (q (q (w 0x25a44f6843f0a32 0x27b63bf878707d6 0x280e1ec83d70c01 0x13ec278850113d9) (w 0x109a4f6c79113ea 0x19a24f4c42913d2 0x10fc36685d50966 0x14642a380c5088a)) (q (w 0x1dfc3c383eb12d2 0x12cc4f24a058996 0x10f4222843f0d9a 0x25a428c8547018a) (w 0x1e1c2658a0507d6 0x27b44fa87910efe 0x10b24f2ca010f1a 0x28061d384d9002a))) (q (q (w 0x10b42e983a503b9 0x2804338804b00a2 0x10fc35e886d0db6 0xfac28c8547088a) (w 0x1e0c4f38495091a 0x1d3c3bf878713ca 0x279629189ed13ea 0x109a4f3c11309c9)) (q (w 0x19fa4f6c3ff07f6 0x10ac213804f002a 0x28061ce858c93eb 0x247a4fdc28f13f5) (w 0x19aa3a8c7510222 0x3d40c04a0586b2 0x28261ce84e4940f 0x282e20183fb0b99)))) (q (q (q (w 0x4ea506c6810dc5 0xf642c748819102 0x278c2bf4a0f8b2e 0x284613880b493c7) (w 0x284e088810d10fd 0x136a50ac8e70aa9 0xc4c4254a17820a 0x239c2a84a1984f2)) (q (w 0xcce19985189437 0x182250ec51d0aa5 0x41447a4a1f8baa 0x288e1d284d49443) (w 0x612512c6470cd9 0x14ac47b4a2781fa 0x1cd443d819e91ef 0x1cd40d0899a833f))) (q (q (w 0x67c4a341a18df2 0x2034467419f8342 0x686123843d08fe 0x2764189827906f5) (w 0x19bc33686350c66 0x67e4c1819e901b 0x11044a3c5dd0be5 0x11f423b89369307)) (q (w 0x67c2a944778aa2 0x27943c284770f1a 0xf5c4fb419f8f22 0x217c4ca44778722) (w 0xe441db89f69337 0x9c42cc8a1e9453 0xc541c0864d0cd2 0xe4429e81ab0e2e))))) (q (q (q (q (w 0x6242a78995071e 0x18b44f287851336 0x26e428e87910f1e 0x1e443c7819f0a3a) (w 0x1e340d08556932b 0x1e144ca824710be 0x249c1be41a193ca 0x14f40d58717062a)) (q (w 0x91c1c8838f0f22 0x67c0d08189132a 0x18620cfc9e50f0a 0x1a0437441a18916) (w 0xc043158654924f 0x266e21e854a932b 0x163c2c6803303ed 0xbf416482b69373))) (q (q (w 0xc041c049e585fe 0x85c4f78484943f 0x1952242c6030c02 0x16e41cd4a2b8602) (w 0x28be2da858c945b 0x2554518c4c311b9 0x16e446e4a338b5e 0xd641be4a358722)) (q (w 0x1a6634c81e4946f 0x28e61c883dd11b9 0x8a251dc5ef0cdd 0x237234ec6790d3a) (w 0xab417f4a3d8b32 0x195a520c115147f 0xb643204a438636 0x291e01e813c948b)))) (q (q (q (w 0x29261c88395126d 0x1902525c1550ef9 0x146a526c5c103a6 0x112c3994a4f87ca) (w 0x1ad2529c78d14a3 0xea41d080510bb2 0x15742bf85d30b9a 0x243c52985af0f16)) (q (w 0x1e1c4b484910932 0x1e3c0cf874f0efe 0x29562cc852307d6 0x17542eb84850f19) (w 0xe54315863d0cd2 0x2374329865b0722 0x148c0cf841d0f12 0x2582242c78514aa))) (q (q (w 0x19a24b0c51d0a56 0x17cc4b089690c1a 0x12141f5878f1322 0x16642d7878d0bae) (w 0x29240cf878911ba 0x27dc3c1460d890a 0x17544f1839d074a 0x15744c888e70b9a)) (q (w 0x1e3c3c4860d0f16 0x12162428a4907d6 0x288a306c4910ed9 0x10f4302476d8926) (w 0x264631d8a4292c3 0x26aa4dcc94d1371 0x3ec0c049ab8bc2 0x13cc0d2854c93c7)))))) (q (q (q (q (q (w 0x2302521c3210e2e 0x148c2a38669087a 0x16bc4aa862b1183 0x148c0cf89eb0f1a) (w 0x16bc52949eb8f0a 0x29563c2819f0b32 0x1b3422283cd084d 0x176448784af018a)) (q (w 0x18ac33483eb12d2 0x182c3bf87870ca6 0x1e14291819f090a 0x24e24f5ca5513d6) (w 0x1e1252bc9690916 0x295a529c59914a6 0x67c20e8a530b72 0x27ac3c187850a46))) (q (q (w 0x294e31589b693d7 0x67c4f58a578ca6 0x1b3252cc7850a46 0x151c21384af079a) (w 0x1be410b89ee94b7 0x296c21e844d0c12 0x25a42ec890f018a 0x175452c878d07d6)) (q (w 0x196c315863b0cd2 0x1dfc3c389eb0ca6 0x148c0cf84850c16 0x5c35a40c58f0a) (w 0x1254222843f0096 0x1bdc487842d091a 0xe9429183eb12d2 0x29543c583a50b06)))) (q (q (q (w 0x1d3c3bf87870b32 0x194c0cf49eb8f0a 0x1804266892a93df 0x148c33485d51182) (w 0xfac4b485d70f1a 0x148c4f7862b0cd2 0x31606289eb0f0a 0xfac0d689b10df1)) (q (w 0xe3c2ab85510a7a 0x91c1ee8a49048e 0x67c52b8485018a 0x23060c48912899b) (w 0x239c489c5b9131d 0x1e24266878d1257 0x1214123838f1492 0x1542266c19f018a))) (q (q (w 0x314242824707ba 0x154c23f88c093d7 0x27ac32d83010aa2 0x31412384cd0a3a) (w 0x24aa266c19f090a 0x91c1c78a490f12 0x2304266878c9183 0x3160cf80c5090a)) (q (w 0x248426b81790a2d 0x6742a4419f8926 0x1632266c785090b 0x1e441d48c18776) (w 0x243a4f5c4371257 0xe744e649ef82aa 0x29562198861139b 0x122c4b789cd09bd))))) (q (q (q (q (w 0x29541f288f3139b 0x3144f5878094af 0x31452b878094b3 0x195a52bc78f0b32) (w 0x1a2c3534a5b8c7a 0x20c427246a784fa 0x18044d74831877a 0x194c31586690baa)) (q (w 0x273428a49af94ae 0x255a4e6ca5507ca 0x255e3c289af087a 0x16dc27289ff0b2d) (w 0x21fa4d7c3bb1182 0x136a048c091011a 0x27fe219839d02f2 0x10dc4ff8079132d))) (q (q (w 0x3143c0874f0efe 0x16bc399878c93ff 0x290c4dc4a578b32 0x15fa521ca570cb6) (w 0x194c33885990756 0x185430d862b0186 0x290c3c54a578aba 0x1afc4ff843d14ae)) (q (w 0x1e1c2af83e910da 0x13a4277874f0efe 0x145c02983e5033e 0x1e0c3c784930a2a) (w 0x26724abc78512ae 0x26e24ffc5af06b2 0x1a024dcc65b0642 0xa6c33f4a4384f2)))) (q (q (q (w 0x1b1430d877b008e 0xeb424581130ea2 0xf3400f84df09ca 0x1dfc2bf8581073a) (w 0x10e23a8c7830e9e 0xeec43088310dc2 0x1dee23a89408dc3 0x135c26a801d075d)) (q (w 0x1b8406a84e4875f 0x27da370c96f0776 0x10da4a0c3910766 0x284c38b4a5780c2) (w 0x21fa509c50509ca 0x1b843c04a5d9062 0x151c3c24a5f818a 0x27f252fca5f087a))) (q (q (w 0x284c27287170006 0x45448649fd8a0a 0x8544fe8a5e9427 0x1e141dd88c10b2e) (w 0x1e042af89570f22 0x39406e49fd818a 0x297e448848481cb 0x27f64ab878513fa)) (q (w 0x2732530c48b09cd 0x3143c0878d0b36 0x138a531c78f0f16 0x17342458513140e) (w 0x235432285d50c2a 0x2504531819d139a 0x3143c08789090a 0x1e3c3c8878b0aba))))))) (q (q (q (q (q (q (w 0x166c3bd878c890b 0x152c28287170ea2 0x132c242843d0a8e 0x1e2c2ae80c50f02) (w 0x67a242c78f0f22 0x1e3c24287831122 0x121634886c2833f 0x255c3c289fd033d)) (q (w 0x1d4613a8a42833f 0x168e2d181e10b01 0x21123bdc1070309 0xf9421b49578576) (w 0x27f61ce857e939b 0x1b9e35e86e70c6d 0x10f44d7891f0a95 0x247e4b786e10c4a))) (q (q (w 0x27fc329861d1371 0x247c3c184f30e2e 0x3143c0865f0efa 0xfa4373491f8f22) (w 0x24543348333096e 0x1df42eb899d06ba 0x182c3bf87870cbe 0x247e48f878b0f1a)) (q (w 0x1b9a493c9270c6d 0x138a4d7c2c7096e 0x19a24dcc4a3022a 0x13324d7c66f135e) (w 0x247e3c2819f123e 0x175c33486450be5 0x1e04370843d0f1a 0x22463218891018a)))) (q (q (q (w 0xeb400e80190309 0x72436182010b06 0x90431a86bd0d22 0x17d4334854508a2) (w 0x1e1c2eb899d0be6 0x13c4280874f0efe 0x1e2c2cd80c509f6 0x1e343c284cd1122)) (q (w 0x102c300474f923e 0x247e1f889ea9123 0x2302459c4671165 0x16bc4aa896f0c42) (w 0x195c178862893d7 0x27fe24e863909c6 0x247e233891f14b9 0x244e1cd846d1225))) (q (q (w 0x26aa468c46d11a1 0x181c4c7863b042e 0x16bc4aa865b0c02 0x244c1c889c89357) (w 0x1be40cd883a9393 0xfc421b8079011a 0x27fc43f877d1226 0x15843c489b90cbe)) (q (w 0x1e04418879113d6 0x171c40b487f818a 0x1df448f89ef0946 0x175430085990cbe) (w 0x1e1c2a583d1135e 0x27ac3c5860b0efe 0xfdc06287810f22 0x34c159477f833a))))) (q (q (q (q (w 0x138c32b86290cbe 0x244c24e86390567 0x15843c4887f0efe 0x3143c0879113d6) (w 0x18e44ff82b28eff 0x1dfc2338913093a 0x1e043c489eb0ac2 0x292a159c791018a)) (q (w 0x24ec1f285190cbe 0x1e244d589c9071e 0x3143c087910566 0x1be40cd854a8567) (w 0x1334159843d08ea 0x3143c0819f0f0a 0x85c30342b38e9e 0x21844c58438899b))) (q (q (w 0x41c41146f98776 0x1a6610086988eff 0x25bc370849d1165 0xf9452c46e18f12) (w 0x23542ea866f0666 0x190c3c4854b087a 0x1e1e1d9898c8667 0x152c199843d071e)) (q (w 0x1b8432f877d033a 0x24fa199c0c50f02 0x190c52f46e18816 0x205e448898e8f17) (w 0x1e2a370c6e111a9 0x1d3c0cf87850666 0x102446d419f8566 0xcce355829e8567)))) (q (q (q (w 0x1e123a7c3d30afd 0x25ba0cfc19f0a46 0x1e161dd84e501aa 0x1e2e06c80d11219) (w 0x7da43fc3b5145d 0x17c41c04891841e 0x135a46dc54d0ca2 0x124c26a491f8926)) (q (w 0x124c32f878e89ab 0x262e0af8556927f 0x1e2406287811492 0x27260cf81ad1357) (w 0x27ae1d984a309bd 0x1e0a4f7c0fd123d 0x57c2a849ff944e 0x1e040cf8a49144f))) (q (q (w 0x67a517c789018a 0x24fc28a49ab9356 0xecc3c189030efa 0x57c21b843907ca) (w 0x1e2406287811492 0x2623bec19f126e 0x1e44ff83b31062 0x6240d587170efa)) (q (w 0x147429a89371356 0x67c524815f145e 0x27243c480c50f02 0x295451e87908133) (w 0x1cd4295878d13e2 0x26429e84090c16 0x1e24524815f0aa2 0x1c5e0628781033e)))))) (q (q (q (q (q (w 0x1c5c300859914a9 0x26429e8409128a 0x1e24524815f0aa2 0x1c5e0cf80c50f02) (w 0x1cd4295887b1339 0x225c3c8477d8132 0x1c5c49d877d1466 0x154429e838f0812)) (q (w 0x1e040cf8a4902be 0x26439a8789018a 0x14f42a847178c16 0x3143c08a4902be) (w 0x91c1c780990f12 0x2660cf87170f1e 0x31614f86af0d7d 0x29120cfc4c30735))) (q (q (w 0xb6432a42478986 0x1df60a585168e2f 0x19323c0c5990bf1 0x3540df478990d2) (w 0xef4272487b805e 0x24fe18a87a6926f 0x27624cec22504d5 0x10da4d5c5a50b4e)) (q (w 0xd941be49c9812a 0xb0c33649ff861e 0x19f2517c36506fa 0xe6a51ec14f02a6) (w 0x1544521c5350a66 0xd4c186837c948b 0x3400587549493 0xda439b4a4b8f3e)))) (q (q (q (w 0xac130889094ab 0x296620584349123 0x9aa525c0071495 0xa041354a5d850e) (w 0x298e04a843a94bf 0x299645d81fb04dd 0x99a533c03304dd 0xa1c1364a69846e)) (q (w 0x292e3cf8a4a94d7 0x5c2536c4730aa9 0x5da537c0e702ae 0x7ea065c1730196) (w 0x7ac1334a71842a 0x29d60a4818294e7 0x2382518ca310ca5 0xad246ec8dd149a))) (q (q (w 0x21ec2724a4d859e 0x157c2cb487b89be 0x29e62ff826a94ef 0x19aa53dc0d30385) (w 0x9ec4d24a7d8bb6 0x2a060f982fc94ff 0x2a0e0e081bf04dd 0x10dc1dd806914c9)) (q (w 0x8540fb4a858872 0x165a0fbc58d0b2e 0xeec0fb4a878776 0x196c2cc85f483ef) (w 0xe0c24283ac9513 0x12262078488890b 0x1fca545c29905cd 0x2a362b885731182))))) (q (q (q (q (w 0x10da547c3bb09c9 0x15a444f4a9187e2 0xf642724a938712 0xac0168596952b) (w 0x2a66316864c952f 0x273254dc43d0bed 0xf6421c4a9d887a 0x163a54fc46d131e)) (q (w 0xd7419c4aa18b5e 0x14cc0af435d8522 0x1b1c22f4aa38aae 0x77c46b445f8d22) (w 0x235e20483f48d8f 0xf1a461c8c30ca5 0x96c0054aa587b2 0x195c2618550954f))) (q (q (w 0x2aae26186569553 0x1802556c55d0c2d 0x51c39e4aaf8b72 0x51c3a44ab18f56) (w 0x112c2144ab38f6e 0x2ade1ac8338956b 0x1a86114867d0d41 0x1fec00580070d81)) (q (w 0x1c0e082669573 0x2c00381bf0016 0x2c00387589577 0x17c4e14abd8f66) (w 0x2af24e1c26b04ce 0x197c15a4abd801a 0x8c40e04abf869e 0x2aee0068aba9583)))) (q (q (q (w 0x226a561c4bd0951 0x180c3038ac58822 0xb241778328958f 0x283c1e14ac98422) (w 0x85c10882669597 0x2b3e1ce8596959b 0x4da568c4bd094d 0x1394253403b8076)) (q (w 0x113422e87d095a7 0x2b5e0f8826e95ab 0x170a56cc51d0aa1 0x239c3034adb952a) (w 0x1a0436e81dc95bb 0x2b861f5842895bf 0xbfa571c4a309c5 0x162c3294ae583e2))) (q (q (w 0x2ba631687d295cf 0x2bae2a988ed0a79 0x2bb61a780d3157d 0x9ba577c55d0f41) (w 0xd145664af1869a 0x105e20b807695e7 0x2bd61c783910a79 0x154a449c5231125)) (q (w 0x7d41364af595ea 0x163a57cca9715ef 0xe6a57dc65f0abe 0x9b223cc47908fe) (w 0x29ec57ec029005e 0x19041c8895c95ff 0xffc4c0495d8cae 0x17cc12082070582))))))))) (q (q (q (q (q (q (q (q (w 0x26062fa866b0cd2 0x152a580c25d05f1 0x18411b4b038896 0x8440e88acd04da) (w 0x166c2fa4b05842e 0x2c2601f8136960f 0x13322c3c58709bd 0xfac28c44cd8b76)) (q (w 0x2c36240839a9617 0x2c3e2a984c315d5 0x12a44fb80050789 0x2c4e2db858e9623) (w 0x10da58ac06702c1 0x2c662398b178126 0x24ec1e384091319 0x2c760d289749637))) (q (q (w 0x145258fc55d0b09 0x13e438d4b218926 0xcc43d4b238f76 0x1712593c003164b) (w 0x95c4454b2987ba 0x36c15b4b2b83b2 0x9ba311c2cf0c46 0x29e42e04b2d85ea)) (q (w 0xe542434a7987ba 0x2cc62a88b2f8722 0x24e2599c2cf05f1 0x1fb259ac4df07b2) (w 0x99a59bc72d09e6 0x34c15b4b3980c2 0x2a1259dc2fd05f2 0x2ce41364a85812a)))) (q (q (q (w 0x86c10a826c9673 0x2a9453c8438967b 0x2a7e1c78a9e954b 0x2cfe1c783f51029) (w 0x278a5a0c5bb158d 0x112c3cb49e38316 0x3a409f4b438f46 0x2b0a5a3c323168b)) (q (w 0x15d42f34ac381b2 0x256e2b9895a8bcf 0x29ba048c0930121 0x340fc4a6f86d6) (w 0x11b62368aae83f3 0x28d2557c11715c9 0x62c4da4a358726 0x2a4e0de8a92936b))) (q (q (w 0x1b9a366c3870d99 0xc54246e78ade 0x1a860dc86a0950b 0x2762572c1d11681) (w 0x15ac4d549d98ada 0x26162b589849357 0x47608e8005023d 0x22208fc8bb1549)) (q (w 0x2af2552c6770d0a 0x7c44f24abd8f66 0x2d262ae85809683 0x2d2e019858b14e1) (w 0x1a45a6c24d046d 0x99c59c8b4c969f 0x2d461c7889a969b 0x9b25a9c3a50b05))))) (q (q (q (q (w 0x2b1a5aac07903be 0x15d43014b578b32 0x10c42cb4b598ae6 0x2d761e284e496b7) (w 0x2d7e0f981e71115 0x170a5b0c02905f9 0x2cfc1e34b5196a2 0x163c50785c496c7)) (q (w 0x12f424385508b8b 0x16aa5b2c391072a 0x113c3e44a0d941a 0x25c4524b678e06) (w 0x2da615382f8914b 0x2dae401859b1015 0x1b625b6c00d1505 0x1ffc003800b001a))) (q (q (w 0x2b2e565859696df 0x174a5b8c62d0fc1 0x3440ad4b7387d6 0x2dde08982fa96eb) (w 0x1fea5bcc4930c29 0x2ae25bdc7ff0c5a 0x2c00686d90c5a 0x7125becb7b000e)) (q (w 0x15c4003800b001a 0x2e060f985c496ff 0x6fa5c1c2a503f1 0x12fc3204b85801a) (w 0x2e263168806970f 0x1a725c5c52b0e95 0x6e402a8b8d847a 0x2e4631687a6971f)))) (q (q (q (w 0x23725c9c55d1291 0x15744d04b958986 0x2e5e2cd864c9343 0x50e0a281430cfd) (w 0xd3a0a2c3691191 0xbea5ccc36b054a 0x2e6e01781ed1706 0x99a5cec7510d7d)) (q (w 0x7cc57d4b9f8456 0x2e8e1a482fe9743 0x196a5b0c02b16c1 0xa943204ba587ba) (w 0x5645cc4ba7855e 0xd3c06882fa9753 0x2d445634bab855a 0x2eb608a82fa96a3))) (q (q (w 0x181a5d7c1f305f1 0x13d43254bb188e2 0xba24d5c9d91356 0xc7c5bf4bb38532) (w 0x12fc4964bb58636 0x27da5dbc641125b 0x1c0e0492d925a 0x1c3ae4bb9801a)) (q (w 0x2eee3e6800d0016 0x240a5dec3eb0f91 0x3ec3904bbf87d6 0x3d42714bc1820e) (w 0x2f1628285489787 0x1cb25e3c7af0e36 0x1d925e2c7ed178a 0x2f26005800d000e)))))) (q (q (q (q (q (w 0x1eb25e5c1490e71 0x1e625e6c71b01fa 0x2f3e5e0871901fa 0x1c0a5e8cae10f2d) (w 0x3a5e9c193032e 0x1f9c5e44bd58016 0x3400386b29793 0x2ae25ebc7f30016)) (q (w 0x11d43034ab9801a 0x2f6e08382ea97b3 0xdf25eec14713c5 0x7225efc307032a) (w 0x2f862b782030586 0x2f8e08681110381 0xc191831b0231 0x1d429b4be58012))) (q (q (w 0x194a29bc17102da 0x2a9a5f3c5770ae6 0x1ca2553c06100ae 0xc241c04be9832a) (w 0x2fb61d2842a97d7 0x2ca46cc1d711b1 0x5ca12cc25904a6 0x7a41364bef8a3a)) (q (w 0x14b435e41e98f06 0x26661b2899897e3 0x1ba24a3c451128d 0x28ec2a54bf38ea2) (w 0x14bc29686be9477 0xb0c5f9863697eb 0x2fde4cc866a97e7 0x2fc25fcc5011239)))) (q (q (q (w 0x182c59d452f8a5e 0x18b431a8ade97e3 0xefe0fa83be95bf 0x17125fdc01b03c9) (w 0x21725fec58f167a 0x19942fa4bff82ae 0x1e421c4c018c9a 0x273603c89cc9807)) (q (w 0x301633c869703c9 0x9aa603c08b1109 0x2a5c5654c09812a 0x303604b88ac9817) (w 0x19c2607c4af0935 0x16bc32a4c1182a2 0x2c4e0f58b128cab 0x228633788a106fd))) (q (q (w 0x304e42a824d158d 0x181260ac5d70b9d 0xa043b04c178906 0x6741be4c19850a) (w 0x307623985569837 0x11e260fc51d0ab1 0x30862ab85530a66 0x63c611c7010e7e)) (q (w 0x1f5c1be81890332 0x30961ac87db1836 0xd64613c1550675 0x19aa615c2991853) (w 0x30be3158c2d8bae 0x6640c78c230fad 0x308e3ed8189033a 0x30c619d82e30301))))) (q (q (q (q (w 0x1e640aa8c251846 0xbb2612c7ad06b2 0x172428c4c3383be 0x1e44ce4c358cde) (w 0x9b24cec183067a 0x77c1324c3780f2 0x25aa61dc0791873 0x11e42ab4c3d88ba)) (q (w 0x31060d78138987f 0x9a2621c1030ce1 0x11445ce4269844a 0x29c60158a70988b) (w 0x19e23bec5250ef9 0x80460246978d2e 0x68631581a0980b 0x10da623c5b915b9))) (q (q (w 0x152a244c8150912 0x16fc32e48158a4a 0x16141e785ac8b7f 0x53460845ad8b02) (w 0x310a624c6791823 0x14042a34c4381fe 0x17d41e985aa9897 0x16ae12082450bee)) (q (w 0x5544d282711339 0x142a4cec7ad06b2 0x28b2285c6910da6 0x1a4630286070bc2) (w 0x1b4e348847b1619 0xcf419c80c312ad 0x255e1ac899e8673 0x2bfa516c0730165)))) (q (q (q (w 0x7cc54082f91672 0x195c167895c95ff 0x31362ae861a961b 0x79c534cb3914d1) (w 0x253e10f894e989f 0xb2e16582d105f1 0xdf4138830115fd 0x192a628c359134a)) (q (w 0x1e0a629c57f079a 0x2064583499d933a 0x79c59d48198b36 0x27364e685d098ab) (w 0x267262bc1af0aa5 0xc2439b499d9846 0x316e3b882a298b3 0x292a62ec0830ef5))) (q (q (w 0x186262fc36b06da 0x25c1364c618926 0x3196136809898c7 0x319e138807903be) (w 0x30e0dd80c318b5 0x2bda62dc5bb0c0d 0x9dc1c04af7812e 0x22ea635c30518d3)) (q (w 0x16c0ba4c6d812a 0x31be1b4873c80b7 0x2152638c3030cf1 0x9ba639c257049e) (w 0xf840224c75812e 0x1bfc225870a87c3 0x124c4bb4c7795aa 0x16de2db859498f3))))))) (q (q (q (q (q (q (w 0x19b263dc4c3174d 0xa2c3034c7d8a46 0x9aa63fc4750b76 0x1c62640c22b04fe) (w 0x9b249fc8b1127e 0x2ee2641c28303ce 0xc8c32b4bb98016 0x133e2678516990b)) (q (w 0x321e006800b02b5 0x133e2a484cf0301 0x15240c0850f09ad 0x2ae63fd8ab88a1f) (w 0x322638783090df5 0x1d22645c1bf05f1 0x5243a44c8d86d2 0x3246226896a991f))) (q (q (w 0x133a649c3010cb5 0x1ac418b4c9582aa 0x1ac60f78b3a862f 0x28b259dc14f0d69) (w 0xfe428c4a2d8512 0x2ffa64bc5210a96 0x140ad4bff82b2 0x26645fa415b8006)) (q (w 0x1c0068bd49933 0x326e23a8a2c97ab 0x5ba64ec1550f25 0x32c58a4c9f80ea) (w 0x70c64540cb8836 0x328610982fc9917 0x291a651c5231929 0x1a240844a47863a)))) (q (q (q (w 0x1a261e986e68213 0x1b9e0ac81570ec9 0x2ba652c2c30cd5 0x32c0b94ca780de) (w 0x32a60d188768197 0x145a625c4451895 0x195a306c5190c1a 0x1612655c3230c76)) (q (w 0x18f46424cad874a 0x32c6026867c995f 0x1d82659c5d70fa1 0x31643a64cb586d6) (w 0x1e5c18487d498b3 0x292c1848b6e996f 0x1c00686d69497 0x13bc48e4cb98016))) (q (q (w 0x1c00686ca923b 0x68c4bf4cbb8016 0x1fd43e0882c8347 0x84c0124cbd8ede) (w 0x180c12b8ac6804b 0xdbc12a816e8c07 0x32fe12980ac84ab 0x2b3a650cca10279)) (q (w 0x123c35a4cc183be 0x54c1f7851a9987 0x331e1248bb8998b 0x106a4d8c3eb1361) (w 0x2dda052c0a9014a 0x143a440c1131102 0x32ea279c4f301fa 0xe94400450f8fee))))) (q (q (q (q (w 0x332628287ba9977 0x1c6a5eac70717a9 0x65c3784cc99992 0x32cc3374ccb8336) (w 0x1f8c5b8866c999b 0x5cc26280ee999f 0x112c2a640ef82da 0x1f4c226870c99a3)) (q (w 0x335625d880699a7 0xeec5468a29105d 0x13f435f4cd78af2 0x1ac266cc45108ae) (w 0x335440446b183a6 0x2c0038b8499ab 0x336e2cd8650970b 0x2ab266ec5b3158d))) (q (q (w 0x233a66fc8071712 0x86c2c74ce188ba 0x32e20f7c1ef19c7 0x104412c4cb98e8a) (w 0x20a22f1c5e50bc6 0x32840224ce58c5a 0x6dc5f04ca1827a 0x222e5ac888a97c3)) (q (w 0x283251cc3931471 0x6e434e4a0d8ad6 0x2e360dc8b8c8d3b 0x307256fc1bd15bd) (w 0xe446234ce78352 0x33a60d48c20988f 0x16aa428cb5910a1 0x6ec44e41c7838e)))) (q (q (q (w 0x1a460ec86908b57 0x2572369c1d90da5 0x223c586489d911e 0x2b7e2b78ade92bb) (w 0x2002369c2890da5 0x337e4048b0d99be 0x242a675c24d1771 0x14ac39c4ced81fa)) (q (w 0x33c60c68a7499df 0x1d22679c51d18ad 0x175c5834cf58316 0x33e62278bec99ef) (w 0x1eba67dc2ad0385 0xcca3d6c7ad09e2 0x12ec5b543338002 0x2d444454cfd8ca2))) (q (q (w 0x33f667e8cd496a3 0x1af2319c6330d7d 0x33d4395445b88b6 0x2cae5958b5099eb) (w 0x2b1c5a8821514d1 0x160400f848499ff 0x34061ce89ba803f 0x20b62cf859d1059)) (q (w 0x116a681c0550d39 0x22d222ac1c908aa 0x74c62a445b99de 0x34164ec898098ab) (w 0x284a472c8e508f1 0x13c45e44a138946 0x1faa683c76116de 0x342640487df09e2)))))) (q (q (q (q (q (w 0x16123d6c7ad0f75 0x122c1ce861b0d8e 0x2eb2363c4e309ca 0x66c29d4d0b855a) (w 0x343e1158bb89a1b 0x9aa688c55d0d8d 0x2ce2689c43700d2 0x166c54c4d1583ce)) (q (w 0x141440e88210e5a 0x33943964cfd99fa 0x33f418a872b0e52 0x175c4c04ce58a7e) (w 0x208440888130e4a 0x191c28284fb103a 0x14fc67e8ce50c92 0x67449046478cbe))) (q (q (w 0x26944ff8750903b 0x251c40686bf0a86 0x1c94389871d06b2 0x14046648821103e) (w 0x191c40e850509f6 0xd441a746478a7e 0x1a52410c37f103f 0x2e7458349818226)) (q (w 0x251c3b987c31006 0x15bc322862d0bae 0x2122672c50109f6 0x1f742cd8cfd8bae) (w 0x2dae5b58cfc9a2f 0xe043a88bf513e1 0x15a41478b770602 0x185430c81bd0712)))) (q (q (q (w 0x44c271848b16d6 0x13c44ff8ce51a2e 0x44c6884b6b8a02 0x26dc31a8ce499fb) (w 0x26f22a1cb6b0a86 0x342408984e30916 0x150c4008b89100e 0x197c323853f103a)) (q (w 0xbfc06d89e48a87 0xbf43a88a1e96d7 0x251c2b481df0d7e 0x2044409857f10fa) (w 0x2322408c9ff0b36 0x1ed41ac89478a46 0x33940ce881099cb 0x13941ce850109f6))) (q (q (w 0x2074278899d0226 0x15fa408c6470a86 0x31f4322866f0b8e 0x1edc1ac852311e6) (w 0x122c1ce88111002 0x267408984e309ca 0x191c2a1881d09e2 0x171e18a872c8a87)) (q (w 0x191627884e31339 0x3d408988231991 0x20464c087148c8f 0xcba40ec1a902d9) (w 0x322c0e581cf0246 0xfc05748119022 0x72400a8cb09303 0x33262a187909963))))) (q (q (q (q (w 0x1f5444382711951 0x2024292854b0896 0x2dba672ccc90a86 0x1c3c04588bb1902) (w 0x1d345d48231187a 0x8c42a1880919ca 0x9e44ec4ce59992 0x12bc65483690cde)) (q (w 0x2dbc1f282b90a2a 0x24c6408c83086e 0x117422b87d50e1e 0x15242a58b03087a) (w 0x27663e287770a4a 0x122c3f1811501b9 0x202c07385150926 0x10dc32f8b6f07ca))) (q (q (w 0x1f540498c811906 0x152c581870f087a 0x27643a68523187a 0x339436c82ad1012) (w 0x2e724ecccc90a86 0xcec22b84af0576 0x1df41be8549192e 0x14940d1814b102a)) (q (w 0x148c51d414b86ae 0x21aa0d1c9a506b2 0x14ec2fc81250b3e 0x30428d412588ba) (w 0x1ac33b83e50a77 0x1c3c044806f0d0a 0xa3c19f8225024a 0x20ec07a801505f6)))) (q (q (q (w 0x107404a882502aa 0x1d340238cc905be 0x1ddc3e287fd0296 0xc041bf835306aa) (w 0x1eec40488050702 0x20b2092c54313b2 0x2c0c2fc85210a3e 0xd4c09287d50896)) (q (w 0x1f143bb837f06aa 0x1eec40488050ffa 0x2dba092c54313b2 0x1a14116868d0572) (w 0x10740448c8304d6 0x22c02387fd0eee 0x274440740898e1e 0x19de581851f123a))) (q (q (w 0xf1442783db0161 0x1f5433b899d09ca 0x20ec07a80150112 0x1c3c045806f104a) (w 0x9c413d827504f2 0x1ddc0a5874d024a 0x1eec66487fd0f8a 0x150c404880513b2)) (q (w 0x2c6652837c8113 0x496271848b0a2d 0x1a160aa8677940e 0xd54340468d8f76) (w 0x374158880a8efb 0xf9428d848b0926 0x1cbc03c80e10ce6 0x13cc0aa883b01ea)))))))) (q (q (q (q (q (q (q (w 0x1f8c04486d9104a 0x27643dd814b0e9a 0x1ddc3e287fd1012 0x5426d414b8a86) (w 0x2c0c274850d11ea 0x24741d28bed101e 0x52c3ea844b19a2 0x1b6405c87fd0eee)) (q (w 0x202440287e30112 0x3444405414b8a86 0x1b640a581151372 0x2262a188050112) (w 0x52e22b84ef0a99 0x414080851f0d69 0x1ddc64b8825192a 0x11c0a087fd0f8a))) (q (q (w 0x203e3f187bb0296 0x339440781410ced 0x148c2a188090112 0x133e26787e2901f) (w 0x55c3a685250cee 0x150c40786d90282 0xd4c15048158112 0x146c19e833f0926)) (q (w 0x1ab433f804f009a 0x41428f86bd0d7e 0x52c41284cf1076 0x1f143bb87e3192e) (w 0x1eec05c81410ffa 0x34440482df09c6 0x22440786d901b2 0x2260ce8543102a)))) (q (q (q (w 0x52e254839116b9 0x1ef43ec88f70e7d 0x152427885010ebe 0x6f430d42a18a46) (w 0x100406245438376 0x271c33486170932 0x1ef46678b7106ca 0x248a062c7e10fb2)) (q (w 0x2ce45af8b710baa 0x248427887db1832 0x22404c82311752 0x1d2a150c2a10cbe) (w 0x524388874719fa 0x148c2a486770a0a 0x1a452b480f8542 0x20960458a5c902b))) (q (q (w 0x79c416c2810015 0x1c9c03c826f04d6 0x248e07a8113030a 0xf144438c6d1059) (w 0x139425483910732 0x2484282892309c6 0x2ea415080090112 0x197c40780990462)) (q (w 0x1574062854a8543 0x124c62640c58a46 0x1f7406287e0901f 0x248427884fb0a02) (w 0x2142062c2df0662 0x139424f838104e2 0x342c180811509c6 0x45451f81e715b6))))) (q (q (q (q (w 0x22404c80c51022 0x138a062c65f0542 0xc4c634414b8296 0x20b60aa81248543) (w 0x25a41f289c90f55 0x10f4271848b11e6 0x2f1c2a587ad0226 0x248e29f85231242)) (q (w 0x20b24e3c4f11241 0x267449085230c8e 0x31404c8923138e 0x20b61428d148c8f) (w 0xe3c1cb840b11a9 0x26721cbc98d0866 0x27260628923938e 0xe743da8b1f0f71))) (q (q (w 0x27661808a3693a3 0x2dac5d681df13a2 0x248432284e501b6 0x3144e48811022a) (w 0x26e440846458c8e 0x191c32289231023 0x79c13340c5818a 0x36c4a54645850a)) (q (w 0x16f402083e28c8f 0x248e45984328083 0x19ca4a5c5230ced 0x4924e4c06700be) (w 0x15745b949d18a46 0x3160ce80c49477 0x1e4252bc09314b9 0x125c6614791818a)))) (q (q (q (w 0xdfc5c1881e95b7 0x1ffc44382710502 0x1f5240fc231105a 0x2094387881f1922) (w 0x293a40fc19d0462 0x293e3f186730926 0x157441180f50d8e 0x202c36c8805012a)) (q (w 0x28ea5cec7bb02aa 0x25cc3878825044a 0x1eec0aa8b9d0faa 0x1b640ce8805103e) (w 0x31440580890f22 0x133c0ce868c903f 0x1eec0ce81550a46 0x133e40f865f018a))) (q (q (w 0x1aac00083ab142d 0x331430d82bf053e 0xb7c198855d0c2a 0xeae24987c50eee) (w 0x55441e8079149d 0x20143f183ab0f76 0x31440584cf0172 0x77c5048b1e8757)) (q (w 0x2742346c115147e 0x1a343dd8155022a 0x2014267880b0756 0x288426d43ab818a) (w 0x24741d284e90dde 0x2d42346c4930eda 0x1eea40fc34f0456 0xd44138881f06b2)))))) (q (q (q (q (q (w 0xc040f38c1b0702 0x138c06d864705fe 0x1f5434687e3022a 0x1ddc044880b0756) (w 0x2e40ce88050ffa 0xeae0628791099e 0x20443dd8ca30fc5 0x3140ce83ab0cbe)) (q (w 0x30321d5c4cf0012 0x65438f44cf83e2 0x9bc10b8d0e8c8f 0x45c49b468d84da) (w 0x204603184388f23 0x138a40fc63911c1 0x231a41ec15f093a 0x205a463c27104d6))) (q (q (w 0x25b2370c6e10ae6 0x180248ec98f0ae6 0xf1249bc5730aea 0x714543496d87b2) (w 0x18c1dd878510f6 0x253c35847858872 0x253e13882668d63 0x1be643084090df1)) (q (w 0x1e4a4e8cb9511c1 0x28263d186fb14fe 0x285e0df81cb0b89 0x194a270c3b909c1) (w 0x175c2e84a4f92be 0x1cfc0a287de972b 0x83e1078ae4973b 0x196a606c49d1271)))) (q (q (q (w 0x25342d7863d064e 0x8c45324c4d92aa 0x32461eb84de98d3 0xf5c329861f09bd) (w 0x9c41c04ca587ba 0x944124806a9953 0x1eac47187388493 0xb401484e49987)) (q (w 0x333e45680989993 0x241e3d589070e71 0x1a12672c93f06f9 0x197c661851d0312) (w 0x330e59382fe8d0b 0x330a67ec0f51045 0x63c3794cc3822e 0x275c39e4d0f8332))) (q (q (w 0xe7407a8823031e 0x137c2718557087a 0x241c3428aeb097a 0x333a342c65f0a3a) (w 0x4640018b270052 0xf6454a84df0946 0x6ac49b89091486 0x241e32f86850a9e)) (q (w 0x239c575cbbf0f99 0x14744838557164f 0x33f2483c6850a66 0x3ec3934d118312) (w 0x22c41be4d158f3e 0x290a458c3591412 0x22c45f3865307b2 0x344427184e50c3e))))) (q (q (q (q (w 0x1a140c481ab035a 0x145a30fc9070cbe 0xf5c26f848b02aa 0x22c45758a429163) (w 0x1a1428e861f0aae 0x22c624589688c3f 0x1c6c37e80fb122d 0x241e0c481ab035a)) (q (w 0x155c1eb88b109bd 0x1eac52189071413 0x147430f87b30f26 0x2a5230fc6850cbe) (w 0x24dc4848a4319fa 0x2c9c2ab81890a9e 0x212a593c5330a3a 0x1f5438f827b062a))) (q (q (w 0x33f65df87d10dfe 0x1bfa688c27b06fd 0x2efc3e88d1794fe 0x2c9c28e8189035a) (w 0x44c67e4d198d0a 0x3296243884f194a 0x155c6528aeb08f1 0x14d4299851d1a32)) (q (w 0x187e3428b270c3e 0x1bf4575c0f5122d 0x24240c481ad152a 0x290c29988e710be) (w 0x26c437e4b278f66 0x1edc50481ad194b 0x1ecc3d58a43164e 0x197c28e86850c3e)))) (q (q (q (w 0x55428e86768c3f 0x332c5e987228d0b 0x2c9e52e80989413 0x2625e9c19d0f91) (w 0x2efc5e94ccb850e 0x1a1630f851d0d0a 0x2efe0ce81950e45 0x1b320d1c1a30fa1)) (q (w 0x152433b84af029e 0x111430584cb12d2 0x14740ce854b087e 0x187c3d787b10f56) (w 0x1c4230fc65f0d0a 0x18ec4aa4685832a 0x15245128c1a99fb 0x10562078414944b))) (q (q (w 0xc2e18581e105d5 0x2dda43ac0d310e9 0x2f9c4704c1b8642 0x1a160c7868491c3) (w 0x23fa68cc5d70fd5 0x11fc4944d1b87d6 0x24a60cc86fe88ff 0x2d6241cc3b91071)) (q (w 0x63c3a04d1d84e2 0x43409b4d1f833a 0x24fc1c04d2181c2 0x34964bb873c9a47) (w 0x33724b1c44d12c5 0xa2c55e4cdd83a2 0x13ec36642898512 0x138c24585149a4f))))))) (q (q (q (q (q (q (w 0x16de0f585b69a53 0xf061e081f50b2d 0x1d72695c3eb0859 0x24e23aec15902ae) (w 0x6644b94d2d897a 0x34c626188e09a5f 0x1fba699c0830df9 0x6743cd4d35833a)) (q (w 0x1fac4d887029a6f 0x24e46968b109a73 0x2ba43ea4d3b8c3e 0x34fe5148a429a7b) (w 0x61417582711875 0x4540e04c3b8702 0xdf26a0c2ff155e 0xa456b4d438602))) (q (q (w 0x24ec20589c495af 0x2624e2c4710c0a 0x351e03c8d4584d6 0x7ea6a4c2810131) (w 0x9b2015c26b0056 0x352e0fd8b390136 0x29c61338a7104d5 0x34963e384931a49)) (q (w 0x35360c088231795 0x10aa12dc22b04b5 0x1bc0b74d4f9a02 0x13f428186be9aa3) (w 0xc9e16a832689fb 0x83e2d7820f15f5 0x9c46a9caff0131 0x35561bf837d0602)))) (q (q (q (w 0x355e18d8b330cad 0x2eb246cc8d914d1 0x45444442a7854e 0x152c20185f69113) (w 0x14842a54a6988a2 0xda43a54bad887e 0x356e54a85c09ab3 0x60a6aec27b0e19)) (q (w 0x85c62a4d5f828e 0xc6c59986549ac3 0xc004811a9667 0x1a044cc80b09ac7) (w 0x94c48040b197ea 0x834506497192e2 0x6026b2c5f5141b 0x2ee07b81270176))) (q (q (w 0x1f4a2a3c4f10a8d 0x5040c34d678866 0x20361ac880c9ad3 0x329a6b5c1990e19) (w 0x33a43a54ca7811a 0x6743f687fb031e 0x6543964d6b9ad6 0x9043404d6b9ad6)) (q (w 0xdf410089989adb 0x22c6404d6f8702 0x31d404a81c29ae3 0x35d61ce832c9ae7) (w 0x6fa6bbc2630659 0xbf417d81f1055a 0x35ee0f985969af3 0x3726bec0330659))))) (q (q (q (q (w 0x145a079c4a501e6 0xa1404c4d7f8926 0x360e249851a9b03 0x2db6005800716d9) (w 0x361619283231771 0x1eda015c02b04cd 0x21cc04c4d878532 0x1336266865a9b13)) (q (w 0x26232ec3230cb9 0x25404c4d8b84de 0x91411f833c9b1b 0x363e42b8098848b) (w 0x12926c8cb350ca5 0x16e43034b119622 0x365653280989b27 0x16326cbc49309b5))) (q (q (w 0x2f6a6ccc95307ae 0x3f426b4d9b8612 0x9ec2fb44d789f2 0x210642083809b3b) (w 0x1cf26cfc1950809 0x134c2164da1831e 0x331459d4da3830e 0xe7c29485270a36)) (q (w 0xfac3778969074e 0x15bc2b48614873f 0x6e40de85d2874f 0xe9c1c1839e9677) (w 0xfac59d84930dde 0x61c21284da8707 0x11d4302439f8a36 0x10960478782874f)))) (q (q (q (w 0x2cee42f8a430aa5 0x281c09a8acd0f05 0x5a41a187610072 0x504611836d06d6) (w 0xa0c3c1416997fe 0x308c0a08a068687 0x1e410b81e89b4b 0x7a661181410306)) (q (w 0x4f26d3c2430cdd 0x36945ff803903d2 0x32fc3b04039933a 0x3d409b80e902ce) (w 0x308c0c1818100f2 0x2ffc01b80390282 0x287c09e41e9933a 0xdc0a08c23140e))) (q (q (w 0x1e0a65fc99d17fe 0x3a40b3876104b6 0x281c09b416784e2 0x308c0f48cbf02ce) (w 0xdc01c81690282 0x258a01cc99d17fe 0xdb465a416787d6 0x7a63ed8ce882d3)) (q (w 0x61212dc1a90071 0x308c09b896381ea 0x22c3c14a0780f2 0x281c07081cb17ff) (w 0x281e21281a9007a 0x32d603a847b016d 0x32fe1a8851d02e1 0xd440b8851d0a95)))))) (q (q (q (q (q (w 0x85c05a843d06fa 0x6a4611813f0602 0x96c01e81e90fae 0xf5c01a4da5940e) (w 0x1bc03a81cb0736 0x4b410b8211015a 0x384075803d0352 0x88c03a88ea806b)) (q (w 0x4840178343015a 0x6a43ed8035027a 0x3840758a07007a 0xc41f140359b4a) (w 0x1d409e81cb0736 0x2bc10b821b00de 0x3ac0708035016a 0x6a43ed8a071b4a))) (q (q (w 0x9c45f54035807a 0x4dc3f18afd025b 0x32043b080e9168e 0xd43cc8c23006e) (w 0x28420e5c1a9184a 0x88e4b58381087a 0x88a1a1c287074d 0x37416e83010262)) (q (w 0x130c25e885d0556 0x5c40b6853700de 0x308c640876101d2 0xd40b481e90fae) (w 0x72c0d48039184a 0x308c4b140398f06 0x4da0e5c03900f2 0x5a40d4816d0142)))) (q (q (q (w 0x72c01c8c25006a 0x10945ff885c806b 0xe412d803501c2 0xe626280f0806b) (w 0x196a050c2d10e2d 0x173a078c653064e 0xbaa0b4c8ff1a06 0x338c53941cb98ce)) (q (w 0x33642a541e983d6 0x96e0d585568447 0x19ea193c0db0569 0xb9c1758365017e) (w 0xe0413c827506fa 0x131615e867a884b 0x18ac33583731511 0x218c18085d70cae))) (q (q (w 0x21760fa8c748e2f 0x1c041758035179d 0xe0447c827b0e7e 0x1c5e3cc8c230e2e) (w 0x14c639f85311739 0x24ba475c62b1559 0x140c2a642238446 0x9ec670450388ae)) (q (w 0x88c28180b0925f 0x2c746b7827904ea 0x1c0401a8721060e 0x1f6429885d7125e) (w 0x1e6461187bd0ebe 0x28f2058c7170bd2 0x2f3c0c28181002e 0xc1c1be83650392))))) (q (q (q (q (w 0x1ef43af87d90e42 0x9e438b87991846 0x33cc5ce422384ea 0x25d201ac5e9006a) (w 0x308c01a87210446 0xd605887d70f32 0x10f4390825b0e7d 0xdfc467830706d2)) (q (w 0xd4380827b0702 0x2c43eb87991846 0x181c2188590806b 0x16cc0f580b184da) (w 0x2faa111c7611832 0x82c2d4425b9846 0x8ac218826a8a07 0x163460c82231202))) (q (q (w 0x1f8a111c7e30b5e 0x88c4ee453192aa 0x21643f182d5146a 0x1f7c3f18c250a62) (w 0x218c3264223806a 0x10c46cc45318c86 0x14c42cc86070b1a 0x4b401a87df04d6)) (q (w 0xe02096c7991846 0x190c611827110c6 0x16a60d58b3a8b23 0x1f7c56385990a61) (w 0x14c6612822b006a 0x88c5b8812d0b22 0x29c40e88ac6825b 0xd43ef85310056)))) (q (q (q (w 0x88c138825a8447 0x16b2111c12d0f32 0x266430b86e305c2 0x15741c0837f060a) (w 0x1f74611875f0fb2 0xaa298c27104b7 0x164601a87df15ca 0x185c63382e50309)) (q (w 0x96c2ae85990b02 0x14c42c8822b158e 0x30943f087991846 0x4b43ee80350fbe) (w 0x1f5a111c2230fc6 0xe842a587c708e2 0x181434086bf087a 0x17542ed86630bb2))) (q (q (w 0x15fc2c085cf03c2 0x8ac563855d0b32 0x1f646128591044a 0x1e6461187bd0ebe) (w 0x18c43ee80350fbe 0xd631687e30c5e 0x19942e68b8f0b9d 0x15741c0837f060a)) (q (w 0x88c318803504e2 0x308c3ec812d0fba 0x1f8461283310f32 0x10e201ac7830abe) (w 0xfac2e8412d9122 0x61408181428447 0x197c01a41438306 0xdac55d4035984a)))))))))) (q (q (q (q (q (w 0xfac28d425b86da 0x1e5c2c8c4930a63 0x1d7e63a80988e2f 0x13400a8227113d) (w 0x1e0e0c08183067a 0x1e6627484ef0d7d 0x1ef622384410d7d 0x1362431c62d1311)) (q (w 0xe444284891874a 0x904162889e90a3 0x2ec09382090026 0x4e0c281290702) (w 0x19a205dc3590cdd 0x34ec2a841278c5a 0x8409980428253 0x165421c82110146))) (q (q (w 0xed42ab865b07c6 0x63c4be40218b6a 0x143c16882fa8087 0x4ce0f387f71706) (w 0xa3c104c95d19bd 0xd441be830105f6 0xf8e0c78748858b 0x4cc1b6865f058a)) (q (w 0x1b1c3ef413383e6 0x202466a872b09f2 0xbec18d83010632 0x201c3fb8b830a1e) (w 0xa3c1778208858b 0x1574162822b069e 0x20040f3865f100e 0x1f7a099c13303e6)))) (q (q (q (w 0x35fc28b839d14c2 0x5643654209963e 0x14ac10442c582ae 0x1d240a0880103be) (w 0x201c0f88133058a 0xbf4099c65f03e6 0x2b34127850e8413 0xe022cac2d104ce)) (q (w 0x9c438586c78332 0xc0413782670116 0x227e09982310412 0x6641808ca904cd) (w 0x4cc346808f0e16 0x1b2c3fb8209054a 0x2c324bac89f055a 0x1fdc346855f152e))) (q (q (w 0xab436582a5051e 0x23bc4048209113e 0x2a5c439489f8266 0x143c115897491df) (w 0xa94104889f063e 0xc6418e850e8413 0x4cc10482fe913f 0x4e009837c8267)) (q (w 0x6540c281810096 0x8263fa876f0f82 0x1f7c13282311a81 0x6540c284f900f2) (w 0xbcc18080f50412 0x1f0610b813305e2 0x1caa4bac2171671 0x227c28788090f82))))) (q (q (q (w 0x9bc045828c8f83 0x6124c4c2311672 0x1e439580f5032a 0x74c4c44a078266) (w 0x1f7c27c82089313 0x281c4c4826f1a82 0xc0407a88090f82 0x1cac09982f105e6)) (q (w 0xc7c28747c1913e 0x2dd23e0c7c10636 0x2b5c1a782c500be 0xbcc3fb868d0b2a) (w 0x8ac0eb813305e2 0x63c0c045958f82 0x50416287490d1b 0x3d413782f5069e))) (q (q (w 0x245a162c13315ae 0x22c3e8870b0332 0x1b2c16287c1812a 0x2b5c2ca80f51756) (w 0x323c34642c58266 0x3d43fb825b0e92 0x14ac45a468d8266 0x93c287836b0e92)) (q (w 0xd0417c81e70d1a 0x197c40382c506a2 0x822346c8090b2a 0x1cac3ef84f9062a) (w 0x29ec08781170413 0x8c440480f505f2 0x227e34681330b2a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,2028458857761423481440725421441034),(15,17282053281010712182678097677928431687),(16,9187519003930297753801),(18,126455515504777),(21,8486322025807343861928),(26,14362787926),(28,995394484165582994),(29,7416311777694326096007),(32,596751179678757247349001887889),(33,3959881757),(45,66497856824778177679360139),(68,9150666050926625734753),(72,113809252556943),(76,174),(80,136904768463029),(82,71334740848004539675189385),(88,596757225156504630374375481510),(93,7248511035),(97,282270278373146871828672757766),(98,9150620989088540336225),(101,4787193422950786419182440184782988),(114,64383048328715367900954771),(119,465519862336850895076083253388),(120,1121523862779265176),(121,40213487833089871499438319610413367443),(132,118477903405421912725274630),(142,117659959230615),(143,576949579437753854169768378502),(146,118207567069210),(147,66528171884636),(148,8486515702034012422344),(150,7674777888649905578151),(153,8855279429127962280048),(161,123615100273530236125290510),(162,7584055325),(165,73148498557346151113310342),(173,10470252679),(174,12483526811),(175,1026944424327389391),(179,6510206993),(180,279807093565415736509639000104),(207,1103507267864068296),(208,134704335314994),(209,8855364950235372019744),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(227,13282196227155414196269),(228,14905419600110310195234),(229,252231818991026191),(230,95117554827398),(231,99515601338502),(238,194621209362531),(242,1324114368224616454),(244,1040455770481967273),(247,1040455771018895529),(251,69823804979453883109982342),(252,1026919683100868776),(253,1035927981128999046),(254,1035927981531652230),(258,891353100192596835057327996998),(260,8855401009271846862870),(263,1121528813870080169),(273,7248404522),(276,1342104577746755594),(281,102266259734699),(282,95669055742090),(283,102266125508746),(290,59927343505434),(291,134706416558269),(292,7453281838030795161739),(293,103915594293390),(298,544750745893543643508466991252),(300,8744693534779314937998),(301,68915745429563624255717533),(308,792729752825872427),(324,8892168412026620747834),(335,11289668611578937106450),(336,66523205206033),(337,11289920815357093109778),(339,968375087236817043),(345,1026942225236975816),(346,1089971177462849682),(347,1089973376486105234),(354,72542485994923212651446384),(357,103916131229862),(389,544992183451983894),(395,118479157797546218477649944),(403,1089987120515678387),(405,136351858475160),(406,113812742193290),(409,1338782651207984607975840436797446),(410,4243192534801622458395),(412,2312442300960211771139970346336296),(417,1085497266461335697),(430,32439284441130),(449,7718232143),(454,14794739153262386675778),(459,9150670554527931424966),(463,391858252859785238),(467,1085497266461343889),(469,9150620989089882620001),(470,12027664488512367419398),(471,98531217830747915955060808),(472,12027736550504451858438),(479,1040455772629491847),(480,1040455773166362759),(496,1049431081818857606),(497,131951865233441),(514,47830903504921),(522,132505983885488),(523,995390085313699978),(530,2312474499490454489182211777249312),(554,18777373889420711654804180977653661713),(557,6862891423489994489914),(559,2271877492634163252127011237855298),(560,2028478670243140771177216585777168),(562,463914747386011655),(564,1026937277300465809),(566,1121528814205788361),(571,133055337078985),(572,1026944424327389329),(575,123708548259985),(578,247614002861602096447494873094),(580,72543814313632103021019278),(589,12470512451469814947858),(605,66528171720760),(610,2312442301262406305528384630046738),(614,1121528813937361065),(615,7637789816663504404615),(618,63227824889926),(619,66526292623385),(624,968389382095683719),(633,53332152680473),(638,123314123386405014953541657),(641,2271889873848535090615370587144226),(645,2434136767347830231678982132613144),(647,1080962878159519856),(663,14942313113000029519938),(664,5503574042),(667,554661217604986372478236524689),(668,15034196124),(669,40683675246611),(673,7718191139),(675,544988887400505424),(687,1982691),(688,1884387),(689,16242229475),(690,136355079839911),(707,1049465722005807314),(712,63227757715482),(714,8855279430228010983536),(721,544992186337779753),(724,1085492869622636697),(725,2028404386284037923462673126735878),(726,108807751488354105707266086),(728,1085494518957547718),(731,1121523314097250473),(735,1121530461124231337),(736,1080992019110232232),(737,1117020816129196200),(738,9150666051479267508390),(739,1089954680828477497),(753,1080994213435416718),(754,16108069036),(755,15906611372),(769,132506721951920),(774,284756435575684562473986506758),(776,517964540253012019),(783,133605495595214),(785,134704335896755),(793,123314898239734150616121410),(795,13724918087124272185396),(799,136355885498580),(800,134706416484532),(802,1085468127255675049),(803,113259898847265),(810,1121530463808970936),(814,1121530463204581529),(824,14351864145614343323654),(825,8486466158039661658246),(826,14499438098204019736582),(827,118203674263578),(828,14315123789751604543522),(829,2312442300355490579888528234397714),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,2269453),(834,10470228001),(835,247614305056154502556540813318),(836,2434178864865653283477311055216692),(837,14499591230488700059682),(838,74962256095536136794226800),(839,14794739135668052885538),(840,9187564032779745624237),(841,3187043),(842,824241204979908742),(843,10884029392041627942946),(844,1765467132310904838),(846,30225285546889652440727562),(848,19949416044135956002979846),(849,3350827),(851,277328793864097631546246447120),(852,3186995),(855,3350835),(856,8929264587446643253417),(857,1035908187906162790),(858,2028448957264014187361744988487686),(859,3187015),(860,14647165200672710262850),(861,3285329),(862,14942313105852063088706),(863,15052993570294320398402),(864,1089951383434608754),(867,3758489617),(869,1080944184179867760),(870,282280555275775397087943393298),(873,1121528812594897041),(875,702641815480746012),(876,1116972981198831736),(880,9150670554527931392200),(882,68010231737543660301041803),(883,8264983604474263158880),(885,64685206127272410331078795),(886,122408203798455938494070850),(887,391858252860178502),(891,56630687957071),(892,1040453024387563727),(906,684627416971264024),(907,7600878276728274206746),(921,7584153680),(935,463924643125338182),(936,15089945614031377539106),(938,819735405792378934),(940,837749804301860922),(942,7600900817820719300686),(943,113810863341703),(944,963869287847886934),(946,1008886590141939808),(948,125903880405126),(950,517970587902730319),(952,11326598117525976858630),(954,3959832605),(956,1121529914053157077),(957,47832447057934),(958,123616354679162591376637986),(959,47832715681824),(960,128100688592944),(961,16616688734915927710272063885044563986),(962,69823399119559065517736070),(963,968388282987151561),(964,74961665777173691131297888),(965,1040449725315375251),(968,118211393020039),(972,123314123386405015691821122),(982,9150593984536695742522),(990,123314603015258981840576578),(992,8855225363939785048086),(1030,299615645351229325294250188834),(1031,63228831522866),(1032,936862535571259531),(1033,6980165667),(1034,114363102224523),(1035,132506722107595),(1036,4464634545524142039101),(1037,9150621011627119288416),(1038,56825306493165181198278796),(1039,75264598469620858676224200),(1040,6899884017769867771936),(1041,3959685142),(1042,1085463728873414795),(1043,123157785346075),(1044,544999334170386520),(1045,126456320278555),(1046,1085468127255666827),(1047,74962256293719262832951494),(1048,118211460325511),(1049,13624746122),(1050,1080949679992578107),(1051,101167351095319),(1052,118210990121095),(1053,3959685134),(1054,73450656270314461604733078),(1055,15033565217),(1056,4464621021529240895520),(1057,1013423728900579470),(1058,282280554095039643588122443794),(1059,66524144877606),(1060,544999334170427496),(1061,3959881776),(1062,66527701721141),(1063,118211527385238),(1064,72846340956970037577908358),(1065,53330005139470),(1066,1121528814205984944),(1067,1044962122311065775),(1068,136905372786872),(1069,132506252337312),(1070,1040445325121503367),(1071,132506252288160),(1072,1040449725382910154),(1073,66528171483165),(1074,1040432131183337622),(1075,9150593984536427307062),(1076,1117015865104793657),(1077,614054529363309102598229131288),(1078,14315123807345938333762),(1079,15101296721),(1080,1044962120432017583),(1081,1040432130981970062),(1082,102266997989527),(1083,3221487645),(1084,1089973374874959933),(1085,118210788909194),(1086,544997684231585830),(1087,1121523315976560841),(1088,64987585052536518210691208),(1089,123155772080155),(1090,842269899086741643),(1091,932347939015483531),(1092,118211795673235),(1093,9150670557827942449320),(1094,1035930179346415643),(1095,16711983288),(1096,463919145969901590),(1097,15033663581),(1098,1080987070167130256),(1099,8121114653),(1100,7674750867052342616200),(1101,15906472108),(1102,75264561576132708304060583),(1103,74962256095536136794194032),(1104,1085481865580085280),(1105,828762947891413043),(1106,936862533691826311),(1107,16442556476),(1108,66528171671602),(1109,102266461053066),(1110,837765749099577482),(1111,80273879416966),(1112,14160724047),(1113,1085492868750647503),(1114,66528171753532),(1115,968389381894381715),(1116,936859236700323945),(1117,96218677321870),(1118,517946946456313882),(1119,63228831416362),(1120,1044962122311327951),(1121,1121530454546858054),(1122,132506252443855),(1123,1080957378722119729),(1124,7584055356),(1125,118211393167510),(1126,68917073721254765286482070),(1127,7583957040),(1128,1085485721589465289),(1129,1080963428250878096),(1130,74962293209726508034818248),(1131,14832722058),(1132,74960263838165128617181336),(1133,4464621025927824343072),(1134,75264561576132711257112776),(1135,16711614569),(1136,1121530463741853896),(1137,647197),(1138,68917073721255861844885649),(1139,1085492869623087313),(1140,136905439903956),(1141,134697892765746),(1142,15101173920),(1143,8523413676186657964167),(1144,16712106153),(1145,6510231626),(1146,247613398214211335395356065798),(1147,4464562465387296604189),(1148,3758358557),(1149,1080987619922919581),(1150,73752592532275843088703636),(1151,7584104522),(1152,1121528813870252208),(1153,6174621755),(1154,8892267458776856264729),(1155,68008940267284168001929271),(1156,1085495068847743184),(1157,32437740740630),(1158,1040449725517127830),(1159,6510166042),(1160,114363102093451),(1161,9187564041576107335884),(1162,508966138433773641),(1163,43432856961041),(1164,508966138500882511),(1165,1085494518957400233),(1166,9150670554527931400392),(1167,63227824889878),(1168,6510280736),(1169,8892357580805170086086),(1170,48384350666807),(1171,2434178864865468816020628893401122),(1172,113259361976353),(1173,9597050912),(1174,1103514964042760327),(1175,7584096273),(1176,114363102478471),(1177,136905573720217),(1178,932356186828890247),(1179,16175112400),(1180,1035946125889749192),(1181,8486466158589753508040),(1182,109413756493959),(1183,136351656902713),(1184,133055337062601),(1185,47832447057946),(1186,15906644173),(1187,7584096316),(1188,544997684231815238),(1189,118204009807898),(1190,136904701657257),(1191,96218677297201),(1192,828746454143238177),(1193,8560329705974331457736),(1194,136905574195431),(1195,11878752288),(1196,15101198369),(1197,1080992019110232231),(1198,75264561576132708304052391),(1199,16442425404),(1200,132506990280785),(1201,10133700622),(1202,47832514355250),(1203,4462635249165255837419295248351370),(1204,6174687311),(1205,6510215200),(1206,1049465170840576134),(1207,127008023134415),(1208,1121528813870252205),(1209,43432856993809),(1210,833262149673730187),(1211,671773),(1212,118211795427475),(1213,9596829718),(1214,32439351377949),(1215,32438814507037),(1216,62871558931738411075223692),(1217,62129386938445),(1218,2454431560583041301546289728946210),(1219,47832447057949),(1221,1026944424327372960),(1222,114363102494918),(1223,132506722107596),(1224,136905506611381),(1225,16617114724944771795730637837180223498),(1226,136904767873081),(1227,123615875086320927827410954),(1228,1842027227269890082),(1229,114905475416096),(1230,14362820694),(1231,11878760480),(1232,517971138665177167),(1233,1094501717474189519),(1234,3959816224),(1235,1085481865580085297),(1236,2292159899517694934930445182451727),(1237,20106926475568271488631507921637015586),(1238,5369356305),(1239,2434171435411844410366175868420162),(1240,7583948817),(1241,16617053857906804222980023630287929378),(1242,5838708761),(1243,7785554012),(1244,133605092679827),(1245,14430027799),(1246,63779392774226),(1247,63779392774231),(1248,66528171843671),(1249,792729753094414482),(1250,72846267147482891965497520),(1251,66526963752992),(1252,8486466158036507517062),(1253,63228898762822),(1254,936862529194639375),(1255,247614305093061503154592694290),(1256,75264561576132711257186504),(1257,113813011087375),(1258,47830500843537),(1259,5369356358),(1260,12415623200),(1261,2068998919981883390543564107759622),(1262,75264524642109967228846280),(1263,16711614581),(1264,136895372165177),(1265,30238516133913),(1266,8929061901822569136274),(1267,118210789040281),(1268,98531217821736868208263240),(1269,1094492920844198035),(1270,51132592922694),(1271,63227824889881),(1272,66528171925596),(1273,66528171925601),(1274,1012659133566734209357168435218),(1275,133055337103558),(1276,1085494518957662409),(1277,124806583189619),(1278,109408387129442),(1279,8120606752),(1280,127558852821063),(1281,132506990485703),(1282,7785513019),(1284,123155504037921),(1285,6577430605),(1286,297137347494716231541116469282),(1287,127008761258150),(1289,8966158069548157690003),(1290,8892357587952868163744),(1291,74962256293718157952106630),(1292,66528037265449),(1293,1085492869623152852),(1294,15100805213),(1295,12415533088),(1296,2028456387322359833842973107478546),(1297,463919145969926223),(1298,544988887400284192),(1299,1026944424864284879),(1300,133056410869961),(1301,136905574121529),(1302,72845455256526777952116878),(1303,6174449696),(1304,1121529363693338845),(1305,9187568552323835527389),(1306,136905439977673),(1307,3959881760),(1308,136905439715529),(1309,63228831457322),(1310,1823994135250690054),(1311,842273746773524627),(1312,968376736504135827),(1313,1026944424931295389),(1314,1026944424058880157),(1315,6752269527285920612497),(1316,32439150051353),(1317,9150404814659709632569),(1318,1103514961828012178),(1319,136904767668284),(1320,62129387085903),(1321,16442597468),(1322,100066027610166),(1323,1085481321395208337),(1324,8744693553474032943246),(1325,136903493353653),(1326,1085463728873414798),(1327,1085463729074946190),(1329,932356186829086859),(1330,8486322025257252274310),(1331,896312544523829383),(1332,508960089374588960),(1333,1085463728604979342),(1334,1013430876330262673),(1335,8117409665079062012051),(1336,8597218666330316988586),(1337,1040428282691272873),(1338,2147721230),(1339,133056410730662),(1340,70428415436174596618125454),(1341,98416425255046),(1342,7785119789),(1343,62126366654481),(1344,1040432681274695830),(1345,788210208669253766),(1346,7933036814229268979851),(1347,1040455773166624934),(1348,1121497469869195312),(1349,517946396499173414),(1350,125908511481958),(1351,127008023109782),(1352,936862535705018507),(1353,29922832695026112912244742),(1354,128107534688406),(1355,127008760782983),(1356,66528171851832),(1357,114906549289008),(1358,113808983597131),(1359,132505044328590),(1360,1121528813870399654),(1361,8412728729037641613469),(1362,193138594659002634868287946758),(1363,584376614251204040031361687691),(1364,1121520016569270456),(1365,136904030462136),(1366,63779392774194),(1367,968374537145409671),(1368,927843788289327131),(1369,1080966175620202523),(1370,508960089509019662),(1371,3959832618),(1372,1089970077414260850),(1373,8412526042313250930856),(1374,837768498281513018),(1375,56826413423925238221193362),(1376,842269349062525062),(1377,133055739748507),(1378,15906513068),(1379,132506721845420),(1380,136351858450599),(1381,8523413693231168536710),(1382,101716571013289),(1383,127008760971335),(1384,121510397894802),(1385,954879132768059538),(1386,1080977166776803345),(1387,824254950485975175),(1388,15101198429),(1389,19109680895795185690677187267669344262),(1390,8892375604000980631728),(1391,4464639043075850993704),(1392,5369356302),(1393,133605092409491),(1394,136905372336297),(1395,1121530463137620135),(1396,1089984367642452046),(1397,83018429759505),(1398,56826413423925238221193367),(1399,1035927977571672118),(1400,842269348727054478),(1401,851283146326794409),(1402,123708548317340),(1403,1040445325188653191),(1404,1040455770549117063),(1405,127558852501670),(1406,96768768532615),(1407,1040432681274704047),(1408,6789226075725338370219),(1409,508960090381475872),(1410,102266997956777),(1411,544997684567400496),(1412,7416311777694326096017),(1413,6174662682),(1415,134705275207836),(1416,8929260076152112398536),(1417,1121523315976298665),(1418,111612913737874),(1419,936862535503962257),(1420,1013423729169260689),(1421,69521389052606440527167622),(1422,53330005327897),(1423,63228831383590),(1424,63228093325386),(1425,9150422813659485626426),(1426,118208708296839),(1427,132502560841870),(1428,1117024664621293736),(1429,9150670554526656102568),(1430,6752314571529672384654),(1431,1080981022584717456),(1432,8855450586257318068368),(1433,9187564043223428407462),(1434,1049465171444646094),(1435,8929233021562488823895),(1436,96768768655499),(1437,1085492869622661277),(1438,128104850071694),(1439,113812943519882),(1440,73146875099735434166681735),(1441,8855364996965891448886),(1442,6789217058629136621704),(1444,63228898762790),(1445,128106460790951),(1446,1067455378080784550),(1447,130305752514731),(1448,9150670554525783654568),(1449,468430991934480422),(1450,96768767614991),(1451,132502963716201),(1452,16175112368),(1453,8523413690482456576143),(1454,8486470661089399062662),(1455,614091105974070521880817033383),(1456,101167351849095),(1457,69521130766659259036942470),(1458,8855450582408893153424),(1459,8265069165717538734161),(1460,828762948898177171),(1461,8929174493463661822102),(1462,8412526041763293757582),(1463,1116991675178483832),(1465,6577315882),(1466,85772310077578),(1467,968375087236792473),(1468,63779392733271),(1469,136355684065397),(1470,9150675030637351862389),(1471,124806650757288),(1472,74962256293718160435437736),(1473,8412557571359201657000),(1474,1026919682631073959),(1475,134706416476340),(1476,1090003059340124272),(1477,133051376877661),(1478,30225396254380090508771338),(1480,1116992770998689846),(1481,544998784414572614),(1482,7583907882),(1483,544999334170386488),(1484,6899906541816393212058),(1485,68915671629080378624761991),(1487,842269899086995622),(1488,1044962119693820079),(1489,842273747109200022),(1490,136903225057464),(1491,1103498469489172659),(1492,6899906541816393212043),(1493,6936818046012461760659),(1494,53331616178208),(1495,1040432681274720431),(1496,1085495068646301872),(1497,517946396499173398),(1498,1121521114201645228),(1499,1103514964042612871),(1500,1026919682631098536),(1501,927840490828922958),(1502,123159127523403),(1503,15033630753),(1504,117657945169943),(1505,14430126103),(1506,73148276912643758413807648),(1507,67706708771828323725033504),(1508,1008905284121591904),(1509,102265050841115),(1510,963872585039691799),(1511,117659959230487),(1512,927841584165601294),(1513,123159127375905),(1514,810742502202146832),(1515,1035926881885814886),(1516,1085495067438088337),(1517,47832514355238),(1518,32439284244505),(1519,4026982425),(1520,1819518574713471015),(1521,968367938397724810),(1522,1121498024188764299),(1523,2040037),(1524,126454038577185),(1525,66524144861216),(1526,463918595744325646),(1527,6936696433977169379421),(1528,6863017558368784269427),(1529,2434178864865948503441732438204450),(1530,15052993577442286829634),(1531,15089959129231527313442),(1532,544988886527975456),(1533,1324114368224616471),(1534,74962256293718159898493070),(1536,4464621029774303100976),(1537,114363102445583),(1538,252569993078390026048196853766),(1539,842269899086766219),(1540,932341891634380939),(1541,8523413693231168536719),(1542,8966153565948933161160),(1543,12470512453119216607250),(1544,14351864159359312551942),(1545,9187564043776405405867),(1546,7584104490),(1547,1085497267669303441),(1549,1121514516997619865),(1550,123708950970513),(1551,123709018079325),(1552,1026944420837302417),(1553,14362001441),(1555,4027015218),(1556,483378),(1557,7718002743),(1558,7785553980),(1559,16442597436),(1560,2213875032562933694490),(1561,91812912316438),(1562,50581561761818),(1563,96768768655375),(1564,792729753094307879),(1565,6457126068525012877334),(1566,62128916791313),(1567,1026944424326987921),(1568,8301863579623441465489),(1569,14351864157160289263626),(1570,18777373921608059924081185396179214370),(1571,9187564041576979701936),(1572,2028404386283927211470834052063238),(1573,544988887400439881),(1574,75264524642109967161540760),(1575,6863013050920530706601),(1576,1040432130981060640),(1577,4464634540576004128841),(1578,8929061902373466005673),(1579,123709823328401),(1580,1116992773615460380),(1581,1121528812326486185),(1582,391856601981779985),(1583,6973711533059362496566),(1584,63779392643122),(1585,932341891634348167),(1586,11812520078),(1587,3288653839),(1588,69520134529876093897367686),(1589,30239321489425),(1590,932341341543014539),(1591,113260167282749),(1592,117269494108169190139822114),(1593,1121528813870096557),(1594,932341341542989959),(1595,1080977169931051089),(1596,7718232093),(1597,1103503417291497651),(1598,7785422908),(1599,1121528812259319953),(1600,842269349196734606),(1601,824254950418817166),(1602,136905573703833),(1603,8412526040113757782171),(1604,1116992772810154000),(1605,828762946549137542),(1606,131951865233469),(1607,131951865233435),(1608,118211594559689),(1609,16712007737),(1610,436899747228770336),(1611,53331481591834),(1612,247617327739620402908436430882),(1613,72845418363038630533013646),(1614,102266795638811),(1615,66498483964537087903039633),(1616,495231633054083373942468378758),(1617,53332152901664),(1618,837748703112060986),(1619,62871780292669494613074056),(1620,11878727712),(1621,136905506594969),(1622,463924643528040486),(1623,136903493329049),(1624,16616688715104353277841031299877453839),(1625,131955220652110),(1626,72845344589573134576918664),(1627,1117005969499996217),(1628,810742502202245148),(1629,8855473044873370263623),(1630,594245071879327059109264850984),(1631,5903665253400881897533),(1632,127008760193063),(1633,118209782366343),(1634,671755),(1635,1026919682966642856),(1636,14429577351),(1637,16174686353),(1638,1080977166441234492),(1639,102265722617994),(1640,508960090113040416),(1641,8929151952371149709393),(1642,9150675063618673508408),(1643,74962330121229603585056975),(1645,544997684231733304),(1646,132506654736553),(1647,9150675063626592550962),(1648,62128916922385),(1650,1116992773347049504),(1651,1013423726149181585),(1652,1026944420635943057),(1653,1067478468093370536),(1654,391845605321973785),(1655,102265051127866),(1656,1946296334),(1658,1080949682677350433),(1659,66528037625904),(1660,4169428079254035374094),(1661,842273747645841542),(1662,1121529914053157045),(1663,74962293182680717524852908),(1664,14428987415),(1666,1293597046426616812937545711566062309217730594),(1667,74961665921321318558793817),(1668,9150666047630171045977),(1669,968376736571383955),(1670,62128917250065),(1671,10470162465),(1672,62126433763345),(1673,7674777876554807623819),(1674,125906296438807),(1675,7600707138842318561312),(1676,131956428611680),(1677,7584104527),(1678,16175112241),(1679,15033663521),(1680,7932820613957418115208),(1681,1116992773346951200),(1682,963883580424872014),(1683,20106885878558996460207921833785753618),(1684,118207567069258),(1685,5302173710),(1686,8486497687635838484680),(1687,5301813265),(1688,9187559539076595622088),(1689,837748700830187535),(1690,136354475212833),(1691,123157516566561),(1692,1080987065535692879),(1693,1035949424760176840),(1694,1117025762320228430),(1695,73148535509391543813988509),(1696,64986515114354248252702858),(1697,12415631392),(1698,11812552846),(1699,11812552719),(1700,16174686381),(1701,569514684466392652439331405958),(1702,102265050628118),(1703,968317905651556366),(1704,66496823744058005491163275),(1705,127005942538416),(1706,127005874421792),(1707,136901480063142),(1708,133051376877629),(1709,8855486620552029077654),(1710,1089950282312196145),(1711,32437740740622),(1712,8929061901823307538601),(1713,117657945956491),(1714,19940712116484829482945204749225787426),(1715,8929160991461878939726),(1716,10402054158),(1717,16241279009),(1718,123616354679158742884614178),(1720,842269349196734603),(1721,62568515887658852229988495),(1722,113808984064071),(1723,7637843855460718141578),(1724,6899911046515867697290),(1725,1040455772025577647),(1726,932336941617201287),(1727,63228093325338),(1728,16174686377),(1729,63227757674522),(1730,9187505471138766872729),(1731,8855274888140710928435),(1732,127005875323022),(1733,11409866894),(1734,13892706443),(1735,127558852821175),(1736,9187577553474702426318),(1737,1121528812326690992),(1738,1035927981263011974),(1739,63227757641750),(1740,8560329705974331482318),(1741,66526292402214),(1742,62129655382033),(1743,5838684185),(1744,113260167282721),(1745,3210107311030209298446),(1747,50581561810989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2c0858d0b0411 0x202407a889f03e2 0x1a3409985950462 0x2e0c59e865a8413) (w 0xbc014822b05f2 0x165409987f715ae 0x18ac4df468d8412 0xbe40f986571002)) (q (w 0x1654099868d14f6 0x1a3632f88070412 0x227e08a81170d95 0x4cc44f868d0fbd) (w 0x227e16c86568d1b 0x9ba4c4c1990309 0x4cc07a82310f82 0x343c48b47c18d1a))) (q (q (w 0xd3c12d87d10e16 0x17c13080950116 0x1a3411880f50fee 0x1f040f3813305ea) (w 0x4cc442868c8267 0x93c44f850e8267 0x79c10485950266 0x1a3411882c50f82)) (q (w 0x8261ce8a628267 0x1eea162c18f10ed 0x63c3a645958612 0x1e946b5877a8d1b) (w 0x22160aa87b68f83 0x17324dfc28514e5 0x18da503c3850712 0xd6405d866b0972)))) (q (q (q (w 0x298654787e09423 0xc141aa8c490305 0xe041bf81030606 0x41c5304ad7830a) (w 0xd4c33c4a6181ea 0x2c360bf8c430676 0x6041748c1118e1 0x21c2d5c5ab161a)) (q (w 0x2b5c1aa8305010a 0x2c2256bc37f0702 0x9ec54d4b098352 0x4ec05181389537) (w 0x2c360ab816c8147 0x20fc59ec07912c5 0xa040fc4b478116 0xa94322826716e3))) (q (q (w 0x31ec5988ba6971f 0xbc44478b8f0cae 0x2545a382f50462 0x112c4674b318116) (w 0x2e761a4826e968f 0x2e9e3e7880f0f8d 0x2625ffc55d0fd1 0xbc45b082f5173a)) (q (w 0x2d861d28d9685e3 0x33ea3c6c1330f19 0x8c459642f185e2 0xbc61788b3105e2) (w 0x262596c4bf0951 0x32341bf42f185e2 0x306659686569663 0x347c41f81591aa1))))) (q (q (q (q (w 0x6743f34c258312 0x31dc5b387ea98e3 0x31863168c6096cf 0x1b4a61fcbe7187d) (w 0x262c3cb4c778ef2 0x28361e98a0c9317 0x233c4a7c94f0131 0x33660d68c1c98f7)) (q (w 0x17ca671c3210cb5 0x2ba21e7c3cb079e 0x21cc4e445f38cbe 0x313c55d49c980ca) (w 0x10ec203843895d3 0x313e0a0816e880f 0x20de0c088370675 0x24da679c2f105f9))) (q (q (w 0x7c404c4d0388e2 0x369611880989adf 0x15226d4c4f11051 0x33cc17c4dab89e2) (w 0x7b60f6831f19e7 0x33aa6d6c0970131 0x11ac0104ceb8aea 0x311e1c98c468043)) (q (w 0x30720c5c18b19d9 0x8444ba4ced835e 0x242649b89088423 0x28c246ac93711a9) (w 0xe4440f497597ce 0x28c60cd8972903f 0x138a696c3911a59 0x15ac2814daf81b6)))) (q (q (q (w 0x272602f89c88a07 0x1020cbc19709e5 0xe1c56d40418722 0x262e3cf898a89e7) (w 0x274246ecbe711b9 0x190c06249d197ce 0x207e1cc881e818b 0x272256dc0d31b5d)) (q (w 0x120402049c98006 0x240463b8ac48083 0x9c461b448190aa 0x30de03c832c958b) (w 0x29f2310c62109bd 0x9344454a7d86be 0x36be471874c98ef 0x2fba6d8c08317a9))) (q (q (w 0x2fbe28d85150282 0x1fa43f68bff0b01 0x57402c81769b67 0x9540b8405982c2) (w 0x1c6c18a87ba82bb 0x36d60aa87aa84ab 0x196a6dbc1550a61 0x2f2c0c14db98b16)) (q (w 0x79c04c4dbb9076 0x58602f81609b7b 0x36fe00280090135 0x37063e48d190445) (w 0x370e0cd844d0a95 0x2c2c1f5817b0851 0xbac15d80c29b8b 0x12bc3664dc785da)))))) (q (q (q (q (q (w 0x6240b98d1e9b93 0x210613d88409b97 0x1fac3f7881b0f11 0x16562ca87928f13) (w 0x37363d183091011 0x28da6e7c1550679 0x43406e4dd18612 0xd641b487389ba7)) (q (w 0x16602c81709bab 0x2dc20b8c9850a05 0x35cc1374b71850a 0x1d4418883809ae7) (w 0x142c35e86bf0392 0x17d42258cb29baf 0xa3c4324dd98bf2 0x182c2ad85630c36))) (q (q (w 0x32ee65d87d08ac7 0x1eda6edc1070f41 0xa1462d4ddd8896 0x15342228bf498b7) (w 0x369c13e4ddf8a92 0x9f6222844b17ea 0xecc459881111a1 0x369e29588c89023)) (q (w 0x6c2586c0e11619 0x30d46e74de19836 0x269c43b4c3582aa 0xe945c949a786d2) (w 0x4f416981369727 0x2f2e0aa8bca9b9f 0x1a1a482c4f91209 0x106a6f1c085010e)))) (q (q (q (w 0x66437d4de580c6 0x191632280989bcf 0x37a653a877b0e6d 0x20026f5c44f1b39) (w 0x37b63ef8807101e 0x1e16418878510c1 0x1c4200fc01f0afd 0x182c51a4861862a)) (q (w 0xfe420085cc9bdf 0x83410185808803 0x215420889008b03 0x62450a883e90ab) (w 0xe6c4598d92942b 0x37c62ae87b49b27 0x1ad26f9c4f10a99 0x12445b980510752))) (q (q (w 0x10b420083cb0932 0x2b844b4855d1616 0x8841f04df587d6 0xf860cc870a8443) (w 0x66437887070b51 0x148c2a34df7832a 0x37e65af826c8a8f 0x146a4fec59913f9)) (q (w 0x2ffc47f4dfb82aa 0xda43a34dfd8fd6 0x1fe45bc87d89bff 0x1c3a3ecc56f0ad2) (w 0x166c6004b7998c2 0xdec0cc870f0e12 0x33dc4054c018702 0x2e7417f4c619006))))) (q (q (q (q (w 0x25c0f8832d0062 0x2e0a5cec0030132 0x15cc17e82ff043e 0x38060ca872e99ef) (w 0x5b2701c65f0abd 0x22b2702c0ab014e 0x25c00181f1173a 0x381e2048930973b)) (q (w 0x381a5cecb9d0131 0x367c3954e07881e 0x145a04e09910a 0x133e00184ce9683) (w 0x22cc1cb4e0b8132 0x38364e48098872f 0x31a2707ca630131 0xf12634c003012a))) (q (q (w 0xa945b8888710a2 0x35e417e81f116ee 0x3145e448518226 0x11465088810356) (w 0xe4c0ec83990ffe 0x35e4118882510a2 0x7c45bb82a50aca 0x139408982fd03ce)) (q (w 0x130425441e78226 0x79c012813b09c6 0xabc08982fd1a16 0xa04133402596ee) (w 0x1d120f3c1f10456 0x155c47282af831e 0x159668f8d0f0312 0x343a428c0930131)))) (q (q (q (w 0x22063428d1f19da 0x1aa36bc18f0dad 0x24441f88071102a 0x14746e24071811a) (w 0x315c2ab873d087a 0x343c3428189183a 0x62460e48e59a3e 0x244668f8d0f0e7a)) (q (w 0x26942a585ef0175 0x234e0e988d29943 0x262708c1131501 0x7d45fe4e1398d2) (w 0x87c2e24e15952e 0x37541be421f8b1e 0xdec2f6866a9c2f 0xc4c3248d049c33))) (q (q (w 0x17ac5fb4649861e 0x17ae10687310e86 0x19ac2fb82c11ad9 0x16945fa85eb0bae) (w 0x1cc43a1864b041a 0x19222f5c62d0e76 0x1cc43a185eb0a02 0x17ae296862d0e76)) (q (w 0x30b2325c4bb0e99 0x2fd432685a71332 0x1d0c2f5864b0a02 0x1d34316873b0e62) (w 0x27c43a645a78e82 0x1d1a2d3c5a70bd7 0x212440c85991742 0x2fac39c86670e6e))))))) (q (q (q (q (q (q (w 0x9ec39a89a506fe 0x192e0c481af0de6 0x315c2aa8a9b0de5 0x30b4325851d0cce) (w 0x1d3431685a70bd6 0xfec4f4873c8aab 0x1bcc36286bf08e6 0x348c42089ff0ea2)) (q (w 0x1cec398874305be 0x18b45cb850709fe 0x154421e85530312 0x17ac28e871109f2) (w 0x1d342aa88610976 0x157c42b44ff8b4e 0x166427f87370e6a 0x21845cb864d0e8e))) (q (q (w 0x1d34316860b0aaa 0x1e743ca878289ff 0xaec0dc80bf05c6 0xcf419d818104ee) (w 0x9de1ac89a506fa 0x155621e855116cd 0xe6c1eb862113f1 0x21543bc8955131e)) (q (w 0x2a822d3c5af16b2 0x4b22f5cb8516fe 0xeec4608a870bfe 0x101e203839a825b) (w 0x22ca310c6f90c3d 0x192e30f86211346 0x138c32b88750c51 0x133237cc49d0c72)))) (q (q (q (w 0x11f460644cd8b76 0xe44606447d91ce 0x1cd664889388b77 0x101a39dca7f0de1) (w 0x1be2203c3bb151a 0x27922c3c49d0b0e 0x2b2c00280311746 0x2dca37cc55f14ee)) (q (w 0x35da3a1c1b9037a 0x1f22420ca870776 0x31dc53848559616 0x21d63748a1090c3) (w 0x173c55b87510c1e 0xd6461685d706ba 0x21d63a888749347 0x28dc19d817905d1))) (q (q (w 0x27961ac83030522 0x21d44fcc1551179 0x17d2508c9e506b2 0x2adc4d1860f0d12) (w 0x30b425c835d0b9e 0x175c05d83ff06b2 0xd741e989b286bb 0x233c2fa830507fe)) (q (w 0xd6461684b91096 0x284405dc5d70176 0x175c3fe87c50eee 0xd763dd89e50f76) (w 0x6140c0807f1821 0x1a2604a86d88c1f 0x1c3a4d1c1ad1841 0x26ce69a8e0119d2))))) (q (q (q (q (w 0x233a4f2c22715bd 0x29de21e8a1184f6 0x1fec61085570e1a 0x149c246896894ff) (w 0x2dfe0d68d5c95bf 0x6125d0ca491891 0x10fc0b849cd939a 0xb1c12084b907a6)) (q (w 0xe0432786510a9a 0x1f0c3b9837d178a 0x141418a81a50a7e 0xdcc19c41718e5a) (w 0x53c29d81808673 0x35ac0a0818087a7 0x201c21e87808a0b 0x31a40968a851182))) (q (q (w 0x3024138855f0242 0xc004878f0462 0x14ec17a88208a77 0x302404a827104de) (w 0x14143c782311ad6 0x199c1bf453b81ea 0x9c4581844b0bee 0x1e452e8c07100e)) (q (w 0x1f4c48b81850e1a 0x8c407a8d6b0a76 0x29ec410453b8f1e 0x9ac1378271005e) (w 0x6040c2814100f2 0x2c2327c0f50f1e 0x2c62d981eb050a 0x1c323c0c25d158d)))) (q (q (q (w 0x2cdc34381a900fe 0x103425786cd02de 0xfd42ec88f30812 0x1dcc21b89cd07ca) (w 0x12c03c853f0ff2 0x25ac1e8843d030a 0x6040a4874b1242 0x1a1c6e446cd9ad6)) (q (w 0x1f4c0438bad12d2 0x248429183d10d9a 0x12c3fc877312d6 0x8946b58181030a) (w 0x32406880b90c9e 0x35ac07a853b0d82 0x2c0c14388068d9b 0x10f445287d319a6))) (q (q (w 0x22966b5878f0a96 0x77422283a113ad 0x19c436d85d310da 0x28f428f85110fa6) (w 0x1dcc196814f0a42 0x229402587f90f86 0xa457e8181030a 0x1e3c36680110062)) (q (w 0x14ec327822501ea 0x3d4282453b9ad6 0x1b3648b87d28a0b 0x8c46038c090e1a) (w 0xbb43d248a58f1e 0x77c07a828f05ea 0x61403c826f1042 0x8c407a88a504e2)))))) (q (q (q (q (q (w 0x14166b585050f1e 0x208621b858b102d 0x193e2828d6b0c9d 0xfd41ca8409144d) (w 0x1c32542c471086e 0xf9458c84371536 0x2a1440385d70ba2 0x894282878f0ff6)) (q (w 0x2a1629d87ed0c9e 0x21b436d83a103b9 0x1f404086710cfa 0x2b844eb870d095a) (w 0x1dcc21e848311ce 0x1f63fd87f90f86 0x181414389170e19 0x175c2ec880700fa))) (q (q (w 0x1f4c5b982230baa 0x3d46b5878f150a 0x89428286c10172 0x25ec29d87ed0c9e) (w 0x2d1203ec0f51ad6 0x1e94183872d0356 0x1cb2040c30119e6 0xc2418a87a5021e)) (q (w 0x14160d58a7e8743 0xc1c142872d100e 0x33cc04087a51572 0xc043a583a11016) (w 0x8ac1bf838106d2 0x1e3c57e826f04e2 0xbc29d87ed1ad6 0x8e03e80290046)))) (q (q (q (w 0xc041848aff0f49 0x1e3c4d2837d04e2 0x1dc203ec7b906b2 0x1f4c15e82a3010a) (w 0x3fc6338a6105ce 0x1dcc0c081830206 0x54c06140818f86 0xbac17381030547)) (q (w 0x1e3c3e1826d03be 0xa8a1d0c3010662 0xb9a151c3310f86 0x61408182a3180a) (w 0x1fe43b983a100f2 0xd9413883010af2 0xdf41c082410102 0xe8618083310f4a))) (q (q (w 0x9ac29dc2250679 0x1d2c0a383610f1e 0x6244ab43618f72 0x357a1b0c7b906c2) (w 0x1d2c0c4836100f2 0xc8c16e43618f72 0x1b6e03c81828c9f 0xe7a3b8c32105f5)) (q (w 0x371a1cfc4950202 0x12c03f826d03be 0x1e3c3e1818500f2 0x2986164886492af) (w 0x2a1621d80690659 0xf1c3398069167d 0x2cde03c87c09537 0x266461682c306f9))))) (q (q (q (q (w 0xf545fa82c38ea2 0x2f162d78c129747 0x2fde6b584d112f5 0x25aa602c30906f9) (w 0xcc0624c0d9ad6 0x30462728a8105fa 0x8843f083bd1259 0x1cb44cc813b0f32)) (q (w 0xbec3d28b1d060a 0x196c22982cf05b6 0x1c346698ab90cae 0x1dcc1438281050a) (w 0x30343c787f90f86 0x8c1c0830106fe 0x8866b589a50f72 0x201c53485d7135d))) (q (q (w 0xf446b587f90f86 0x19a2496cc0d0a82 0x195c302862b0baa 0xe04180843d0442) (w 0x24b460685411ad6 0x30443d242218c86 0x202c2788beb0fc2 0xe04180878f0442)) (q (w 0x35ac4d287b90046 0x359a110cd6b1242 0xf9421e839d083e 0x14bc4d78548883f) (w 0x9cc22c84530392 0x33ac04982b90e1a 0x77c100826704da 0x35ac3fc87c30ee6)))) (q (q (q (w 0x18142ea8c5b0c86 0x10f411082710f1e 0x2fdc490492d981a 0x1c342568453090a) (w 0x25ec0498d93003a 0xf2c21984390816 0x10744968583073a 0x18146b587fb0ff2)) (q (w 0x181c2cc89011006 0x9c4606843d0f1e 0x26ec0c244858442 0x8942e8492d9ad6) (w 0x108c49687e094d3 0x2404401839d074a 0x1f4c21e822104e2 0x9f2211cc0d090a))) (q (q (w 0x19c433f82410d4a 0x614029801b1526 0xae436080b90306 0x9b42168ceb011e) (w 0x80463382671672 0x108c2c1857f03be 0x12143e98cd3089a 0x181430388030b32)) (q (w 0x1f0c3b98c5b1202 0x303421e8d6b0ff2 0x6e3c7822104e2 0x1f4a13ec1f3147d) (w 0x1e43c780931a56 0x1af427d85488847 0x116422981c90a5e 0x11664ff82a104e6)))))))) (q (q (q (q (q (q (q (w 0x12160f881f30189 0x160c15180811005 0x904353820b0206 0x28dc1be82eb0f72) (w 0x12143d28309108e 0x9c4211826d03be 0x1c344ff878f0bd2 0x88400d880b08b2)) (q (w 0x1f0c3fc8d6b181a 0x13435040818ee6 0x199415185d10306 0x211c175810301fe) (w 0x1a9c10582010c9a 0x28dc1be87b90482 0x1fe43e187730612 0x1f2105cd6b13fe))) (q (q (w 0x3140b8810b147e 0x24c04787d30d82 0x1e942428b3904da 0x1c34040841f0416) (w 0x17a400d880b08b2 0x1e3c3fc87c30ee6 0x8841388c0d1ad6 0x9ac1f28a688037)) (q (w 0x1f4c3868093086e 0x201c225845d0bde 0x1e3c11082710036 0x10e200dcc0d087a) (w 0x181c03ec26d1696 0x16bc218858c8103 0x2bac272410b9202 0x384439641719ad6)))) (q (q (q (w 0x1e3c18483150f4a 0x2164405420b8602 0x20ea110c3010416 0x8841c0441f8106) (w 0x88613887e11ad6 0x1ee41388d6b1349 0x82c2238d648847 0x233c2eb836506ce)) (q (w 0x35ac3b9837f0702 0x201c13887d30af2 0x8c54787e10442 0x1c32105c7e10846) (w 0x1f4c21e8483135a 0x6c3f688c50aa2 0x138c01186608443 0x1054514839b097a))) (q (q (w 0x82c3f087fb0442 0x232469f8d588417 0x6c3f687fb0a3a 0x88610588070fc2) (w 0x2a3c24589690fa5 0x154c1b0802309c6 0x8843f0801b0fda 0x2dfc46744159716)) (q (w 0x1fb42a88a7f087a 0x88410588070036 0x217c521420b882a 0x1056183837c8443) (w 0x216432b8c2f100d 0x28dc18083091016 0x108e1ac8d6b0f4a 0xd642118d4315fd))))) (q (q (q (q (w 0x3662211c78f1ad6 0x160e2d789011762 0x1b0413e8b3700f9 0x2ec457b888708e2) (w 0x82c21187b90046 0x1f600d87ed0f1e 0x41c18481cb17d5 0x82c6b587a50f82)) (q (w 0x7cc37c82668397 0x160c405807d0396 0x132c3c7801b0fda 0x33da03ec55f0416) (w 0x17be0f98857173e 0xc1c39680e31881 0x7d455c84250d82 0x2c4c386822b03be))) (q (q (w 0x22944ab826b04da 0x41c4a180791016 0x1e941d087c10396 0x8c03e88070bde) (w 0x1fe43b984230f72 0x1e3c00d87ed1ad6 0x46a03ec55f0416 0x8c06988790356)) (q (w 0xbe42cb8a81127a 0x1e3c00d87ed03e6 0xdfc2af820b0996 0x9c46b583810602) (w 0x6ac6ac420b80fa 0x1e94183872d0743 0x35ac1bf83810416 0x1f4138801b0fda)))) (q (q (q (w 0x1ee40118a808417 0x1e3c1c089a50602 0x108e03e82711ad6 0x154c4768ba5033d) (w 0xc0440586570aae 0x82c21183810396 0x35ac3fd807d04e2 0x356203ec01b0fda)) (q (w 0x6c3f687fb1486 0x67c1d08552833f 0xdfc1c083070e5a 0x72e00d87ed1ad6) (w 0x176c1848305124d 0x19b4337837d095a 0x14740cf839b145e 0x1fe43b9855311da))) (q (q (w 0x6c3f68d6b0ff6 0x1c3413d81ca8417 0x21c15141cb900e 0x61417487b906c6) (w 0x278c1838bdd17be 0x1d2c3e9872d01f6 0x35ac0d68473035e 0x1b32151c01b0fda)) (q (w 0xd8e39680fb1ad6 0x16a43a5808314e9 0x72c23887d306c6 0x1fec10582a30e1a) (w 0x72e00d87ed1ad6 0x35ac28e819f1141 0x1fb40e58551033f 0x5143a5420b8036)))))) (q (q (q (q (q (w 0x1fec2a88a450a3a 0x201c0e5801b0fda 0x6b453f41458416 0x1cb418388f90e96) (w 0x6c3f68d6b08fe 0x14143a541cb828a 0x1cb400d87ed06d2 0x9ec1bf8381060e)) (q (w 0x72e6b581cb0e1a 0x2fac138886116a1 0x263c2dc85bd1016 0x1fec0e5880711ce) (w 0x6c3f68d6b0f1e 0xe441c782df00fa 0x20c5f64145828a 0x10ac68087e08397))) (q (q (w 0x1cb448b808301fa 0x10f46b587fb0b52 0x120c38684710fa6 0x52a105c01b0fda) (w 0xa8e68584e5127a 0xc0415181cb0fc1 0x35ac105874b11f2 0x5143d2807d1006)) (q (w 0x1c3423887d3087a 0x8c00d87ed0906 0x1f841ce81708397 0x8946a38bed0856) (w 0x267c10382730672 0x1ee41ac89a5146e 0x120c3e9870d0396 0x35ac3fc843d08e2)))) (q (q (q (w 0x1f4401801b0fda 0x16a42e34171828a 0x1fec3dc8361146e 0x1fb40b885571ad6) (w 0x2a544c741cb8036 0x28d440581cb0046 0x5c42a8819f071e 0x22820e5c01b0fda)) (q (w 0x5c42a8851d1ad6 0x25d2105c01b0fda 0x1cb4482880b0b72 0x82c1b4874b0b52) (w 0x15440cf81cb0fc2 0x1fb46b587fb02e2 0x175c54441718036 0x35ac1c0830118c2))) (q (q (w 0x1f603e8171100e 0x23e43a58b7f1841 0x1e3c3fd8d790602 0x1c3400d87ed1ad6) (w 0x1e940b8880704f6 0x1e3c6038023028a 0x1f413d870d04e2 0x9aa00dc171100e)) (q (w 0x28dc19c82251256 0x9d413c801b0f72 0x1e3c3fc807d04e2 0x5140b888071ad6) (w 0x2bfc1548b708037 0x98404c4023975e 0x5164d186f080fb 0x6a0b8c62d1859))))) (q (q (q (q (w 0x1cbc316819f8cbe 0x280c32f89f68397 0xda43888a430a66 0x1474334866d0baa) (w 0x26b4378420b8e4e 0x154438f843d0906 0x72e0e5820b118a 0x19b4105c1891439)) (q (w 0x1c6c49f8359146e 0x127439a42738396 0xa8e46285511436 0x235419cc9451239) (w 0xa8c30f847106c3 0x1cbc139862d0036 0x204438a43638e4e 0xd8c1c883a193d6))) (q (q (w 0xa8c30f84711062 0x1c9c139862d0036 0xe4440842738e5e 0x1c9c4dc871506c2) (w 0x9ce23882730f22 0x1cbc13988b50035 0x14740e5871b06b2 0xd8630f801a84e7)) (q (w 0x1cbc28e8273116a 0x72e0e5871b06b2 0x6c245862d1379 0x23142a882a30e6a) (w 0x1ca4393872f0396 0x25cc28884288397 0x122c4b481890106 0x10f424187350de2)))) (q (q (q (w 0x9ce38f85510aa6 0x34ec1b1c61f1469 0x28d2139c1cb04e6 0xe8639383910742) (w 0x624462851d134d 0x290c388847110b6 0x231423888310742 0x72e39381cb04e6)) (q (w 0x9ce23883bb0f09 0x137c25e864b13ed 0x225c39743a18aa2 0x1c44310801b1466) (w 0x15441d083b71486 0x1c7a1d0c1cb0e4e 0x10f40e58273135a 0x72e1d084830de2))) (q (q (w 0x20dc4d181470e21 0x1c9c1bf827b0de2 0x2692139c1cb0e56 0x1c621d0c27b0332) (w 0x51c18088bd04e6 0x268c38886850086 0x1c9c1ac83a10de2 0x9ce00d81cb0e56)) (q (w 0x108e32683790bf1 0x512139c2730e35 0x51639386850332 0x16d41cd840f0c41) (w 0xd6428e8a4f0b0e 0x1c7c20f86f0881f 0x194c31c8a2708f2 0x1c6c13981450e4e))))))) (q (q (q (q (q (q (w 0x9ec37844258aa2 0x16642c385f908f2 0x103c2a8843d084a 0x1cac139871b0e4e) (w 0x3554672440f8396 0x103c38d814506b2 0x24c6898714881f 0x1bc44dc879108e6)) (q (w 0x26941d08ce504e2 0x9cc0a2871b06b2 0x109604c81cb0e56 0x14161ac89e1146d) (w 0x109440f8a270a3a 0x9cc38d81cb0e4e 0x1cea212c40f028a 0x1c9c40f855108f2))) (q (q (w 0x9cc38d81cb0e56 0x18ca2c3c40f028a 0x27fc2238c2d0ea2 0x2694399898306b2) (w 0x1c4c2c3872f0b36 0x51438d87250e3a 0x103c39481cb0e56 0x109430f84250e3e)) (q (w 0x1caa0a2c65f04e6 0x9ce28e81cb1192 0x1c7c207c55d1a35 0x6c69f89410e52) (w 0xda43888a43028a 0x72c395872704e6 0x1c7c4718710828b 0x284437884731346)))) (q (q (q (w 0x10f40e5872b0e4e 0x245a0a2c1450aa2 0x2f620e5c0831a9e 0x14844364273850e) (w 0x67439144258a3e 0x148614c8ab6888f 0x161e37d80830f2d 0x171e38780830fa9)) (q (w 0x138a2f7c0fb0289 0x11c421b46078c46 0xe441ec83968c3f 0xa5419d43978b86) (w 0x41c01a435b86b6 0x17be2f78bc08b87 0x298a310c08319f1 0x1e2c1dd86d900ce))) (q (q (w 0x9bc11886d88c47 0xe7458f42319482 0x139e06c84e70c67 0x1b64033863314c5) (w 0x6c11881df09ce 0x8c631188050cbe 0xf1a273c6db04dd 0x29941968b3f0462)) (q (w 0x140a0818300f2 0x8c62bc80d10012 0x6343f78c1d0e1d 0x6363a681890322) (w 0x1e9a0c8c1570462 0x21943f182319286 0x6340c888050f16 0x50406880d702ae))))) (q (q (q (q (w 0x1f8c0c6823081af 0x1b6431181591392 0x6a0c8c14110ba 0x197c0ef839d163e) (w 0x254033826f14c6 0x267c1354231900a 0x298a311c35112f6 0x16045c685d307ca)) (q (w 0x11c58f855d073a 0xc041608bab0db2 0x7c4402838106fe 0x9bc439827103be) (w 0x6c19887fd04d6 0xd3a0f8c6230cbe 0x25c36c80d7055a 0x7c631181f1012a))) (q (q (w 0x1e9c4bd8c3304dd 0x188c1a7828f03e2 0x25c6be8c748c47 0x270c130832c8c67) (w 0x188c019800301ae 0x7c4130819114ca 0xce31180d71386 0xcc63a868904dd)) (q (w 0x173a019c62301ae 0x175c1b3855d0d3a 0x139c1bf81530582 0x7fc19887fd1802) (w 0x664138865f0036 0x201445d80930e1e 0x2bec13382851012 0x10ca0f8c2670436)))) (q (q (q (w 0xe7447f83e514ee 0x2b1c404855d163e 0x7ac1308215100a 0x197c00d81f103be) (w 0x74445d80930e1e 0x31ac22a8c7a83e3 0x18bc31882390332 0x185c5b788090e1e)) (q (w 0xa3c1558b710126 0x1e9c0158a6503f6 0x1ff43e28bab069e 0x140f887ff0eee) (w 0x197c00d855d0af2 0x9c412d41ff81ae 0x33c40cc874d06fe 0x1ffc03c80930e1e))) (q (q (w 0xa9c1e3421b86a2 0x29941968b3f16de 0x15e40ff821b0496 0x7fe004800503e2) (w 0x634130c1070065 0x2dbc1dd836b0fc6 0x86c0f8824b065a 0x7c41a08baf0f4e)) (q (w 0x10ce0ff88050012 0xcc0cc89b30319 0x36c48687e3020e 0x2eac1a787a714f6) (w 0x1ffc0ff88050866 0xce06b8009000a 0x36e15682ab0651 0xb445b7821b0495)))))) (q (q (q (q (q (w 0x7c401980db069e 0x18cc36c403381ae 0x35c0c8823081af 0x23fc40440db8066) (w 0x298c21c847107ca 0x2c7c1d5839d0fde 0xc4028c690aba 0x17fc5944191812a)) (q (w 0x9820ffc58d0872 0x11c438787ef034e 0x233c0358809014e 0x1e9c138843d085e) (w 0x7fc1dd87e303e6 0x6440f8855f1812 0x25413781df01b6 0x197c00d803301ae))) (q (q (w 0x145456c87ee80d7 0x1ac21b83e511e6 0x7fc1dd87e30926 0x9bc0ef80db0322) (w 0x157c06b80951812 0x7c4019865f0036 0x1ae089832e8067 0x17344b486630c29)) (q (w 0x1d3c4eb40a787d6 0x1a8434f83a90d72 0x35e1f585d30452 0x2b8428e886f0fdd) (w 0x1440268b0b121e 0x29c24c849101ae 0x174c2e685d90bb6 0x197c00d855d07d6)))) (q (q (q (w 0xcc43fe87c5100a 0x1b62053c0330faa 0x17ba06dc08f0116 0x26f20c8c7ff0b52) (w 0x35ec4b488050972 0x197c00d855f0922 0x19c443681910f4e 0xe7400e874d02a6)) (q (w 0x1fbc2168cf112e6 0x112422684431012 0x2b8448b83d3089e 0xfac3bb87fd0f8a) (w 0x6463ea80790332 0x7c60c485571a69 0x1ffc3468ce91c01 0x2b8421e81f083ff))) (q (q (w 0x6a0f8c7d500f2 0xec46fa821b95c6 0x1f144b484d30fc6 0x7407a87770ffa) (w 0x8c63ea83eb085a 0x8c41ff852710d9 0x54c338867f0d8a 0x10b40c183cb003a)) (q (w 0x1ff43e28ae1030a 0x2e43ea83eb0eee 0x64438780db03e2 0xc645dc401d80f2) (w 0x1cbc15682f7063a 0x1ffc08380fd0f4e 0x6340a140db81ea 0x167407086bf0e9a))))) (q (q (q (q (w 0x122c259880901ba 0x166430d86170c12 0x10c42c2857f05ca 0x1ff43e28079073a) (w 0x25404b86d90eee 0x50e07d872f01ea 0x2024491849f116d 0x97c3ff81430bae)) (q (w 0x1e9c07d872f069a 0xff42ea83e51482 0x6c2ae85d30b9e 0x36c3f18a87100a) (w 0x8ac04a80970db2 0x89432f855f04c6 0xcc1a4801d0066 0x24c3878989003a))) (q (q (w 0x29ba00ec079003a 0xdac073816d082e 0x343c06dc1d702ae 0xf8c1bf41438312) (w 0x145a0c6c7b7106a 0x17aa0c8c33b0c22 0x23920f8c97119fa 0x1a0c0364231831e)) (q (w 0x90c024809f01be 0x58c3378a2f091a 0x14ac4bb837f02ca 0x4044da8a7506d2) (w 0x1c22024c1490302 0x654378406d8332 0x18b430a409f8332 0x177433440df8926)))) (q (q (q (w 0xfb428d41638a52 0x53c1cf416582a6 0xb964e7842884c3 0x6a15bc60b056d) (w 0x18ec00d42a98552 0xc66314801a85ef 0x190218ec60b0c7d 0x182c2af439f8c16)) (q (w 0xfb6312801a8763 0x6a1fec6270035 0x182c15a43ff8c3a 0x105e30584a8856b) (w 0x6a217c49d0035 0x182c25244338942 0x112630584aa8887 0x1982226c4a30035))) (q (q (w 0x18e400d44558c16 0xac6158801a891b 0x27da24ec60b11d1 0x1de400d44a18c16) (w 0x12963058a328947 0x28e2254c60b1451 0x182c23b44ab8c16 0x12ce4c8801a88ef)) (q (w 0x2372269c60b1281 0x182c4ba44e78c16 0x91e30582468abf 0x22722c2c60b1585) (w 0x182c5bd46098c16 0x18763058b888c23 0x2eda311c60b16f9 0x182c4ae46258c16))))))))) (q (q (q (q (q (q (q (q (w 0x18a63058cd48c4f 0x337a319c60b19ad 0x182c62a46398c16 0x18fe40f801a8c77) (w 0x6a320c60b16d5 0x182c0a5464b907a 0x197e30586b08297 0x34f2330c60b13a1)) (q (w 0x182c6b046658c16 0x1a0e3058b108cdb 0x2932079c60b01e5 0x182c5c346898c16) (w 0x1206240801a8d1b 0x36ca34fc60b1831 0x182c59646a58c16 0x1af6509801a8d63))) (q (q (w 0x6a360c60b1bd9 0x182c3ec46cd9372 0x11f623e801a8db3 0xc9a37cc60b1681) (w 0x169c00d43278c16 0x16ee2dd801a8b4f 0x6a305c60b1a7d 0xa8c00d40238046)) (q (w 0x7c60f8801a8547 0xdfa00dccab0035 0x19e41aa83370476 0xcde182830305c6) (w 0x181a386c8350f6d 0xc8432b8c1b0226 0x1c4613d83808c0f 0x2c2a38acb65082d)))) (q (q (q (w 0x2d5c326471d8a56 0x1cb624f849c8e4b 0x1cee141827f0015 0x1e5a02dc06500b5) (w 0x15742e7474b8446 0x88a3b9c7cf0e9f 0x8943b982250baa 0x1a0c49c47798baa)) (q (w 0x1e2e3168a048f0b 0x33ac2fe8d571701 0x7cc42b865f04da 0x93411980610762) (w 0x1e3e073817480c3 0x1e96550825d1789 0x14863dd85210f4d 0x163a3dcca050b29))) (q (q (w 0x1ee432647818f02 0x1e042cc85210c5a 0x17542f280610f4a 0x8cc3bc83b1044a) (w 0x88c3d54061849a 0x1866d280608a43 0x19a40938daf0cc9 0x10442ea85511126)) (q (w 0x2be40e0878f0f4a 0x1e042d98ceb0bfa 0x17943bc83b1046a 0xd142f3889b0832) (w 0x9340308237069a 0x14ac111873c80c3 0xb4c02d8dd50cde 0x2c1467582d10bce))))) (q (q (q (q (w 0x67c12682370466 0x16e2ea822500c2 0x33ac5a882a91601 0x8dc2ba882d0046) (w 0x9342f2819f0466 0x1de61388cfe8b67 0xa3c07a8ad30631 0x18ac3a582e705d6)) (q (w 0x2d2c2c480090c9a 0x16642fe8b3903be 0x179411982250baa 0x226c1ca819f046e) (w 0x18402d85b3049a 0x1486425852080b7 0x175402d8ac704e2 0x9342f2819f044a))) (q (q (w 0x1de4290405b80c2 0x8cc11285d500b6 0x1840cf824d0bca 0x1754184874a80b7) (w 0x16c18085b3044a 0x88c3ea405b80c2 0x16e11285d500b6 0x195413883010a41)) (q (w 0x316c67582f7178a 0x16c44d84110466 0x1840cf824d0bca 0x14822c4c5d5044a) (w 0x2d3413885fd1456 0x8942ea858903f6 0x12cc17b82370006 0x67c1198c5b19d6)))) (q (q (q (w 0x179402d889b0822 0x1d1a02dc061049a 0x138a030c9cb14ea 0x1840ba80cf0192) (w 0xe3c2f383c7142a 0xe54491839d0832 0x70404980790aea 0xd140cf834d1262)) (q (w 0x97c5638599046e 0x205411a840b086e 0x93402d889b08ce 0x3d44328de880c3) (w 0x50c53a81850e7e 0x210466e8ceb0f1e 0xd141a483b100c2 0x97c0e0834d033e))) (q (q (w 0x8dc11a80790126 0x106440a84371262 0x179c44d84670816 0x9342f2805b049a) (w 0x7062cd8b4880c3 0x8ce2fb8a0d0be9 0x311211ac64109c5 0x694223423788ae)) (q (w 0x21c0c341a59792 0xbde11285d2849b 0x60c205c04f1b05 0xf2c212867102a6) (w 0x404082854d0a92 0x63c39b4411923e 0x1e7c6748d368833 0x93c1b744198832)))))) (q (q (q (q (q (w 0x106620c8de686df 0x111e20c81950e31 0x10140a9893f0025 0x1e7409180fd09f2) (w 0x1e9c22387950ea6 0x13e63cf89a28027 0x4e01a80130e31 0x1e8a290cbcf12f5)) (q (w 0x1bec22388c50e22 0x14d423587868b13 0x4c49f85891486 0x1282009c4f90f3e) (w 0x10ac01a8589873a 0x262c2c38621089e 0x154c37d85331546 0x16ce3d1879f09f2))) (q (q (w 0x1e822f2caa30aa5 0x175c0b445b38b66 0xc341bf836715de 0x9ec1d083810622) (w 0x6ac0d687190df6 0x1e8c223879d0b66 0xc0446f85f882d3 0x72a188cd230702)) (q (w 0x2f3c2d9c551087a 0x23143cb8587030a 0x2f422f3c6fb088e 0x187a2fbc41d0106) (w 0x17dc3cb88d10a42 0x1e1c1f94521888e 0xf9428a8493006a 0x1e5c2ed80d687e7)))) (q (q (q (w 0x2bbc46884010b9a 0x54c2498491006a 0x240c1e985190a2a 0x1e8422387950f3a) (w 0x17de1f5879681af 0x117c01a84ed13dd 0xfe42fb841d11a2 0x1e741f9852101ae)) (q (w 0x1bec2f4853f0f2a 0x14d42a783c90e32 0x6ac2f3851d1486 0x2cec0b484f90f3e) (w 0x16ca06bc79f02d2 0x245c2d48bcf0c16 0x111c3cf84f90df6 0x2b820b4c79701ae))) (q (q (w 0x1bec22787970b0e 0x5a43d184f90f2e 0x9ec223831082d3 0x1bec21e85530356) (w 0x290c23887a308e6 0xc463cf816908d6 0x29140d580210025 0xc4406b879f0aae)) (q (w 0x55413b401382d2 0x1e4c22384f90df6 0x226a06bc013033e 0x2f641d38b4b14b2) (w 0x5a6049826d08ea 0x1e12188ca030941 0x280c2d843a788ee 0xfce1168c088793))))) (q (q (q (q (w 0x7460e8822b0055 0xfe61748bfb05cd 0x3a22fc19d0fd1 0x18520cdc7650336) (w 0xeba247c48f0972 0x24843cd43af8926 0x148625e844289f3 0x14d621e890116cd)) (q (w 0x21644aa82d50bd5 0x1fba142c2850502 0xe5418e454f8a46 0x16ce6f789dc8b63) (w 0x1d122f3c52b1afd 0x17de0c481ab11f2 0x67a2fec5d70e9d 0x2f5c5f387ff1382))) (q (q (w 0x7540ed81d90ec2 0x1d844e08bd68c17 0x18860ea81db03b2 0x1d1428e81ab02b9) (w 0x33c4bb851701b2 0xc64393848b094e 0xcec310828f1b3e 0x182c3d9835902aa)) (q (w 0xe642bb85710ec2 0x7540ec8be70ffe 0x8243b4415d83b6 0x21344c28aaf0afe) (w 0x149c1f280990f9a 0x89c2e585c90a52 0x113428b851b1b6e 0xcf414783190916)))) (q (q (q (w 0x1d9c2bb85710676 0x24da104c1550f7e 0x1f346978bd50906 0x7640ed81d51a06) (w 0x2fc403582fe889b 0x11343fb81c103be 0x1ffc104833b051e 0x76c0ea835917ae)) (q (w 0x2f9c3d9815503b2 0x16244a4406b82ba 0x2f9c3ff83990aba 0x2f5c035819f02ba) (w 0x8260ed81d503b2 0x37dc226c4830aad 0x1c9a157c189055e 0xe041808315004a))) (q (q (w 0x8243fb8d1d055e 0x2f9c3ff815d00d6 0x962b985711b1e 0x2f6c18086591495) (w 0x76c0ea85730aee 0x23043b0879f03b2 0x940ec81db03aa 0x15c42b9858f03be)) (q (w 0x6bc60f8b0a80d7 0x10f41758d1502fe 0x76c0ec8db113ae 0x2f9c525879f03aa) (w 0x76c0ea806b0f9a 0x942c781df03b2 0x15c450085710ae6 0x26ec175406b8ae6))))))) (q (q (q (q (q (q (w 0x76c0ea8be71496 0x292a0aec79f03b2 0x7540ed8301111e 0x34ac3e6420983b2) (w 0x1ae3f98a8d00d6 0x1e7c68e82af17d5 0x1aa157cbe70ffe 0xe7415787f710fa)) (q (w 0x8245ed87db02ba 0x943cf8be70ffe 0x15f4308864c80d7 0x136c1ce859317ae) (w 0x7542b881db0926 0x77c3ff857303b2 0x1dfc4a8872682bb 0x3543d984d7019e))) (q (q (w 0xc640cf848b094e 0xe642bb857102ba 0x7643b081070ffe 0xba414781d503b6) (w 0x7641048761020e 0x2f9c0ed81d50652 0x57603580250f3e 0x9c022847306c1)) (q (w 0x17dc09e85570aa6 0xe4c07a8d1509ca 0x8245f3815d0652 0x9e01281db03aa) (w 0x5764258c67030d 0x9c0cf87b302aa 0x9e012806b0412 0x188c5cb858f0fe5)))) (q (q (q (w 0x8242b98571004e 0x77c0ec81db03aa 0x1fdc5f387ff00d6 0x1c1a012c025055e) (w 0x10f4143896b034e 0x15d42b9860116b2 0x9e04c80250fce 0x1be2035c02518e1)) (q (w 0x8dc2a541a7822e 0xb0c48a8bf48413 0x1efc3b385670bae 0x1fdc13c80250fce) (w 0x251c3f342af804e 0xd6401387f7004a 0x9e45d143298f66 0x2d1c6688b0314a2))) (q (q (w 0x1f9c3df87670ace 0xe4e01387f7004a 0xe042fa820d1331 0x159c1578bf506fe) (w 0x175c48a87bf0ece 0x943f380270fee 0x12dc2288dd6841b 0x15242a58a2f06ce)) (q (w 0x245410688c9136e 0x175c1c987cd151a 0x132c3df87670ace 0x1fdc01287e700d6) (w 0x27c2157c643004e 0x1f34546819f041a 0x1fdc15787ff0726 0x9e0358329004e))))) (q (q (q (q (w 0x1f9a035c45d1b39 0x341a106c0250a46 0x7640ea81db17ce 0x1f9c2a48027004a) (w 0x94638820d004a 0x1e407a8d68804b 0x7560ce8764804f 0x67a0ecc83f011a)) (q (w 0x2e7408d41db8892 0x11a421a411b81aa 0x24421d420d811a 0x5bc68742af81aa) (w 0x27c0c243298312 0xabc08980f500f2 0x13040af42af8876 0x14745f78175036a))) (q (q (w 0x122c28d85151796 0xe4e1a8834f004a 0x1741c9809f06fd 0x9c413782f50872) (w 0x2a0c034806704d6 0x44c04c80d50f22 0x27c4bd82af07ca 0x22ba135c11301ea)) (q (w 0x35404880d50f22 0x155c5df409184d6 0x2341798d8a8727 0x244034809104d6) (w 0x166c3524091855e 0xeac3f787eb0fd2 0x36240ef895b0cb2 0x10bc25f87911b16)))) (q (q (q (w 0x11cc234847508de 0x9ac04680910872 0x94157806700d2 0x3543c880911916) (w 0x2a0a08dc11b0123 0x46c087809912f6 0x27a08dc0d501ea 0x945df86851346)) (q (w 0x1d94673800e84d7 0x664135810f0dae 0x46e06a811b033a 0x20fc0378e0d02dd) (w 0xca2157c2310312 0x5ba02bc05f00ae 0xaba02fc05d00ce 0x129c26081890aa6))) (q (q (w 0x208c3d742af95a2 0x154c0d58d4c8653 0xbcc32c83ab0652 0x21cc1378c6d14f2) (w 0xabc00180f50dd6 0x12fc1c88ad11ac6 0x35404881db094e 0x46c033806300d2)) (q (w 0x2460d5805e80c7 0x46c70780630131 0x46e012820c80c7 0x2e02106c9d30309) (w 0x136c4ce42af8cbe 0xe7424580f503b6 0x18e03184dd01aa 0x10ea0d4c1a91aa1)))))) (q (q (q (q (q (w 0xa4018800307ea 0x129c1ca80630242 0x2a14137412181aa 0xca6411879283b7) (w 0x4b404a8a851811 0x30ea1ccc3b103ee 0xca619488230b2a 0x25421aca8514c9)) (q (w 0xe6643d839903fa 0x195a0fbc1f703f9 0x35c4319800b17ca 0xbc0fb8c6903d6) (w 0x347c6a641f7804a 0x10ec03381a903ee 0x26341cc8895011a 0x3d443d802f0232))) (q (q (w 0xec406a86b100c6 0x128425e84c1072a 0x347a017c12109ba 0x76a02fc18900be) (w 0xbc26e8099012a 0xa6430d41db8242 0x1d5435987590aba 0x122c0ed83f5126a)) (q (w 0x1374250839501aa 0xec4090802f150e 0x3d410641db80c6 0x1374250839507ea) (w 0x4445df41f78242 0x48406a81f703aa 0xbc54381db1c26 0xbe09080630762)))) (q (q (q (w 0x76e07a8c030309 0x61403c84350131 0xfb446041f78006 0x15e404a840707ba) (w 0x76c04c842f03ee 0x48426e802f01ea 0x11a441f41db80c6 0x76c090802f085e)) (q (w 0x26041cd41f7804a 0x23408d83f100ba 0xbc21781f7107e 0xc08c812109ba) (w 0x18c0ed818901aa 0x444504402f804a 0x30dc0c2405d8336 0x137406a80f500ba))) (q (q (w 0xcb202ec121005e 0xbc02e80990126 0x3a017c12109ba 0x1e401480931312) (w 0x137419680d501ea 0x10ea014c0990242 0x15e02b8d0f0122 0x195c3198c690651)) (q (w 0xec402b8553025e 0xacc21784c1097e 0x11ac239815f08e2 0x254531843900d2) (w 0xa400181190132 0x18c09084dd005e 0xa601280d501ea 0xc62017c2991151))))) (q (q (q (q (w 0x105c1b040578ac2 0x18e01289a280bb 0x24644585e116a1 0x233206ac0250735) (w 0x940af4119804a 0x486012882e8237 0x320afc02511cd 0x94005400d804a)) (q (w 0x1e01280068017 0x12920cdc0251225 0x9452241db804a 0x7e601281f883ef) (w 0x286a0fec02508f1 0x94459420d804a 0xace01282b28633 0x2aea194c02515b9))) (q (q (w 0x945c14399804a 0xf760128b5e8737 0x2a9a1f6c0251735 0x946744407804a) (w 0x11760128c86886b 0x192a235c0251771 0x94521446f804a 0x12960128d8488f3)) (q (w 0x96a253c02516d9 0x942d4425b804a 0x135e0128cc68983 0x2ba2234c02508d1) (w 0x945c244dd804a 0x159e0128b8e8ac3 0x2dc22b8c0251841 0x942f54573804a)))) (q (q (q (w 0x15de0128a268aeb 0x11f22bec0251bf1 0x94151447d804a 0xe5e01283968547) (w 0x7c2011c0250045 0x9411041f1804a 0x1626012873a8443 0xa122c9c0250bc9)) (q (w 0x3a40b64025804a 0x16a64348964850b 0xdf41bf84b917e5 0x10aa25ccc2d1192) (w 0xfb467942e585ca 0x2a3a1f6c1d70636 0x37ea2e4c96f0052 0x28922e5c387070a))) (q (q (w 0x172c3d445e58a46 0x2b140c245cb833e 0x198c50345eb8702 0xe241c286150a2a) (w 0x11aa1c2c5cb070e 0x60a0f6c3ed03da 0x15421c3c08502a6 0x367c3e3438983fa)) (q (w 0x9ec36343ed8e3e 0x4ce09987b68b97 0x22ba2fac24f0519 0x18c04f45f780f2) (w 0x392305c6850c03 0xddc10440e5893e 0x37443db4209870a 0x276a308c7a31012)))))))) (q (q (q (q (q (q (q (w 0x13bc025814f0032 0x247c0c2818109b6 0xd3a310c3850926 0x1854147851305ee) (w 0x194a17bc1410c2e 0x32ec3ef46238b32 0xe4425584a1131a 0x15fc1ce88e1071e)) (q (w 0x157431688090c46 0x12821c7c62b1002 0x238432983d90722 0x16862d08c528c47) (w 0x1ad2320c2810d21 0x145428d804b13da 0x13d427588f5085a 0x1daa275c3850926))) (q (q (w 0x192e0db81bd195a 0x11141c38c430849 0x19561c2854d0a92 0x150421283cd13ad) (w 0xe144c94541870a 0x197e5b48bf08cb3 0xf840ce84350fd5 0x348410e81388d4b)) (q (w 0x1e0a10ec0e10356 0x63402182071492 0x1edc3fa876f0e1a 0xdf235ac3850e92) (w 0x32c46af46c78e1a 0x63414a823b040e 0x60419d833d0d8e 0x1d243db87f50ede)))) (q (q (q (w 0x6361c283e30e1a 0x18a2363c0751039 0x78c33e46299b9a 0x41c4b282ed17c2) (w 0x2acc0c646d7870a 0x654395418d8172 0x10f417246f98d4a 0x6541a8841485cb)) (q (w 0x86e086821a8e0f 0x107c385470d8fbe 0x67c3db8063083f 0x654388c5930fa2) (w 0x164c3e847278e56 0x1c9c35287108e77 0x3f436687de8d4b 0x6240cf88850302))) (q (q (w 0x1c4635281ab0e56 0x1c9e3db835917bd 0x1cac38887a3033e 0x1154352c6a50356) (w 0x1cfe0d585928e23 0x1cea388c78d0e21 0x1cee35283830356 0x87402283df0aad)) (q (w 0x1f7c086821d9a42 0x140d584350e76 0x164c48b87d08e77 0x64c38887a30bde) (w 0x18c39d872b0e16 0x60438382f68327 0x1724400838f0aba 0x1e8c39389170fa2))))) (q (q (q (q (w 0xe3e5d987b685ef 0x1cac0d682f70e15 0x1cec2f781930312 0xbde35287110f46) (w 0x21b429483e91641 0x1dec0a9807f0ce2 0x1fd43b780b913aa 0x247c27b84ed070a)) (q (w 0x64c0c481ad0e16 0x1a9438887a30bde 0xbdc3ef873b0e56 0x64c64781808327) (w 0x49217bc19307c6 0x41c3ef80f50a56 0xbdc0c98c8f0e92 0x1e340c9818c824b))) (q (q (w 0x1e8a0c6c1250f46 0xbde2a981891286 0x26417b8c350265 0x1d243868c8d0a56) (w 0xbde0c68193191e 0x2024024838b11ed 0x1c343a487f50ede 0xe140c9818d0462)) (q (w 0xc04555853c8717 0x3234024837d07ee 0x1c34118838b0e92 0x1260c9818d05ee) (w 0x1cac05c819f0d69 0x634647804919ea 0x6744a140498326 0x1ec231418d8f46)))) (q (q (q (w 0x1ae462186c9070e 0x64e1c2851f084a 0x217bc3850dd9 0xe1433e4001870a) (w 0x13b61c2867e8717 0xe3227bc385132d 0xe14436438d870a 0x19f61c286be8a7b)) (q (w 0x19d2338c3850ce1 0xe144fa4675870a 0x1a961c289ae8cff 0x1a8235ac3851479) (w 0xe144c246a1870a 0x1afe1c289aa8d73 0x310a297c3850a5d 0xe1406146c9870a))) (q (q (w 0x13f61c284fc8187 0x1e0a376c3851019 0xe142d54707870a 0x1c2e1c28ad68b57) (w 0x142a230c38508c1 0xe143cc450b870a 0x1c461c287bc8e1b 0x8da393c3851549)) (q (w 0xe146ef4237870a 0x2ee1c280ba8e57 0x2e82324c3850c91 0xe14199473b870a) (w 0x183e1c2860e8667 0x326222cc38508b1 0xe142124745870a 0xe161c28410884b)))))) (q (q (q (q (q (w 0x1ae2208cac10131 0x6743f5474b86ce 0x1d9e04a86ca8ec3 0x2b4206dc00901b5) (w 0x8842a9405d80ba 0x11f6238847c8443 0x343a0a1c0090285 0xa323b4c83f1bee)) (q (w 0x51c19e466d8cda 0x1e066ab846a8ef3 0x343a3c1c8870131 0x2d2c5634787983a) (w 0x41c26d47959672 0x92e12580988f33 0x2dcc2e6823f0d41 0x7cc599423f87d6))) (q (q (w 0x1ea64f6870c8f3f 0x2640f9809314d5 0xd9c18986788f67 0x1ee64ff837f0702) (w 0x1bc23dec08f14d5 0x1be41f140fd81fa 0x3d4547899c87c7 0xe3e442838f1286)) (q (w 0x9161af82450cdd 0x35fa1afc3210271 0x175c111466f8a3a 0x13bc27488f48de3) (w 0x1db424982610dde 0x77c58f46f9874a 0x1f061d2842c8f7f 0x25523e1cd870f45)))) (q (q (q (w 0x2a0216ac85905aa 0x140c32647c594c2 0x208c04383328f9b 0x1832199c387030a) (w 0x262306c183010e 0x21c404c4025804a 0x21c1d4842c8fa7 0x60c0c9860c8753)) (q (w 0x19c421241938302 0x109c2148019079a 0x10a61c3814f0a22 0x21c084c6750211) (w 0x1f661c3883b1046 0x14f23edc523024d 0xe1c364865509f6 0x111422581928cab))) (q (q (w 0x9fc41f4193887e 0x44401b8dce8fbf 0x1c8e0a287228fc3 0x190c45a852b09fd) (w 0x1b0e33a86c28fc7 0x26227fc4ff0e91 0x99404c47498116 0x1fb61cc80988fcf)) (q (w 0x26201dc1110075 0x99c04c47df8fbe 0x2d420980ac8fe7 0x1c1dc8898816b) (w 0xee603a807301aa 0x62401b8cc9015d 0x1fde2ab883e8827 0x6241c981890826))))) (q (q (q (q (w 0xe4e0c483928827 0x156423c816b0075 0x4dc07583b88077 0x20fc01b87e1027a) (w 0x104c1c981110076 0x155c68f403b8312 0x1eba01dc1890076 0x11e42a9416b833a)) (q (w 0xf7c0c4883f1a1e 0x18c34243938076 0xe4c01b83b9977e 0x9bc10b84d6806f) (w 0xf7e04c839384da 0x154c23c805d09c1 0xec00280eb0236 0x6243058111026e))) (q (q (w 0xe42a9403b806e 0x4446e781370076 0xdc00281890c16 0x85c3ef80068073) (w 0x35405a87e1027a 0x4dc0758cc91072 0x347c5df80370222 0x1e01c8189107e)) (q (w 0x22e201bc2830131 0x9c421585f9073a 0xe605780b700f2 0xdba01dc5890131) (w 0x1bc0d4817301d2 0xd8423b8478816b 0x8c2088c5930aa6 0x494365417380c6)))) (q (q (q (w 0xa0e4768486824b 0x2eca209c84f0312 0x154a1bac8bd06ea 0x104c07a837506c2) (w 0x6240cc86fd02aa 0x5cc04f8d0f0982 0x44c42782828827 0x343c2608413088e)) (q (w 0x5ce0c48173013e 0x5cc5e9843d13ad 0x10bc26f4283873a 0x12f462783748827) (w 0x62427284df01ea 0x1f9a215c0eb0826 0x584032837b04e2 0x121e02c816f06a2))) (q (q (w 0x4ac01d87490159 0x2efc0c4848701d2 0x77c41f8d1f00de 0x3d469a830905d6) (w 0x2f945a24487888e 0x14c2270c5890152 0x2b4095816f0282 0x2efc0c4808b09c2)) (q (w 0x20fc68f806f17a6 0x2efc4f384870132 0x122c272800703aa 0xa0c0b984df00ba) (w 0x1c0ea806f0856 0x111c0b5883f1a3e 0x5cc5df828313ce 0x17408684e480bb))))))) (q (q (q (w 0x1760b98bbf0506 0x15a056c62b11c1 0x5ce2178057891a 0x22f420c811306bd) (w 0xd64614828f02e6 0x55468f80eb0312 0x21f20b9cbbf0b92 0x1b540ef8509079a)) (q (w 0xafc112875104ca 0xde419d833d0ca2 0x108c049827106ee 0x34d440d80990bf2) (w 0x1f943f5815502e6 0x172422f819d0ec6 0x48c23a8469095a 0x132c5df883f02d6))) (w 0xb9c05d087a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,14429511713),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1013409982253522998),(13,136901345615986),(14,1116995523670302840),(15,2109625644654627951987072470450248),(16,1121523315909451977),(17,8892371076209278574706),(18,136905372786865),(19,10403111055),(20,14161666199),(21,8486322025807343861928),(23,544998782333837367),(25,9150517408498885935224),(26,14362787926),(27,11879653521),(28,4219238897817723141996802680160335),(29,98967925956747),(32,8892249488366194991249),(33,3959881757),(36,131956496031856),(43,9187514493733734596722),(44,66497856892333821558685842),(45,15906488491),(46,968388832675708961),(47,8265132248550264102945),(48,1941675),(49,15100780689),(53,62129655521297),(54,126453501706273),(56,936862535705043083),(62,11879637135),(64,72845455409661261185933454),(68,9150666050926625734753),(72,9150670554527729844392),(76,174),(79,10201727009),(80,136904768463029),(81,6789090952341408063631),(82,71334740848004539675189385),(83,9150620991290315456632),(86,1121528264047263861),(88,8892371099300633370793),(90,4462590679998852837931399955751051),(93,297139765272509936609960263714),(97,34456525915544701768908806),(98,1035928528602734689),(101,4787193422950786419182440184782988),(106,14228750536),(107,123707273224246),(109,6899897523071393882256),(111,66528171802711),(114,64987621918987124745617555),(119,465519862336850895076083253388),(120,1121523862779265176),(121,35561149203794690852094254554677403763),(126,684626314036174864),(132,212942008510136900825406062598),(133,75264524642109966758838415),(136,1013428127685410973),(140,8302003220902328230038),(141,123709286916303),(142,117659959230615),(143,576949579437753854169768378502),(144,9150666051479267770566),(146,8855450541172038959159),(147,66528171884636),(148,8486515702034012422344),(150,72846304045475188767637681),(153,1080964527627829306),(161,842272645986779169),(162,123709487775768),(165,69521167655616869062197363),(173,10470252679),(174,265743166957895702),(175,132506252378321),(176,102264984453263),(177,7785553997),(178,5503574027),(179,6510206993),(180,72845418403579824480551057),(181,123157785034785),(184,66528171925564),(185,1008924528058253345),(197,47832715468825),(198,8855256872091927633946),(200,517964538709499930),(201,2332724721747239028818221570719770),(203,6510272537),(205,1121528812595175628),(207,1532018),(208,134704335314994),(209,8855364950235372019744),(210,8264952087524081336353),(211,7932937721842857205875),(212,66496713050082214595928203),(223,91819019944070),(224,544998784414572582),(225,98416089710726),(226,124804368777350),(227,13282196227155414196269),(228,14905419600110310195234),(229,968317905651630097),(230,95117554827398),(231,99515601338502),(232,8486344547104082747565),(234,1008886590141939745),(236,8265073670418691309601),(237,1121528813870358643),(238,194621209362531),(242,1324114368224616454),(243,8892172917275381571719),(244,1040455770481967273),(246,9187320822454533054599),(247,1040455771018895529),(248,9187564043225106022514),(251,123709018407069),(252,98968060395688),(253,1035927981128999046),(254,123709286916241),(255,1117016412377776161),(258,891353100192596835057327996998),(260,2292159902540341538861246558117922),(261,15100256289),(262,132506252443860),(263,1121528813870080169),(264,101716571005067),(269,118207768846450),(270,4564074523401344310263866176176262),(271,9150666051479267647654),(272,132506251952285),(273,7248404522),(276,1342104577746755594),(280,1277985),(281,2434168959531839468935591106019362),(282,7932937721842253348979),(283,279804675603033005058632851490),(287,3615917654704679632902),(290,50581494669338),(291,134705007009907),(292,7453281838030795161739),(293,12684992654),(294,43432454307847),(298,1116994972370288697),(300,8744693534779314937998),(301,6973711529761297465501),(304,5839118355),(308,792729752825872427),(309,1245217),(313,1085495067438080145),(315,819687569922146321),(318,8523238035801190350995),(322,56826191963904516446953612),(324,8892168412026620747834),(335,11289668611578937106450),(336,66523205206033),(337,8892366595152122929266),(339,968375087236817043),(340,100617462112370),(343,614090803558139171936910303347),(344,100617327632498),(345,121510196502728),(346,819754100241612915),(347,837768498751094899),(353,123616834470143394928934944),(354,393245),(357,103916131229862),(362,136905372786869),(370,517489162776891135264353828878),(376,1121499123834839191),(379,14942407690241203429452),(389,544992183451983894),(392,8892393611251792027763),(395,118479157797546218477649944),(396,132505379938511),(398,136355885252723),(403,950359589014364275),(404,1085495068646342832),(405,136351858475160),(406,113812742193290),(409,195610848624345966868554760210),(410,4243192534801622458395),(411,7869822532058464216403369890365463),(412,74962293214230107460862152),(417,1085497266461335697),(429,517946396297633818),(430,1116994970223255607),(432,121510464962674),(433,9187564037728017957065),(439,103916332548273),(442,4243016879569996300310),(449,7718232143),(450,284756435760192543856548659232),(451,5301862411),(452,123709823811729),(453,1823976541990764550),(454,1805998431794724936),(455,4868350295743324619262357005590560),(457,833264898855452814),(459,9150670556178675261608),(460,810744701695393960),(461,842273747646120104),(463,134704402956403),(464,7583784977),(467,8486470664388538384499),(468,56630151036935),(469,9150620989089882620001),(470,12027664488512367419398),(471,98531697509144777277947976),(472,1859699),(476,10201735201),(479,1040455772629491847),(480,1040455773166362759),(484,1085497268072366281),(487,62129655324743),(489,4966318099),(494,74962293209700666021634215),(495,101716906524814),(496,131951059927073),(497,16107044897),(502,963883580156133402),(505,932341891634405515),(508,10847144913293225115688),(510,15235178610),(511,16443531378),(512,6577332301),(514,47830903504921),(515,71333560143779537324466315),(517,517961787648368651),(519,63229502742607),(520,102815814008966),(521,118211795796082),(522,32989040082969),(523,116562393710707),(527,8855085735304879366176),(530,1747451637511462984),(532,2028481148843597592984707351707675),(537,117112149532786),(538,123705595469969),(545,117661972979827),(547,12214255649),(548,117661905338483),(550,132506251952273),(554,1523827),(556,299611716231585561064742584337),(557,6862891423489994489914),(558,810742502202245275),(559,126458870415393),(560,247617025176164644919093821456),(562,463914747386011655),(564,116562259992721),(565,98967590625448),(566,1121528814205788361),(567,8302003222002040750194),(571,118211527385203),(572,123709890822301),(574,8892366595151787335794),(575,123708548259985),(576,9187564043222958350450),(578,824254950284402785),(580,72543814313632103021019278),(582,136905641074802),(583,517967839459205205),(589,12470512451469814947858),(590,136904768651379),(592,118211728687219),(593,1121528813870293106),(594,1121498023584948377),(595,810744151738220686),(596,127008023060595),(597,136903225057395),(601,136901480063090),(604,36271980955049418520018976),(605,66528171720760),(608,132506251927705),(610,2312442301262406305528384630046738),(614,136905372598441),(615,932347389729431687),(617,118211393167475),(618,63227824889926),(619,98967926169768),(622,6863013053119621095596),(627,9187559539075991535731),(629,20106906160966182186420607880813232134),(630,1841990940500246534),(633,2332724718724998253256490438705158),(635,15089828484155839725578),(636,1008906377995141152),(638,15052993577442018426905),(639,1117024659453141020),(641,277330306866150144393750085666),(642,136895372156960),(645,297135835857889432578000748568),(647,1080962878159519856),(656,121510397894771),(663,1824012831176761416),(664,5503574042),(666,75264155675692297979297873),(667,554661217604986372478236524689),(668,15034196124),(669,94012271190042),(670,1747451636638908488),(672,14315123814493904904271),(673,7718191139),(675,66526963753040),(679,136354475212893),(682,1080984870673580113),(687,136904768725107),(688,98967590600871),(689,8375646064413279936594),(690,118207970197537),(691,72844680538322124993282214),(696,123705796829329),(697,1085466478256726191),(698,9187564043223227007144),(699,123709823811791),(702,74962293209700666021634190),(704,56631425966121),(705,75264524642109967967109296),(706,121510196109427),(707,927841588460568591),(708,810745251450986635),(712,63227757715482),(714,1116994974383554617),(720,544999333499256905),(721,544992186337779753),(723,9187564043225575850098),(724,74961665777159945289392178),(725,16616546745664767841152858178443100166),(726,108807751488354105707266086),(728,136355885195379),(729,75264524642109967228846195),(731,1121523314097250473),(733,1035946126091075698),(735,1121530461124231337),(736,1080992019110232232),(737,117659958435863),(738,9150666051479267508390),(739,1117005966950203407),(740,15503909071),(741,7583760401),(753,1080994213435416718),(754,66526963531808),(755,63227757305882),(757,788221198013300758),(759,123705259122711),(761,927844335696650318),(762,1080967826297389200),(763,80273610948623),(766,63229502742570),(768,123705595461665),(769,132506721951920),(771,1121514517198987417),(772,75264487744095128156168307),(774,284756435575684562473986555930),(775,14351832620417891352593),(776,9150666026737302634528),(782,1080930438875078768),(783,1085491219147604110),(784,284757040223097842621223272470),(785,9187577558973267239027),(786,1103500118286458995),(787,75264487744095128089059443),(788,9150666024533783085144),(793,74962256293718162583183475),(795,13724918087124272185396),(796,9150666050922062151730),(797,6863017558368448749683),(799,1121528264047370354),(800,9187564032779745616045),(802,132503433461929),(803,113259898847265),(804,2454458798286810483315961254846498),(805,126449676312611),(807,75264635128894884081246356),(810,20106601917391464455243027384373608471),(812,2028456387322359838346022978994186),(814,1121530463204581529),(815,6863017558367844589683),(816,9187559539076595515507),(818,1117005965138223182),(822,594267440659900176538755268723),(823,121503753101338),(824,1751918947952836614),(825,8486466158039661658246),(826,1769933346462318598),(827,118203674263578),(828,14315123789751604543522),(829,2312442300355490579888528234397714),(830,1837523629186318408),(831,123615616890470482393096210),(832,15089887040847405711394),(833,8486457153039699083379),(834,10470228001),(835,247614305056154502556540813318),(836,1103481976277581939),(837,14499591230488700059682),(838,134704335847539),(839,14794739135668052885538),(840,9187564032779745624237),(841,3187043),(842,824241204979908742),(843,10884029392041627942946),(844,1765467132310904838),(846,30225285546889652440727562),(847,1121512318041210995),(848,2140020494574620327942),(849,3350827),(850,297140067799297413374777327688),(851,277328793864097631546246447120),(852,3186995),(855,3350835),(856,134704335569011),(857,1035908187906162790),(858,222653386547206),(859,3187015),(860,299613227610234533879222730786),(861,3285329),(862,8523364149785433104498),(863,2454458798287142515702087429718050),(864,8855473100950342598706),(865,1472695771055865862),(867,61964384938171274156474513),(868,1751930493898776586),(870,118209782112370),(873,1121528812594897041),(875,2373296965571504171608923126775818),(876,14362239077),(877,9596829722),(880,9150670554527931392200),(882,68010231737543660301041803),(883,8264983604474263158880),(885,64685206127272410331078795),(886,36574175457913735997775906),(887,391858252860178502),(888,7583948842),(891,56630687957071),(892,284757342565278251667870203910),(899,2028389531003455768889838083981330),(901,30226060341671993282936864),(902,15052993577442018517068),(904,15053052125886106181711),(906,72543851162083700652507251),(907,7600878276728274206746),(910,5301837850),(913,118207701319704),(914,8892123371628542197816),(915,23575307942155871548686342),(917,15052993577441951342624),(918,9187523502032567820403),(921,7584153680),(922,1035946125889773774),(925,2028387050589462625693962239942662),(927,123708950945945),(929,647203),(930,30226724577590380878692386),(932,9731956875),(933,299613227610234533879826776098),(935,63229167198250),(936,15089945614031377539106),(938,819735405792378934),(940,837749804301860922),(942,7600900817820719300686),(943,113810863341703),(944,131956428636193),(946,1008886590141939808),(947,72543186917134474973069424),(948,16174415905),(950,517970587902730319),(952,1121496924475826326),(953,8486430078658799058986),(954,3959832605),(956,32989308600349),(957,47832447057934),(958,123616354679162591376637986),(959,47832715681824),(960,9187302802008642486438),(961,113812004274315),(962,8486470664388337008755),(963,1013423726350532641),(964,74962256289213461228847200),(965,66528171884603),(966,131953946189936),(967,66497856869814173953056908),(968,118211393020039),(970,72845123255674645127725195),(972,47834259308599),(975,9187564043223428407471),(978,9187564043226314039467),(980,1010189298781447904046158045254),(982,9150593984536695742522),(985,1085494517682331793),(988,14315218391732326776864),(990,1085463728604979335),(991,91816939282502),(992,463918595677175822),(993,8855274924974552252467),(994,1040432131384664214),(998,20106926473090275236347991073147420706),(1001,127558852591799),(1004,212949565218981809980300263442),(1005,66528171884641),(1007,123157181997089),(1009,702628070041722940),(1011,96768433111182),(1014,98967859069096),(1017,11812552870),(1019,114359947886625),(1031,63228831522866),(1033,6980165667),(1034,114363102224523),(1035,132506722107595),(1036,4464634545524142039101),(1040,72846303964405996891463822),(1041,3959685142),(1042,1085463728873414795),(1043,123157785346075),(1044,544999334170386520),(1045,126456320278555),(1046,1085468127255666827),(1048,118211460325511),(1049,13624746122),(1051,6789226010846232313882),(1053,3959685134),(1055,15033565217),(1057,1013423728900579470),(1058,282280554095039643588122443794),(1059,66524144877606),(1060,544999334170427496),(1061,3959881776),(1064,13892722831),(1065,53330005139470),(1066,1008919572671856666),(1068,136905372786872),(1069,132506252337312),(1070,1040445325121503367),(1073,66528171483165),(1074,1040432131183337622),(1075,9150593984536427307062),(1076,1117015865104793657),(1077,614054529363309102598229131288),(1081,1040432130981970062),(1082,2434171436923296868801944423374882),(1083,3221487645),(1085,118210788909194),(1086,544997684231585830),(1087,1121523315976560841),(1088,13892812833),(1089,123155772080155),(1090,131953878499355),(1092,118211795673235),(1094,1035930179346415643),(1096,463919145969901590),(1097,15033663581),(1099,8121114653),(1101,15906472108),(1103,136901882740917),(1105,828762947891413043),(1107,16442556476),(1108,66528171671602),(1109,102266461053066),(1110,837765749099577482),(1111,80273879416966),(1112,14160724047),(1114,66528171753532),(1117,96218677321870),(1118,517946946456313882),(1119,63228831416362),(1121,1121530454546858054),(1122,132506252443855),(1123,1080957378722119729),(1124,7584055356),(1125,118211393167510),(1127,7583957040),(1129,131953543487632),(1130,9150670557827942711496),(1131,14832722058),(1132,74960263838165128617181336),(1133,4464621025927824343072),(1136,1121530463741853896),(1137,647197),(1141,134697892765746),(1142,15101173920),(1143,8523413676186657964167),(1144,16712106153),(1145,6510231626),(1146,247613398214211335395356065798),(1148,3758358557),(1149,1080987619922919581),(1150,73752592532275843088703636),(1151,7584104522),(1152,1121528813870252208),(1154,8892267458776789155865),(1155,68008940267284168001929271),(1156,132506722214096),(1157,32437740740630),(1158,1040449725517127830),(1159,6510166042),(1160,85767141728284),(1162,508966138433773641),(1164,508966138500882511),(1165,1085494518957400233),(1166,9150670554527931400392),(1168,6510280736),(1170,48384350666807),(1172,113259361976353),(1173,9597050912),(1175,7584096273),(1177,136905573720217),(1180,1035946125889749192),(1181,8486466158589753508040),(1183,136351656902713),(1185,47832447057946),(1187,7584096316),(1188,544997684231815238),(1189,118204009807898),(1190,136904701657257),(1191,11409866801),(1193,8560329705974331457736),(1194,136905574195431),(1196,15101198369),(1199,16442425404),(1200,132506990280785),(1201,10133700622),(1202,47832514355250),(1203,4462635249165255837419295248351370),(1204,6174687311),(1205,6510215200),(1206,1049465170840576134),(1208,1121528813870252205),(1209,43432856993809),(1211,671773),(1212,118211795427475),(1213,9596829718),(1214,32439351377949),(1215,32438814507037),(1219,47832447057949),(1226,136904767873081),(1228,1842027227269890082),(1229,114905475416096),(1230,14362820694),(1231,11878760480),(1232,517971138665177167),(1234,3959816224),(1236,2292159899517694934930445182451727),(1240,7583948817),(1243,7785554012),(1247,1085494515534741673),(1249,792729753094414482),(1250,72846267147482891965497520),(1251,66526963752992),(1254,7674777839162485899286),(1259,5369356358),(1260,12415623200),(1262,75264524642109967228846280),(1263,16711614581),(1266,36574323040877372347080744),(1267,118210789040281),(1268,98531217821736868208263240),(1270,51132592922694),(1272,66528171925596),(1273,66528171925601),(1276,63225945612343),(1277,124806583189619),(1278,128106460143714),(1279,8120606752),(1285,6577430605),(1287,127008761258150),(1288,7583957009),(1291,74962256293718157952106630),(1292,66528037265449),(1294,15100805213),(1295,12415533088),(1296,2028456387322359833842973107478546),(1297,463919145969926223),(1302,72845455256526777952116878),(1303,6174449696),(1304,53331615760401),(1307,3959881760),(1309,63228831457322),(1311,842273746773524627),(1315,6752269527285920612497),(1321,16442597468),(1322,100066027610166),(1323,1085481321395208337),(1325,136903493353653),(1326,1085463728873414798),(1327,1085463729074946190),(1330,8486322025257252274310),(1331,896312544523829383),(1334,1013430876330262673),(1336,8597218666330316988586),(1337,1040428282691272873),(1338,2147721230),(1342,7785111597),(1344,1040432681274695830),(1346,113812742430862),(1347,1040455773166624934),(1349,517946396499173414),(1352,936862535705018507),(1353,29922832695026112912244742),(1355,127008760782983),(1356,66528171851832),(1357,69521130766659260983132294),(1358,113808983597131),(1359,132505044328590),(1360,1121528813870399654),(1364,1121520016569270456),(1366,63779392774194),(1368,927843788289327131),(1370,508960089509019662),(1371,3959832618),(1374,837768498281513018),(1375,56826413423925238221193362),(1379,132506721845420),(1380,136351858450599),(1381,8523413693231168536710),(1382,101716571013289),(1383,127008760971335),(1386,1080977166776803345),(1389,14429872275),(1391,5839167567),(1392,5369356302),(1394,136905372336297),(1395,1121530463137620135),(1398,56826413423925238221193367),(1399,1035927977571672118),(1400,842269348727054478),(1401,851283146326794409),(1402,123708548317340),(1405,127558852501670),(1406,96768768532615),(1407,1040432681274704047),(1409,508960090381475872),(1411,544997684567400496),(1412,7416298266895443984529),(1413,6174662682),(1414,56826413324833400894414988),(1415,134705275207836),(1418,111612913737874),(1419,936862535503962257),(1420,1013423729169260689),(1421,69521389052606440527167622),(1422,53330005327897),(1423,63228831383590),(1424,63228093325386),(1425,9150422813659485626426),(1426,118208708296839),(1427,132502560841870),(1429,9150670554526656102568),(1431,1080981022584717456),(1432,1080949679992471584),(1434,1049465171444646094),(1436,96768768655499),(1438,10134609952),(1439,113812943519882),(1441,8855364996965891448886),(1442,6789217058629136621704),(1444,63228898762790),(1447,130305752514731),(1448,9150670554525783654568),(1449,468430991934480422),(1450,96768767614991),(1453,8523413690482456576143),(1454,8486470661089399062662),(1456,517970587835555862),(1457,69521130766659259036942470),(1459,1080987069696835665),(1466,85772310077578),(1467,968375087236792473),(1468,9150233642134036430864),(1472,74962256293718160435437736),(1478,30225396254380090508771338),(1480,1116992770998689846),(1481,4464630041924178993231),(1482,7583907882),(1483,544999334170386488),(1484,6899906541816393212058),(1486,13893034119),(1490,136903225057464),(1491,8486466157484066848818),(1492,6899906541816393212043),(1494,53331616178208),(1495,1040432681274720431),(1497,517946396499173398),(1498,1121521114201645228),(1501,927840490828922958),(1502,123159127523403),(1503,15033630753),(1505,14430126103),(1507,67706708771828323725033504),(1508,1008905284121591904),(1509,12483526683),(1510,963872585039691799),(1511,117659959230487),(1512,927841584165601294),(1513,123159127375905),(1514,810742502202146832),(1515,1035926881885814886),(1517,47832514355238),(1521,968367938397724810),(1524,126454038577185),(1525,66524144861216),(1526,463918595744325646),(1528,6863017558368784269427),(1532,544988886527975456),(1534,74962256293718159898493070),(1535,1035951067315855456),(1538,66524480462880),(1539,842269899086766219),(1541,8523413693231168536719),(1543,12470512453119216607250),(1546,7584104490),(1547,1085497267669303441),(1553,14362001441),(1554,8265132239754171080737),(1555,4027015218),(1556,483378),(1557,7718002743),(1558,7785553980),(1560,2213875032562933694490),(1561,91812912316438),(1562,6174507067),(1564,792729753094307879),(1565,6457126068525012877334),(1566,62128916791313),(1567,1121520016501768337),(1568,8301863579623441465489),(1571,1121528813467541680),(1573,544988887400439881),(1574,75264524642109967161540760),(1576,1040432130981060640),(1579,123709823328401),(1580,1116992773615460380),(1581,1121528812326477993),(1582,391856601981779985),(1583,6973711533059362496566),(1585,932341891634348167),(1586,11812520078),(1587,3288653839),(1589,30239321489425),(1591,113260167282749),(1593,1121528813870096557),(1596,7718232093),(1598,7785422908),(1599,1121528812259319953),(1600,842269349196734606),(1601,824254950418817166),(1602,136905573703833),(1604,1116992772810154000),(1605,828762946549137542),(1607,131951865233435),(1609,16712007737),(1610,436899747228770336),(1611,53331481591834),(1613,72845418363038630533013646),(1614,102266795638811),(1615,66498483964537087903039633),(1616,508960090381312032),(1617,53332152901664),(1618,837748703112060986),(1619,62871780292669494613074056),(1620,11878727712),(1623,136903493329049),(1625,131955220652110),(1626,72845344589573134576918664),(1627,1117005969499996217),(1628,810742502202245148),(1630,594245071879327059109264850984),(1631,5903665253400881897533),(1632,127008760193063),(1633,118209782366343),(1634,671755),(1636,14429577351),(1637,16174686353),(1638,1080977166441234492),(1639,102265722617994),(1640,508960090113040416),(1644,123708950945937),(1645,544997684231733304),(1646,132506654736553),(1648,62128916922385),(1649,136904768413849),(1654,123708950913169),(1655,102265051127866),(1657,1121499123901980838),(1659,8597025012095827361942),(1661,842273747645841542),(1668,9150666047630171045977),(1669,968376736571383955),(1670,62128917250065),(1671,10470162465),(1672,62126433763345),(1675,7600707138842318561312),(1676,131956428611680),(1677,7584104527),(1679,15033663521),(1680,7932820613957418115208),(1681,1116992773346951200),(1682,963883580424872014),(1683,20106885878558996460207921833785753618),(1684,118207567069258),(1685,5302173710),(1686,1035949424760234190),(1688,9187559539076595622088),(1689,837748700830187535),(1690,136354475212833),(1692,1080987065535692879),(1693,1035949424760176840),(1696,64986515114354248252702858),(1698,11812552846),(1700,16174686381),(1701,569514684466392652439331405958),(1702,102265050628118),(1705,127005942538416),(1706,127005874421792),(1709,8855486620552029077654),(1711,32437740740622),(1713,117657945956491),(1719,12282290311),(1721,7637758287067730985106),(1722,113808984064071),(1724,6899911046515867697290),(1725,1040455772025577647),(1726,932336941617201287),(1727,63228093325338),(1728,16174686377),(1729,63227757674522),(1732,127005875323022),(1733,11409866894),(1734,13892706443),(1735,127558852821175),(1736,9187577553474702426318),(1738,1035927981263011974),(1739,63227757641750),(1740,8560329705974331482318),(1741,66526292402214),(1744,113260167282721),(1745,3210107311030209298446),(1746,12550758539),(1747,7583793181),(1748,4464634545523806445655),(1749,544988887400505376),(1750,13892706439),(1751,136349911810127),(1754,113262180548635),(1755,5503574075),(1756,1121523314164433063),(1757,102265050628110),(1758,12282306727),(1759,113259563843727),(1760,1080987069696442410),(1761,53332488609809),(1762,50582904234017),(1765,8265132240304329556001),(1766,1117024661197946937),(1768,66524413354016),(1769,64987511238522682488291475),(1770,12483526717),(1772,8855364959033210183728),(1773,1035927976699158551),(1774,8855274878243026100282),(1776,75263565195218960382132368),(1777,247614305056168015556996513807),(1778,71334740861516985543000203),(1781,62129655373841),(1783,136905372541043),(1784,1035930176594927674),(1785,544988887064903712),(1790,8855473106447900606538),(1791,126454307012669),(1792,136349643374625),(1793,1859771),(1794,63173310847859545213141137),(1795,121509928083591),(1796,1080966175351767127),(1797,113811937222791),(1798,963884131992952971),(1799,113813011087499),(1801,1035941726299537547),(1802,9150666051479267565703),(1803,102265050824736),(1804,522479686228869176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99604f873f1a1d 0x17602e817308e6 0x232c1d9802909bd 0x5ce0c487f68053) (w 0x262141c05d12b1 0x21a21afc22514ae 0x29721bbc30116ee 0xece04988d5169e)) (q (w 0x9b413788151155 0x77c02e81730126 0xe741d983e310fa 0x5cc04984370872) (w 0xa0c22f8d3500ba 0x34840ea426f8132 0x347c137803f194e 0x5cc00381890506))) (q (q (w 0xa423c426f80ba 0xee21e6c5590767 0x5ce02e817304de 0x9be46a83910621) (w 0x1bc1bb85450071 0x34845a281d5056e 0x1740038189007e 0xe6180883f1a3e)) (q (w 0x279c245802f088d 0x2e5c01c83c51272 0x1c13783e31052 0x1754316826b00ba) (w 0x5cc5e9845f0f16 0xbe141816b1a6a 0x2c1a01cc6810cf9 0x58405a426f86f2)))) (q (q (q (w 0xf141ed80b7015e 0x122c6db42b789ca 0x5cc5e9816b09c6 0x4ac01d80b68623) (w 0xee603780e906ef 0xfc49c848b0a61 0x5bc0a08161015e 0x75403783110772)) (q (w 0x1c0c4883f17a6 0x86c1b0823100ba 0x15640b9826b005e 0x6240b9802f06c2) (w 0x294c1f1402f80ba 0xfc0058c9b11c2 0x6240468ca7007a 0x147441f8d1f177e))) (q (q (w 0x23410d81d4811b 0x2efc00383610036 0x320b9c1890aae 0x25e409c86d30646) (w 0x66a188c10d01c2 0x7540468071195e 0x134c3308c7f0622 0x2efc41f8d1f000e)) (q (w 0x2360b981890aae 0x44c1808bb3088d 0x25b40a5865b01ea 0x34b401f84a11a42) (w 0x1c0b9808d1a76 0x155c5df883f1a3e 0x2cd432d408d8312 0x111c5d983010d3e))))) (q (q (q (q (w 0x1c0a580f50226 0x138c584868282e7 0x5cc08680e112f2 0x5ce5df883f1a3e) (w 0x138c06a80d9193d 0x66e08680e112f2 0x1394358839d1185 0xb641b7431189c6)) (q (w 0x4c4095865700b2 0x329c059855d0622 0x66c0ea81d900de 0x347c003817309a6) (w 0x2345df845f107e 0xbc0c4855702d6 0x29406a412b80ba 0x5dc58a825301d6))) (q (q (w 0xfc1b780b50016 0x1bc65380b3007a 0x2efc0c481d503b2 0x2ca052c83f1a3e) (w 0x1640d4836f02c2 0x6241dc40b580de 0x29403780b5056e 0x4ac00d821b03aa)) (q (w 0x20fc68f8007011a 0x1742ab8bbf02d6 0x138a017c02f0312 0x17245e9810d1162) (w 0x66c28e802f08f2 0x38408681891612 0x23410e883e811b 0x159408680070312)))) (q (q (q (w 0x209404c408d821a 0x111c0458872814b 0xcf414c82250132 0x75441f81550676) (w 0x5ac1ac8007011a 0xa0c01785c906c2 0x138c07584168257 0xdd41a880f502ee)) (q (w 0x111c0aa8189117a 0x2340ea806f02d6 0x4ac41f8d1f000e 0xb4405a41318506) (w 0x105c075813900b2 0x1740c4811309c6 0xa0c0ea883f1a3e 0x4c40958007011a))) (q (q (w 0x4c647e8412816b 0x35420d8ccb0bc5 0xb6416881390262 0xf401f824f0016) (w 0x1640b080af0166 0x1740c4816f00be 0x1c04681d500de 0x4ac141883f1a3e)) (q (w 0x6241bb4059816a 0x2340ea806f00ba 0x164074883f000e 0x4f202fc2831a3e) (w 0x2d601e80b7042e 0xdbc12b8de50165 0xedc06a80b50016 0x1740c4805f09ca)))))) (q (q (q (q (q (w 0x2340ea806f005e 0x3a4095883f000e 0xa0c68f805901d6 0x35412980ca805f) (w 0x2cc01e803f0016 0xbc6e58161015e 0x4ac02c80e901d6 0x347c41f81d500de)) (q (w 0x17400381890506 0x67c017c26b011a 0x3a41b5816c807f 0x44c20b84e280b3) (w 0x8bc0b680eb157e 0xdb458681d502b2 0x1c0c481d700e6 0x20fc68f8bbf005e))) (q (q (w 0x44c523405d807e 0xbc02c8abf00bf 0xa2c65a40738312 0x5c44788d34811b) (w 0xf40468761007e 0x20fc02e800b177e 0xe541cf81891a3e 0x3ac612408d807e)) (q (w 0x347c5df8247073e 0x4fc1088098815f 0x20fc5df803d0312 0xf5c1dc80b4816f) (w 0x23405b80eb01aa 0x174005807306a2 0x56402c883f0012 0x6240178bbf1a3e)))) (q (q (q (w 0x12a42918788816b 0xfc321862d116a 0x34d419285be8197 0x35405a80410196) (w 0x23405780b701d6 0x20fc039835100be 0x1640058009007e 0xbc5df8d1f02b2)) (q (w 0xbc6d2805d0312 0x3401e8136807f 0x55c08680e100b2 0x1c0c4803f03aa) (w 0x20fc68f8bbf005e 0xaac072403f80ba 0x2c2401e80d5001a 0x34840ab810d01c2))) (q (q (w 0xfc037807503aa 0x2efc68f883f00ba 0x1e01780070312 0x1e1a017ce190c99) (w 0xf60c4826b0e7e 0x37146d0403f800e 0x155c2a9843d0a3a 0x44401f80070312)) (q (w 0x1e00381890aae 0x137a01fc1991911 0x6458f40418862 0x14c2e9405d802e) (w 0x41c176405180a2 0x1ce14c82ec80bf 0x23608084d10cfd 0x262057cd490d21))))) (q (q (q (q (w 0x79c04c40b58456 0x32e2db8098816f 0x262075c1f30131 0xe0c3ea410d9c2a) (w 0x4ae1c284d48223 0x262098c0510305 0x7ac04c4139975e 0x58600c8726827b)) (q (w 0xf2c1d786b70849 0x5b62a4854d09aa 0x2620b7ca5f0131 0xe2c34d402b8056) (w 0x9ca0bbc1e502e7 0x41c039419b8b5e 0x1e8462e870880e7 0x7963d6892083b3))) (q (q (w 0x1c34080810509d9 0x5b60b68621192e 0x18820e8c28103a1 0x13ca0f3c76b1bb6) (w 0xe9404384db13da 0x1f543bb87fd1606 0x12c27784f11a12 0x20020f5c1850302)) (q (w 0x2c0a108c7cf19a2 0x112c268808d0f52 0x7ac3ea87770ffa 0x1b02046c4f11a12) (w 0x115c2a641eb8f86 0x86e33886de842f 0x1cda099c41f0265 0x8ae06b821d98f2)))) (q (q (q (w 0x136c0bc866f0ab1 0x262117c4930312 0x11e42ac42479af6 0x95e06b873684a7) (w 0x9ae1ac8863117a 0x32740b6840b1075 0x124c2a1879b0f26 0x250c310882682db)) (q (w 0x1b642a1816d020e 0x1bea0b6c0350926 0x250c38b427399c2 0xa0e1c98a808503) (w 0x1fac145c3590971 0x1e8a15bc7630fca 0x1e743a987930516 0xc9643a80ba8623))) (q (q (w 0xdbe5818dab0fa9 0x11e21bbc69707f1 0x1f1414143858b72 0x108428c428383e6) (w 0x1e414143938a96 0xe7e0c0818301ea 0x148c5e381130469 0x7cc0aa87bb03ca)) (q (w 0x195211ac39f104e 0x1ec43dd879317f2 0xd9c3e643af975a 0x18b44ff838117f2) (w 0x1d5c2ca87bb180a 0xede4138155193a 0xe4e0c185230725 0xee63f78dd10f35))))))) (q (q (q (q (q (q (w 0x15e41db83930f5e 0x36da11ac2350bd2 0x1c611816b0926 0x1eba11ac099046a) (w 0x349c4b443af875e 0x1ec43dd8dab1896 0x53c5d685231242 0xeba1dbc82702aa)) (q (w 0x6041cf83930772 0x26411a8743076e 0x243c2108546846b 0xdec34c82ea875f) (w 0x1d8c434867506b2 0x61c1268085075e 0x9840aa8447020e 0x9360038c231a6a))) (q (q (w 0x7cc13383590a75 0x1da42bc8287049a 0x8d40b5809902aa 0xd9c2838502846b) (w 0xdf41c084bb0c9a 0x18b43ab871b04aa 0x375422d42678f76 0x1eec4ff82670982)) (q (w 0x99e11a85e90af2 0x1e9c1bdc3591179 0x35c26085ee875f 0xe0c18a81088773) (w 0x27e41be81bb053a 0x208c1dc8dd5184e 0xebc41d8087010a 0x3d403c80990506)))) (q (q (q (w 0x99c0aa88231076 0x11343b44267846a 0x8d4133829d8312 0x7cc46c802284cf) (w 0xba404380c28773 0x1e4c2f781850302 0x9541c082710772 0x238c4ff87390982)) (q (w 0x99c04c87bb070e 0x238c12b43b9846a 0x4367849b020e 0x36dc58583d30962) (w 0x21c04c828307d6 0x208c41d80f500f2 0x1d0c1c383b902aa 0x8d414e823504ce))) (q (q (w 0x99e1cf8098846b 0x314404c43b99b6a 0xf5e2e4899c8797 0x1eac3ea8dd10f2d) (w 0x1eec2ca84ba87b7 0x104e14180988817 0x30a1d7c155075d 0xba403d807f057a)) (q (w 0x1fe1be81850302 0xd641e58cb706f9 0x21ca15ec2350f56 0x70a04ac095150a) (w 0x9c44328b390562 0x7cc2f5838101ea 0x7960f287ae8387 0x133c01183010385))))) (q (q (q (q (w 0x106e482871a8833 0x115415e84190131 0x35ec04a81c48833 0xeec35e8099099e) (w 0x107e2e482bc812b 0x11c46a684c10835 0x1eec3c9810703ca 0xaf620c899d057a)) (q (w 0x1e6a211cca30fdd 0x108c6e8842b9946 0x1cdc2958c348847 0x108c3bf835901ae) (w 0x107c15e8419133a 0x2f4c2608da0857b 0x1ecc3b444198c8e 0x107e11a82bd0832))) (q (q (w 0x5a2211c3e5162d 0x5a60498287145a 0x8c423a81890132 0x1da411a8419083e) (w 0x11d40b44235857a 0x264214839e82d3 0x1edc2258cd10a96 0x1ec43ab87ab0f5e)) (q (w 0x107e11a82bd8796 0x1edc217c44b12d5 0x19e2226c7ab0f5e 0xd4c02682790d92) (w 0x1c2c41d882306aa 0x202414c833b067e 0x5543fe87770f4e 0xe4e0aa8392867f)))) (q (q (q (w 0xe4c22dc37b0f2d 0x8d420f844d02aa 0x21413c85aa890f 0xd54081883b17d6) (w 0x1fac14c88bd05d2 0x21a43b187e50fde 0x55424387c90f36 0x107e20f8235089a)) (q (w 0x26430b855b055d 0x99c0a782df0666 0xabc4fd88648667 0x27fc19980f50132) (w 0x1d5c3d587bb0c5a 0x602199c3cb046a 0x1b244f481270a22 0x16942f885ed05ee))) (q (q (w 0x19340e486790d8a 0x18b41b2899902c6 0x9d413c83870816 0x16543db8beb06fa) (w 0x1d5c3d587bb0f26 0xdec3d141638f62 0x8d4199816302aa 0x4c3f1437b8af2)) (q (w 0xcfc1bd8359117a 0x107c199816302aa 0x55422d8579046a 0x8d42bc833302c6) (w 0x58e2e487ac8027 0x7cc57f88d317e1 0x1bf42e580990602 0xec415743338f6e)))))) (q (q (q (q (q (w 0xe3a19fc2350132 0x4c11a87a31b9a 0x236c3d7437b867e 0x5b21c7c7bb0b2a) (w 0x4c20e85790b92 0x58c1c7416d867e 0xe3e1d787ba82c7 0x2f2c28e81ad14d9)) (q (w 0x267424989430a2a 0x1bf458c85c907ca 0x1e4c2ca80990b96 0x4c19f816d06f6) (w 0x4c0aa826a8027 0x4e0b6833f071e 0x123c07a865909b5 0x308c157855b0ac6))) (q (q (w 0x1d8c0b6c099000e 0xdd2135c19d0fca 0xf9c1358447020e 0x35fc130851b02ca) (w 0x2f4c0b588270926 0x1c0ce8c23046a 0xe0c3d5426b8026 0x9840b2816c86f7)) (q (w 0x146c1fd85431252 0x1c6118d7f0926 0x156c06f416582aa 0x7fc0b6c099055e) (w 0xdec11a86d902ca 0x4c0038c2304d6 0xdec0aa837482cb 0x111c0038c23020e)))) (q (q (q (w 0x308a0b2c01302ca 0x5b669a800702da 0x111c43481071765 0x308c11a816b02da) (w 0x5b60098007033a 0x7fe37e8ced0e35 0x9ae223803f1765 0x24c21c83b504a5)) (q (w 0x264135825388e6 0x111c083891103fe 0x6646118189067e 0x4c0038195031e) (w 0x4e0b68165083a 0x596411810707ad 0x8d444282670c21 0x9ae1e587ba82db))) (q (q (w 0x1b7434987510f71 0xfac47f89ff03ba 0x99c3a181550f62 0x5b413583b90af2) (w 0x40c0b942678026 0xf4c26282e907f2 0x30141f5827504f2 0x1eec3c9859517d6)) (q (w 0x5ce3a183870f62 0x13b436e81dd1a35 0x20ec04383eb07a6 0xf6c1c3874302e6) (w 0x4c2bc816d04ce 0x5ce1e587b682db 0x233c07a843d1399 0xdcc5408b8d0bae))))) (q (q (q (q (w 0x54c180830f0626 0x1ec4267839f0386 0x5cc3dd80991aaa 0xf2c11a801302da) (w 0x1e6c43388da84cf 0x2674262896484d7 0x2c641f285c907a6 0x26413a82790dfa)) (q (w 0x58c5f5837d0b96 0x1eec3c985950f6e 0x4c11a87b10eae 0x26720b1c26702da) (w 0x8d43f585c9031a 0x58c0aa826702da 0xabe0b287a6831b 0x40433e877d0e0d))) (q (q (w 0x208c64b851f08ae 0x1e743a98c951be6 0xc24434830f0626 0x1dfc135433f82aa) (w 0xabc2e4899d067e 0x58c133816d031a 0x25e04b8766831b 0x208c1ab81010e0d)) (q (w 0x1e743a980d70e6e 0x554184830f0626 0x35c4be873684d7 0x17244ce826b02ca) (w 0x5b40b1818d055e 0x10d438d416384ce 0x8c40b581658dfa 0x58c0b6c1950332)))) (q (q (q (w 0x19407481a8831b 0x9b445688730b12 0x2646d181f300f2 0x21541f58db70a3a) (w 0x308c5e98bbf107e 0x1c3a074c155000e 0x30b20d4ce01086a 0x346c50c833d13ca)) (q (w 0x99e0aa892906b2 0x1bc6b182cb0509 0x21cc141858900ca 0x1960f9826d115a) (w 0x71407a82b105fd 0x302c045808f030e 0x7cc133806500f2 0x6a400381890af2))) (q (q (w 0x5541f1819d01d2 0x4c1188199031a 0x4e04c823502c6 0x22e5e9824d02d5) (w 0x6540cc81650461 0x58c009808b011f 0x9c4134408b8af2 0x5541ac884b067a)) (q (w 0x2f6c0ef809900f2 0x61c1f1835d0612 0x111c083808b02aa 0x58c00980071846) (w 0x24c0324013846a 0x62441f80658132 0x58c045c231000e 0x19413240e98026)))))))) (q (q (q (q (q (q (q (w 0x8c4003818901d2 0x22b2032c01302c6 0x26403c8727008e 0xa5c5ed81df002e) (w 0x1d8c434818705d2 0x6640ce816b104e 0x1c6118447020e 0x5540ae8bda81d3)) (q (w 0x308c2238107007e 0x6240ff8253000e 0x3a40ca81990462 0x58c009841d00ca) (w 0x9e41bb40138132 0x16aa01fc35506a6 0x9d413c8085010e 0x1afa032c70b030a))) (q (q (w 0xdbc40440e9852a 0x15b448c415d9b56 0xfc60241638ad6 0x19f427d872a807f) (w 0x322a0c3cbad17f2 0x63604c81f30cbe 0x10a0b4c1690131 0x7ce0a383571862)) (q (w 0x26211ac1030309 0x15f404c40238046 0x2fc383424d80f2 0x242c3ce87530576) (w 0x81c0a381f30eea 0x37541be837f18b2 0x99e111877284a7 0x262134c3570ef1)))) (q (q (q (w 0x287c17e426b9872 0xe7443e81df18ce 0xf4c393426d89ca 0xcb421d804707ca) (w 0xfa141c079083a 0x1e8414c8beb0612 0xfe40087f10ed6 0x64629181550321)) (q (w 0x13ec28086490c99 0x1ed42cd862d1052 0x1ec43ab87bb0f6e 0x176422c8462850b) (w 0x61c3dc81270a96 0x1abc35486bb0a5e 0x152a14bc6ab0d5a 0x1d1427d86b90802))) (q (q (w 0x168c205864d06ce 0xa7c16f8309180a 0x168430b80c7052e 0x18b430a85e913fe) (w 0x1eec3da8df1050a 0x173a142c7b10eae 0x64214bc2270bb6 0x4c142819186b2)) (q (w 0x282c2588038850b 0x27fc2d08a7d040e 0x269430a837d116a 0x1fbc3f4862d06b2) (w 0x2ffc3d787630fca 0x173a01cc013050a 0x1ca2113c2270486 0x60a142c7470982))))) (q (q (q (q (w 0x3dc39d838b00f6 0x19e4353860f01f2 0x3de103830d0392 0xb7c0a3835b10d5) (w 0x1cbc26082530e9a 0xdf4103822701ee 0x1eec1ac89a50aba 0x4c3fe8777100a)) (q (w 0x1a3a07cc5e90072 0x3754355866b0bb6 0xc2418984c1053e 0x89e3ab87b104aa) (w 0x1ae42ec8a0b024d 0x12ec3268367095e 0x185c063822706fa 0x1ed46f8861513fe))) (q (q (w 0x19f2063c62d0eae 0x1a044ce85a1091e 0x1c4c39481450aba 0x2fb42328108844f) (w 0x1cc439e86f302a2 0x357c0c180bd050a 0x4c129824d030a 0x13042418471087a)) (q (w 0x100c12182270aa2 0x147433585d50ada 0x81c184830f062a 0x26941be88b504e2) (w 0x3e406383590c5a 0x15fa01cc0130072 0x18bc33e859d079e 0x232461682c31416)))) (q (q (q (w 0xdf410385d70aba 0x1eec4048359134a 0x2f63fe8777100a 0x21f445481df1145) (w 0x279c271839d0916 0x72417b899d0226 0x95418985dd0bbe 0x21244ff83010b2a)) (q (w 0x1edc414859b0c9a 0x18b43d887570f6a 0x16842588cbc818f 0x175c400855d0c2a) (w 0xc3c33584030486 0x26941be88b5040e 0x2f406383590c5a 0x1c1a01cc0130072))) (q (q (w 0x60419d80bf052a 0x31e3c880c4817b 0x31207cc1e1108d 0x9d42d54109822e) (w 0x45e385808504f2 0x20ca0f0c301106d 0x1c9c33983c7008e 0x1e420e84cf0506)) (q (w 0x126c27686d0844f 0x7860f0837c8487 0x93626084710835 0x30a12ac35903c1) (w 0x2f6c4b2815303c6 0x1ed43c985951286 0x1a72142c0390026 0x2c1c111827504f2)))))) (q (q (q (q (q (w 0xd8415188850bae 0x1ed43d8841d076e 0xa560a987bb13fe 0x2c1c13d80630df9) (w 0xecc15188850bae 0xa546da80c7104e 0xa563da87bb1796 0xf4c28d85270485)) (q (w 0x5404283eb1616 0x187a121c1810306 0x9b43db42af8dc2 0x1ebc465846f055e) (w 0x1e412187ab018e 0xa540c0818301ea 0x4c3ab87bb0f6a 0x782063c4cb0072))) (q (q (w 0x31c136c35902aa 0x1c4426087b6818f 0x22442768b23052b 0x2b7c3e0817f010e) (w 0x1d5c3d886f707d6 0x2c62161c14f02a6 0x1a7437e85d107ca 0x26413a827904f6)) (q (w 0x93444285d7160e 0x2f2c0a982c31b6a 0x9363dd89ff0f62 0x2b7c39c84ed0529) (w 0x1ec437b871d070e 0xa56202871b0eae 0xabe2388a9f055d 0x2c1c04c827b044d)))) (q (q (q (w 0x1eac15787b70bae 0x4040828079052a 0x79412681810306 0x26743ab87bb0f6a) (w 0x31e00980c704da 0x79618584c505d1 0x1b2406180f90cf1 0x54c0a781e50206)) (q (w 0x6ac23783cc8187 0xf6c38d894b0f5e 0x60412180f501f6 0x30146ea83670186) (w 0x1ed43c9859513fe 0x4c3d887570f76 0xe601c84cb018e 0x13400a87d90e4d))) (q (q (w 0x60c61881bb017e 0x9dc0c0833b067a 0x28dc49f812302aa 0x31c265803906b2) (w 0x1eec4ff82848073 0x250c06b842a809b 0x2674026825302aa 0x19aa01cc0c70072)) (q (w 0x257a026c56f0ada 0x41427540c38a3a 0x1db41d2826116c2 0x4c5ff80de818f) (w 0x1c611819d1a6a 0x2d8441540f98072 0x1c61181791b6a 0x12d40be82e48247))))) (q (q (q (q (w 0x2d84130876d045e 0x20143ea83a51afe 0x1c36c8c230eee 0x89e21a8be883cb) (w 0x3e40c7806d0e8e 0x192c06380130072 0x79400386d91846 0x4c01c80f90246)) (q (w 0x212450c80e8845f 0x18b445485270b36 0x10642498d7f0fa2 0x8bc3d587cf0eb6) (w 0x3e4611812303ca 0x3a60098039000e 0x5540ca819903fd 0x3a6074803901f2))) (q (q (w 0x1c611820b1afd 0x3a607c803901d2 0x21444884f50d0d 0x146c3e0817d010e) (w 0x288207cc0071846 0x143451184db09ea 0x984294852701f2 0x21540038c23074a)) (q (w 0x6743e487e50ec6 0xfac4f680f88247 0x1c61183a51616 0xd641af833c81f3) (w 0x117c69a8123107e 0x336c331826e82fb 0x1184399420b9052 0x14a4293820b09ea)))) (q (q (q (w 0x166c1ac88c90417 0x48c20e817d0fd6 0x117c0cc80071846 0x1f9469a87af0026) (w 0x48e01c819d104e 0xbe1878635005d 0x8c4009822700d9 0x109a0bec1230072)) (q (w 0xe9428d87c11352 0x8c40cc81a8844f 0x136a0d4c0390246 0x8be1d287c10a26) (w 0x55411781ff1b69 0x664611817902f6 0x1c0be8123032a 0x192c07c41798072))) (q (q (w 0xf8a07cc0071846 0x5ee01c8123053a 0x3e4494843507d9 0x5f40d481790462) (w 0x4c01c80070246 0x15b440c804c81f3 0x5ec07c81ff8ade 0xf8207cc17d0352)) (q (w 0x1c6118e0919da 0x13d4492884482f7 0x1bb4122802f0746 0x5941ac8a191852) (w 0x166c4098517092a 0x6540cc8c230416 0x166c20e8007033a 0xa7407c817b03fe))))))) (q (q (q (q (q (q (w 0x3a411881a902f2 0xbe01c817d0246 0xbc01cc4cd03e1 0x3e601285a681d3) (w 0x255407c83ff1b31 0xbc22a80e90b5e 0x3e61d88d8e81d3 0x1f443b787f50325)) (q (w 0x5408b4123910a 0x1fac3cd80651076 0x1ebc3b187e50f92 0x45e13c8380802b) (w 0x48c2258c2b0f55 0x54091c96b1686 0x1eaa00ac0e9057a 0xe4c0d141659bba))) (q (q (w 0xc1408b416582ca 0x5e60438234822f 0xa2a0b2c16512d5 0x5920bdc02f0c86) (w 0xadc3d7417d81d2 0x190c074801502fa 0x122c4794015805e 0x267421080e99272)) (q (w 0x5f64b58b61030a 0xf14256801111e9 0x24e42728d290d06 0x267408286f8832b) (w 0x53c0be80f5032a 0x25ac222860d1bde 0x1d5c3da87ab0a46 0xc6c153417d8f62)))) (q (q (q (w 0xbc0c8817c832b 0x316c36983988323 0x6620d1c0990333 0xa243024199850e) (w 0x1a9437e84b30baa 0x370c21e843f088a 0x1eac291896b1242 0x2f520d4c6430f62)) (q (w 0x12cc0cc8c5b0c82 0x6660aa8a310132 0x26462d86411775 0x16ec4cd84b30332) (w 0x6a46518523133a 0x64601780150322 0x26520ccc1551295 0x1ccc6168a370b32))) (q (q (w 0x328c4ce41a986b2 0x5960c8816483e3 0x59441382550f5d 0x646030860482cb) (w 0x26720bec17d005d 0x5f40aa82811296 0x48e0b280150246 0x132c4908c0f11e5)) (q (w 0x41c38684d882fb 0x1b3c0be899d074a 0xe1c0bc800109da 0x1e4c1f583d3175a) (w 0x1ec43ab87b50f56 0x40f881990003 0x59400a812302fb 0x1b2419b8a36802b))))) (q (q (q (q (w 0x1e6c411883b010a 0x1d8c3f287c9104e 0x560b280150f5e 0x48e4aa868d09c5) (w 0x21620b2c5af01f1 0x8da0ccca370602 0x2d220ffc52d0c62 0xc7c31d420b8b32)) (q (w 0x157414b80f6845f 0x181c38f89a5146e 0x17a43d5875b0f96 0xc5a07bc02f0f9e) (w 0x188a11ac68b09fa 0x3052121c80111d6 0x1202122c1b9037a 0x6dc0bb424d850e))) (q (q (w 0x13b40c341778406 0x5340bb82ec8407 0x12c00b82991766 0x6140c082ed002f) (w 0x5de2068174829b 0x2992129c48d0cad 0x1a9212ac43b14ce 0x140410b426188a2)) (q (w 0x11d40498080842f 0x6145aa82ec8103 0x3fc36183ac8127 0x2ad2137c1070206) (w 0x216042818300a6 0x1eaa142c43d12d5 0x1eda143c7b516c2 0x153a144c6fd187a)))) (q (q (q (w 0x2ab20aec15d138e 0xa563e787d50c5a 0xa9e2a086b713d1 0xaf604c843d0845) (w 0x1eac37e844f0e65 0x15ec22784268587 0xb0c37e83eb1a36 0x13fa161c7b70f56)) (q (w 0x71450b42cb8e7e 0x7d60fa8098838b 0x262131c2630131 0x9fc04c425f84be) (w 0x97612e809884ff 0x262116c22d0131 0x22ec04c42e58dd6 0xc2e539809885ef))) (q (q (w 0x262186caf10131 0x2b3404c430f9386 0xcde58c8098862f 0x26219ecaf30131) (w 0x2bf404c433f87ba 0x47e08f809886b7 0x2621afcc830131 0x2e0404c436f9902)) (q (w 0xe3e416809886f7 0x2621c9cc3b0131 0x350404c43998782 0xe8e5388098873f) (w 0x2621d6cd4b0131 0x129c04c43af9af2 0x96e12d80988767 0x2621dbc8650131)))))) (q (q (q (q (q (w 0x26fc04c43b991de 0xf1e42e80988783 0x2621e6c4dd0131 0x301c04c43cf8ace) (w 0xf6e6b9809887af 0x2621eec5730131 0x2c404c41e983d2 0xf8663180988163)) (q (w 0x26213ec27d0131 0x7404c40a7814e 0xce0198098803b 0x2621f3c4850131) (w 0xefc04c43f997fa 0x7460e88098877f 0x2621f9c3f30131 0x17ac04c43fb8f4a))) (q (q (w 0x100e336809887ff 0x262202c7950131 0x66c04c440b8f3e 0x4ce09980988337) (w 0x26220dc7bd0131 0x25c04c40818102 0x24e0498098812f 0x262117c22f0131)) (q (w 0x95404c41c38386 0x936126809884ab 0x2620d3c1a70131 0x1c61140998686) (w 0x107e2dc80d48687 0x2cd2211c27118c9 0x68632d86570342 0x109e2b785690c2d)))) (q (q (q (w 0x155c2a984ab0cc1 0x9ec0d786fc8857 0x375420a837f0e36 0x12fc2734415920e) (w 0xffa21ac4e311c2 0x196a21dc30701f6 0x20220fc253083e 0xe1407840819996)) (q (w 0x72c37e43858362 0x37bc094843d0906 0x6dc1bb443f8f56 0x2a2c1aa83530402) (w 0xa64213837d0702 0xd560b5801486a7 0x25ac21e80251201 0x25ac15e88fe86ef))) (q (q (w 0x37c43db87af0512 0xdd2144c0151856 0x1cc0db86d702a2 0xa5c14c8343020e) (w 0x157430d84970c2e 0x5ac1a1829902a3 0x20120dbc28908be 0xd945c6403f807e)) (q (w 0xc0c13a869c8513 0x154144837d06fe 0x1edc08b85fd11fe 0x1563d887b51be2) (w 0x1d1a14bc55d1001 0xc1c0f987290e7e 0x6842e141f386a6 0x1f3c01f830100ca))))) (q (q (q (q (w 0x6f414b855d06a6 0xfe14c842705be 0x18ac01a84d311c1 0x15740178617101e) (w 0xb7c0db829903e6 0x192c03241a180aa 0xb7c01a8ba7020e 0x1d6a032c299084e)) (q (w 0xba0dec1b91476 0x185c245862b1b22 0xa6401f80650c36 0x184201fc0550342) (w 0xa6401f81eb0486 0x6da01fc2df00aa 0xd0a02ac03f011e 0xf414c8ba70706))) (q (q (w 0xfc0038055036e 0x1dec00b8942807f 0x5200bc073020e 0x188202ac03f0b92) (w 0x107402a8035020e 0x15e416f87af06aa 0x232202ac03f0eae 0x7f428e85331baa)) (q (w 0x37ac2ab85530dfa 0x175c2e487ab082a 0x195c6ea88a680cb 0xc04183871b0e7e) (w 0x385c66c86fc80e7 0xbc2eb80730b96 0x15c45e541a18f6e 0x1eac20a8deb0dfa)))) (q (q (q (w 0x19401a89430342 0xb7c3db85d700aa 0x5c01a4055807e 0x3d414c814c802f) (w 0x18ac30c848b09c6 0xd4c18082990cae 0xb7c02a8013002e 0xd72009c03f0af2)) (q (w 0x5b41ac83e302e2 0xde44b240178026 0xd0c61686310176 0x2adc0dc8359084e) (w 0x5c32187610532 0x232200bc01302da 0xfe1f18359143a 0x4c0c4816d002e))) (q (q (w 0x152425b86368027 0xf543994017936e 0x5c3a284570a9a 0x12e41b289990dd2) (w 0x1d5c3d7802f0c86 0x1cc2e540178f62 0x175c03186fd0586 0x12e46ea87b50f6e)) (q (w 0xbc3d887570c86 0x4c3db8117002e 0x250c029828880ab 0x77401a88ff0b9e) (w 0x175c02a857900ca 0x266436e82df002e 0x4c01786430972 0x1edc08b87570f62))))))))) (q (q (q (q (q (q (q (q (w 0x14e6988552802f 0xa2a00bc16d002d 0x22141ac804d048a 0x4c1ac8a371862) (w 0x1560178643002e 0xc94181829112c9 0x1d8c3f287eb1a32 0x190c02a8343033a)) (q (w 0x4e00b8013005e 0x624009803f002d 0xed406a401380aa 0xfe03d8130802f) (w 0xe2c364829b05d1 0x19e437185ad03c6 0xd941b389990392 0x277c30b405586fa))) (q (q (w 0x16b402e821a80cb 0xa6c17182e1030a 0xfc02a830100ca 0x20437e8c6b00e7) (w 0x190c2f482df002a 0x1ec43ab8013005e 0x181203dc7b51be2 0x1d3c2ea86671336)) (q (w 0x9c4572802b044a 0xaa05dc37d0702 0x2adc138822515ca 0xa6416f8131934a) (w 0x1ee009802f00f6 0x54422f414d82d6 0x53414c807b0686 0x31ac01f805480f7)))) (q (q (q (w 0x375411081ad0dfa 0x1d5c00985e906fa 0x15601786430f62 0x27145e58cef0ced) (w 0x37541bf8271188e 0x154183871b0982 0x1ec0178df10f6a 0x238c3d5414d8026)) (q (w 0x1c6c2608739029a 0x4c03d8055060e 0xba02ac7b51be2 0xa6400982df0262) (w 0x30ac03d808f00aa 0x72435a894a80ab 0xb9c08180350402 0x1d5c16f82e912ca))) (q (q (w 0xd9c1b283810f62 0x3fc33d407b86fa 0x2047cc6b00fe 0x1ec04786fd0102) (w 0xb7c1be836506ce 0x4c3d8875700aa 0x2bc00d8abc8003 0x1c6c1298319099a)) (q (w 0x1ebc0008301060e 0x5f4017801300aa 0x63d7805505be 0x6e26681910055) (w 0x6b42f7807f0df9 0xdf46ea82210982 0x832015c0550026 0x195c1298dd50186))))) (q (q (q (q (w 0xc04183871b0982 0x4c02a802f0056 0x55461840018002 0x60008359146e) (w 0x96405980751135 0x10f43e0860500f2 0x332c5e986f707d6 0x8c441f845f02d2)) (q (w 0x4c16f83430312 0xa74000402b8002 0x20fa000c0130056 0xddc3d7402b849a) (w 0x664000802f0026 0x15601780010026 0x1c2d9819b107d 0xbc00083b100aa))) (q (q (w 0xac02a40758026 0xbc009800100ea 0x313409781228057 0x160c42c832905aa) (w 0x76c2a980250b5e 0xac01782df0762 0xe202ac0130002 0x15401cc4a302be)) (q (w 0xac0098001005e 0x4e2c080bc8003 0xae24983351b05 0xbc02ac6430621) (w 0x1ee000845500eb 0x25ac490891504c1 0x1ed43d785d70a46 0x1bf203fc7b10f6e)))) (q (q (q (w 0xee138803b19c2 0x1eba047c3f30799 0x9c44d287b70076 0x12cc36688af011e) (w 0x1ec0178455173a 0x1fc0f882b68077 0xbc22a86430076 0x1d9461e800e8077)) (q (w 0x3e6c68851012e 0x190c01d892b00fd 0x30b201dc02f08aa 0x269465081a903fe) (w 0x1e8c3ce875306b2 0xbc00087930f36 0x2a4055813e80ff 0x100c234832101da))) (q (q (w 0x8b440a8d6309ae 0x104c6c48ccf18ca 0x3ac1d88a87045e 0xccc4ec818c812f) (w 0x2e7404b88511b1a 0x1fe017803b00fe 0x156000802f00aa 0xaa40fc83fd1299)) (q (w 0x8b46b183210272 0x2542098d89199e 0x1fc01d805501d6 0x3d41ff4095805e) (w 0x4e41db80a98602 0x2e7404a800f0562 0xec02a80eb00fe 0x19cc1f2802a801f)))))) (q (q (q (q (q (w 0x20fc22f88510aba 0xae1a18b9d000e 0xfcc6a28a9b0659 0xac25983b30fbe) (w 0xbc41f885106be 0x111c5ce816b000e 0x111a01dc001001e 0xec02ac0010116)) (q (w 0x324c1c0400f801e 0x1fe138811f0077 0x22e269888909cd 0xe742e685ed0afd) (w 0xcdc428884307ca 0x15744bf827b0df6 0x1d406b87370f42 0x400787930f46))) (q (q (w 0x35440a86e480eb 0xa445785770236 0x115470586cd0c7e 0xa6007802f00ea) (w 0x1fa04acb630659 0x19cc04a808f00d2 0xbc2598e0b0052 0x1d62014c07508aa)) (q (w 0x382c36680699076 0x2f3203fcd8d00f2 0x24ac0c28dbb0e7e 0x1154014807900fe) (w 0x3c01e800f00ea 0xdfc13c80bc8053 0x43ce87530f26 0xbc0a386430622)))) (q (q (q (w 0x35c39b83570f46 0x1d60008793001e 0xc840fb81b10aad 0x21446c68431031a) (w 0x382c1d88097048e 0x3c017802100ea 0xdcc11940218052 0x12e40e1836706ca)) (q (w 0x1d5c3d887b70bae 0x190c01083cb0af2 0x1d47058029005e 0x8401e800e8043) (w 0x1bec64e8276801f 0x43c9800f0102 0x37bc52d80d48043 0x37bc44480d48053))) (q (q (w 0x1fe5e6818480eb 0xe3c0058d49011d 0x1b34457408f801e 0x10cc02b4097812a) (w 0x2bc266800c80af 0x12cc15880570632 0x25c03c806900af 0xbc5ce84b3011e)) (q (w 0x1a6010800f08aa 0x3c01783b11541 0x25e010806901d6 0x1f4c1ef843112e1) (w 0x16bc2058aa1176a 0x3ac04b8023005e 0x86007802100d2 0x111c0b6803d0055))))) (q (q (q (q (w 0xbc0b280010042 0x40108447001e 0x15402b81d48047 0x2e74259808f007a) (w 0x842238023005e 0x5a007c001001e 0x5e234843900e2 0x24ea010c817086d)) (q (w 0x22fc2ea83e508da 0x3c00a40238e9e 0x19946598848802b 0x4a015c59b1726) (w 0x51c02183570aba 0x1e7406b87a10e6e 0x4e00087930ea6 0x52a021c0630e11))) (q (q (w 0x8bc2718d5b0e5a 0x3c0178013034e 0x2cd424e4055802a 0x353403188fb0e2a) (w 0x3d408a800f002a 0x54017801300aa 0x1dc431382fc80ab 0xa1c07a8bcd0642)) (q (w 0x78202bc00f133a 0x18c034c1551baa 0x9b402b4071802a 0xbc02a80150026) (w 0x18fc1b083888027 0x327438e873680ab 0x5400080d70f2e 0x284437e4057801e)))) (q (q (q (w 0x23c6db8d16811f 0x15442aa87350916 0x54007836100aa 0x110411340558026) (w 0x18c1f586f71796 0x3c3ab87b10f56 0x1c60388056811f 0xbc02a899d011e)) (q (w 0x1c141454055802a 0x15416182450742 0x4c0178643001e 0x1f44038813280ab) (w 0x15c00780550f6e 0x1dac3f8817a80ab 0x4c02a88010f6a 0x540318dd48027))) (q (q (w 0x3c65287aa80ab 0x1ec6aa805506b2 0x5cc00940558026 0xbf2009c05500f6) (w 0x30b202ac10f1ade 0xc840b5835913be 0x4c0008447177e 0x130c61f4071805e)) (q (w 0x15c4342893318ae 0x111c017818900e2 0x352038c0010026 0xc845978ba511da) (w 0x3c41f809f0aae 0x4c223802f0312 0x1c41f1407b8002 0x106a009c01300f6))))))) (q (q (q (q (q (q (w 0x1a9a038c0c507ce 0x8ec10382bb12e6 0x9a41be837f0676 0xa8a03dc14706ae) (w 0x1ec39b408f86c2 0x1e4c3a9879d0f2e 0x4c2f4800f0002 0x319c4b182fc80f7)) (q (w 0x2d4c3da409783be 0x2232055c00f0f56 0x2ac41b8ab116a6 0x2674007837f012e) (w 0x338c30385991baa 0x4c260807b0642 0xa8a03dc02f002a 0x1eac282851d01ee))) (q (q (w 0x4a204bc013001e 0x4c007855106c6 0x208c07a814a8157 0x72c44481a70dfa) (w 0x2ac21e815f08fa 0x2ae009800f00c6 0xbc009800f087d 0x25c0558069002a)) (q (w 0x23c017801500ae 0x15e00a8013001e 0x35c39b818b0e31 0x1fa034c0010f26) (w 0x3f4411407f9a66 0x3c6da83ec811f 0x1fc0318d4c801f 0x2f2a03fc07b179a)))) (q (q (q (w 0x20c0f0808f00c6 0x3c03f883b06b2 0x267400a807b00d2 0x6643c9400f80ae) (w 0x16bc07c80130002 0x15e007802f0026 0x15c01780390025 0x4a007c00f002a)) (q (w 0x12cc0d140158ed2 0x107c129847b1996 0x8c41108bbf0642 0x624223801508aa) (w 0x4c000802f001e 0x1c7c5b087288003 0x4e1988000801f 0x5640485fd1009))) (q (q (w 0xbe3f48d190e9d 0x201cc2a50001 0xdac00040578556 0x1ee1a5800080d3) (w 0x203fc3470001 0xd34000408382b2 0x25e0ab8000811f 0xa7a055c34f0001)) (q (w 0x4c11440b38026 0x30e0cf8000817b 0x2076c3450001 0x369400040b5816a) (w 0x3e61a4800081ef 0x207ec2ad0001 0xdb4000410f8682 0x4c63c18000825f))))) (q (q (q (q (w 0x2099c0130d41 0x2bb4000413f861a 0x53651f8000828f 0x20a8cafb0001) (w 0xe6c0004155867a 0x5665cc800082af 0x2e320b2c0130d39 0x380c00041698026)) (q (w 0x5b65d4800082d7 0x20b9c36f0001 0x342c000417b8dce 0x62e3ae800082fb) (w 0x20c6c3af0001 0x96c0004199841e 0x67e62f80008337 0x20d0c78d0001))) (q (q (w 0xbc400041a399e6 0x6a61e78000834f 0x20d6c5f30001 0x33dc00041b787ae) (w 0x72e70980008387 0x205bc0b70001 0x36c00041db84fa 0x29e053800081b7)) (q (w 0x200ec01d0001 0xcc00041438286 0x77620880008067 0x20e8c1d10001) (w 0x7b400041e199f6 0x7ae009823e83c7 0x202cc0590001 0x4c1444001957e)))) (q (q (q (w 0x7b617b83b28027 0x7c63d18d110df5 0x7ce11d823d06fd 0x2fc0608aef0c35) (w 0x7cc09940bf81fe 0xbb403c826a8183 0x68a07fc1070ef6 0x68a0f9c31f1b7a)) (q (w 0x21a41be41fd8c4e 0x8062ae880483ff 0x81e6d68d7d07c1 0x83e6648b2518c9) (w 0x86e0b88c050f45 0x8860e088470f41 0x193427d84010e95 0x18a414b896b0526))) (q (q (w 0x1e8c30e8dcd0c72 0x89e10d876f1002 0x89a114c5fd0f41 0xbc00a822d93e6) (w 0x214441f422f844a 0x13c426a839d065a 0x3dc1178343002a 0x89a117c225005e)) (q (w 0x67413380150bae 0x89e112802f045e 0x36a2116c22d014d 0xd0c1f1845f0c5a) (w 0x1e22116c0a7045a 0x89c053822d0c5a 0x58e0b187ca844f 0x1f52116cb4312d5)))))) (q (q (q (q (q (w 0x3702117cb9507d6 0x89c0614231844a 0x1e8451d8796844f 0x200451d87d08477) (w 0x61408381f0847f 0x90e6c1803483e3 0x1e4196839d1b2d 0x3432122c1070ef6)) (q (w 0x1c9c2768c970e1a 0x40408287530f46 0x6044a18183009e 0x13e36c80350486) (w 0x334458187430851 0x4160b181018896 0x175c29180ad0cd1 0x1b7c10240ad89a6))) (q (q (w 0x90e364826f040b 0xcb4338839d0409 0x90c0c2807900ba 0xa5c4b5892107a2) (w 0x1dbc3fa88010f46 0x190c0a78153015a 0x2b64a581cb083a 0x2cc1f486a90a79)) (q (w 0x185427784e9057e 0x2bbc27c880f11fe 0x124c122814f0f46 0xd436c804f03ce) (w 0x89c0e5841d015a 0xf4c0f5404f8186 0x79e6598772815b 0x8160f3844b047d)))) (q (q (q (w 0x18bc0b2859f003d 0x157400fc23d058e 0x1f3c6598ccd0cd2 0x25ac0b1810508a2) (w 0x7aa121c1530a46 0x90c14b87d102f2 0x132c4a5814f02a6 0x136c2108160848b)) (q (w 0x1dec0a781530a2a 0xd41408493020e 0xf4410281b9048a 0x24844b5852315aa) (w 0x67402780c3045a 0x23242888182809f 0xfbc12a801300f2 0xbc6fe822507ca))) (q (q (w 0x45c06187e50fd6 0x586027879b0fd6 0x2ffc6e080130971 0xe1c0bc83d303d6) (w 0x45c0b087c9177a 0x1fac3cd82270c86 0x58602787630fca 0xe7426d84930185)) (q (w 0xd0c0e58851065a 0xf442208de28373 0x1bdc44887c10dde 0x6e43e48bbd074a) (w 0x5841a18107107e 0x1fac3f487e50ec6 0x2a62027c04f0f36 0x9c40b0cac70b32))))) (q (q (q (q (w 0x5920dcc30917d6 0x7440dc42058bb6 0x25ac54e85d28373 0x740198201044a) (w 0xe8c56342278372 0x89c027424583a2 0x27fc1508680844f 0x176c28084fb0cfa)) (q (w 0x1f6c490896b08a6 0x1d4c3ce87a70df6 0x30c0278081044e 0x15bc2b68668844f) (w 0x124c248850a849b 0xf941fa88f307ee 0x54c549806484a7 0x60c05f810305c6))) (q (q (w 0x94c21b8079030a 0xd9c1808305049a 0x9c41bf8381163a 0x28bc21e83d10036) (w 0x72c490852312d6 0x19602782270c86 0xdfc1b389990469 0x28bc21e801b04e2)) (q (w 0x148c4b584530b02 0x2bbc37d80bb1242 0x1943a9879d0f42 0x13c11386430102) (w 0x58406140658186 0x1fbc4348beb04e2 0x1ca05fc79b03a2 0x2fc32180c317fe)))) (q (q (q (w 0x1f943b1870318d6 0x17a4032879b0fd2 0x20441f804f0102 0x12640f54065809e) (w 0x8044b48179070e 0x1ce0dc85230faa 0x31f411e86a30179 0x2e4411d8387030e)) (q (w 0x1cc3ce87a70f2e 0x1ce0618065009e 0x9040998a3b0185 0xf4c5f58179070e) (w 0x1f243f781ff177a 0x194039879b0fd2 0x37bc256878480e7 0x30c32180350a16))) (q (q (w 0x17427640bd8f96 0x1dec3868051029e 0x100418380bd0502 0x24844b580bb07a2) (w 0x1f3c3ad87cb0aba 0x12444b440518186 0x53c276867d017b 0x25ac12684450326)) (q (w 0xe1c5d681790a46 0x14606180510e86 0x16042e68a2f0409 0x2ec1f583870a46) (w 0x1e8457787970476 0x14606180510f3a 0xe1c0bc8bbd0159 0x1443cd87c917fe)))))))) (q (q (q (q (q (q (w 0x19402780730186 0x41c5b080c2809f 0xd0c223845f17a6 0xca027c065009e) (w 0x1efa028cb9d018a 0xcb404a839f073a 0x3dc00e880500fe 0x2e7402880c50756)) (q (w 0x14a42ec812680a3 0x126405986ab071a 0x185430b85a10922 0x1fa416f862d13fe) (w 0xd0a032cbff0fca 0x1fbc5ff806501be 0x1392028c04f00a2 0x23409540658212))) (q (q (w 0xf4c06040738f8e 0x1cc1f58a3b010a 0x6f44a4839d00ca 0x440d081630aba) (w 0x13c415340658112 0x8441f58b030896 0x58c10b80650f9e 0x21405640658342)) (q (w 0x1943ea820107d6 0x19604480110342 0x117c5e98b931a69 0x1960d080650686) (w 0x1f1c039c4f10255 0x109405e407f8eb6 0xf4c27686710cfa 0x1d0c5d6838717f2)))) (q (q (q (w 0x1fe36c807f07d6 0x330c1078d8102ad 0x1fc001c0b70006 0x73a008c0c50022) (w 0x29a03fc083012e 0x20143ea8a3b044a 0x1c441f8010810b 0x1440278065010a)) (q (w 0x1961d481ea8023 0x31c1a183d3070e 0x1fbc5ff8bbd0f92 0x443f487e50ec6) (w 0xa0a008c0c300a2 0xe7402e81490e62 0x5b458f81850302 0x322c0ee81df01ea))) (q (q (w 0xc6c0ca81a305f6 0x21440b983b302ae 0x1465ce81f3013a 0xfbc1f48457003d) (w 0x25ac2fe88c9136e 0x7e2ae852311fe 0x7c2b6806b0e09 0x17620e84cb00a2)) (q (w 0x3834055811f0141 0xecc04a815701ee 0x2e740f9885102e6 0xd440a080aa80d7) (w 0xa3c28b8071844a 0x124c29185fd1192 0x17436c801f101e 0xe0200fc1a1083a))))) (q (q (q (q (w 0xd9c31782370466 0x175c46489b7145e 0x1dac3f8852312d6 0x7e0d08643003e) (w 0x20fa02ec85102e5 0x3512042c00700d6 0x332c428809900c2 0x2224057800c8113)) (q (w 0x2ba046c1f3032a 0x2a4204cc39508ce 0x158418d802908ce 0x36340f98d8b02de) (w 0x1e0204ec1dd0053 0x2860f980b504c6 0x8601089fd0871 0x61407a808d0d29))) (q (q (w 0x2b65ce8d8d00f2 0x1aca010c55d0041 0x8404681dd0052 0x7c5ce8285015a) (w 0x1f41058602815b 0x50417f80ab03be 0x1e40c2818301ea 0x8946c681e100fb)) (q (w 0x25ac21e80230042 0x86056801f173a 0x1c34662817f09ed 0x114c24986211afe) (w 0x1f74291892112d6 0x1b64010876b0e12 0x2b400f8089083a 0x7e0278011010a)))) (q (q (q (w 0x172c1bf85810025 0x144035401384f6 0x684009802e8043 0x1fa45ff803f0fca) (w 0x2e7404e87648027 0x1d404c8bc88047 0x8e0f98023032a 0x4c40b68d491791)) (q (w 0x1f2017c76503ba 0xbc00480950142 0x124c14789770e82 0x4c01187d7101e) (w 0x7c3f480210e06 0x440f98b9d010a 0x78c0ee4013809e 0x2454121401f816a))) (q (q (w 0x132c65981e71296 0x252a010c55d1a36 0x8601087cf020a 0xa3c66680711afd) (w 0x1f1c5d3852303ce 0x1d0c00c86708047 0x2c0c570854107a6 0x33441f589d7070e)) (q (w 0x840b180230896 0x6602780130342 0x56403e82f307bd 0x24e400f81a70d3e) (w 0x52439e808d09ca 0x25ac4a5843d0282 0xc6f783c50f9e 0xfac2ae80648043)))))) (q (q (q (q (w 0x841f580e88047 0x18ac49940219bde 0x65c249871f0c2a 0xbe3e787c70aba) (w 0xf4c01183830fb9 0x84017838707d6 0x4c02780110032 0x124c1f586ee8023)) (q (w 0xd0c22f8bd3074a 0x861c380228033 0x1fa45de87c907a6 0x30c00980190022) (w 0x4e2928d7e8023 0x663d0887d0f4d 0x46c2bb82b3086d 0x172c0214023893e))) (q (q (w 0x640e083091bfe 0x77c2118bea8033 0x44542839d0032 0x89411480150436) (w 0x29d416585ee8033 0x8a400c8079030a 0x6611280110092 0x772017c07914e9)) (q (w 0x2f3c6cb40198032 0x2fac115403f806a 0x9c41de8035002a 0x646d68207150a) (w 0x5607b82250022 0x11c4157825f0321 0x5600880150033 0x99a021c5ef0e6d)))) (q (q (q (w 0x5411280490bae 0x3192027c1dd0022 0x1465638b51042a 0x15c16e80e50639) (w 0x2f8c071830106a2 0x348c1c0837f08d6 0x3dc05a82711b02 0x120c19c8c1680cb)) (q (w 0x2d4402885bd1b7e 0x8ea038c011158e 0xd465b8c8918ba 0x9c466580650702) (w 0x8940ee804f00e2 0x83a027c015016a 0x175c11f407181ee 0x10a03ac22504ce))) (w 0x3162021c18514ea 0xe04260807d90ee 0x859a46 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6936795525814429106322),(1,132505581052039),(3,1761313),(5,98967590600843),(6,98967590600851),(7,69520835371009916998451222),(8,1884384),(9,517967289300262938),(10,74961887250726105125904416),(11,8523350638984000815243),(12,9150670554529072275627),(13,9187564042675350323376),(14,16644169848),(15,136901479981202),(16,517970587298299922),(17,68010010403647920436043918),(18,136905372786865),(19,10403111055),(20,75264524533999933718618227),(21,614090802635329051253197824087),(23,9596829725),(25,136353334771832),(26,14362787926),(27,11879653521),(28,12282405043),(29,136904767307808),(30,15101190177),(31,963870386016903238),(32,968389382633021583),(33,8301854574073587433486),(36,131956496031856),(38,827452),(39,614087779435561500565457231904),(40,9150670554525783654542),(41,75264487744117670359400608),(42,101167351931015),(43,12148170899),(44,6678442016945235763340),(45,15906488491),(46,13892952209),(47,47832447205414),(48,1941675),(49,15100780689),(50,41210956462416101661013776292046069792),(52,12685058205),(53,9187514494283289125009),(54,126453501706273),(56,118209312546951),(57,36574249244892780621479968),(58,1080990368231940211),(61,1466523),(62,9150404801457851596832),(63,99516339675270),(64,132505044172945),(65,10537361547),(66,9150670551777406222368),(68,16174932113),(69,616566683599766916288260235379),(71,1400987),(72,9150670554527729844392),(73,792663774342676502),(74,8486466158035635093638),(75,10537361555),(79,10201727009),(80,136901479981199),(81,6789090952341408063631),(82,132502560841867),(83,136354878275704),(84,101715966877728),(85,103366039781530),(88,1085494518957596841),(90,1417387),(97,114),(101,136904701427881),(106,14228750536),(107,123707273224246),(109,815239504021577872),(117,15503646887),(118,1548459),(119,465519862336850895076083253388),(120,1121523862779265176),(121,35561149203794690852094254554677403763),(123,1400971),(124,1466539),(126,12282388627),(127,6494019573714862358560),(128,4169414573952711524379),(133,75264524642109966758838415),(134,1117024664487215239),(135,1548467),(136,1117005965339549783),(139,62126098292768),(140,8302003220902328230038),(142,117659959230615),(144,9150666051479267770566),(145,75264524642103917632733299),(146,8855450541172038959159),(147,66528171884636),(148,8486515702034012422344),(150,72846304045475188767637681),(151,12684992669),(152,13892976779),(156,127005942538418),(158,15503532199),(159,11141341326),(161,99515668496417),(162,123709487775768),(163,6936795525814429106327),(165,69521167655616869062197363),(166,100616455241875),(168,15571148966),(170,12685090985),(171,100617327837352),(173,10470252679),(174,74962256262181962155483168),(175,132506252378321),(177,113257281790049),(178,3689583026114675408906),(179,6510206993),(180,3689623562909368254474),(181,227),(183,132502762373262),(184,66528171925564),(185,11611021454),(187,66498484158208914511577236),(188,43434400546823),(189,1008892638596743264),(190,118209849516179),(197,927827845304074318),(198,101167351906442),(201,2332724721747239028818221570719770),(202,1121514516997644435),(204,136905372786857),(205,103915661361309),(207,851280396406726710),(208,16107626608),(209,136901547188390),(210,8264952087524081336353),(211,136901480046743),(212,1085468127524110502),(214,113257818792014),(219,11812348043),(223,91819019944070),(225,1049439330035351702),(226,9150666051473898553478),(227,13282196227155414196269),(228,14905419600110310195234),(229,126457730220171),(230,95117554827398),(231,99515601338502),(232,132506587676845),(234,1008886590141939745),(236,69519949891258435095879712),(237,127005875159187),(238,11476811910),(240,100617327558790),(242,614087781022139098198463225882),(243,8855473096552295809066),(244,127008761004201),(246,98967590617230),(247,1040455771018895529),(248,72542264440286759883112462),(249,16711606441),(250,15503515783),(251,123709018407069),(252,98968060395688),(253,1035927981128999046),(254,75264487744095128357593203),(257,2454419179369075061710981550915590),(260,2292159902540341538861246558117922),(262,132506252443860),(267,544997683828957216),(269,8855256877040937697312),(270,819740901806628918),(271,9150666051479267647654),(272,69519949787682792236531750),(273,7248404522),(276,8486321992268077514794),(277,1013409979434721334),(278,8855364996965891227680),(279,1117005965339533354),(280,1080987069697056864),(281,2434168959531839468935591106019362),(290,1085493966248738986),(291,127008761233591),(292,7453281838030795161739),(293,12684992654),(299,123707272380444),(302,11879669927),(303,11879669903),(305,11476983951),(306,123708950839329),(307,1035941171711279146),(313,6715263423305535111216),(319,11879686289),(320,7600878276728274026522),(330,9150621001731648634930),(334,16175079457),(346,819754100241612915),(354,393245),(370,7896143326083057901707),(389,127005405561001),(391,96768433021074),(395,12416532649),(403,950359589014364275),(405,136351858475160),(406,113812742193290),(415,9150670557824788332711),(417,704545),(429,11812397191),(445,9150666051479267631272),(449,7718232143),(450,5050916746418433122806339611066512),(451,5301862411),(453,1823976541990764550),(457,765642726669811734),(459,9150670556178675261608),(460,127008761372807),(463,7932924208294927843466),(465,1049465169229775018),(467,8486470664388538384499),(470,69520835506151446361014406),(472,1859699),(473,98967590600846),(475,127005875388566),(476,1040455771018838151),(479,127008761307271),(480,132506654687401),(483,127007485935751),(484,1085497268072366281),(493,932343540566245522),(494,132503232209073),(495,101716906524814),(497,16107044897),(508,9150666051479267491982),(509,1121528813870399659),(514,8892226959921221304459),(515,71333560143779537324466315),(519,63229502742607),(523,116562393710707),(524,132504976212001),(533,9187559539076863623283),(535,62128917176352),(538,75264487744112171928436851),(541,91263156355097),(545,117661972979827),(547,12214255649),(548,117661905338483),(558,810742502202245275),(565,98967590625448),(571,118211527385203),(572,123709890822301),(575,123708548259985),(580,72543814313632103021019278),(592,118211728687219),(594,1121498023584948377),(596,127008023060595),(597,136903225057395),(608,132506251927705),(614,136905372598441),(617,118211393167475),(618,63227824889926),(627,9187559539075991535731),(630,1841990940500246534),(639,1117024659453141020),(647,1080962878159519856),(656,121510397894771),(666,75264155675692297979297873),(667,554661217604986372478236524689),(668,15034196124),(679,136354475212893),(687,136904768725107),(688,98967590600871),(698,9187564043223227007144),(706,121510196109427),(707,927841588460568591),(712,63227757715482),(724,74961665777159945289392178),(728,136355885195379),(736,1080992019110232232),(738,9150666051479267508390),(739,1117005966950203407),(740,15503909071),(741,7583760401),(754,66526963531808),(755,63227757305882),(759,123705259122711),(762,1080967826297389200),(763,80273610948623),(766,63229502742570),(768,123705595461665),(772,75264487744095128156168307),(786,1103500118286458995),(787,75264487744095128089059443),(793,74962256293718162583183475),(796,9150666050922062151730),(802,132503433461929),(807,75264635128894884081246356),(814,1121530463204581529),(816,9187559539076595515507),(825,8486466158039661658246),(834,10470228001),(836,1103481976277581939),(856,134704335569011),(858,222653386547206),(867,61964384938171274156474513),(876,14362239077),(877,9596829722),(888,7583948842),(906,72543851162083700652507251),(910,5301837850),(913,118207701319704),(914,8892123371628542197816),(922,1035946125889773774),(927,123708950945945),(930,30226724577590380878692386),(932,9731956875),(938,819735405792378934),(943,113810863341703),(948,16174415905),(952,1121496924475826326),(957,47832447057934),(962,8486470664388337008755),(967,66497856869814173953056908),(972,47834259308599),(985,1085494517682331793),(1011,96768433111182),(1014,98967859069096),(1017,11812552870),(1031,63228831522866),(1040,72846303964405996891463822),(1048,118211460325511),(1055,15033565217),(1057,1013423728900579470),(1059,66524144877606),(1064,13892722831),(1065,53330005139470),(1066,1008919572671856666),(1069,132506252337312),(1075,9150593984536427307062),(1076,1117015865104793657),(1083,3221487645),(1085,118210788909194),(1086,544997684231585830),(1087,1121523315976560841),(1088,13892812833),(1089,123155772080155),(1097,15033663581),(1099,8121114653),(1103,136901882740917),(1108,66528171671602),(1111,80273879416966),(1119,63228831416362),(1122,132506252443855),(1123,1080957378722119729),(1129,131953543487632),(1131,14832722058),(1133,4464621025927824343072),(1136,1121530463741853896),(1137,647197),(1144,16712106153),(1148,3758358557),(1156,132506722214096),(1158,1040449725517127830),(1160,85767141728284),(1165,1085494518957400233),(1166,9150670554527931400392),(1175,7584096273),(1180,1035946125889749192),(1181,8486466158589753508040),(1183,136351656902713),(1185,47832447057946),(1187,7584096316),(1189,118204009807898),(1190,136904701657257),(1191,11409866801),(1193,8560329705974331457736),(1200,132506990280785),(1201,10133700622),(1203,4462635249165255837419295248351370),(1204,6174687311),(1205,6510215200),(1208,1121528813870252205),(1209,43432856993809),(1213,9596829718),(1219,47832447057949),(1231,11878760480),(1232,517971138665177167),(1240,7583948817),(1243,7785554012),(1251,66526963752992),(1259,5369356358),(1262,75264524642109967228846280),(1272,66528171925596),(1287,127008761258150),(1295,12415533088),(1322,100066027610166),(1338,2147721230),(1346,113812742430862),(1347,1040455773166624934),(1355,127008760782983),(1356,66528171851832),(1359,132505044328590),(1364,1121520016569270456),(1379,132506721845420),(1380,136351858450599),(1381,8523413693231168536710),(1383,127008760971335),(1389,14429872275),(1392,5369356302),(1394,136905372336297),(1395,1121530463137620135),(1402,123708548317340),(1415,134705275207836),(1421,69521389052606440527167622),(1424,63228093325386),(1427,132502560841870),(1429,9150670554526656102568),(1432,1080949679992471584),(1438,10134609952),(1439,113812943519882),(1448,9150670554525783654568),(1453,8523413690482456576143),(1454,8486470661089399062662),(1459,1080987069696835665),(1466,85772310077578),(1467,968375087236792473),(1468,9150233642134036430864),(1486,13893034119),(1491,8486466157484066848818),(1501,927840490828922958),(1503,15033630753),(1505,14430126103),(1511,117659959230487),(1512,927841584165601294),(1515,1035926881885814886),(1517,47832514355238),(1521,968367938397724810),(1525,66524144861216),(1538,66524480462880),(1561,91812912316438),(1568,8301863579623441465489),(1571,1121528813467541680),(1586,11812520078),(1591,113260167282749),(1593,1121528813870096557),(1602,136905573703833),(1607,131951865233435),(1620,11878727712),(1623,136903493329049),(1627,1117005969499996217),(1628,810742502202245148),(1631,5903665253400881897533),(1632,127008760193063),(1637,16174686353),(1638,1080977166441234492),(1646,132506654736553),(1654,123708950913169),(1679,15033663521),(1681,1116992773346951200),(1682,963883580424872014),(1685,5302173710),(1690,136354475212833),(1692,1080987065535692879),(1698,11812552846),(1700,16174686381),(1705,127005942538416),(1719,12282290311),(1722,113808984064071),(1726,932336941617201287),(1728,16174686377),(1732,127005875323022),(1733,11409866894),(1734,13892706443),(1735,127558852821175),(1738,1035927981263011974),(1741,66526292402214),(1747,7583793181),(1750,13892706439),(1751,136349911810127),(1756,1121523314164433063),(1758,12282306727),(1759,113259563843727),(1760,1080987069696442410),(1766,1117024661197946937),(1769,64987511238522682488291475),(1772,8855364959033210183728),(1776,75263565195218960382132368),(1783,136905372541043),(1791,126454307012669),(1794,63173310847859545213141137),(1795,121509928083591),(1798,963884131992952971),(1799,113813011087499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd421e810717a1 0x61402d84e50c0a 0x1441ad8079005a 0x13c03a808504e2) (w 0x5600880b5002a 0x1f2016cd7d0ebd 0x9c469183810e7e 0x18e411081df0fe6)) (q (w 0x86c1a880ab051e 0x13e00a80a70022 0x9c45f5840f0f41 0xa5411081df0fe6) (w 0xd44055828f0c72 0x54053804f0436 0xe5c48488c4809f 0x29d203ac47100b7))) (q (q (w 0x2fac06b87370b0e 0x9c46658d8100ea 0x54053804f048a 0x21dc39b40158022) (w 0x52412b404f81ae 0x1d601a81830ef6 0x1f639b88e30f2d 0x54061408581ae)) (q (w 0x23611487a2802b 0x2d7204cc0d90d61 0x276031847f02b6 0x1e8a056c08f0029) (w 0x3652057c7a702e2 0x1b6c016c1cb005a 0x2ce05680150282 0x2faa05bc71509c5)))) (q (q (q (w 0x1e404e85c7118e 0x60c01a80f50bde 0x4414080850302 0x2cc05680150282) (w 0x7ec260815a813b 0x35142c38d810bde 0x60c03c8b271b16 0x2740a080110302)) (q (w 0x5600a80ad0166 0x27610c82130fe5 0x1e406b815b0129 0x72c0a081831286) (w 0x5406140ad806a 0xd44a18084802b 0x2ee6ba84da8167 0x214409285fd00d9))) (q (q (w 0x136c1ce8a851b5a 0x111c1a181070926 0x62442d82250396 0x992036c011002a) (w 0x54036802d10a2 0x79a036c0c30022 0x4414e80bd8706 0x2fe03680150686)) (q (w 0xf8c01583830f9d 0x894053806d0686 0x4400a829d017e 0x30cc3f340158186) (w 0xae0c280790b0e 0x1d408380790175 0xd40e5808d0926 0x11cc4b381b080db))))) (q (q (q (q (w 0x12fc2a881dd1ba6 0x18f42638625072a 0x10ac47084e70cc2 0x3e4076806d09a6) (w 0x540e58225016a 0x3d421a406d8022 0x1e403a818509a6 0x54008806d005a)) (q (w 0xe9c25f88e080db 0x1282046c4770e6a 0x15441c8855f07b2 0xdfa046c08d0252) (w 0x9c4181830502d2 0x2f41128d450726 0x1d4083804b00f2 0x1b6401a80850166))) (q (q (w 0x4400a806d011a 0x1544020802c80db 0x2384330808f0132 0x2ca020c0ad09a6) (w 0x1b40a08041011a 0x374a020c0150022 0x77407c80e30046 0x4ea036c25f08d6)) (q (w 0x3406780ab05a2 0x138c25e841715b6 0x1b4016807912c6 0x2dd4271402d8022) (w 0x11400d802d0b0a 0x155c418838503ee 0x72c0e884d30aa2 0x4423884cd0102)))) (q (q (q (w 0xfd2016c041002a 0x231458d893b1c0e 0x72c036c4711bde 0xb40208011002a) (w 0xe8c03883ac805b 0x12fc32988f10bfe 0x4a449c87850906 0x197400740719bde)) (q (w 0x9741d9843b0c7a 0x3c2046cd810bfe 0x36042ff8561195e 0x2b60e882451b16) (w 0x77c007830717b5 0x2b943f68c65195e 0x440af80ad011a 0x26840ec400f83a2))) (q (q (w 0x157c6658d250b32 0x3c2a8801b03ee 0x5fc03c80851bde 0x1c401a80750166) (w 0xb400880150082 0x6e4db8c8e801f 0x10aa007c00f0185 0x3c14e802d8312)) (q (w 0x3e0618011002a 0x2f5c287840f1775 0x36f40f082f8802b 0xc0413887ed0262) (w 0x1a4097837d06fe 0x372020cb9d06a2 0x98c197802301ce 0x5f408a84d31b7a)))))) (q (q (q (q (q (w 0x4439f80c3073e 0x3c5ce81dd01ee 0x61407a814c80e3 0x1c404a807904c6) (w 0x2e7407b80f903ba 0x203c3944071801e 0xe0418a87230e42 0xa3c0f0813104e2)) (q (w 0x1cfc03880330156 0x2e74008853f0082 0x11aa020c00f0186 0x8c6de80dd05a6) (w 0x2cfc07a839f02fa 0x52403c8181012a 0x3dc07c81dd14ea 0x13fc5ce8011016a))) (q (q (w 0x8e00780c30082 0xc0418a8b770e45 0x1c6055835106fa 0x7b412483f10231) (w 0xf6c0988d8d05ea 0x1c401c80fd03c2 0x3c5ce80110a7e 0x2cf46a2408d8066)) (q (w 0xdfc180827105f6 0x2b6055835106fa 0x37fc1898165117d 0xe0411c83e50582) (w 0x9c40f6867306fe 0x78402381311b1a 0x23436c80ad0072 0x2e7402080230066)))) (q (q (q (w 0x252011c00f0186 0x3dc0ee80a10116 0x10600780c3173a 0x137c179843107bd) (w 0x154432d863d09c6 0x19842e084e70d62 0x30c04584d311c2 0x4bc146404783e6)) (q (w 0x14c079408b8336 0x6c40df831b15ea 0x3d43b882ff031a 0x2e7404a8079030a) (w 0x104055808b0186 0x7cc008804700d6 0x4c2029c00f0046 0x7cc05580530bea))) (q (q (w 0x44023806b0082 0x189a023c00f0046 0x11c07e83db05de 0x3c06180230082) (w 0x42011c011007a 0x191402d40198032 0x44238800f0032 0x11ac0ca80948033)) (q (w 0x2d407b81dd0142 0x10600781f3173a 0x155c0fb81e11bc1 0x11c45ce84d30052) (w 0x30c00880410112 0x1b40084029801e 0x2a7c17240418186 0x6401480411b1a))))) (q (q (q (q (w 0x3c008802308e2 0x8e5bc87008033 0xa617c80a905fd 0x79a020cd6f037d) (w 0x68411280c30de2 0x52a023c00f0032 0xc5439180550226 0xbd40a540538602)) (q (w 0xe0413887f31ade 0x1c03880fd00a6 0x13fa029c0c3014e 0x9c40cd8d45005e) (w 0xd44014837f1b7a 0x36f40aa82f8805f 0x13fc034812f002a 0x30c055802f031e))) (q (q (w 0xdc13f8156802b 0x1fcc6b781e0805f 0x8c017c02f036e 0x541478ba71362) (w 0x14fc02380c300a6 0x3c0d080190022 0xd0c01087dc802b 0x30c0ca81e7017a)) (q (w 0x2d400f846b0172 0x8600781f3044a 0xc0432b82d90c11 0x8e1a8837d0052) (w 0x2aa016c02d0021 0xe02011c0c30046 0x7f418082ef129e 0x84061802d0046)))) (q (q (q (w 0x5600c800f002a 0x2d46de825d16a1 0x18142ea82668043 0x1e45d38ae1087a) (w 0xf740f080510006 0x84014828f0072 0xa7411280b501ee 0x3c00880150186)) (q (w 0x9c459540038032 0x49a010c35106fe 0x24741c8820d0a3a 0x1e45d38ae1087a) (w 0x2446a2814b0baa 0xf746b782f5067e 0xa3c01c80fd0352 0x29c32280210156))) (q (q (w 0x30c14e80190006 0xe0078011002a 0x181416e863d02bd 0x68c17d825d0192) (w 0x18407c80ed0636 0x4405a801f08d6 0x2b200cc00f03e6 0x640078011053a)) (q (w 0x35200fc0150006 0x101c2f085fb1552 0x311c6a2865b039a 0x55c0878d6f05de) (w 0xe407e81a907ba 0xc0f98019003e 0xe0078011002a 0xa00ac271143d))))))) (q (q (q (q (q (q (w 0x1b6c6a2401f811e 0x8e1bf82710043 0x9e17f8027027d 0x383c1ce887d1bfd) (w 0x6840df80670106 0x77c019800f173a 0xbec00a8d448053 0x6040c180f500f2)) (q (w 0x7c00ac0030282 0x1040134047801e 0x63c27f80970106 0x1060078003008e) (w 0xa470680070045 0x5045ce83db03c2 0x10407e801f0006 0x1e46c54023801e))) (q (q (w 0x1466b780298306 0x13fc0a5871d1a49 0x3d402881e10106 0x3f400f81410302) (w 0x3c02080230006 0x124c45481e480a3 0xa3c01180510686 0xc0a080110082)) (q (w 0xa7400a40238186 0x44007801f0046 0x3f41ee830e802b 0x7c01180150072) (w 0x11a00ac003001e 0x7e0618015005a 0x7e00f807b0005 0xbec0b7831b0ac1)))) (q (q (q (w 0x6040c180f500f2 0x1ec0f98141004e 0x5400f829d0032 0xe00780110006) (w 0x219c007c4930f31 0x165a008c03509aa 0x441ce8a8504c6 0x5600183b10c66)) (q (w 0x13fc1b48987015d 0xfc66082ea8033 0x35c39f8bcf127e 0xc31980350032) (w 0x244200fc0150762 0xf400f4023831e 0x77200ac0c3002a 0x7e1d88003021a))) (q (q (w 0x9e1be89471b99 0x1e43268d2b0359 0xc0a883f90b32 0x6ec3a28208805b) (w 0x4f42b088470572 0x4841ce802d03be 0x85c46d84fb0952 0xec40018163022e)) (q (w 0x80a016cbeb0612 0x1fd43e8838702f2 0x1f5201cc02d0ede 0x9c01c8809085e) (w 0x8c40ae822d006a 0x7c05c8015016a 0xe637886fe804f 0xe403188f909fd))))) (q (q (q (q (w 0x21411783090b96 0x5411280270092 0x32fc4f84027803e 0x34d407083e302e2) (w 0xe60c48bbf1a3e 0x2b2c11781df1b35 0xd0c22380390092 0x7c0028027000e)) (q (w 0x5411280030762 0x746a240058186 0xdf41bf830904e2 0x4bc0348560802b) (w 0x7c0c784fe803f 0x7a405785c5002a 0x2ac0b580c306a2 0x1e6a00ac003000a))) (q (q (w 0x4d404f40278b52 0x44676803e8073 0x5c1c88121073a 0xad40988d8d11a6) (w 0xec40018633038a 0x1fac43485ca8023 0x17c01a403f8e06 0x1cda020c3b10c66)) (q (w 0xfc02080d7112e 0x15c006805d138e 0x7a42e281df0022 0xf1c0198633006a) (w 0x1400a828f0006 0xb42a740118762 0x3734225822d0a96 0xdfc1c08869196e)))) (q (q (q (w 0x2d9c4238bd0805b 0x35140db8079003a 0x17140ef802d04e2 0x3102016c3b10006) (w 0xb9c176893f01ea 0xfe0db8271009e 0x234c01587151785 0x75c166802d007e)) (q (w 0x43414781c5056a 0xc2e28ac903be 0x9a015cadb0762 0x17c06b402782ba) (w 0xac01a8019004e 0xa3c00185c503be 0x4400283b1002a 0x362c01b8dbe8033))) (q (q (w 0x74c09e830b056a 0x5400180110032 0x77c02f4011800a 0xa3c00183b10b8a) (w 0x442238343002a 0x33406980388033 0xc5c04e82b5006e 0x62400c81d30616)) (q (w 0x1400a80030022 0x98c54240058186 0x2a12008c3bb150e 0x2d6a00acc650b16) (w 0x2b1c302801504c6 0x224c5904019816a 0x10243c7820d006a 0xf941fa840d072a)))))) (q (q (q (q (q (w 0x9740a885ff086e 0x3b4008801904be 0x2c423580f700c2 0xec41df81dd016a) (w 0x3372013c003000a 0xe0c3cb402b9b02 0xb742d88076805b 0x130423c832b0f1e)) (q (w 0x1e6a01bc0e700c6 0x1c9201ccc050bca 0xe640ee80b500ca 0xc2431683b10006) (w 0x25844b5403f800a 0x7743cd804180ca 0x11e1d880030732 0x11c01f80410fdd))) (q (q (w 0xac23580f7006e 0x1841e480ed016a 0xc1cc81dd000a 0x36bc3ea402b8762) (w 0xac03e803f006f 0xc2454c402b804e 0x16640888035005a 0xf24015803512a6)) (q (w 0xec4002800300c2 0x1062013c0f9004e 0xa7441f80810706 0x14013802b8686) (w 0xfe2e48002804f 0x18c005809b1b15 0x2e097801f00d2 0xe40058c0500f9)))) (q (q (q (w 0xec4001839906a2 0x744cf8d448017 0xf041a8803f0016 0x25ec6c5400b8006) (w 0x760cf801f020e 0x44201ccc050439 0xd400e80390066 0xf0405583510016)) (q (w 0x2e0138003000a 0x106193814709c5 0x101427280f505d1 0x1bea023c3091952) (w 0x11c3cb879b02ce 0x17bc1744047814a 0x13e26080d7127e 0x1f5438781670fdd))) (q (q (w 0x73c052804f008e 0xa3c02081d700ae 0x9c01f8399021e 0x141d8800b0006) (w 0xb9c0ef87f2808f 0xdc1848beb04e2 0xa3c01f804700fa 0x1e6a01bc0270016)) (q (w 0x1d4c3ce804780e6 0x35a027c0350ef6 0x5bc03c804f0ef6 0xd400183c103f2) (w 0x11c01a404f8066 0x35c023c79d0ea6 0x15c1ed81df00be 0xcc01a828f009e))))) (q (q (q (q (w 0x41c18482e8809f 0x13c01c8a5500a3 0xe601a828f0066 0xe408880510059) (w 0x2c1478037006a 0x140158027000a 0x2e04780058186 0x41c39b80130f35)) (q (w 0x1e9a009c0350302 0x9e01a8943008e 0xd2015c43b00f9 0xf1c31987551286) (w 0x50404b80830762 0x175c2958126806f 0xdc27f89430f46 0xc0198633006a))) (q (q (w 0xec400580050282 0x25c04181c48067 0xb1427f40378006 0xe646a28271006e) (w 0xa040c1803500f2 0x2c00281410006 0x22ba019c0330762 0x50401040378136)) (q (w 0x10e2010c0050016 0x11c436d8d8b1042 0x504010812d004e 0xc0058033000a) (w 0x34427140218762 0xd2013c30f01b2 0x140a080270502 0x1d32013c0210016)))) (q (q (q (w 0x1f45f587d50e3a 0xdc0fa80288073 0x332c01c80970106 0xcc010802704e2) (w 0x2c00281410006 0x67401e817a8043 0x1400183c71102 0x62a013c0210016)) (q (w 0x13fa014c1410b22 0xd0c0a080290bce 0xc01383b1021a 0xc3a013c021000a) (w 0x1da468f8ccb012e 0x140108027053a 0x354a002c0c30016 0x3ac1bd821f03de))) (q (q (w 0x2e001800502d6 0x1843b48ca90031 0xe7c56583010f66 0x55c0e180310272) (w 0xec448d858f048e 0x2c07580b501ee 0x258a00cc003000a 0x1e466583b70ed2)) (q (w 0x646c487f30352 0xc002800b01d6 0x129407840058186 0x2d44a680150cb6) (w 0x2e1d88003000a 0xb7406e863d0885 0x1294071801580ae 0x1e40c280f5179e)))))))) (q (q (q (q (q (q (w 0x11ac07680110016 0x2d400183b1129a 0xb6c32b400b800a 0x253423584e5002a) (w 0x1407680b50762 0xc0028db90006 0x370429a896a8023 0x6636380db0356)) (q (w 0x7240e3827506fd 0x21c276838b0dc6 0xc1400c8c8f1a4a 0x6ec02582eb0db2) (w 0xb40498181030a 0x3542508035023a 0x190c2bc858d0b6a 0x3b405c82b9044a))) (q (q (w 0x18f406480f50016 0xc1d8894d08d6 0xb746dc8005016a 0x3b402b80110192) (w 0xc1d8894d08d6 0x460ef8005016a 0x3c200ccbdb0059 0x6401a887b0b16)) (q (w 0x77c0088301094a 0xc1d8894d01ee 0x460058005016a 0x8b44298d2b0e3d) (w 0x8603180198462 0x6601080430031 0x11ac32b82db0146 0x1405a83b1129a)))) (q (q (q (w 0x62010c0790006 0x1e407b802117c6 0x8425280188043 0x2b2c1ce80790136) (w 0x2c008859718ca 0x141d881dd01ee 0x234a005c0b50006 0x47431e80d50d8e)) (q (w 0x39c02b801505ba 0x14840bb83f48023 0x47470280dd086e 0x39c00884a511a6) (w 0x6a008c0ed00ae 0x224c00986570c56 0x235c2a84015943e 0x1242fc843d086e))) (q (q (w 0x77407b8011002a 0x9c405a894d08d6 0x9742c78599141e 0x97c00285c90762) (w 0xba2008c0030016 0x184c0e4817f060a 0x64c29186b512d2 0x275c2ed81791a56)) (q (w 0x1f441f585d30446 0x8b46ec876f0fea 0x5613882250462 0x1c8a00cc0630519) (w 0x155c469802b035e 0x14fc13885f9087a 0x2b2c00a80490032 0x165c2cc839d0022))))) (q (q (q (q (w 0x774005825d0b1e 0xec44a6846b0572 0x2e05a8003000a 0xd41ce800f0059) (w 0x7d41df83990b2e 0x193a007c3b10006 0x39c03485370c7a 0xf468f8bbf107e)) (q (w 0x460c48057000a 0x8c403183830045 0xd0c0088143033a 0x11ac00781dd0016) (w 0xc00283b1129a 0x732005c08f016a 0x32e2007c24b1b1a 0x74007850f1b4e))) (q (q (w 0xd40f4800106a2 0xc005816b0b92 0x561648656801f 0x7a400e80ab0d12) (w 0xb5c264401982d6 0x2ac16684c88037 0x6e31e85390036 0x18f400d8ae71085)) (q (w 0x362c00c828d002e 0x75c0e781311b1a 0x172401a8449001e 0xc002816b03d2) (w 0xc9c486400f8016 0x3409780ab028e 0x1bea00bc3bb0196 0x3fc3d1879b125e)))) (q (q (q (w 0x1e8c139879a8033 0x122403c8185020e 0x9c4128817511ae 0x2ac147805d0032) (w 0xd41d881e9003a 0x94461987f28037 0x35c23c8bcf02ea 0xa3c066801b0e7e)) (q (w 0x21fc006801d0156 0x5c01a83b103d2 0x240058003000a 0xd440f84017801e) (w 0x2ac14780188037 0x666a280790036 0x362c196858b0075 0x61409b8bce8037))) (q (q (w 0x51c066801b00f2 0x9c412781b30156 0xd402e80090032 0xec40f4800d007e) (w 0x6600180050016 0x351400ec07900e9 0x9c400e801a8043 0x11401f80190042)) (q (w 0x7a443f800d00ba 0xc00280170762 0x5e00780090016 0x2ac00cc2d1113d) (w 0x14007801700ae 0x267c0cd400f8016 0xb2000c00106a2 0x2b2c0ef801780be)))))) (q (q (q (q (q (w 0xa3c19384e3006a 0x3409780ab028e 0xc1d881e90002 0x34e2000c00f0016) (w 0x92c3a485350a96 0x33341b881cd049e 0xc002889306a2 0x220c0808c8e8037)) (q (w 0x92c03c8183009a 0xd44666801b001a 0x104055401b9126 0x7a4000801b003b) (w 0x3c00580030762 0x1c545e181848047 0x734125874900f2 0xc046dc402786e2))) (q (q (w 0x93c3f9837d10f6 0xd440138009001a 0x1400183b103d2 0x3c0058023003a) (w 0x93c01040098002 0x2b2c2b080ab0036 0x7a400780010012 0x600580030762)) (q (w 0x4006c28f002d 0x2401a8acb03be 0x600780030762 0x6405582cf0029) (w 0x600580050002 0x22bc01a810712f5 0x25c04185c90eaa 0x8aa004c0010006)))) (q (q (q (w 0x172401a80131286 0x40a080030012 0xfac567842c8013 0x20c0c581bf0bee) (w 0x8ca007c003012e 0xc0c4b985d70dea 0x2cc41bf838118de 0x1e46a2817304e2)) (q (w 0x117403e82390306 0x15e41d881e9001e 0x240a080030c86 0x3e002800b0002) (w 0x4e449894b10a9 0x138c0a280991909 0x60407a80fb0026 0x1f44a180350282))) (q (q (w 0x24007807f0282 0x2a5a000c0050002 0x260fa8d8b02d6 0x3e02e885103d9) (w 0x3e007803d107d 0x7c006c00d0155 0x3492009c34303be 0x2b2c00980158706)) (q (w 0x1c1d881e9001e 0x2c00480010686 0x164469240138006 0x4c0a0800f0052) (w 0x240008343000e 0x162007c0030016 0x7545df883f00de 0x624008803d1102))))) (q (q (q (q (w 0xd0c034800c8023 0x1c0088acb03be 0x4400a80030762 0x40078343000e) (w 0x1e001800b0012 0x1a141918b0f0cad 0x3c003807f1a3e 0x2c00480010312)) (q (w 0x60618003000a 0x48c0a380d1061d 0x5bc255810b13ba 0x15d44b88c731a92) (w 0x30c1d883fb0332 0x9456340078006 0x42d7800703ae 0x6d2000c003000a))) (q (q (w 0x94407783c3016e 0x70c017810f07b6 0xee419081db05fe 0xec46c78a0f048e) (w 0xf7c05080c30fe6 0x1407581a30636 0x612003c0010006 0x4bc0458063034a)) (q (w 0x1c07a81a70156 0x2840f980790642 0x3ac0d1831b07be 0x1e0008003000a) (w 0xc0400386850701 0x2843f982710642 0x140d1831b07be 0x1e000800301d6)))) (q (q (w 0xc8436d8601177d 0xc6c1ef80070282 0x407580050346 0x1a140c140098006) (w 0xc8400381410012 0x68c18d83df00f2 0xc00080eb000a 0x1c6a48574800f)) (q (w 0xc6c1ef80a10fe6 0x407581f30346 0x3000a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h23 h31 h32 h45 h53 h55 h59 h61 h62 h79 h95 h96 h97 h108 h117 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u109 := (R u45 Z2276 45)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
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
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4154,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),(R u34 Z1917 34),(R (R Z2906 u119 119) u128 128)⟩,⟨Z307,Z1212,Z2056,Z3328⟩,⟨(R u15 Z525 15),Z1394,Z2240,Z3907⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4022 u23 23)⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1012 82),Z1962,Z2946⟩,⟨Z380,Z1259,Z2100,Z3524⟩,⟨(R Z564 u79 79),Z1430,(R u45 Z2331 45),Z3929⟩,⟨(R u32 Z791 32),Z1752,Z2655,Z4044⟩⟩,⟨⟨Z186,(R u18 Z1087 18),Z2014,(R Z3016 u126 126)⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),(R u98 Z2152 98),Z3642⟩,⟨Z618,(R u125 Z1480 125),Z2446,Z3952⟩,⟨(R u82 (R u65 Z862 65) 82),Z1792,Z2696,Z4095⟩⟩,⟨⟨(R u65 Z232 65),Z1161,Z2033,(R (R u125 (R (R Z3175 u109 109) u117 117) 125) u126 126)⟩,⟨Z486,Z1343,(R (R Z2218 u108 108) u111 111),Z3794⟩,⟨(R (R Z670 u79 79) u109 109),(R u62 Z1510 62),(R (R Z2537 u97 97) u117 117),Z3996⟩,⟨Z926,(R u98 Z1841 98),Z2795,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4163,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z982 18),(R u98 Z1936 98),(R Z2911 u128 128)⟩,⟨(R Z323 u23 23),Z1224,Z2063,Z3424⟩,⟨Z536,(R u32 Z1401 32),Z2245,Z3912⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),Z2624,(R Z4027 u23 23)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1044 u23 23),(R (R (R Z1982 u47 47) u55 55) u167 167),(R Z2962 u123 123)⟩,⟨Z398,Z1265,(R (R Z2115 u97 97) u109 109),Z3553⟩,⟨(R Z590 u140 140),(R Z1442 u96 96),(R u62 (R u45 Z2337 45) 62),Z3934⟩,⟨Z814,Z1765,Z2670,Z4051⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1103 82),Z2018,Z3091⟩,⟨(R u65 Z434 65),(R u82 Z1316 82),(R Z2166 u108 108),Z3691⟩,⟨(R u45 (R u15 Z622 15) 45),(R u125 Z1491 125),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3957⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R u53 Z2710 53),Z4105⟩⟩,⟨⟨(R u65 Z239 65),(R Z1178 u119 119),Z2041,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z497,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2224,Z3849⟩,⟨Z703,(R u62 (R u32 Z1516 32) 62),(R u34 (R u18 Z2551 18) 34),Z4004⟩,⟨Z949,(R u53 (R u45 Z1860 45) 53),Z2859,Z4135⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z998 82),(R u98 Z1943 98),Z2922⟩,⟨Z333,Z1236,(R u45 Z2070 45),Z3493⟩,⟨Z547,(R u32 Z1411 32),(R u45 Z2285 45),Z3918⟩,⟨(R u15 Z781 15),(R u98 Z1736 98),(R Z2643 u119 119),(R Z4032 u23 23)⟩⟩,⟨⟨(R u65 Z129 65),Z1063,Z1991,(R u62 Z2972 62)⟩,⟨Z402,Z1277,(R u34 Z2122 34),Z3582⟩,⟨Z599,Z1447,(R u62 Z2345 62),Z3941⟩,⟨(R (R Z824 u79 79) u96 96),Z1770,Z2679,Z4057⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1114 82),Z2025,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),Z2179,Z3706⟩,⟨(R u15 Z632 15),Z1500,(R (R (R Z2482 u108 108) u111 111) u128 128),(R Z3982 u23 23)⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R (R (R (R u53 Z2724 53) u55 55) u61 61) u181 181),Z4110⟩⟩,⟨⟨Z277,Z1182,Z2045,Z3317⟩,⟨(R Z510 u66 66),Z1370,Z2229,Z3895⟩,⟨Z720,(R (R Z1552 u96 96) u126 126),(R u98 (R u82 Z2577 82) 98),Z4010⟩,⟨Z960,Z1882,Z2878,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1008 82),(R u98 Z1950 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R Z347 u79 79),Z1248,(R u45 Z2083 45),Z3500⟩,⟨(R Z559 u79 79),Z1423,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3923⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 Z1742 98),Z2647,Z4039⟩⟩,⟨⟨Z175,Z1076,(R (R Z2009 u111 111) u119 119),Z2994⟩,⟨Z406,Z1288,(R u34 Z2134 34),Z3635⟩,⟨(R Z614 u108 108),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2378 u109 109) u126 126),Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),Z1781,Z2690,Z4062⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1121 82),Z2029,(R (R Z3121 u108 108) u123 123)⟩,⟨(R u65 Z450 65),(R u82 Z1332 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3765⟩,⟨Z652,(R u62 (R u32 Z1504 32) 62),(R (R Z2487 u108 108) u128 128),Z3986⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),(R u62 (R u53 Z2761 53) 62),Z4116⟩⟩,⟨⟨Z300,(R u32 Z1200 32),Z2052,Z3323⟩,⟨(R u15 Z517 15),(R (R Z1389 u95 95) u123 123),Z2233,(R Z3900 u23 23)⟩,⟨(R u15 Z725 15),(R u32 Z1623 32),Z2594,Z4014⟩,⟨Z966,(R u34 Z1906 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4155,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128)⟩,⟨(R u15 Z309 15),Z1214,Z2057,Z3375⟩,⟨(R u15 Z529 15),(R u32 Z1395 32),Z2241,Z3909⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z4023 u23 23)⟩⟩,⟨⟨(R u65 Z116 65),Z1021,Z1965,Z2948⟩,⟨Z384,Z1260,Z2106,Z3525⟩,⟨Z565,Z1436,(R u62 (R u45 Z2332 45) 62),Z3931⟩,⟨(R u32 Z793 32),Z1754,Z2656,Z4046⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1089 18),Z2015,Z3071⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),(R u98 Z2160 98),Z3644⟩,⟨(R u15 Z619 15),Z1481,Z2448,Z3953⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1794 u97 97),Z2697,Z4097⟩⟩,⟨⟨(R u65 Z233 65),Z1167,Z2034,(R u62 Z3194 62)⟩,⟨Z488,Z1344,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3800⟩,⟨(R Z694 u142 142),(R u32 Z1512 32),(R Z2538 u97 97),Z3999⟩,⟨Z937,(R Z1850 u108 108),(R (R Z2800 u117 117) u126 126),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4165,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z983 18),(R u98 Z1937 98),Z2912⟩,⟨Z329,Z1227,Z2064,Z3488⟩,⟨Z541,Z1403,Z2247,Z3914⟩,⟨(R u15 Z778 15),(R u34 Z1719 34),Z2630,(R Z4028 u23 23)⟩⟩,⟨⟨(R u65 Z126 65),Z1051,(R (R (R Z1983 u47 47) u55 55) u167 167),Z2965⟩,⟨Z399,Z1267,(R (R Z2116 u97 97) u109 109),Z3559⟩,⟨Z593,(R Z1443 u96 96),(R u62 (R u45 Z2339 45) 62),Z3936⟩,⟨Z816,Z1766,Z2671,Z4053⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1107 82),Z2019,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z437 65),(R u82 Z1319 82),Z2170,Z3692⟩,⟨(R u45 Z628 45),(R u125 Z1492 125),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3958⟩,⟨(R u82 Z901 82),(R u34 Z1800 34),(R u53 Z2719 53),Z4106⟩⟩,⟨⟨Z244,(R (R Z1179 u95 95) u119 119),Z2042,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨Z498,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2226,Z3854⟩,⟨Z715,Z1532,(R u34 (R u18 Z2557 18) 34),Z4005⟩,⟨Z950,(R u53 (R u45 Z1866 45) 53),Z2871,Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z999 82),(R u98 Z1944 98),Z2932⟩,⟨Z336,Z1239,(R u45 Z2076 45),Z3495⟩,⟨Z548,(R u32 Z1412 32),(R u45 Z2294 45),Z3920⟩,⟨(R u15 Z782 15),(R u98 Z1737 98),(R Z2644 u123 123),Z4034⟩⟩,⟨⟨(R u65 Z130 65),(R Z1071 u117 117),(R (R Z2005 u111 111) u119 119),(R u62 Z2977 62)⟩,⟨Z403,Z1282,(R u34 Z2125 34),Z3613⟩,⟨Z608,Z1455,Z2368,Z3942⟩,⟨(R (R Z827 u79 79) u96 96),Z1777,Z2680,Z4058⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1115 82),Z2026,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R u65 Z446 65),(R u82 Z1328 82),Z2185,Z3726⟩,⟨(R u45 (R u15 Z633 15) 45),(R u32 Z1501 32),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3983⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R (R (R (R u53 Z2726 53) u55 55) u61 61) u181 181),Z4111⟩⟩,⟨⟨Z287,(R u32 Z1196 32),Z2046,Z3318⟩,⟨(R Z511 u66 66),Z1375,Z2230,Z3896⟩,⟨Z721,(R u32 Z1617 32),(R u98 (R u82 Z2583 82) 98),Z4011⟩,⟨Z961,(R (R (R Z1899 u97 97) u109 109) u117 117),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1009 82),Z1955,(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R Z348 u79 79),Z1251,Z2088,Z3505⟩,⟨(R Z560 u79 79),Z1424,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3924⟩,⟨(R u15 Z786 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2652,Z4041⟩⟩,⟨⟨Z176,(R u18 Z1077 18),(R (R Z2010 u111 111) u119 119),Z2995⟩,⟨(R u1 Z411 1),(R u18 Z1290 18),(R u34 Z2137 34),Z3637⟩,⟨(R Z615 u108 108),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2379 u109 109) u126 126),Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),Z1789,Z2691,Z4063⟩⟩,⟨⟨(R u65 Z226 65),Z1126,Z2030,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R u65 Z452 65),(R u82 Z1334 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3773⟩,⟨(R (R Z666 u79 79) u109 109),Z1506,Z2488,Z3993⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),(R u62 (R u53 Z2762 53) 62),Z4117⟩⟩,⟨⟨(R u15 Z302 15),(R u32 Z1202 32),Z2053,Z3324⟩,⟨(R u15 Z518 15),(R (R Z1390 u95 95) u123 123),Z2235,Z3901⟩,⟨(R u15 Z726 15),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2597,(R Z4017 u23 23)⟩,⟨Z967,(R u34 Z1910 34),Z2897,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),(R u34 Z1924 34),(R (R Z2909 u119 119) u128 128)⟩,⟨(R u15 Z315 15),Z1215,Z2059,Z3385⟩,⟨(R u15 Z530 15),(R u32 Z1399 32),Z2242,Z3910⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z4025 u23 23)⟩⟩,⟨⟨(R u65 Z117 65),Z1023,Z1971,(R u125 Z2955 125)⟩,⟨Z391,Z1262,(R (R Z2111 u97 97) u109 109),Z3545⟩,⟨Z575,Z1440,(R u45 Z2333 45),Z3932⟩,⟨(R u32 Z796 32),Z1763,Z2664,Z4047⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1094 18),Z2016,Z3085⟩,⟨(R u1 Z424 1),(R u18 Z1305 18),(R u98 Z2161 98),Z3651⟩,⟨(R u15 Z620 15),(R u125 Z1482 125),Z2453,Z3954⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1795 u97 97),Z2699,Z4099⟩⟩,⟨⟨(R u65 Z237 65),(R Z1176 u95 95),Z2039,(R u62 Z3195 62)⟩,⟨Z489,Z1355,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3823⟩,⟨(R Z695 u142 142),(R u62 (R u32 Z1513 32) 62),(R (R Z2539 u97 97) u117 117),Z4000⟩,⟨(R Z940 u23 23),Z1852,(R (R Z2801 u117 117) u126 126),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z985 18),(R u98 Z1938 98),Z2920⟩,⟨Z330,(R Z1234 u96 96),(R u45 Z2065 45),Z3489⟩,⟨Z542,(R u32 Z1406 32),(R u45 Z2281 45),Z3915⟩,⟨(R u15 Z779 15),(R u34 (R Z1729 u2 2) 34),(R (R Z2641 u119 119) u123 123),(R Z4030 u23 23)⟩⟩,⟨⟨(R u65 Z127 65),Z1052,(R (R (R Z1984 u47 47) u55 55) u167 167),(R u62 Z2966 62)⟩,⟨Z400,Z1273,Z2117,Z3560⟩,⟨Z594,(R Z1445 u96 96),(R u62 Z2341 62),Z3937⟩,⟨Z818,Z1768,Z2673,Z4054⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1109 82),Z2020,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z440 65),(R u82 Z1322 82),Z2172,Z3697⟩,⟨(R u15 Z630 15),(R u125 Z1493 125),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3959⟩,⟨(R u82 Z902 82),(R u34 Z1801 34),(R (R (R (R u53 Z2721 53) u55 55) u61 61) u181 181),Z4107⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1180 u95 95) u119 119),Z2043,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨Z501,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2227,Z3866⟩,⟨Z718,Z1534,(R u34 (R u18 Z2560 18) 34),Z4006⟩,⟨Z951,(R u45 Z1867 45),Z2872,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1000 82),(R u98 Z1948 98),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z342,Z1242,(R u45 Z2077 45),Z3496⟩,⟨Z554,(R u32 Z1413 32),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3921⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z4036⟩⟩,⟨⟨Z139,(R Z1072 u117 117),(R Z2007 u119 119),(R u62 Z2978 62)⟩,⟨Z404,Z1285,(R u34 Z2128 34),Z3632⟩,⟨Z612,Z1464,Z2370,(R Z3943 u23 23)⟩,⟨(R (R Z828 u79 79) u96 96),Z1778,Z2681,Z4059⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1119 82),Z2027,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z447 65),(R u82 Z1329 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3732⟩,⟨(R u45 (R u15 Z634 15) 45),(R u32 Z1502 32),(R (R Z2485 u111 111) u128 128),Z3984⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),Z2753,Z4112⟩⟩,⟨⟨Z288,(R u32 Z1197 32),Z2047,Z3319⟩,⟨Z512,Z1381,Z2231,Z3898⟩,⟨Z722,(R u32 Z1618 32),(R u98 (R u82 Z2586 82) 98),Z4012⟩,⟨Z962,(R (R (R Z1903 u97 97) u109 109) u117 117),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1010 82),Z1958,(R u125 Z2943 125)⟩,⟨Z353,Z1254,Z2093,Z3517⟩,⟨(R Z561 u79 79),Z1428,Z2329,Z3926⟩,⟨(R u32 (R u15 Z787 15) 32),Z1746,Z2653,Z4042⟩⟩,⟨⟨Z184,(R u18 Z1081 18),Z2011,Z3007⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),(R u98 Z2148 98),Z3639⟩,⟨(R Z616 u108 108),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2380 u109 109) u126 126),Z3949⟩,⟨(R u18 (R u1 Z840 1) 18),Z1790,Z2692,Z4081⟩⟩,⟨⟨(R u65 Z227 65),Z1156,Z2031,(R (R Z3123 u108 108) u128 128)⟩,⟨Z455,Z1337,Z2211,Z3774⟩,⟨(R (R Z667 u79 79) u109 109),(R u62 Z1507 62),(R u53 Z2499 53),Z3994⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),(R u62 Z2767 62),Z4118⟩⟩,⟨⟨Z304,(R Z1205 u23 23),Z2054,Z3325⟩,⟨(R u15 Z519 15),(R (R Z1392 u95 95) u123 123),Z2236,Z3902⟩,⟨(R u15 Z729 15),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2604,(R Z4018 u23 23)⟩,⟨Z969,(R u34 Z1911 34),Z2898,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4162,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128)⟩,⟨(R u15 Z318 15),Z1218,Z2060,Z3415⟩,⟨(R u15 Z531 15),(R u32 Z1400 32),Z2243,Z3911⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 (R u1 Z1668 1) 34),Z2623,(R Z4026 u23 23)⟩⟩,⟨⟨(R u65 Z118 65),(R u53 Z1032 53),(R (R (R Z1979 u47 47) u55 55) u167 167),(R u125 Z2956 125)⟩,⟨Z395,Z1264,(R (R Z2112 u97 97) u109 109),Z3546⟩,⟨(R Z588 u140 140),(R Z1441 u96 96),(R u62 (R u45 Z2335 45) 62),Z3933⟩,⟨(R u32 Z797 32),Z1764,Z2665,Z4048⟩⟩,⟨⟨Z194,(R u18 Z1095 18),Z2017,Z3087⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),(R u98 Z2163 98),Z3690⟩,⟨(R u15 Z621 15),Z1490,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3955⟩,⟨(R u18 Z890 18),(R Z1796 u97 97),(R u53 Z2706 53),Z4103⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1177 u95 95) u119 119),Z2040,(R u62 Z3197 62)⟩,⟨Z491,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2222 u111 111) u123 123),Z3848⟩,⟨Z702,(R u62 (R u32 Z1515 32) 62),Z2541,Z4002⟩,⟨Z948,(R u45 Z1854 45),(R (R Z2804 u117 117) u126 126),Z4134⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z997 82),(R u98 Z1942 98),Z2921⟩,⟨Z332,Z1235,Z2067,Z3491⟩,⟨Z546,(R u32 Z1407 32),(R u45 Z2283 45),Z3916⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),(R Z4031 u23 23)⟩⟩,⟨⟨(R u65 Z128 65),Z1057,Z1985,(R u62 Z2971 62)⟩,⟨Z401,Z1274,(R u34 Z2119 34),Z3561⟩,⟨Z597,(R Z1446 u96 96),(R u62 Z2343 62),Z3938⟩,⟨Z821,Z1769,Z2678,Z4056⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1113 82),Z2021,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),Z2174,Z3703⟩,⟨(R u45 (R u15 Z631 15) 45),(R Z1494 u95 95),Z2476,(R Z3981 u23 23)⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),(R (R (R (R u53 Z2722 53) u55 55) u61 61) u181 181),Z4108⟩⟩,⟨⟨Z275,(R (R Z1181 u95 95) u119 119),Z2044,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨(R Z509 u66 66),Z1369,Z2228,Z3868⟩,⟨Z719,(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2561 18) 34),Z4009⟩,⟨Z952,(R u53 (R u45 Z1872 45) 53),Z2875,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1007 82),(R u98 Z1949 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z345,Z1247,Z2080,Z3498⟩,⟨Z558,Z1418,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R Z3922 u23 23)⟩,⟨(R u15 Z784 15),(R u98 Z1740 98),(R (R Z2646 u119 119) u123 123),Z4038⟩⟩,⟨⟨Z172,(R Z1074 u117 117),(R (R Z2008 u111 111) u119 119),Z2989⟩,⟨Z405,Z1286,(R u34 Z2131 34),Z3633⟩,⟨(R Z613 u108 108),(R (R Z1468 u31 31) u157 157),(R (R Z2376 u109 109) u126 126),Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,Z2682,Z4061⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1120 82),Z2028,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R u65 Z449 65),(R u82 Z1331 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3756⟩,⟨Z650,(R u32 Z1503 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3985⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R u62 (R u53 Z2755 53) 62),Z4115⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1199 32),Z2051,Z3321⟩,⟨(R u15 Z513 15),(R Z1388 u95 95),Z2232,Z3899⟩,⟨Z723,(R u32 Z1620 32),(R u98 (R u82 Z2587 82) 98),Z4013⟩,⟨Z964,Z1905,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1011 82),Z1959,(R u125 Z2944 125)⟩,⟨Z356,Z1256,Z2094,Z3521⟩,⟨(R Z563 u79 79),Z1429,(R u45 Z2330 45),Z3928⟩,⟨(R u32 Z789 32),Z1751,Z2654,Z4043⟩⟩,⟨⟨Z185,(R u18 Z1083 18),Z2013,(R Z3012 u126 126)⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),(R u98 Z2151 98),Z3641⟩,⟨(R Z617 u108 108),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2435,Z3950⟩,⟨(R u82 (R u65 Z859 65) 82),Z1791,Z2693,Z4088⟩⟩,⟨⟨(R u65 Z231 65),Z1158,Z2032,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R Z483 u2 2),Z1341,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3793⟩,⟨(R (R Z668 u79 79) u109 109),(R u62 Z1509 62),Z2512,Z3995⟩,⟨Z917,(R u98 Z1838 98),(R u62 Z2768 62),Z4120⟩⟩,⟨⟨(R u15 Z305 15),Z1211,Z2055,Z3327⟩,⟨(R u15 Z524 15),(R (R Z1393 u95 95) u123 123),Z2239,Z3906⟩,⟨(R u15 Z735 15),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4020 u23 23)⟩,⟨Z970,(R u34 Z1916 34),Z2904,Z4150⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
