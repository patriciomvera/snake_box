import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2494784 : Store4 := (node (node (node (node (node (lf 90119) (lf 8633913990596238000266) (lf 66526426882133) (lf 3342697)) (node (lf 3154255887) (lf 1126002723126591642) (lf 6510313552) (lf 15033172003)) (node (lf 1677910023) (lf 113263389532298) (lf 9150666052578913616040) (lf 15369683030)) (node (lf 319523) (lf 123709085573265) (lf 8121122904) (lf 319523))) (node (node (lf 2617434119) (lf 385065) (lf 123709622509781) (lf 117657408552976)) (node (lf 113811198697607) (lf 47834058006599) (lf 106993846205060452603936802) (lf 113261375242286)) (node (lf 819738705199775878) (lf 15906480269) (lf 1126029664987136170) (lf 16108003440)) (node (lf 1482925) (lf 712787) (lf 3227907) (lf 1482925))) (node (node (lf 110511187435657) (lf 1482901) (lf 8265118743802991411352) (lf 117657945423896)) (node (lf 936836693155233932) (lf 127007486173319) (lf 57181517430822) (lf 126456051843126)) (node (lf 7969714099905612644488) (lf 122609439694991) (lf 1067481769849749676) (lf 7969714099905612644488)) (node (lf 100617059360903) (lf 16443416787) (lf 3309867) (lf 100617059360903))) (node (node (lf 13624270987) (lf 16711606441) (lf 6510321749) (lf 1278053)) (node (lf 12013756563) (lf 14564335817) (lf 66527500754985) (lf 15033172035)) (node (lf 990879889489084556) (lf 62127843434513) (lf 7785431122) (lf 990879889489084556)) (node (lf 1908905) (lf 47834259308566) (lf 3342663) (lf 1908905)))) (node (node (node (lf 1138823) (lf 129753983303820) (lf 53332287348761) (lf 3252619)) (node (lf 43433863536651) (lf 811075) (lf 123710025212065) (lf 1876131)) (node (lf 3691175955) (lf 6241755211) (lf 58830516477995) (lf 136353804124246)) (node (lf 1368227) (lf 132505178579089) (lf 16712016089) (lf 1368227))) (node (node (lf 10134560903) (lf 925737) (lf 136904298930391) (lf 126453501706256)) (node (lf 927837190414786694) (lf 47834057990151) (lf 827491) (lf 15369355310)) (node (lf 963870385950048390) (lf 44535523106831) (lf 1941613) (lf 131956831289446)) (node (lf 1368103) (lf 14363033811) (lf 3350935) (lf 1368103))) (node (node (lf 1138699) (lf 3691397158) (lf 6241738779) (lf 126454038577176)) (node (lf 1812111379) (lf 1035945575462789254) (lf 128108608413863) (lf 1523779)) (node (lf 102814874558611) (lf 999913480378728590) (lf 7584194665) (lf 102814874558611)) (node (lf 6715398561535624495238) (lf 16443482325) (lf 3277107) (lf 6715398561535624495238))) (node (node (lf 86321394720907) (lf 100067639099544) (lf 123160135106764) (lf 16644276344)) (node (lf 86321931657363) (lf 15638012041) (lf 108807751488355205353373736) (lf 16107044931)) (node (lf 213014) (lf 53331750363153) (lf 2007157) (lf 213014)) (node (lf 1342097980609806346) (lf 122610110881943) (lf 3211601) (lf 1342097980609806346)))) (node (node (node (lf 1335435) (lf 3154436111) (lf 66526963769429) (lf 10470162448)) (node (lf 5301985295) (lf 1679561) (lf 123709890896033) (lf 15704809578)) (node (lf 5838921751) (lf 14027432139) (lf 58830449360938) (lf 128657893703776)) (node (lf 335907) (lf 132506252353681) (lf 7852630109) (lf 335907))) (node (node (lf 11208351879) (lf 3691405331) (lf 136903762043033) (lf 10470227992)) (node (lf 114908697059469) (lf 98531217785703672605851654) (lf 1876195) (lf 136351119769646)) (node (lf 10268893333) (lf 43985767284750) (lf 7584194637) (lf 136355548954736)) (node (lf 56628003266567) (lf 1744981) (lf 3260709) (lf 56628003266567))) (node (node (lf 2885902347) (lf 12282388647) (lf 6174621722) (lf 1277987)) (node (lf 3422773267) (lf 7047028807) (lf 1044962122311188646) (lf 1523813)) (node (lf 121506840682651) (lf 53331750412365) (lf 132507057856721) (lf 121506840682651)) (node (lf 335911) (lf 1761367) (lf 3178821) (lf 335911))) (node (node (lf 112710479126669) (lf 136351522816152) (lf 15101321431) (lf 12215148598)) (node (lf 99516339658901) (lf 7181279307) (lf 136904835915977) (lf 13825253454)) (node (lf 88521223381137) (lf 101553901283135817486237712) (lf 8121131093) (lf 88521223381137)) (node (lf 129204361732267) (lf 999917878962176198) (lf 3211609) (lf 129204361732267)))) (node (node (node (lf 1006706695) (lf 11745444006) (lf 53332287234073) (lf 100065222246416)) (node (lf 96216999387271) (lf 1876173) (lf 1013431976446263456) (lf 16644333688)) (node (lf 118207768879239) (lf 14832771277) (lf 130307900137643) (lf 15436914790)) (node (lf 1482915) (lf 8855446076609772716176) (lf 2048222) (lf 1482915))) (node (node (lf 13356032135) (lf 102816619585683) (lf 136904298930377) (lf 100065759117336)) (node (lf 114909770817677) (lf 113812943986823) (lf 1892455) (lf 117659958689846)) (node (lf 10268876937) (lf 122609573945543) (lf 130307900154029) (lf 10268876937)) (node (lf 100617059377319) (lf 7852466261) (lf 3260711) (lf 100617059377319))) (node (node (lf 11476770955) (lf 100617260679318) (lf 6510321741) (lf 1278019)) (node (lf 12013707411) (lf 14027399367) (lf 66528037642343) (lf 16107651184)) (node (lf 121506572181645) (lf 62127843434569) (lf 16175136976) (lf 121506572181645)) (node (lf 1384615) (lf 47834326425623) (lf 3293509) (lf 1384615))) (node (node (lf 918828892453707914) (lf 102816283967642) (lf 1843297) (lf 13825064995)) (node (lf 954862087250813074) (lf 99740291179273090748661770) (lf 132506789159081) (lf 131955220676686)) (node (lf 88521156264080) (lf 123709085573321) (lf 2039929) (lf 88521156264080)) (node (lf 129205167055019) (lf 999917878962077846) (lf 3342691) (lf 129205167055019))))) (node (node (node (node (lf 548871) (lf 11611234445) (lf 48934106603545) (lf 3178861)) (node (lf 5301739535) (lf 581699) (lf 6510280784) (lf 15033720928)) (node (lf 3691192343) (lf 128656552321162) (lf 1925227) (lf 126458199326806)) (node (lf 352291) (lf 132505178595473) (lf 8121024600) (lf 352291))) (node (node (lf 4764917767) (lf 385041) (lf 136903762043093) (lf 123154966773776)) (node (lf 783705509597364358) (lf 56630151028807) (lf 126459139874978) (lf 117659421818926)) (node (lf 963853893275631750) (lf 1695823) (lf 1062978719843958954) (lf 16643981413)) (node (lf 1876141) (lf 5839151123) (lf 3260675) (lf 1876141))) (node (node (lf 756688309946753158) (lf 2007221) (lf 9150562459341049888920) (lf 123155503644696)) (node (lf 936836693155233928) (lf 127008023044231) (lf 56631426072614) (lf 128655075131446)) (node (lf 1269787) (lf 122609439662223) (lf 1080994217999302828) (lf 1269787)) (node (lf 127005875364007) (lf 14295916693) (lf 3326251) (lf 127005875364007))) (node (node (lf 11476885643) (lf 16711606425) (lf 6510321741) (lf 15436316774)) (node (lf 14161240211) (lf 15638077641) (lf 66528037642313) (lf 1876035)) (node (lf 990878240020267148) (lf 62128917192781) (lf 7785431090) (lf 990878240020267148)) (node (lf 15637749897) (lf 122610110882003) (lf 3162443) (lf 15637749897)))) (node (node (node (lf 1204359) (lf 1433647) (lf 66526426882121) (lf 3187075)) (node (lf 3154239495) (lf 598083) (lf 123710025179345) (lf 15435874339)) (node (lf 5838659603) (lf 6241787981) (lf 59380809351242) (lf 15033213024)) (node (lf 1400995) (lf 132506252353737) (lf 136905574121688) (lf 1400995))) (node (node (lf 11208302727) (lf 925713) (lf 123709622509721) (lf 128652524994576)) (node (lf 1187857) (lf 56630151012359) (lf 860261) (lf 126455514972206)) (node (lf 1253401) (lf 43435743043599) (lf 7584194667) (lf 136354877866086)) (node (lf 56628003282983) (lf 117661972979858) (lf 3244303) (lf 56628003282983))) (node (node (lf 1812062219) (lf 3691397142) (lf 5570650139) (lf 128653061865496)) (node (lf 1812127763) (lf 1646665) (lf 127008828350631) (lf 13825949774)) (node (lf 102814874558603) (lf 999913480378695822) (lf 7584194641) (lf 102814874558603)) (node (lf 8486285992611741450374) (lf 14832803989) (lf 3309875) (lf 8486285992611741450374))) (node (node (lf 95117487743115) (lf 136351657132200) (lf 123160135106716) (lf 11677319203)) (node (lf 117108257235091) (lf 8560262142083443769480) (lf 136905372803303) (lf 16643981379)) (node (lf 213006) (lf 62128917192721) (lf 991349) (lf 213006)) (node (lf 1342130965958639626) (lf 119311441649815) (lf 3244369) (lf 1342130965958639626)))) (node (node (node (lf 1335443) (lf 25841342136334) (lf 53332287332377) (lf 9663963152)) (node (lf 81605370723237347941498886) (lf 1745097) (lf 1013431976714764496) (lf 16107044899)) (node (lf 100615582834835) (lf 14832738507) (lf 130307900334251) (lf 131956428636256)) (node (lf 160535408869410) (lf 8855446076609906966728) (lf 958573) (lf 160535408869410))) (node (node (lf 13355835527) (lf 1378131176212152338) (lf 136904298930389) (lf 10200834072)) (node (lf 88520417992841) (lf 98531217821732469624815622) (lf 1908965) (lf 12483739702)) (node (lf 10805780631) (lf 43435675926542) (lf 13429734148749317144652) (lf 10805780631)) (node (lf 56628540137479) (lf 5973385299) (lf 3309861) (lf 56628540137479))) (node (node (lf 5033385995) (lf 12282388631) (lf 5503533082) (lf 11678220334)) (node (lf 5570256915) (lf 5973352521) (lf 127558852591782) (lf 1876154)) (node (lf 86322065875085) (lf 62127843434573) (lf 132506990739664) (lf 86322065875085)) (node (lf 7046766631) (lf 48934106587207) (lf 3195205) (lf 7046766631))) (node (node (lf 112711552868493) (lf 102816351084699) (lf 15101321423) (lf 1523747)) (node (lf 117108525703317) (lf 7181295691) (lf 136904835915945) (lf 15369617486)) (node (lf 123705863938201) (lf 123709085573325) (lf 136905641074869) (lf 123705863938201)) (node (lf 102815948431499) (lf 8191327264458147414166) (lf 3342681) (lf 102815948431499)))) (node (node (node (lf 1543626759) (lf 11745443982) (lf 66526963769369) (lf 12483428368)) (node (lf 113809185431687) (lf 1876181) (lf 1013430876934635680) (lf 100067235512366)) (node (lf 118209782161559) (lf 15906513101) (lf 129207851638955) (lf 15704342629)) (node (lf 1417385) (lf 1728595) (lf 3162371) (lf 1417385))) (node (node (lf 7305658333200028598407) (lf 819754100241744018) (lf 123709622395033) (lf 12483493912)) (node (lf 720655664502898824) (lf 127008023060679) (lf 57731273252903) (lf 123157516910646)) (node (lf 119307280490633) (lf 114912858267791) (lf 132507057627309) (lf 119307280490633)) (node (lf 96218610196615) (lf 7852499029) (lf 3309863) (lf 96218610196615))) (node (node (lf 13624254603) (lf 12282405017) (lf 794717) (lf 13825704014)) (node (lf 10403111059) (lf 14564270279) (lf 62129454243913) (lf 16644522104)) (node (lf 720662262378037388) (lf 44535523123217) (lf 132506990739664) (lf 720662262378037388)) (node (lf 11342766217) (lf 48384350765126) (lf 3342661) (lf 11342766217))) (node (node (lf 1171471) (lf 137451504287914) (lf 53332555800657) (lf 13825761358)) (node (lf 1237015) (lf 129206509478091) (lf 9150666052579048063144) (lf 136353267253326)) (node (lf 123156108116120) (lf 132505178595529) (lf 66528306077785) (lf 123156108116120)) (node (lf 129204361715851) (lf 999917328870719638) (lf 3178857) (lf 129204361715851))))) (node (node (node (node (lf 548883) (lf 15906218155) (lf 53332287348809) (lf 3309933)) (node (lf 3154239499) (lf 614467) (lf 123710025212121) (lf 827427)) (node (lf 5838675991) (lf 1679437) (lf 59930565173323) (lf 128657222615126)) (node (lf 417827) (lf 132506252353741) (lf 16712114409) (lf 417827))) (node (node (lf 4765048839) (lf 925743) (lf 119311441764505) (lf 9664503824)) (node (lf 927820697673220230) (lf 56630687899719) (lf 128658163130530) (lf 123156980039726)) (node (lf 963870386017198226) (lf 44535523139655) (lf 1126029664986939562) (lf 16644874360)) (node (lf 1876149) (lf 679955) (lf 3293443) (lf 1876149))) (node (node (lf 900812294115631238) (lf 1499191) (lf 9150593986187708924056) (lf 10201374744)) (node (lf 936836693155217544) (lf 963883583378350214) (lf 128108608643271) (lf 131953610063926)) (node (lf 221203) (lf 999913480378728646) (lf 1974385) (lf 221203)) (node (lf 127005338427527) (lf 14832836821) (lf 3211569) (lf 127005338427527))) (node (node (lf 13624369291) (lf 16711590041) (lf 123709890928797) (lf 15704752234)) (node (lf 14161436819) (lf 14027399305) (lf 66528037642281) (lf 15435874371)) (node (lf 990879889489035404) (lf 53331750395921) (lf 7785300018) (lf 990879889489035404)) (node (lf 1400875) (lf 119311441748167) (lf 3342667) (lf 1400875)))) (node (node (node (lf 1335431) (lf 3154468903) (lf 48934106505241) (lf 3219847)) (node (lf 5301723143) (lf 696397) (lf 123710025113761) (lf 15436374118)) (node (lf 3691175943) (lf 7315529805) (lf 59380809351210) (lf 15369764960)) (node (lf 1466531) (lf 123709085524113) (lf 16846250171) (lf 1466531))) (node (node (lf 13355786375) (lf 1369155862459121680) (lf 136903762043081) (lf 131951059927056)) (node (lf 5435957263) (lf 56630687883271) (lf 893029) (lf 128654538260526)) (node (lf 48380189523988) (lf 43985767317574) (lf 62129722712141) (lf 131957099724906)) (node (lf 56628540153895) (lf 14228807826) (lf 3178789) (lf 56628540153895))) (node (node (lf 2885804043) (lf 3691298838) (lf 6174687306) (lf 131951596797976)) (node (lf 3422740499) (lf 5436416071) (lf 127558852821190) (lf 14362820694)) (node (lf 85772310036618) (lf 999912930287337614) (lf 7584161873) (lf 85772310036618)) (node (lf 8486322021408760414342) (lf 16443416725) (lf 3326259) (lf 8486322021408760414342))) (node (node (lf 112711552835723) (lf 136351657132184) (lf 123160135041180) (lf 11678277678)) (node (lf 99516339626131) (lf 1663051) (lf 132506789404873) (lf 117661569302606)) (node (lf 180238) (lf 101553901350691461298487368) (lf 8121131093) (lf 180238)) (node (lf 102816082665643) (lf 118211661586583) (lf 3260753) (lf 102816082665643)))) (node (node (node (lf 89070240874630) (lf 96218744414351) (lf 66526426865689) (lf 10939924496)) (node (lf 96216999387275) (lf 1876169) (lf 1013431976714764448) (lf 16107462768)) (node (lf 118207768879251) (lf 15906480331) (lf 138004616011979) (lf 136354475212896)) (node (lf 1384611) (lf 8265082710607389065360) (lf 7785513052) (lf 1384611))) (node (node (lf 11208417415) (lf 102816619602099) (lf 123709622493337) (lf 10939990040)) (node (lf 114908697059465) (lf 118211393167559) (lf 1941733) (lf 12214362166)) (node (lf 10268893321) (lf 122609573945547) (lf 132507057873101) (lf 10268893321)) (node (lf 88858040197222780681601030) (lf 6241820755) (lf 3326245) (lf 88858040197222780681601030))) (node (node (lf 9597722763) (lf 12282290327) (lf 1810525) (lf 12215091254)) (node (lf 5570453523) (lf 7047094345) (lf 127008761233574) (lf 15436562534)) (node (lf 121506572230805) (lf 44535523155985) (lf 16175169768) (lf 121506572230805)) (node (lf 335881) (lf 48934106587159) (lf 3227973) (lf 335881))) (node (node (lf 112711552966797) (lf 138001260109995) (lf 14967038159) (lf 1523875)) (node (lf 117110136348821) (lf 5302214667) (lf 136905372803273) (lf 126457662455886)) (node (lf 123705863938193) (lf 132505178595533) (lf 136355885383860) (lf 123705863938193)) (node (lf 129205167038635) (lf 999917878962176150) (lf 3318163) (lf 129205167038635)))) (node (node (node (lf 2617368583) (lf 11745411214) (lf 66526426767385) (lf 9664225296)) (node (lf 113811198713999) (lf 125358554317000) (lf 1859683) (lf 12483674158)) (node (lf 118209782145171) (lf 14027432077) (lf 138004481532075) (lf 15705350250)) (node (lf 1482921) (lf 5839167571) (lf 3187075) (lf 1482921))) (node (node (lf 84122371432583) (lf 837768498751226002) (lf 136904298930329) (lf 10201096216)) (node (lf 7674566190327676371080) (lf 127008023109831) (lf 57181517660230) (lf 12214640694)) (node (lf 14563877013) (lf 122609573945487) (lf 1080994218402152652) (lf 14563877013)) (node (lf 127005338443943) (lf 14564368595) (lf 3162411) (lf 127005338443943))) (node (node (lf 10403045515) (lf 16711606453) (lf 761941) (lf 14362574934)) (node (lf 12013723795) (lf 15638012103) (lf 62129454243881) (lf 13825065027)) (node (lf 8117288054694580748428) (lf 62128917192783) (lf 7852548179) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 48384350765078) (lf 3162439) (lf 15637749927))) (node (node (lf 1140973579) (lf 137451504287898) (lf 53332488683600) (lf 14362001443)) (node (lf 1677910035) (lf 129206509461643) (lf 8855486620552901755048) (lf 123159664394326)) (node (lf 123156108116112) (lf 114912858284177) (lf 66528238960728) (lf 123156108116112)) (node (lf 129205167022219) (lf 1777753) (lf 3211625) (lf 129205167022219))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 66526963769431) (lf 3285391)) (node (lf 5301723147) (lf 680003) (lf 123710025212113) (lf 1876003)) (node (lf 47832447000599) (lf 5436448843) (lf 59930565173291) (lf 131955757547606)) (node (lf 811043) (lf 123709085556881) (lf 16712114393) (lf 811043))) (node (node (lf 9597689991) (lf 335889) (lf 123709622509769) (lf 15369109520)) (node (lf 927837190414786698) (lf 56630687948871) (lf 1876069) (lf 11677769774)) (node (lf 963870386017198214) (lf 44535523139599) (lf 1126029114627145898) (lf 128658296356966)) (node (lf 1026919682631073954) (lf 118211795902611) (lf 3326211) (lf 1026919682631073954))) (node (node (lf 900812294652502150) (lf 30239992635415) (lf 6241804315) (lf 15369175064)) (node (lf 1204243) (lf 1035941177416278150) (lf 128108608643239) (lf 136351656640566)) (node (lf 221195) (lf 936862535504150670) (lf 62129722695761) (lf 221195)) (node (lf 127005875298439) (lf 16443449557) (lf 3162419) (lf 127005875298439))) (node (node (lf 13624500363) (lf 16711491737) (lf 123709890863261) (lf 16107405424)) (node (lf 7748434236364146507923) (lf 15638143177) (lf 108807456308923179341512744) (lf 15704342595)) (node (lf 1812127759) (lf 62128917192777) (lf 6577340466) (lf 1812127759)) (node (lf 58827026554891) (lf 119311441748119) (lf 3178833) (lf 58827026554891)))) (node (node (node (lf 1204363) (lf 3154468879) (lf 66526426882073) (lf 83572547584016)) (node (lf 43433863536647) (lf 11953940565911115726914) (lf 123709890961569) (lf 15704342563)) (node (lf 5838659591) (lf 7315628109) (lf 59380809154602) (lf 126458870415456)) (node (lf 1859747) (lf 132505178546321) (lf 16846241978) (lf 1859747))) (node (node (lf 10134610055) (lf 1466419) (lf 119311441666201) (lf 136349106503696)) (node (lf 79724190736521) (lf 98530627489893313900199942) (lf 958565) (lf 131953073193006)) (node (lf 48380189523976) (lf 43985767317518) (lf 7315742797) (lf 136355146301546)) (node (lf 56628540203047) (lf 14363025554) (lf 3195173) (lf 56628540203047))) (node (node (lf 5033287691) (lf 30239925518358) (lf 6174687258) (lf 136349643374616)) (node (lf 5570224147) (lf 5973286983) (lf 127558852821158) (lf 15033909344)) (node (lf 102264984453258) (lf 1712209) (lf 62129655578704) (lf 102264984453258)) (node (lf 1384489) (lf 9003002018649834406036) (lf 3350935) (lf 1384489))) (node (node (lf 95118293082253) (lf 136351657033880) (lf 121510263619740) (lf 12214255651)) (node (lf 117108525670547) (lf 5302231115) (lf 132506789404841) (lf 123159127523406)) (node (lf 1745010702) (lf 101553310987325458780586000) (lf 958549) (lf 1745010702)) (node (lf 96218878664843) (lf 122609976533143) (lf 3342673) (lf 96218878664843)))) (node (node (node (lf 1105927) (lf 96218677297294) (lf 66526963769417) (lf 95667175669776)) (node (lf 113809185431691) (lf 1745101) (lf 1013431976714698912) (lf 16643981347)) (node (lf 100615582834823) (lf 13758980237) (lf 138004616011947) (lf 15435874405)) (node (lf 1417379) (lf 8855378520966094717072) (lf 2056415) (lf 1417379))) (node (node (lf 13355901063) (lf 102816485367955) (lf 136903762026649) (lf 95667712540696)) (node (lf 114908697043081) (lf 127007486189767) (lf 2007269) (lf 113261912113206)) (node (lf 10805780629) (lf 114912858300559) (lf 132507057873069) (lf 10805780629)) (node (lf 88859811120682653817520134) (lf 6241853525) (lf 3162407) (lf 88859811120682653817520134))) (node (node (lf 10403029131) (lf 100617327796375) (lf 6510321749) (lf 1523868)) (node (lf 10403094675) (lf 7047159881) (lf 1908841) (lf 15704997994)) (node (lf 121506572230797) (lf 53331750412361) (lf 16175169744) (lf 121506572230797)) (node (lf 860201) (lf 48934106488855) (lf 3260741) (lf 860201))) (node (node (lf 918828891648401546) (lf 138001260044443) (lf 123160269340878) (lf 548899)) (node (lf 810733705035423890) (lf 7181262859) (lf 136905372803241) (lf 128656685744206)) (node (lf 123705863905425) (lf 114912858316945) (lf 134705476960436) (lf 123705863905425)) (node (lf 102816082649227) (lf 972895731106496662) (lf 3309923) (lf 102816082649227)))) (node (node (node (lf 4764852231) (lf 96218677297294) (lf 103972048106303450790821912) (lf 113259361976336)) (node (lf 113811198697611) (lf 1630279) (lf 7181492323) (lf 11677491246)) (node (lf 118209782145159) (lf 15906611405) (lf 1126029664987136202) (lf 16107044965)) (node (lf 1876137) (lf 696403) (lf 3195139) (lf 1876137))) (node (node (lf 92919001391241) (lf 1482931) (lf 136903761928345) (lf 113259898847256)) (node (lf 936828446616682632) (lf 118211393151111) (lf 57181517660198) (lf 15369420854)) (node (lf 10805780617) (lf 122609439695047) (lf 1080994218402152620) (lf 10805780617)) (node (lf 127005875314855) (lf 14832804051) (lf 3244331) (lf 127005875314855))) (node (node (lf 11476787339) (lf 12282306713) (lf 761933) (lf 15033663584)) (node (lf 14161207443) (lf 13490512009) (lf 66527500755017) (lf 14362001475)) (node (lf 990879889489084564) (lf 53331750412305) (lf 6644457523) (lf 990879889489084564)) (node (lf 1384585) (lf 48384350666774) (lf 3211591) (lf 1384585))) (node (node (lf 1140973575) (lf 137451504222362) (lf 6510313560) (lf 14362632278)) (node (lf 47830433718291) (lf 128656686547147) (lf 9150634525732254580904) (lf 14362124374)) (node (lf 123156108083344) (lf 132506252353743) (lf 8121122920) (lf 123156108083344)) (node (lf 8633859947400709554314) (lf 53332287348821) (lf 3309929) (lf 8633859947400709554314))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cce11582250c2d 0x1cd614182890979 0xd2239bc2e10539 0x1c5239cc34d05b2) (w 0x192239dc70f09b2 0x106c326473d8836 0xd2239fc7310e26 0x1d0e04e874186ee)) (q (w 0x1cf6395873d0e1d 0xa723a2c14304f9 0x13642be442f885e 0x1d260ee85008e8f) (w 0x1cda3a5c02f0695 0xa723a6c34b0622 0x87a3a7c37706fa 0x79413f475183f2))) (q (q (w 0x1d363a6834c8ea7 0x13fa2e3c60b0b8d 0x11a3aac2dd0992 0xdd414e47578056) (w 0x5b23acc2d9058e 0x18242ea475b8206 0x1d7e0e184ce8ebb 0xf823b0c37f0931)) (q (w 0x19fc00a47638742 0x1d9e1c584988ecb 0x52341c6830029 0x16a42ed46758cea) (w 0xd123b4c5b5051e 0x1094217476b857a 0x10be0e18218884b 0x523b6c3730539)))) (q (q (q (w 0x52344c29d0d12 0x70c12c46718ce2 0x1ae420386c68edf 0x19fc0d347718d76) (w 0x1744147467f8e02 0x64c2d485b48ee7 0x16d602e821e8b53 0x9ec0708251002a)) (q (w 0x16623bac1ed04fe 0x63412c477788e2 0x7e410c47798312 0x16340fc85248ef7) (w 0x1dfe23985988efb 0x130a3c0c2b50695 0xe8422747838abe 0xd1403080a28f0b))) (q (q (w 0x70c10f40a38696 0xd2c1a482c900ce 0x13642604787813e 0x7dc2da827e8f13) (w 0x19b400a45b58b2e 0x1de63bc80148cdb 0x1c4233dc67b0029 0x7dc10d478b893e)) (q (w 0x15623c7c09f0f1b 0xe9c1fa47598eb2 0x72e0c481ca8f23 0x155c2aa82e309fd) (w 0xb8417385588f27 0x19429284a48f2b 0x1a8c20386b08f2f 0x12d418d85428f33))))) (q (q (q (q (w 0xa4c14b83988f37 0x1e76160834a8733 0x9b6137819d04d9 0x2ea137c3110605) (w 0x15023cfc05900be 0x7842ac85550636 0x12d42a047a1833e 0x1e9611f827c8f47)) (q (w 0x16b43d3c60b0b35 0x79c3d4c193000e 0x16742cd80068f57 0x167616c82c88b37) (w 0x15923d6c0370695 0x16741a447af8ad6 0xdec14e459d869a 0x1ece0d784c28f63))) (q (q (w 0x128e0c784b10945 0x1ed603180650a4d 0x1ede02f80610a4d 0x1ee6212811507e5) (w 0x154a3ddc37b0695 0x182c2f147bd8a52 0x1efe1bf84928bc7 0x1abc3e0c2230c59)) (q (w 0x1f1610582250f87 0xb1a3e1c7330f85 0x1f1e1fd83f505b6 0xd323e4c00b0759) (w 0xe41fd47cb857a 0xad41a247cd806a 0x1084213829c8f9f 0x1f4e15f83fa8fa3)))) (q (q (q (w 0x9623eac4390539 0x66c13847d7845e 0x1f6e1df829c8fb3 0x1f762c582430aed) (w 0xeb23efc40f0b01 0x78427e47e1877e 0xde43b647e38b16 0x1f962c6851e8edb)) (q (w 0x9643f3c1d90395 0x18d631a80148fd3 0xa3c00387a70ba1 0x6560ca80148ba3) (w 0x1f723d3c38b0539 0xeb23f5c58b096e 0xfec1fc87ed877a 0x12523f8c0330fdf))) (q (q (w 0x64a3f9c4990632 0xb8424a47698ed2 0xb6c16247f5892e 0x11ac14b846c8fef) (w 0x11b61b5848288d7 0x18623fcc1e10b15 0x4140b447fb8102 0x1ffe2b585808ffb)) (q (w 0x1742400c45b0899 0x134a401c2ef05ea 0xfd2402c2e305b2 0x5d41cb48078852) (w 0xa5c1498493092a 0x150618f85409013 0x1562405c52b0a15 0x1d742f5480d89d6)))))) (q (q (q (q (q (w 0x17423aec36f051e 0xa721cec3a3073a 0x1562407c43b086a 0x204e2c1881189ae) (w 0x1e9a3eac4330fa9 0xaf41fd47a7870a 0x116c228481588ea 0x2066048816a902f)) (q (w 0xbe42d385cf0bc9 0xd9c2a745e5800e 0xd742a744db89b6 0x6fc27784ce9037) (w 0x207e1ab8482903b 0xa3a410c45b08fd 0x15442c545db8bb6 0x209610285269047))) (q (q (w 0xfd2413c11107bd 0xd12414c3f1006e 0xdfc415c3490066 0x20be13d869c905b) (w 0x20c641482c707e1 0x20ce1a2882b0591 0x124a41ac4290fc5 0x4440b448378852)) (q (w 0xc7c18d84929073 0x20f626c84bc9077 0x20fe26a803704b1 0x13cc420c1d9099d) (w 0x21160df84ce9087 0xb122eac5d5051d 0x211e26684cf0072 0x1352424c2c109a9)))) (q (q (q (w 0x162a3a4c4cd0e92 0x116c240484b89d6 0x213e17d8832909b 0xd8424d81750c2d) (w 0x46c2224851869e 0xa3a429c3f107f6 0x74c27445d98bb2 0x20c242ac4bd0986)) (q (w 0x20c19748578852 0x216e088824a90b3 0xf3a42ec07702c5 0x19c180485f81e6) (w 0x1262430c5210a3e 0x1efa431c497078a 0x135c2be47bf88e6 0x219e15e83f090cb))) (q (q (w 0x5aa434c4eb0aa5 0x20c30b486b8106 0xd3c1c8833110db 0x21c61c0873290df) (w 0x8f23abc1db0ead 0x6240e4423d831a 0x15de25b85768393 0x8ea252c18f0949)) (q (w 0x62c100423b831a 0x7fe0c581fe8403 0x1d520e6c1890399 0x12dc2ba47558966) (w 0x13ee25984fa8aeb 0x140227ec4b309f9 0x12d42a145018966 0x14f625a853c8a87))))) (q (q (q (q (w 0x13fa29fc4b50a7d 0x11d43b544ff8966 0x20de23888368ed7 0xaca273c4ab09cd) (w 0xa1417c42b38506 0x7ae0c181ea85f3 0x8ca274c4ab09d1 0x6040da4233830a)) (q (w 0x14ce2568532836b 0x6da0f4c18303d1 0xa0c15841b78302 0xabe14182ae8563) (w 0x1f4a250c1870941 0x11cc41647d388ea 0x20262328808905b 0x1e5a2f2c2850bc9))) (q (q (w 0x60c3d54797831e 0x200e14288028f57 0x1dd21cec2870739 0x16940034775832e) (w 0x169e2d380068b4b 0x1a2cfc59f000d 0x168c00345a18b42 0x168e2d68192800f)) (q (w 0x64a2d6c5af0325 0x16cc0c945af8b62 0x16c62e9828e8327 0x1772147c5d7051d) (w 0x182c2db45b38c16 0x16f630585bc8b6f 0x16b22cfc60d0b3d 0x18342d845ad8c1a)))) (q (q (q (w 0x168630485a08b63 0x16e22e9c6090ba9 0x181c2f645b98c0e 0x1e30380068bab) (w 0xa3a2d7c6070b5d 0x17d42d2428f8c0e 0x175e2fa85d88b4b 0x17322e1c5cf0b85)) (q (w 0x173c2d345cd8b9e 0x6260c480148b4f 0x520ccc1990029 0x62c00a418f831e) (w 0x6360c680148317 0x520cbc1970029 0x1a5400a45cf8d1a 0x177634c80148bb3))) (q (q (w 0x522f6c6910029 0x340d340158c2a 0x4600881a6801b 0x1282009c013034d) (w 0x12920d3c4a90512 0x7743aa44a18962 0x17d60048786894b 0x175a303c0630f2d)) (q (w 0xf6c304c40b0802 0xf840b383328c17 0x13fc2ac460d88a6 0x155c30ac7a30336) (w 0xae01581ca8d1b 0x72e008800d0319 0x1a4626f84e10ed1 0x1fa234ac06303fd))))))) (q (q (q (q (q (q (w 0x113a34cc00b01be 0x18240c947558e8a 0x1e5e03083028f0f 0x1aba439c34b068a) (w 0x7a243ac6ad1016 0xa8418785d70b82 0x142c288844d009a 0x1a7c353832f065a)) (q (w 0x42c2d3430f85e6 0x174243bc16d021e 0xcba43cc2a90542 0x21b61a7839110da) (w 0x17e243dc8510ca5 0x5d424b487d8b4e 0x2206233838710ff 0xbb4179876b0d41))) (q (q (w 0x4c006866c9107 0xbcc42c48858022 0x222603d816a910f 0x200a445c14308a5) (w 0x14a42ca488d874a 0x22463bb86a2911f 0x1652449c5290aad 0x127c2b048958a56)) (q (w 0x15842828594912f 0x11943294505889a 0xd2a44cc6a9053a 0x226e03080090592) (w 0x159244ec49f0979 0x1d563aa889f845e 0x22862b583a10d3a 0x103c451c10507b9)))) (q (q (q (w 0x229e0b98637114b 0x2184454c5290a9d 0x1abc35584a309b2 0x17dc14f860a9157) (w 0x158424e81a70e92 0x11cc1a788ab0972 0x194c45384950936 0x1aa42b588a108be)) (q (w 0x1ac444c869f0d4e 0x194a305c3a10a06 0x3ec0b448a7914e 0x2242456c3f51157) (w 0x814417460b8c16 0x8bc24e88610a86 0x150a417c5650ac2 0x1d243554891840a))) (q (q (w 0x183424f829f115f 0x1a841d082f3061e 0x11c4239834f0d46 0xa741d884950936) (w 0x128435688990d52 0x3ec1fc460b8c16 0x1a8c1d088a69163 0x22d62cc88b388e2)) (q (w 0x622305c6b10c16 0xff445148b78062 0xe8421a88b98c6e 0xa7445dc4210d46) (w 0x200a305c60b0d52 0x6842ba48bd8542 0x52c1d78077079e 0x1a740af81650292))))) (q (q (q (q (w 0x229431b865301e6 0xe441d086a9053a 0x125423886a30936 0x22ec358860b1132) (w 0x1812305c6a9053a 0x139a45fc5330bae 0x69a460c5ad0bfa 0xff43ff487d90fa)) (q (w 0x1ac445a860a9187 0x22d6030866c8c17 0x502462c56b0e8d 0xa9c45748c7822e) (w 0x1aba457c6a9053e 0x1a72464c7bf10e2 0x202432948cb8b1a 0x1ab4179886d119b))) (q (q (w 0x124c35085971196 0xa7444c860b0b2e 0x21c424948cf8d52 0x233c3df86af0b2e) (w 0x22ba305c60b1132 0x22ec3054871893a 0x1da2305c6a9053a 0x8bc2b148af8a62)) (q (w 0x200c0a2816e9177 0x21bc15482a107ae 0x20c33586a710da 0x153a437c3910c2e) (w 0x15a42c584d70b26 0x20be1d086af105e 0x233e011810b1179 0x21b4437816d07b6)))) (q (q (q (w 0x185c041866b0d4e 0xd3c1d8882f0722 0xe8423986a10936 0x226424a84710d46) (w 0x1aa414e860b0866 0x21be295854e905f 0xa7c35584cd09ae 0x21b4306849f0d5e)) (q (w 0x1ab425082f3061e 0x1a8c35083a1105e 0x126c2388473069e 0x10cc44c83b1092a) (w 0xc3e354829d0c16 0x20c417c10502d9 0x5cc30b863711a3 0x11c4351865302ea))) (q (q (w 0xc3e350830f0b32 0xac2469c7330d5d 0x5a246ac5a70bc2 0x1dfc18748d78286) (w 0x23662758846861f 0x233246dc39b07e9 0x1aa414e84330b2e 0x1552466c60b061e)) (q (w 0x232c18748dd8a6e 0x1ab4179886c91bf 0x124c35088cd11be 0x1aa414e84330b2e) (w 0x2324305830f1132 0x226418785970926 0x182c354829d0866 0xc3c2338652861f)))))) (q (q (q (q (q (w 0x1584438833090db 0xe1430b80830ad6 0x21b424d834f070e 0x1fcc23886a30742) (w 0x185e35886a1061e 0x234a34cc0e50d31 0x21c61878387070a 0x21b443888b30925)) (q (w 0x1cca30bc6170d62 0x8bc13e486d82ea 0x3e244cc14310e3 0x22ce0b2816101ae) (w 0x15ac29a88650aa5 0x233646186b09193 0x185a469c2f30899 0x1aa444248df919a))) (q (q (w 0x1134192847c910b 0x7c15948e187b6 0x23961ae847c91c7 0x11f2470c3a111c1) (w 0x15ac2ca48e787fa 0x23ae272857e91d3 0x165429885d70326 0x15ac47284170822)) (q (w 0x1a7c33586b108b6 0x37c1d648e58d4e 0x1652476c3f907e2 0x224c2ca45338a66) (w 0x1ac4357856b11df 0x23964728481069e 0x23c62ca84d70f79 0x1662479c49d0ac5)))) (q (q (q (w 0x46c0e448f58b1a 0x239622d88e491ef 0x154a47cc2bb0999 0xcb247dc2dd05b2) (w 0xcb2471c32f11c6 0x169a47ec30b0612 0xcc4196804f0036 0x23ce11788f291ff)) (q (w 0x14ca480c5f7034d 0x2252481c5d70c0a 0xbb419749058ad6 0x135416e84ce920f) (w 0x242e117824a9213 0x7f4486c14b04fd 0x46408a866c921f 0x185c1fe88c89223))) (q (q (w 0xc3c3588323070a 0x125a30bc8e50d4a 0x228c31b48c98f4e 0xf82451c3fd0876) (w 0xa7c2664913821e 0x124c1fe8580922b 0x2466358856b122f 0x234a48dc30f070a)) (q (w 0x1ab448d84550742 0x1a8c47286a50c2e 0x1a941c589188c2f 0x11543aa491991ca) (w 0x16341d089191237 0x185c358856b0d46 0x115448c491d8d3a 0x247435683a111a6))))) (q (q (q (q (w 0x1ac230bc6a30c2e 0xe8447286a5114e 0x43c40148a78d46 0x229c48d849a9233) (w 0xe8446f838b1146 0xc8c2b586170b2e 0x1a9434e86a30d62 0xa9c1ed461791ca)) (q (w 0x11340a289189147 0x237a48dc44f07c2 0x247647286a50646 0x1ab40a1858d04f9) (w 0x1fd422a8905089e 0xe842b2822f114e 0x1a8c47286a5123a 0x15ac30b86af0d3a))) (q (q (w 0xe3439947f58d62 0x229e0fa85428e67 0x126a436c86d0ca5 0x1ac435788c30e66) (w 0x1a9419188df0c2e 0xe843aa473391ca 0x1ccc22a856b0eab 0x165c34e86a30d62)) (q (w 0x185c357886d0fea 0x1f9230bc8e50d4a 0x153a399c527114e 0xc3a3fac3530a62) (w 0x229e249838b070a 0x229c357886d0929 0x1a9430b84711186 0x23b2453c6b111ca)))) (q (q (q (w 0x1d9a48ec29305b2 0x237e23888df084e 0x247e14982bb11d9 0x237c24888f10afd) (w 0x239435286170646 0x237e22a86b10ad6 0x119c305891d0931 0x1abc461886d0ca6)) (q (w 0x11c435888a711be 0x182e47286a50c2e 0x236a276c4ed0ab1 0xc7c448461781f6) (w 0x1202436c51f0a4e 0xe40e44891869e 0x8f2453c4cf099a 0xa7211ec259047e))) (q (q (w 0x108c14e48df89ea 0x13c447c48e5885a 0x133416d884691e3 0x10fc21b829c91f3) (w 0x10fe1e487dc886f 0x1cda490c4eb1096 0x1f7239bc3c50632 0x154a491c29309ea)) (q (w 0x13c43ee49258a6a 0x6d42d285ba924f 0x9fc070823a8b77 0xb8c3ee492984f6) (w 0x16f40f4492b8526 0x20c0b6492d8b46 0x15a44478554925f 0x2132447c4eb1096)))))))) (q (q (q (q (q (q (q (w 0x24ce357893186ba 0x47449ac23904b1 0xd7447f83e0926f 0x212c40186af0552) (w 0x15842b3856901a2 0xe8433584b9034e 0xbbc2eb85f70bb6 0x130249cc69f0d4e)) (q (w 0x24f62c5893b89ae 0x165440185690042 0x147c1f085290196 0x24e435584a3054e) (w 0xffc40082ed089e 0x1a9c1d088e1080a 0x116c281860b0cd6 0x116c44748e18d4a))) (q (q (w 0x9f2447c60b0d4a 0x223c4994939846a 0x40c46b488f8d4a 0x97411f869b04fa) (w 0x1a743fc841f110a 0x16c429b85690be2 0xa5c1d888611206 0x15e4191869f0d4e)) (q (w 0x24ce35785030c16 0x24cc14e85350aad 0xd3c22d86a91042 0xd74357835106ae) (w 0xd743578923109a 0x238444784a3109a 0x232c352860b0d52 0x23863f2869c911f)))) (q (q (q (w 0xc3c29a83850aad 0x182c44786a91246 0xa4c14b830e9267 0xf8406688fe927f) (w 0x17dc2fc85d70542 0x91c17a85ba9283 0xcb406681d10042 0x69c15383e10982)) (q (w 0x16442b085651282 0x117432988510a9e 0x19ac34f86a708aa 0x153a2ddc7f50742) (w 0x1fd6294831f10f6 0x1a9c1ac83251235 0xc961d0844d0cd6 0xa841f0801b0661))) (q (q (w 0x8a42d188af0b36 0x15bc06883250a9e 0x147c24e85610ace 0x14c335869f0d4e) (w 0xe8422682ed089e 0x249c18787f51196 0x1aa43ee84d70b76 0x182c49986af127e)) (q (w 0x200a00dc503111e 0x16542a7856f06b2 0xc9429488e0864b 0xf8426080cb0042) (w 0x6c35584a3054e 0x16ec227844d05da 0x24cc3ee86af09ae 0x140c33586a70d52))))) (q (q (q (q (w 0xe84447893f0c16 0x215c3e482c68037 0xb74238893f09d6 0xc441898836864b) (w 0x135c3fa88e08b77 0x16ec19183250d5e 0x1f7416e830f098a 0x11c449f88ed0d52)) (q (w 0x223c305801b0d46 0x13f40ce8576898b 0xc9426288350b77 0x11c43ee88ed05ba) (w 0xc8c354801b0d46 0x6e447893f0c16 0x1abc192c35d10dd 0x14bc2e844c58d5a))) (q (q (w 0x142c15582a300a2 0x1aac24f84bd0a22 0xe9440b84c509d6 0x1a7c35388d3073e) (w 0x1ab4179860b0cd6 0x1aba262c4d708b6 0x1654294852b0aaa 0x1ab4305858b0ad2)) (q (w 0x6c35284c508b6 0x1f2622a887a898b 0x1f24469855d0b29 0x131417988750a9e) (w 0x6c35686af0a56 0x1aa43ee84d709d6 0x1f26262893f0c16 0x1a8c3fac47111d9)))) (q (q (q (w 0x1faa428c29f054e 0x127c42884bd09ae 0x6c35687c90d56 0x6e262893f0c16) (w 0x2082262c39f1119 0x1a9400d87c987fa 0x21d61d088a290a3 0x249243dc47f0d49)) (q (w 0x10f445c488d8f4e 0x214421486a30742 0x158200dc01b0c16 0xd3c2ab460b893a) (w 0x223e42188a690a3 0x120a45cc10302d1 0x238613186370812 0x11f42ca834f0f79))) (q (q (w 0x1bc05d47bd88b6 0x249615e84cc9237 0x249e1a282db1065 0x1aaa43dc3fd10f5) (w 0x1dac44ec29f113a 0x22741f84933868a 0x200444ec39b10ce 0x16624a0c93305da)) (q (w 0x1a844a086ad1196 0x17124a0c4d70036 0xfe2116c22d0b5a 0x1ab22e2c2bf0e96) (w 0x1abc2cc852b1196 0x15a42ca85290aa6 0x11323a5c9410b16 0x227649982ed113a)))))) (q (q (q (q (q (w 0x1d2a465c0970699 0x1d2e352887b1122 0x19b604d80970cd9 0x24ce3b985e305f1) (w 0x140c49983070901 0x2506029869f0d4e 0x1a7c1a4807b10ed 0x250e00d86a10cd6)) (q (w 0x135c275886f0d5d 0x21bc470888e90df 0x135c15684bc90df 0x15a4068858b0b36) (w 0x238624f85610ace 0xd3c470886f0d55 0xbc43b985db1286 0x1a9c4a086ad0942))) (q (q (w 0x101400d866b0d3e 0x14c176847f07fe 0x25061d0844d089e 0x17a41b882270b51) (w 0x1a7c35385db0b62 0x14dc2ab49438cd6 0x1d2c4a086a2928b 0x223a3a5c87b0d4a)) (q (w 0x8a42d4488f84c6 0x251e1b185db1283 0x18dc44784eb0d5e 0x1a9c20283ff0812) (w 0x1ab4437866b0d3e 0x171445a834a90df 0x9f2447c2bd0ed6 0xff423f48b581ba)))) (q (q (q (w 0xf6c01182b09293 0x37c1fc494b87ba 0x223e43382bd111e 0x223c4a6c79908fd) (w 0x1a843a586a510f6 0xd3c473487b8036 0x253e176844c91cf 0xe641d3866d069a)) (q (w 0x219c15e839b11da 0xe643cc847c8733 0x1a8443d834f11ce 0xe663a586a50036) (w 0x1364336c56b0afd 0x1abc1cc86ab10f7 0x1ef21ccc74b0d62 0xc3424047bd90ca))) (q (q (w 0x105c20885951206 0x140c34f86a70f7a 0x23b23dec56b0a8a 0x1ac2432c293056a) (w 0x17c1a447bd8f7a 0x1a943de839891cf 0x244431b43998e96 0x1ef61fe841b07f2)) (q (w 0x214c481c39b0899 0xc418181c9052e 0xd2c44182e700c2 0x1ab43a5888f0ed6) (w 0x249415e84d503ba 0x6c35083990942 0xd3c23e86a490a7 0x2447b485390a6))))) (q (q (q (q (w 0x106c3de83f90c6e 0x13540ee885307fa 0x1ac435282bd124a 0x1a841cc84a10e96) (w 0x1d2c352894d0036 0x1abc26c889c8f7b 0xff4355801b0d42 0xe6c22588ac90a7)) (q (w 0x15ec29485610a16 0xff4429889d0aae 0x127c00d86a108fe 0x253444886b10d56) (w 0x16c42ef48538d5a 0xe643de88529107 0x12fa1ccc74b0d4a 0x5aa270c4e1035a))) (q (q (w 0x4440b6474b8286 0x214e14f84bc8f7b 0xd22447c0310391 0xbec3a0489d85fa) (w 0x1dac18a85528e83 0x1ec247bc37509d6 0xdec3e747b186ea 0x213e148884e8f9f)) (q (w 0xaf43b587970695 0x244615a88728f2f 0x18562ab83150c29 0x24ca3edc3130fb5) (w 0xffc1b1844f028e 0x11fc4268801080a 0x1a9434f86a70742 0x1a841cc84750d46)))) (q (q (q (w 0x253628186af0036 0x228635188a10d61 0x113c3b988e10d55 0xffc1b182f710de) (w 0x213440083fd080a 0x253435684a108fe 0xe84335869f0d4e 0x11d435788a10d46)) (q (w 0xe642cb801b0d42 0x1724119466b8d4a 0x200418389428d4f 0x10141ff801b109a) (w 0x1a8c1d086a51042 0x6c350839908ea 0x24921ccc66b0a8a 0xb5425e466b89d6))) (q (q (w 0x1aae2ba83ce85ab 0xe66352845b0731 0x134a356c1c71091 0x219a437c1c70582) (w 0xaf423a83f901be 0x133417387489143 0x250e1a7848291c3 0x160a4a6c3150689)) (q (w 0xf724a8c4830a9a 0xe841ed49538742 0x20be41786a292ab 0xb6c31b834b00f6) (w 0xc3c4abc80f0fa2 0x1db423984991102 0x1aa400d86a1127e 0x254a4acc39902ea))))))) (q (q (q (q (q (q (w 0x10a4466495b820a 0xff41cc895b0d46 0x124c24b81730c6e 0xe6449f876d08e6) (w 0x2336354801b0d42 0x119c18789570931 0x24fc3b68473119a 0x1aa400d86a10732)) (q (w 0x25761d0844c92af 0xd2c17682b50d46 0x24fc3b684730692 0xc3c354801b0d42) (w 0xeb41f9495f8732 0xad4051800b005e 0x24fc3b68473105e 0x1aa400d86a10732))) (q (q (w 0x5cc31b895f00f6 0x119c1878957091e 0x25641cc88cd08aa 0xd1417d84a08037) (w 0x6e00d86528147 0xc3e11985cd0bb5 0x154a1ccc3c90539 0x15da1f9c29d063e)) (q (w 0x4f40b2448f878e 0x1aa62b888ae8c6f 0x20be01a80df0311 0x9fa466c2bf07f1) (w 0x10ac1fc493f83ee 0x25660fc828092af 0xafc1fc83bd0e99 0x1394457495f8fa6)))) (q (q (q (w 0x15ac363496189c6 0x259611085a292c7 0x259e0a281470b49 0x25a623384650539) (w 0x8840c9496b8926 0xbee17d874292db 0x1afc00980110ce1 0x1d0e2b585608ce3)) (q (w 0x872338c00d0ce1 0x7e413f496f8132 0x27c1a649718b1a 0x25d602785e492e7) (w 0x25de219888d0fa9 0x25e629083150601 0x1afc338497b8a4e 0x25f61c084968ce3))) (q (q (w 0x57a4bfc881101d 0x5924c0c0ed0292 0x73206bc16101ae 0x6f410c498383ba) (w 0x9fc070827a930b 0x262625084d4930f 0x262e15f809b0695 0x1f8a21fc43f0b15)) (q (w 0xd122ddc7dd0b76 0x15a42b047dd86f6 0x20bc1fc498d8b16 0x66c3c9498f87e2) (w 0x264e06e818c9323 0x87a137c26f0695 0x15524cac18b0312 0x7740e44997840a))))) (q (q (q (q (w 0xfe20e4c4cd09aa 0xafe15f87d3077a 0x88c38983830c45 0xaf426a4999844a) (w 0x267615e81c89337 0x1ea24cfc7e70479 0x148a0d5c1b10356 0x220c15749a18946)) (q (w 0x249438c48838506 0x12824d1c4b10966 0xf943a649a585fa 0x12a43d449a7877a) (w 0xb741fc49a98512 0xcc26a49ab85ce 0x7842ac49ad8062 0x1eee15c87ba935f))) (q (q (w 0xdec2ac82dd0695 0x26ce27584ce9363 0x1db2408c34f1021 0xdb24dac49908ca) (w 0x26221b6c5b10bd2 0x6a43eb49898582 0x26de18983028faf 0x424dcc2dd0591)) (q (w 0xb6c16449bb8412 0x26f624f856285b7 0x187a2a9c4f50aa5 0xcc24dfc0910102) (w 0x2440b649c1854e 0x271608883dc9387 0x7224e3c5370a41 0x7261808009058a)))) (q (q (q (w 0x124c24c815108dd 0x7a42d285c09393 0x4400686749397 0x62410c49cd8da6) (w 0x273e008800d0316 0x86c10c805d116d 0x273600989cc916f 0x62a4e8c23b04f1)) (q (w 0x261c45b49d383ee 0x273e00989ce93ab 0x7b44eac9d504fd 0x70408b825893af) (w 0x156418d87a293b3 0x94413549db8aaa 0xb124eec1d9047e 0x76410c49df9212))) (q (q (w 0x278e14f84d493c3 0xeb24f2c1ed04fd 0x279e1fc82c70526 0x1be24f4c23f04f5) (w 0x279a4f5c35f06d6 0x26ac27f49e78fda 0x27be3d3855893db 0x133a4f8c1c10479)) (q (w 0xbcc19649f38942 0x27de179832e93eb 0x9624fcc29f0665 0x16344bd49fb8382) (w 0x22842c4892493fb 0x12543f9846e93ff 0x1fce15386b688df 0x280613c80dd13a1)))))) (q (q (q (q (q (w 0x1e2501c49f0d81 0x281605d80c3063a 0x149a4fec1f913f9 0x12cc4234a0783f2) (w 0x197a504c4b1052a 0x7e44ed4a0b88b6 0x71410e4a0d8432 0x16344f94a0f935a)) (q (w 0xe1c1c6829c93e7 0xbc01a821c9423 0x28560f889c69427 0x86250bc2970729) (w 0xd742404a19840a 0xa4c3d384ec9437 0x255e238895689db 0x86a50ec4eb0aa9))) (q (q (w 0x1e9c2494a1f80f6 0x288e17984509443 0x215a1c7c38f0539 0x2c163485788e2) (w 0x1402512c3ad11da 0xb9e2c481e105ce 0xeaa513c4f3099d 0xd221d5c2c50016)) (q (w 0x28a62398381013a 0x20cc164831310e5 0x127c2614a2b8b2e 0x1e663cc86a4945b) (w 0x28be36d840f0c75 0x28c6363840f0c71 0x190a519c2e30a01 0x1c5251ac407081e)))) (q (q (q (w 0x28d651a864f0812 0x28de37e841b0c81 0x28e61498297072d 0x1c2251dc3a108a5) (w 0x20c251aca35146e 0x192a51bc3f105ba 0x86251ec7110812 0xf041d64a3f80be)) (q (w 0x28fe51f821c9483 0x1d9e148880f0ecd 0x290e1bf8391137d 0x1ce2522c1dd0439) (w 0x276a39cc2910606 0x11042c54a4789ee 0xa5425b829b0966 0x1b141ae86b68883))) (q (q (w 0x292e02d80789493 0x1ada526c7d10931 0x12d42a04a4f8122 0x1f2e23a87ca8a83) (w 0x243a433c47510cd 0x11d43e7490f8b1a 0x262e23a898a8f9f 0x154a0e5c0130395)) (q (w 0x11d415f455386f6 0x29460f8821a857f 0x181a4fdc11f13f5 0xb8448e46078962) (w 0x171623a85c4923b 0x2192491c2951245 0x61c4d4486588ea 0x1fbe2cb87ee9353))))) (q (q (q (q (w 0x24ca3cbc4750f2d 0x16343994933850a 0x272e0c189ca8e67 0x22ba523c19b148d) (w 0x12ac4b048af895a 0x1aa625686a892c3 0x1a420d5c1810355 0x2405446918956)) (q (w 0x2c09340a7814e 0x10b443240a9824a 0x49e0d18990824b 0x257a1f1c3e3134d) (w 0x16ac049495f88ea 0x1b4c4e649918b42 0x1a7640c869c934f 0x260a4e6c49f097d))) (q (q (w 0x1e8a529c0390992 0xa9c2604a558522 0x2966188830094af 0x218252dc4d713b5) (w 0x12c452ec299096a 0x12cc25a855494bf 0x298e0f884a094c3 0x1e4a532c33b09a9)) (q (w 0x13fa533c1c30372 0x24242804a5594aa 0xe5c2494909899e 0x29a61498297077e) (w 0x2652535c58f0b31 0xd843774a6d8382 0x13643974a6f8c46 0x4c4ca4a718e4e)))) (q (q (q (w 0x4400985dc94e7 0x135253ac725001a 0xbcc22949df93be 0x29e6179851094ef) (w 0x53253dc00b0299 0xbc0524a7d81b6 0x86253fc21d147e 0xba40234a8183e2)) (q (w 0x1e619080789507 0x23d2542c5130aa9 0xe842b04a8788e2 0x2a2e23387d09513) (w 0x1772546c56b0e49 0x3400880130ad6 0x4c0c74a8d951a 0x2a3e258800d0022))) (q (q (w 0x622548c2350395 0xf042bb4a938026 0x28c651886b8952b 0x15fa1e4c3c90b75) (w 0x7e44ea4a9789b2 0x4042d349d58b1a 0x2a6e1b584809533 0x87a54ec58d0a41)) (q (w 0x29544ed4a9f8382 0x76412a826894ab 0xfbc42584d30486 0x20a21f4c4eb07d2) (w 0xfbe24785770782 0x191c00880130c69 0x17b2247c647001a 0x1c740098011001a))))))))) (q (q (q (q (q (q (q (q (w 0x4c006818a9053 0x44006867a9543 0x229a551c6f30026 0xbcc3774aa589d6) (w 0x2aa60e68a3e954f 0x2aae08881030c81 0x44009800d0d05 0x57c02b8076955b)) (q (w 0x414366405782ca 0x41435c4aaf8c76 0x1ada558caab0c72 0x52559c6c313ee) (w 0x1c345564ab58022 0x4c00685ce955b 0xcca55bc7190022 0x2aee1538ab98122))) (q (q (w 0x150a55ec1110499 0x4640c54abf8642 0x1c42344ac1822a 0x1692234c15f02b6) (w 0x2040b64ac3810a 0xb9405a8044958b 0x12dc259858a958f 0x17c02a89ba896f)) (q (w 0xa9c17987269377 0x2a8a564c331065e 0x1f62565c26504ce 0x81c06047d98342) (w 0x6ee0dd821c959b 0x175a567c08102d5 0x11842ed4ad188c2 0x105c40f446188c6)))) (q (q (q (w 0x118e2318ad095a7 0x1a8a2b8c5710bad 0x7144244ad1844a 0x2b5611b827c9093) (w 0x2b5e2678a451211 0x1d9256cc1f704f5 0x7ec10d4adb8292 0x1e3256fc7b715bb)) (q (w 0x27c10d478d812a 0x2b8e4d689de95c3 0x22be2088417115d 0x284572c1c10439) (w 0x289e0de8a2695cf 0x2ba650e820513b5 0x155a575c52b0a19 0xe0424c4aed8722))) (q (q (w 0x11cc4bf8aef88e6 0x2bc622a849a92ff 0x126424a84651421 0x2bd6440880f15e7) (w 0x86257bc35f0901 0x6a410b4af98352 0xdae1b5884c95f7 0x203a57ec10d0b35)) (q (w 0xc44c14aff86e6 0x2c063b684929307 0x1252581ca110935 0x2842219c8c90866) (w 0x2c1624a8497086a 0x13a2583c10d02d9 0x2c2625f84c305a2 0x155c3ca831f0539))))) (q (q (q (q (w 0x2bf60848afc9617 0x9323b0c4730ec1 0x1f5424c4b0d81f6 0x1194233876d161f) (w 0x126423387d49623 0x6bc1244b13892e 0x2b0e0458ac2962b 0x2c2a43fc39110fd)) (q (w 0xdfc2ac4b0b878a 0x16c42f8841e962f 0x156429d88de8be3 0xe241c748df8aae) (w 0x30258cc8df071f 0x127c5754b1b80de 0x2c7624f856695d7 0x120258fc1130ec9))) (q (q (w 0x942d24b2188aa 0x21160f088449647 0x2c22592c49f0a21 0x2ca62d48b278c02) (w 0x1c1a595c4f90539 0x1f5424a4b2d844a 0x2c160bb8b04965f 0x2712598c3a10f5d)) (q (w 0x165c13e4b33888e 0x2cde22d8784966b 0x243259cc3a10ac9 0x254a486c59703ee) (w 0x14c4994b3b81f6 0x20e444c824a9267 0x22662cb86190222 0x2af259bc143166d)))) (q (q (q (w 0x1e6410e8b3d8352 0x1dc43de807b0102 0x1e6644c83d11042 0x86410e80a10315) (w 0x9f259fc78f126a 0x2a342c04b4184a2 0x165c5a0821903da 0x1ec5368b3e9683)) (q (w 0x52c0a4816b08ee 0x6a536cb410286 0x5f45368b3f8446 0x440c4825894db) (w 0x2d065488013001a 0x29b61e8840714d9 0x70410f80a108ed 0x1dd62cb81ed0eea))) (q (q (w 0x29b45a1ca75167e 0x101c4104a6d87a2 0x97c0998a6c968b 0x18ba3ccc79904b6) (w 0x1e663cc8a6d968a 0x25b25a3c07b02d9 0x81413f4b498b4a 0x2d36505847e9697)) (q (w 0x5c45a7c669080e 0x242c59a47998f32 0x176a5a9c11116a3 0x28410e4b5588be) (w 0x2d4c0a1883896af 0x88c3524b538d76 0x96c352caad0eea 0x188c1e88b5304be)))))) (q (q (q (q (q (w 0x5c432f47758f32 0x1b123bac7990eea 0xf823ccc67109ee 0x6a5acc283050e) (w 0x6a41088b5b843a 0x7b459f4b5d80f6 0xd94113876896bf 0x2084240840507fe)) (q (w 0x2b44264b6188b6 0x5a4088816b0c32 0xa6403b40ad8286 0x58c10180590396) (w 0x2b413e859704fe 0x99413381370b2e 0x1dd413181710eea 0x1de29c852480b3))) (q (q (w 0x1640a188390ca9 0x4de4f2801a815b 0x195429cc22f10b5 0x1660568059166a) (w 0x162056c0510425 0x1dd202cc77504c6 0x28410f477584c6 0x1dd402c8b5296c7)) (q (w 0x1dd6203847e80b3 0x27ac30f835d0c59 0x2d9e27589da96cb 0x1ef2279c4f309a5) (w 0x5c42354b6996ba 0x165c0a8827c96d7 0x2d7c3384b6d88d6 0x54413f85390c32)))) (q (q (q (w 0x99402c859702fa 0x2db402c8b6b04ce 0x1dc423f417d80b2 0x16422a83d110b6) (w 0x1645b6817d045e 0x18ba29cc26302fb 0x1dd411a83d11686 0x97c02c817108aa)) (q (w 0x164235817d0a72 0x2d4c0bec05916da 0x188c12f86a488d7 0x8d432f83d102e2) (w 0x1645b6817d08d6 0x5f627b855880b3 0x7b410d446b8706 0x1a96038829c8a73))) (q (q (w 0x8723bac1051385 0x445504b438372 0x5c459f86209543 0x16623a80590cba) (w 0x25525a9c5df0561 0x2d740b64b5f853e 0x97c12d8b4096d7 0x2dbe203858096db)) (q (w 0x11fc0b4844707b9 0x2dce111862296e3 0x187a5bac35d0905 0x165c5a54b778446) (w 0x2de65b284809697 0x16a42ed83b111bd 0x18941a7835706a2 0x1204110861d0c26))))) (q (q (q (q (w 0x6c5bc81a30446 0x2dcc00d8b7708b6 0x5325bcc01b00b2 0x81c4c380bf00ba) (w 0xd3c3338557040a 0x261e2cb82250902 0x89424088510ccd 0x6c4c38b4b16f7)) (q (w 0x2de40b8865f1416 0xd3c4774987827e 0x2a8413d48ef909a 0x12dc13282670396) (w 0x1642cb84770862 0xb1c1fb4059930e 0x2de61af884c930f 0x2df60c181810425))) (q (q (w 0x23ba5bfc2230c5d 0x116c3e188ef8ad6 0x6c5b9801b16fe 0x14a45bd4b7f80b2) (w 0x19a432f856b0b2a 0x5c402c801b1416 0x2d8430d405996fe 0x2d8633986c90da2)) (q (w 0x6c5bdc0810c35 0x2e064e186ca96ff 0x186a5c1c8770bb5 0x195a5c2c01b0446) (w 0x1645c28b8782e2 0x12bc255857c80b3 0x242e485827c970b 0x6c11188990c41)))) (q (q (q (w 0x2e260a285d09133 0x188244cc2631131 0x6c44c822314da 0x165418688be9133) (w 0x2e2e1b3848294db 0x19c25c6c1af1579 0x11ac5c7cb1b04ca 0x1ec5c686c50706)) (q (w 0x2e3a5c6c16d044a 0x259c4b64b8f8706 0x1ad433786bd021e 0x2e3c03d816b0222) (w 0x2e3408886c508d6 0x89400d4b8d844a 0x2e462568594971f 0x2a3a5b4cb691579))) (q (q (w 0x2a9458d8b9384ca 0x1b14360838308d6 0x2e3403d8b8f16d2 0x20325cac16d0036) (w 0x1b0411286c50706 0x6c5c68b950222 0x2c6c132867e971b 0x894383838308d6)) (q (w 0x155a5cac01b00f6 0xe0c235867f1696 0x8940a1870704ca 0x6c5c68b9502d6) (w 0x21a45668b92971b 0x198c1c1846b154a 0x2e3c55e81af0cce 0x195403d801b00b2))))))) (q (q (q (q (q (q (w 0x226402c8b8d0f7a 0x16444c8b8d0caa 0x226402c8b8d0cba 0x6bc1588762959b) (w 0x5142d38abd0bc2 0x214045811102d2 0x101c20286970dd6 0x5a4599847e971b)) (q (w 0x5b400d8b8d0222 0x1dc44104b338222 0x932566cacd1666 0x214108896515fa) (w 0x2dae5b5824c9667 0x1164240830708a1 0x1bfc36f8b32971b 0x259c0b54b338cfa))) (q (q (w 0x5b40868b9392da 0x19f435c8b33172b 0x2b34599c6df0dfe 0x98c566c4770036) (w 0x2e660f9827e972f 0x2b6a49cc5971271 0xd3c4264adb8296 0x2f25cec0c31737)) (q (w 0x12045b6834f00de 0x116c01e81170136 0x2cde59b870115b6 0x9fc13e81f30319) (w 0x2dbc53a4b9f8b2e 0xce40614b6f951a 0xce601e809b0076 0x94c19c8b9f16dd)))) (q (q (q (w 0x97c13e823904a2 0x25b219cc9390b2e 0x105c208830d0bae 0x116c23f84810b2a) (w 0x1bfc33e87090ad6 0x6c59b83390dbe 0x29ee0048a7a8673 0x148259bc2250ccd)) (q (w 0x165c5a5852183ea 0xce45a7865c96df 0x16444c8acd172e 0x80c0ad433988ee) (w 0x2e6244cc59704fe 0x16a42304acd8b2e 0x340098ab4969f 0x2e5e1918476956b))) (q (q (w 0x2c0a743398672 0xe0c58d4b998012 0x4c008814e973f 0x2dfe5bf816a9743) (w 0x3041a78b2102c9 0x1bc05d813900de 0x99c1328b7f1742 0x16436988890286)) (q (w 0x19d209cc1430672 0x2c6e58d80970136 0x1bc58d80e902b5 0x2dfe590815c9637) (w 0xddc5bf80f30539 0x68c58d834f06fa 0x99c4d3437780de 0x1b3402c8b6106ee))))) (q (q (q (q (w 0x4e436582650672 0xce432b8b970672 0xdde5a286da8273 0x2c6e2e985eb06e1) (w 0xce409c83770d99 0xce618389328273 0xdc21bbc56b14d9 0x2134169841f051a)) (q (w 0x16a42f985ef1042 0x4ac11282230442 0x1bc433c83d10036 0x2d22146c13908ea) (w 0x107e112871f0dd2 0x17ce38b86e51691 0x17cc25787350355 0x203429484d70b2a))) (q (q (w 0x8420f85570ab2 0x9fc0f282130302 0x5ac0a18147028a 0x165c0b6884d069e) (w 0xcba2f9c09108b6 0x2d862408b498892 0xa3600d85f30519 0x1a5c39186eb1729)) (q (w 0x2dfe37d80910be7 0x2dfa5cac4ef0ab1 0x1b1c00d813908ea 0x2d2c5484b7f851a) (w 0xd3c13e825f0aae 0x165c0b58b610286 0x8943988725172f 0x2dfc23a86fb0122)))) (q (q (q (w 0xa36146801b0272 0x105c4b38b8d06e1 0x2084426896d0bde 0x88411182250b52) (w 0x17be37886790dba 0x50c3a9c7530425 0x22c0b6816b0042 0x17be23a85970bde)) (q (w 0x200c40082871725 0x160c2bf8411095e 0x1ba457e4b7f8122 0x135c27385590bf6) (w 0x84c5be81af16fe 0x2d8413f834f03ca 0x5ac5698143028e 0x165c5b58109021a))) (q (q (w 0x20442bf44e78122 0x89411084e696d7 0xa3400d81390bde 0x259c010875289cf) (w 0x25b40b5816d0286 0x2d823a9c0910b2e 0x1d4a5b5c16b16d6 0x139c35a866f0d7a)) (q (w 0x6c14681390bde 0x107c5308b9689cf 0x9fc0f282130042 0x5ac0a18147028a) (w 0x6c04885971386 0x1a1c5cb8692883f 0x6c0488225083e 0xa3400d85ef09ce)))))) (q (q (q (q (q (w 0x11d4365428d8272 0x139e4698532883f 0x115c23f83b90766 0xd5c57e87730c06) (w 0x1acc0a3835d06a2 0x2d8433986c90da2 0x107c04889c302d6 0x14ce00d8139051a)) (q (w 0xa3429982630db5 0x25b41a885708a67 0x1a745b58b6115a6 0x24436886c90ce6) (w 0x1b2c00d82250db2 0x4e4146853308ea 0xa365b486ba8273 0x2dcc00d45338272))) (q (q (w 0x1d2c5a545718272 0x2e7c2ab807b0bdf 0x11dc1c1825f155a 0x6c112871304b6) (w 0x16429985710cbe 0x4e436781390dfa 0x84c55381ea80b3 0x16f401180210666)) (q (w 0x51c4b6896512ce 0x1a0438589c302d6 0x11d437780910dc2 0x16609c80590036) (w 0x113a09cc1e11081 0x25ea262c451098a 0xe8440045338b2e 0x180e15384c28ae3)))) (q (q (q (w 0x1a7637b852b0df1 0x207a3a5c73702b9 0x4c2ec4753880a 0x159a40fc011001a) (w 0x1ba43b448418742 0xaa4bdc6930e3e 0x6a44f1402b83b6 0x51c17b845283b7)) (q (w 0x2d860d789cc93c7 0x1cba5b5c49f14f1 0x2dce393872d152e 0x1b5436c8a970db5) (w 0x2e4e01a814096ff 0x165c2998a5d1541 0x4145b84a5d951e 0x1c8440f4b718812))) (q (q (w 0x2e5e1538728903f 0x2e7e31f841b0df5 0x2ad25d0c41b0db5 0x107c36646278c4e) (w 0x2d3623c8b4c956b 0x3e25d0cba10c75 0xf2e0ad81610796 0x151e2ca85470af9)) (q (w 0x1dac5d1c3150aad 0x23841fc47978f2e 0x2dee5bd816c974b 0x2e9615e89a31749) (w 0x1d22465c2fd1195 0xaf44d188e1123e 0x1440b548e18972 0x12e45d24ba78426))))) (q (q (q (q (w 0x8f401c899e974b 0x1ffc39846998d32 0x2eae15e83f89753 0x2a4a5d6c1fd0a4d) (w 0x276a549c011001a 0x151c23e4baf89de 0xdc1f587f688fb 0x1cb42b589bc8a8f)) (q (w 0x26f60a486348fef 0x1b3251eca3d0e09 0x19725d8c63b0812 0x11a5d9c6310812) (w 0x11e05d80c105ca 0x1e2541c1e31505 0x9c5634079840e 0x2afe1038abe958f))) (q (q (w 0x13b2566c14b1599 0xa6444644ed852a 0x1e4e5308792911b 0x29a2495c2951255) (w 0x60c4964a69877a 0x22fe25688be925b 0x2bd24bfc17112fd 0x29843ac4af582e2)) (q (w 0x2ed62c6827e8eb3 0x237a588c4731621 0x68c58c48df8346 0x2e9623a8ba49633) (w 0x1d9a470c47511c1 0xb844954767852a 0x24ae5308b0a85c3 0x1ca250bc293142d)))) (q (q (q (w 0x2c2e39887f78fee 0x2ede14189550dbd 0x1c1c3efc56b0fbd 0xa025dcc64d0e62) (w 0x8145504bbb831a 0x2efe2958710977b 0x110e24c88630885 0x2322431ca2f0d99)) (q (w 0x270221ac495086a 0x2d6436f4a2f86c2 0x4c0c489de9783 0x2f0e547800d0022) (w 0x6325e2c1b90ef5 0x70c4844bc78472 0x1b3420386ce9793 0x2f3600386a69797))) (q (q (w 0x220a52aca550f25 0xeb2012c4bf004a 0xa7c458488394d2 0x236e1fe88da9163) (w 0x19fc53a84071559 0xf5e1eb84bc94d3 0x1cc438384070e25 0x2f2e5e586da979f)) (q (w 0xa7c2b387d70985 0x1f5e1fa83f90736 0x25456e4bd1893e 0x1cf443d873e95bb) (w 0x80c023473f8ffe 0x298c10c4bd38436 0x1cfe23c873e97ab 0x2f5e11c811d0fd1)))))))) (q (q (q (q (q (q (q (w 0x24d25ecc1fb15c1 0x46c3bc47e78fce 0x2f7654b870297b7 0x2dcc4a084611209) (w 0x15840c382890952 0x2f7408d83f50736 0x105c20383fd0ad6 0x2dce08d8bd0920b)) (q (w 0x225a482c8f51209 0x46c1fa872d0736 0x1ca42b58bcf11ea 0x11e43ff83fd120a) (w 0x15ac5bf473f8e7e 0x964072823c920b 0x1cfe39f890496ff 0x9fc13e82390315))) (q (q (w 0x2c7e08d8b1e920b 0x1b3244ec0971139 0x2f461fe840707ea 0x2f7606d8b1f0c69) (w 0x18d25d0c11b1741 0x5c40ad463597b6 0x7e411c828097b7 0x664095827097bf)) (q (w 0x28ea095c635032a 0x8943984635809e 0x86a5f0c73f0d62 0xdac3178be3812a) (w 0x2f8439f873103ee 0x1c2408e80e697cb 0x3b422683a10736 0x2d0c1a48a7505da)))) (q (q (q (w 0xd3c37d809d0a72 0xdac2408a1b0c5e 0x8e4398866908b6 0x2f8439f8be50bba) (w 0x2f86067845294eb 0x236e23f88db089d 0x29d639f8a750db5 0x236e0b480fb11b5)) (q (w 0x29d439f814b0cd1 0x19a25f2c73f0db6 0x2f945f3c5dd0292 0x1cfc36d8a750e7e) (w 0x29d60fe827e8e7f 0x101c32e4be58b1a 0x159a5f4c45b08fe 0x169c5f5c185030e))) (q (q (w 0x43c08582a50bb6 0x2fb61d0895312aa 0x158c1d2830d061d 0x1b7c2b585050b2a) (w 0x116c426830f8dfe 0x105c3818705093e 0x2fbe41084070822 0x2fa44878bf1848a)) (q (w 0x106c5b98630921f 0x199422d847f07fa 0x243c5f28b738cc6 0x239e03388e697cb) (w 0xd2c1a482b50c29 0x1ec5cf838317d3 0x46c0b689c30c1e 0xff424f87d701f6))))) (q (q (q (q (w 0xddc2404bf38446 0x2fcc38d86e708b6 0x105c208841b0a8a 0xf0c1df816286ef) (w 0x1a408d83f5075a 0x88c1bb873d0c52 0x11e400d882107fa 0x2f94487800f0e7e)) (q (w 0x3ec50f816c86ef 0xa4c3c782c68e7b 0x1cf41fa83f9075a 0x243c007882107fa) (w 0xdde47a837703ee 0x1c0c382849f061d 0x12042038411082e 0xc3e23c8a0b08fe))) (q (q (w 0x2c7239ecbd70255 0x1cf45f8490f8742 0x16344824b1d86ee 0x2eea58ec377163a) (w 0x2eee2c68bdf03f2 0x2f7e58e837717e2 0xfd41fc83a70eb1 0x27b408e882107fa)) (q (w 0x4ac08e89350372 0xddc39f8b1d17be 0x3c59d899e86ef 0x27b61bb86cd080e) (w 0x2c76241834f1025 0x2e844cf4b3b8e7e 0x3c4f68b3b133f 0x279c3e349ed86ee)))) (q (q (q (w 0x3c4cf882093cf 0x116422b8bec933f 0x2e1436a804908fe 0x2e163668407176e) (w 0xd3c24084590d21 0x61c144821b11ce 0x27c20884c30982 0x8f414f81a90daa)) (q (w 0xff45d083f913ce 0xddc5c2800f163a 0x2f424f6c9ed0e7e 0x1b345d083f90d32) (w 0x1a6659d83fd080e 0x2c764398ba30689 0xddc5c2cb450d99 0x2dfc25287589747))) (q (q (w 0xff45e883f9074e 0x2e8c095811d1676 0xdde39f89ed06ee 0x24123acc1b90431) (w 0x1ec41a24905927e 0x101c456865c927f 0x52c22d847f07fa 0x5245a648ad8286)) (q (w 0x101c56d830e93db 0xddc122873d1042 0x22b45b983ae861f 0xddc187800f0296) (w 0x52c5a6430f8d32 0x27b4095469986ee 0xddc122869917de 0x3c03188b68d33)))))) (q (q (q (q (q (w 0xfd2031c30f06ee 0x9140318bef17ba 0x106c20383fd06ee 0x116c46d40638d32) (w 0x50c03180e3075e 0x279a031ca6b06ee 0x23d4031430f9742 0x267a39ecb850d33)) (q (w 0xc3a39ec73d0d32 0x101c366873d17b2 0x1a64031800f1042 0x2f44071812a80c7) (w 0x101c20d86cd17ba 0x1a641bb80631042 0x4ae19b830080c7 0xd2a187c3831139))) (q (q (w 0x1bec03d829f0706 0xdde4e1816d07c2 0xd2c05e82df1135 0x16761c180970b3a) (w 0x1d4c17783ff0ee5 0x167437d8abb10ea 0xddc085810f0b36 0xe845b8864f02e2)) (q (w 0x1c8c37586970e12 0x1cac33480690092 0x279c07d89c28b3b 0xc3c5f446998df6) (w 0x167434c8383012e 0x177439f82230c5e 0x167603186b100c6 0x18bc3c78b790df5)))) (q (q (q (w 0x177436d81f717c6 0x1f9a2cec0630b3a 0x18bc1d0837701f6 0x1cfc5eb82230e12) (w 0x1b6c03186b10b3a 0xab4489437780c6 0x159c11985c9000e 0x2eec397849f13c6)) (q (w 0xe843758697048a 0x3c39587090db6 0x18c1bb859d018e 0xfe410a83e2800f) (w 0x28b414f827907f6 0x2eec49a872f0352 0x47400787250472 0x16741bb80070db6))) (q (q (w 0xf82003c0630e56 0xa9c1ff860d1232 0xfee1d088750ea6 0x2eec13c81ed14a9) (w 0x39412c81b90db6 0xfec384811d0f8e 0x1a5c39f80070df6 0x31c007872b0e46)) (q (w 0x1e03183770b3a 0xdde018802f0479 0x1f4a1fdc1c71311 0xafe15f800b075a) (w 0x26822cec00b0fe1 0x10a425b46998a86 0x109e21388648d63 0xb1a39ec16302f1))))) (q (q (q (q (w 0x63c4cd475385ba 0x1f1e15e88a1131e 0x1ca21e4c3c90fc5 0x1abe35786c5162a) (w 0x1f9e0d2819f04d1 0x18643f8c22b0d89 0x226e27588f890cb 0x2a9244ec52b0a1d)) (q (w 0x25a424a48a1948e 0x236e16c83f0915b 0xfe243ec28910f9 0x191a489c033005e) (w 0x24ba48cc6bf0206 0x5d431d861b0206 0x6bc109498982e6 0x2c06e8986933f))) (q (q (w 0x1f8e25b87e2930f 0x202a4f6cbbf0e25 0x12cc4534a6b85e6 0x502453c4b1033e) (w 0x2162552c0e9022a 0x66c5d7485986be 0x2cee0e2896e962b 0x52c0a4818b116d)) (q (w 0x1a403781fe969b 0x240e48183f496e7 0x13ca5bcc35d0e59 0x71426a44f3837a) (w 0xbcc5bc4b858586 0x19ea5bcc3330662 0x425d0c14b0292 0x40c4e14ba3959a)))) (q (q (q (w 0xefc1e28830975f 0x1ca40d786c4976f 0x20c45db8a249777 0x2efe2b586fa976f) (w 0x247e4b48a8b123d 0x5b4126807b15f5 0x27ec08e818a97a3 0x27a45a049fb84b2)) (q (w 0x2a7a5a0c9e10b2e 0x86c00d4bdd805e 0x20cc00489b697bf 0xc40e649b79456) (w 0x28fc052821c97cb 0x15444304be9839a 0x260c10d4551870a 0x2b2438249838432))) (q (q (w 0x198a564c32f05e6 0x28ba5f6c65b054e 0xa9c3b14a2f8106 0x1676017859c97df) (w 0x244e23a89130f8d 0xcc25f8c1ed0411 0x90c54a48b19162 0x10642ed4bf39096)) (q (w 0x90c1344bf58826 0x86453189de97ef 0x24ac24c4bf99676 0x1e4608e879097f7) (w 0x2ff605f806f02f5 0x233623a811f1199 0x12025ffc0910661 0x2fc2600c35108b2))))))) (q (q (q (q (q (q (w 0x11d41fa4bf180de 0x26ac27e4987930e 0x118402985a69357 0x1742601c481065e) (w 0x30a1dac3b501a6 0x50c13f4bfd97fa 0x301e29b8a1c980b 0x5a25d5c4751755)) (q (w 0x32607e812d0192 0x9340c980d51645 0x160c27283dd07be 0xc6c292412d8496) (w 0x302655f81649647 0x1c40ae813b0189 0x302e407849a8277 0xc440954c0d82ee))) (q (q (w 0x303e0e087508257 0x30465b1809f0319 0xd3256cc25115b1 0x16344ac426f84de) (w 0x304e0e184d492b3 0x20fa60ac03904dd 0x76c1f0483f838e 0x128c2a84c17849e)) (q (w 0x165c50e85550aae 0x2445ad455188e6 0x127c3974c1980f6 0x13ac4bb884a9837) (w 0x307e1898300983b 0x29ca5d6c58d1759 0x2944539c011001a 0x265e4cb821a9843)))) (q (q (q (w 0xd2405f805b00f1 0x309613181789847 0x2a82613c3a10e0d 0x213a614c26704ca) (w 0x154c3d8829d10d2 0x21a610c801a909f 0x87c00d4c2b8352 0x289651283a8985b)) (q (w 0x1e9a617c0910035 0xc444304c31896e 0x98c31f4c338a3e 0xe845df8560986b) (w 0x211c16c84cc986f 0xb1401987509873 0x30da265c4cb05b2 0x2af435b4c3b893a))) (q (q (w 0x1bb261ec1a90386 0x30ee23984711876 0x30e417181390a01 0x30ee23984711876) (w 0x1bb437b849f186d 0x11cc61d86f508e2 0x30dc4548c32986f 0x1bd426c834f0b2e)) (q (w 0x11cc37d86f91876 0x160a454cc3b0946 0x11cc23886ed081e 0x160c20586a8986f) (w 0x19e436e82290afe 0x11c437d84d90dda 0x1bec26c854f08e6 0x44c5b646a988e6))))) (q (q (q (q (w 0x4443c3812c9877 0x30dc31f8c3b0d6e 0x14442a4852d05ee 0x7e40c586f70a1a) (w 0x1bc40f281f703da 0x1bec37986790dba 0x30f44ef849d0452 0x1a8459d84710dda)) (q (w 0x8643658473044a 0x1bb411286a1187a 0x1aa437a847308e2 0x25a424d412d88e6) (w 0x1aa61d0894a8a5b 0x4b6239812d0df1 0x1bb43c3cbbf0ea9 0x11cc238859708aa))) (q (q (w 0x1bb261bc4730d96 0x30f623984710742 0x51c3a383bb089d 0x179c2d9859b1296) (w 0x43c166875d06de 0xff41ee83db0216 0x5dc606849b060a 0x30dc61e88a50c7e)) (q (w 0x1bc423c80ab025a 0x1be437986790dba 0x11cc23886fb0dda 0x8ac30f412d9152) (w 0x11cc09686f908e6 0x2b8c52284ce825b 0x1ff431f43059212 0x11cc365436f84c6)))) (q (q (q (w 0xab411589908bcf 0x5b41128147028a 0x1d1e08287fd07c2 0x10f44a981050c7d) (w 0x218437b475d87fa 0x18fc0b9849f1812 0x196c2b08297079a 0x90c2bb8747087e)) (q (w 0xe843ae858b0ad2 0x1b742cb86f50946 0x1bb437c86f30cf2 0x1d1e096847308e2) (w 0x22a6266849d1319 0x22a44a5c29f07c1 0x10f413186b70222 0x11cc23886ed0742))) (q (q (w 0x1bb44a584cc9153 0x162a4a5c5690c16 0x18fc082894b0eba 0x11c437683a11152) (w 0x1d1e3a3812d08e6 0x1d162cb87450ff9 0x2b2c13d81ed171d 0x1be42cb87450c7e)) (q (w 0x179c09684710dda 0x444125822f08e6 0x1adc23984710dda 0x2794350475d88e6) (w 0x2a8c1b78143044a 0x1d1c0f0875d04ba 0x1be4376812d0bce 0x4b623884730b2e)))))) (q (q (q (q (q (w 0x117422989e31711 0x234c15482a108be 0x15821b7c2f30c1a 0x1442350c4af0952) (w 0xdba3a3c183030e 0xe8430686a10506 0xf821b7c2f30e8e 0x1a86229816f0656)) (q (w 0x155a3a3c4a313f9 0x237433f475d8706 0x7e410c8985098e 0x237601e80c29153) (w 0x2b6c56a494b8132 0x25a4606498d8eca 0x30406183210082 0x30340ab87a4948b))) (q (q (w 0x16345b94b8980e2 0x8fc3d2815b04f2 0xbc05e4c378482 0x25a421a4c3d8282) (w 0x8ac38344358ece 0x1bf457a84350c42 0x1d9e38083fd1042 0x3ec0a081530175)) (q (w 0x50c0b5816900f6 0x54c0178140987f 0x54e01e80c50186 0x30fa568cad10e0d) (w 0x1b3456d803d0ece 0x2b461c78ad08ecf 0x2162455c8ab0281 0x30640b6485985e6)))) (q (q (q (w 0x31261fc0fb03b2 0x3cc508849b02b2 0x1bb40b88c3f0282 0x25fe01f870112fe) (w 0x1214245813b101d 0x4ee0b8870112fe 0x121440780710c6d 0x12163808af502e2)) (q (w 0x126c50880f31155 0x18de01e870102e2 0x55c0aa84871879 0x50c56d803d0c6e) (w 0x5563808af502e2 0x3140378b890cfd 0x5c44b484870082 0x55e3808af50b2e))) (q (q (w 0x57c24d80f31421 0x5c4242815502ae 0x2f20abc7010d9a 0x122c40780711112) (w 0xfc09d814302aa 0x5c43808af502ae 0x2740dd413b8d9a 0x2b6c3b3847700b2)) (q (w 0x55609d81710d9a 0x5b20abc0b10e95 0x1ec0a081bb81f6 0x18de1c78b2c890b) (w 0x1a404a8ad10189 0x3a40798701032a 0x1d2e0b8803f090a 0x18dc06282eb0d49))))) (q (q (q (q (w 0x26401986a303c2 0x1c0424280f30e96 0x1562242c03f02e2 0x5c40f0813d02ae) (w 0x1c41c480c4827b 0x554380813c82af 0x2544384413d890a 0x1bf43808071086e)) (q (w 0x1c1c24283fd0276 0x250c062413d827a 0x4ec37e8171027a 0x4f624283fd007e) (w 0x30c1a78b2102bd 0xfc09d86fd02e2 0xea0aac13d02aa 0x1c40ca829d05b2))) (q (q (w 0x4c40ec80bb00d2 0x3a4079803f02e2 0x30c0aa813d0e02 0x4c601f8171027a) (w 0x165c46b87a50d99 0x4c436685390cfe 0x1ffc384413d81f6 0x5041fe826502ab)) (q (w 0x3c409e898d007a 0x165c48685390cfe 0x4f6366813102e2 0x11a41e28a130281) (w 0x14e433f80f102be 0x1b34098813b007a 0x6560b8813d0ece 0x8dc07381351739)))) (q (q (q (w 0x11a403483bf0eca 0x19fc078815f02b6 0x4c409d86fd0a72 0x5c409e87670d9a) (w 0x286c3764135832a 0x11541c7874f0e0e 0x19fc0378161017a 0x5c438080f301e2)) (q (w 0x1bc61b867e817b 0x1d9209ec17102b6 0x274433f803d03e6 0x4f407480f1017a) (w 0x4d402c87670262 0x4ec37e86cd02e2 0x4d603d81ba817b 0x25240a0413d817a))) (q (q (w 0x57c0ad8455015e 0x2f409d86fd02e2 0x26c23b40af827a 0x4ec0b88adb0ece) (w 0x31209ec0bd0d9a 0x65601e8481069e 0x6543b2805f13a1 0x19fc037816108aa)) (q (w 0x4f405780e901e2 0x4ec37e8131017a 0xb12057c6cd02e2 0x2fdc2c540bd8066) (w 0x86c5f2821881e3 0x4ee072823a8263 0x114a09ec1430f49 0x6561798a790abe)))))))))) (q (q (q (q (w 0x188412680af1561 0x11a635c822b0cba 0x5b40b4801d12cd 0x19f437f81931562) (w 0x11a611484690dbe 0x2be23480af0cb9 0x2be057822b0c41 0x8742ac833b09a1)) (q (w 0x11a633f84ef037a 0x2302242c2f30a1d 0xb6405e455f83ae 0x6f45ca821d09a2) (w 0x6844ed40bd89de 0x7b419d821a89a3 0x13ac2668469101a 0x23e426884698e12))) (q (q (w 0x18de38484eb1096 0x90c491846911b1 0x1b3431b87090b0e 0x19fa234c0af0e0e) (w 0x163450a81f913d2 0x1c1c3848a2708d2 0x1c1a234c6cd015e 0x15fa2c3c0af0ab2)) (q (w 0xcfc61c463789ae 0x149c2cc84cd0b0e 0x18dc36681f90b1a 0x133419d8c38867f) (w 0x86c2bf84d70ab2 0x10d22c3c0af0e0e 0x18dc4ed443582e6 0x161c352c1ed0c6f)))) (q (q (q (w 0x1b34234856b067e 0x1a9219fc0af0e0e 0x2bc38386cd03f2 0x66c4ea89da88d3) (w 0x1b3423481311306 0x11a619f80af0e0e 0x1bb22c3c58d13d1 0xd3c19b82ed065e)) (q (w 0x156403d858d0a4e 0x4c44c1821b148e 0x1a9605787070d9a 0x158c5ae824702d9) (w 0x276c24f84d7097e 0x1a940fc81ed0e0a 0x2bc38386cd0d72 0x11a4384833f0e06))) (q (q (w 0x1bb41bf86fc88d3 0x176c1a782a30902 0x164429785570b52 0x12fc28681ad0a52) (w 0x276c24f84d7097a 0x7940fc81ed0e0a 0x19f437f86cd0d4a 0x2bc38386b90dbe)) (w 0x15ac384856f0e06 0xd6c33f08d2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,74961887318280648151580769),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,1425454),(18,17282053281010712182678097677928431687),(21,126455515504777),(35,50780788066544879878111366),(43,66498447125093785481150608),(44,123160269013145),(49,74961887318280646809296993),(59,9224430495480707129514),(60,130302598029450),(81,8375821722944515186886),(83,113261375783055),(84,117659959230615),(86,211690075019395083),(87,117659958911062),(94,72846304045474638944657577),(100,5905784851),(107,990879889489027212),(120,9187523502580377649304),(146,136903627759817),(147,1117025214578606253),(149,114912589373578),(150,131956496654414),(152,1035927981598785704),(154,1237135),(155,1126002722790916142),(156,15503999145),(157,116010692018355),(158,137451504312347),(169,534852967017569493424480067719),(170,136353803862102),(171,8892253969423082332296),(190,136905372598441),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(201,222108060024866),(202,481928594260836378),(203,95117554827398),(204,99515601338502),(211,194620672491619),(213,31133529501154859706105866),(214,1017931175745151062),(218,10846928735012546469894),(219,10847144912192706764806),(221,1237006),(228,4685796232026425186603036470329518),(229,1026919683100868776),(230,1035927981128999046),(237,127008760193063),(244,163830319898634),(245,163834346430474),(255,1053937981860438154),(256,1053944578930204810),(278,4132521057765128683536),(281,168228903346194),(285,100067639189650),(286,837770147146154130),(310,16644489368),(311,8634076139426088599690),(326,123157516910679),(327,14794739153262386675778),(343,12027664488512367419398),(344,12027736546106405347334),(345,12027736550504451858438),(351,118211392749703),(362,463924643125338182),(365,1035947225669755014),(368,16711819465),(371,16108036313),(380,12175328513094859710474),(381,8670969627573977735313),(386,614090803558139187331616596134),(391,8892389111500119351435),(402,508965588745068623),(412,262473514573408822846990909467),(437,7584096273),(438,2271877492634163252127011237855298),(439,7181361231),(443,837770145803919495),(455,1085492868750647441),(460,1103507267864068296),(462,247614305056154502556540813318),(469,7896161342680993431751),(474,16617236416925606785221221818539524102),(484,75264487744119320163844296),(485,54407565547911714012545164),(491,3837386691975249059863),(497,8412692696942356586638),(500,75264524642108318028071063),(503,1103503968926335111),(505,72846340947973834312122568),(509,1053969320290738311),(527,122609976426574),(530,1026940026482163865),(531,123709488226505),(535,127005875364010),(537,75264524628598619127906464),(538,8892357587953001930905),(539,1121521666105114777),(543,1121523865866707160),(544,1121522216330772632),(545,614086269754220192650973413528),(560,15052993577442286829634),(561,14942313113000029519938),(565,1121528812259319953),(566,62128917250065),(567,8302034751048058667164),(574,4464634545523403751512),(578,59380809195562),(583,810742502202212376),(592,1917155),(593,1884387),(594,136355079839911),(603,16711983320),(610,30226540047099247187935238),(613,4766938253770728806273945974562991),(616,132506856521909),(621,508966138433773641),(624,544992186337779753),(627,110016529734010096818184268),(628,13282196226605859799080),(630,132506655137993),(633,1121523314097250473),(637,1117024664621465768),(638,1080992019110232232),(639,1117020816129196200),(640,1117024664621220008),(642,63778855813202),(656,9224435015574619644077),(662,68917073725758914400878749),(665,8670987650768647307402),(668,102816082665614),(670,131957302051020),(671,131957302050988),(672,130307833176236),(673,131957301805228),(675,119310837670039),(680,9187564045975697498335),(681,1121528814205788361),(687,4132543606553617956898),(696,6510272586),(698,16645005492),(699,16443408564),(707,129205167104170),(717,14351864145614343323654),(718,122060220260487),(719,14499438098204019736582),(720,14647012050793696149510),(721,213311967002658),(722,14942159955973048975366),(723,15089733908562725388294),(724,224856839094306),(726,216060746072098),(727,220458792583202),(728,14499591248083033849922),(729,3187015),(730,1004405532986228875),(731,3186983),(732,3285287),(733,75264487744119319828267208),(734,3186987),(737,3350827),(738,972895730972352647),(739,3186995),(742,3350835),(743,1035908187906162790),(744,2028448957264014187361744988487686),(745,14647165200672710262850),(746,3285329),(747,14942313105852063088706),(748,1080944184179867760),(749,15052993570294320398402),(750,1116972981198831736),(753,3187019),(754,262466865186225991416331452422),(755,123710024925262),(758,1053922586415644778),(759,1067475719784079374),(760,2434136767347830231678982132613144),(761,1116958681976922126),(762,549710062648836114465542234251),(769,463924643528040486),(771,1126029664449683595),(772,122408203798455938494070850),(773,15234662482),(774,391858252860178502),(778,74962293200719307437859016),(779,999917878961135639),(787,810742502202146832),(794,47830500761611),(795,1085496164600455284),(821,9187564043226314367183),(822,991336),(824,819754099772031030),(826,102264380407942),(829,927821796849270862),(831,963869287847886934),(833,1008886590141939808),(836,7822338331537795268742),(838,74962293200719307437867208),(840,36573880323514957749043234),(842,1053937981860438171),(844,72544220182532472010277034),(846,1080992567254687822),(848,391858252859785238),(851,219905949851666),(852,12027736551604970176584),(853,74961518356394072629215380),(854,1040455772629557383),(855,8855473083362115977266),(856,136904567431383),(921,8855495625551522644155),(922,6980165699),(923,125359158403281),(924,8634076139426289926282),(925,9150621011627119288416),(926,66496860624034254516519052),(927,74962256289212361784475745),(928,8670969627573977489550),(929,8120975442),(930,1004405533186908185),(931,8671005655820032925834),(932,74962256293719262832951494),(934,68916963049800271264268430),(935,1026937277300465809),(936,1058448728514674830),(937,1049465170840576134),(938,1126002718965203031),(939,109962371203209),(940,100617059385513),(941,3691192334),(942,132506990534801),(943,1044962122311065775),(944,1085491219751624864),(945,5839044630),(948,30226244885683271100596258),(949,1040449725382910154),(950,1026944424327389391),(951,1040432131183337622),(952,9150593984536427307062),(953,14315123807345938333762),(954,47834057793561),(955,16779059415),(956,824241204979908742),(957,129205167055014),(958,1062978718233223343),(959,16779059407),(960,8191322757010028044430),(961,463916396049752102),(962,6174728218),(963,75567014238819217106985038),(964,544997684231585830),(965,1053965465020031072),(966,102816082436235),(967,113812004266123),(968,8191327264458348617875),(969,1117025214578606248),(970,16175014089),(971,8892384612848831693007),(972,75264229273503114548084790),(973,131957301846188),(974,8523395675534191083655),(975,770203506942501000),(976,132506856030377),(977,130307833036972),(978,137451504312474),(979,1085492869623087313),(980,30225580640746137029001222),(981,264949393987743655112111964166),(982,8191291231259122057351),(983,8120844338),(984,1085492868750647503),(985,463924642386993199),(986,1126029114626760843),(987,1126029114626662539),(988,564567761230167837053526679699),(989,8892330556458223648903),(990,5838921742),(991,1085491220020134095),(992,131951059927087),(993,16107552912),(994,16107307055),(995,69823657410009292784877702),(996,1777761),(997,1040449725315760270),(998,999917328870465671),(999,1085485721589465289),(1000,1026944424662982860),(1001,968389382498336903),(1002,1121521666642092236),(1003,67103352950426296988262498),(1004,16644415640),(1005,1026942225236975816),(1006,8892330556458291241158),(1007,8120885273),(1008,14832787602),(1009,9187577558973267247304),(1010,1062978719843958971),(1011,15369420952),(1012,8486326530506415587462),(1013,136904768684244),(1014,14564352146),(1015,1130521717258764434),(1016,131953609588753),(1017,7600878270131204579382),(1018,1013428677844304070),(1019,8855491124145347756082),(1020,136905573990569),(1021,819734300642893839),(1022,5838684185),(1023,991320),(1024,6510231626),(1025,247613398214211335395356065798),(1026,127007620407462),(1027,9187491980683735875734),(1028,72543851211628798608523421),(1029,62129588420682),(1030,136905372786896),(1031,1026944424662892697),(1032,16174096465),(1033,132505110782040),(1034,1040449725517127830),(1035,6510166042),(1036,5301985306),(1037,508966138500882511),(1038,1085494518957400233),(1039,1080962878159519856),(1040,794712),(1041,9187577559523492823249),(1042,9224439519174247137453),(1043,48384350666807),(1044,1053941280395296874),(1045,999913480378728583),(1046,1085491219147604103),(1047,116009685147786),(1048,69521425955105635693084872),(1049,69521425946094587946287304),(1050,616567892894588977933727752392),(1051,1121520017039089872),(1052,5838921754),(1053,1067476821644869837),(1054,544997684231815238),(1055,1040455771018903687),(1056,6577381426),(1057,136904701657257),(1058,127008761110697),(1059,8560329705974331457736),(1060,1040455772629491847),(1061,1121530463808970968),(1062,794704),(1063,5050916749743495842775906939207887),(1064,16175169617),(1065,109408387129442),(1066,891353100192596835057327996998),(1067,75264118786712700272099528),(1068,58830382293009),(1069,5838921778),(1070,544755278848754778213436227722),(1071,73752592536779443454320793),(1072,9224435015574619799756),(1073,1117010367815549017),(1074,131953610326070),(1075,1040450275608510671),(1076,11409866798),(1077,5301813265),(1078,9224453029973129404618),(1079,1044962121035997319),(1080,137451504091187),(1081,8634076139976448901318),(1082,56630755123279),(1083,15089828501748159987722),(1084,16617114724944771795730637837180223498),(1085,8121098343),(1086,32040297801453765893636102),(1087,8892344075504718160017),(1088,1013431975707648145),(1089,72543851211626049359200400),(1090,810743601982406702),(1091,58829241442321),(1092,1171482),(1093,10402545738),(1094,8892389116998885998797),(1095,819750800968704143),(1096,14026547292),(1097,16174940269),(1098,63779258589276),(1099,63778855903314),(1100,67404514305009850864844948),(1101,75264524642109967430238414),(1102,62129588224042),(1103,12013437010),(1104,75264524655623515695136942),(1105,463919145969926223),(1106,66526292623385),(1107,127008962429102),(1108,4888642616122358569327925799542870),(1110,68917073752784910211612829),(1111,299615645683293245965007650850),(1112,67103352950369667374047246),(1113,66498742309027761852973196),(1114,1126002721515823251),(1115,96218677207186),(1116,3691200537),(1117,12013437026),(1118,2028456387322359833842423351623686),(1119,33853944816845430664527938),(1120,33853797224887238302957602),(1121,1777785),(1122,66528037625944),(1123,65288746488181016082055303),(1124,72846193360510996046315680),(1125,8670969627573507727499),(1126,972895730905047175),(1127,247614305093061503154592694295),(1128,47834057613329),(1129,58830046773327),(1130,2068998919981883390543564107759622),(1131,1269782),(1132,75264524642109967228846280),(1133,8191327264458147504329),(1134,7674566194725924225159),(1135,1121528812595183789),(1136,9150666051479267893455),(1137,98531217821736868208263240),(1138,1121521666105204940),(1139,999913480378474635),(1140,8121057372),(1141,66528239034409),(1142,999917878962192582),(1143,132499272114268),(1144,1121523315976626377),(1145,15235178612),(1146,15772401851),(1147,9187564043225576104141),(1149,132506990485703),(1150,51132592922694),(1151,1012659133566734209357168435218),(1152,222108463186019),(1153,8191327264454120013898),(1154,9224214310602153345158),(1155,111605799575566),(1156,9150666051479267508390),(1157,1126002721515036694),(1159,58830785011762),(1160,70730351770212816748380361),(1161,8523368657784717566090),(1162,127558852821063),(1163,8302034753246813167732),(1164,125906296438807),(1165,6383294111765278867592),(1166,122060220801225),(1167,69823878811474423176683677),(1168,9187564043226448634072),(1169,136905372664009),(1170,1044962122311327951),(1171,69521425959608685430431946),(1172,1126002723395109034),(1173,132505983983824),(1174,450385254390497290),(1175,5301780497),(1176,7584096335),(1177,262473514573395310948597170203),(1178,842273746773524627),(1179,968376736504135827),(1180,1004405533523222682),(1181,128100017422374),(1182,9187577545770603692070),(1183,72846193346994698733568198),(1184,224857712001058),(1185,14026547288),(1186,132506923434157),(1187,279804675603033005059975168034),(1189,7674633752569162375303),(1190,8744756604418706219206),(1191,13623853138),(1192,66528037576792),(1193,5906292758),(1194,5906292806),(1195,1013428126947156118),(1196,1058448728716075162),(1197,5906292761),(1198,6174728266),(1199,8412683685340961161351),(1200,36574175498453280275054626),(1201,136351656615990),(1202,213311967060002),(1203,1823994135250690054),(1204,1026944424931295389),(1205,68917073752784910748811421),(1206,222108060082210),(1207,96218408689799),(1208,129205167055002),(1209,8191286724913870004363),(1210,262466865186225991416331493382),(1211,75264524660127665212891353),(1212,75566534713555746016280714),(1213,8854941604723439501352),(1214,8302034753246746378385),(1216,8117409665079062012051),(1217,1049465169229766826),(1218,127005338452137),(1219,569517707998579934009062768787),(1220,8301872591221211914295),(1221,968388282986668167),(1223,8191327264457341853834),(1224,1582191371073917348503010435743750),(1225,98416425255046),(1226,788210208669253766),(1227,1085495065290580110),(1228,1008921229388415023),(1229,1040455773166624934),(1230,69823804979453883109982342),(1231,463901001343385614),(1232,1062978720112394410),(1233,125908511481958),(1234,124808462950539),(1235,102266662387880),(1236,445878354550276102),(1237,72544146395566073649102998),(1238,127008760782983),(1239,16174940329),(1240,1085489569880154254),(1241,1121528813870399654),(1242,564568668182836511250916311197),(1243,5091464235976380812002496802840776),(1244,1049465171377447046),(1245,8707890122473270796427),(1246,56523075042764573104979992),(1247,113259361722383),(1248,463918595744325646),(1249,5301985302),(1250,48384350765111),(1251,9224457533572756381866),(1252,68010268680585699823026331),(1253,2435177406953227894790),(1254,58830852251686),(1255,1026919682832433320),(1256,6899902037667010003090),(1257,842269349062525062),(1258,15772115119),(1259,137451504263341),(1260,824256600088977543),(1261,132506856521900),(1262,16644464807),(1263,8523413693231168536710),(1264,11745444009),(1265,7181320203),(1266,1126002722925289626),(1267,69521425950597084236365958),(1268,137451504312490),(1269,1080977166776803345),(1270,1080992568462647392),(1271,1085495068847775956),(1272,6863013050369096958087),(1273,1130531065322496166),(1274,58829241442374),(1275,58829241442318),(1276,109406709170190),(1277,64986515114354248252702858),(1278,8670987641421523443850),(1279,9187519004480523329683),(1280,6899902037667010003095),(1281,1035927977034801206),(1282,51989713904173907562283144),(1283,9224430507025579335855),(1284,127008962691278),(1285,15033663581),(1286,8892375581457636491430),(1287,127008761045127),(1288,1026944424327389329),(1289,11745288327),(1290,9224457533572756398253),(1291,1008923428546789520),(1292,130303873360038),(1293,62128917282895),(1294,136905372827879),(1295,11745443855),(1296,72846193360510996046348500),(1297,58830046748698),(1298,69521425955103986492752072),(1299,1121523315976298665),(1300,1013423729169260689),(1301,5091464235976343886985853390094470),(1302,58830784872486),(1303,508963388580814865),(1304,9150548930945954291766),(1305,1117024664621293736),(1306,1117015867252736089),(1307,70428415494743934782554318),(1308,1080981022584717456),(1309,5839077402),(1310,8634085150470546735193),(1311,11745411211),(1312,16443400338),(1313,1085491219280551951),(1314,4807495644733111943400669117030542),(1315,136905372811433),(1316,8855364996965891448886),(1317,918845935957803149),(1318,68917073752784360993030304),(1319,927841582420713487),(1320,129204361732238),(1321,128106460790951),(1322,9150670556728430788776),(1323,468430991934480422),(1324,114912791191690),(1325,132506856030313),(1326,71032620078056829302931594),(1327,137454725931214),(1328,1974501),(1329,124806315221163),(1330,8523413690482456576143),(1331,74962293209725405503021223),(1332,74961665921321318558793817),(1333,62129588420687),(1334,2353036844632617677339224235900994),(1335,8265069165717538734161),(1336,9150639029324163661929),(1337,8412526041763293757582),(1338,1126029112009506955),(1339,58829375660058),(1340,58830449401898),(1341,10470252679),(1342,85772310077578),(1343,927837741647061136),(1344,129204361732262),(1345,128103306305670),(1346,1085496718383669419),(1347,129207717519547),(1348,7785431127),(1349,8412728729038313152669),(1350,1116991675178483829),(1351,124806650757288),(1352,8412557571359201657000),(1353,1026919682631073959),(1354,16443400372),(1355,66528239034471),(1356,123615100178949695544115210),(1357,62128917282833),(1358,1062978719843836074),(1359,824254950485901447),(1360,1026919682631098536),(1361,927840490828922958),(1362,65289927079803932852248712),(1363,1008919573410086987),(1364,8486322025257118032006),(1365,117657945169943),(1366,1008905284121591904),(1367,117660227665943),(1368,117659959230487),(1369,8634004068080235757582),(1370,122608029450318),(1371,1035926881885814886),(1372,43435675926575),(1373,463918595677175855),(1374,5838921766),(1375,16108069005),(1376,968367938397724810),(1377,14942159963120948363279),(1378,3154296849),(1379,114910240563337),(1380,8634112172063478898702),(1381,1121509568456892494),(1382,1004405532851937419),(1383,3154329617),(1385,66526963687497),(1386,1126002723327787155),(1387,74962256293718159898493070),(1388,9224214310602153451659),(1389,7896048723000072126550),(1390,129204361502859),(1391,1126029114626924683),(1392,113811198918795),(1393,8523413693231168536719),(1394,100617059156103),(1395,113811735830663),(1396,9187564044875984593067),(1397,62129588461610),(1398,132506990682257),(1399,1013428677307007121),(1400,1013428677374115933),(1401,68917073752784907527233681),(1402,8412728729584041926801),(1403,53332488609809),(1404,11745443879),(1405,96218677100583),(1406,14351864157160289263626),(1407,8412728726838752960665),(1408,68917073752787110309036239),(1409,68917073743777711762178193),(1410,8412728729588269785233),(1411,3691102215),(1412,108807751488354105707266086),(1413,9150666053128802926642),(1414,10133889062),(1415,75264044999740253590356128),(1416,75264044999739703767072925),(1417,75264044999740253589995677),(1418,132506856513705),(1419,132506722246863),(1420,1121528812594897041),(1421,2271877489007275099306782794203152),(1422,8892384607900559597766),(1423,6752197464743073595478),(1425,9224430497679931949226),(1426,58830784905258),(1427,123314861323729655803740198),(1428,297139463151920168618340696098),(1429,8892380107599735521449),(1431,75264044999740254395662496),(1432,8120885298),(1433,117659958689839),(1434,122608097312922),(1435,16107405359),(1436,7785340978),(1437,127005338247303),(1438,11207893047),(1439,1425425),(1440,564568062428483459448483168406),(1441,100617059377294),(1442,8120967255),(1443,1171478),(1444,418878751112388622),(1445,1067475719784079514),(1446,842269348123074694),(1447,30226724577590381214236706),(1448,1004405531576033302),(1449,14462706763836066160646),(1450,15052993575242659594306),(1451,113811198886023),(1452,5839020054),(1453,11141234734),(1454,319503),(1455,13355384919),(1456,481942341645951023),(1457,932341341542989959),(1458,1080977169931051089),(1459,1121528814071767212),(1460,712759),(1461,58830784946218),(1462,8412557571358731739286),(1463,8670987650767372263578),(1464,6510272537),(1465,8633859946850014077069),(1466,62128917250127),(1467,113259361976367),(1468,8855491051025005592590),(1469,102264245444630),(1470,3154403342),(1471,950361788238839958),(1472,113262180294678),(1473,2028456387322249139864433433100298),(1474,1040455773166362759),(1475,102265387163793),(1477,62128917250121),(1478,6510190618),(1479,1425521),(1480,7785455708),(1481,65288156192370657376403591),(1483,8855473044873370263623),(1484,12483518599),(1485,1712225),(1487,9150512885652569923662),(1488,7600900817820719300686),(1489,68916999808162835058630795),(1490,74962256293718162583183510),(1491,25841073504267),(1492,136355548889176),(1493,1040450275608486038),(1494,1058470170803527819),(1495,43434400669721),(1496,963872585040011353),(1497,963856092365594713),(1498,129205167014042),(1499,69521425977624183921295560),(1500,1117024663345758320),(1501,8855473083357954695207),(1502,1067478468093370536),(1503,136353267228750),(1504,14361845782),(1505,69823878761926028430770344),(1506,1058448729051619497),(1507,842273747645841542),(1508,74962256293718160435437736),(1509,1117015867253014617),(1510,19949268501703615915835398),(1511,9150666047630171045977),(1512,96218676387862),(1513,433331305990408097205903802502),(1514,124806315221158),(1515,69521167570066619963170950),(1516,129206509232267),(1517,5792971277609987088524),(1518,824254950485975175),(1519,11409670190),(1520,40683675246611),(1521,96218677125259),(1523,9150427318911669158008),(1524,69520835506150896605200518),(1525,671779),(1526,1035941174462570567),(1527,56630687948822),(1528,8707705472140105195665),(1529,1121528813870317779),(1530,123314123386405014953541657),(1532,69823362217046124644319377),(1533,8892344075504785686688),(1534,67707520523160205107773576),(1535,43985767284783),(1536,6510207053),(1537,136129065280612662071749402050814099439622),(1538,137451504222235),(1539,1121528814138876077),(1540,8855504629449289343124),(1541,68917073743773313178796185),(1542,68917073743773313178738833),(1543,8670811988390866698375),(1544,62568515887658852229988495),(1545,1040455772025577647),(1546,70730351734161475378430087),(1547,69823804402924402805981206),(1548,11140718607),(1549,1117021358502240355),(1550,75264635367615354703216865),(1551,121509860958346),(1552,8670996634326321660046),(1553,586850681679036727779059155080),(1554,1121496923335000208),(1555,131955757547603),(1556,1121521663084945561),(1557,11408883751),(1558,93469629595694),(1559,11677589519),(1560,9187564039927108370641),(1561,9224435015574619824334),(1562,1121509569194475544),(1564,8560329705974331482318),(1565,8412557571358731739283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2494784,get4 s2494784 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2494784 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1c25185871151 0x6b425081f9015e 0x250c40640af8d9a 0xcfe1188248835b) (w 0x1a8a234c4d70cd9 0x9ea057c0af1666 0x29da2c3c27d0d2a 0x1a5635b86c30742)) (q (w 0x1a8e1ff84050bb5 0xd4e1ac83530bb5 0x1ea21acc2a707bd 0x4bc06481d50032) (w 0x10a45db401982da 0x10a064c471106e 0x7640598027027e 0x126417584d30696))) (q (q (w 0x11cc21c84f1056e 0x10e2cb8af4804f 0x1c1a059c25b1541 0x19341fe840f0fae) (w 0x97412d87311752 0x94413c412f903e 0x1cb424f812f03da 0x6e448285970b1a)) (q (w 0x4be0e187290382 0x4fe0a4814b0bb1 0x4be0e0812f0cce 0x4bc0a5c1f70431) (w 0xade097821883ab 0x7e425089ad0fed 0x1764117821d056e 0x4bc39881d50472)))) (q (q (q (w 0x207c0f682b683ab 0x75611a81d504c2 0xade12d825f103d 0x4be09781d504b1) (w 0x5b40b4804b0031 0x75638f86930dd2 0x1c1c10b81f713f5 0x7540b6840f00f6)) (q (w 0x4bc129825501f6 0x75615b864d0e62 0x75412e8261103d 0x4fc02e8a7c83ab) (w 0x95410e8bdd04f2 0x7540f6812f04a6 0x4fe1b78706825f 0x75608e811f0bb1))) (q (q (w 0x1b9a10bc111049d 0xade14282890a16 0x149a175c535109d 0x22d20fdc2fd03f6) (w 0x20241c9443981b6 0x1a960fc821a8727 0x4aa35cc117163d 0x1cdc495412b80c2)) (q (w 0x166413a821e8e97 0x165c3cd8c328ecb 0x1ea625187328ecf 0x1bdc37a890f0dd9) (w 0x1e2e3c5870e8faf 0x25a44408175165d 0x213e18b8a4a8fef 0x22a605f820303fd))))) (q (q (q (q (w 0x271a455c3111645 0x7cc10448b58b1a 0x2d94537871291f3 0x266c4d287ca921b) (w 0x24ae08286428f97 0x11a4a1c7b51769 0x87a035c00900d6 0x25260fb809f04a2)) (q (w 0x25fe111806b0c21 0x8d40e58ba302f6 0x2636239801b00b2 0x7cc4d2c05d04fd) (w 0x110413081cb131a 0x11cc23a894900b2 0x26920f9c597046a 0x155202fc59700be))) (q (q (w 0xebc1e785850bde 0x1f5423884871486 0x23e2220c3850f4e 0x1ac1ca853b00da) (w 0x17c170844102f6 0x29845d180f70396 0x98c11c81f30036 0x25fa036c23504c2)) (q (w 0x2a0c10380bf02f2 0x98c00485590aae 0x29840e58ba300da 0x8d4130801b00be) (w 0x17c128814a80bf 0x1b61288a3e80bf 0x98440f82251109 0x2b3459b40f7846a)))) (q (q (q (w 0x17c03680f70036 0x1b60fc8a9c80bf 0xcc207bcb370035 0x1db4589414b86c2) (w 0x30a0bdc6b7025a 0x1e9455041f382ea 0xe04589439583b2 0x110619181750bce)) (q (w 0x70c4ef89ad0439 0xb6e1f582da8bdf 0xfae1a683110695 0x2216396890f0e51) (w 0x288247ccb2b13dd 0x2ef24a4c29d0f2a 0xa5c446497f896a 0x9e1bc8026911b))) (q (q (w 0x22d24c6c58d140d 0x2c5eb48b583ea 0x14862c68520934b 0x1aa3a5ca610e95) (w 0x12dc21f406b8336 0x1f1e23a87c6887f 0x2932072c0e5130d 0x12ac2af498788e2)) (q (w 0x54e0b881528abf 0xe4a1dac2870769 0x1afc0bd43938526 0x16ee25b85ba82f7) (w 0xf224e3c19b17a5 0x12d452243c9896e 0x1554263852293df 0x14dc10d80611342)))))) (q (q (q (q (q (w 0xb6a291c1f10432 0x15e403142db806e 0x37606e80e480c7 0x2eda072c2970725) (w 0x5c44f7439388e2 0x29e053803a9343 0x1ec0488a510035 0x281e041862693df)) (q (w 0x340e5812304b1 0x42091c0131526 0x29162cb8a5d14be 0x14ca525c1b90035) (w 0x12342ab4a4d83ea 0x29de02e806a94df 0x29f6387878b097d 0x2a0e4fe87b70d49))) (q (q (w 0x148c2ab8a590a49 0x2182291c53703e2 0x1edc10d45258a86 0x1ede03781628a87) (w 0x4c254ec5390035 0x147a568ca4503e2 0xc5e2cb8321062e 0x150e2cb85430a65)) (q (w 0x29202ec05d029d 0x121258fc00b001e 0x2c86377871113da 0x15fa591c45b1129) (w 0x2cae38987150e76 0x1be2596cb9f1041 0x1ec3524b2f8122 0x39a599c16d0036)))) (q (q (q (w 0x1740b14115822a 0x304410f4b8980aa 0x2e760b9849a972b 0x149a5dac5b30bf5) (w 0x124a5dbc51f12fe 0x30744bb80270732 0x13ac239837f111a 0x159c117876e8733)) (q (w 0x1be2446c49d0946 0x4443604b97972e 0xf1439b83f2977b 0x27143f98bbc878b) (w 0x11821f9c3dd07b6 0x1cde23f848306ae 0x1fda3f9c2d708c1 0x3923fbcb13071a))) (q (q (w 0x1f441c08a110722 0x23e2072c881130e 0xe440ab8c0d08ca 0xf14490403f807e) (w 0x9040a0415789d6 0x22063ba8b32878b 0x23e603d809117bd 0xeba599c1a70ac1)) (q (w 0x275400d4bd381be 0x270c088865497af 0x1ef432a4bdd815e 0x2216442870697cb) (w 0x1dac1a580610f8d 0x9425e40618b8a 0x1be409f872c804b 0xc34285413f844a))))) (q (q (q (q (w 0xc6c4064bf7860e 0xa5c1754c0d943a 0x1b5c24f86d485d7 0x280e50186c29823) (w 0x16261bc4070905 0x18042744c3d8262 0x17062e081ea89d3 0x29e402882ab0ba1)) (q (w 0x2fdc16683a5073e 0x234c24f8a230666 0x1f1261fc2f313ee 0x25ca620c38106fe) (w 0xf45c9497385fa 0x11640b38b829727 0x11341f08405028e 0x2e0e1d0895508a6))) (q (q (w 0x214a621c5691511 0x284607485389ae 0x77c11a8270981f 0xee01d8259007a) (w 0x2f3e3898bcf0905 0x1c4c388878b1015 0x1c143fe864a988b 0x312647a84a0988f)) (q (w 0xb8c4394c4b8d5a 0x13f627e82910572 0xdfc27a89b70f7d 0x162447a84fd0b32) (w 0xc0a27acc4b03c2 0x13fc416829111ea 0x312c00484f509f6 0x14644f444f583c2)))) (q (q (q (w 0x163445a8557001a 0xae41bd87dd0606 0xc0a15cc0090522 0x2441585570a76) (w 0xd3c426899889f7 0x1f76573801a8a33 0x23d400684fb0a32 0x128c15c84ff04ba)) (q (w 0x13d462581e10966 0xae447a84fc8573 0x1bfa15ccc4b03c2 0x13d625784a91512) (w 0x18ba27ec40712a9 0x1f143ee482d9662 0xbb40a18a3a9333 0x26de2c6852704fe))) (q (q (w 0x15644cc837f0a31 0xae64cc82b90036 0x9bc01b876504b1 0xae405081c1181e) (w 0x2dc431142b98012 0x16459f86210c1e 0xae657382b908e6 0x12cc12c81e11521)) (q (w 0x1c4a3b2c7d90a33 0x8945e74999844a 0xd3c1c18381179f 0x1ca2607c01b0572) (w 0x8945dc4c4b844a 0x5d43184c4d8036 0x26c23987bb0886 0x115c58d4c4f8572))))))) (q (q (q (q (q (q (w 0x120c23f82a50616 0x313c51a864312aa 0x190432286490c7a 0x151415c80ab0646) (w 0x18f651a88128157 0x110c01681751845 0x11cc3dd834b0aae 0x1c52221c2b90136)) (q (w 0x110c31e870916e2 0x2ae6078c4d0156 0x1c544aa83ff1705 0x1c2439186eb0d2e) (w 0x197c0b880c28887 0xa7c176844309fa 0x20ac01e83830696 0x13f615c809b0706))) (q (q (w 0x14a431ec45b11d1 0x110c27e86fd0aae 0xd2c415829f05da 0xe0c055809b00b2) (w 0x5dc06144438572 0x26c1c1844309fb 0x110e15c80ab007a 0x237227ec38109f9)) (q (w 0x213c41547bb8136 0x26c01e84fd00b2 0x1484181882a9027 0x2fc03c881300e6) (w 0x128c00487bb02e2 0x26c01e84fd00b2 0x2f3a039c0ab0572 0x110c27e8073069e)))) (q (q (q (w 0xae404d80ab007a 0x235c13f403d8036 0x165c1fd851b00e7 0x3ec607879d068e) (w 0x71c16086ad0076 0x2b9415c809b007a 0x98c01dc2b90136 0x1e62398bfc807b)) (q (w 0x1c1c055c1f5136d 0x128c1178225110a 0xb41a342c18036 0xa5c27d830300f2) (w 0xb041c18b19116a 0xf404d80090946 0x98412e800d0572 0x165c27d402d8076))) (q (q (w 0x1d74102853704f6 0x3fc0b440798706 0x25942e3823301a2 0x1c1c27a8245110a) (w 0x1c1c05582250d26 0x1e425182250c9a 0x98412e800d005a 0xae401d803d0036)) (q (w 0x1c1c5b88712805b 0x312423982250c9a 0xb443786ad09d6 0xb600d803d0076) (w 0x12dc03cc3fd12b5 0xb438080ab8c8e 0x26c572803d0076 0xc4c415402d8572))))) (q (q (q (q (w 0x21400c403b8632 0x1b3c5d88aaf02da 0x1b4431d86c90ce6 0xb4573801b04c6) (w 0xf600589f08033 0x195c5bd81750fed 0x1b340558473155e 0x26e573801b04c6)) (q (w 0x26c055c4291199 0x1eb204dc0ab005a 0x26c00c40ab805e 0x47c3f687d28033) (w 0x660058019119a 0x2c7204dc11f057d 0x2b245bb40ff8f62 0x86215fc9bf0573))) (q (q (w 0x2b5a160c1c103da 0x1402189c9ad038a 0xf20f1c2e903c6 0x25842bf4319822e) (w 0x196432888e90ad6 0x197c3348411068f 0x197c505847d1416 0x19a21fdc6690ad6)) (q (w 0x1b432944438ffe 0x5dc30882230cae 0x1584238849d08de 0x10541d9865d0c62) (w 0x14a41a383b10802 0x199422183fd11d2 0xfec334856b112a 0x16a422e8b54868f)))) (q (q (q (w 0x19842bf84e309ca 0x15ac1a386590ca2 0x2bfc24a43478cd2 0x8ac31543fb892e) (w 0x2a4c54789b28887 0x223c01a895e88df 0xa7223ec99b133a 0x10a424c43eb87d6)) (q (w 0x13ee46d883089cb 0xfae15e89a307d5 0x200c2fb856f1665 0x13f617a82f30b4a) (w 0x1a3a280c54701e1 0x146e0c1818714f2 0x266c15e821504dd 0x3960ba80e48a43))) (q (q (w 0x151e2a588af0905 0x120c22b83570bb5 0x19466008bf508fe 0x14b2329cbfb092d) (w 0x2bba296c43d1246 0x11cc0bb8b050e96 0x5145f081688cc3 0xd401787508d5b)) (q (w 0x165c0fc89e8806b 0x1e762c689288ea3 0xe8e1d1810b0d41 0x2f44c284ef1509) (w 0x86c1a0852689df 0x8fc3b746a18b2e 0xd34033826e8f5b 0x1f4e2758ae88f77)))))) (q (q (q (q (q (w 0x160c16984110ed1 0x204e0e189348ed3 0x175c427c41108fd 0xda41b2819308c6) (w 0x70c0314369844e 0x294c1a545d78382 0x1332437c559043a 0x221640684eb0676)) (q (w 0x193a447c2f30665 0x15ac21483fd0b02 0x193a2c0c4290c9e 0x23ec47648af8ad6) (w 0x14a4318896908ca 0x11c432384550b2a 0x221c30748d78b02 0x124c31f834f0722))) (q (q (w 0x160423888d70f7e 0x18ec543864b115e 0x20c5a4886a910f 0x192c3f2863a915f) (w 0x22bc22688d305da 0x128c307839b1046 0xd3c1c884fb0782 0x11c432388371442)) (q (w 0x1f9631f88870b02 0x16043f289230725 0x25a43184393910e 0xe4c3df89230fcb) (w 0xe4e2c08647110e 0xdfc030c2bd00c1 0xefc47648af88e2 0x235e238849307e2)))) (q (q (q (w 0x124c46b82bb0fc9 0x16041c984710c8e 0x11c447a863a8577 0x1f944fa864a8fcb) (w 0x221c5f983f1053e 0xe4c457863f08e2 0xaee15d834f0b02 0x18c21c9c49f14d5)) (q (w 0x191c115860f01ca 0xaee23882bb0c9a 0x160604188b1125d 0x1f9622b84590ee5) (w 0x221e30c80830d6d 0x22be31780830df5 0x139215dc1030575 0xdfc1a444e588e2))) (q (q (w 0xb741bd8b1c9163 0xb7407f437b89fe 0x154207fc4ff0526 0xaec55548d78a6e) (w 0x236e3c78be68577 0x23760a18a1f02d5 0x23ee0508c1516c5 0x9e411c823704d5)) (q (w 0x2e52135c8dd13c2 0x2376135827b13ba 0x163457088fb0bb9 0x9ae13588dd0b2e) (w 0x30fa46ec9f70e5d 0x1c8c3758591143e 0x142c11785630d2e 0x1cba47dc49f05e6))))) (q (q (q (q (w 0x9ac37d88fb13aa 0x16442b048fb8e56 0x257e179850b11a6 0xaac2e982d513e9) (w 0x14440f489cb0b7e 0x214446e42d585e6 0xe941cf82d5009a 0x1cc4294852f12be)) (q (w 0xbcc28883930a16 0x23ec4ac872f093e 0x82c39186eb0e56 0x22222dfc26b0df6) (w 0x1772428c9710286 0x10d247dc099012a 0x44415d870908e2 0xeec44b495f8e4a))) (q (q (w 0xe7c60988d30e56 0x1dcc4af86c70942 0x8c33481470b36 0x1c54199886b053e) (w 0xd6c1af83550e62 0x237449786ad06c2 0xbcc34b87230dd6 0x214437d807b0e5e)) (q (w 0xf6461f82b286ab 0x1a5c39186eb11a6 0x1bec17983330046 0xc2c22e87728567) (w 0x166c2d385e10566 0x5ac1668023028e 0x1bac46e816d0666 0x1cbc17986970e46)))) (q (q (q (w 0x18bc47d80c70df6 0xace428807b06aa 0x1b1c327825f0165 0x2ce3928111020a) (w 0xe6c07380e90cd1 0xa7c26182470ace 0x3ec04f80a10bba 0x1ee2123c1030c9e)) (q (w 0x1cc449f8375074e 0x1c9412383450a56 0x40c32788db08ea 0x143417689370d8e) (w 0x266c395849f0a22 0x2842ee80b30e12 0x128410a81ed013e 0x9ac0f288510e5e))) (q (q (w 0x112c0b542478566 0x1444123822f0ace 0x1c244cd872b093e 0x794397807b0166) (w 0xacc135821503da 0x1ec0b688510942 0x91e0f885428167 0x592159c4af1721)) (q (w 0x1234243806901e6 0x86c0f78c28868b 0xe441a28b370036 0xd5624584b71422) (w 0xd5459b80950035 0x12dc1c88a11068a 0x20c30840958916 0xd3c238865b1592)))))))) (q (q (q (q (q (q (q (w 0x80c0b2434588e6 0x98c09443558436 0x2c7c5638141005e 0xd561aa89ce8253) (w 0x4a41aa82bf0035 0x128446c834501e6 0x12dc243834f08e2 0x28e413382650526)) (q (w 0x4a6246848b08e6 0x99409488d71489 0x4a62398a3904ce 0x165c2518c33057d) (w 0xafe1a7847108e6 0x221a1adc48b1861 0x7145ea43bb957a 0x12dc00687c3141e))) (q (q (w 0x122c1ad826704ca 0x2af443245438252 0x2bc51f87b98352 0x1ee410e485188e2) (w 0x2bc2398851014a 0xd6c2a187c308e2 0x16ea2a1c2630252 0x4a42a182e106b6)) (q (w 0xd5432b41298916 0x165c09f801b13ae 0x1234243847108e6 0x1ee65c981cc8a87) (w 0x2b4410e807b1591 0x2b22428c47108e6 0x165c03d812b176e 0xcb244bc34f08e2)))) (q (q (q (w 0x2edc60482ed17da 0x121c1a785971866 0x11cc1c8812d091a 0x244428801a91af) (w 0x99c3dc88d71592 0x128c096848d069e 0x16ec3f183cd04ca 0x4a41c8848b071a)) (q (w 0x1ee61318471015e 0x214661c849d1511 0x1ee423985690b0a 0x235e2388263015e) (w 0x2d407b8a510a85 0x37c009814102be 0x235c1e783af01c6 0xe4425b848d090e))) (q (q (w 0x99424582670252 0x283c0cb40b588e2 0x25459b801b139e 0x2d407580f30942) (w 0x1ee41338265053a 0xe1c24584b70722 0x72204ac129071a 0x165c5db8a5915ba)) (q (w 0x11cc1c3838d08e2 0x131c5fc80f681d7 0x162c04a8a4501d6 0xa7405a80f3079a) (w 0x11c4239826304ca 0xe441c3838d096e 0x122c3dc82670252 0x192c468862a812b))))) (q (q (q (q (w 0x11c42398bc2816b 0x6c4df89f681d7 0x165c61985ef016a 0x11c4366834f08e6) (w 0x22cc07b4129825a 0x128403b81f10393 0xc4418e80eb0252 0x1f8c13483970636)) (q (w 0x1fac2bb81e106b6 0x123424384730b2e 0xb8404a848b096e 0x584077814e80ef) (w 0x86c1aa81ef0406 0x225c5648a430036 0x1234243834f08e2 0x15441a286cb0336))) (q (q (w 0x12dc42588230946 0x11cc03b8a390916 0x265c521801a81df 0x11cc36588971592) (w 0x128c0cd8471069e 0x4a429b8c328253 0x214423985970946 0x1b3407785690b0a)) (q (w 0x11cc03b8a3908e2 0x11c4091826881df 0xf3402b86568247 0xa5c07781230ff2) (w 0x12dc246848700ee 0x5b203bc0950916 0x28e4506801b137e 0x76413087eb1562)))) (q (q (q (w 0x11c4239819b03c2 0x3be03b80950916 0x236450e85370941 0x128c45a82b88253) (w 0x722094c9bf0252 0x11cc51c8397063a 0xb8404a848d090e 0x11c4239801b0252)) (q (w 0x292094c2e1069e 0xb0410d821915b2 0x7260f684730b2e 0x4a215cc4a115c5) (w 0x3bc13481230392 0x25424584b700ee 0x29141b7882880ef 0x4ac03540ef88e6))) (q (q (w 0x2b944e3406b94b2 0x80c13d86568253 0x1d5c12880bb1236 0x2e62095c48d0b2e) (w 0x11c014825904e6 0x1bc48d81610412 0x3dc0cd848d090e 0x14f424681290256)) (q (w 0x195a014c391070e 0x1f8a023c0f703da 0x9cc1e68197107e 0x35c0b0816500ba) (w 0x26ec10480471166 0x123424380290162 0x66c134848b096e 0xe441c3853d0942)))))) (q (q (q (q (q (w 0xa604a82e100ee 0x8bc2b3854f184d 0x135c104827b0a52 0xf340a7858b03ea) (w 0x35c0b0816514ee 0xd3c23880f700de 0x284424e8391090e 0x123404a806b176e)) (q (w 0x66c2cb802908e6 0x11e03b848b096e 0x128c02381f1085d 0x9a4014806b176e) (w 0x123423985970336 0x6a014c077012a 0xa7c1628b3b17fe 0x11c423984a309a6))) (q (q (w 0x210c60c8ac8808f 0x7840ec80470a4a 0xe1c09680290246 0x165c17080770722) (w 0x12dc1a7847108e6 0x1b62014c0950916 0x6c2c38047844a 0xdbc396405d8b2e)) (q (w 0x1de1b786c280d7 0x283c4ef81a9049a 0x2ac405784a100ba 0x176239812d08e2) (w 0x38c0af827d0cad 0x165c50883cf075e 0x8fc25b848d090e 0xa412184710482)))) (q (q (q (w 0x2d1c10e40b18916 0x1d9c00d84c701af 0xc740b2805d166e 0x121c23983970fc6) (w 0x90411f81a1091a 0x254238825d1562 0xa4121858b05c6 0x6a02ec0b10916)) (q (w 0xafc005809597d2 0x208c1ad83cf075e 0x974058805d1096 0xa40ce82430482) (w 0x122c243847108e6 0x17641c86948053 0x2c603a806f072d 0x48e30d822b0db1))) (q (q (w 0x67c0d180ef0de5 0x48c3d38129834a 0x48e23886cd08e6 0x2aca094c4730251) (w 0x6a095c111110e 0x3d402b41619826 0x5b207ac2970342 0x20c198832f119e)) (q (w 0x1b2c36886730c36 0x11c4366834f08e6 0xeea091c1230762 0x11cc23880af16ba) (w 0x200c20083dc8393 0xaa42258209828a 0xcc4197816f0542 0xa4317834f0392))))) (q (q (q (q (w 0x184c239861f0c4a 0x11c405786190222 0xcc445e832e8393 0x19bc35e87a70762) (w 0xd3c0858111021e 0x1594068816e84d3 0x1e9c1d889631006 0x9a433786bd073a)) (q (w 0xbd405782a90542 0x60412742bf85de 0xec43d342e3830a 0xc4415988028623) (w 0xa840b781450892 0x9a415f82e30552 0xf841a780af065e 0x9a40b7832f0896))) (q (q (w 0x2bc01481c90106 0x11cc52f834f08e2 0x7d43ce42698b2e 0x1df43e142bf8342) (w 0xafe09182bf0f36 0xafa171c4011005 0x20c197826905da 0x822134c34f0392)) (q (w 0xbbc0b7871b073a 0x146c15082a905ea 0xcc4197812b13ee 0xd3c239826911ba) (w 0x20c0148471015e 0x2da435b412b8392 0x4ac2388473015e 0x121c07980568257)))) (q (q (q (w 0x4b43d38385091a 0x196a02bc4730de6 0xebc355416f88e6 0x3cc0d0815f0292) (w 0x1f7c31f816f00ae 0x4b437686fb0f4e 0x121c23884730de6 0x48c014848d0916)) (q (w 0x65c17288c680af 0x57c0b281490162 0x227c4ec87c28163 0x11cc05880e9032e) (w 0x4ac246848b090e 0xeba058c123159a 0x3cc42f815f01c6 0x18bc115873082cb))) (q (q (w 0x5943d380b10ad6 0x11c4246848b090e 0x2c601481a10aea 0x22d20b2c3470ccd) (w 0x19a20b7c6650c16 0x2c40b2816f0ad6 0xe8409480290246 0x15a058c05706de)) (q (w 0x25c459f416f90d6 0x1844332816f0286 0x5be02b836f0246 0x121c07a825f01dd) (w 0x1e9c02b812b091a 0x3d6058812902de 0x20c0b680fb16d9 0x15c09581230c56))))))) (q (q (q (q (q (q (w 0xa0412b880482df 0x7f445583970c0e 0x30ec5b68117031e 0x1e6c0b787670946) (w 0x165c1b780b101ea 0x15c095812308e6 0x7e460240b18252 0x88c00d886b01eb)) (q (w 0x188404189f70e0a 0x48c1a785970162 0x1282058c47100ae 0x1d943af84d30996) (w 0x48c014847108e6 0x2b220b7c12b0386 0x3ec49741c993aa 0x88c00d81c902de))) (q (q (w 0xd3c02b81230106 0x183a02bc0b108e2 0x11c4310862f0fbe 0x15e058802900ae) (w 0xbb461988250ecd 0x11cc2cb832f1592 0xe44096834f08e2 0x29c439640b180ae)) (q (w 0x2edc47c89068247 0x1d9c0d0819b040a 0xd3c23985971866 0x5be02b8391025a) (w 0x24400d85391821 0x28cc61c80b1112e 0x11c423981a10336 0xe44096816f0052)))) (q (q (q (w 0x295c39341c980ae 0xbcc44e42098246 0x9a45ae820884d3 0x5bc03580290162) (w 0x82602b8391025a 0x1e7c502830516e5 0x129416280330176 0x82461c874903c6)) (q (w 0x1234238847303ca 0x15c1c683910052 0xcc205dc16f0252 0xd3c3a4829f11f2) (w 0xe44096838d0052 0x23e405841e380ae 0x4a40e480bb03c6 0x2c602b8391025a))) (q (q (w 0x14ac043892d0a1d 0x1c1417989f7044a 0x1c1c2b588eb02de 0x11c425480b10e12) (w 0xe440968029069e 0x5bc38240b180ae 0x4b4238870714d6 0x2ee05880570722)) (q (w 0x1cbc0e4c3a10e85 0x2ee05d80b10052 0x27dc53c81e511f1 0x15c1c8812d069e) (w 0x2c60b780bb0162 0x2ee22f85310b29 0x5be0a382f508a5 0x7220f1c1450745))))) (q (q (q (q (w 0x2d542264209893a 0x78c0b788030b4e 0x82439186970742 0x82614182a10552) (w 0x12740e480290db5 0x6c528879b0efa 0xbb4198807b17fe 0x28441d88209065a)) (q (w 0xe4409680b10962 0x8261a7802900ae 0x158c2d783a50d4d 0x9142b588eb0ac2) (w 0x1bfc33e87090e0e 0x2c424e8209015e 0x11c401480570722 0x126a014c0b10942))) (q (q (w 0x1e8202bc4950256 0xe9c3f540b18336 0x8261fe85828257 0x1bdc140c49f0a19) (w 0x14a424242bf8dea 0x79428b82bf03ca 0x289441842c58a52 0x116c48b871085df)) (q (w 0xbd62cb856b11d2 0x1f24177c59705dd 0xbd439780c90e22 0xa4416285410a52) (w 0x8143d1831b052e 0x30a439742f58a2e 0x20ec51e8711080e 0xbd4382887507fa)))) (q (q (q (w 0x81425a85970f46 0x1c9c29481e5057e 0x58a162c517058a 0x19b439742f581da) (w 0x14fc3e989db09ae 0xc1628b82c5040a 0x14a433684850df5 0x135c3e9830503ca)) (q (w 0x145c29f82c513b6 0x127c33242c5840a 0x25fc17a8663097a 0xa7c190854102fa) (w 0x135c41582770316 0xdd4473820113b6 0x165c14b8315127e 0xb1410287a3096a))) (q (q (w 0x78407f43058a2e 0x165c4ed84b5060a 0x3fe1028517058a 0x197407d876f17c9) (w 0x2c544bf82f502da 0x9d425080ff0a42 0x7fc03d818b04ee 0x239c1a4882b0402)) (q (w 0x1e8c1ba83150642 0x81428b85970a82 0x145c102853f058a 0x78626c89cc81ff) (w 0x251a0ffc3a11389 0x794288420186ce 0xc165ba86c485eb 0x254a188c7ff0d8d)))))) (q (q (q (q (q (w 0x10a421e80af1562 0xc6e1fe88c30d8e 0xc7618d87c90d75 0x166c0a3863502d5) (w 0x120c23f82cd0fca 0xd164a9810b021e 0x3ce07981591605 0x25a403880b71815)) (q (w 0x3cc0a040418082 0x22b2038c071101e 0x254a05bc02905c2 0x3ce55880af1462) (w 0x10fc49184f10f51 0x5044b187548283 0x119c22682ed0d66 0x126c361845512d2))) (q (q (w 0x2bc18d836f0742 0x11cc01484710d6e 0x5060ba86bf0b2e 0x2d1a0acc17515e5) (w 0xc6c0ac43479562 0x1fc20a0c6bf0282 0xd5630c831b0f7e 0x88c00d897110e5)) (q (w 0x2a2c1bc82b51392 0xd544b4846708ca 0x186435f80f30d66 0x1fd2079c4730282) (w 0xd8419880af053e 0x2c440bd8887145e 0x50402b861908ca 0x5ee362831b0d7e)))) (q (q (q (w 0x1b1215ac9b500ad 0x5ec3638963152e 0x8ac30c417b8d82 0x1b140bd81750663) (w 0x124c1a7858082f7 0x5b4558847106ab 0x18643df86b7110e 0xde64c686b286b7)) (q (w 0xe1619180831566 0x1adc3e783471161 0x244417f4347870a 0x1acc1d08971015e) (w 0x1ada17fc2ed089a 0x280c3e78bf705aa 0xe7c4b880af0d86 0x113435981470742))) (q (q (w 0x1ad435e86ad08a2 0x1b0a1c2c69b0d82 0xde635b82f306f2 0xdb4057840312b5) (w 0xc1c1bc83230f9e 0x1a6c17f8347070a 0x11e435a86bd0446 0x18e430c85450946)) (q (w 0x12440a884890596 0xd6c22a896908ce 0x50418d86bf02e6 0xb8c226415182f6) (w 0xe8443a810f0d8e 0x261c057892303c6 0x119c0b682cb0716 0x1adc443845512d2))))) (q (q (q (q (w 0x5040a8876100ae 0x19bc35e86c102f6 0x7220a8c31b0d7e 0x14b42fc86c7034e) (w 0x2ac41b7887702e6 0x19bc0148471015e 0x54425c86bf0d6a 0x18644358147125e)) (q (w 0x247c1aa417b8282 0x24bc0bd84351562 0x1afc0a08619110e 0x5ee35b81510636) (w 0x17dc0d38bcd0acd 0x51c011844b12ce 0x52c4fb832f0196 0x1864443892f10d6))) (q (q (w 0xd8435b86b50cde 0x1b140a086b70c32 0x5060a884b902f6 0xdfc36283810661) (w 0x9c079414b8282 0x1afc24c896b02e6 0x52c23981510636 0x88459440278282)) (q (w 0x66c0f6813081e7 0x52e20388c48283 0x1aea0a8c3bd0751 0x1aea0bdc6b7060a) (w 0x9944d342cb9042 0xbfe1df83a885c7 0x2f2182c7510941 0xae205ec4ef0942)))) (q (q (q (w 0xae610c821d03f2 0x248a18dc45b0e29 0x1faa198c8d91136 0x189a1a3c29309e2) (w 0x694111855b0722 0x12d425981a3033e 0x19fa1aac2250e42 0x1ac432383fd12b6)) (q (w 0x68c0cf8263096e 0x23d438e435b834a 0xdb424f81c886db 0x2adc1ad87250252) (w 0x67c0d281a30cfe 0x10ac13841298da6 0x11c40cf81a507ea 0x1a240fe807286db))) (q (q (w 0xeb41b680fb023e 0xa542c6806d134a 0xd6c25a829b0532 0xa5625886d30252) (w 0x20f414f820911d9 0x136414a871d093e 0x11c41ad87250536 0x67c0d18ab70252)) (q (w 0x29843904129834a 0xbcc55c41298252 0x1d7c1aa801a852b 0x4a625984b10252) (w 0x249433f8abd0d7d 0x4a40d181a5033e 0x12c425984cf0352 0x10ac5788a228533))))))))) (q (q (q (q (q (q (q (q (w 0x93448c816702ee 0x281c38e89f5069e 0x1afc0cf81a50346 0x12c403686d282ef) (w 0x28240bb829b896a 0x133c0d482990de6 0x12c42598129114e 0x5de25984b1122a)) (q (w 0x93407d89571231 0x10f425b42998d7e 0x223c37943558fce 0x5de38c89a302ee) (w 0x5dc38e829b114d 0x298439087890e32 0x2af43808299053e 0x4a435f83550e4a))) (q (q (w 0x2a5c267871882ef 0x67c25984b1151a 0x5dc0d481a3034a 0x298439083550e4a) (w 0x47c01e41298252 0x5de1008480823f 0x14ac2d484db08c1 0x1c343718687094e)) (q (w 0x298439082290252 0x8a42d487f28533 0x129c5ba8a1b064a 0x4a438686e30d0e) (w 0x251a14dca610e42 0x225423f84810772 0x1bcc4d184db0532 0x1a1c253852b0536)))) (q (q (q (w 0x1c74094870d0dc6 0x1b4c25a84b100da 0x1c845c78a610e42 0x116c386406d94c2) (w 0x12dc53442998252 0x68c0cf81a507fa 0x1c3423f806d0252 0xa52036c2990252)) (q (w 0xff44134129853e 0x2d1c23a834c833f 0x4d41a641a381f6 0x5b41078510826b) (w 0x18a417e862b093e 0x5656282ed002a 0x543e382550f95 0x37c1f388cd0346))) (q (q (w 0x95410f401581f6 0xf9c466899500ce 0x68c00a801b01be 0x75200ac0fb168e) (w 0x26541c1801b044a 0xf9c46684750696 0x5407d8b4701be 0x1f8c0038998834b)) (q (w 0xdf43e5801b0782 0x87c1c0874f0706 0xf9c46684750696 0x19400a809704aa) (w 0x19c03681a3034a 0x565e981a3034a 0x16e02d806502b9 0x5600a83ed17a5))))) (q (q (q (q (w 0x2aa032c84d0c45 0x195a033c45b1122 0xd40a7817f02be 0xd606f81210012) (w 0x6c47a80fb16f5 0xefc1e18015006a 0x11d41f383ed11da 0x11d447a403597a6)) (q (w 0x6c4b986748157 0x46423a80ab16f6 0xfb406f80fb006a 0x253c293403597a6) (w 0x1a0c22d86750b1a 0xe6c08c8ac1031e 0x1b3a055cbd301be 0x2ac09088f500ce))) (q (q (w 0x2f4c23a80df002a 0xfb423a80351196 0x1541a6403597a6 0x4d202ac15d00b6) (w 0xfb447682970606 0x16e5e9847507ce 0x282c2264035806a 0x5b403d834d05da)) (q (w 0x19c099805480cf 0x2409081690286 0x23b41e183bf006a 0x5406f839b01f6) (w 0x2f4c1f683e708ea 0x11d43f08492806b 0x37c01a8bd307ce 0xdcc19b869880ab)))) (q (q (q (w 0x62c0cb805506fe 0xf9c06f802f1226 0x19e02d803517a6 0x1662055cbd10035) (w 0xd3423a821f0a3a 0x310400d413588ea 0x16c033834b026a 0x2f4c1f68475105e)) (q (w 0x4cc02b405b806a 0x1541c0876d077e 0x48401a8bd307ce 0x37c00a805b0012) (w 0x1b44b5401580da 0x1562388058806b 0x295202dc06d01c9 0x1e4c29d87930a6a))) (q (q (w 0x37e036829c80cf 0x1db2072c06d0849 0x1b43e8412180da 0x4d6036874c8267) (w 0x1f520a7c06d1069 0x1b4407418b80da 0x4e0368012831f 0x32008c06d0021)) (q (w 0x1b4490400d80da 0x68e03688e4832f 0x10da0d2c06d1191 0x1b44bb421f80da) (w 0x72e03681ca852b 0x1ec214cc06d07c5 0x1b43ed429b80da 0xbf603689ce853b)))))) (q (q (q (q (q (w 0x299a192c06d1521 0x1b4588433780da 0xd560368b12869b 0x2db21adc06d15e9) (w 0x1b4550436d80da 0xdf60368ba286f3 0x25a21c2c06d1515 0x1b4610438780da)) (q (w 0xe360368c1c8717 0xe3a1cbc06d1851 0x1b45a0438f80da 0xea60368a728747) (w 0x10a1d6c06d0869 0x1b44c3404380da 0xeee036874e875f 0x2a4a1dfc06d0881))) (q (q (w 0x1b41ca43c380da 0xfe036803e872b 0x1fda1ccc06d0731 0x1b417543cf80da) (w 0x55e036815685d7 0x11ba1f1c06d08f9 0x1b458043e780da 0x1096036866087db)) (q (w 0x10ca1fdc06d07f5 0x1b44a4443380da 0x3ae03680ea886b 0x2c3a21bc06d123d) (w 0x1b4020443d80da 0x1c603680708083 0x56205bc06d016d 0x1b415a415980da)))) (q (q (q (w 0x2c60588a5480db 0xad636f81111781 0x110614382890e85 0x1dac2ab831501c9) (w 0x545d5406180c2 0x287c199401590ce 0xa14141851103ca 0xa0c55c43158512)) (q (w 0x119e00d8451850a 0x5218ac6dd062a 0x2d62237c8f70346 0x1104375447d8222) (w 0xc5423e86df0cd6 0xad218ac5030942 0x275436442b588ea 0x1a7a220c3150dce))) (q (q (w 0xad436e84411572 0xf8215ac2850506 0x23d437344418222 0xad636482b5062a) (w 0x1b240fc89830ab1 0x2a0a18ac2b5048a 0x165c364898d066a 0xc5618a82b50946)) (q (w 0xc5618a88f50d91 0xa0c18a87b30d3d 0xc5615a86e50512 0xa0c25e84d70aa9) (w 0x1b9c144850b0a52 0xa1415a86e5062a 0x1ba4112869e856b 0x222c4ac4315856a))))) (q (q (q (q (w 0x1b9a19ac287050a 0xa2414283351016 0xad618a82b50dd2 0xa2415a822f0acd) (w 0x159a15ac6c9050e 0x200218ac2870512 0xcd63708287050a 0xaf400a84210269)) (q (w 0x56430e413588e6 0xcd423982230cb2 0x114436e83db07fa 0x160a210c283050e) (w 0x10a437582250abe 0x108436f801507fa 0xa2c33b84510dba 0xa2e34f84b9066a))) (q (q (w 0x162a210cb170669 0x1ba441e86eb0852 0x15a439a84d70842 0xa1c14482830ac2) (w 0x108614586e5066a 0x108621084670db9 0x15ec26b858b0dd5 0x15a41ed873507fa)) (q (w 0xa1c14482830ac2 0x108436f828b0dca 0x1cd40e981b48517 0xc14482830986) (w 0xe145820b056a 0x1b940dac1c30439 0x1ec2e485b90006 0xa0c18a83330466)))) (q (q (q (w 0xad435a8005050a 0xada001c6dd0516 0xa142b0844d0b22 0x1b2447a82870512) (w 0xe001833508e6 0x5aa002c3e50755 0x2a620e9c087028e 0x1282141c00301fa)) (q (w 0x22e432142858b1a 0xa26130800c850f 0xa2e31f87fd0dd9 0xa2c0488a9f0035) (w 0xa2e016816b00f6 0x30ba15ac12f0db1 0xade03d867b132a 0x1b3a18ac3831315))) (q (q (w 0xa40be433588fe 0xf962b58b228757 0x1a3c11485470b29 0x116c001856b112a) (w 0x5de00181768843 0x1cbc228c8950ade 0x108439186970636 0x89437c442188f2)) (q (w 0x23c044859a88cf 0x14457e40898006 0x22410980031032 0x93412480cd12ca) (w 0x1c7c34986c51776 0x2e9a044c467044a 0x25944b68afd1586 0x2eec357824d019a))))))) (q (q (q (q (q (q (w 0x1b14349871f0416 0xeec051408f8006 0x2eac15e83bd01ca 0x20545d2864d00aa) (w 0x1ef407d8103015e 0x168a02ac6c502da 0x844042824d15fa 0x82c3e2822100aa)) (q (w 0x23c36286930e3e 0x8842d440558006 0x2352047c0030ca2 0x10140258145003e) (w 0x254c0b6816907c2 0x72a051c0030742 0x9fc4f289d315aa 0xbd413c40e584fa))) (q (q (w 0x158c2b0822f0896 0x10c432642f58286 0x93455e8103015e 0x1b1425f84d70b16) (w 0x10a441087128897 0xff441380af08fb 0x1b1426b84bb0b16 0x11f61fe847c890f)) (q (w 0x11f4244c1ff0e0d 0x2e5c383447d87fa 0xa4c17088ed10e6 0xa7c23e87e30522) (w 0x1cc42258487097a 0x127c36285970ad6 0x112e2b487290e5a 0x137c25e82cf0af9)))) (q (q (q (w 0xa2612e828888fb 0x114c02588fd0ba1 0x10044018333089a 0x100600183a10816) (w 0x6040c386030d15 0x74c57e87e48303 0xc241847f06ae 0x114e2cb8a828817)) (q (w 0x11ec3f282cf13e9 0xecc3b944878006 0xdbc381448b86ae 0x124639386f5091b) (w 0x23e429c8b4306f1 0x129603d80910036 0x114c39382f3102d 0x129e25183230daa))) (q (q (w 0x11fc240848b0899 0x114c39382f308b6 0x51436a859b1802 0x21c046801b094e) (w 0xc8c38b868b0122 0x1b52245c0030946 0x1d6c324805908a6 0xc8c24584790d82)) (q (w 0x117c3b944798946 0x166c27e844d076e 0x5bc1f082a10552 0xe841f98bbd03c6) (w 0x11e438784710e06 0xc19187170d16 0xaa600188788543 0x4141fe8b9d0c91))))) (q (q (q (q (w 0x117c15483e107b6 0x1c5c345845508ba 0xede331816f03c6 0x14a41d588e90e55) (w 0x2eb449c851f14ba 0x50c36a82ed16de 0xe841db8785089a 0x165c01484710e06)) (q (w 0xa8615084a30646 0x2a9207ac0f51071 0xeae215817303be 0x7f60fe858d1285) (w 0xca61ef83290905 0x1c21dbc49f0e59 0x10ec1c340418082 0x1194090407187f6))) (q (q (w 0x1c41edc499092a 0x126c154819e80e3 0x67e22a845d08be 0x1cc2038c17300e1) (w 0x18b42078175079e 0x44c326822312a6 0x2cd4097801b01f6 0xfce36c81490472)) (q (w 0x10407382ff02b9 0x1cc4452864d01d2 0x88c3168175079e 0x6c1e883a107e6) (w 0x52411c8b35025e 0x5cc0af40418db2 0xd520aec14901d2 0x26041388429016e)))) (q (q (q (w 0x2dc0ba87c0816f 0x1fa40df843702ba 0x10438381d5126e 0x8e4097801b166a) (w 0x3c00586d90292 0x1b141fe89c48083 0x1cc205bc3a10082 0x127425183470392)) (q (w 0x126c1c38c1f10da 0x11cc383806b016e 0x3c238812d0052 0x10e1ad804302e6) (w 0x1b141fe842b0911 0x4b4036415d8082 0x10c0ae80410df2 0x10c316892f02e6))) (q (q (w 0x1b602086c50222 0x11414882e5075d 0x1b43838aa50756 0x2c0b9804302ba) (w 0x11649786f88087 0x4cc1c2849706e6 0xf6c022406d88e2 0x1b1415d847100da)) (q (w 0x1b6021862d0082 0x1f7c398834d0089 0x18b402086c50576 0x1b438380430c9a) (w 0x11403c8056808b 0x10c326806d0e0e 0x11cc4be40458082 0x1b62c680f480af)))))) (q (q (q (q (q (w 0x21b439883470945 0x126c1c38c1f0fbe 0x1be42cb802900d6 0x3c05b8aef02b2) (w 0x1e602280430c9a 0x1c1c02dc47100b5 0x5a2022c04500f2 0x1ca4225849f05ea)) (q (w 0x1cb449786f9002a 0x1b640a4890b0b1a 0x10a45d440798d8a 0x5d4316807907fa) (w 0x1b1402182bb008a 0xbc44ae40798082 0x1fc2cd877308be 0x1b43de81470e5a))) (q (q (w 0x1c7c34980c70ffa 0x1b64562801b0006 0x18b44a9840d0806 0x1b1415d804502ea) (w 0x1c1c021864d0082 0xdc2020c66700f2 0x17ac021c1d300fa 0x115c3f285d315fa)) (q (w 0xc3d540458006 0x1fe001860880f3 0x169205bc0030b41 0xc2d340f58006) (w 0x52600188768267 0xa3a0aec0030ba5 0xc3b941bf8006 0xa3e00185da83ab)))) (q (q (q (w 0x166a172c0030b61 0xc2cf42f58006 0xd1e00188fe85ff 0x272a1a6c00312cd) (w 0xc0d543558006 0xd6e00186908357 0x118a1b9c003117d 0xc23043858006)) (q (w 0xebe0018ac28757 0x29b21edc00315f9 0xc5fa43f38006 0x10de0018c0287f7) (w 0x1a8a21dc0030be1 0xc1a9444b8006 0x1186001899086a7 0x1cda100c0030401))) (q (q (w 0xc32844638006 0x11e60018bcc88cb 0xda2244c0030ed1 0xc16a43698006) (w 0x122e0018b4e85ab 0xd1224bc0030fc9 0x11c440340038006 0x126656d86cc868b)) (q (w 0x2e221f6c47307d9 0x41444044a7801e 0x120422c83fa8963 0x294c4ed44b38906) (w 0x143c39344b5947e 0x12ee1aa8a78896f 0xc2e166830b0769 0x28b2194c32902d9))))) (q (q (q (q (w 0x27410e43b58352 0x5d41e544c38386 0xdda037c06f0797 0x2b9400d43778016) (w 0x5c0e982f512ca 0x1b4433986cb03c6 0xddc23886cd08e6 0x1b2c3ba863a86ef)) (q (w 0x684005806e8997 0xaa422f844c80df 0x1a5c1b7887c8553 0x15ac0f1816f0ace) (w 0x1bea269c3a11672 0x8bc23984d31662 0x5c131811704b2 0x159a269c1c70972))) (q (q (w 0x17e42e581a70466 0x5bc319813301ea 0xe843ba836f03c6 0x12e400b824502df) (w 0x203437d41a789a6 0x69c096863f0fbe 0x69e239802909a6 0x51c269c2f512c9)) (q (w 0x1bfc4e188190196 0x5c0d386ed0cfa 0x6a0d3c47108e6 0x11c423981a70572) (w 0x1f5a0d3c1c706ee 0x5a44e1814310e2 0x1f7c37d41c78b2e 0xa244e186ed0c7e)))) (q (q (q (w 0x71c251853303ea 0x11c400480fb022e 0x45e23981a706ee 0x71e0158031017d) (w 0x77c062817501ed 0x1f140e38259064a 0x165c43083170aae 0x45c10583770052)) (q (w 0x31623981a70946 0x3dc3e28abf0795 0xc94139825f0ab2 0x2c12c8519046a) (w 0x45c10583770052 0x5340f989be838f 0xac01883950426 0x79406281c70352))) (q (q (w 0x165c00580090a66 0x128c10583770052 0x4fa062c473034e 0x69c23880c50162) (w 0x54c05340c588e6 0x63c0a682dd05d2 0x15640338b4b09fe 0xa400580090aae)) (q (w 0xddc09f819b08e6 0x45c06287d90416 0x29e0d3847308e2 0x30c09f820714dd) (w 0x11cc01489bf017e 0x277413d40c388e2 0xc4061821303ca 0x165c05381a90056)))))))) (q (q (q (q (q (q (w 0x3140d3820b06ee 0x11cc00480c5149a 0x29e0d384a306ee 0x2401580311151) (w 0x9cc03780f68057 0x1f14015825904c6 0x82c01482050aae 0x29c1448a4d022e)) (q (w 0x11cc1bb81a70946 0x50c145402b8012 0x11c42cb826304fe 0xae0158377014e) (w 0xac018c2c10035 0x243c05a406f86ee 0x3ec12c836d045e 0x1c12053c1c117de))) (q (q (w 0xc9412c40b58726 0x29c07d80991686 0x4b415a80b517de 0x1244015801b0382) (w 0x1bc0d3847308e2 0x1bc14480b106ee 0xac00d8747034e 0x242398377034e)) (q (w 0x2fba037c8f50057 0x29e36586d5155e 0x874017806f0079 0xfec410402f8382) (w 0xbd42f4804280df 0x115c22c849705ca 0x2c60a880e68087 0x200a05ac0fb17dd)))) (q (q (q (w 0x78c306840507fe 0x30e15388750742 0x212a062c2a70665 0x1dea07bcc0d0346) (w 0x2b7a08bc453098e 0x90c07b414d8b2e 0x7dc19289fa82a3 0x63e21781c303da)) (q (w 0x1bba0d3c55f0afd 0x71e238847508b6 0x77e2cb89d716cd 0x135c2ca856f0049) (w 0x2fdc2ab85590a52 0x213423f834f05a6 0x1bc40ef86f5093e 0x11c40e386f70dde))) (q (q (w 0x224a0efc47507a2 0x23bc37d41f3869e 0x11d437781c703be 0x50c22741c788e2) (w 0x140c1f9839f12e2 0x5f44f48a4483bf 0xd3c16981df177e 0x1bc422d884d1042)) (q (w 0x165c29181f90a8a 0x11c423a86ef038e 0xbf20e3c4750d96 0x1b2a0efc25b04be) (w 0x7d623a859713ae 0x2644fd8bc70d95 0x187c10e8219147e 0x11d40e386f90456))))) (q (q (q (q (w 0x1bec5cf8950840f 0x6e41e1825b04ba 0x11c437781f5040e 0x6e60e384750df2) (w 0xf0c4f481f90841 0x7d60ec86f913ae 0x18fc0fa89d71595 0x165c1268ab50206)) (q (w 0x2cd20fac1a90d6e 0xf440fa42078286 0x6e40e384710dde 0xd340c941f588ea) (w 0x9245ae822902d6 0x43433c86f1045e 0x71c37c81b90d6e 0x2645d041b988ea))) (q (q (w 0x8ac30f821d04fa 0x1be42cb865b0372 0x35c0fa8475038e 0x26623a86cb03ea) (w 0x6e6112880d0df1 0xfdc13f82c31741 0xf1c130897f0cb6 0x54450e80f70782)) (q (w 0x187c37c838f07d2 0x165c11182250372 0x26402c801b08ea 0x1ba0a8c41f08e2) (w 0x1bc40b48b8d0506 0x127c1f9406f8cf2 0xc1c42a844d0aba 0x10641fd82af06c6)))) (q (q (q (w 0x12cc22d847f0826 0xd3409985ff0bc2 0x22c042806f028a 0x1be2bc86790de2) (w 0x15645a584f71545 0x24e4259834f0aae 0x50c0a381330df2 0x5ac08080fd044a)) (q (w 0x54437a806f02da 0x18fc33c86f107a2 0x26400d841f00b2 0x2cb423884750dde) (w 0x11c404c80590dde 0x844126406f88ea 0x1adc081815182da 0x6c02c863f00de))) (q (q (w 0x1be23884750132 0x19bc35e813308c9 0x270c5d7810101fa 0x514099409983a6) (w 0xa0c0b68169011a 0x74c33786bd08ca 0x9340d480d681fb 0x26407e801b0206)) (q (w 0xcbc18484808133 0x51417a40fd86a2 0xa0c0b68169011a 0x251452241b983a6) (w 0x286c1a7825d12f6 0x15a422d884d0ff2 0x64434b851b0ac6 0x7540dc8185030e)))))) (q (q (q (q (q (w 0x106c1fe8c0108ca 0x11e20c8c4190826 0x6e60e9816d011a 0x6e40e3c10108f1) (w 0x1a142b18561074a 0x9140c884af0952 0x11d404c882103a6 0x234262409980de)) (q (w 0x50c49c86da8323 0x6460c8816a83eb 0x18ec58c8939091d 0x5f40c883b10286) (w 0xd5c21d860f0c9a 0x208457b8a1b069e 0x19142bc845b109a 0xcca10ccc010c66))) (q (q (w 0x862141c08d0556 0x26403783d104c6 0x23e40a68b788433 0xf0c0c481ef0ab2) (w 0xdb20c4c29f047a 0x165c0c4828993ae 0x23e45bc418984b6 0x192145c29f0ab2)) (q (w 0x1ec04180bf16ca 0xa2c101855916f2 0x3c0098301176e 0xa4416c82df0312) (w 0x1642cb8753058e 0x2fe14f825b0946 0x2fc0e080330439 0x275c00640bf80b2)))) (q (q (q (w 0x46c02c8597007a 0xa2201ec47104be 0x15b416a41898b2e 0x304436b86db0ac2) (w 0xa260e986d10daa 0x5b407e816b0196 0x31c600828881fb 0x3f447c81ef056e)) (q (w 0x2dfc1e1839b0416 0x5344bc40fd80b2 0xf0c07e8bb703e2 0xfdc01e818916fe) (w 0x165c251825b017e 0x16410c806f08ea 0xf612f811b08e2 0x195c07480e117b5))) (q (q (w 0x80c18c823d014a 0x10bc0c7821d147e 0x1dbc0e581c308ea 0x16408d87ad04be) (w 0xf63e4803d08e2 0x23ba05fc1f31099 0x2504327864d08b6 0x19144108411051e)) (q (w 0x193c5698c010c66 0x26410c803d00de 0x9240e88488807b 0x9f42ac822f09ae) (w 0x15bc2ca40e1869e 0x14a421d847b01fb 0x300432285571042 0xd743268357069e))))) (q (q (q (w 0x19140a1863b01c2 0x193431c8c010c66 0x1140c840e186ba 0x384022c16902d6) (w 0x18cc322835d06ae 0x125a070c6391802 0xcbc00f82cf05ea 0x46e0a28449065a)) (q (w 0x3862cb80e11099 0x1e6208dc1d30235 0x536362855904ca 0x14a40a6863d0d8d) (w 0xf4404c80e10aae 0x21341ae86c5069e 0x1aca0a6c03d00de 0x5340d082051252))) (q (q (w 0xf42cb86c50aae 0x1bc426835d069e 0x62631e86da829b 0x165c0d082051252) (w 0x73c116418f8a52 0x82c38f8693103e 0xd3c4d741d180b2 0xd7c02c81d105fa)) (w 0xe8c35d031e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3689785712290115936290),(2,8006841807123250741447),(3,74961887318280648151580769),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,127008090284239),(12,136903090692231),(13,1425454),(18,2109625644654627951987072470450248),(19,123707273224246),(20,15101321425),(21,123710024900743),(22,963884132261617799),(23,1058469619772547207),(24,842273747243163694),(26,8302034751047790559389),(29,999920627204333703),(30,122609976402017),(31,72846082427810885567455377),(32,131956496031856),(33,18611220422137665523062324834819235846),(34,18611220422134038671834539944170504218),(35,16107651119),(42,9150666038282174726191),(43,1013430876330262673),(44,123160269013145),(45,123709487816849),(46,1053955574716882970),(47,9187482954240879911051),(48,72846304027460790325469337),(49,8486502173637977514081),(50,123154966642704),(51,1117025214175748264),(53,1080992560946274383),(54,1058448728514027575),(55,14967038030),(56,1013431975841865881),(57,137451504222230),(59,1053942374201942070),(60,32342455235198897004625926),(63,14942407690241203429452),(68,1080990368232030255),(71,3689785707339628953625),(74,69520835506147046703808558),(76,122609975697433),(77,118211393020039),(81,3763572688034594045974),(83,8486466157488832184407),(84,117659959230615),(85,93462179725334),(86,211690075019395083),(87,14362787926),(88,65592121722282586550730899),(89,1116995523670302840),(90,83020040822863),(91,1787947744971800582),(93,7785553997),(94,8892371092703496495273),(95,16174129249),(97,31133529640788441071632390),(98,463918595677175822),(100,75264118786712700137881800),(107,11745411094),(110,8486475169636828995731),(111,14228750536),(112,67404329742958882212929560),(114,9224214306203637072006),(117,8523409194577598709928),(119,68010305411922267738923087),(120,9187523502580377649304),(121,297139463151920168618810458146),(122,1823976541990764550),(123,1121530463808970967),(126,7248511061),(127,16846266539),(138,64987511238522682488291475),(139,71032989125551935960080559),(141,247617327739696971799891034139),(143,968376186748395655),(144,123709286916303),(145,9150666053128802877545),(146,136903627759817),(147,1117025214578606253),(148,109408588259375),(149,9187523502582592594067),(150,131956496654414),(151,1080966727188471920),(152,1035927981598785704),(153,1841990940500246534),(154,1040455223410811022),(155,1126002722790916142),(156,15503999145),(157,116010692018355),(158,137451504312347),(159,1080992567792353327),(160,1035930730847658157),(164,1842020078632157194),(165,544997684231807063),(166,122609975697462),(167,75264635363109005894017224),(168,3691372566),(169,65289668811875002524770439),(170,136353803862102),(171,1121528813870358728),(172,1013431976445845649),(174,1787984033285242952),(176,1040455772025577518),(178,16644964508),(183,45942944673003547302158342),(187,4169414573953584365602),(189,8855446074959027961910),(190,136905372598441),(192,126449676312611),(196,136351924977761),(197,136904298930380),(198,98416089710726),(199,9150652536279386136673),(200,3689763189343169822746),(201,222108060024866),(202,481928594260836378),(203,1121528813870358744),(204,99515601338502),(207,306288693402168177632592384882261897658378),(209,136903762043084),(210,8892344075504718610592),(211,4464634544973983318050),(213,3800479664988045328394),(214,1121528813869342808),(218,127005875363982),(219,10847144912192706764806),(220,2914828786065815552018),(221,1237006),(223,1805998431794724936),(227,16322380285829145002393610),(228,8120975447),(229,98968060395688),(230,1035927981128999046),(232,41210875355072999435627947980896215119),(233,647179),(234,1747451636638908488),(237,127008760193063),(239,100617059401881),(240,544997684500291622),(241,5839118355),(244,163830319898634),(245,163834346430474),(250,9150589463894302851099),(253,9224430507025914781835),(254,129207784398987),(255,5906292791),(256,4169414573953047470114),(259,122608097312795),(260,14563614824),(267,47832447205414),(271,136903761952921),(281,168228903346194),(285,100067639189650),(286,837770147146154130),(291,8670987650768647348397),(308,62129588265002),(309,9150517408498885935224),(310,16644489368),(311,8634076139426088599690),(320,59380809392170),(321,56630151036935),(322,16846184635),(323,1008889885857603610),(326,123157516910679),(327,1837523629186318408),(330,9187564045425740357849),(332,977399330801049742),(333,132505379938511),(334,121510196502728),(336,72846451637447675584757839),(340,16617114724945678600789326798979743754),(343,12027664488512367419398),(344,12027736546106405347334),(345,827484),(348,8523359645636318584998),(349,123705259122711),(351,8634112167667311427626),(352,842273747377692807),(354,138004615774379),(357,123157516845110),(365,126458401448087),(368,16711819465),(369,1121498573340737689),(371,16108036313),(373,75264524660122166715080909),(375,75868581655987618347335880),(378,1751918947952836614),(380,12175328513094859710474),(381,8670969627573977735313),(383,1769933346462318598),(386,1022439723510440111),(389,2028471242300673572443619741220870),(391,8892389111500119351435),(392,136351656378422),(393,9150666051479267565703),(394,1085485721588998279),(396,837770147750158471),(397,136354475212893),(398,14564114486),(402,842273747646120104),(404,436897548205678614),(408,9187564043226314358990),(410,123157785313368),(411,9150670557824788324519),(412,262473514573408822846990909467),(415,3691298835),(418,1121520016703504534),(419,123615616890470482393096210),(422,222653386547206),(425,15053052125886106181711),(426,207189223567081478),(428,463919145969901590),(429,4464585000429071990818),(436,4464562479132198584337),(437,7584096273),(438,842273747176202390),(439,7181361231),(441,4132561623150076985416),(444,98967590625448),(445,614091105900306089425726202024),(446,8228090128972100378763),(450,1824012831176761416),(451,123709890822301),(453,1058444880223993998),(454,9187577559523358728417),(455,132505379938449),(457,62129588461647),(459,136900741783705),(460,9187564045425673248975),(462,247614305056154502556540813318),(465,67404514350054094482522262),(468,810744151738220686),(469,1837523630058872904),(470,1085491220153868441),(471,1823983689890152463),(474,91816402411590),(475,1080992560946405475),(477,116562259992721),(479,9187491972435452076177),(482,7969808679346279465096),(484,9187559539076595646664),(487,9187491980680044454033),(491,3837386691975249059863),(493,1751930493898776586),(497,69823804979453883109982376),(498,66528037658721),(499,9187564043223227007144),(501,571995401465889127551577735270),(502,1013430876934668495),(503,1103503968926335111),(505,287235942948317587565823270984),(509,15052993577442018426905),(512,2454419176951518773069777580736518),(517,30226724555076230629834775),(530,1085491219147202705),(531,123709488226505),(535,127005875364010),(537,9187564039927511089312),(538,8892344075504718610636),(539,16617317539137287850411227893060452358),(540,137451504066707),(542,9187491980683266064544),(543,136904768725208),(544,47834259308599),(545,128652525052010),(549,15052993577442018517068),(552,4169446100800579010594),(553,8670987650768647446703),(560,193132550029904561722414415878),(561,1837523630058831951),(563,131955220398127),(564,1908857),(565,1121528812259319953),(566,62128917250065),(567,1121528813870309583),(572,1992478062234533183494),(574,544999333499256905),(578,59380809195562),(579,117269752556264099083395151),(581,3689785715037888118818),(582,1035945569220870223),(584,1053968771004874854),(587,1747451637511462984),(588,963856642323038294),(592,1917155),(593,1884387),(594,842273747712466959),(595,8117405148284489687179),(600,1058448722608381977),(602,72846414604324296996520075),(603,8634112113790838980650),(605,32342381592339438033256454),(609,1040445325658415249),(613,927843788020965423),(616,132506856521909),(617,3689560502617302450182),(621,508966138433773641),(624,544992186337779753),(626,1121520016703488160),(627,110016529734010096818184268),(628,15053083657681976754216),(630,132506655137993),(633,1121523314097250473),(634,1753189),(637,69521425955105635693109454),(639,1117020816129196200),(640,616564264862611900152912478359),(642,63778855813202),(652,8597025012095827361942),(653,15704121379),(657,9224457533571414220973),(681,1121528814205788361),(687,504460889471647778),(696,6510272586),(704,8191327264449422286865),(718,122060220260487),(721,213311967002658),(724,224856839094306),(726,216060746072098),(729,3187015),(730,1004405532986228875),(731,3186983),(733,9187559539076260069576),(734,3186987),(735,74961887160650264221007992),(736,222108462702602),(737,3350827),(738,972895730972352647),(739,3186995),(742,3350835),(743,1035908187906162790),(746,3285329),(747,8191178623677325320289),(748,1080944184179867760),(750,1116972981198831736),(753,3187019),(754,262466865186225991416331452422),(755,123710024925262),(758,1053922586415644778),(761,1116958681976922126),(762,549710062648836114465542234251),(778,74962293200719307437859016),(779,999917878961135639),(795,1085496164600455284),(798,8121057377),(809,1085491220154286240),(822,991336),(824,819754099772031030),(826,102264380407942),(831,963869287847886934),(833,1008886590141939808),(838,74962293200719307437867208),(846,1080992567254687822),(848,8670987650768714457258),(850,129205167054990),(852,12027736551604970176584),(854,606227),(860,824242854582894678),(921,8855495625551522644155),(924,8634076139426289926282),(925,9150621011627119288416),(926,66496860624034254516519052),(927,74962256289212361784475745),(928,8670969627573977489550),(930,1004405533186908185),(933,16175046873),(940,100617059385513),(941,3691192334),(942,132506990534801),(943,1044962122311065775),(945,5839044630),(951,1040432131183337622),(952,9150593984536427307062),(954,47834057793561),(955,16779059415),(956,824241204979908742),(957,129205167055014),(959,16779059407),(960,8191322757010028044430),(961,463916396049752102),(962,6174728218),(963,75567014238819217106985038),(965,1053968771675086944),(966,102816082436235),(967,113812004266123),(968,8191327264458348617875),(970,16175014089),(971,8892384612848831693007),(972,75264229273503114548084790),(978,137451504312474),(982,1040432131384664214),(983,8120844338),(985,463924642386993199),(986,1126029114626760843),(987,8117346601489736564881),(989,8634076139426088837262),(990,5838921742),(991,1085491220020134095),(994,16107307055),(998,999917328870465671),(1001,1121528814071767211),(1003,8634112172071934607410),(1006,113811735502894),(1009,9187577558973267247304),(1012,8486326530506415587462),(1013,136904768684244),(1014,14564352146),(1015,1130521717258764434),(1020,136905573990569),(1021,819734300642893839),(1022,5838684185),(1023,991320),(1024,6510231626),(1025,247613398214211335395356065798),(1028,72543851211628798608523421),(1029,62129588420682),(1030,136905372786896),(1032,16174096465),(1033,8523238035801190350995),(1034,1040449725517127830),(1036,5301985306),(1037,508966138500882511),(1038,1085494518957400233),(1039,1080962878159519856),(1040,794712),(1043,48384350666807),(1044,1053941280395296874),(1046,1116971878263963664),(1048,69521425955105635693084872),(1049,69521425946094587946287304),(1051,1121520017039089872),(1052,5838921754),(1053,1067476821644869837),(1056,6577381426),(1058,127008761110697),(1059,8560329705974331457736),(1060,1040455772629491847),(1061,1121530463808970968),(1062,794704),(1063,66526963794005),(1065,128106460143714),(1066,891353100192596835057327996998),(1067,75264118786712700272099528),(1068,58830382293009),(1069,5838921778),(1070,544755278848754778213436227722),(1073,1117010367815549017),(1074,131953610326070),(1076,11409866798),(1079,72845971923012668978749582),(1081,8634076139976448901318),(1082,56630755123279),(1085,8121098343),(1087,8892344075504718160017),(1089,72543851211626049359200400),(1090,9187564043226314301583),(1092,1171482),(1094,1022417732472324178),(1096,14026547292),(1098,63779258589276),(1100,67404514305009850864844948),(1104,75264524655623515695136942),(1105,463919145969926223),(1111,1117005966950203407),(1112,8892344075503846113422),(1114,1085496717980688557),(1115,96218677207186),(1117,12013437026),(1120,33853797224887238302957602),(1129,58830046773327),(1132,75264524642109967228846280),(1135,1121528812595183789),(1136,9150666051479267893455),(1137,98531217821736868208263240),(1140,8121057372),(1142,999917878962192582),(1144,1121523315976626377),(1145,15235178612),(1146,15772401851),(1148,11409154063),(1150,51132592922694),(1152,222108463186019),(1153,8191327264454120013898),(1154,9224214310602153345158),(1156,9150666051479267508390),(1158,1080987069696835665),(1159,58830785011762),(1166,122060220801225),(1169,136905372664009),(1170,1044962122311327951),(1171,69521425959608685430431946),(1173,1008889885857865751),(1174,450385254390497290),(1175,5301780497),(1176,7584096335),(1177,262473514573395310948597170203),(1178,842273746773524627),(1180,1004405533523222682),(1181,128100017422374),(1182,9187577545770603692070),(1184,224857712001058),(1186,132506923434157),(1189,7674633752569162375303),(1190,8744756604418706219206),(1192,66528037576792),(1193,5906292758),(1194,5906292806),(1196,1058448728716075162),(1197,5906292761),(1201,136351656615990),(1202,213311967060002),(1206,222108060082210),(1207,96218408689799),(1208,129205167055002),(1210,262466865186225991416331493382),(1215,130304208887976),(1217,1049465169229766826),(1218,127005338452137),(1220,8301872591221211914295),(1222,1058470170803527855),(1223,8191327264457341853834),(1225,98416425255046),(1227,1085495065290580110),(1228,131956428505135),(1229,1040455773166624934),(1231,463901001343385614),(1232,71637156783834992324255886),(1234,8486470650642897944723),(1235,102266662387880),(1236,445878354550276102),(1237,72544146395566073649102998),(1238,127008760782983),(1240,1085489569880154254),(1241,1121528813870399654),(1244,1049465171377447046),(1246,56523075042764573104979992),(1248,463918595744325646),(1249,5301985302),(1250,48384350765111),(1254,58830852251686),(1256,6899902037667010003090),(1257,842269349062525062),(1258,15772115119),(1259,137451504263341),(1261,132506856521900),(1262,16644464807),(1263,8523413693231168536710),(1264,11745444009),(1265,7181320203),(1266,1126002722925289626),(1267,69521425950597084236365958),(1269,1080977166776803345),(1270,1080992568462647392),(1271,129204226744335),(1273,1130531065322496166),(1274,58829241442374),(1275,58829241442318),(1276,109406709170190),(1277,64986515114354248252702858),(1278,8670987641421523443850),(1279,9187519004480523329683),(1280,6899902037667010003095),(1281,1053968768856514614),(1285,15033663581),(1286,8892375581457636491430),(1289,11745288327),(1290,9224457533572756398253),(1291,1008923428546789520),(1292,130303873360038),(1293,62128917282895),(1294,136905372827879),(1298,69521425955103986492752072),(1299,1121523315976298665),(1300,1013423729169260689),(1301,5091464235976343886985853390094470),(1302,58830784872486),(1303,508963388580814865),(1304,9150548930945954291766),(1306,1117015867252736089),(1307,70428415494743934782554318),(1309,5839077402),(1310,8634085150470546735193),(1312,16443400338),(1313,1085491219280551951),(1314,8670974130622171545768),(1315,136905372811433),(1316,8855364996965891448886),(1317,100616656707630),(1319,927841582420713487),(1320,129204361732238),(1322,9150670556728430788776),(1325,132506856030313),(1329,124806315221163),(1330,8523413690482456576143),(1333,62129588420687),(1338,1126029112009506955),(1341,10470252679),(1342,8634112177562647789606),(1343,927837741647061136),(1344,129204361732262),(1351,124806650757288),(1354,16443400372),(1357,62128917282833),(1358,102815948193838),(1361,927840490828922958),(1363,1008919573410086987),(1364,8486322025257118032006),(1366,1008905284121591904),(1367,117660227665943),(1368,117659959230487),(1369,8634004068080235757582),(1371,1035926881885814886),(1372,43435675926575),(1373,463918595677175855),(1374,5838921766),(1376,968367938397724810),(1380,8634112172063478898702),(1383,3154329617),(1385,66526963687497),(1386,1126002723327787155),(1395,113811735830663),(1397,62129588461610),(1398,132506990682257),(1404,11745443879),(1405,96218677100583),(1411,3691102215),(1412,108807751488354105707266086),(1413,9150666053128802926642),(1414,10133889062),(1419,132506722246863),(1420,1121528812594897041),(1422,8892384607900559597766),(1423,113259563843727),(1424,8855491120852516995114),(1426,58830784905258),(1427,123314861323729655803740198),(1429,9150666050929377050720),(1431,1080977167783157775),(1434,122608097312922),(1436,7785340978),(1437,127005338247303),(1438,11207893047),(1441,100617059377294),(1442,8120967255),(1445,1067475719784079514),(1446,842269348123074694),(1448,1004405531576033302),(1449,14462706763836066160646),(1451,113811198886023),(1453,11141234734),(1455,13355384919),(1456,481942341645951023),(1461,58830784946218),(1464,6510272537),(1466,62128917250127),(1468,8855491051025005592590),(1470,3154403342),(1471,950361788238839958),(1472,113262180294678),(1474,1040455773166362759),(1475,102265387163793),(1477,62128917250121),(1478,6510190618),(1479,1425521),(1482,7637758287067730985106),(1485,1712225),(1488,7600900817820719300686),(1492,136355548889176),(1495,43434400669721),(1496,963872585040011353),(1497,963856092365594713),(1498,2957639),(1499,9224430507025579278504),(1500,1117024663345758320),(1501,8855473083357954695207),(1502,1035927976699158551),(1503,136353267228750),(1506,1058448729051619497),(1507,842273747645841542),(1508,74962256293718160435437736),(1509,1117015867253014617),(1515,15772114990),(1516,129206509232267),(1518,963870386285043759),(1519,11409670190),(1521,96218677125259),(1525,671779),(1527,56630687948822),(1528,8707705472140105195665),(1529,1121528813870317779),(1531,58830449418317),(1535,43985767284783),(1536,6510207053),(1539,1121528814138876077),(1542,136905372786893),(1544,128658297012323),(1545,1040455772025577647),(1547,69823804402924402805981206),(1549,1117021358502240355),(1554,1121496923335000208),(1557,11408883751),(1558,93469629595694),(1562,1121509569194475544),(1563,66526963753040),(1564,8560329705974331482318),(1566,69521499773588983296360601),(1569,16442474583),(1570,8855491124152259838026),(1571,1053959970750283802),(1573,131956831207471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2494784 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d4251845314a9 0x7be2388059033a 0x2b020f9cb870789 0x7bc0f981191552) (w 0x4c427f879505d2 0x4662388059033a 0x2b520c4c5290311 0x7ce0b581ef8286)) (q (w 0x1c6c021884f03a9 0xbd40f284850e5e 0x31c0f9808d11f2 0x45c3c6851b0332) (w 0x156408c8b3b0312 0xd5c1a780590b2e 0x63c29481d306a2 0x38442681d106ba))) (q (q (w 0x1bc01e83d10132 0x18ba08bc47508e2 0x14a41af81170c7a 0x1cc208bc06f109a) (w 0x21341ae85290c7a 0x75208bc11700de 0x74c1ed840b0822 0x10c427828e8233)) (q (w 0x5a404681450266 0x1c7c349811902da 0xd441ab835d0e62 0xd3c08b855703a6) (w 0x10e0a6806f109a 0x25fa08bc1531699 0x1564406898304ca 0xd3c02c82670aae)))) (q (q (q (w 0xf40708043109a 0xf44238806f0132 0x99c44c881e8233 0x45c2ec80e915aa) (w 0x252c21885970f1a 0x3a6238805902e2 0xd441ab835d0089 0x199c07486d8808b)) (q (w 0x3840218119121a 0xd3c1e88099007a 0x11d4037884d06ba 0x11c4367803d88e2) (w 0x2661a6896c8087 0x279455640e18202 0x4e45b5870e81d3 0xe8c250871103ca))) (q (q (w 0x165c074819b178a 0x38432140e99272 0x3ec074801b00b2 0x1bc0b5814302da) (w 0xf4021870b0d02 0x1e2c28840e188e2 0x87438881c305e6 0x23e400d81e503f2)) (q (w 0x1bc070807b0122 0x3860218471007a 0x79438881950491 0x1a0c55681ef0d76) (w 0x14443c58b3b037a 0x7dc0d4871105e6 0x1a9431181e503da 0x1ec04188f9043a))))) (q (q (q (q (w 0x71407240e98b2e 0x27e2072c597037a 0x128438884d505e6 0x12ea072c0e50ef6) (w 0x128c22987110f16 0x434084814301ca 0x6c074816d02d6 0x190a072c6bb03a6)) (q (w 0x3941058baf00b2 0x11c423a80e10d76 0xf6021803d00de 0x1ffc36d40438b3a) (w 0x38617f85de80df 0x1f8a072c3fd0029 0x27400d40e98ad2 0x4665f1801a822f))) (q (q (w 0xf40b48617089d 0x53619c88008273 0x28b20a9c14502d1 0x144200ec01d003e) (w 0xbe20b8c05100a6 0x4cc0b380a3003a 0x11dc0a281490646 0x190c01e86410c66)) (q (w 0x112c0ea85e300a6 0xffc322884d060e 0x1e141d08801080a 0xf4320864308b6) (w 0x17e02f8bc68313 0x63e1be89bd1669 0x6a0cac5970f49 0x97405741bd83da)))) (q (q (q (w 0x12645d941d1807a 0x2bc366805f166a 0x23c01841ef807a 0x19fc0f780190dda) (w 0x2bc37f867d0d9a 0x102401e8a3503a2 0x102405782610312 0xc60c4803d146a)) (q (w 0x1d12047c03d08ed 0x23c00c81d180be 0x1bf40c48a350d9e 0xa1a0f7c031007a) (w 0x92c367822f040e 0x6240f786bb020e 0xc601e80310dfa 0x5a44e18143026d))) (q (q (w 0xf443141378b2e 0x197424c89388313 0x7d43fe41ef807a 0xac0c481ef081e) (w 0x43c23c41ef8062 0x78c0e98b390372 0x19040f9c63f0ad6 0x9140f786330c9e)) (q (w 0x7be018803d08e6 0x7bc558813d02d1 0x4f601e85970312 0x156414780bb1771) (w 0x15fc0eb84d70b52 0x19f420e84150ad6 0x13d401487090c82 0x5b20f7c03d0062)))))) (q (q (q (q (q (w 0x103c08286fb094a 0x18cc0f9864e83eb 0x11cc12281ef03ea 0x4f60188189027a) (w 0x5d40c4c19f0899 0x19a445781e30656 0x24020f7c6fb0d2e 0xd340e48bef06de)) (q (w 0x7bc20786330c7e 0x1d8c02583d3003e 0x2bc558816d02d2 0xa427a813d1462) (w 0x4f601e803108e6 0x17c59a84990cb9 0x4f401e86cd03df 0x4f20f9c0310056))) (q (q (w 0x27bc52241f584ba 0x1ec1b786d71686 0x11cc5c0801b02da 0xc423981050d96) (w 0x3ba0fac1f503e6 0xac0e84137826e 0xc40f9813d03ea 0x97402f818e83a3)) (q (w 0x744318863b04c2 0x63e09e80310056 0xf8433988030551 0x1ff402583a103c6) (w 0x11cc365816d011a 0x2ac401e80af09ea 0x2bc201840d0062 0x2ba0e8c03d031e)))) (q (q (q (w 0x6a0f9c03d0ffa 0x13cc39341f589e6 0x2fbc1b7801b0962 0xf8414f8775026e) (w 0x2d4435b41378742 0xf40578473026e 0x7440f98143032a 0xf40c78ab1027a)) (q (w 0x25c432541378062 0xdbc31d81430036 0x4dc31f81691386 0xf40c780af1562) (w 0x1e12018c03108e6 0xc4c00d41378286 0x63e4b8801a827b 0x254c0aac03d02a9))) (q (q (w 0xc40aa81050062 0x1cbc1b786fa820b 0x193c01887fe82ab 0xe001895483a3) (w 0x5aa082c10503a1 0xac0f741d182e2 0x41401888210dfa 0x7be01e86cd015e)) (q (w 0x120c37886790615 0x12c00f832908fe 0xf7c1ee816902da 0xc44ad81ee83e7) (w 0xf74223833483df 0xd04352420382d2 0x7c2304207931a 0xf418283308433))))) (q (q (q (q (w 0x1aa42d98496845b 0x11fc2418955059a 0x125c4f182f4850f 0xc441086428513) (w 0x14c062428b83de 0x228c1ce808702d6 0x120c08788fd06ae 0x14e153835908fe)) (q (w 0x18ec00d805f0edd 0x444087802b02de 0x4144a980fb1562 0xf432088750c92) (w 0xa2c01884730c7e 0x16d40c6403183de 0x35c07d876f1026 0x2bc366802d0386))) (q (q (w 0x70c06b405f807a 0x4160188059018b 0x223410e83431825 0x70c1d0810501f6) (w 0x305a082c03100b2 0x177c25082ff030a 0xb3c00f82b112e2 0x54c02581431796)) (q (w 0x4443de883907c2 0xc402c81050ee2 0xe8401e83230972 0xc402c847700be) (w 0x70c15c4105807a 0x17c01e80af0d9a 0x304c531842e80bf 0x1dbc10e81cb0686)))) (q (q (q (w 0x1640e1825f0f5a 0xa1c146416f8062 0x5bc01e818d89ea 0x23c191895301f6) (w 0x12e4018805900be 0x98c0184105820a 0xea20f7c10502df 0x28a0cac19513ca)) (q (w 0x8740d4824f030a 0x2bc0b6807b0d66 0x165c0ca421d807a 0x65410e86ce832b) (w 0x5a40b6814300f6 0x99c0f784b900b2 0x23c1918031020a 0x28ec4ba816a843b))) (q (q (w 0x25c4359428b971a 0x42c281828b0286 0xa2e088866f021e 0x112c24b82f10899) (w 0x1b0c4f1813305ea 0x19bc35d84050516 0xf54088810b021e 0x23c19184f5043a)) (q (w 0x7bc057803100b2 0x654367421d807a 0x50c03d829f09e6 0x5a40b681f307be) (w 0x2bc082803100b2 0x7ce10e803d03de 0x44435d81ad02f5 0x7bc057810503e6))))))) (q (q (q (q (q (q (w 0x632082c21d007a 0x2bc10e81050646 0x41625c803d03de 0xdb20bdcb4b17e1) (w 0xc401e86cd0d72 0x2f2c0ff86b2831b 0x2f220d6c03d015e 0x63405741ef908a)) (q (w 0x77c018418d807a 0x7ce13382e283bf 0x28540ef41ff8062 0x16408284a303bf) (w 0x7fc0d685970062 0x16408284a3142a 0x23c10385970062 0x414251803100b2))) (q (q (w 0x81e12f803083ff 0xea20f8c1f10d41 0x96c1038bb70682 0x2a6a10ec5970062) (w 0xa2e17a8461092e 0x5b416782ad028e 0xf844a9816902a6 0x1b4433986b30222)) (q (w 0x16410586d90daa 0xc8c148c3a10062 0x8742cb81fb031a 0x128c04781ff03e2) (w 0x1b3c0188059020a 0x7c6018805913aa 0xa9c4e088110981 0x1ec26b899683ff)))) (q (q (q (w 0x87615381ff0982 0x42c154c10f0265 0xa1c0518b8d0896 0xad612d80308563) (w 0xade00880130ce9 0x1641038319056a 0x41436a42b58062 0x27345a2872e8573)) (q (w 0x86c19e855909ae 0x49c50c82050352 0x41401880590d9a 0xad40b781f1007a) (w 0x49e36782b9011e 0xdb40fb80fb00e5 0x275c0188597031a 0x7dc13540738b2e))) (q (q (w 0x44c20382630bba 0x3ec4a9803106da 0x1cc089cae706da 0x275c0188059011e) (w 0x5be01880590b2e 0xc402c80fb01ad 0xb042da8682831b 0x1640c6836d126a)) (q (w 0x3340a9421b8062 0xe8448789e308f2 0x86c0d48a2d055a 0x1bf434087110e1e) (w 0x414122812702de 0xada093c1f1007a 0x320b7c03104ca 0x6b4133816f04ca))))) (q (q (q (q (w 0x155a006c1270062 0x30f4102816f9736 0x414018800d0336 0x652006c6cf024e) (w 0x5a40b6814300f6 0x1a2c5de80a2832b 0x2c9417881d48337 0x79400e815305ea)) (q (w 0x4443de83a113c6 0x1dc4135872f0d2e 0x11e20a9c4f5015e 0x19bc361890f13c6) (w 0xf54088810b021e 0x1640a98267032a 0x101401e80af0062 0xf4057840707fe))) (q (q (w 0x19bc14486c2835b 0xf6405789c50216 0x11fc4aa82a5055a 0x66c0d6820592a6) (w 0x2bc047832309ea 0xf4082800d024e 0xf4057828d03e2 0x98c5e5400d824e)) (q (w 0xa093c03d0062 0xf427a814b0d26 0x49e09388208297 0x44e018811300b1) (w 0x101c0d6c26304d5 0x6b210dc1ed0062 0x7b410d82870296 0x13d409380730226)))) (q (q (q (w 0xc402c808f0646 0x962039c03d001a 0x98c39d4113831a 0x8bc08981a914fa) (w 0x1c443878713121e 0x3401880730dfa 0x1ce0f8803d020a 0xc8c01e8291015d)) (q (w 0x4140068073011e 0x99c0ca400d8d9e 0x652089c0310222 0x162c3fc84d707ae) (w 0x44c5018c4307fa 0x2bc018805902a6 0x101c1ff8405007a 0xf4057819b001a))) (q (q (w 0x1cc04781f10646 0x13d40cd8205020a 0x7c4082808f0646 0xa3401e8073015e) (w 0x3601e8073015e 0x277c44680fb0189 0xf4239802b0386 0x166006805f0742)) (q (w 0x251412f825b01d5 0x17e00680290062 0x10436c8a750bb1 0x165c40c82250286) (w 0x4b402c801b0056 0x77a02cc00d00be 0x17e02c84a30b2e 0xf436688b506d9)))))) (q (q (q (q (q (w 0xee440140738062 0x270443a8b3905a6 0x1cc0c08abb021e 0x3ec06587e9045e) (w 0xa8440c89c30122 0x3427a84a30056 0x17c00d803d00b2 0x24e401f8a4480e7)) (q (w 0x187c36589451742 0x1cc32d822302e6 0xa4018805f0036 0xfe006802b08e6) (w 0x1b34103825b01dd 0xc401e89d5048e 0x2f1a02fc12d08e6 0x3ec3f4804703fa))) (q (q (w 0x4b402f801b1386 0xac02c84a3007e 0x2d2c1b6403f801a 0x43c26940598062) (w 0x1442ab80590d9a 0x32c10980fb0306 0x206404889c30286 0x126a02cc01b007a)) (q (w 0xe1c0b9857d07fa 0xc432d8bbf0df6 0x13d402c84730052 0x6a40e1884709ae) (w 0xf44ef84ed0662 0x3401584730052 0x9fa02cc03f0942 0x2dac0f2865d0932)))) (q (q (q (w 0xf42cb86cd0e0a 0xdbc36b405f8056 0x2be410e4073807e 0x3ec039836d03da) (w 0x1244018805f17de 0xf402c803f08e6 0x98c5df405f801a 0x1bdc1d0849f0ac2)) (q (w 0x11cc018803d0dda 0x2d2c12f8010811f 0xf43668bc7046a 0x6a428c40118062) (w 0x4403981ff1696 0x3ec3f485570ab2 0x206404889c30286 0x1244047805f0036))) (q (q (w 0x11cc014803d00b2 0x4601f800d0056 0x277c0e1813f0035 0x12840158473007a) (w 0x1660068011007e 0x17e38283930e0d 0x11cc02c849100e6 0xfc006812d007a)) (q (w 0x2d340bd40738022 0xac1c9862b0cca 0x4b401e805f00d6 0xac05a836c8057) (w 0x17c0358a2f0062 0x4409684730922 0x3401f803d00b2 0x17c0358b8f00e6))))) (q (q (q (q (w 0x4409680590922 0x34239803d007e 0x186c4d08aec8023 0x5b432b892f00f6) (w 0xae00680290062 0x44401fc0270ca9 0x44057800d0056 0x724363402b807a)) (q (w 0x114c036822d093a 0x2f429180eb0056 0x4405784730b2e 0x9a02cc00d007a) (w 0x2f74048805f8f7a 0x2bc02c801b00d7 0x166006803d0022 0x44057866d02a9))) (q (q (w 0x135c0068473007a 0x12842768331108e 0x3401e847300b2 0xb3c17f8b5280b3) (w 0x5144a983e1003e 0x1ef441c83a1028e 0x16433c86b70222 0x4405784730972)) (q (w 0xaa02cc00d007a 0x128c006847308a6 0x1ac057402b80b2 0x44403b406b807a) (w 0x6c015849117de 0x44057847300d6 0xae02c800d007a 0x11541c389230f0d)))) (q (q (q (w 0x254c2f383fd0936 0x1adc32d811102e6 0xa401885970056 0x44057800d08e6) (w 0xcac226402b807a 0xe840f183e1033e 0x21c32b81730ce6 0xfc08887bd00da)) (q (w 0x6c27a80290062 0x2bc015812d00d6 0x1660068011007a 0x199419581730311) (w 0x146c1b781e307c2 0x13d401480310742 0x1ef40438111007a 0x34096805900ee))) (q (q (w 0xf400880af0056 0x44405186ce801b 0x2bc1d08beb0d66 0x5ac03d81b48023) (w 0x15ac56981a68053 0x1b3c33986db0057 0xa3a018c5450972 0x88441085a90822)) (q (w 0x157a01ecc0115a6 0x18ec3ff857f083a 0x16636d856b0ce6 0x164035c3ad0cad) (w 0x3401885450972 0x1b658f823c8063 0x1b2a039c3af12d9 0x10441b940318062)))))))) (q (q (q (q (q (q (q (w 0x208431e82d3061a 0x151436d86cf109a 0x1c402c40878a06 0x342a284b90cae) (w 0x1b3202cc031010e 0x2d1422d847f01ca 0x1dfc01886db0d9e 0xc601880590b1e)) (q (w 0xa640c80290035 0x1b2c36789310db1 0x158c24e81ee80b3 0x9144e181b90036) (w 0x1dba047c029028a 0x89400d81ef11e6 0x1b642b5808f01f6 0xc433986cb0db6))) (q (q (w 0x23a42248168811f 0x152403f83db11c6 0x168c2f084e30a9a 0x16a405d857f0326) (w 0x8a40e9806f0ad6 0x1b2c36d86b30db2 0xc404786d10ce6 0x130c00d407f8972)) (q (w 0x1b64115861b044a 0x2d6115861a811f 0x23e03f8031011d 0x1b6202bc17500ad) (w 0x254436740318062 0x4400a83fd0db6 0x23c03f83230972 0x115402b40118062)))) (q (q (q (w 0x1b341d0844d0cae 0x274514813505da 0x89400d822b0c36 0x4603f80110062) (w 0xc60e1806d0369 0x166202bc3fb08c5 0x7bc00d406d801a 0x23e0db80ac80ff)) (q (w 0x2b625584ad1035 0x2b4c147841108c5 0x89434940bb9802 0x31624282be817b) (w 0x1b52072cafb0035 0x3ae36d86d910f6 0x1c4a043c0870022 0x3be38a870f10f6))) (q (q (w 0x1204297836906e1 0x17541c280bb11d2 0x4162e485cb0b9a 0x10441ad8bf70901) (w 0x1384037857f0916 0x158c06a81050466 0x15ac2b0854508fa 0x1b5c36a8c1101d6)) (q (w 0x21c36886730db6 0xa02037c6cf0022 0x135c29489cd041a 0x21fa043cb170eba) (w 0xc241974105801a 0x1b2c294808311d2 0x2c5c2aa861b069e 0x135c1ad81590ab2))))) (q (q (q (q (w 0x15fc32b83fd082a 0x15ac037863b0ffe 0x3400886d50ce6 0x3403786db00d6) (w 0x1be00683ac80d7 0x1ae008806b01d5 0x120423f82d307e5 0x3414d834a81d7)) (q (w 0xeec3c080de8227 0x18544584127801a 0x341bf89b1001a 0x20841fe8138825b) (w 0x43c200413588b6 0x21d415381e317de 0x285c60680de8273 0x4fe035880d05c2))) (q (q (w 0x50c0af80b902c5 0x3ec1e681690cae 0x108c5f983f51096 0x1ac1708157071e) (w 0x310c42540b9801a 0x80c241892a8297 0x12740a583fd043e 0xe2405c86cd1872)) (q (w 0x13ac09f880d069e 0xd7436540b980d6 0x16209fc84d0db2 0x23458340598172) (w 0x20c41cd88008173 0x2fbc0b686cd064e 0x3441083fd109a 0xec400b88028297)))) (q (q (q (w 0xfe44818a25058e 0x30a0a9c00d1062 0x3ec0a986cd021e 0x64449181450296) (w 0x2134410835707fa 0x19cc36a86cb08b6 0x4fc02c806b0da2 0x29445a183a88187)) (q (w 0x30e06186ce827f 0x65a0a5c0ff0aad 0xfd20a9c157085a 0x303407b81a3152a) (w 0x10b449140f7801a 0x14e225805282af 0x12e400a842307d5 0x1842224159801a))) (q (q (w 0x1e5440a83bd0536 0x1d8a030c00d002a 0x34038415f853e 0x1d744a6887280e3) (w 0x24a0b9c00d0706 0x16ac1d58a1b1536 0x2e2a049c0b70266 0x27443740b7882e)) (q (w 0xaba04ec00d0706 0x444086810901c2 0x14407a85c081c3 0x4240868167133e) (w 0x1b545f786ca80a3 0x186c1b586d882f7 0x56609281588303 0xfc20c4c00d07f1)))))) (q (q (q (q (q (w 0x34249418d801a 0x656006834a8323 0xd220cbc00d0929 0x341fa419f801a) (w 0x6b600685f4834f 0x20220dcc00d0f99 0x3441941df801a 0x7be00688ec83db)) (q (w 0x24720d2c00d0349 0x3441d41f1801a 0x7fe006892683fb 0xd2101c00d05f5) (w 0x3447a4035801a 0x81e006898e840b 0x26c210dc00d146d 0x3439c421d801a))) (q (q (w 0x8b600683ee843f 0x18a11ec00d0e81 0x3439f4063801a 0xa1e0068b1c848f) (w 0x1a144c00d13cd 0x341874007801a 0xa460068902851b 0x9ba150c00d1355)) (q (w 0x34512426f801a 0xad60068790855b 0xbaa15bc00d079d 0x3401d42b9801a) (w 0xb0600684fa8077 0x10d2161c00d0865 0x341bd42cd801a 0xb5600687ba859f)))) (q (q (q (w 0x10f216cc00d0ca5 0x342c042df801a 0xb9600685d685c7 0xb7a006c00d1105) (w 0x59215cc37f0572 0x7e400d42e980e2 0x7060e0801a83f3 0x6a050c0a10035)) (q (w 0x7dc00d41c5838a 0x70e0e1801a83ef 0x6a10ac2150035 0x1e3c00d409f813e) (w 0x6b60d6801a85d7 0x1fa2101c2030035 0x283400d42f98416 0xbf645b801a85f7))) (q (q (w 0x6a17fc9e10035 0xcdc00d430193fa 0xc1e509801a860b 0x2692184c75f0035) (w 0x1d6400d430b8416 0xc3e5ec801a861b 0x2282189c9050035 0x289c00d43178416)) (q (w 0xca65c2801a8633 0x6a195c9fb0035 0x260c00d432d8716 0xcce1d4801a865f) (w 0x6a19ac9590035 0x7ec00d412f825e 0x4c6098801a83f7 0x6a19bc9850035))))) (q (q (q (q (w 0x2e5400d43398f1a 0x82e10583e2867b 0x6a1a0cb570035 0x2cc00d43438b7e) (w 0x9ae135801a8167 0x6a1a4ca810035 0x274c00d42e585ca 0xd46424801a8697)) (q (w 0x6a0a0c1410035 0x35c00d435997e2 0xda625a801a81af 0x6a1b6c96f0035) (w 0x27400d402f805e 0xc6018801a813b 0x6a09fc13f0035 0x29fc00d41b5836a))) (q (q (w 0x6e08f801a86e7 0xa2a08fc58f00d9 0x5141d083e1003e 0x4440258953080a) (w 0x1b3c36c88390f7a 0x2bc19186730da2 0x12a42b1404b848a 0x4440bd428b895e)) (q (w 0x49c1d8820086ef 0x186c1018117109a 0x12c36886730456 0x11c36c86cf0186) (w 0x49e0ba82b68097 0x12c32b83bf0169 0xf2205ac06b0db2 0x10a4272819705c2)))) (q (q (q (w 0x8064c48656832f 0x65c101c377015d 0x91405a86cb0402 0x16ea1bbc06b0096) (w 0xdee1a2814f0782 0x18ea1bec10301ad 0xd244d3837d04ca 0x20841fe85c5039a)) (q (w 0x914426834f02fa 0x7361bb806b0d9e 0xe8441c83ff0299 0xb4c0e6814d815e) (w 0x1b44367884d1042 0x7361918503048a 0xe9c03d823d01bd 0x1440d3867502da))) (q (q (w 0x49409a8b0d062a 0x1b540d786730a06 0xddc41083fd051a 0x2084169814d00d6) (w 0x734111861b109a 0x140c12286d10d9e 0xdd42ab414d8646 0x41c4a941cd8a6a)) (q (w 0x914057863b1762 0x15c436741078d9e 0x248c01a8656862b 0x5341bf81cd0316) (w 0x30c0a6c06b06ee 0xe44171861a86fb 0x10a40ab80c9069e 0x91410182e38d96))))))) (q (q (q (q (q (q (w 0x1ac1be814d06ee 0x41a008c011029b 0x44025846f03e6 0x9941f34107829a) (w 0x1640a641f384ce 0x301c0254059820e 0x12e02c814d0022 0x440a683990169)) (q (w 0xadc32b40598096 0x1b2c100822b0c36 0x16402580110db2 0x129c58f8674816b) (w 0x5e42898c2d0066 0x7cc18c81d903ea 0x88c6038a1d07ce 0xf3416180590c36))) (q (q (w 0x10fc0c883910fd6 0xe3427582950486 0x53405a80110096 0xd3c176819e8023) (w 0x1661db87288097 0x92a03ec07d03a1 0x6cc07a83db0462 0x64c2d186011612)) (q (w 0xa0203ec07d0b52 0x291c09881e5017e 0x5f40a58130816b 0xa7c49d8558817f) (w 0x47a083c29b0226 0x44e35980118022 0x45c098c25d027d 0x1b3c089806b0302)))) (q (q (q (w 0x2dfc40a413f823e 0x52e0b680fb155e 0x46008803f027d 0xad42dd414d8262) (w 0x1aa0bec429024a 0x1c432b414d829a 0x19d40b6817d155e 0xbc187814d00f6)) (q (w 0x4609f801100d6 0x4409f858f0efd 0x9bc10f82c88023 0x1ec131814a805f) (w 0x4fe0e1806b036a 0xcb2008c0110226 0x4c4089414b84ba 0x68c15a80de8263))) (q (q (w 0x98c55740df82ae 0x1b428a8556829b 0x7fc49181ec82fb 0x19d406f889102fa) (w 0x1b3c22d8131013e 0x4403581cd0032 0xd461241318226 0x62c16f8923006b)) (q (w 0x52c08b813106fe 0x4403581cd04c2 0x97419940118226 0x4fc008811e8263) (w 0x128418b40118226 0x4fe0238010823f 0x52e15881670145 0x6408e80dd05f1))))) (q (q (q (q (w 0xbb418a40dd9246 0x19d406e86cd03da 0xff430d8923051a 0x21344108223069e) (w 0x4408980190d9e 0x14120bec06b027e 0x17ac0ae83b30ade 0x116c1698bf706e2)) (q (w 0x3044111884d1042 0xc8c36886d70d9e 0x5f409f85450022 0x2abc5d8895282bb) (w 0x44c13186cd0d9e 0x1ac09f815d08de 0x37621480dc82bb 0x37415c81750cad))) (q (q (w 0x88c30d828d0cea 0x44c09f815d0032 0x186a06ec01100d6 0x1b5c36a8223010e) (w 0x4406e813f02ba 0x5741bf806b101a 0x154c0f64011827e 0xa04592852905da)) (q (w 0x30e00880c2810f 0xa2206ec05b0c51 0x9841a282a10256 0x1ac089801b0852) (w 0x1faa00dc0c30022 0x16c0ef800d0436 0x4406184290cae 0x1ac089801b023a)))) (q (q (q (w 0x1b340a6817a801b 0x1ac00681130022 0x49c32b400d808e 0xdcc018401b8186) (w 0x3408981c30022 0x1b64112806b0036 0x18c172836c801b 0x1ac13181128037)) (q (w 0x3400882e28063 0x29a023c0c300d6 0x11c01886cd0022 0x4600884ca8063) (w 0x9842508349151d 0x44c184825d0386 0x1b32023c00d09d6 0x6ec1a240118022))) (q (q (w 0x10a441b8bf31486 0xc4061804702a6 0x98c008800d00d6 0xc403580470226) (w 0x460318682801b 0x1bdc315835f186d 0x2bac39540318e5e 0x1cbc091866c808f)) (q (w 0x11e023873080d7 0x1c4438789ed0501 0x30e11a800c814f 0x32089c2370019) (w 0x7e400641238b1a 0x4fe139800c8257 0x320a6c2770019 0x9f4006415384f6)))))) (q (q (q (q (q (w 0x5ee13c800c82bb 0x320bec1bd0019 0x9d4006418183ee 0x64611c800c8317) (w 0x320dac2eb0019 0x1ccc00641bb840a 0x73617d800c837b 0x320e8ca010019)) (q (w 0xc0400641d993a2 0x7ce49a800c83bf 0x320fac9f30019 0x2a7400641f7864a) (w 0x7fe185800c83f3 0x32100c3130019 0xcd4006418f831e 0x4be097800c8407))) (q (q (w 0x32102cbd70019 0x9fc006421b8872 0x8d645a800c843f 0x3211bc3390019) (w 0xb400642398a32 0x90e1a1800c805b 0x32059c0b30019 0xd2c006426784d6)) (q (w 0x5060a0800c84d7 0x32139c3590019 0xa140064275978e 0x33c5018566801b) (w 0x392084c109019a 0x4443de824f00f6 0x280c4b1856081cb 0x9e660d872a84ef)))) (q (q (q (w 0x9ba008c0110bb9 0x9ee05083410072 0xe410387ed0371 0xe6005804316b6) (w 0x10e0f082490d81 0x15fc2088bf706b5 0x15ac5d48059109a 0x6e603586930e52)) (q (w 0x6e213ecaeb0d81 0x1ac023827f87ca 0xa1610281e5014e 0x314023852b0371) (w 0x9fc12141b980d6 0x2caa13fc20500d6 0x9fe121827f0ad6 0x9fa021cc2b0085))) (q (q (w 0x45c0cf427f850a 0x2b605686f0851b 0x2c8214aca491099 0x2ba14dc1e50256) (w 0x101c5af42a1826a 0x5ac03d82a104de 0x53403642a1836a 0x50c10282a0856f)) (q (w 0xa16142826704fe 0xa863608b6b0d6d 0xae63948b6b0df1 0x77e09187b503bd) (w 0x434026810906a9 0xa540dc816902d6 0x9fc0a184a303be 0x2ba026c0ef050a))))) (q (q (q (q (w 0x57c13740ef9476 0x57e08887bd00f6 0x4cc5c6844b08d9 0x43c33786c508c2) (w 0x20e40b5804f0216 0x13d405780ef02d2 0x286c28d811a809f 0x3be056835d16ea)) (q (w 0x2fac2f2835515d5 0xff40d3839b1002 0x434426882106c6 0x514191816d01f6) (w 0x1e0c127411b828e 0x24c17681b31002 0xd9c347871b033e 0x7944268aeb069e))) (q (q (w 0x59c137829f17be 0x8140da811b00f6 0x3a2049c147028a 0x208422d859507fa) (w 0x1862074c7270a56 0xdac176834f051a 0x1b0c501880b109a 0x49410280e90126)) (q (w 0x3a62fd88548127 0x3a208dc3db01c2 0x7413782f5053e 0xb4c08d816d00f6) (w 0x164396884d1042 0x1a4c38f87290d8a 0x15e40a281470126 0x4d410281b50646)))) (q (q (q (w 0xbc42e381d4803b 0x202c20283ff0466 0x1b0c50182cb121e 0x66c0af81450d8a) (w 0x7405784f5009e 0x13410281b50646 0x13634e82be803b 0x1341ae82b90e59)) (q (w 0x24b426e8024809f 0x165424f80258ade 0xd8c37a869d0dee 0x213410280ad01de) (w 0x12ea049c14708b6 0x16437c872d0172 0x4d40a281470126 0x862074c20507a2))) (q (q (w 0x51c22683e1064e 0xe8408887bd028a 0x60c07480af00ba 0x116c4f582d3009e) (w 0x81414a8821109a 0xbdc496401d803a 0x1c4438580a7188a 0x7410287130452)) (q (w 0x13e0a18134803b 0x50402ec46913b5 0x21340258510814f 0x99c13c872f03ca) (w 0x276a025c0a70166 0x72074c141065e 0x9ba025c1bb0096 0x1b20afc29f00f6))))))))) (q (q (q (q (q (q (q (q (w 0x12c426834f017e 0x2d4361404b803a 0x17438a41838d82 0x1e2c03e405d8282) (w 0x188c113805d0af2 0x1c3c38586810e22 0x2742a2804b0d76 0x12ea025c01d0376)) (q (w 0x234c05c81d3074a 0x116c37d872f04f2 0x170c0f4405d814e 0x1adc15081d30176) (w 0x17435e86c30d8e 0x1760dd804b003a 0x2e40e9835516d5 0x1bbc3888aa70d5a))) (q (q (w 0x17403ec6bb0e1e 0x1bda02ec1bb0096 0x139a04ec6f5016a 0x1814147856f073e) (w 0x1140a2834d0266 0x116c42682b306ae 0x146c0e98c010172 0x1f40c18545013a)) (q (w 0x6ec025801d00ba 0x1f740318266803b 0x7ec13a8152808b 0x4ac091801d0fba) (w 0x77c0c7404b8946 0xed2025c4a30096 0x9bc017832b053e 0x2cc395872f027e)))) (q (q (q (w 0x11403180070302 0x14bc47440458fba 0x8cc2e481bf08be 0x158c23e839f074a) (w 0x1c3c122856b0ac2 0x1c543c587110e16 0x11600e804b008a 0x1c1202ec9310ded)) (q (w 0x101c00140318062 0x1f633c86ed0007 0xa3c24b839f11a5 0x2b4c356813305ea) (w 0xbcc28d8c0103a6 0xc627a803100fa 0xc4004c0090071 0x6e031801b002e))) (q (q (w 0x1cbc5b581e517bd 0x6c059872b0df6 0x6e022804b003a 0x74c018c2830975) (w 0x1e2c55386ef0d5a 0x6c03ec70f0e22 0x4c200dc04b008a 0x110c022c11703f2)) (q (w 0x12e0dd812f04c2 0x92022c2610089 0x225417b82f106ce 0x116c405884d15d6) (w 0x8ac3124025893e 0xc8c1e88045004a 0x29e0a1817a813b 0x8bc22780b583ca))))) (q (q (q (q (w 0x243c1d0845b15d6 0xc8c04e84f5004a 0x1142012c04b025e 0x94345871708b6) (w 0x7e2012c12f0096 0x3fc5ef404b822e 0x3aa04ec1170eba 0x113425e839f0aba)) (q (w 0x65426b82ed053e 0x1c6c2a28559033e 0x4a075c481069e 0x98412e82b511be) (w 0x45c1318a3c822f 0xff4075809f0bda 0x64240847f069e 0xa5c1ba88de81d7))) (q (q (w 0x4fe04f8bde8263 0x9741bc414184d6 0x3aa0a2c26102fa 0x6ec012872708b6) (w 0x652075c01d0036 0x5aa0a9c55910a6 0x514053c07b014e 0x6404f82750307)) (q (w 0x6ce24f81528337 0x45c135813f0b9d 0x66c0d9882107fa 0x45e01280191736) (w 0x79404f8275014d 0x21341a780870366 0x21e08b80250032 0x112c4f181670291)))) (q (q (q (w 0xe84051813f8f0a 0x116c410884d06ca 0x21c34586290e06 0x1b404e832309ea) (w 0x6c0758117004a 0x8ac0974025803a 0x3ae0a08682810f 0x4c455641178032)) (q (w 0x98408b825d01be 0x3c0c1802e81bf 0x1bf4487822f01d6 0x114311808701be) (w 0x64012870f0e22 0x9600e801b0376 0x2fbc02981e3068d 0x1c141ae8c01054e))) (q (q (w 0x2b434787270dee 0x4d426d8092808b 0x29ac1e8869d009a 0x4d202ec05d093e) (w 0x17602e86f501de 0x13411780b50f09 0x21e37687d708b6 0x1ab428d801f05e9)) (q (w 0x74c50d89f7090e 0xd745ba82f313ea 0x17402280ad010e 0x740dd8025025e) (w 0x29c12a8b5a803f 0xff40c4814504a6 0x240ab82c71042 0xbcc24f8030808b)))))) (q (q (q (q (q (w 0x1765b88c348063 0xaa402940878dda 0x1c9c3828bef03c6 0xc4246405383a6) (w 0x300402982f30d5a 0x13d4043851b03a6 0x6c00f81bb008a 0x9403e8025003a)) (q (w 0xa740cf401b8376 0xe9c14c812107da 0x1ec3de8276803b 0x7e057802f0742) (w 0x784331822b01b9 0x940d48b5a804b 0x79403580470036 0x5b417482ba804b))) (q (q (w 0x1ac13e802500f6 0x7c0f2801b0082 0x7e102818104d6 0x960578ab10ec5) (w 0x604102827b003d 0x26e407f8776803f 0x28410a81cd0aae 0x7c1bf812d050e)) (q (w 0x7e0be801b040a 0x312018c2bb0ca9 0x794020806b0a56 0x9ac00d8205003e) (w 0x29540ee8b5a808b 0x8240fe404793b6 0x2c7c1c88aed0d1a 0x11c26b84f90166)))) (q (q (q (w 0x11400d89db14aa 0x81400f817d04d6 0x31429582b8808b 0x14e10281e500d6) (w 0x2aca018c03102d9 0x155c057834f0222 0x5b40ae82c50fde 0x67403d80330476)) (q (w 0x14c52a8047060e 0x5f400f80450016 0x10c585401f840a 0x90c035817b045e) (w 0x7c0748205003e 0x1ef401f401f840a 0x9f43624033815e 0xadc00f40438d86))) (q (q (w 0x18ac5758628808b 0x38c52040538c5a 0x50c4448bde80d7 0x7e022801f00fb) (w 0x1ec0138a7b005d 0x6d40a1816b1072 0x20e401f4045815e 0xa7c1374087815e)) (q (w 0xcc088807b07c2 0x2bc0da80430742 0xe0442e81788127 0xf0441b826b022a) (w 0x15cc1e6822d052e 0x65c0a785bb0792 0x62c0498429024a 0x1dfc0da81e502fa))))) (q (q (q (q (w 0x24e00d801f040a 0x10a409280fb06f5 0x2f7c03d803302da 0x24e00f801b0126) (w 0x2860f882ad0581 0xb0405083c1029d 0x7ba050c42903e2 0x20dc149843f05ba)) (q (w 0x28621480a10192 0x1345f7836f0e4d 0x29c0f280aa814f 0x284057803f0222) (w 0x81400d801f0126 0x2f7c19d818c8127 0xf240a6806b106e 0x10a4092877f029e))) (q (q (w 0x2840434045808a 0x8140498143008a 0x1dda022c01f0036 0x7c00d837f017e) (w 0xec181406b808a 0x248c3df8a2b03da 0x57c413403b86fe 0xff40da80af0066)) (q (w 0x6d43bf803b063a 0x1ac022801b003e 0x60401c406b8376 0x162c3fc832f012a) (w 0x215c17783910782 0x10a449187770192 0xfc59e8b5a8073 0xe4057803300f6)))) (q (q (q (w 0x1ac00d801f008a 0x207c1c98aa2803f 0x39a019cab71052 0x854138801d01da) (w 0xcac08e84271496 0x9ac0c0801b00e2 0x7ca00ec01f0fba 0x1ec10a816d01f6)) (q (w 0x62c135801d005e 0x1f740dd82010302 0x6d413a401d803e 0x7c3ee801d02f6) (w 0x51400f401d82ca 0xe600e817b005f 0xe40c882510679 0x7600f801d005e))) (q (q (w 0x6c19582150259 0x7c3ee818104ea 0x1164dc85588073 0xa1c00f87dd0072) (w 0x156201cc01b06fe 0x7c01c830d059e 0x139201cc01b06fe 0xdfc2148125006a)) (q (w 0x7c00d806d013a 0xec2c48558806b 0xee00d806d06fe 0xec04f821d0359) (w 0x741bf8039006a 0x760dd801f0036 0x8ac0b2805b00a5 0x7c0dd812f0036))))))) (q (q (q (q (q (q (w 0x20b4310403583ca 0x20c1b08ac88073 0xd341348c468077 0x6ec27a851b0326) (w 0x96407d80d680a7 0x152c22e80fc80d7 0x14c0468ac906a6 0x13d428d82291282)) (q (w 0xcc00f825b0376 0x1340be806b1496 0x7409781e5006a 0x14a019c1bb003e) (w 0x9d40e7801704be 0xd4026803303ee 0x740f2817d0302 0x5e00f812f0376))) (q (q (w 0x21a40e082570511 0x9d2019c17b0322 0xe411b88690382 0x5ec11787d70076) (w 0x6ec00e80170066 0x21a200bc01f025e 0xbe017817b04a2 0x295200bc01f002e)) (q (w 0x1c12019c17d1496 0x31434787270272 0x2b241a785570a52 0x2403d80b30fae) (w 0x8bc13a828b008e 0x5f40c0803300d6 0x7400f801703ca 0x115447440098376)))) (q (q (q (w 0xd3c3468293059a 0x14a403d87d71592 0xc140338bdf0512 0x64443481c104ae) (w 0x90c186817b045e 0x5c0dd801d0012 0x7c017801f0036 0x2200bc2b70013)) (q (w 0x1102004c01700fa 0x25543b880178742 0x85426a401b815e 0x238400d829f05aa) (w 0x6e00482030942 0x2ac401281db0499 0x23840b2802700e2 0x6c10184a10012))) (q (q (w 0x2409e826a8037 0x7d200ec2030942 0x5da00fc00908d2 0x6a412481850916) (w 0x2dc4a88411003e 0x2ea00fc0ad0452 0x1be40e980b90266 0x7e00f86930e3e)) (q (w 0x7c39889310df5 0x6c0ae829b052a 0x187a00fc01d018e 0x592012c44304d2) (w 0x96115802500b6 0x940578b3d13bd 0x2400f8041007e 0x80c00d84a103ca))))) (q (q (q (q (w 0x2e0bd801d0016 0x6e005818b00d9 0x128400489dd1211 0x6c17f81bb0016) (w 0x266c10a82d48017 0xb5200dc12b057a 0x760958b5b0992 0x155c00e821514c9)) (q (w 0x3fc0be812b13b6 0x9603b86b6803f 0x18da017c06f04d9 0x2c2b5812b02fa) (w 0xcc0b787148067 0x1b400580ff005e 0xbc0198668805f 0x182019c17b005f))) (q (q (w 0x1e5c0da837f1326 0x1eda01ac0090652 0x2f7c0d380a50e96 0x72c0e8800f01b2) (w 0x2419b823b0276 0x1fbc07d824a8073 0x216430c403b86d2 0xec36186b70d76)) (q (w 0xaec125403b8232 0x66401d806f004e 0x8bc01c81a10226 0xbc03680350652) (w 0x63c25080330012 0x30ac124400b8016 0xcc117800b0caa 0xc35d400b805e)))) (q (q (q (w 0x2bc3de866f0d7a 0x2bc5ef807b00be 0x216c32a400384ce 0xe057822f0006) (w 0x2bc001885b0049 0xbc019822f0016 0x1f415b8003831e 0x3403640038006)) (q (w 0x24001807f0017 0x277c00f821a801b 0x8e401b81990656 0x133c0b0837903ee) (w 0x5f40c084a1103a 0xc00681c30256 0xc0e188690012 0x2c407840038012))) (q (q (w 0x741cb82410152 0x5f418c83790226 0x128400480030036 0xe5c558400d8256) (w 0x6c006807b02da 0x5f4004812b0942 0x2af4012400d8006 0x133417381888037)) (q (w 0x132400287ea803b 0x23c407383a7003a 0x13341738206800b 0x742648500803b) (w 0x90400d80af000a 0x44c0c081a9072e 0x4ac250831906f2 0x34001817d0012)))))) (q (q (q (q (q (w 0x1d6c5bc863e800b 0x6e095829b052a 0xc400d401d824e 0x1ec0528397003a) (w 0x1426a8b5b053e 0x12841358181001a 0x5f400480030256 0xa7c00b8024800b)) (q (w 0xd4419484d5015e 0x4ac2508009038a 0x764002c2b7000a 0x5e11f817a801b) (w 0x3600681b50331 0xa00dc0e510c9 0x76250800913fe 0x12c0bd822f0035))) (q (q (w 0xcdc009801d015e 0x340dd8009000a 0x6c089817a8037 0x87a006c005001a) (w 0x9cc0bf401b8246 0x1d40ad8163063e 0x69c21881a30852 0x85c012401d8006)) (q (w 0x2bc4ef81a9003f 0x8bc09d80d9003a 0x764009817b03a2 0x2400d84a1066e) (w 0x197a009c00d000a 0x4ec0d383fd08fe 0x4c505817b03a2 0x4ec1a24013800a)))) (q (q (q (w 0xc009817b03a2 0x140bd4013800a 0x6c117801e8037 0x4c05789df0352) (w 0x3400481bb0942 0x1403e8005002e 0x30b400589ac801b 0x24002800d038a)) (q (w 0x74406d82fc800b 0xb8444288d901ee 0x12843e9880d17be 0x6ec26880090376) (w 0x24001800509d6 0x70c0a28868800b 0xe0048003000a 0xc044822500a9))) (q (q (w 0x5b4028816a800b 0x2e11280028013 0x6f417686ad00e5 0x2403d8b2f047a) (w 0x1a4c111862d0a06 0x164079400d8e3e 0x1b143948bbb001a 0x128c11286930e3e)) (q (w 0x1600285790006 0x361248231075d 0x22009c3830329 0xf6c126400996fa) (w 0x244378867912ca 0xb5c4604017810a 0x64a00dc7ff0afe 0x2d8407a84e10956))))) (q (q (q (q (w 0x42408681e7093e 0x5b45be899f0012 0x7e1c18064803b 0x75c0f38133164d) (w 0x5b44cf8109021a 0x15fa012c1af097e 0x42403980278956 0x9240c2801d0ad6)) (q (w 0x1bea00ec1af049a 0xa7c03d80910026 0x88c3d980250c5e 0x7434b82790e5e) (w 0x88400d40138a8a 0x1a2c38b872b0ad6 0x7600185450026 0x28b2017c0d508f1))) (q (q (w 0x5c401781b10046 0xbe2b1816d02d6 0xbc045808508f1 0x258c361856301aa) (w 0x19bc36082771406 0x1400181bb003a 0x2a5414f893c8063 0x2bc0d181a70312)) (q (w 0xc0d780fb0222 0xd3c521801e8067 0x1bd42358628803f 0x9201ac0910102) (w 0x265be8009093e 0x41c14b80330499 0x96001807b035e 0x28b4168811b0499)))) (q (q (q (w 0x1bc433c849f16c2 0x24404280250dee 0x15e42a281af0012 0x43404c40258006) (w 0x1a2c001816d02d6 0xc0a019c0250e2e 0xa5c4bf81d9001e 0xe0c58c819f0aae)) (q (w 0xd437a8629156e 0xcc03d80910102 0xc40dd8003004a 0x8c21b400f800a) (w 0xe445ff86bb0546 0x5ac0658559069e 0x1af4111861902da 0x11ac35b8a4f0cde))) (q (q (w 0x19c43cc82230c32 0x13a2019c545046a 0x8c16881d70266 0x134a01aca2d139a) (w 0x5c401bc0350362 0x5b40b581090073 0x1af433785790a8a 0xee3618a030d82)) (q (w 0x293c3fd83830365 0x1b0c01d804180f6 0xc400786c10066 0x3e00284a30006) (w 0x382018c2650c91 0x40c018403385a2 0x844006403182da 0x3c00e896d0062)))))))) (q (q (q (q (q (q (w 0x1c5c3458003000a 0x296c25f400d8376 0x22c04282211352 0x15140d0833f0012) (w 0x742bc8009835e 0x340dd8005001e 0x104361400d8006 0x15142bc8036801f)) (q (w 0xba00ec6bd0cde 0x5c400e827712c6 0x3c0b6816b0212 0x1b0c50186c10cde) (w 0xc00281bb001a 0x362b5801a800b 0x1643d98033097d 0x1c3a007c1af0d26))) (q (q (w 0x18a43248425026a 0x2b3c40c86f51896 0x50c0b481030006 0x15e400480248037) (w 0x20e4057801b0026 0x1400181bb0286 0x24112800e8013 0x20e404280af0036)) (q (w 0x50c40c816902d6 0x2600181bb000a 0x54a007c20f0085 0x1adc03d800f0706) (w 0x2b3c40c816b0c32 0x50c0048a030d82 0x1600180050376 0x622004c211002d)))) (q (q (q (w 0x34398400f8252 0x89411080bd0e3e 0x15ac013800c8027 0x1934218800e801b) (w 0x40c07d82250e5a 0x6ec0b687bd015e 0x3e00184670006 0xc0078225165d)) (q (w 0xc25c8012801f 0x3e002800f0027 0xa00bc0790425 0x12e4110800d0be6) (w 0xa42006c00316fa 0x1c54179847f07fa 0x1514006401b8636 0x242508003062e))) (q (q (w 0x6ec0018005001e 0x24940ee820a8013 0x4440a8400d9336 0x6ec250800d015e) (w 0x2600180050012 0xa54006c03f0d75 0x1af4337803c801f 0x1adc25083170d8e)) (q (w 0xc0dd800f001a 0x1132007c009000a 0xd8c3c283ff1266 0x116c41083a105a6) (w 0x2bc19186bd109a 0xc74002800f002a 0x2400685030012 0x28c1b1813e801b))))) (q (q (q (q (w 0x2134165845b0742 0x1af433784b90d76 0x5405786c50646 0x3401f86c3063a) (w 0x24002800f0d8a 0xfc3b88310801b 0x5400681bb023e 0x14004831d001e)) (q (w 0x43c04c40058006 0x2605e89c30052 0x199a006c5a900ad 0x98c326400f824e) (w 0x1c4c38f846307f6 0x1c7c2d487131802 0xc11086f90d26 0x7401e8730803b))) (q (q (w 0x1c7c34986f90e26 0x7600180050016 0x96001800f0f89 0xa60d383fd1751) (w 0xe6c01480090e0d 0x25942e382330f5e 0x5b440c80fb0196 0xc12280250e62)) (q (w 0x2637c86930e3e 0x15ac012c02f0ac1 0x1ca43e2800f0e62 0x2cbc396800900b2) (w 0x91400e800b0d26 0x260dd8003000a 0xcc412e825501ed 0x140dd84a11366)))) (q (q (q (w 0x98c324401d8012 0x36600800c8053 0x88438b870f0052 0x192a014c09116fa) (w 0x6aa006c711001a 0x3424f80f302e2 0x365be82210196 0xa2c3228171038d)) (q (w 0x3406584a90e36 0x20644e18579048a 0xa4131809116fa 0x5a006c1bb0a8a) (w 0x8844b285b7036e 0xb445da82ae802f 0x84451689cd1612 0xe2014c49f0116))) (q (q (w 0xa40b6816b0196 0x174014c49f0442 0x1bc433c86ef0dee 0x15e42a2800d0dea) (w 0x49c331400d8376 0x49c332402f8c52 0x164c14040318c56 0x8bc2b18033841a)) (q (w 0x5c401a81a904b2 0x2df40178031093e 0x206407d80cb0446 0x6ec04885791386) (w 0x196a017c0030a8a 0xbc111861f024e 0x14001801d001a 0x16dc047400d8012)))))) (q (q (q (q (w 0x8844b6896501ea 0x6c397401d96fa 0x84c28485628037 0x8c01082331572) (w 0x8e4b280170b8e 0x15ac015870b0e22 0x12e42a282450036 0x270c40c80cb01f6)) (q (w 0xc0dd809116fa 0xbe0aa87088037 0x1c4437e810f002d 0x6c017802b0e16) (w 0x270c40c80cb16fa 0x342a282450376 0x24400280090972 0x7ac109401b8006))) (q (q (w 0x16f400080210057 0x60658965003a 0x18bc384805b0cd1 0x2017c00d02aa) (w 0x8a018cb7d0e36 0x9c011c09116fa 0x88c017856b0062 0x9144e188190196)) (q (w 0x6ec00180910972 0x1eba00dc0050036 0x5b403980d301a2 0x141c474402782d2) (w 0x842b1845b0426 0x59c06580170466 0x1592010c9650b8e 0x5aa017c0cd019e)))) (q (q (q (w 0xbc4b68021075e 0x6ec37b8021804e 0x1bc425c82450006 0x3437d856b0cf2) (w 0x196a018c0050036 0x187c1c882d902ea 0x6c01886ef0446 0x200dc0090006)) (q (w 0xaa000cb7d0e2e 0x2df44b281ab0b7a 0x12f415584788057 0xac25584a90516) (w 0x2df4065800103a6 0x91404889c31032 0xaa000c5030006 0x9c017816b028e))) (w 0x9c01780730057 0x1bc433c86fb177e 0xc28180010dea 0x3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117021915640873143),(1,46),(2,182),(3,9150620989089882620001),(4,1966286),(5,113),(6,2040014),(7,1121528263711268976),(8,74961887327287846869483654),(9,16644964583),(10,127008090284239),(11,2170470397583880903352000700334086),(12,136903090692231),(13,1892558),(14,252569993152167985796522033158),(15,8892272009652732035087),(16,2454458796473495590417053849608226),(17,2353024464023298945358555957616658),(18,287234431680353576744638496782),(19,544990533647613974),(20,2434166483349566530433009121091618),(21,299616552267004520138434428942),(22,117661637206151),(23,7784816659),(25,526979987187032103),(28,163354147484464324750223252457130209501202),(34,8892366589104003539078),(39,14429675617),(44,1080992568865325155),(49,1035928528602734689),(57,450385803542151183),(77,118211393020039),(81,3763572688034594045974),(94,16106512419),(97,12282405043),(122,1823976541990764550),(130,1085491220019650705),(150,74962293200719308578742414),(155,10402627671),(165,252569994738768148159258550282),(172,1121523315238363278),(184,58830448975883),(185,1085496166949896337),(189,11946770586),(202,114363102445710),(207,114363102478478),(210,1085491220020101280),(221,235),(228,8120975447),(254,130307229155533),(255,1035946124077326383),(260,14563614824),(291,9150666050926625734753),(314,100617327558790),(316,1117021365884354659),(320,59380809392170),(323,1085496167017078982),(325,827442),(344,252569994738768148159258640394),(365,126458401448087),(380,8486326530504804843567),(397,136354475212893),(451,123709890822301),(462,247614305056154502556540813318),(530,1085491219147202705),(531,123709488226505),(572,1992478062234533183494),(592,1917155),(603,8634112113790838980650),(630,132506655137993),(634,1753189),(726,216060746072098),(748,1080944184179867760),(838,74962293200719307437867208),(926,66496860624034254516519052),(956,824241204979908742),(965,1053968771675086944),(994,16107307055),(1036,5301985306),(1040,794712),(1056,6577381426),(1117,12013437026),(1170,1044962122311327951),(1206,222108060082210),(1228,131956428505135),(1241,1121528813870399654),(1249,5301985302),(1254,58830852251686),(1265,7181320203),(1302,58830784872486),(1412,108807751488354105707266086),(1470,3154403342),(1503,136353267228750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2494784 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1cbc39582790071 0x32c0488b7d0e46 0x1c9a018c9c31032 0x206406587170046) (w 0x127c01240239386 0x962b58b7d0056 0x27340b881b108f1 0x12ac254871b0516)) (q (w 0xc42b58023004a 0x270c40c8b7d0196 0xbc03940238122 0x2efc012802b804e) (w 0x1bd437886790df6 0x3400d80010046 0x151400282450006 0xcc58440018012))) (q (q (w 0x8842bc85ad0bfa 0x360a587128013 0x1c1a00dc2250e3d 0xff400b8015021e) (w 0x6c11284b91042 0x1c4c0b6816b0196 0x8943e2872d001e 0x8e00180bd048a)) (q (w 0x18b4383800f0019 0x1ec04281590016 0x2f400d82230046 0x3625c83230006) (w 0x50c0f2825102f5 0x26cc0d4816b0426 0x7c2ac400f8942 0x34275800f0102)))) (q (q (q (w 0x1400081bb0006 0xbe400488ba801b 0x3ec396872900b2 0x6c05e816d044a) (w 0xa94297839c801f 0xa42b08a2d0502 0x1640048211041e 0x22c005872d0e52)) (q (w 0x2f400d800f010a 0x642bc83230006 0x1924014864a8013 0x25b407a810f0202) (w 0x9d4145804904c6 0x3ec06582f9045e 0xc0b6816b16fa 0x12da007c5450af2))) (q (q (w 0x83c2ab84c10a52 0x135c14f82ed0422 0x7c2ac8195033e 0x24007807b0102) (w 0x641918003001a 0x260dd80050002 0x36384856b0055 0xb2007c0090025)) (q (w 0x1a406040138136 0x25c333838102ea 0x2664005862d0bb2 0x91c00181ff0446) (w 0x1c1c02c81c88033 0x6ec00c800b0e62 0x140008009001e 0x2e00280010026))))) (q (q (q (q (w 0x43c039801d02d5 0x52007c0270216 0x5cc31740138412 0x249426b80130446) (w 0x6ec2508003057a 0x43c0b380168027 0x1c5405182b10216 0x561d089e30d2e)) (q (w 0x5427683870209 0x1c24111862f0cd2 0x13d425c80030e5e 0x1c1401086fc802b) (w 0x19f200cc56b001e 0x6e0c281871082 0x6600d84f50031 0x109400b81010c81))) (q (q (w 0x1c140068621005e 0x642b5800f004e 0x13d400a801b0446 0xc8c12280030026) (w 0x2400281bb0972 0x1a006c0010016 0x158a007c715009e 0x9c045802f08f2)) (q (w 0x1c3c38580250ad6 0x3c03186810f16 0x7fc12280110092 0x25c07c873c801f) (w 0x50c17c87790186 0x5ac0d282db0856 0xa5c18f832103fa 0x1a34143855700f6)))) (q (q (w 0x3c1bf812d084e 0x2c00181ff0136 0x140008009001a 0x4dc00340038376) (w 0x1e38487150636 0x18c3c581c90df9 0xa1a003c02d000e 0xb4003837f008a)) (w 0x2c00681bb0006 0x48001000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h16 h31 h32 h45 h55 h57 h59 h61 h62 h79 h92 h95 h96 h97 h109 h119 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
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
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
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
  have u30 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64) u160 160)
  have u22 := (R u30 (R u24 (R u18 Z1087 18) 24) 30)
  have u88 := (R u24 Z1182 24)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s2494784 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1074,Z2226,Z3800⟩,⟨(R u15 Z308 15),(R Z1499 u95 95),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3999⟩,⟨(R u15 Z517 15),(R (R Z1900 u97 97) u109 109),Z2699,Z4117⟩,⟨(R u18 (R u1 Z833 1) 18),Z2046,(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 (R u24 Z1187 24) 32),Z2250,Z3907⟩,⟨Z345,Z1751,Z2511,Z4022⟩,⟨(R Z559 u79 79),(R u98 Z1950 98),(R Z2748 u119 119),Z4146⟩,⟨(R u82 Z910 82),(R u57 (R u45 Z2076 45) 57),Z3321,(R u82 Z910 82)⟩⟩,⟨⟨Z185,(R u92 (R u82 Z1328 82) 92),Z2271,Z3929⟩,⟨(R Z403 u88 88),Z1791,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4044⟩,⟨Z613,Z1999,(R Z2804 u126 126),Z613⟩,⟨Z960,(R u98 Z2151 98),Z3524,Z960⟩⟩,⟨⟨(R u65 Z233 65),(R u92 Z1429 92),(R u62 Z2341 62),(R Z3953 u14 14)⟩,⟨(R u65 Z449 65),(R u98 Z1836 98),Z2656,Z4085⟩,⟨(R Z721 u94 94),Z2021,(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185),(R Z721 u94 94)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3651,(R u92 (R u82 Z1011 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1126 u88 88) u94 94),Z2230,Z3854⟩,⟨Z316,(R u34 (R u1 Z1669 1) 34),Z2465,Z4004⟩,⟨(R u15 Z524 15),(R u34 Z1910 34),Z2719,Z4122⟩,⟨(R u82 (R u65 Z859 65) 82),Z2053,(R u92 Z3117 92),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 (R u24 Z1200 24) 32),Z2255,Z3912⟩,⟨(R Z351 u79 79),Z1764,(R u34 (R u18 Z2551 18) 34),Z4027⟩,⟨(R Z564 u79 79),Z1965,Z2753,Z4154⟩,⟨Z917,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3328,Z917⟩⟩,⟨⟨Z194,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u45 Z2285 45),Z3934⟩,⟨(R u1 Z411 1),(R Z1796 u97 97),Z2630,(R Z4051 u29 29)⟩,⟨Z650,(R Z2008 u119 119),(R u24 Z2872 24),Z650⟩,⟨Z964,(R u98 Z2160 98),Z3559,Z964⟩⟩,⟨⟨Z275,(R (R u92 Z1441 92) u96 96),(R (R Z2376 u109 109) u126 126),(R Z3959 u14 14)⟩,⟨Z486,(R u98 Z1841 98),Z2673,Z4095⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z2029,Z2965,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1044 u22 22) u29 29),Z2203,Z3690,(R (R Z1044 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u24 Z1135 24),Z2235,(R Z3896 u14 14)⟩,⟨(R u15 Z320 15),(R u98 Z1735 98),Z2476,Z4008⟩,⟨(R u15 Z531 15),(R u98 Z1932 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4136⟩,⟨(R u18 Z885 18),Z2057,(R u62 Z3194 62),(R u18 Z885 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1251 57),Z2259,(R Z3918 u14 14)⟩,⟨Z383,Z1769,(R u98 (R u82 Z2577 82) 98),Z4032⟩,⟨(R u92 Z594 92),(R (R (R Z1983 u47 47) u55 55) u167 167),(R u62 Z2767 62),Z4163⟩,⟨Z936,Z2117,Z3493,Z936⟩⟩,⟨⟨(R u1 Z211 1),(R u92 Z1369 92),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R Z3941 u14 14)⟩,⟨(R u1 Z423 1),(R u34 Z1802 34),(R Z2643 u119 119),(R Z4057 u29 29)⟩,⟨Z701,Z2013,Z2897,Z701⟩,⟨(R u24 (R u18 Z971 18) 24),Z2170,Z3632,(R u24 (R u18 Z971 18) 24)⟩⟩,⟨⟨Z288,(R (R u92 Z1446 92) u96 96),(R u127 Z2414 127),Z3984⟩,⟨Z497,(R u45 Z1860 45),Z2681,Z4106⟩,⟨Z814,Z2034,(R u62 Z2977 62),Z814⟩,⟨Z1053,(R Z2217 u123 123),Z3726,Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z1177 u88 88) u95 95) u119 119),Z2241,Z3901⟩,⟨Z332,(R u98 Z1740 98),(R Z2486 u128 128),Z4014⟩,⟨Z547,(R u98 Z1942 98),Z2736,Z4142⟩,⟨(R u82 Z903 82),Z2063,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1273,Z2266,Z3923⟩,⟨Z394,Z1779,Z2594,Z4039⟩,⟨(R u92 Z605 92),Z1989,Z2789,(R u92 Z605 92)⟩,⟨Z948,(R u34 Z2131 34),Z3503,Z948⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1393 u95 95) u123 123),(R u45 Z2331 45),(R Z3947 u14 14)⟩,⟨(R u65 Z440 65),(R u98 Z1826 98),Z2652,(R Z4061 u29 29)⟩,⟨Z715,Z2017,(R (R (R Z2910 u88 88) u119 119) u128 128),Z715⟩,⟨(R u92 (R u82 Z998 82) 92),Z2185,Z3639,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1494 u94 94) u95 95),Z2435,Z3993⟩,⟨(R Z509 u66 66),Z1875,Z2692,Z4110⟩,⟨(R (R Z824 u79 79) u96 96),Z2042,Z3071,(R (R Z824 u79 79) u96 96)⟩,⟨Z1064,(R Z2221 u123 123),Z3774,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1108 82),Z2227,Z3810⟩,⟨(R u15 Z309 15),(R u34 (R u1 Z1663 1) 34),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z4000⟩,⟨(R u15 Z518 15),(R (R Z1903 u97 97) u109 109),Z2700,Z4118⟩,⟨(R u18 (R u1 Z836 1) 18),Z2047,(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 (R u24 Z1190 24) 32),Z2252,Z3909⟩,⟨(R Z347 u79 79),Z1752,(R (R Z2538 u97 97) u121 121),Z4023⟩,⟨(R Z560 u79 79),Z1958,(R Z2749 u119 119),Z4149⟩,⟨(R u82 Z912 82),(R u45 Z2077 45),Z3323,(R u82 Z912 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u92 (R u82 Z1329 82) 92),Z2273,Z3931⟩,⟨(R Z404 u88 88),Z1792,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4045⟩,⟨Z618,Z2002,(R Z2805 u126 126),Z618⟩,⟨Z961,(R u98 Z2152 98),Z3525,Z961⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1430 92),(R u62 Z2343 62),(R Z3955 u14 14)⟩,⟨(R u65 Z450 65),(R u98 Z1837 98),Z2664,Z4088⟩,⟨(R Z722 u94 94),Z2025,(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),(R Z722 u94 94)⟩,⟨(R u82 Z1012 82),Z2197,Z3661,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,Z2231,Z3866⟩,⟨(R u15 Z317 15),(R u34 Z1714 34),Z2466,Z4005⟩,⟨(R u15 Z525 15),(R u34 Z1916 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4133⟩,⟨(R u82 (R u65 Z862 65) 82),Z2054,(R (R Z3118 u123 123) u128 128),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R u24 Z1202 24) 32),Z2256,Z3913⟩,⟨Z353,Z1765,(R u34 (R u18 Z2557 18) 34),Z4028⟩,⟨Z565,Z1971,(R u62 Z2755 62),Z4156⟩,⟨Z924,(R (R Z2112 u97 97) u109 109),Z3385,Z924⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u45 Z2294 45),Z3935⟩,⟨(R u1 Z417 1),Z1799,Z2636,(R Z4053 u29 29)⟩,⟨Z652,(R Z2009 u119 119),(R u24 Z2875 24),Z652⟩,⟨Z966,(R u98 Z2161 98),Z3560,Z966⟩⟩,⟨⟨Z276,(R (R u92 Z1442 92) u96 96),(R (R Z2378 u109 109) u126 126),Z3981⟩,⟨Z489,Z1850,Z2678,Z4099⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z2031,(R u62 (R u57 Z2966 57) 62),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1048 u22 22) u29 29),Z2205,Z3691,(R (R Z1048 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2236,Z3898⟩,⟨Z323,(R u98 Z1736 98),(R Z2482 u128 128),Z4009⟩,⟨Z541,(R u98 Z1936 98),Z2733,Z4137⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),Z2058,(R u62 (R u30 Z3195 30) 62),(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1256 u26 26) u29 29),Z2261,Z3920⟩,⟨Z384,Z1770,(R u98 (R u82 Z2583 82) 98),(R Z4034 u29 29)⟩,⟨(R u92 Z597 92),(R (R (R Z1984 u47 47) u55 55) u167 167),(R Z2776 u22 22),(R u92 Z597 92)⟩,⟨Z937,(R u34 Z2119 34),Z3495,Z937⟩⟩,⟨⟨(R u1 Z212 1),(R u92 Z1370 92),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R Z3943 u14 14)⟩,⟨(R u1 Z424 1),(R u34 Z1810 34),(R (R Z2645 u119 119) u123 123),(R Z4058 u29 29)⟩,⟨Z702,Z2014,(R (R Z2906 u119 119) u128 128),Z702⟩,⟨(R u18 Z974 18),Z2172,Z3633,(R u18 Z974 18)⟩⟩,⟨⟨Z289,Z1490,(R u127 Z2416 127),(R Z3985 u29 29)⟩,⟨Z498,(R u45 Z1866 45),Z2682,Z4107⟩,⟨Z816,Z2039,Z3007,Z816⟩,⟨Z1057,Z2218,Z3732,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2242,(R Z3902 u29 29)⟩,⟨Z333,(R u98 Z1742 98),(R Z2487 u128 128),Z4017⟩,⟨Z548,(R u98 Z1943 98),Z2745,Z4143⟩,⟨(R u82 Z906 82),Z2064,Z3317,(R u82 Z906 82)⟩⟩,⟨⟨Z139,(R Z1285 u121 121),Z2267,(R Z3924 u29 29)⟩,⟨(R Z400 u88 88),Z1780,Z2604,Z4041⟩,⟨Z606,Z1991,Z2795,Z606⟩,⟨Z949,(R u34 Z2134 34),Z3505,Z949⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1423 92),(R u62 (R u45 Z2332 45) 62),(R Z3949 u14 14)⟩,⟨(R u65 Z443 65),(R u98 Z1827 98),Z2653,(R Z4063 u29 29)⟩,⟨(R Z718 u94 94),Z2018,(R (R Z2911 u88 88) u128 128),(R Z718 u94 94)⟩,⟨(R u82 Z999 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3641,(R u82 Z999 82)⟩⟩,⟨⟨Z300,(R (R Z1495 u94 94) u95 95),Z2446,Z3994⟩,⟨Z512,Z1881,Z2695,Z4112⟩,⟨(R (R Z826 u79 79) u96 96),Z2043,Z3085,(R (R Z826 u79 79) u96 96)⟩,⟨Z1065,(R Z2222 u123 123),Z3793,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u82 Z1109 82),Z2228,Z3816⟩,⟨(R u15 Z314 15),(R u34 (R u1 Z1666 1) 34),Z2462,Z4001⟩,⟨(R u15 Z519 15),Z1905,Z2706,Z4119⟩,⟨(R u18 (R u1 Z838 1) 18),Z2051,(R u92 Z3112 92),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 (R u24 Z1191 24) 32),Z2253,Z3910⟩,⟨(R Z348 u79 79),Z1754,(R (R Z2539 u97 97) u121 121),Z4025⟩,⟨(R Z561 u79 79),Z1959,(R Z2750 u119 119),Z4150⟩,⟨(R u82 Z914 82),(R u57 (R u45 Z2083 45) 57),Z3325,(R u82 Z914 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1341,Z2275,Z3932⟩,⟨(R Z405 u88 88),(R Z1794 u97 97),Z2623,Z4046⟩,⟨(R u45 (R u15 Z631 15) 45),(R Z2005 u119 119),Z2859,(R u45 (R u15 Z631 15) 45)⟩,⟨Z962,(R u98 Z2154 98),Z3546,Z962⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1436 92),Z2368,(R Z3956 u14 14)⟩,⟨(R u65 Z452 65),(R u98 Z1838 98),Z2665,Z4091⟩,⟨(R Z723 u94 94),Z2026,(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185),(R Z723 u94 94)⟩,⟨Z1023,Z2198,Z3670,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u24 Z1130 24),Z2232,Z3868⟩,⟨(R u15 Z318 15),(R u34 Z1723 34),Z2470,Z4006⟩,⟨(R u15 Z529 15),(R u34 Z1917 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4134⟩,⟨(R u82 (R u65 Z864 65) 82),Z2055,(R u127 Z3165 127),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z118 65),(R u24 (R Z1205 u22 22) 24),Z2257,Z3914⟩,⟨(R u24 Z363 24),Z1766,(R u34 (R u18 Z2560 18) 34),Z4029⟩,⟨(R (R (R Z588 u16 16) u28 28) u140 140),(R (R (R Z1979 u47 47) u55 55) u167 167),Z2756,Z4158⟩,⟨Z926,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3488,Z926⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3936⟩,⟨(R u1 Z420 1),(R u34 Z1800 34),(R (R Z2641 u119 119) u123 123),(R Z4054 u29 29)⟩,⟨(R (R Z666 u79 79) u109 109),(R Z2010 u119 119),(R u24 Z2878 24),(R (R Z666 u79 79) u109 109)⟩,⟨Z967,(R u98 Z2163 98),Z3561,Z967⟩⟩,⟨⟨Z283,(R (R u92 Z1443 92) u96 96),(R (R Z2379 u109 109) u126 126),Z3982⟩,⟨Z491,Z1852,Z2679,Z4103⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z2032,(R u57 Z2968 57),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1051,Z2211,Z3692,Z1051⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1167,Z2239,Z3899⟩,⟨Z329,(R u98 Z1737 98),(R Z2484 u128 128),Z4010⟩,⟨Z542,(R u98 Z1937 98),Z2734,Z4139⟩,⟨(R u82 Z901 82),Z2059,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1262,Z2262,Z3921⟩,⟨Z386,Z1777,(R u98 (R u82 Z2586 82) 98),Z4036⟩,⟨(R u92 Z599 92),Z1986,Z2782,(R u92 Z599 92)⟩,⟨Z938,(R u34 Z2122 34),Z3496,Z938⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1375 92),Z2329,(R Z3944 u14 14)⟩,⟨(R u1 Z426 1),(R u34 Z1811 34),(R (R Z2646 u119 119) u123 123),(R Z4059 u29 29)⟩,⟨Z704,Z2015,(R (R (R Z2907 u88 88) u119 119) u128 128),Z704⟩,⟨(R u24 (R u18 Z982 18) 24),Z2174,Z3635,(R u24 (R u18 Z982 18) 24)⟩⟩,⟨⟨Z293,Z1491,(R u127 Z2425 127),(R Z3986 u29 29)⟩,⟨Z504,(R u45 Z1867 45),Z2690,Z4108⟩,⟨Z818,Z2040,(R (R Z3013 u121 121) u126 126),Z818⟩,⟨Z1058,(R Z2219 u123 123),Z3756,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2243,Z3904⟩,⟨Z336,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2488,(R Z4018 u29 29)⟩,⟨Z554,(R u98 Z1944 98),Z2746,Z4144⟩,⟨(R u82 Z907 82),(R u45 Z2065 45),Z3318,(R u82 Z907 82)⟩⟩,⟨⟨Z172,(R Z1286 u121 121),Z2268,Z3926⟩,⟨Z401,Z1789,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4042⟩,⟨(R u92 Z607 92),Z1993,(R Z2800 u126 126),(R u92 Z607 92)⟩,⟨Z950,(R u98 Z2145 98),Z3517,Z950⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1424 92),(R u62 (R u45 Z2335 45) 62),(R Z3950 u14 14)⟩,⟨(R u65 Z446 65),(R u98 Z1828 98),Z2654,Z4079⟩,⟨Z719,Z2019,(R u57 Z2920 57),Z719⟩,⟨(R u82 Z1000 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3642,(R u82 Z1000 82)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1496 u94 94) u95 95),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3995⟩,⟨(R u15 Z513 15),Z1894,Z2696,Z4115⟩,⟨(R (R Z827 u79 79) u96 96),Z2044,(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R Z827 u79 79) u96 96)⟩,⟨Z1069,Z2223,Z3794,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),Z2229,Z3823⟩,⟨(R u15 Z315 15),(R u34 (R u1 Z1668 1) 34),Z2463,Z4002⟩,⟨Z522,(R u34 Z1906 34),Z2707,Z4120⟩,⟨(R u18 (R u1 Z840 1) 18),Z2052,(R u92 Z3113 92),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z115 65),(R u32 (R u24 Z1199 24) 32),Z2254,Z3911⟩,⟨(R Z350 u79 79),Z1763,Z2541,Z4026⟩,⟨(R Z563 u79 79),Z1962,(R Z2752 u119 119),Z4153⟩,⟨(R u82 (R Z916 u66 66) 82),Z2094,Z3327,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1355,(R u45 Z2283 45),Z3933⟩,⟨Z406,(R Z1795 u97 97),Z2624,Z4048⟩,⟨(R u45 (R u15 Z633 15) 45),(R Z2007 u119 119),Z2871,(R u45 (R u15 Z633 15) 45)⟩,⟨Z963,(R u98 Z2157 98),Z3553,Z963⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1440 92),Z2370,(R Z3957 u14 14)⟩,⟨Z455,(R u98 Z1839 98),Z2670,Z4093⟩,⟨(R u15 Z735 15),Z2028,(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185),(R u15 Z735 15)⟩,⟨Z1039,Z2200,Z3689,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u24 Z1132 24),Z2233,Z3895⟩,⟨Z319,(R u34 (R Z1729 u2 2) 34),Z2474,Z4007⟩,⟨(R u15 Z530 15),(R u34 Z1922 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4135⟩,⟨(R u82 (R u65 Z866 65) 82),Z2056,(R (R (R Z3175 u109 109) u121 121) u126 126),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1235,Z2258,Z3916⟩,⟨Z380,Z1768,(R u34 (R u18 Z2561 18) 34),Z4030⟩,⟨(R (R (R Z590 u16 16) u28 28) u140 140),(R (R (R Z1982 u47 47) u55 55) u167 167),(R u62 Z2761 62),Z4160⟩,⟨Z935,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3489,Z935⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3938⟩,⟨(R u1 Z421 1),(R u34 Z1801 34),(R (R Z2642 u119 119) u123 123),(R Z4056 u29 29)⟩,⟨(R (R Z670 u79 79) u109 109),Z2011,(R (R (R Z2880 u55 55) u64 64) u184 184),(R (R Z670 u79 79) u109 109)⟩,⟨Z970,Z2166,Z3613,Z970⟩⟩,⟨⟨Z287,(R (R u92 Z1445 92) u96 96),(R (R Z2380 u109 109) u126 126),Z3983⟩,⟨Z492,(R u45 Z1854 45),Z2680,Z4105⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2033,(R u62 (R u57 Z2971 57) 62),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1052,Z2214,Z3696,Z1052⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1176 u88 88) u95 95),Z2240,Z3900⟩,⟨Z330,(R u98 Z1739 98),(R Z2485 u128 128),Z4013⟩,⟨Z546,(R u98 Z1938 98),Z2735,Z4141⟩,⟨(R u82 Z902 82),Z2060,(R u127 Z3255 127),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1267,Z2265,Z3922⟩,⟨Z392,Z1778,(R u98 (R u82 Z2587 82) 98),Z4038⟩,⟨(R u92 Z603 92),Z1988,Z2783,(R u92 Z603 92)⟩,⟨Z941,(R u34 Z2128 34),Z3498,Z941⟩⟩,⟨⟨(R u65 Z225 65),Z1381,(R u45 Z2330 45),(R (R Z3945 u14 14) u29 29)⟩,⟨(R u65 Z437 65),(R u34 Z1813 34),Z2647,(R Z4060 u29 29)⟩,⟨Z706,Z2016,(R (R (R Z2909 u88 88) u119 119) u128 128),Z706⟩,⟨(R u24 (R u18 Z983 18) 24),Z2179,Z3637,(R u24 (R u18 Z983 18) 24)⟩⟩,⟨⟨(R Z296 u66 66),Z1493,(R (R Z2430 u79 79) u109 109),Z3989⟩,⟨(R Z506 u66 66),(R u45 Z1872 45),Z2691,Z4109⟩,⟨Z821,Z2041,(R (R Z3016 u121 121) u126 126),Z821⟩,⟨Z1063,(R Z2220 u123 123),Z3773,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1181 u95 95) u119 119),Z2247,Z3906⟩,⟨Z342,Z1746,(R u57 Z2499 57),Z4020⟩,⟨Z558,(R u98 Z1948 98),(R Z2747 u119 119),Z4145⟩,⟨(R u82 Z909 82),(R u57 (R u45 Z2070 45) 57),Z3319,(R u82 Z909 82)⟩⟩,⟨⟨Z184,(R u92 (R u82 Z1316 82) 92),Z2269,Z3928⟩,⟨(R Z402 u88 88),Z1790,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4043⟩,⟨(R u92 Z608 92),Z1995,(R Z2801 u126 126),(R u92 Z608 92)⟩,⟨Z952,(R u98 Z2148 98),Z3521,Z952⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1428 92),(R u62 (R u45 Z2337 45) 62),(R Z3952 u14 14)⟩,⟨(R u65 Z447 65),(R u98 Z1829 98),Z2655,Z4081⟩,⟨(R Z720 u94 94),Z2020,(R u57 Z2932 57),(R Z720 u94 94)⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3644,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1497 u94 94) u95 95),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3996⟩,⟨Z516,(R (R Z1899 u97 97) u109 109),Z2697,Z4116⟩,⟨(R (R Z828 u79 79) u96 96),Z2045,(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),(R (R Z828 u79 79) u96 96)⟩,⟨Z1072,Z2224,Z3799,Z1072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
