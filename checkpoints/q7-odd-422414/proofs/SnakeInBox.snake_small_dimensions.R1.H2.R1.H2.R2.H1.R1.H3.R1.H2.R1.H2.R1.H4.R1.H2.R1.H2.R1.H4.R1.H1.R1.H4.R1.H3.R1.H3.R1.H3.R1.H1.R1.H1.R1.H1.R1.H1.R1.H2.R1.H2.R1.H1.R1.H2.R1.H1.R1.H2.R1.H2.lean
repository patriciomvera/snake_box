import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2404182 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32438747504683) (lf 114912858300559) (lf 16846266589)) (node (lf 3154255887) (lf 3288670225) (lf 5973385241) (lf 3228009)) (node (lf 188435) (lf 66524279136281) (lf 827491) (lf 12483584058)) (node (lf 123705863905425) (lf 6912794631) (lf 1126029114627145898) (lf 136354475212896))) (node (node (lf 10134560903) (lf 129204361715851) (lf 53331750412305) (lf 3227907)) (node (lf 113811198697611) (lf 1466419) (lf 1117015867454554312) (lf 9663963152)) (node (lf 119307280507017) (lf 32438948806682) (lf 128108608413863) (lf 100067235512366)) (node (lf 1384611) (lf 13490512009) (lf 1974385) (lf 1384611))) (node (node (lf 110512261177481) (lf 15906218155) (lf 114912858284177) (lf 3162411)) (node (lf 7674638256168252850316) (lf 4094074931) (lf 15101305037) (lf 10939990040)) (node (lf 221195) (lf 4094009373) (lf 108807751488355205353373736) (lf 15369420854)) (node (lf 56628003266567) (lf 129206509478091) (lf 950370) (lf 56628003266567))) (node (node (lf 11476787339) (lf 97318524510351) (lf 7852499029) (lf 3293509)) (node (lf 86321931657363) (lf 30239992635415) (lf 123710025212065) (lf 100066027552796)) (node (lf 121508719730843) (lf 811075) (lf 59930565173323) (lf 1876035)) (node (lf 1384489) (lf 13758980237) (lf 66528305946681) (lf 1384489)))) (node (node (node (lf 1204363) (lf 58827026554891) (lf 999913480378728646) (lf 16443482301)) (node (lf 5301723147) (lf 97318524526737) (lf 8120901705) (lf 3244397)) (node (lf 450583) (lf 8120639529) (lf 1876195) (lf 15033172003)) (node (lf 123156108083344) (lf 127007486173319) (lf 13429720636300764741676) (lf 15705350250))) (node (node (lf 11208351879) (lf 8633859947400709554314) (lf 62128917192777) (lf 3350935)) (node (lf 927837190414786698) (lf 32439284424723) (lf 753738) (lf 102264245534736)) (node (lf 7969714099905612644488) (lf 138001260109995) (lf 127558852591782) (lf 123156980039726)) (node (lf 1482921) (lf 15638143177) (lf 62129655578704) (lf 1482921))) (node (node (lf 1138699) (lf 15906349229) (lf 132506252353741) (lf 3277107)) (node (lf 1812111379) (lf 4094074901) (lf 14832738461) (lf 10201096216)) (node (lf 102814874558611) (lf 103916399599773) (lf 136904835915977) (lf 136351656640566)) (node (lf 100617059377319) (lf 113263389532298) (lf 2007157) (lf 100617059377319))) (node (node (lf 13624500363) (lf 96768768688270) (lf 16443482325) (lf 3342663)) (node (lf 117110136316053) (lf 30239925518358) (lf 123709890896033) (lf 123155772080156)) (node (lf 8117414157133615939732) (lf 1876169) (lf 59380809154602) (lf 123159127523406)) (node (lf 3825606697) (lf 14832738445) (lf 66528238829624) (lf 3825606697)))) (node (node (node (lf 1105927) (lf 90068884532266470469812234) (lf 999913480378695822) (lf 137454792966332)) (node (lf 43433863536647) (lf 132503030849681) (lf 66526963769369) (lf 3277173)) (node (lf 83573018345606) (lf 33539064487979) (lf 1892455) (lf 15435874339)) (node (lf 352291) (lf 5436416071) (lf 132507057873069) (lf 16644874360))) (node (node (lf 13356032135) (lf 4094009387) (lf 101553901350691461298487368) (lf 3195173)) (node (lf 44533509398543) (lf 92484965266054652776169490) (lf 1810525) (lf 9664503824)) (node (lf 972865490711117960) (lf 1126003273486385306) (lf 62129454243913) (lf 128654538260526)) (node (lf 1876149) (lf 1663051) (lf 132507057856721) (lf 1876149))) (node (node (lf 2885902347) (lf 26941189349415) (lf 123709085524113) (lf 3178813)) (node (lf 10134659219) (lf 16443154611) (lf 1843297) (lf 15369175064)) (node (lf 102265051635850) (lf 12684992669) (lf 136905372803241) (lf 12483076154)) (node (lf 127004935774343) (lf 6241755211) (lf 16712114389) (lf 127004935774343))) (node (node (lf 95118293082253) (lf 3288719405) (lf 5973270551) (lf 3211601)) (node (lf 954862087519248530) (lf 12282380438) (lf 1013431976446263456) (lf 128653330300956)) (node (lf 1812127759) (lf 125358554317000) (lf 130307900137643) (lf 128656685744206)) (node (lf 11879653543) (lf 44535523139655) (lf 16712106216) (lf 11879653543)))) (node (node (node (lf 4764852231) (lf 102815948431499) (lf 62127843434573) (lf 2048222)) (node (lf 113809185431691) (lf 1080961229026328744) (lf 136904298930377) (lf 3187075)) (node (lf 396347555212083220) (lf 270248416591036442) (lf 57181517660198) (lf 16107044899)) (node (lf 1400995) (lf 7047159881) (lf 16175177901) (lf 131957099724906))) (node (node (lf 92919001325703) (lf 7315365933) (lf 132505178595533) (lf 3326245)) (node (lf 114910844690577) (lf 819754100241744018) (lf 6241820701) (lf 131951059927056)) (node (lf 3959660571) (lf 4094124085) (lf 66528037642313) (lf 12214362166)) (node (lf 56628003282983) (lf 5302214667) (lf 132506990739632) (lf 56628003282983))) (node (node (lf 10403029131) (lf 26391433527334) (lf 1728658) (lf 3178821)) (node (lf 12013723795) (lf 1499191) (lf 6510313552) (lf 136349643374616)) (node (lf 121506840682651) (lf 491568) (lf 8855486620552901755048) (lf 131953878499386)) (node (lf 127005875298439) (lf 7315628109) (lf 1117027413064843444) (lf 127005875298439))) (node (node (lf 918828892453707914) (lf 3288719377) (lf 573462) (lf 3162467)) (node (lf 3691192343) (lf 3825655861) (lf 106993846205060452603936802) (lf 11678277678)) (node (lf 1745010702) (lf 6912811079) (lf 1126029664987136202) (lf 15369764960)) (node (lf 15637815465) (lf 43985767317518) (lf 2056379) (lf 15637815465))))) (node (node (node (node (lf 1138823) (lf 58827026571307) (lf 122609573945543) (lf 16846266557)) (node (lf 5301739535) (lf 7583703081) (lf 6510288969) (lf 3309929)) (node (lf 3691175955) (lf 3825639449) (lf 860261) (lf 1335363)) (node (lf 88521156264080) (lf 98531217785703672605851654) (lf 1941613) (lf 15435874405))) (node (node (lf 11208302727) (lf 129205167022219) (lf 62127843434513) (lf 3260675)) (node (lf 113811198697607) (lf 32439284441139) (lf 1008925627771322520) (lf 10939924496)) (node (lf 119307817394325) (lf 103916399648939) (lf 127558852821190) (lf 102266258800686)) (node (lf 1417379) (lf 14564335817) (lf 62129722695761) (lf 1417379))) (node (node (lf 110512261243017) (lf 12685025453) (lf 132506252353743) (lf 3244331)) (node (lf 7674638256168252850312) (lf 7852171315) (lf 123709890863261) (lf 95667712540696)) (node (lf 483355) (lf 11658617006051033448476) (lf 136905372803303) (lf 126456051843126)) (node (lf 88858040197222780681601030) (lf 113813212455051) (lf 7785431090) (lf 88858040197222780681601030))) (node (node (lf 13624270987) (lf 97318524477583) (lf 14832836821) (lf 3342661)) (node (lf 99516071190675) (lf 30790016974886) (lf 123710025179345) (lf 102265050841116)) (node (lf 121508719763613) (lf 11953940565911115726914) (lf 59930564976683) (lf 15435874371)) (node (lf 3288670247) (lf 14832771277) (lf 66527500640313) (lf 3288670247)))) (node (node (node (lf 1335435) (lf 58827831861259) (lf 8191291231262545068174) (lf 137455329968348)) (node (lf 43433863536651) (lf 132503030849709) (lf 8120901657) (lf 3309933)) (node (lf 3691175943) (lf 8120639513) (lf 1908965) (lf 15033720928)) (node (lf 1008894837687255184) (lf 113263121064070) (lf 13429734148748914294828) (lf 16107044965))) (node (node (lf 13355835527) (lf 8633913990596238000266) (lf 53331750363153) (lf 3162383)) (node (lf 927837190414786694) (lf 3959873587) (lf 753690) (lf 9664225296)) (node (lf 972865490711134356) (lf 846779546229620890) (lf 127008761233574) (lf 11677769774)) (node (lf 1876137) (lf 14564270217) (lf 62129655578672) (lf 1876137))) (node (node (lf 1812062219) (lf 15906218125) (lf 123709085556881) (lf 3326259)) (node (lf 1812127763) (lf 7852236853) (lf 1008927826794610844) (lf 113259898847256)) (node (lf 102814874558603) (lf 12685107373) (lf 136904835915945) (lf 12482797626)) (node (lf 127005338443943) (lf 128656552321162) (lf 8121131093) (lf 127005338443943))) (node (node (lf 7453250302387237781643) (lf 96768768655502) (lf 14832803989) (lf 3162443)) (node (lf 117110136348821) (lf 100617327796375) (lf 1013431976714764496) (lf 10469810204)) (node (lf 8117414157133615939724) (lf 1745101) (lf 58830449360938) (lf 13825253454)) (node (lf 3288670217) (lf 15906480269) (lf 66527433523256) (lf 3288670217)))) (node (node (node (lf 1006706695) (lf 102816082665643) (lf 999912930287337614) (lf 1126034063100707004)) (node (lf 5301985295) (lf 132503030833297) (lf 136904298930389) (lf 3309941)) (node (lf 100065692762246) (lf 33539064487963) (lf 57731273482279) (lf 15436374118)) (node (lf 417827) (lf 5973286983) (lf 15906726093) (lf 128658296356966))) (node (node (lf 7305658333200028598407) (lf 7315234859) (lf 101553310987325458780586000) (lf 3227941)) (node (lf 114908697059465) (lf 102816619602099) (lf 6510321749) (lf 15369109520)) (node (lf 1269787) (lf 9224218816401005428890) (lf 62129454243881) (lf 131953073193006)) (node (lf 1026919682631073954) (lf 5302231115) (lf 132507057660081) (lf 1026919682631073954))) (node (node (lf 5033385995) (lf 26941189349391) (lf 132505178546321) (lf 3277117)) (node (lf 10403094675) (lf 12685058197) (lf 53332555800657) (lf 126454038577176)) (node (lf 102264984453258) (lf 4094107697) (lf 132506789159081) (lf 15369453626)) (node (lf 100617059360903) (lf 7315497035) (lf 16712114357) (lf 100617059360903))) (node (node (lf 112710479126669) (lf 62125695688749) (lf 720966) (lf 3244369)) (node (lf 1237015) (lf 100617260679318) (lf 1013430876934635680) (lf 131951865233436)) (node (lf 213014) (lf 1630279) (lf 138004481728683) (lf 131955220676686)) (node (lf 11342766217) (lf 44535523139599) (lf 16712106200) (lf 11342766217)))) (node (node (node (lf 2617434119) (lf 129205167038635) (lf 53331750412361) (lf 3162371)) (node (lf 96216999387271) (lf 1080961229026328720) (lf 123709622395033) (lf 3219847)) (node (lf 396347555212083208) (lf 32989308665898) (lf 57181517430822) (lf 16107462768)) (node (lf 1466531) (lf 14027399367) (lf 132507057627309) (lf 136355146301546))) (node (node (lf 110511187370119) (lf 11879686315) (lf 114912858316945) (lf 3162407)) (node (lf 6493974569610265067656) (lf 837768498751226002) (lf 12839366271999003951132) (lf 136349106503696)) (node (lf 3959644179) (lf 4094124077) (lf 66528037642281) (lf 113261912113206)) (node (lf 56628540153895) (lf 58829174300683) (lf 132506990543024) (lf 56628540153895))) (node (node (lf 11476770955) (lf 26391433527310) (lf 1744981) (lf 3195205)) (node (lf 14161207443) (lf 31339772796967) (lf 6510280784) (lf 10469269532)) (node (lf 86322065875085) (lf 458800) (lf 9150634525732254580904) (lf 136351925076026)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 2039929) (lf 6715398561535624495238))) (node (node (lf 1171471) (lf 7583703087) (lf 1777753) (lf 3309923)) (node (lf 204823) (lf 3825655849) (lf 126459139874978) (lf 12214255651)) (node (lf 88521223381137) (lf 6912860231) (lf 1126029664987136170) (lf 126458870415456)) (node (lf 15637749897) (lf 43985767284750) (lf 16846250171) (lf 15637749897))))) (node (node (node (node (lf 1204359) (lf 58827831877675) (lf 122609573945487) (lf 16443613405)) (node (lf 43433863553039) (lf 7583703057) (lf 8120967257) (lf 3342697)) (node (lf 3691175943) (lf 8120639541) (lf 893029) (lf 13825064995)) (node (lf 123156108116120) (lf 127007486189767) (lf 62129722712141) (lf 15436914790))) (node (node (lf 13355786375) (lf 6862972516324592599178) (lf 62128917192781) (lf 3293443)) (node (lf 783705509597364358) (lf 3691421747) (lf 1117012018828214424) (lf 95667175669776)) (node (lf 119307280490633) (lf 103916399648923) (lf 127558852821158) (lf 11677491246)) (node (lf 1482915) (lf 15638077641) (lf 62129722695729) (lf 1482915))) (node (node (lf 900803498022609030) (lf 11879686285) (lf 123709085573265) (lf 3309867)) (node (lf 7674638256168252833928) (lf 4094107701) (lf 15101304989) (lf 100065759117336)) (node (lf 3959644179) (lf 103916399665309) (lf 132506789404873) (lf 128655075131446)) (node (lf 88859811084653856798556166) (lf 129206375243915) (lf 950322) (lf 88859811084653856798556166))) (node (node (lf 11476885643) (lf 792729753094504590) (lf 16443449557) (lf 3162439)) (node (lf 99516339658901) (lf 30790016974870) (lf 123710025179297) (lf 10469531676)) (node (lf 6936696433977169445004) (lf 1679561) (lf 59380809351242) (lf 16107044931)) (node (lf 3825541159) (lf 15906513101) (lf 66528238960728) (lf 3825541159)))) (node (node (node (lf 1335443) (lf 90067113590792198824411146) (lf 936862535504150670) (lf 137455329968316)) (node (lf 3154239495) (lf 97318524493969) (lf 66526963769429) (lf 3342701)) (node (lf 100615582834835) (lf 94300641405253634983526424) (lf 1941733) (lf 1876003)) (node (lf 1335331) (lf 126457260597382) (lf 16175177963) (lf 16108003440))) (node (node (lf 11208417415) (lf 1417261) (lf 62127843385361) (lf 3244303)) (node (lf 927837190347636870) (lf 3691405331) (lf 6174621722) (lf 113259361976336)) (node (lf 972861642219094152) (lf 1126003273486450858) (lf 1908841) (lf 15369355310)) (node (lf 1482925) (lf 15638012041) (lf 62129655382064) (lf 1482925))) (node (node (lf 2885804043) (lf 8707709976289488486540) (lf 132505178579089) (lf 3211577)) (node (lf 3422740499) (lf 12685058227) (lf 15101321423) (lf 123155503644696)) (node (lf 85772310036618) (lf 12685107357) (lf 128108608430249) (lf 113262180548666)) (node (lf 100616656707719) (lf 1679437) (lf 8121131061) (lf 100616656707719))) (node (node (lf 86321394720907) (lf 96218677297294) (lf 16443416725) (lf 3342667)) (node (lf 810733705035423890) (lf 100617260679318) (lf 1013431976714764448) (lf 15369207836)) (node (lf 8117414155484147122316) (lf 1876173) (lf 130307900334251) (lf 15369617486)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 136905641238745) (lf 7046832169)))) (node (node (node (lf 1543626759) (lf 96218878664843) (lf 1712209) (lf 134156258083004)) (node (lf 81605370723237347941498886) (lf 132503030800529) (lf 123709622493337) (lf 3342709)) (node (lf 1253401) (lf 33539064422427) (lf 56631493189671) (lf 15704342563)) (node (lf 811043) (lf 7047028807) (lf 15906726061) (lf 131956831289446))) (node (node (lf 84122371432583) (lf 4094042157) (lf 101553901283135817486237712) (lf 3260709)) (node (lf 97317584773263) (lf 100617462112403) (lf 6510321741) (lf 126453501706256)) (node (lf 3959660571) (lf 1126002723126591642) (lf 66527500755017) (lf 136351119769646)) (node (lf 1368103) (lf 7181279307) (lf 132506789224625) (lf 1368103))) (node (node (lf 5033517067) (lf 26941189316623) (lf 132506252353681) (lf 3309885)) (node (lf 12013707411) (lf 16443220149) (lf 53332488683600) (lf 128653061865496)) (node (lf 1286173) (lf 4026990640) (lf 136904835670185) (lf 126456320278586)) (node (lf 127005875364007) (lf 6241787981) (lf 136905641074869) (lf 127005875364007))) (node (node (lf 112711552868493) (lf 3288719401) (lf 720918) (lf 3178845)) (node (lf 1677910035) (lf 12282282134) (lf 1859683) (lf 136349911810076)) (node (lf 213006) (lf 5302198343) (lf 129207851638955) (lf 136353267253326)) (node (lf 15637749927) (lf 43435743043599) (lf 16712007896) (lf 15637749927)))) (node (node (node (lf 4764917767) (lf 102816082649227) (lf 62127843434569) (lf 3187075)) (node (lf 113809185431687) (lf 1080961229026295952) (lf 136904298930329) (lf 83572547584016)) (node (lf 119307280507029) (lf 32989308665882) (lf 56631426072614) (lf 16643981347)) (node (lf 1859747) (lf 14564270279) (lf 15906480301) (lf 136355548954736))) (node (node (lf 92919001391241) (lf 12684992683) (lf 123709085573321) (lf 3211559)) (node (lf 7674566190327676371080) (lf 1482805) (lf 15101305045) (lf 85772107743256)) (node (lf 221203) (lf 4094124061) (lf 108807456308923179341512744) (lf 123157516910646)) (node (lf 30239724199943) (lf 7181262859) (lf 132506722107568) (lf 30239724199943))) (node (node (lf 13624254603) (lf 26391433494542) (lf 6241853525) (lf 3227973)) (node (lf 12013756563) (lf 31339772796951) (lf 123710025212121) (lf 10940022812)) (node (lf 121506572230805) (lf 581699) (lf 9150666052578913616040) (lf 13825065027)) (node (lf 8486285992611741450374) (lf 14832738507) (lf 66528306077785) (lf 8486285992611741450374))) (node (node (lf 1140973579) (lf 3288702993) (lf 6510288981) (lf 3178857)) (node (lf 3691192343) (lf 3825655833) (lf 128658163130530) (lf 12215148598)) (node (lf 123705863938201) (lf 5302181895) (lf 1062978719843958954) (lf 128657893703776)) (node (lf 1044931881915957384) (lf 43435675926542) (lf 16846332141) (lf 1044931881915957384))))) (node (node (node (node (lf 1335431) (lf 58827831894059) (lf 122609439694991) (lf 16443613373)) (node (lf 3154239499) (lf 91882494582086001678942224) (lf 6510288921) (lf 3178861)) (node (lf 188423) (lf 3825541145) (lf 958565) (lf 13825761358)) (node (lf 123156108116112) (lf 113812943986823) (lf 62129722712109) (lf 15704342629))) (node (node (lf 10134610055) (lf 8633913991695816810658) (lf 62127843418129) (lf 3326211)) (node (lf 927820697673220230) (lf 3959857203) (lf 6241738779) (lf 100065222246416)) (node (lf 720660063086346376) (lf 102816351084699) (lf 1044962122311188646) (lf 113261375242286)) (node (lf 1417385) (lf 14027399305) (lf 62129454063665) (lf 1417385))) (node (node (lf 900812294115631238) (lf 15906250925) (lf 132505178595473) (lf 3211569)) (node (lf 1204243) (lf 7852204085) (lf 14832803997) (lf 102264782405656)) (node (lf 3959644171) (lf 12685107381) (lf 132506789404841) (lf 131953610063926)) (node (lf 88859811120682653817520134) (lf 129206509461643) (lf 802866) (lf 88859811120682653817520134))) (node (node (lf 13624369291) (lf 96768768688294) (lf 14564368533) (lf 3211591)) (node (lf 117108525703317) (lf 30790016876566) (lf 123710025113761) (lf 113260167282716)) (node (lf 8117288054694580748428) (lf 1745097) (lf 59380809351210) (lf 16643981379)) (node (lf 7046766631) (lf 15906611405) (lf 66528238960696) (lf 7046766631)))) (node (node (node (lf 89070240874630) (lf 90068884478223274941366282) (lf 999913480378728590) (lf 137455329837244)) (node (lf 5301723143) (lf 132503030849705) (lf 66526963769417) (lf 3285391)) (node (lf 100615582834823) (lf 1531963) (lf 2007269) (lf 1335397)) (node (lf 319523) (lf 1646665) (lf 132507057873101) (lf 16643981413))) (node (node (lf 13355901063) (lf 3288703019) (lf 62128917192721) (lf 3178789)) (node (lf 1187857) (lf 3959840787) (lf 606234) (lf 123154966773776)) (node (lf 972865490711134344) (lf 1126003273486450842) (lf 66528037642343) (lf 126455514972206)) (node (lf 1876141) (lf 8560262142083443769480) (lf 62129386946608) (lf 1876141))) (node (node (lf 5033287691) (lf 1433647) (lf 132506252353737) (lf 3309881)) (node (lf 3422773267) (lf 12148170901) (lf 15034212558) (lf 10201374744)) (node (lf 102265051635858) (lf 12685058205) (lf 136905372803273) (lf 123157785346106)) (node (lf 127005875314855) (lf 5436448843) (lf 13724918087123332661300) (lf 127005875314855))) (node (node (lf 112710479093899) (lf 1450033) (lf 9003002018649834406036) (lf 3178833)) (node (lf 954862087250813074) (lf 12282380454) (lf 1013431976714698912) (lf 126454307012636)) (node (lf 8117414157133615890572) (lf 1876181) (lf 138004616011947) (lf 126457662455886)) (node (lf 7046897705) (lf 1695823) (lf 136905574121688) (lf 7046897705)))) (node (node (node (lf 2617368583) (lf 129204361732267) (lf 53331750412365) (lf 2056415)) (node (lf 96216999387275) (lf 797232803100295312) (lf 136903762026649) (lf 3252619)) (node (lf 48932092846103) (lf 32439015923739) (lf 57181517660230) (lf 15704809578)) (node (lf 1368227) (lf 7047094345) (lf 16175177933) (lf 136354877866086))) (node (node (lf 110510650499207) (lf 7315267629) (lf 123709085573325) (lf 3309861)) (node (lf 114910844559497) (lf 102816619585683) (lf 6510321693) (lf 128652524994576)) (node (lf 237595) (lf 1548349) (lf 66527500754985) (lf 102266795671606)) (node (lf 30239724216359) (lf 7181295691) (lf 132506990739664) (lf 30239724216359))) (node (node (lf 9597722763) (lf 216198623455920142) (lf 8855378520966094717072) (lf 3350935)) (node (lf 10403111059) (lf 1098981675319574676) (lf 6510313560) (lf 131951596797976)) (node (lf 88521223397517) (lf 491576) (lf 9150666052579048063176) (lf 128655343566906)) (node (lf 127005338427527) (lf 7315529805) (lf 16443416757) (lf 127005338427527))) (node (node (lf 918828891648401546) (lf 62125695688745) (lf 5906153494) (lf 3318163)) (node (lf 1677910023) (lf 100617260679318) (lf 7181492323) (lf 11677319203)) (node (lf 180238) (lf 56630151028807) (lf 138004481532075) (lf 15033213024)) (node (lf 11879653513) (lf 43985767317574) (lf 2056427) (lf 11879653513)))) (node (node (node (lf 4765048839) (lf 129205167055019) (lf 62128917192783) (lf 3195139)) (node (lf 113811198713999) (lf 1080961228892078224) (lf 136903761928345) (lf 85771570872336)) (node (lf 119307817394327) (lf 32989308600346) (lf 128108608643239) (lf 16644333688)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 8855504637150434525356) (lf 10773348927599370633250))) (node (node (lf 110511187435657) (lf 11611234445) (lf 132505178595529) (lf 3309863)) (node (lf 7674638247921714299016) (lf 3825639475) (lf 123709890928797) (lf 10200834072)) (node (lf 3959644171) (lf 4094074909) (lf 108807751456828358694338600) (lf 12214640694)) (node (lf 56628540203047) (lf 99740291179273090748661770) (lf 1085497268139327664) (lf 56628540203047))) (node (node (lf 10403045515) (lf 25841342136334) (lf 7852466261) (lf 3260741)) (node (lf 14161240211) (lf 31339772698647) (lf 123710025212113) (lf 95667980976156)) (node (lf 121506572230797) (lf 614467) (lf 1925227) (lf 15033172035)) (node (lf 8486322021408760414342) (lf 15906480331) (lf 66528306077753) (lf 8486322021408760414342))) (node (node (lf 1140973575) (lf 7583703085) (lf 8120901717) (lf 3211625)) (node (lf 3691175955) (lf 8120639543) (lf 1876069) (lf 12482723875)) (node (lf 123705863938193) (lf 56630151012359) (lf 1126029664986939562) (lf 131956428636256)) (node (lf 1400875) (lf 122609573945547) (lf 16846332125) (lf 1400875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a923cfc5050b11 0xfda3d0c28504f6 0xd8428b47a3883e 0x65428c47a586ba) (w 0xe8c1b847a7831e 0x104c1cd840e8f53 0x1eb63d085ae8f57 0x1e023d7c08104b5)) (q (w 0x1b5a3d8c77b0a5e 0x1ece3ce877f0922 0x1d6c3dac14302e5 0x1ee6142835a8f6f) (w 0x17923ddc1430e9d 0x50c3aa47bd8a5e 0x1e5421786b48f7f 0x1f0e04086b48f83))) (q (q (w 0x1ea23e2c1f50ab9 0xdc23e3c41107b6 0x1a223e4c43b0882 0x162431987cb8d2e) (w 0x16243e5865c8f9b 0x87c136458986c6 0x1f3e0df82588f97 0x1f4609981ff0661)) (q (w 0x43c3e9c1d305e9 0x1f5e13d835a8fab 0x1ed23ecc4b70de5 0xcf437947db8212) (w 0x1f7e1b984108fbb 0xbc23f0c10d05e1 0x50c0ba47e381e6 0x15c14e824c8fcb)))) (q (q (q (w 0x1f9e03080a10132 0x6ca3e3c7c70825 0x1eb23f3c00b0fce 0x81c12d47ad8a5e) (w 0x1fae2f185ae8fd3 0x10423f6c35b09b6 0xbfc17147ef888a 0x9dc29d85aa8fe3)) (q (w 0x1fce07c817684ef 0x1fd611e82410c19 0x19723fbc58d0b6d 0x75429247f98d2e) (w 0x1ff624e85f48ff7 0x13c23ffc58d0af1 0x113c27848018886 0x1c2e385800e9007))) (q (q (w 0x198a380c701001d 0x201631c83630c52 0x130425e843d06e1 0x13ba403c4ed09e2) (w 0x12541b884c1086e 0x202626688070936 0x1304405c4bd06e1 0x544004814e901b)) (q (w 0x54621b8370829f 0x203e286850f0c15 0x3a408c0d70225 0x75417b46fd8dfa) (w 0x1cf424287489027 0x1cf417f8780902b 0x193434d8630902f 0x202439d464d833e))))) (q (q (q (q (w 0x19641b148098e82 0x1434287860c9033 0x67c31486389037 0x18e602f826c8c53) (w 0xcb240ec5f90c31 0xcc240fc32f00ca 0x66c17b48218bf2 0x87c2bf4823832e)) (q (w 0x1f340cf48258bf6 0x209e155831c8f9b 0x13aa414c4cd0c31 0x153c40683710892) (w 0x20ae2f985f50ba2 0x104420480630149 0x20b60ea8528814b 0x1bba417c1d504d9))) (q (q (w 0x9b2418c755067a 0x14bc28d4833843a 0x1936326830c906b 0x18e419848378f1e) (w 0x3a31cc617043a 0x208c00746f98df2 0x11ac0ae80f09047 0x1c1c007415d81a6)) (q (w 0x20e627b877c8e0f 0x1ba241dc2cf01e1 0x65c0ee483d826e 0x20fe0fa85bc83bb) (w 0x16ec2dc83a50ab5 0x210e16882ba9083 0x17c2422c1350ddd 0xbc2423c50b0a1e)))) (q (q (q (w 0x212e0868849856e 0x21361d183a90b79 0x213e033857f09f9 0x1042428c4850e69) (w 0x9e41ad48538712 0x104c1ed83ca90ab 0x105420848578822 0x216e34c861a90b3)) (q (w 0x21760cf80010c5e 0x97a101c2030412 0x186c0004209840e 0xe6c1c6461b8c3a) (w 0x217e01784108c3b 0x1876209861d081d 0x8aa430c4f70ad5 0xaac17248638476))) (q (q (w 0x219e19b835690cb 0x21a617e82ff0db1 0x21ae3ad82070e69 0xdc2436c2ff0e41) (w 0xaac190486f887e 0x67428484fa90e3 0xaac19a874e89f7 0x19c2c048738542)) (q (w 0x18c2c0487580ca 0xbfc1ad487780c2 0x21ee2c6857a90f3 0x182a43ec3370c1d) (w 0xaac2e3487f8b1a 0x17762ee85c09103 0x183a441c4650bb1 0x182a442c4b10b92)))))) (q (q (q (q (q (w 0x9a2443c61105aa 0x9a2444c23d0486 0x160c305488b83e2 0x62e223818a911b) (w 0x167a447c43f0821 0x15142db45b38b66 0x224e23486109123 0x13aa335c6990cd5)) (q (w 0xe7c0fe48958886 0x9e435c48978742 0x93c13d88998e66 0x22663d088989137) (w 0xdc244ec2a105e1 0xc4205489f88c6 0x6b414f440b8052 0x16ec0fc855a9143))) (q (q (w 0x11941b848a38b6e 0x11941d58370914b 0x22a603383ca914f 0xbda455c49906e1) (w 0x69c14d48ad8542 0x14b42fa429b853a 0x144e28985aa853b 0x10220a8c43d02a1)) (q (w 0x17ec2bc48af8886 0x1b06360800e9163 0xd8c000885b0cb1 0xa8c154885c8cb3) (w 0x6860d0800e8547 0x13b242dc44f06e1 0x67a459c4f107c6 0xe8c2764805900a)))) (q (q (q (w 0x119430548b589de 0x225e44b838c916f 0x136a45cc39d0715 0x20435348bb885e) (w 0xfa405f48bd8e42 0x3ec0b948bf87c6 0x230e15a82f09183 0x23161d983b90cb1)) (q (w 0x231e1d2839b0a51 0xc5e2b583170b8d 0x16f2457c4cd115d 0x50c25648c98a86) (w 0xd8c3fc86729197 0x12541b847f98866 0x14b42de48cd8936 0xd6c2f5826f119f))) (q (q (w 0x124c45548d18616 0x216e224885a9157 0xedc469c1370959 0x3c10a81b291ab) (w 0xdc246bc1d70396 0x236642685b90b36 0x236e16882d50659 0x5ca46ec08302e9)) (q (w 0x222c13648df826a 0x238604981749117 0xefc31386570cd9 0xc2c2f5466d8002) (w 0xf042c9857891c7 0x239e197872291cb 0x16a2474c3370661 0x12dc26b48eb883e))))) (q (q (q (q (w 0x23be084817291db 0x23c60e785470a49 0x772479c41b09b5 0xd3436f48f583e2) (w 0x4aa47cc4b711ef 0xbd247dc6c301e6 0x198c1b148fd839a 0x23fe29785168cc7)) (q (w 0x17ba480c41509b1 0x42423b49038b62 0x241e20a85a8920b 0x2426207802b0811) (w 0x2422485c02f0825 0x24241c6490d8886 0xe34206490f8812 0xbc401681dc9223))) (q (q (w 0x152c2fa491385de 0x152c0e78524922b 0x197632e8362922f 0x148c29280310715) (w 0x246e1c4852a9233 0x1f1629187c50a55 0x104248ec5430bdd 0x50c190491f8052)) (q (w 0x248e1e0890e9243 0x1a92492c1f50ab1 0x105421184f302fe 0x19863308362924f) (w 0x1622494c30b06ad 0x79c2a04589846e 0x1c8a0f3c5170a3a 0x23de0a1813711ee)))) (q (q (q (w 0xf22495c10905c9 0x24b62bd857900d2 0x13c2497c4b10c15 0xfda498c4ef08c6) (w 0xdec3d1493386f6 0x22562668894926b 0x12aa49bc5430b6d 0x24ee36f8939826e)) (q (w 0x24f6178802d05dd 0xaea41dc0d51075 0x65c0ed42bb8336 0x176628785d883b7) (w 0xae227ec19d09f9 0x66411242b98336 0x89e0cc8226844b 0x8a2115c1990455))) (q (q (w 0x65c0ef42298332 0x167e286859e83bf 0x15622abc50b0aad 0x142c2ae45598a16) (w 0x156e285855a8abb 0x229a421c19b1085 0x143c44148a78a1e 0x218e0cc88629107)) (q (w 0x14f2107c191041d 0xd7c1df453d8a06 0x8460c88210877f 0x150229fc5030a7d) (w 0x141c2e745418a06 0xac60c982b08b9f 0x162a0e1c18f0385 0x644106458b8a0a))))))) (q (q (q (q (q (q (w 0x71e0c781c6841b 0xe0a0e2c18f0389 0x65427c438386ba 0x16ce28685b289f3) (w 0x23f2486c4cd1219 0x133440348fd821e 0x20de38e8836900f 0x19b246bc19911ad)) (q (w 0x674427466d86be 0x80e0c88202909f 0x20aa1afc35f1189 0x1894000482b908e) (w 0x189e31380008c4b 0x230fc61f0001 0x188c00046218c42 0x188e317819e8003))) (q (q (w 0x67a317c631033d 0x18d40cf46318c66 0x67e31b819e8c67 0xd8a31ac65b06c5) (w 0x1a6433c43638cbe 0x196e34c86648c6f 0x18ea315c6990c55 0x1a64320463b8d32)) (q (w 0x187e34d861e8c83 0x18d2317c69b0c5d 0x1a5c34046358d36 0x188634b86208cbf) (w 0x1972318c6970c61 0x1a3c000465d8d2e 0x18ce34786328003 0x18921b1c68f06c5)))) (q (q (q (w 0x19dc33046258cee 0x192e32b864a8cc3 0x3a313c6570c4d 0x6940074197832e) (w 0x6760ce800e834b 0x3a0c6c18d001d 0x66c00741998332 0x68e0d1800e8337)) (q (w 0x3a32bc703001d 0x1c4c00746658e1e 0x19e638d800e8cef 0x3a340c6dd001d) (w 0x1c5c007468f8e3e 0x3e351800e8d2f 0x6ca003c0070365 0x340d9400b8016))) (q (q (w 0x14041b084f8801b 0x13e628484fc8367 0x213a27ec3e50b65 0x11fc33045b380ca) (w 0xbcc39046998912 0x105422587ac85e7 0x11e40b883fc8d37 0xedc49946a3895e)) (q (w 0x2c003819a8dbb 0x1c3e0a188c08e07 0xd5a389c89906b1 0xf9c2dd4717867a) (w 0x1c7e185835a8e37 0x1eb629a85371009 0xcd4197823d0451 0x231634c819e909f))))) (q (q (q (q (w 0x228a499c13711dd 0x18c1e5493f8b2e 0x167a4a0c4110812 0x16b24a1c60f0492) (w 0x40431349458f42 0x20124a3c177020e 0x5fc27749498a72 0x2536261844b1297)) (q (w 0xd6a4a7c26f06b1 0x254e2dd895184de 0x2c00680070df1 0x20c21183f892ab) (w 0x256603d817492af 0xbba4adc10902ed 0x1cb4405495d83e2 0xc1c684109017))) (q (q (w 0x243c1e5895f80c6 0x258e09c84aa92c3 0x11d24b2c2a10b89 0x25a6245896781f6) (w 0x16a24b5c17d0d86 0x11b40b4496d8b06 0x23dc09b860f0dbe 0x1224239496f8266)) (q (w 0x40408383f506be 0x25c6257817302ea 0x116c37b872b12de 0x1b7c09b897092e7) (w 0x1c9c4b9896b12eb 0x1bdc3958619099a 0x202c396837108b6 0x3cc0b949738e6a)))) (q (q (q (w 0x25e63e2872e92ef 0x11d24bdc1370dbd 0xa40cb497d81fa 0x260615087e292ff) (w 0x260e1fc804b095d 0x1b0c4c2c47b12cd 0x17a24c4c495130f 0xdd41af498b8602)) (q (w 0x17024c6c13d06fa 0x1984341498f8b92 0x264e2c6892c9323 0x25d24cac10106bd) (w 0x122c361897582fa 0x25d24cbc6f70e56 0x1b0a4bac6f70e56 0x265c4ba899992ce))) (q (q (w 0x4dc0ba49758e4e 0x11dc03d87de932f 0xdcc1bd89788fbf 0xcf439149798e5a) (w 0x25ac36f85f90e26 0x13b44ba8895088a 0x1cd44b9861709d6 0x1cb41b8845b1016)) (q (w 0x25ce27a89789017 0x1cb41b889891015 0x17042e485f29017 0x26262a185f492eb) (w 0x17ca4b7c96f095d 0x2676249899b8ba2 0x202e39683711016 0x267e31386690705)))))) (q (q (q (q (q (w 0x182a4d0c13302e5 0x268e2e889439286 0x24ea4d2c5431231 0x269e40584b10986) (w 0xfea4d4c5c90c15 0x20c4d485c112e6 0x112c1f284490d4a 0x185c4d384f3082a)) (q (w 0x22ce393880b1166 0x5f43d0871f0d85 0x25ce16a86108e3f 0x4dc4b884b90955) (w 0x25c616a85d88973 0x12e64b584b90dbd 0x1c9c4b5c6f70e56 0x1c7a459c8b30e6a))) (q (q (w 0xa84197471f82fe 0xedc25449a78266 0x13e44bc84729357 0x25e640585930b2e) (w 0x25c630589710c21 0xdcc3e2869b0e5d 0x11241db873307ee 0x13bc39884f9082a)) (q (w 0x25e44b886170bee 0x130439a836b0e5a 0x22cc23d87271016 0x25e61ee85788d37) (w 0x26b62b282330b15 0x18424aac72d12a9 0x21b247cc4b111f2 0x17a42e282a105e2)))) (q (q (q (w 0x21b623a80f31352 0x1444d7c0cb0c4d 0x26c61db8569095e 0x3341af89830c4d) (w 0x160c4d881b30b8e 0x1984331867b10da 0xdf425884b50966 0x11d426a837b06ea)) (q (w 0x1cac399841f08e6 0x21b639386f70e4a 0xdf425a89b10cc5 0x11cc23a84a906ea) (w 0xdc4398845b076e 0x1cb42c185970b1a 0x260e37b87250e56 0x17a418588fb08e9))) (q (q (w 0x24bc4b889a908da 0x1c9c39a89830962 0xfc426a48fb8e52 0x21b447d84730952) (w 0xfc639a87270e52 0x1cb42cb896f06e1 0x23ee2c68731076e 0x14f226ac41f09a9)) (q (w 0x24be2f485e503de 0x131e26384c906e1 0x107c26c496f8c22 0x23dc4b786de9307) (w 0xfc24d9c72d026e 0x21b21f8c72910a2 0x21b639a872908f6 0x1ca245bc463116d))))) (q (q (q (q (w 0xfc44dac47b09ae 0x26e645b8970936f 0x21b44db84b111f6 0x12ba1f8c72707e2) (w 0x50c2574317862e 0x1c8c47dc3b710db 0xfc42fb85f90e62 0x17342e043f18e4e)) (q (w 0x198433d819f0366 0x14bc29d853904fe 0x12d420f85a90b5a 0xfbc1f8453b8966) (w 0x1e843f649b789a2 0x124436f86c302f6 0x26ee26c84db096e 0xd9c4b885830a75))) (q (q (w 0x12c420f89bb136e 0x1cd439885f71306 0x14ee39587250dee 0x11d4257804b135d) (w 0xedc3d183f90032 0x12cc33188510a76 0x26dc1c78983096a 0x1c94395841f1376)) (q (w 0x148a29dc7350dee 0x214426b49af8a8a 0x26ee168832e936f 0x18624dec4f50b85) (w 0x20c3f249bf8bf6 0x5ec46886c29383 0x136c20a84210d4a 0x26c439843f187e2)))) (q (q (q (w 0x1bdc39285830b1a 0x17dc27c85229363 0xfc41b3854512e2 0xdd439786631362) (w 0x11cc1bd837d06e6 0xfbc392872b08ea 0x12d4258873509a2 0x26dc25b86df0966)) (q (w 0xdf6428853b0e66 0xfc61cf839b0b6d 0x14ee2dd83a50b71 0x26c61ea83d107ed) (w 0x24ba4e1c309033d 0x2f233fc6350cfe 0xf642c4492f87c2 0x1a222c4c5a90b5e))) (q (q (w 0xe7c292465f8cbe 0x9bc06146898a56 0xcc416682b8938b 0xea43fb49c7866a) (w 0x52c19849c98746 0x216c27749cb8446 0x11ec24d8998939b 0x27460838478939f)) (q (w 0x22ce34d84e51165 0x11ca4e9c10706bd 0x11444a249d586f6 0x275e10d8330928b) (w 0x1a6a4ecc1b30b81 0x131449d469b916a 0xfbc34d893b8962 0x1ca234dc37d0e52)))))))) (q (q (q (q (q (q (q (w 0x1a6c39a837d12d6 0x24b42a284fa8d37 0x25ae2fb858d0fee 0x276e21182850b5d) (w 0x13cc39783a90a45 0x1a8c258837306f6 0x1cc427c83b71356 0x22cc1b2844f12d6)) (q (w 0xdf4394869b07de 0x160c20a894493bb 0x24ec1b3897109e6 0x185c4ee8733139e) (w 0x1ca434d83ef1166 0x1bdc39584b906fa 0xdf61be87290e6a 0x4bc09880d101e1))) (q (q (w 0x12e60f6853e81a3 0x83a34dc5c90be1 0x14fa321c6310c86 0xc40ed48b39322) (w 0x15e24a2c5250a46 0x153c1b849918b1e 0x148c1ce891893bb 0x127c24b837093bf)) (q (w 0x118c1f187a893c3 0x278e2a785f48f53 0x16224f2c5490be9 0x136c22e8483053a) (w 0x279e392872b09b2 0x136a4f4c59306e1 0x27b623d89eb883e 0x16dc4f7c41509b5)))) (q (q (q (w 0x27c623d858d0a86 0x16b41cc81ed1165 0x148417a48b38b52 0x27ce2e985f08a43) (w 0x27d62ca834b0c21 0x174c4fbc3470c1d 0x27ee06e82b893f3 0x8324fec32d0662)) (q (w 0x17024ffc6230c82 0x20c0bb4a0189ee 0x281615b82f69407 0xcba503c98906f9) (w 0x2552504c3450566 0xd443084a0b922a 0x282a506c5f70b2a 0x28342f98a0b8ba6))) (q (q (w 0x283e25884b70dbe 0x260a508c5f70c31 0x1ca45038733141e 0xa742d44a0786fa) (w 0x15442fa4a0f8b06 0x284c50787329427 0x1904107831e941f 0x1e8c34383b9094e)) (q (w 0x16242d483770f3e 0xd6413f85f50a5a 0x12cc25a87250e56 0xf40974377883e) (w 0x1c8c19b83768b13 0x107c50788f90c22 0x174c4aa8a130e66 0x12dc36f8a0d0be6))))) (q (q (q (q (w 0xdf4394855f0962 0xdde503872f0bee 0x8ec507c5d312a9 0xf6c1ee85bb10fe) (w 0x284c2bc892d0af6 0x1cca50ac5f70b1a 0xfbc27d8a151306 0xdf43948a0706ee)) (q (w 0xd9c1b5880a86ef 0x28560a18722940f 0x170411e84f50af5 0x184430585c91416) (w 0x1cb4405880d0b26 0x13d44964a178bee 0x172450585c10b2a 0x285c1b285490bde))) (q (q (w 0x17dc1be837707de 0x282e2e985f286ef 0x171415082e105e5 0x17cc0da80f30b92) (w 0x11e42fa852d0a36 0xdf41bb872f06f6 0xdde2fa837c85e7 0x189a47cc5f911f1)) (q (w 0x12bc331804b028a 0x25521bac01906ea 0x1c8a50bc34f06a2 0x1cac25988f906ea) (w 0x16144d586f70e4a 0x1e8c2d483f90b06 0xdf42a18733083e 0x1cc42968729076e)))) (q (q (q (w 0xc5c391437585e6 0xc5e2b2858311f2 0xdd439784f71356 0x1ca41798731076e) (w 0x1e8e30b89b286eb 0x25521bac37506ed 0x25ea1bbc59d1416 0x112c3d04927924e)) (q (w 0x249c2d787a309d6 0xbcc39883b7095e 0xdd4396880d1016 0xdd4405837d06ee) (w 0x150c2a585490e66 0xdf42fa837d0a5a 0x79c32f858a86eb 0xe5c1eb85a30466))) (q (q (w 0xfdc28b85650ad6 0xdd439784f706f6 0x1cac1798731076e 0x1b7a0f3c37d0bb6) (w 0xbce25884b7141a 0x160c36f8a170c29 0x13542d484b1096e 0x150c2a58733083e)) (q (w 0x79c23d852d0bda 0x27b40f3437586fa 0xddc4f8873286ef 0x277a1bbc1e706fa) (w 0xfbc1ba837709f2 0x1cba1bac72903ce 0x79c23d837513aa 0xdd424e898686eb)))))) (q (q (q (q (q (w 0x26620f3c1e706fa 0x285c36f4375893a 0xdde25884b70c1e 0x5ca1bec2490c1d) (w 0x166430644d581f2 0x10241ce890e8b47 0x1e8e1e083708cbf 0x1f92493c4f70a2d)) (q (w 0x50c255497b80f6 0xa1c3178646930f 0x191e4cd8370850f 0x1be604e80990df1) (w 0xefe40c866b077d 0x1c94207807b128d 0x19ae0f387270dee 0x186c29683810a2d))) (q (q (w 0x171c2e480cf0bde 0x173a067c4f70b82 0x26662e085c70586 0x10fc4d9c5d106e1) (w 0x22cc3998439123a 0x33c39789990ac2 0xd8c348866b082a 0x1cc41da88190cc6)) (q (w 0x1c94395872d1422 0x176c0f387270dee 0xec426b847d0906 0x33e25484ab00a6) (w 0x1ca21b1c2930b75 0xdc2067c9b5019e 0x364197466b9346 0xb4416a832e8d23)))) (q (q (q (w 0xbc012812c9167 0x3cc0bb491d871a 0x11cc00e83829347 0x164c4b849b588ea) (w 0x21fa4f6c5f706e2 0x18420749f18bee 0x26461e089909433 0x33e06789b70e51)) (q (w 0x18a24dbc3670995 0x146250dc27f0506 0x5d250ec5370376 0xf7444f4a1f8266) (w 0x288e1e3840e9443 0x21ba1e0c3c10811 0xd94491486f8872 0x272445b83709247))) (q (q (w 0xdac25048b78b1a 0x5041df44a186ca 0x289632482b0877f 0x12a425583cf077d) (w 0x135c241847d09b2 0x79c392872b0abe 0x5c400c8478877f 0x4f433189470c4e)) (q (w 0x12a42558425077a 0x135c241847d09b2 0x1bdc392872b0e62 0x191a1dfc3bf0e66) (w 0x150c2a784fb1322 0x1cb426c84150fee 0x11ec42881e70e4e 0x19843494a2789ae))))) (q (q (q (q (w 0x13dc2548999076a 0x120c23e89890e5e 0x135c23d848510a2 0x1cac1df8a270e62) (w 0x239a1dfc6170e4a 0x239e09988f70286 0x33e06783bf0e51 0x136c2f283970cfd)) (q (w 0x19fe0ec891a877f 0x246e0ec83890a51 0x239a513c97b0821 0x1fcc3918721056e) (w 0x5a2391c1750fca 0x1b0c47b80e102f6 0x1b0e03d872302ea 0x15e42bd83c70449))) (q (q (w 0x17dc2c682f311f2 0x206432d89b48e47 0x1be450f86c28fe7 0xcdc1ac46c380f6) (w 0x239e2e485c48df3 0x1fca47bc42909b5 0x1cac39984db0852 0x12d450fc1e70e4a)) (q (w 0x144439480cf0966 0x21fc27a898e9453 0x33c2588a290e46 0x17dc0f387270e52) (w 0x32c0a086269453 0x1b0c20683b1095e 0x1a9400e83730cc6 0x11d423984150852)))) (q (q (q (w 0x1c8c39984db1176 0x1cac2fb8a2909f6 0x79c39386f70e4a 0x1b7c25984b50962) (w 0x1a9639480cf096e 0x148c361c37308e5 0x17241df4a298a86 0x151c2cb8a170c2a)) (q (w 0x1c9439585231282 0x1cd42d0851109f2 0x12dc36f84b10d86 0x12cc2888a1f1452) (w 0x1a9427c80cf096a 0xefe0f387270e52 0x28ae1b5859712e1 0x18442eb859912a9))) (q (q (w 0x151450b837706e2 0x1b7c258872d0a8e 0x175c4aa4545896e 0x7c4123837106ee) (w 0x16f42db8525070a 0x185c51585450a46 0x287c51489ef077e 0x79c393872d0a22)) (q (w 0x33c25984b50962 0xefe35284f90e52 0x198c18b83bd0c4d 0x171c00e8379019a) (w 0x1cbc27b847508e6 0x1cac3528731077e 0x12cc25a86f70e4a 0xdda18bc729019e))))))) (q (q (q (q (q (q (w 0xbce2fb82f3141e 0x158447c8a15095d 0x1ccc2d489990b06 0x1cc439480cf0966) (w 0xbcc2fa85430a5a 0xbce39480cf122a 0x157c39189e70e65 0x33c39481e70e4e)) (q (w 0x1cc427b899886ef 0xbcc39784fb06ee 0x214424186610d26 0xc5c23d84d3090a) (w 0x1c9439584b50966 0x76a067c0cf0e52 0xf941b841db83e2 0xc5e1b5859e85e7))) (q (q (w 0x136c2f585a706b5 0xefe1d884ae86ef 0xec42544545881e 0x33a352c40f0ac3) (w 0x27b21bac47b06ea 0x273c06746f7901a 0x33c3968a070dee 0x13342a2472386ea)) (q (w 0x1c9c0678a0702a2 0x5d403d872d03ce 0x13bc38f86df026e 0x281c0a884cd101a) (w 0x33c39681e70e4e 0xdd61ba87350e66 0xdd41b2839d1281 0x281c0a884cd0e46)))) (q (q (q (w 0x1cb40f38727019e 0x17b437c861486eb 0x165c2dd85b704de 0x54424c88ab101a) (w 0x1c9c067872d140e 0x176430a46df83ce 0x60414b81ad0486 0x16ec2db81f9094a)) (q (w 0x202c406859709de 0x1cb45038151099a 0x1b7c0f38727019e 0xe744e489408dbf) (w 0xdd436f871f86ca 0x33c5038151099a 0xdd639681e70e4e 0xb0c158864b0cc5))) (q (q (w 0xdd449d84ea8c97 0x13343968a0702a2 0x33e06781e70e4e 0x18520f3c5d30c1d) (w 0x126440643758ba6 0x182a36fc4f109de 0xf9c2db47238b26 0x10fc323472586e2)) (q (w 0x10dc455472b8872 0x1cbe157861a8e5b 0x182c398c5ed0b6d 0x91c30647338b2e) (w 0x188c32082109017 0x12dc1a686e08423 0x23e610e833090a3 0x67a49dc30b0e91))))) (q (q (q (q (w 0x255611c8309058a 0x135a4e4c1ff04d1 0x9d431144918922 0x50431249cf84e2) (w 0x12fc1b849e7827a 0x27be27589ed8986 0x283e19c830306ad 0x28561388275033d)) (q (w 0x285e19882cd0669 0x1bf250fc33d06b1 0x28a63a0800d0016 0x76e014826303b5) (w 0xcc2514c0071451 0x26c1354a2d869a 0x28c627a8522945f 0xcc2519c29104d1))) (q (q (w 0x9a251ac5fb043e 0x2842094a378516 0x222c0ef826c9473 0x28f6166860e9477) (w 0x9b251fc04f0cd9 0x1842431c26b10c6 0xf7c1e44a418bf2 0x28a2521c5810af6)) (q (w 0x11142774a298e82 0x291e4a688cc948b 0x29260b580d302dd 0x1bf2525c1f503bd) (w 0x99a37ec09d0132 0x3741964a4d8396 0x90c2dd4a4f8662 0x294e0da825c94a3)))) (q (q (q (w 0x29560d3828b1081 0x217252bc0d90335 0x75417a4a598462 0x6640cb826c94b7) (w 0x297e15582e294bb 0x1dfc530c4470d5d 0x1d32531c27b04f2 0x299615082ab066a)) (q (w 0x6a4533c2bb05e1 0x2172534c2f503ba 0x132a0e0c1c10372 0xaac2e24a6b87ce) (w 0x29be423879094db 0x14aa2bec4fb0af9 0x223a538c0290056 0x150c292488f870e))) (q (q (w 0x233e20a88ce94e7 0x29d627884bf02a1 0x10c253bca2109dd 0x1842218c6350ce2) (w 0x1cb436f46358b3a 0xe161c2880c8ce3 0xe3253cc4f91289 0xb3415d4a7b873e)) (q (w 0x29fe1ce838c94fb 0x170a540c5f71051 0x153c2db4a8389ee 0x15ec1ef8580950b) (w 0x24c04086ac950f 0x2a2e1bd83fa9513 0x11d2546c09302ed 0x4d43734a8f8212)))))) (q (q (q (q (q (w 0x4d43794a918e9a 0x16442bd4a938eb2 0x2a5e09b86f2952b 0x1d4c00580070e01) (w 0x6640cb82669533 0x25fa54dc00b000e 0x25fe134826700be 0x25fa54cc00d1531)) (q (w 0x3454d4a9d949e 0x2a7654e83309537 0x11a42ec4a9f8426 0x2a8e3088aa18c1a) (w 0x2a9619a823d065d 0xe2a553c3890065 0x2a844fa4aa98d12 0x2a861a585950bee))) (q (q (w 0x27f2555c3730a55 0x224c2ec4aad8696 0x9b410b88629127 0x2ac62cc8a54955f) (w 0x85c559c5950af5 0x22241984ab58bee 0x12dc3714ab78426 0x16342dc4ab98e9e)) (q (w 0x2af61db83f69577 0x290a55fc3b707f1 0x295c19a4ac18bf6 0x2b162fd82289587) (w 0x167a563c4f70e85 0x87c56043e787ce 0x2b2610f85809583 0x14241b4850b1231)))) (q (q (q (w 0xf9e1f3860e9597 0x75c1354acd8c1a 0x11441b84a7194e2 0xb41354acf8896) (w 0xbbc568ca57004e 0x20342654ad385ea 0x2b5623484c707c6 0x249256bc2171529)) (q (w 0x24962f885f30752 0xcba518c3731461 0xb4416a88db00ca 0x1841154ad98c2e) (w 0x14bc2d54adb84d6 0x21fa56fc27b15bb 0x184243fc58d12e6 0x16e24b9c60d15aa))) (q (q (w 0xd1c3064ad58a86 0x13aa570c5f90ba6 0x16343064ae390b6 0x114e229837095cb) (w 0x262a573c2070acd 0x15241b8498b8916 0x2bae033815295d3 0x1334222809f081d)) (q (w 0x131c1a8861495db 0x2bc627b851c95df 0x2bce3ad848b0d8d 0x2bd63a4848b0d89) (w 0x29ba57bc3a50ab9 0x1b32537c779090a 0x1e0257cc4850916 0x2bee57c86d9090e))))) (q (q (q (q (w 0xe942ac85b504d1 0xd9c1b5845695fb 0x2c0616882ee95ff 0x2c0e3be84870da9) (w 0xaea582c06104cd 0x2c1e17a82ef01b2 0xdac25e859f0c29 0x2c16582826a9613)) (q (w 0x184402c83eb00ed 0x200a585c16902de 0x2a22586c365119a 0x9aa587c44308aa) (w 0x1042588c1f903ea 0x1eaa57eca7b15fa 0x16b2589c3650796 0x17d457d4b15850a))) (q (q (w 0x128c2f74b1788f6 0xda4287836f0a16 0x1d1c20f873a9633 0x2c7602e80789637) (w 0x4c22eac5d506e1 0x175c1b84b1f81ca 0x2c7e4f08b1e9643 0x27e227ec24709f9)) (q (w 0x17ec4e549f98bf2 0x27d62fb89f49397 0x2a12381c00d0e05 0x6bc5584a85887e) (w 0x2c8e10b8a369563 0x16ca43fc5f710fd 0xe8c38f45b38a12 0x2a860d68aa08e3f)))) (q (q (q (w 0x249245bc5f7116d 0x6bc5774925908e 0x2c7e0d88b1e95df 0x70246cc1af11b1) (w 0x140c3d641c1831e 0x2a400180aa8f5b 0x2ae0d78a548153 0x2bf24b5c36512d5)) (q (w 0x9042cf4a559116 0x1884316809495fb 0x2a663a98a98964b 0x1462593c2391009) (w 0x16144024b2989ee 0x2cb6120822a9657 0x2cb2597c57100d2 0x24b2596c267160a))) (q (q (w 0x1424598c36d0a1a 0xaec00281dc9667 0x142c28685b8966b 0x7540e48840966f) (w 0x2cee0ea89249673 0xbd417780d914f9 0x2cf659d82f494fb 0x15722b9c57309f1)) (q (w 0x198a59fc5250d12 0x1a41124b418b96 0x70a112c57b0af2 0x28c42f4b438c7a) (w 0x2d1e0068a5c968b 0x1c005800d0d1d 0x2aa42954b498f22 0x2d2e1db856a9553))))))))) (q (q (q (q (q (q (q (q (w 0x99a5a6c0050299 0xfac03c4b4f842e 0x16ec200857896a3 0xcac562832e96a7) (w 0x2a8a562c00901ae 0x16643084aa38bf2 0x166444985a296ab 0x2d66120832c96af)) (q (w 0x1c005800d0339 0xacc3814b5b8a12 0x2d7e006819696bb 0x194a5b0c23113fd) (w 0x19c0a646338c66 0x23fa329ca4f0662 0x14bc2f34b6389ee 0x2d9e21784d896cb))) (q (q (w 0xbd204dc09b04d9 0x2d741784b69805e 0x2db601681cd16d7 0x13e25b7ca1b0cc5) (w 0x17e43064825904a 0x2dce2fd857a96e3 0x11d2449c89316e1 0xf9c5b84b758916)) (q (w 0x2dde262814c87cf 0x17621f3c5f907cd 0xf9c2fc8893062e 0xa401382f4862f) (w 0xe941d185f496f3 0x2dee1c3840c8747 0x9b25bec49d0221 0x90c5824b7f83a6)))) (q (q (q (w 0x2e0e06b82f09703 0x224a5c2c2b70656 0x2d0a5c3c317048e 0x7541774b898c5e) (w 0xbd40e78b5c9717 0xacc18b4b8d85e2 0xc0407e82e6971f 0x17e41a3832e8603)) (q (w 0x2c00686c09723 0x1b0636880070da2 0x3400580070d2d 0x72417a4b938f12) (w 0x340038198972b 0x2c0038706972f 0x16ea383c76d001a 0x17441b8859712e6))) (q (q (w 0xad615a82ee9733 0x251243dc5f710f5 0x14b434d4b9b8a86 0x2e7e1db8768973b) (w 0x2e8639b82070e89 0x12463a784910d8d 0x2e8e34084b70e15 0x2e96005800d000e)) (q (w 0x2c00680070e15 0xa41158268974f 0x4dc3714ba98006 0x1b1a5d6c1431757) (w 0x3ec3624baf81f6 0x2afc39d4bb18212 0x2c0074bb38e8a 0x2e9e3bc8ba6976b))))) (q (q (q (q (w 0x2c00680070ced 0x6fc12e47858f0a 0x2ee61508912976f 0xd625ddc4470b79) (w 0x24c1fe4bbd84f2 0xb9a5e0c37b177f 0x13452c4bc38212 0x16aa5e2c25d04b2)) (q (w 0x86c559479f8f3e 0x2f1e13d83589567 0xba25e4cb6d05e9 0xb1c0cf42a98552) (w 0x65a5e5c50703ca 0xb540d68ad9158a 0xb4417782f1005a 0x2b16049876885ab))) (q (q (w 0xbc45e6c0f30f69 0xb5616a874f05a2 0x14f25e7c81710c9 0x205c2f485e70732) (w 0x18a434285d30f02 0x78c138827b037e 0x1c243bb825b04be 0x1cf439485c9057a)) (q (w 0x174c5e7439985aa 0xd6a29ec2d50e7a 0x205c1cc82e704aa 0x7fc16a873d0e52) (w 0x185c29e874f11b6 0x14f604386248733 0x1cf408485d30731 0x142c2f742d585aa)))) (q (q (q (w 0xedc3c943998a1e 0x1ca61fd83f906f6 0x1fa43a281bf0f25 0x7dc14c4bcf84ba) (w 0x3020fbc0c1017a 0x5d25e8c24b048e 0x1eba5e9c1430102 0x123c47947af840e)) (q (w 0x2f5e08782f497ab 0x14e43314bd983b2 0x96c00b81c68a73 0x6c0e241c784b2) (w 0x188c31d81c697b7 0x2f7e04e885297bb 0x2c1a5f0c22104d1 0x28413442b5856a))) (q (q (w 0x2f9609f861a97c7 0x17ca5f3c5430be1 0x11542dd4be9893a 0x133422284f097d7) (w 0x2fbe0a1831c97db 0x291e2668a4717d9 0x13c427684bf159d 0x2fce1558bee97e3)) (q (w 0x27225fac1b505d1 0x5d418f89c980f6 0x2fe603d826a97ef 0x186a5fdc1b504c9) (w 0x10dc4664bfd820a 0x30062a38aba97ff 0x1664308853b098d 0x4c407081129807)))))) (q (q (q (q (q (w 0x10945b74c05825e 0x292e0148a4a96df 0x188a4b1c4b712c5 0x10bc58a4c078c76) (w 0xb5e07282d69813 0x165c2a889e10be9 0xcf409a831c9817 0x174456784f2981b)) (q (w 0x119c0b74c0f893a 0x13bc24a8ace9823 0x12dc26c4c1389da 0x305e0828176982b) (w 0x146428e83950a81 0x97c0b882e8872b 0x2f9609d8be48a83 0x3fc5fe4c198c46))) (q (q (w 0x2006266880097fb 0x22aa60dc2070635 0x130e27784f10986 0x171a60ec5d110dd) (w 0x18de31186370366 0x189260fc4610955 0x14f20a2c147028a 0x80412c453d811a)) (q (w 0x16ac1cb853e8403 0x14fe11a82390b5a 0x1fc2610c58d0b75 0x11544a54c238556) (w 0x309622185bc9297 0x15fa613c80d09d9 0x2772614c23b048e 0x27762dd85bd0b36)))) (q (q (q (w 0x114e4ee844d08a5 0x3024eeca5305e9 0x2c145684a5380e2 0x2b460ea8a5b05de) (w 0x2b4a615c9c306b5 0x13dc2e34ad3960a 0x30be4c08172985b 0x296a618c4b109ad)) (q (w 0xea42f94bcd979a 0x6a44f985d30ab2 0x15ac1e9858a9867 0xf4c346858a986b) (w 0xf4e573856b0c52 0x2c1a61bc27b0df1 0x14bc2d74c39836a 0x152424f85f49877))) (q (q (w 0x30fe0e48b06987b 0x310631486850729 0x1f9214ec29d0b5d 0x9bc5fb4c438126) (w 0x3116103831e97ef 0xbd2623c53d1429 0x2fdc1ac4c4981e6 0x312e624817297ef)) (q (w 0x137c4b54c4d83aa 0x30bc5f7496b901a 0x30be45584ec97df 0x304a624c1b51891) (w 0x4940b74c138302 0x4960fb80bd0486 0x2f0a627c2ff0dc1 0xd245144c5185fe))))) (q (q (q (q (w 0x2044ad4c53868a 0x7fc0da825698ab 0x4cc079833105ea 0xd640ba8177066e) (w 0x74c56942578c2e 0x20413c825698af 0x316e079847498b3 0x1d2262ec07b02ed)) (q (w 0x253c1344c5f9266 0x318e3128a1498c3 0x319612482410661 0x319e51485510e8d) (w 0x33a634c35d08f1 0x6d412a8c6b84d6 0x1032636c26f00f6 0x38415c4c6f86e6))) (q (q (w 0x31ce13c825a98e3 0xbec63ac28106b5 0x18ce319834298ef 0x18ca63cc47b08e9) (w 0x11ec5474c7b8582 0x31fe4bb82f098fb 0x2852640c0a11115 0x23bc3704c8385f2)) (q (w 0x321e01e812c990b 0x26a644c2f90c45 0x15542fa409b843e 0x90c56a4c8b86e2) (w 0x239c2f94c8d8492 0x312412f4c8f88f6 0x14412f4c4982ee 0x4cc2554c91836a)))) (q (q (q (w 0x3256051826c9927 0x424647cc8f08e9 0x326649986e8992f 0x1a7a64dc1370d3d) (w 0x3276499895b0102 0x1bca64fc48509ad 0x2b640054ca19272 0x207e30b881e95b3)) (q (w 0x31ce0ff808118e5 0xcba651cc6d12b5 0x58e30b816302b2 0x323a304c6090be5) (w 0xea42514ca58542 0x329e2f985f108c6 0x111c2a882950b79 0xa2614482689953))) (q (q (w 0x24ec3624cab8426 0x3ec546486990d2 0xa340e4826a9277 0x2e5e0058b96995b) (w 0x5240ac89f90571 0x143c2868b70995f 0x32ce50589fa9963 0x32940848c730d4d)) (q (w 0x5ec639c331019e 0x4b265ac617069a 0x174415c883b01b2 0x366505803d0be6) (w 0x1c0c30b88e70fe9 0xa8430b8cb10662 0x32de6578cb48feb 0x1c0c1a589fb0fe9))))))) (q (q (q (q (q (q (w 0x282c65b818701b2 0x10323fac47b0732 0x278421d89fb8d86 0x32c40c386530132) (w 0x3746578cb3029a 0x32be30b8327064a 0x31ce30b834d18e5 0x904659cc310c21)) (q (w 0x1c0a65cc617196f 0x2b8206cca0b01b2 0x362535c9f914d6 0x3666588617196e) (w 0x2b8611485931965 0x185c15c800913c2 0x36424b8cb914d6 0x36630b8cb10662))) (q (q (w 0x36426b8c9710a1 0x32bc1508cb5030e 0x315435740d98fea 0x1cf464c873d02f6) (w 0x36606780d90feb 0x322a535c55506e1 0x8a45cb859313c2 0x184430782410ba2)) (q (w 0xcb440f8cb113f2 0x322e30b834d02c6 0x184464bc4b10955 0x34c6438b970482) (w 0x207c099814d01ae 0x282c30b832f065a 0x532657c47b0732 0x1d1a659c00d0016)))) (q (q (q (w 0xd640b9827b0212 0x33c0998cb31952 0xd2c19b83991416 0x1e8e3d188b0996b) (w 0x2408980f10259 0x15543d182290006 0x17d42e8860709f6 0x2e5c01e85f3122a)) (q (w 0x32bc1a58cb5066a 0x11ec1cc8a0b0c2e 0x32be477873c9163 0x282c6438b971972) (w 0x35c0998cb1065a 0xcbc40f814d01a6 0x32e45704c878c2e 0x321c4f08caf0c2e))) (q (q (w 0x207c0998cb1065a 0x135a570c617065e 0xcd409988ef10a2 0x2f1c3794c878c2e) (w 0x321c5cb8ca911da 0xd1c1a58337019e 0x326439e4c87908e 0x61c4588ae1190e)) (q (w 0x16aa06cc0d91916 0xcc40ab824d0b06 0x18ca0abc34d0c2e 0xb140c781e50d62) (w 0x95c3eb82590102 0xc3c0ab81ff06b2 0x25920abc22d02aa 0x22c62f9824d8b92))))) (q (q (q (q (w 0x185c2cc8a8512dd 0x3164357496f869a 0x55c5ce85c495c3 0x321e04086b882af) (w 0xa6c44d815704ae 0x55e423896f019e 0x2d740fa88e70be1 0x22c408f82f502ae)) (q (w 0x364150817b108e 0xcb440f819882af 0xd340ab896f927a 0x55e06c884b0c2e) (w 0x86c2ca86530afd 0x12dc6504c8b8c2e 0x11ec4584ca18de6 0x1e8e4f487a2995f))) (q (q (w 0x132a4f4c3d10cd9 0x17245b8860f0b3a 0x249265ac6170b8a 0x2d745c68ca911ce) (w 0x32de17a82a1108e 0x125c65b834b1969 0x61c15088b1023e 0x2a0abc0d902ae)) (q (w 0x65c458c81f0696 0x47c50585f503ea 0x55c17882ef127a 0x36606c88471096) (w 0x12aa0abc1f11289 0x32d609b8945896e 0x5dc17f80810d75 0x224a65bc10905ca)))) (q (q (q (w 0x67a65ccb7105a2 0x198418483050462 0x12cc215885504b6 0x135c26d8359096a) (w 0x22f440a874904f2 0x1cfc37d87390d4e 0x32de15080cf196e 0x32da65dc6670705)) (q (w 0x1bd265bc0d902f6 0x5cc172813705fe 0x32fe1508cbd8212 0x330614982950e05) (w 0x32fc661ccb50dc1 0x1e6a65bc0d9196e 0x1aea65fc79d0b1a 0x239c3074cc598b2))) (q (q (w 0x121430b84d70962 0xd340678cc5198f 0xf1c2bf4cc982f6 0xf1c47e819a9997) (w 0x33362bd857f16b6 0x1bc2667ccb50de9 0xf1c4fd4cd1996a 0x95c5d1841500f6)) (q (w 0x1bca4fdc4d709b6 0x135c4fd84b704f6 0x2a842c68b5d11fa 0x14346678485056e) (w 0xe4427b87f293f7 0x1b9437584730b8e 0x136c25b84b50966 0x33323f9ccd109ae)))))) (q (q (q (q (q (w 0x2a844fd88930646 0x185c66784850fe6 0xadc15080cf07de 0xa8465b8cc90566) (w 0x302465f4aa181b2 0x1d1a604c5830d76 0x21e426d86a7085e 0x163444d8c09090a)) (q (w 0x207c12082290abe 0x58c1a68611065a 0x58e067861702f6 0x302643c8c6d02ed) (w 0x18a2651cca306b5 0xb0c31943418682 0xd5c65e827504e2 0x1bac17f88790bd2))) (q (q (w 0x32de24289330db6 0x121465b88ed0dc1 0x32de067830f199e 0x58e55080d902c6) (w 0x2d6630b834b16b1 0x32f630b82231995 0x11d2645c34b1915 0x3314664c4850fc6)) (q (w 0x11d2662c0cf02f6 0x33246674ccb890a 0x3645508163198a 0x33c0bd8ae082c7) (w 0x183c50a86f89543 0x14f425885c90b9a 0x4044cb84ab0b8a 0x33c150861702e6)))) (q (q (q (w 0x1ba43af87090eee 0x331641e8c7f107a 0x58c3c087f51542 0x196206cc0d9019e) (w 0xa542dc4163884a 0x2e5c2bd47f58aa2 0x275a550c61716b6 0x133a4ebc6170696)) (q (w 0x185c63240d981b2 0x33261a58b5498cb 0x302c3fa4ccd8c2e 0x334663288928feb) (w 0x334e35d82ff0d4d 0x185c2f4888509ad 0x33562aa89b2910b 0x2c66bc19705dd))) (q (q (w 0x43c5e44cd9800e 0x33443814bc9908e 0x32c630b8cb1065e 0xdb41b784cb101d) (w 0xd2c6584cd18c2e 0x88c18b4cdb834e 0x27f266ec6170662 0x9ec2d74cdf8c2e)) (q (w 0x338e049899699c3 0x11b441d4ce58de6 0x33a630d868699cf 0x26ee30b83451375) (w 0x33ae3818b970669 0xc2418282310c65 0x9e442a835904b6 0x16645d34ced8e92))))) (q (q (q (q (w 0x131a605c7791816 0x11342654cef93c6 0xa4c2e884cb8b76 0x185c66685a30b32) (w 0x2e5c659833499e3 0xd2c6784cf38c2e 0x33d64cb86e099e3 0x132a67bca9702e9)) (q (w 0x168c2cc8ccd08d2 0x97a265c2930c2e 0xd5a2d1c191031e 0x6d412f4cf985fe) (w 0x741fe4cfb83fe 0xa5441f82f499fb 0x4243da86a8907f 0x22f606788bd0102))) (q (q (w 0x22f43f2895b0e6d 0x1b8a67fc0d9117b 0x12dc6424d01996a 0x321668089870286) (w 0x1cf4680c7db0e9d 0x5ec642cc851a07 0x198a67fc0d919fe 0x3cc4ee4947928e)) (q (w 0x9e40408d0582ee 0x33c67f86a91a0f 0x24e43714d0981b2 0x34240bd8d0b9572) (w 0x9e46824d0981b2 0x96418885c49a1b 0x17242e98b07036a 0x185c1ac83370c1e)))) (q (q (q (w 0x2e641a887029a1f 0x153c2a885431226 0x185c2fa85f31416 0xa841904b99908e) (w 0x2e6408f8d1185e2 0x343c137889904a6 0x33c0a189870962 0x33fc06c81870fca)) (q (w 0x81c190411f9a12 0x244c37882a11133 0x111c6548c211192 0x343c137827b0de6) (w 0x50c4c384b1096e 0x33c08f817b1733 0x133c6848cff01b2 0x2d561a88b54823f))) (q (q (w 0x282a687cd070d5d 0x16ec605859713c2 0x9bc531827b0efe 0x5ec374833d06b2) (w 0x33fc42380cf1a1e 0x344e06c811f0e9e 0x5d2686cd0d0d5d 0x5ec3748d15826a)) (q (w 0x344c3b480931a1a 0x47c3a78cff019e 0x2f4c35d411f81b2 0x1a8435888049a1b) (w 0x22ec21483090d56 0x343424284db0bd2 0xce419d860f0b92 0x12d42588617066e)))))))) (q (q (q (q (q (q (q (w 0x32fa686c9870966 0x2f12689c6bb0f5e 0x6d435586a10d62 0x41c08082f517a6) (w 0x17a40b9830901e6 0x18442e48d13090a 0xcdc19c8d0d0c1e 0x50c4c384b106b2)) (q (w 0xce450a4d0d8c2e 0x1f94129853d063e 0x1ac40a181730202 0x343413c86ab0d42) (w 0xd6c29e89c28d57 0x40419c833b0fca 0x1b6c37a817306b2 0x261c25b86e50dd6))) (q (q (w 0xd4c18f49c38286 0x1bc429682070bd6 0x12142238c211776 0x261c25b86f50de6) (w 0x270c137827b0286 0x33c68486ab02f6 0x2fba08fc11f19fe 0x1abc0bd86e9067a)) (q (w 0x47c3a7814317a6 0x36667f80d9019e 0x47e19b83531109 0x96a06cc0d9099d) (w 0x308437849c3862a 0x140c2f24cff8de6 0xcec0cf4d098a0e 0x343633083050612)))) (q (q (q (w 0x2e9a689ca0b160d 0x18321b1cc0b06c6 0x27844898597059a 0xd8c2e98a0b17ce) (w 0xd8e30b87f5088e 0x19323fac41507f1 0x79412c464d8e7e 0x7fc162830d1817)) (q (w 0x185c19b833106b6 0x1ce44f3864f06b2 0x4cc08481070df6 0x5d413c85db1a2f) (w 0x3466040811502ee 0x5cc0998c73065d 0x346435381090c2e 0x183a639c34d019e))) (q (q (w 0x3cc25882f1049a 0x346630b81730956 0x4cc0b88ca5065d 0xcc2652c6171a32) (w 0x3cc09982f519f6 0x185c652817702ea 0x31ce0678c73069a 0x315439f86fb19d9)) (q (w 0x32960408155061e 0x121417f834d1109 0x221665286a70d76 0x331a652c0cf1a0e) (w 0x1aec1a68d19134e 0x185c6398885194a 0x315467a4885819e 0x315644280cf0102))))) (q (q (q (q (w 0x33c62a8c9d0d4d 0x256c39d4c55910a 0x327668380ce98e7 0x315464e8cb50d3d) (w 0xcdc3e84885910a 0x185c1ac817304b2 0x31560df827b0fa3 0x327623d84d30539)) (q (w 0x12ac26c813d02c5 0x1cfc0b1c47d0906 0x315423a87390df6 0x1702652c087011a) (w 0x160c2e487d10a26 0x315442886110c1e 0x9ec30b8ca50962 0x120c47b451382ee))) (q (q (w 0x12d4259866310a3 0x21c0b886270956 0x1bec39f81070202 0x5d247bc1090e72) (w 0x9ec28988f71a2e 0x294a289c5db022a 0xd341974a538526 0x5cc09982e90542)) (q (w 0x32960df8c558c2e 0x4cc663c9bb0be5 0x33b623a84ab08f6 0x33b667684b113f1) (w 0x111c6548a531452 0x144c03d8ca50e8e 0x28844fc4ca582ee 0x127c01a838d081a)))) (q (q (q (w 0x28a4072812b024e 0x33ee223874114a6 0x2eec15e8c6518cd 0x279c1378a150b76) (w 0x1cfc08385db1a2e 0x1d1c22387390df6 0x1bf40a481750212 0x1d1c6548cfb00f6)) (q (w 0x144c65280f30212 0xd0a289c1150a22 0xbe4328867d0a7e 0x328c0db8c690c36) (w 0x1f441ac813d031e 0x21c046830f02e6 0x5542ed81b784f6 0xc32328c0cf0a26))) (q (q (w 0x1f5c32782c503ca 0x5cc3e8835913ce 0x1bec39c830d84f6 0x2342ed81150ca2) (w 0x3354381464f819e 0x282c2fa85f3079a 0x136423d8483086a 0x5a2328c84709ae)) (q (w 0x194425889f918e2 0xcdc1a1832f045a 0xd6417c86550cde 0x31b465189e70c36) (w 0x4f46348c55031e 0xc3c30b81730266 0x21c0468155015e 0x33b45ad4343819e)))))) (q (q (q (q (q (w 0x111c6548b9b14a6 0x193c1a187470e86 0x5dc067851300f6 0x236c2b684f88687) (w 0x24dc5298b5b17ce 0x1d1c2238ca91736 0x1d0c30b807b11ee 0x193e06785130212)) (q (w 0xb140f282310c99 0xd641ad825d04b6 0x111c464464d8df6 0x1934137827b0e8e) (w 0xd0c08487430c9e 0x176c06781150a26 0x17cc1f489e08687 0xd144dd816902ca))) (q (q (w 0x320c5e1434581ca 0x33a1f4c1090fa2 0x6da289c1090fa2 0x144c0df88ef026e) (w 0x4242ed80cf04f6 0x1b6c29e83e8836f 0x4dc09e86e50dd6 0x2f9a289c0cf11de)) (q (w 0x24dc5e88b5b0ba6 0x1bbc2238ca91736 0x6fc4778137152e 0x33c06c81b70a26) (w 0x256c0dbccc300f6 0x33d444280d90686 0x3644428343036e 0x6fc1c18478836f)))) (q (q (q (w 0x279c31383e90cd2 0x2340848173027a 0x1c743c78767010e 0x33c54784850906) (w 0x11d21a1c10902ee 0xe5c33186270202 0x12cc30785c90bca 0x135c26d84b1096a)) (q (w 0x21c1a683e98c2e 0x1bec39f80cf011a 0x5041f445138e72 0x19360bb810702ea) (w 0x20543a48513069a 0xd0c39f86fb0e72 0x30241734343836e 0x13641e784ac8a27))) (q (q (w 0xd0c65b464f896a 0x2f20dbc4cf036e 0x4bc03889e10876 0x211c01a810f1792) (w 0xd3468c4343813a 0x5c468c46518266 0x195c0c68679061a 0x131a186c08d05b2)) (q (w 0x8640b581f70882 0xcc4067830d00da 0xc3603d8617069a 0x111c6548a530e05) (w 0x176c03d830d0cab 0x185c19782b3108e 0x33c08a8c49069a 0xd0c30b833103fe))))) (q (q (q (q (w 0xc36328884b069a 0x135c0b98caf0fc5 0x10545e881f68cd3 0xcdc64e861109b6) (w 0x9ec2d0861706b2 0x19a433ec4b1019e 0x53402c80990266 0x32a400547d19096)) (q (w 0x12c44fc87d919e2 0x4cc0a686690fa2 0x1f46423884b01b2 0x135c19b8caf065d) (w 0x2d4247bc61706b2 0x184433e8c6500b6 0x341419b807b0662 0x33c13d861706b2))) (q (q (w 0x33c13d88f70962 0x232465789128cfb 0x9bc26b84471952 0x19a633488f7152e) (w 0x27e46788ca91749 0x19f433484b10fb2 0x19a63e8884701b2 0x19a233ec2190661)) (q (w 0x6dc44280d9061a 0x2740ec8aa6861b 0x2822334c035021e 0x1c40b547d18c2e) (w 0x26ee50a8c2a91ef 0x3464326817108e9 0x195c0c68665090a 0x111c05e418d8d1e)))) (q (q (q (w 0xd34036809919ba 0xf447e82b7031a 0xd346588cdb065e 0x63630b86510fa2) (w 0x207a328c0031699 0x195e6598b5d068e 0x11043e281dd1895 0x132c4498bd10806)) (q (w 0x6b4645834b09f2 0x194409986170cae 0x2e1a265c09919a2 0x14a419284fb0b02) (w 0x100c0f881f905de 0xf405e80bb088e 0x16403384cb0352 0x212c0a6809900ca))) (q (q (w 0x6dc186818d0c2e 0x15ea201c0d9110a 0x119c41d44cb8436 0x43c49e812f024e) (w 0x32d43404657806a 0x2c5ae8b908ccb 0x3cc44e87f28fa3 0x1fce6678ccb090a)) (q (w 0x32f411189fb0669 0x212c32b86650fe6 0x6360c680cf0c2e 0x63232bc70319e5) (w 0x221406c830d0806 0x5920c6c4cf036e 0x185c1a48331047e 0x185c1a4867c836f))))))) (q (q (q (q (q (q (w 0x1c0068bb4861b 0x100e1f784ce8693 0x140a9418d831a 0x111c52946658006) (w 0x3400581528cfb 0x30461881248fe7 0x1c423d89e10876 0x10ec5e883ec824b)) (q (w 0x3840ae837115d6 0x4bc095803f01ce 0x19944088071024a 0x4cc4ac867d108e) (w 0x10ec04c81f6824b 0x3840ad89e102a6 0x32a401e8127025e 0x199440881250fe6))) (q (q (w 0x17542f94125908e 0x56e58f89e1007e 0x18320aec1430e6d 0x143c286880f02c2) (w 0x132430741618c2e 0x185c2e9834f02b6 0x22f40b0812502b7 0x2f40138112824b)) (q (w 0x131c4f0803f025e 0x38426384410992 0xd44038816502d6 0x1c0894161835e) (w 0xdc401f8555025e 0x27842fa85f30ba2 0x1ec4ad86fc8bab 0x17562ea807303ee)))) (q (q (q (w 0x2784263807302cd 0x3401e8131093e 0x266a2eac5d501c2 0x110421d837113c2) (w 0x2a643ed8a288dfb 0x56c37e85d51952 0x49645e812502c2 0x1d4c0b0c4b1130d)) (q (w 0x185c09285d5901e 0x1fce1a888f6824b 0x63406c8125099d 0x1cc4f08130824b) (w 0x3840068167007a 0x221602f89109023 0x1996332815315d6 0x244a3f0c0dd0fc1))) (q (q (w 0x211c61e85550e06 0x22f607381669127 0xeb448982eb025d 0x17cc2e88371187a) (w 0x23de42389e10bea 0xd4430b84c90c69 0x1ebe13c87ae93f7 0x69c4fd88f7160d)) (q (w 0x224c4d948f7835a 0x278450585f50be6 0x7d45834893908e 0xaec63f4a098bea) (w 0x2c2a3f0c7e10266 0x294e30b80e5069e 0x2c1c0058007032d 0x3362553c8471412))))) (q (q (q (q (w 0x4745334b1f8e06 0x23f40d0806f02ce 0x13244238aa7163e 0xbd40f9812680df) (w 0x1bc070810d001a 0x132452987e1023b 0x23f642388f71126 0x13243f0881100dd)) (q (w 0x23dc423815b1126 0x4940c680d911fa 0x4960cd8cd680df 0x321208ec8470239) (w 0x265a0adc18d00de 0x1f8635486e30102 0x204619e8d070d3d 0x20445de89630d3d))) (q (q (w 0x342a408c0cf0fc2 0x133c06788111732 0x1be0c6806f02b6 0x1d6c08482ff0a25) (w 0x94c18f415b8e6e 0x21c1f4833706b2 0x50c0b9810702ea 0x1bec39c88150e92)) (q (w 0x33c0ad87db0e7e 0xfa625a880482b7 0x204632e86730869 0xc2417a81b51789) (w 0x1d2c37f835b060a 0x3cc06783590ea2 0x121423a8101020e 0xd3c29e864c91fb)))) (q (q (q (w 0x135c15e8ab9142a 0x20fc2dd85991532 0x9e43ac86a9088e 0x40447e826f04f6) (w 0x1d6c242847501e6 0x33c37f874b0ea2 0x9644358cbe8c9b 0x160c0f781e50b56)) (q (w 0xce41ad8611106e 0x185c1ac83370676 0x21ac3cd48fd819e 0xb6408a88fc94a7) (w 0x1f9247ec9870962 0xc7c0808339188e 0x32fc435814302e6 0x9ec3ce84470b76))) (q (q (w 0x1e3c38e88fd04de 0x23f606786ab0ece 0x1c0c01e81f10185 0xbc417a8bd105a2) (w 0xd6419b860f0c22 0xc7a533c617101e 0x1ec5338253023e 0x12c407984150fca)) (q (w 0x50c4c3847509b6 0x193435588fd090a 0x1bc0ad80cf01b2 0x3244312406f831a) (w 0x3cc083810105ea 0x5ca08fc17502ee 0x1bc267415b8202 0x1e2c3b28c6280df)))))) (q (q (q (q (q (w 0x129c1fc418d84f6 0x151c2de464d89b2 0x1aae64183568a8f 0x67a47ec33d0d3d) (w 0xbec16281bf0a7e 0x195417285410efe 0xcbc34181ff0542 0x279c35783450662)) (q (w 0x2040468133107a 0x185c0bb817300f6 0x1d7c3848777019e 0x1cf419b87810ef2) (w 0x133c06c873d0212 0x1b40fb434580de 0xd0c385814b061a 0x12c4533430d9096))) (q (q (w 0x20f40b984ab01e6 0x9ec12b807b061a 0x1abc1b186fd0efe 0x1bc3bc80d918b2) (w 0x1e042678345019e 0x279c355425780de 0x5dc0b98359011a 0x1d7c3848777019e)) (q (w 0x1bc39e82570212 0xd8c5e3877e861b 0x95c3bc80cf15c2 0x133c186806f0f02) (w 0xc3613d887884af 0x1cf440b81090a25 0x33a1a1c5db00de 0x1bc12b83431a1e)))) (q (q (q (w 0x14f44f3815a868b 0x2b7c0e34363811a 0x18fc0cf82390462 0xc141848d0506c6) (w 0x71e16c827b0fae 0x2eea289c61712dd 0x2e9c26382950aa6 0x17142e48b570c1e)) (q (w 0x185c42585130542 0x14fe26785db0ef2 0x14fc15982d505ad 0x1ddc19b81c70efe) (w 0xb5e067875f0e12 0xc140cf8363023d 0xd641ab827104ea 0x1c243bb80cf05ae))) (q (q (w 0xd0c1a28cc50ebe 0x18ca08fc06f04ae 0x47c68042578472 0x199216bc06f0e7a) (w 0x2e9c08e8a49039e 0xb541f283eb160e 0xd94264860f0c22 0x47630b88f71126)) (q (w 0x71e13d81c706b1 0x4ac09383ab098d 0x2e9c16a80e50c1e 0x1dfc223867d107e) (w 0x1f94357807b038e 0x1e040b980f317a6 0x33c06c8617023a 0x1de43af87090eee))))) (q (q (q (q (w 0x1bc08f874f0286 0x1bc64c80d985ae 0x4745f7873c823b 0x50c06c86e9067a) (w 0x366037811f0e9e 0x1d3c08ec14317dd 0x36419b806f023e 0x290a037c4cf05ae)) (q (w 0x185c65c40d98c2e 0x71e0da8258823f 0x189216ac37b0a39 0x313c37a42d7809a) (w 0x1cec17f87748687 0x28a417f8b48868b 0x1476073813086c7 0x2c003800d0d01))) (q (q (w 0xd441a78a988a7f 0x154e24188f28a83 0x2c003800d0cf1 0x199625986628cab) (w 0x170233ec6171565 0x58c26b4681973a 0x1aae0da8aaa82c7 0x248237ec48508e5)) (q (w 0x165c49b4893840e 0x23de25b88d491e7 0x24860a083bd095d 0x7e44b7c23b172d) (w 0x1d5c47b86e29487 0x29260df8b2891ef 0x299e3b889d50f25 0x255a553c4f71695)))) (q (q (q (w 0x2f4c35b4957876e 0x2f4c3564aab8eae 0x1d645b2875a95c3 0x81c3cc4b4d8eaa) (w 0x24c12d4b878eb2 0x2c7e0068b1e9733 0xbd25cec0930e99 0x265c3714ba583e2)) (q (w 0x2cc45cb4bb58fca 0x2cc65ad861701b2 0xbbc49e810d032d 0x10e42dd4bbb85e2) (w 0xcbc40f814c977b 0x2f4624389669793 0x1e5232ac78d0ca9 0x310c3ac4c0986f6))) (q (q (w 0xd2635983489857 0x1b4a61eca8902ed 0x11ac0774c49890e 0x5da625c16502d6) (w 0x1f7e26d84150fbe 0x1aa2112c58d0449 0x5dc0b980810286 0x2b86570874c989f)) (q (w 0x2d7a62aca8d0ee5 0x2e725afc00b000e 0x31660bb81730286 0x17aa405c80b1599) (w 0x71c1774acd8a5e 0x230e08688c2838f 0x2c1a631c03103b9 0x244a59ac913166a)))))))))) (q (q (q (q (w 0x70412c4c718aa2 0x14fe376853e98ff 0x1b1a641c4870dad 0x121c35e4c85890e) (w 0x22a61ee88a89917 0x2f2a5a8c24b16a1 0xd342a04bcb831e 0x2b662878ad88a83)) (q (w 0x2102112c5f70449 0x17e44274841966e 0x2d5e0d68b56909f 0x2d824ffc19113fd) (w 0x5ec5234b618322 0xa8e0c982a2948f 0x300a229c1af08a5 0xda45864c03835e))) (q (q (w 0x28260d48a08961b 0x300a229c29308a5 0xd742394c0386a2 0x32460cd833486bb) (w 0x8a264cc241172d 0x189c5a04c9d8476 0x13c449884a49683 0x12fc60884ec9947)) (q (w 0x273624a89cc897f 0x108c5454c1189da 0x32be24586d4994b 0x2cfa658c2b70335) (w 0x12143a74cb783aa 0x28960008a249973 0x201265ecad1019d 0x27fa402c5330a62)))) (q (q (q (w 0x9842074cbf80aa 0x30fe0d48c3e9987 0x1842662c1c905dd 0x25744894ccb901a) (w 0x2b6e56d826692bb 0x2e9e5a48485174d 0x33463ce84850efd 0x32da66accb90eb5)) (q (w 0x7245824cb7987e 0x2f8604b8be099af 0x96266cc30b0fad 0x10546374cdb84f6) (w 0xcc41a587d098df 0x8643e84cdd8bf2 0x107c3f647d199ba 0x160c3094cdd84f6))) (q (q (w 0x12c419b861395be 0x1ef426b83590b92 0x1b4a676c5f904f6 0x33b60678ced19b2) (w 0x33b265accb50ddd 0x2e3a676c4d115f6 0xcc419782230432 0x33c61b82198bf2)) (w 0x171f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(55,123160269013145),(77,8670811983992216232071),(82,67103057766500568564629638),(84,113261375783055),(85,9150670557827942441133),(103,1425454),(104,65289816489413132611166344),(108,8670987650768647307402),(142,12281413691),(143,9150648032680161534131),(146,100615112966278),(162,14942159969718018203654),(167,12483526811),(168,1026944424327389391),(171,70126220951324129169359015),(173,213011),(174,102266795638811),(176,1810491),(177,279804675603069025608106328070),(197,72846045714492562034884760),(198,594226936700630129229778993158),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(217,194620672491619),(219,67404514305009850864844948),(224,2089335797133173826439968242941962),(225,10846928735012546469894),(226,10847144907794660253702),(227,824256591565283370),(237,100067437764751),(238,1035923583082487942),(239,1035927981128999046),(243,1126036810805772469),(251,594274089419844137426158207116),(256,265738769448411174),(257,2170465435547780508135207559380998),(260,481917598876090382),(262,10994520702001000833034),(263,10994736874783114616842),(264,2150183023526277184971203076702218),(268,74962256100041935981592715),(274,8892389113697733558444),(275,1053944579064430763),(276,1053937981860438154),(277,1053944578930204810),(294,2007219),(299,269901153960467280018316476444),(315,544997684566941737),(323,2271877479334687806636249575604240),(324,788225053955334286),(333,131953275027600),(334,1121515062055010352),(337,2028404386284037923462673126735878),(340,265742617134940179),(344,11289668611578937106450),(346,102266863665299),(348,100067639189650),(349,102266662445202),(362,56631426146342),(363,122406174399872410482499590),(377,1067478470241165512),(384,66524144779289),(390,66528037232687),(395,74962256307208068865097900),(416,123616354679158742280585245),(417,1116992773615460380),(418,1117005969499996217),(420,810742502202146832),(430,720963),(431,247613398214211335395356065798),(433,9150404814659709632569),(442,1121526064352821429),(443,544997683829080120),(446,1126034063167815853),(449,12027736546106405347334),(450,8523422706478744199367),(458,108807751488354105707266086),(460,16711983320),(465,16711819465),(479,1663002),(480,8670969628123868012742),(489,152464280833507669327833401870289446699042),(499,9003092100536308555948),(500,16617317571325240029249762260622311458),(504,132506990485703),(513,15034212431),(517,8191291231262544814215),(536,2271877492634163252127011237855298),(553,1121528812594897041),(584,8264979098123574673466),(592,136354476007629),(604,13282196222757367775281),(607,68010268667061703579771020),(609,75264044999740253589995677),(611,125359158263965),(613,9224435015574619644077),(618,3691200537),(636,1917155),(637,1884387),(638,130307833077937),(649,8228094636421025251474),(654,7969952794534623781000),(656,1049465720126496918),(668,1010195646232350740450671951938),(669,132506990485680),(670,14942159963120948363279),(671,810742502202245148),(672,103915124400186),(674,999913480378236954),(675,1085494517749383337),(681,6510207049),(683,1117024664621465800),(684,1080992019110232232),(685,1117020816129196200),(686,1117024664621220008),(688,1663068),(697,16846184619),(702,1062978720112394410),(708,7969754636150751019153),(709,1639371844329504812),(719,1080994218401956012),(721,3154403342),(729,1126029664449683595),(743,1675405039931916340),(746,16779092154),(748,136355885252788),(750,66527500714073),(772,136904030486717),(777,619043772235100765519405178927),(781,14351864145614343323654),(782,8486502186836680622214),(783,14499438098204019736582),(784,14647012050793696149510),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(788,15089887040847405711394),(789,3186959),(791,14499591230488700059682),(792,14647165183078376472610),(793,247606446115881701997610811420),(794,1126020866880536749),(795,262474119626483820735846744098),(796,8228094636420488282251),(797,3186983),(800,3186987),(801,2150183021712667094620374800023562),(803,1121521666038005960),(805,19441987887311658655405553198144315410),(806,436893149621870606),(807,6510190618),(808,10470252679),(809,9224286370945775779996),(810,1080962878159519856),(811,68916999808162835327156380),(812,2028448957264014187361744988487686),(813,3187015),(814,14647165200672710262850),(815,8486502192334641946826),(816,14942313105852063088706),(817,15052993570294320398402),(818,123314123386407213976846402),(820,8523328107792261324935),(821,619045284130452271168168231112),(822,262466865186225991416331452422),(824,75264044999740254194360480),(827,1035908187906162790),(828,1080944184179867760),(830,1058470172212813997),(831,1040455772629557383),(832,16710967394),(836,127008761258150),(839,1116972981198831736),(840,9224218816399394660499),(843,1053922586415644778),(844,14942407690241203339330),(845,16712007797),(849,5302206534),(850,999913480378237020),(853,127008760193063),(864,810742502202212376),(865,1630296),(878,58830784954447),(879,9187505493132355174560),(891,9150643531831796465864),(892,1548336),(894,8120967238),(896,837749804301860922),(897,1026919683100868776),(899,927840490828922958),(901,1008886590141939808),(903,483353),(905,131953073455164),(907,3959881757),(909,1085489020191482032),(911,1085489570551292105),(913,1126034063033598157),(914,72846340947973834312122568),(916,1053968762011246606),(917,9187564041576375787727),(918,9187505493132019638479),(919,117570471193480834744139782),(920,9187582063123053093072),(921,75567051289951501815513293),(962,1035926881885814886),(975,110016419026530653463511084),(976,95667176218673),(977,71032804635587153480974523),(978,6980165699),(979,6980165667),(980,125359158403281),(981,999912930287362190),(982,2454431560583041301546289728946210),(983,58827831894033),(984,9150621011627119288416),(985,9150666047626010296409),(986,483350),(987,136351925075990),(988,7583760401),(989,123157785346075),(990,544999334170386520),(991,126456320278555),(992,8855473062466563088465),(993,1035907085977903119),(994,74962256293719262832951494),(995,68916963049800271264268430),(996,1026937277300465809),(997,1058448728514674830),(998,269902968788123804504984715298),(999,463901001410535466),(1000,8412557571358463312011),(1001,100617059221639),(1002,100617059246215),(1003,7583760431),(1004,1080949679992873053),(1005,483383),(1006,1080949679992578107),(1007,999912923240005654),(1008,837755302262030383),(1009,12282380311),(1010,483342),(1011,4868362681491353118093168675512459),(1012,481917598943272974),(1013,4464621021529240969264),(1014,544997683829014576),(1015,8302034746099316695182),(1016,66524144877606),(1017,8117346603139205382289),(1018,114904267309070),(1019,132506923630800),(1020,2028478670243140771177216585777168),(1021,1044962122311065775),(1022,136904768757913),(1023,1126032413766205642),(1024,1085491219751624864),(1025,8892344075504450085024),(1026,18777475348516194467834805788690710562),(1027,1026944424595808416),(1028,8301854576272678174774),(1029,9224471047120954556593),(1030,125359426871496),(1031,16779092188),(1032,2271877489007275099306782794203152),(1033,1040432131183337622),(1034,1117015865104736310),(1035,1117015865104793657),(1036,14315123807345938333762),(1037,16779092156),(1038,1818811),(1039,1004406083547447435),(1040,103366643761306),(1041,824241204979908742),(1042,1062974320186712239),(1043,32989308706842),(1044,16779059407),(1045,1121528813467713752),(1046,1044962120432017583),(1047,1040432130981970062),(1048,1035930179346415677),(1049,842269348726947979),(1050,544997684231585830),(1051,614054529363309102598229131288),(1052,1053965465020031072),(1053,116560246309013),(1054,123155772080155),(1055,8892267492867153510545),(1056,9150670557827942449320),(1057,134702658117778),(1058,1035913683047768091),(1059,2040037),(1060,102816619348115),(1061,102816619372691),(1062,132505715417264),(1063,8633918497494601515146),(1064,7584096329),(1065,8523395675534191083655),(1066,3758481425),(1067,8634076139426088599690),(1068,999912930018443345),(1069,1085492869623087313),(1070,2028404384168011861222355525255174),(1071,8191291231259122057351),(1072,58830784905258),(1073,8633913992245169733770),(1074,32439351566358),(1075,1548344),(1076,136351656902713),(1077,9150422825756194070571),(1078,606267),(1079,1085492868750647503),(1080,32439284351002),(1081,75566128632955950789484595),(1082,1126029114626760843),(1083,1126029114626662539),(1084,8120623152),(1085,132506923581610),(1086,137455329837117),(1087,132506923532469),(1088,6577152055),(1089,136355885293748),(1090,569515289851756770772730863750),(1091,137454792966325),(1092,103915594293390),(1093,96218677321870),(1094,137455329837165),(1095,8892330556458223648903),(1096,1085497268072218825),(1097,58827831918639),(1098,1085491220020134095),(1099,8486398587000606474374),(1100,481917599077490714),(1101,131951059410991),(1102,12282150963),(1103,1026942225639637192),(1104,1080963428250878096),(1105,74962293209726508034818248),(1106,1103507267595632840),(1107,134704738697353),(1108,128657693171867),(1109,1121521666642092236),(1110,100616455241779),(1111,1085491219147604166),(1112,68916999808162835729809547),(1113,1126034609567867034),(1114,1013431976714641568),(1115,1085496718115152076),(1116,119310837670022),(1117,62128917250065),(1118,66498779112442267255906444),(1119,8154384215269987958920),(1120,213017),(1121,100617461899411),(1122,2454419176951112886143465881403426),(1123,127007620407462),(1124,1121528813870252208),(1125,6174621755),(1126,1026944424662892697),(1127,132502963167313),(1128,1085481867526471705),(1129,6174621725),(1130,58830046748701),(1131,69823878608786598065922194),(1132,8892375597952793968813),(1133,1126034609567867050),(1134,5301813265),(1135,3959660566),(1136,5301985306),(1137,66527433523225),(1138,1126029114627186893),(1139,2007090),(1140,1126002722589589565),(1141,508966138500882511),(1142,6510280733),(1143,450586),(1144,1085494518957400233),(1145,1121528813870252237),(1146,1035925232752582790),(1147,8633913981795178242106),(1148,9224218816400803971211),(1149,7181295675),(1150,702640710801121296),(1151,544997684231815238),(1152,14026547292),(1153,9187577559523492823249),(1154,5906153527),(1155,114906549289064),(1156,999913480378728583),(1157,8191286724910715617415),(1158,1085491219147604103),(1159,8486502187386772472008),(1160,69520909405732027682111622),(1161,1035928531555958952),(1162,136904701575337),(1163,1121523315976364201),(1164,1044962122311254216),(1165,1044962121035997319),(1166,8486475161390424465556),(1167,8191291231262276378759),(1168,876555),(1169,8671005664617535496397),(1170,1121530463741853863),(1171,58830852251718),(1172,8120664089),(1173,3758546994),(1174,9224435015574619799756),(1175,62871706699349633019265160),(1176,1013431976244936864),(1177,450589),(1178,508963389251903562),(1179,1121528814205984976),(1180,753693),(1181,5301985305),(1182,12282380423),(1183,74962293182703809416765640),(1184,8634076139976448901318),(1185,9224471047120954818764),(1186,6509797402),(1187,247613398103517356855681728522),(1188,164715443065075300034506961113725666656290),(1189,8892344075504718160017),(1190,1013431975707648145),(1191,1450044),(1192,1450040),(1193,132506990542904),(1194,122105972384090723415695394),(1195,62129588264977),(1196,1171482),(1197,450574),(1198,1035928531555983534),(1199,69521425919072440157798539),(1200,70730646949643193492799688),(1201,6510043165),(1202,1466484),(1203,720921),(1204,991257),(1205,72846451628440476330991822),(1206,130299712045136),(1207,1026919682966642856),(1208,1126036262123962580),(1209,9224435011725188202684),(1210,16711876706),(1211,1237018),(1212,9224435015574619922637),(1213,1171515),(1214,5906030617),(1215,792729753094414482),(1216,12281339927),(1217,62128917282895),(1218,1777689),(1219,753723),(1220,136905372786904),(1221,66528238559257),(1222,30226244899195719585644571),(1223,2007138),(1224,9224457533572756660429),(1225,9224457533572756652236),(1226,247613398214211335395356106758),(1227,237582),(1228,204517216632916),(1229,16711876821),(1230,16711950549),(1231,2068998919981883390543564107759622),(1232,1269782),(1233,1237006),(1234,9187564043226314293448),(1235,1126003273485410331),(1236,137454792966261),(1237,7181402191),(1238,110016382137542807137108011),(1239,1085494518957547718),(1240,51132592922694),(1241,1121531012692148424),(1242,1468229559522017352),(1243,1008927826257715356),(1244,1126036262123962585),(1245,122105972343531937550663714),(1246,15234662450),(1247,15772401851),(1248,5302083601),(1249,2250768515762013560846),(1250,7674566190327676338225),(1251,9224214310052061986962),(1252,96768767647759),(1253,1058449279075721355),(1254,596756016009306079611753595033),(1255,14315123789751940145186),(1256,573447),(1257,247613398214211335395356106770),(1258,6912933967),(1259,1058468520529338522),(1260,194621343613030),(1261,62129386938385),(1262,824241198402494478),(1263,1044962122311344334),(1264,1121521666105114777),(1265,136905372664009),(1266,136904701575369),(1267,1823994135250690054),(1268,262471398731836522570574807046),(1269,62128917250127),(1270,1026944424931295389),(1271,68917073752784910748811421),(1272,134156593750236),(1273,16712007861),(1274,129207381745837),(1275,1126034062026694837),(1276,136903963140277),(1277,122609305231517),(1278,9224218816401273946282),(1279,247605539200129040543652315146),(1280,7785504871),(1281,5301780497),(1282,842273746773524627),(1283,123709353738286),(1284,1121515066954801321),(1285,16711876789),(1286,129207381631133),(1287,3959857177),(1288,1925342),(1289,136905372663977),(1290,14905419600110645796898),(1291,1126002723327918234),(1292,8191291231262544846987),(1293,15089945614031377539106),(1294,544992186337779753),(1295,3959816221),(1296,1026942225639629000),(1297,8670969628123867496587),(1298,1338782651207984607975840436797446),(1299,999913480378695739),(1300,819754099772031030),(1301,1126036262459506893),(1302,1126002722589614234),(1303,792729752825897095),(1304,127558851780679),(1305,1085463728873414798),(1306,1058449279075868826),(1307,1085463729074946190),(1308,8191286724913870004363),(1309,8486322025257252274310),(1310,1126034062026645683),(1311,262466865186225991416331493382),(1312,129757137567931),(1313,1049464069583937707),(1314,8302034753246746378385),(1315,8412728721337704718481),(1316,481942341645951023),(1317,1049465169229701263),(1318,1040428282691272873),(1319,1126003273486385299),(1320,1085497266528559277),(1321,9150639005139001606187),(1322,576949579732901759349121204358),(1323,98416425255046),(1324,16616688737389691836617105506075492358),(1325,127005875363990),(1326,788210208669253766),(1327,32439351566374),(1328,8892339564757392293904),(1329,8265082711149895884847),(1330,75565464550169296037666867),(1331,1053968770467184728),(1332,69520097640890996886749318),(1333,9187528012779088347305),(1334,7785111607),(1335,15369764953),(1336,1040455770549117063),(1337,1121528813870399654),(1338,564568668182836511250916311197),(1339,564568668182818492454092210336),(1340,8634121188615428358312),(1341,128108541304966),(1342,103916332572838),(1343,126458401448070),(1344,15772426447),(1345,63778855903282),(1346,1121528814205788361),(1347,1126029114627170474),(1348,113259361722383),(1349,56630218186766),(1350,5301985302),(1351,720951),(1352,927843788289327131),(1353,1080966175620202523),(1354,9224457533572756381866),(1355,131951865233435),(1356,837768498281513018),(1357,8412526042313250930856),(1358,9224218816400871252138),(1359,9224218816400871252141),(1360,71335294353921087464898728),(1361,1117022462577959092),(1362,1126002723126616218),(1363,58830784946218),(1364,1040455772562309254),(1365,1053944577050624047),(1366,9224214310052733231274),(1367,6862977020473640075402),(1368,1117025214175502509),(1369,1126029114627023021),(1370,129207784300717),(1371,9224214306203972616334),(1372,1008908581582118970),(1373,132506923630768),(1374,58829241442374),(1375,58829241442318),(1376,8670987641421523443850),(1377,75564763573894499974332550),(1378,1008919572671488015),(1379,1035927977034801206),(1380,9224430507025579335855),(1381,15504023758),(1382,544997684231733304),(1383,1026944424327389329),(1384,127005875372207),(1385,100617126535334),(1386,1121528814205984944),(1387,9224457533572756398253),(1388,9039909001650465210507),(1389,8633913992795529773222),(1390,544997684567400496),(1391,544997684567400495),(1392,927843787484020783),(1393,72846193360510996046348500),(1394,1126034063436374204),(1395,486447590205251631),(1396,9187528014429429596364),(1397,111612913737874),(1398,1013423729169260689),(1399,1099008064873668765),(1400,58830784872486),(1401,1116994972370542650),(1402,1116992773347287094),(1403,1117024664621293736),(1404,123155503849561),(1405,136354475475033),(1406,1080994218401956011),(1407,1080981022584717456),(1408,134702456807590),(1409,1053965468308422745),(1410,96768768655499),(1411,102266863780006),(1412,73753330487613782400401580),(1413,619036517499519420876337610896),(1414,8892344075503443116185),(1415,1085491219280551951),(1416,128104850071694),(1417,8634076139426289926282),(1418,62129655382033),(1419,127558382452825),(1420,136904567423128),(1421,8855364996965891448886),(1422,918845935957803149),(1423,1026921332435419304),(1424,1103507266723184821),(1425,1085496714558021774),(1426,1582191371073917348503010435743750),(1427,18112759891526742782501747786997104674),(1428,58830852251686),(1429,153825742750172195952898288667683769876514),(1430,8744810635517526139046),(1431,130305752514731),(1432,71032620078056829302931594),(1433,137454725931214),(1434,8486340044054479618216),(1435,16175112368),(1436,614091105974070521880817033383),(1437,9187577558970112794791),(1438,9187577558970112794774),(1439,9150666051479267508390),(1440,20106946725781459927386819431772536838),(1441,14462490573459618586630),(1442,8191291231260732743815),(1443,564555066033151200969620537478),(1444,1116991675178483832),(1445,58830449401898),(1446,74962256289192566078259256),(1447,1058442681200779430),(1448,130302598029450),(1449,619042866131243591819385503887),(1450,1126032412759138461),(1451,1126036262459244717),(1452,1067475719784120493),(1453,124806650757288),(1454,8412557571359201657000),(1455,1026919682631073959),(1456,247606446115881703097323814922),(1457,544997684500291654),(1458,544999334170386488),(1459,62128917282833),(1460,109413689245831),(1461,8412557571358731862166),(1462,8412557571358731853959),(1463,18777373921608059924081185396179214370),(1464,134156257820859),(1465,1062978719843836074),(1466,8120377366),(1467,1013431422596300938),(1468,12282093703),(1469,7674777890850203615367),(1470,9187491977930661314694),(1471,824254950485901447),(1472,851276548451647627),(1473,100617260589203),(1474,846779546565165203),(1475,8855491099955487432747),(1476,2028374673607142817089751238328326),(1477,127005875388591),(1478,8523422685585472848022),(1479,614090801934632032067476611185),(1480,102816485359770),(1481,1053941280395296874),(1482,100617059377302),(1483,1026919682631098536),(1484,43433930907690),(1485,75264524642109965081100456),(1486,927843781712404495),(1487,1008919573410086987),(1488,8633913996085943459883),(1489,8264843986837359870045),(1490,100617193595030),(1491,9150593965844059193433),(1492,70729023428980979902242951),(1493,102265050841115),(1494,12483526683),(1495,102264782405655),(1496,12215058455),(1497,8634004068080235757582),(1498,12483526670),(1499,463901001410535438),(1500,1035928531287474227),(1501,100617260572810),(1502,1085497266461581488),(1503,43435675926575),(1504,56630151036975),(1505,3758546982),(1506,136123914136696357036982884273683326713862),(1507,7583793199),(1508,75566091820550744108662930),(1509,1819518574713471015),(1510,127005875363899),(1511,70730646769417284110114830),(1512,794649),(1513,3959808017),(1514,66526963687497),(1515,100616455266439),(1516,127005875183751),(1517,10847144907794660253719),(1518,16949685320931284596141119062757670946),(1519,8523395675534191108231),(1520,1058442681200550027),(1521,932341891634380939),(1522,14351864159359312551942),(1523,136905574195431),(1524,136905574064281),(1525,1085497267669303441),(1526,1013428677307007121),(1527,100609340956698),(1528,68917073752784907527233681),(1529,4027015223),(1530,91812912316438),(1531,96211294445594),(1532,96768768655375),(1533,792729753094307879),(1534,14351864157160289263626),(1535,8412728726838752960665),(1536,1085496718316142761),(1537,1126032409806348445),(1538,65288709594695068021751942),(1539,10884029392041627942946),(1540,1080990361922953287),(1541,256731570193645609),(1542,3959832605),(1543,616568194683299501421446242449),(1544,72846193360510996045889689),(1545,8412728729588269785233),(1546,6510215197),(1547,3691102215),(1548,2028404386283927211470834052063238),(1549,481918149437308975),(1550,9187582063122516156623),(1551,7852433434),(1552,132506923434160),(1553,66524413354022),(1554,1085495068646301872),(1555,8412728729588001734816),(1556,1126029113016328365),(1557,1080966172667142191),(1558,7181492274),(1559,75264044999740254395662496),(1560,14831853656),(1561,136905305669813),(1562,110016382146554955670323242),(1563,12684501039),(1564,102266863779879),(1565,544997684231667760),(1566,113259361722390),(1567,102266863739049),(1568,19940691821695221934719340174572306466),(1569,5302083631),(1570,481918149437284378),(1571,247607957051781782249547120655),(1572,1035911484024823897),(1573,465519862336850895076083253388),(1574,127005875363866),(1575,102264245444630),(1576,8120623142),(1577,6973711533059362496566),(1578,1080977167783157782),(1579,100617126535303),(1580,113262180294678),(1581,1237080),(1582,1171478),(1583,136351656640541),(1584,96218677100604),(1585,1035937327380496551),(1586,1067475719784079514),(1587,75264229273503114548084790),(1588,548886),(1589,96768164479022),(1590,3288653839),(1591,932356183070220359),(1592,75264524651119363426238638),(1593,113261912113166),(1594,3758432273),(1595,3691323409),(1596,1777686),(1597,247606446115877198397983440924),(1598,1777719),(1599,17115838850114960023103221542871515146),(1600,932341341543014539),(1601,1080947480969617497),(1602,837753100084912186),(1603,1080943082922696719),(1604,117269494108169190139822114),(1605,702645111263797276),(1606,1121528813870096557),(1607,16710516758),(1608,75564763573894499638788230),(1609,1269852),(1610,932341341542989959),(1611,1810458),(1612,1067478468093370536),(1613,85771570864144),(1614,1053939631262097546),(1615,8120967260),(1616,131951865233505),(1617,74961702850853658038632600),(1618,508963388043436046),(1619,1121530462668038296),(1620,1121528812259319953),(1621,842269349196734606),(1622,824254950418817166),(1623,1053925883809448025),(1624,842273747645841542),(1625,8412526040113757782171),(1626,126454307012705),(1627,74962256293718160636829871),(1628,1008908579233275962),(1629,14462706763836066160646),(1630,127005875372078),(1631,247610677356250354299502420008),(1632,8892357563211104788625),(1633,67103057766502767789465771),(1634,100617260753065),(1635,75263860491747876582695066),(1636,1126032412759253165),(1637,9224435011726261944508),(1638,1085490120508268717),(1639,136349911810145),(1640,1117024664016519257),(1641,1116992772810154000),(1642,1117015865373171770),(1643,824255500577480843),(1644,66528037167129),(1645,62125561430054),(1646,544997683829006383),(1647,8228094636420958159018),(1648,62129386946607),(1649,5301985309),(1650,1080949679992725551),(1651,134702188167317),(1652,13466420430076284846086),(1653,75566276283484032883556506),(1654,614087779620042451001050800225),(1655,9187564041576711389341),(1659,131951865233422),(1660,8120664119),(1662,355825054036115463),(1663,7674638253967014707228),(1665,123157786050656),(1667,12281307153),(1668,8121000024),(1669,123157785837626),(1670,20106601885204116591857458377887522850),(1672,824241199140651034),(1673,1121515066954801318),(1674,3959660558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404182,get4 s2404182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e408681991585 0xcbc15b88229587 0x33c13d86f90bf2 0xadc0cc48239586) (w 0x208a678c331065e 0x184a411cced171e 0x1ef426b85c90962 0x30dc309c5f9019e)) (q (w 0x208c067814b196a 0x19dc0a48cb4971f 0x32d437c8612996b 0x208c5c780cf04f6) (w 0x208e0ee82f48c27 0x862309c4850c25 0x8663098ca1069a 0x864678834d1941))) (q (q (w 0x328210cc6130bf2 0x5246504b8f8296 0x184c10c8b8f0cf2 0x184e3da874c8433) (w 0x3cc2428cdd0fbe 0x19923efc219019e 0x2453446658852 0x288e04c8a22971f)) (q (w 0xc241828505164d 0x2b7c21287a50f4e 0x9ec5e387ed0fae 0x131c3f94b278a5e) (w 0x328605e81f7007e 0x1f7e10c87df171d 0x10ec26388bd06e1 0x1b404c8ca10882)))) (q (q (q (w 0x261c33284da8877 0x2340438627090a 0x11060a1864f0fca 0x2c9c24685cb0f79) (w 0x199613d8c3b0852 0x22f6070817b024d 0x1102332c665019d 0x1d543c187630e22)) (q (w 0x8643328677018e 0x31fa220c0cf0fbe 0xb04066833b031a 0x1e645c38893063e) (w 0x50c3c587650e32 0x5ec21d418d8eb2 0x13643d987d90877 0x634511841509b6))) (q (q (w 0x2f4c3b9808d0d72 0x134461587b50fca 0x1243ac878d019e 0x199622087950432) (w 0x240b980f314d1 0x199610c86650266 0x12ba3d9c7d9193d 0x193c0c6855f0cda)) (q (w 0x1f940a1808d010e 0x1d6438c8c2b0f6a 0x33c3328679018e 0x63622087950432) (w 0x18a41ac823915b9 0xc1423086631436 0x1e9c56687bd0612 0x10a4684852f0f4a))))) (q (q (q (q (w 0x121426d84d7084a 0x27c36184108433 0x27ac20a87c10ede 0x5ec0b2442589b6) (w 0x864242842482cb 0xadc19a4219831a 0xefc30e4425843e 0x17e41a68cf08883)) (q (w 0x19b62fb85808ccb 0x268a3d2c0dd1705 0x99417a87a780f6 0xcdc0e4835904de) (w 0x17e410e83310fa2 0x154c21580948f83 0x189c31086630c5a 0x1eb2310c0150202))) (q (q (w 0x24a450785eb0676 0x34341ad47df8616 0x2c6058842b06b2 0x304072828d0ca9) (w 0x1b40bd81670fe6 0x1f7c36b80b10d72 0x136c25884b3082a 0x1e2c3b2871909ae)) (q (w 0x193c3d98cd100f6 0x1d6426881430fca 0x3063ca878d0f82 0x72436b8ac305d9) (w 0xd2c1ab86550616 0x33c415b8337068e 0x86433c818d0bf2 0x195401e88bc85db)))) (q (q (q (w 0x5ec3f98169069e 0x2c436b86b901c2 0x1f9425980f30fbe 0x1d9438c87d90f6a) (w 0x136c1ea84b10f16 0x19e42688cd109ae 0x63406082ed0eb2 0x12ba058c2190f2a)) (q (w 0x93c31080c1809e 0x5cc3c587650e32 0x136c25981750c9e 0x1344668813309ae) (w 0x2c610c818d0162 0x3860cf801505ad 0xa841118c2d0f35 0x2f1c19b832f0662))) (q (q (w 0x1e7439a87970bf2 0xcac0ff81c6831b 0x1a3c15b8bc7066e 0x1e7439a827b031a) (w 0x14cc29883e8831b 0x22ec2d784d908ba 0x7045e241c7885e 0x10ec36c80f5060e)) (q (w 0x1f94049808d0eea 0x1e3c3b3871d0f6e 0x1e7439a827b0f22 0x1d6c19c833b0092) (w 0x1d9c38e81c70d76 0x2f1c19c833b0f1e 0x9ec3ad8a1f0dea 0x1e5c39a879d0fae)))))) (q (q (q (q (q (w 0x1e7a0e3c0b1031a 0x67c12c853310d6 0x21c29e81c10d16 0x1c740a187e50c9e) (w 0xcec063878f0ece 0x9ec3ad8bc70672 0x6340e3868f0e6a 0x63605887970f3a)) (q (w 0x1aec04b888b0fa1 0x1e4425b84d9085e 0x63410e80b10f3a 0x1bd42fc8a2c838f) (w 0x63410e80b1038e 0x1aec04f86a4838f 0x260c20a842f0eea 0x1bd210cc4b709b2))) (q (q (w 0x71c3ce82190cca 0x20da0e3c18d0162 0x16bc08b82198a66 0x1aa08bc42f1176) (w 0x45c35d806d077e 0xbc4150832103fe 0x2843db814301e6 0x258c37a818d05b2)) (q (w 0xd6c1ac83390676 0x71c3ad879d0f2e 0x12cc40241178162 0x107c4c185af096a) (w 0xcec19c81170eea 0x1e3c3b3871d06b2 0x71c3ad879d0f2e 0xaf45a441178162)))) (q (q (q (w 0x9a431682150c62 0x1c741f78095195a 0x25c024824f0f1e 0x265449a42d78d76) (w 0x1dd44c184b30aa6 0x1edc3f2801505ae 0x9bc142827f0506 0x6343c7871d022e)) (q (w 0x1e743cb81c70eb6 0xcec31441178162 0x1f9403d8440831b 0x71c16bc75b0286) (w 0x5423c41c78162 0x2a2c49a847d06be 0x107c4f5855306f6 0x1e3c38e81c70eea))) (q (q (w 0x1e5c08b868f018e 0xd7a08bc0b10f3a 0x41c0b141c7811e 0x1e3c3b3871d02e6) (w 0x1e740a586f5096e 0x45c02481330162 0x404259865882c7 0x193c3db8987020e)) (q (w 0x4cc3c787670e3a 0x58c3ad88510092 0x58e058879d022e 0x4cc0a489450de9) (w 0x45c05881630d1e 0x198c060862685db 0x12ac3f281070966 0x1c7432788510f6e))))) (q (q (q (q (w 0x31c099878f0ece 0x58c347879d0eb6 0x2c605882ed022e 0x45e0c981950b8d) (w 0x4041bc86630c4e 0x58e23a8473020e 0x58a176c5830ad1 0x135c25a84b31a12)) (q (w 0x4041c88658877f 0x1c4423a8473020e 0x12cc68484db077e 0x12141ae84d7096a) (w 0x1a450c43bf8092 0x10ae04b8a3287d3 0x10ee2688ba3193d 0x199421d82b7109d))) (q (q (w 0x9bc67f443b877e 0x136c25b841506b2 0x33c419b848509ae 0x10ec2af85fb0cca) (w 0x10ee1df80b10b42 0x17ec212821f1921 0x72444b8940884b 0x14fc20a86e7051e)) (q (w 0x1bbc5c884db13aa 0x2e8c25b8a2b056e 0x17e426884d70962 0xefc05884251562) (w 0x12141df86650876 0x2462d8a68877f 0x1f9221dc3bf090a 0x12cc0b146218c42)))) (q (q (q (w 0x18b602484d7096a 0x18b438886210ea9 0x12d41ae8d0908ea 0x12426b84db0966) (w 0x31d2310c485049e 0xefc310462d8612 0x24fc1b8443b8876 0x18c61478cd68c43)) (q (w 0x171c2e083910c95 0x136c25984b508e6 0x1d2c3a882d909ae 0x1d543ab84f7018e) (w 0x192e38084d119aa 0x1a2e533892102c5 0x10542398373144d 0x12cc68484db0d16))) (q (q (w 0x192c1ae84d7096a 0x12ba345c3bf0876 0x186c4da81470776 0x741c888190cb6) (w 0x1e4c063847508e6 0xd7434587110cee 0x342426d843b0c96 0xefc26b84b50966)) (q (w 0x8f45ab4147890a 0x8962fb822510f6 0x2c40a383bf09f6 0xdb41ef88a28777) (w 0xefe4a0840906ca 0xa3c0e48b5304d5 0x203c515800d0792 0x17dc2c6857910fe))))))) (q (q (q (q (q (q (w 0x2ac443d81991862 0xeec21d8485028e 0x18820a3c4fb0162 0x18521ddc36b0872) (w 0xb3615d82d1059a 0x10e614781c904cd 0x28f221dc8f919e1 0x192e15d862185a2)) (q (w 0x1dba318c6310fa1 0x299c0b184af076e 0x4cc259835d0c3a 0x54c02f804915d6) (w 0x135c26d83d5028e 0x1e94242881d1a12 0x18720a3ca11028e 0xf220b1c06700be))) (q (q (w 0x111c20844018802 0x96c1128a528d17 0x1a2a352c73504f2 0x11e43ba807b06e6) (w 0x257a345ca8d02ee 0x187420880bd0742 0x206204cc4470132 0x27542a983b308fa)) (q (w 0x186c04c87751782 0x5ec3458101020e 0x1d9c38e8bd10db2 0x333c03680490f1e) (w 0x2c468386bb0f2e 0x51c39a81470d1e 0x1cd404086a480db 0xe863c886308133)))) (q (q (q (w 0x50c34780a10881 0x2a9c3cd44418eb6 0xa442158be103fe 0x11043ba88dd0d76) (w 0x1e5c1d0875b0286 0x51c058806d0d1e 0x1a2c079884880db 0x1b40588d070d76)) (q (w 0xf2a1d0c1470e6a 0x2c4c223840f0776 0x1aec03d8775044a 0x1d6c04c87e51886) (w 0x243c880b10742 0x51c27d873500da 0x41c089d08133 0x171c16182b10c92))) (q (q (w 0x1e6c27b85c11242 0x1c7416c830f084a 0x243cb82d70ece 0x51c04c806d018e) (w 0x1a8c4e984788003 0x27542a9837b08fa 0x1e3c38e80010eea 0x51c03680c70f2e)) (q (w 0x1b601388628003 0x74c04cc0a310c5 0x142c28685b6818f 0xb5e13782668563) (w 0x1e21d0c0030795 0x109605e80c3048a 0x1cec35389db0e8d 0x11062a189de8857))))) (q (q (q (q (w 0x1c6a2a9cb2d0b75 0xf7461483e387c6 0x11440c084f08c63 0x1a2e2c6853a8c93) (w 0x188a352c365136d 0x21a41ad471b860a 0x1d2e0eb8a2e8e6b 0x1d1a3cfca8904b5)) (q (w 0x1aa23d2c795037e 0x338c37747b38106 0x16344b988a28f83 0x1ec5fd47d99036) (w 0xd6c0bb82e704de 0x20165ca8b6a8fbf 0xbac0cd802704d9 0x9c5bf4837856e))) (q (q (w 0x213e5c086389093 0x33a399c7331155 0xc45b4486b84d2 0x22ee1bd8784912f) (w 0x2cd245ec02903bd 0x22ac2fa48f985a2 0x99c52582689253 0x182630484ea926b)) (q (w 0x24fe0b987b51755 0x32924a2ccb319d5 0xdec23c49958106 0x87c3298580936f) (w 0x277e2fc8aac93a3 0x32f2479c44911e5 0x28661ac8bc704de 0x20dc03188251551)))) (q (q (q (w 0x8ec123882f1092 0x296c56882ef160e 0x22e4293482583aa 0x612293c54b122a) (w 0xfea45cc0bf00e2 0x12d426c4a238126 0x2c045f34a27882e 0xc0048110945b)) (q (w 0x6c0f28a58945f 0x97412d80cb00a2 0x28f6162817702ea 0x30a525c59914a1) (w 0x91c46448b99172 0x164456a4a51926e 0x29666058bdc8b23 0x299e1ad8a3d06b1))) (q (q (w 0x3d408c80c902e5 0x57e0af80bc8193 0x3ba534c5830b59 0x5ac23382cf0246) (w 0xcc4197805b02da 0x13ca091c14b0012 0x1002545c181119a 0x20dc17a440187b6)) (q (w 0x2ab610f81c905de 0x2b0e64a80a10335 0x2bae15b80d70669 0x2c0630b82b705e2) (w 0xbc40e982b7032d 0x2d7419a419785ea 0x2cb60ea852a964f 0x149a5a9c5f9149d)))))) (q (q (q (q (q (w 0x13a42084527839e 0xba4355847889d3 0x16343458cca8d57 0x1374271873296ff) (w 0x288a399c6171426 0x13344b54b8186e6 0x162e674858a92d7 0x2d1a5c7c3dd0791)) (q (w 0x2c8c5a3c00b000e 0x2fc02e8b509647 0xb341784ba3881e 0xf2c66182289757) (w 0x17ba5e0c23b07d2 0xe144a045ef8ba2 0xdc449b8922870b 0x2582491ca8510de))) (q (q (w 0x23242de85970a9e 0x1d624b0cc210b76 0x17f42f94bd38556 0x29fc1d0865e97bb) (w 0x8142c543a19282 0x284427c458b8416 0x2fee2608a2a8cbf 0x30a6262817f09d9)) (q (w 0x11e2401c803184d 0x2cd2613c4af02e2 0x17442294c2b8696 0x60a577c59915de) (w 0x240c30a4c3197d2 0xac42cb86469207 0xd6a323c5f50a9e 0x319c28c85c305b6)))) (q (q (q (w 0x14b42f985c9024a 0x21ec003869709ee 0x2c0068b9716b6 0x1e142d082b10aa2) (w 0x16ec13785f50aa2 0x1fa455546978c8e 0x1ac03d83330fc2 0x221419882bb0786)) (q (w 0xf0c1f684c70bfe 0x9bc2f985d106e2 0xa2c06782450526 0x16ec11d84fb10f6) (w 0x191c34b8a4b0346 0x1ae15885f50a9e 0x16ec47a8b53160d 0x1d545db87368787))) (q (q (w 0x29ec20843ed979e 0x33c1f6807b0c2e 0x17d4145806b0786 0x8ec52584fb10f6) (w 0x191c2dd826f0d2e 0xdc41ee89108bff 0x17fc30686110ba2 0x153c15883ed00f6)) (q (w 0x1ac1e180cf04de 0x13ec43d828b0bea 0x16ec34b823b1496 0x1ac1e189df0c8e) (w 0x292c2dd828b0476 0x2422035c6470d2e 0x337c19986111152 0xae600282b90bf2))))) (q (q (q (q (w 0x24240378bb1189d 0x1744406837107ba 0x33c158860d0c22 0x2aac49387c28667) (w 0xccc30b841106e6 0x33c15c83ed00f6 0x9bc2fa854f0a5a 0x13ec43d828b0526)) (q (w 0x292c03585bb0476 0x2572149c6470d2e 0x194215cc5bb0516 0x17e41988611098e) (w 0x1414982b90576 0x1a5c525823b00d6 0x153c15886470b76 0x1ae4c48a0b0bea))) (q (q (w 0x1ba2149c3990e55 0x307215cc74f0e2e 0xa4c03543338a1e 0xa4e2c6897280d7) (w 0xf0e2bc83db1259 0x170a1eec28b153d 0x8f430843ed9772 0x17fe2cc887b0c62)) (q (w 0x18c627b8c390a31 0x18c41a583dd07d9 0xdc42ff877109ee 0x1db42fa852d0a9e) (w 0x284c50587070ede 0x17cc27d85d10b92 0x1dc21f6c06b1312 0x17241f685f71402)))) (q (q (q (w 0x2624035876f0be6 0x1dc427b888087db 0x1dbc2fc85f70e9a 0x1dbc27b89748c63) (w 0x27c2323c98900d6 0x16342bc8069171e 0x26241f6873b0c62 0x1ac323877110f6)) (q (w 0x15444a78aba8d2f 0x184419b823d0e0e 0x1a434b85d3171e 0x1cec318887b0af2) (w 0x1dc42c6898907da 0x262427d806b0c8e 0x30ec4cd87748c63 0x1702323c7730ede))) (q (q (w 0x16b42c186979352 0x185c323891909ea 0x1dcc27184df082a 0x13343b68acf08a2) (w 0x1cac29685ae8e57 0x1cae2668773082a 0x33a3e1c1c915a5 0x7f4059826b0fae)) (q (w 0x2216137872a8167 0x133457f87730166 0x4dc28e86e68167 0x42418081730d96) (w 0x9ec39381c90e76 0x2cc0f981b506b6 0x1dd43b984e309ce 0xc2c36540b3899a)))))))) (q (q (q (q (q (q (q (w 0x1dd444281fd007a 0x9ec3234885899a 0xd140e781c9019e 0x138c20a80b3110a) (w 0x2ce2668aff0ee6 0x2b4c067827b0e55 0x7d457f8773068a 0x191e26680b303f2)) (q (w 0x9ac569807b18e5 0x7e432387d70e4e 0x13343b980b303ea 0x24641cd85228167) (w 0x16b40ea82d68737 0x22042c1856d0e76 0x9b216bc4f50d2e 0x160c4b9456d92b2))) (q (q (w 0x7fc18f8567066e 0x1d343b688c70ada 0x314439d456d8ee2 0xb5c2b681b503aa) (w 0x13d420a87750ee6 0x252216bc74d0286 0x172c16183d104e6 0x171c13b85ad0b52)) (q (w 0x12ac2c185c1095e 0x50c16b80cf0d2e 0x1c143ae876b0e9a 0x13d420a87750ee6) (w 0x9de13d85ac84e7 0x10543b986970b06 0x185c26684df09ea 0x9bc526865685af)))) (q (q (q (w 0x183c4fa834d068e 0x17042c185c90b5a 0x1c9c27c821f0d2e 0x185c27a827305ae) (w 0x105426687730eda 0xd141ad427389be 0x29c401787a10a42 0x2cc0fc838b159e)) (q (w 0xe6c1d2855d0f8a 0x13343b9876d04e6 0x160c27b86968167 0x105430b87710b52) (w 0x2cc3b7852f09be 0x9ce26687750ee6 0x185c139896d0785 0x2cc3b7852f082a))) (q (q (w 0x13ec26687750ee6 0x122c47140b38166 0xb5e1bc851684e7 0x13cc23d89a90f79) (w 0x14bc2d485830c2e 0x12b402780948737 0x20d41c089e702ea 0x188c0cf81b50c56)) (q (w 0x1dac1a2830515a6 0x9bc3ba87050eba 0x183204ac2830e4e 0x2542f385c910ce) (w 0x13343ba852f0c2e 0x2bc25882370b06 0x1b2c0c0839b04f6 0x1dd429785a904e6))))) (q (q (q (q (w 0xd145e14095899a 0xe6e0da81d50e76 0x2312290c10d1719 0xb9423a85e70586) (w 0x148439d83450212 0x16942c282730d96 0x87c0cc87710ace 0x1dac0ff821d0426)) (q (w 0x1dd43b687050eba 0x2aa427a827f0506 0x9ec393874b0736 0x1d32139c26f099a) (w 0x1ec13382730fca 0x9ec393839b04d6 0x2543b784cd04de 0x28c42394095899a))) (q (q (w 0x14b42ef85e30b82 0x1dd43b9835b0b5e 0x2cc04a84cd0ede 0x25461d84cd0ee6) (w 0x2cc26687750ee6 0x131449c86e6812b 0x1ef2139c4b1099a 0x186c4da8141183e)) (q (w 0x1fe4219866f0cb6 0x11cc08081070722 0x13cc1e6847b08ea 0x25a436581811516) (w 0x1344057809504e6 0x1db4382875d0ed6 0x2cc26687750ee6 0xe6e03e8174812b)))) (q (q (q (w 0x12ac23088190c36 0x109c382875d0ed6 0x41c08086ad085a 0x5045a043cd88ea) (w 0x1c143ae876b079a 0x1ab421684270eea 0xf3623a81070202 0x10b60da8a8904b9)) (q (w 0x169c52d82f5019e 0xf343de85e50ede 0x3cc547873b0eea 0x1be21e6c4cd08ea) (w 0x160c58a4433850a 0xf3421986170c22 0xd6a1e6c4cd0d5a 0xa1426687750fd6))) (q (q (w 0xc2416283408867 0x109c331835b06b2 0x1c143ae876b0866 0x1b9c3ba848908fe) (w 0xd06266828502fa 0x13ca213ca1f0e99 0x1ab41e6847b0682 0x1dcc3658273099a)) (q (w 0x25a426680950166 0x184a04ac4cd0eea 0x239c5f440b3899a 0x3ec17886cb0542) (w 0x133404a80b301e6 0x1cec08480b284e7 0xa22059c4cd04e6 0x23043654273842e)))))) (q (q (q (q (q (w 0xd0607d86ca8513 0xf3623d849d08ea 0x10ce04a84cd0bea 0x19ac383834b0c69) (w 0x185c2a4854b101a 0x2cc04a84cd0eda 0x28043b745218866 0x2542e485d30a42)) (q (w 0x17ca290c4cd0ee2 0x25429083cd879a 0x1c8c4554521899a 0x152e30b85f309ba) (w 0x87c19b8bc7019d 0xdc42c98a870c22 0x174c3838555101a 0x185c33e854b0ba2))) (q (q (w 0x10cc29084cd0eda 0x13343b980950166 0x13341e680948a43 0x25629084f5131e) (w 0x9621e6c6171549 0x2e0c1e645219136 0x15b61db84ae8a97 0x22c45ac8b770c21)) (q (w 0x6bc30b854b0696 0xdc062454b879a 0x33c049825b1136 0x7fc109823b047e) (w 0xde0cd814d0662 0x203401b8c930fa1 0x12c426f84e1098a 0x185c1a581af012a)))) (q (q (q (w 0x69c0d6854b056e 0x66e47080ce806f 0x281a12dc617153a 0x2541b88a9d11c2) (w 0x6bc64c82470b3a 0x319409981ad034e 0x152e1a586170c22 0x169e28385010b81)) (q (w 0x12bc0bc83f508f1 0xfd652d80ce82f3 0x33a2efc3730a51 0x13ec56045e59676) (w 0x184e22385ba8bcf 0x3042315c03d0261 0x49a31acb0d13da 0x25da01cc039021e))) (q (q (w 0x11ac07846478266 0x11ae03784a281e3 0x99a335cc6d05cd 0x1922337c269117a) (w 0x1926609880d0936 0x147e2bd851f0be9 0x1be20ebc1d71929 0xedc2b4467d84de)) (q (w 0xbb61db82ec8ad3 0xe5231ac17d0c69 0x19f4600469785b6 0x1cec2b687448cfb) (w 0x54102885c8e47 0x5cc0ba831f009a 0x11f424186628e4f 0x107420c86628e57))))) (q (q (q (q (w 0x4e419e831e8833 0x11de1bd8476883b 0x4c11a82c910b9 0xd6c064811903d6) (w 0x1c6a009c1770236 0xd641ab827d0502 0x10441ce8a208193 0x12644f24119881e)) (q (w 0x17244058a9c8237 0x19b43cc84f70b86 0x19e415084fb00ce 0x7543ca8a4f065a) (w 0x19e0e985f90876 0xf9c0f5c5c91401 0x19c10f82130f32 0x1952033c1d50f2a))) (q (q (w 0x72403383470696 0x4c1ab406785ea 0x1d940bb81730096 0xcd2009c78b0e32) (w 0xb2603380f31342 0xb24175894f04cd 0x20da164c067066e 0xcc4175826d00be)) (q (w 0x17e403382c9065a 0x122c18580128593 0x295c08780138dae 0x8743ce80f305de) (w 0x4a1cec2c900ce 0xe740e98679021a 0x19c10e879d01e6 0x30b43ca40138592)))) (q (q (q (w 0xbbc29582a1073b 0x13e4033802d005e 0x7ac3ca443b8f32 0x295c17781d51676) (w 0x1e6400980670876 0x2bac42486788027 0x4c033821f0bf6 0x4c10e82c88027)) (q (w 0x27c08c8bec8027 0x111427784cd088a 0xbfc3ad4067899a 0x133424d8a768233) (w 0x232c37142c9888a 0xb261648bec8877 0x28f2245c8d30875 0x9740c786e50dd6))) (q (q (w 0x9bc1ac835b132e 0x19c067807b148e 0xb2422284cd081e 0xb260a1875880cf) (w 0x33a336c10905d1 0x166442046798516 0x315c00746e5834e 0x1be431c471b960a)) (q (w 0xbbc15b871b04de 0x1a6c35d474b8392 0x13dc1ad830b0b86 0x1a7441686b70d6a) (w 0x3c3ea802f155a 0x1c6c13781f90e96 0xbbc17a82a1056e 0x22dc318400f8392))))))) (q (q (q (q (q (q (w 0x1c6e2fb83ca8d37 0x5d23a5c58f1245 0xbe417d833b1832 0x5dc1ad8359020a) (w 0xc7419c86228f43 0x32223f5c17117fa 0x1fac0b982e517ca 0x8842c042a38546)) (q (w 0x23c15143c7878e 0x1e8419d82fb0112 0x2ea3d0c35906b6 0xf6c49740bb83e6) (w 0x1a4606b869083e7 0x1fae61081f90fed 0x1fe6262817d09dd 0x87c13481f10f95))) (q (q (w 0x183c46d8cde9017 0x25c52685e6905b 0x202c10f828d013e 0x4ac1d5889e812f) (w 0x18c2004127824e 0x125424d86f68803 0x57e0ac815e8bcf 0x11aa41acbe90221)) (q (w 0xca4136483796fa 0x108c53443298c32 0x128c40684331482 0x312c3528a408867) (w 0x126403b8afd0312 0x4c232843306ca 0xa3c00785f50be2 0xc9c1098cad03f2)))) (q (q (q (w 0x2124137896f0646 0xacc15b87cb18ae 0x32c40878b7905d6 0x26841984433908e) (w 0x2f40ac81849083 0x91c12283311482 0xacc1a588b912de 0x22a45bd84ce82b3)) (q (w 0x6140db86a4830b 0x29044d08c64830b 0xd2c0ac8189030a 0x3cc63c41599566) (w 0x1c27d8158830b 0x6142fa85550a92 0x185c0108b7901e6 0xd9c07783a3108e))) (q (q (w 0xacc15b8cb1021e 0x25454680ce8043 0x22ac2fa854f02b3 0x211c07983650042) (w 0x33342a540218866 0x1c0c3998158830b 0x3cc159880d030a 0x226c3cf4159908e)) (q (w 0x10cc0108158830b 0x1dc4616876e82b3 0x6de0ac84028313 0x69c5e3822911d1) (w 0xfb409985591906 0x100e23d861702e6 0x100c2a5c8390ef5 0x2c5c2f985c90b86))))) (q (q (q (q (w 0x3cc1508c5b08f6 0x43c0ac80210866 0x17ca0dbc1b71962 0x211c3d185d118f2) (w 0x8407984cf09f6 0x10cc0678159036e 0x56623d89748043 0x14ac27a80f308ea)) (q (w 0x32c401782eb0042 0x6de243869c8043 0x14ac54688570311 0x3cc15089bf09f2) (w 0x840178b7905d6 0xca406744039962 0x32c45bc82eb0806 0x5fc61740218042))) (q (q (w 0x2c72194c9ed129a 0x8fc11443e187c2 0x19c44034229817e 0x544396899a847f) (w 0x69c4d087d08807 0x2a0c35a4433908e 0xa540bb80810d6e 0x165c22685be8ce3)) (q (w 0xeac09088a7008a 0x19c4067404583fa 0x17c42e48045051e 0x10cc38185511426) (w 0xbac07982b30542 0x29cc42380210006 0x2622022c2eb09f2 0x15fc27d83c5116e)))) (q (q (q (w 0x114111887b0b1a 0x11642380210bf2 0x442090c5fb1529 0x20dc30c41fd93c2) (w 0x2a0c37843ab86d6 0x1bba219c137078b 0x10ce0b98433026e 0x9b2226cc830efd)) (q (w 0x3174010821d05d6 0x3ba338c0cf01e6 0x131c30c816d00de 0x1cb642385f50aaa) (w 0x1cb40fe84c90245 0x69c02d83e70ba2 0x272c0a587d10662 0x48e2fc88470006))) (q (q (w 0xc0fe83650755 0x245421941fd8bf2 0xacc150859d0e06 0x17cc2e4884701e6) (w 0xeac57e88408757 0x48c0fe85f901e6 0x211c338824f0566 0x48e15b8021008a)) (q (w 0x27d42c98a6b0e05 0x17442fa8a410246 0x93c15981fd0be6 0xadc01088470ce2) (w 0xeae32383308247 0x22fc61e43e78bf2 0x7e42aa81fb06e2 0xf9c03083270fa2)))))) (q (q (q (q (q (w 0x17cc2fa85d10246 0x8407982b703fa 0x48e338824f108e 0x5b40b5817d01dd) (w 0x3be0a5833100b6 0x326427c85270865 0xc07982a10446 0x3bc2e48a41108e)) (q (w 0x48c2fc860f0ba2 0xeac15b82b30042 0xdc30c40ef8bf2 0x12642fa85550e06) (w 0x48c2fc80ef101a 0x3be42380450566 0xcdc0798bc718a9 0x3be022867101de))) (q (q (w 0x13a2091c4cd047d 0x20342aa839f0fce 0x54430484eb0c0a 0x2df44ce823f0bea) (w 0x211c00184cd106a 0x44603781108297 0x52c40e80030c72 0x8407782b3008a)) (q (w 0x20720b5c2b705d6 0xc943e88c810222 0x211c001816b0646 0x8402280ef0296) (w 0x8617a82b70566 0xdc2022c21f16e5 0x3be22884450eda 0x130a088c42307f5)))) (q (q (q (w 0xfbc0bf80b3088a 0x213442d84a28167 0x2f9c4c488c908ca 0xc0b1414b966e) (w 0x194417816282d7 0x2a6c0e48ada82c7 0x104c1ed841083fb 0x774631891e8447)) (q (w 0x13bc38f880c83bb 0x8fe22182b1100e 0x1e62010c02105dd 0x213457142eb873a) (w 0x121426d432586e2 0xe760e68020864f 0x32621d5c09d111d 0x9ec5c343db8a1a))) (q (q (w 0x10ce0e681dc87cf 0x2b22232c5f715c9 0x86c09044a38bf6 0x3be22580ee8243) (w 0x132a10dc5fb1565 0x124c2f744cb8bf6 0x19e0c080668927 0x228a11fc4cd047d)) (q (w 0x257c48744e98562 0x155640d89728a4f 0x190a2cec5f71325 0x12742f345ef8322) (w 0x58e02f81628bcf 0x162a302c50f181d 0x87c134458b8322 0x51e2ed81468c13))))) (q (q (q (q (w 0x1cca2ffc5f70bfd 0xc0b146398356 0x190e2fb87d882c7 0x2dfa149c5f70525) (w 0x17ec4e846478bee 0x18160c086048ce3 0xdc2396c5f91059 0x12142f44387870e)) (q (w 0x1e7e6368bc28e67 0x14623d1c26f17f1 0xbcc20747d98a06 0x28dc06742f38f56) (w 0x2cc4599800a8f57 0x15cc29547e78c2e 0x1dec2a58518900f 0x69c0d68c2a905b))) (q (q (w 0x11ec4cd4835991a 0x1154229882d09b6 0x16e42968c8d014e 0x92412185bb082a) (w 0x136c23d806a906f 0x323441b8443105a 0x99c0e981b5146e 0x10542dc852d047a)) (q (w 0x92412188350b76 0xd2c0d682bb0012 0x10042be483785e2 0x10043d388368803) (w 0x28dc12182490b76 0x10066468835047a 0x1e9e544872915c1 0x1c0a41ac8771015)))) (q (q (q (w 0x20d456047038c42 0x16ec52185b6906b 0x163e543858f0786 0x54c0a7805902dd) (w 0x1b1c185875a906f 0x21060a1874c9073 0x54a1bec37d0c15 0x854136415380be)) (q (w 0x24053484990c6 0x46439b484d800a 0x1d1c17f879c8233 0x163e2c7859c90bb) (w 0x33a442c0f31729 0x185c5e4489f972a 0x1c14151873a9147 0x20c03e875d0ed6))) (q (q (w 0x1d763da87e5002a 0x229e2dd81f90b6d 0x5b2454c0930ee5 0x5a202bc05702a6) (w 0x2b0c1364153906e 0xc1e183835a906f 0x1602458ca0b0db1 0xfa245ec57907b6)) (q (w 0xac431a48bf8886 0x230c3ea8124918b 0x232660487729187 0x1c92469c1090e85) (w 0x1d62231c4630f52 0x8bc2f74725883e 0x238e18e831b00a2 0x15a23e1c28f0f85))))))))) (q (q (q (q (q (q (q (q (w 0x114419448e783fe 0x22d445243298986 0x1852261c4c51852 0x22962cb87318e62) (w 0x13ca45ac6010b6d 0x1562474c4990746 0x23f248fc3a50b6a 0x23f641387e50106)) (q (w 0x1d1c35389570e89 0x23f60a188fc9247 0x248c47e87b31769 0x1ecc21386e68f67) (w 0x1ff4412891e884f 0x6b41378183084e 0x109e05c829b034e 0x2c1a3d9c91f0be9))) (q (q (w 0x69c3d9882583aa 0xa6c0d6836b0bb2 0x1dcc3d087588f67 0x16bc634878b0e32) (w 0x17d42968bb10856 0x9bc213817d0f66 0x6b41b585d9082a 0x13b452080b9086e)) (q (w 0x17dc30b84eb0c2a 0x109e12182470c22 0x69c1d289b315ed 0x3cc49f4437835e) (w 0x1cd40be812d0f67 0x9bc3e28389008e 0x13e452081af034e 0x124c23683670bee)))) (q (q (q (w 0x2bfc30a8427086e 0x185c27584ed0172 0x1f1612182470c22 0x1ec51d800310ad) (w 0x1cd40be891d176a 0x17dc520823b04de 0x10dc249846d06ce 0x2e457f8615084e)) (q (w 0x184430b84eb09da 0xa6c3e28243048e 0x185c27584ed0172 0x1f1612182470c22) (w 0x23f63a288790f35 0x1f1448ec9290bb1 0x109c21b81af035a 0x1854308861709d6))) (q (q (w 0x24723e2c243048e 0x1e6a48ec1af035a 0x14c438e87671656 0x16b4281852f0a66) (w 0x5f436b45318b5e 0x1d6450f830b0de6 0x161429c49278f3a 0x1c443c987970c52)) (q (w 0x14c428181ef0ec6 0xb1449385af0b5a 0x116c249835b06b2 0x1f1414d87fb123a) (w 0x8b41378427086e 0x17dc27c86151482 0x13ac27680b9082a 0x90c12386110c2e))))) (q (q (q (q (w 0x10de3d380ce884f 0x33c21b842d0a49 0x109c2da828b0886 0x17dc27c8a4104de) (w 0x13ac27680b9082a 0x90c12386110c2e 0x12f40d78ae8884f 0x2a4221bc4270982)) (q (w 0x17042e48b711282 0x25412182470956 0x13dc4a0876e8927 0x131425880950926) (w 0x33a249c4270982 0x26ac24945318f82 0x20341cf854f123e 0x109c0d384b1086e))) (q (q (w 0x20843ab439f835e 0x1bc425581330272 0x90c262823b073e 0x15ea1cfc4270962) (w 0x17dc406854909f6 0x91c11d81af073e 0x2d8a11dc5f5084e 0x38c451439f86f6)) (q (w 0x109e06881311076 0x109a21bc6911145 0x34609880d105a6 0x4ba169c617086d) (w 0x131426e84e10f66 0x137427084bd01a2 0x1bb440640d1898a 0x1d4c4064427898a)))) (q (q (q (w 0xfc46e86a8886f 0x1b8c3a68437026e 0x58406884c5099a 0x109c09b8c96807f) (w 0x6940d1894482c3 0xf6c2fa8aa2834b 0x13744a2834b149e 0x10c01d81a5075a)) (q (w 0x34401f816106d2 0x4aa1edc617098a 0xf6c1a380e30d22 0x13842628617034a) (w 0x10c1b4803f09ba 0x4ae06881610076 0x20ec5ae8113024d 0x6960d683471146))) (q (q (w 0x17d40898b57006d 0x3c41d684dd024e 0x240d289450696 0x12f426084e10076) (w 0xda426280430c2e 0x4ac068803f02c2 0xee262893e806f 0x14fc4d589d70de1)) (q (w 0x5cc09981370dce 0x131425884cd0076 0x3ec49c86bc807f 0xdc26284b1007e) (w 0x26ac40586f0807f 0x1b9c35e893b019e 0x5dc0b9807b026e 0xdc25884cd0076)))))) (q (q (q (q (q (w 0x24ec35e403b898a 0xd04021c093132e 0x3cc5d88b95019e 0x131401b84cd0076) (w 0x22140b9403b807e 0x33c4d08a34807f 0xec1a38095151a 0x25aa068c0371762)) (q (w 0x344078c03b0362 0x33c0fb852081a3 0x87c03c80ad036a 0x207c32882f703fe) (w 0xacc5c882d3065a 0x133430b80f101a2 0x138426f84c1098a 0x34601d8347035a))) (q (q (w 0x160c39d85690e89 0xa84434811f05ca 0x2e4419881ff1416 0xd1c30b81730266) (w 0x324c5c840f19762 0x12c426680f10566 0x34401d803709ba 0x12c45d684aa806f)) (q (w 0xde01b84c50077 0x2ec2068cbad1181 0x5cc18e80f3113a 0x34435e86c7067a) (w 0xcf437340f1975a 0x5cc3f187368227 0x1b8c2e289330542 0xcf45fb4127975a)))) (q (q (q (w 0x29b461f86e08257 0x2ed20d2c12b0a7e 0x2eb40d280cf0126 0xdc30785c9024e) (w 0x310c06741a58c2e 0xbc437082d38256 0x2eb449f80f30212 0x49c0d286210683)) (q (w 0x185c01b860f0b92 0x33c1038770834b 0x44c095858d063e 0x49c0d286e7012a) (w 0x17243088bad099a 0x49e30b80370c1e 0x4ae16988fb0de1 0x254095856d0ead))) (q (q (w 0x184409385950b32 0x49e5d680370c2e 0x2f8401f88c3163d 0x9bc3ab80cf04e6) (w 0x1ec5ce86a90e6e 0x23744778359076e 0x2eb43a684af176a 0xc741508340807f)) (q (w 0xdc40780f1007e 0x49c19b84cd0c2e 0x2fbc39d412b975a 0xc740ff812b14ca) (w 0x203c266803f063e 0x2eb40a78617006e 0xfe093833701e2 0x1bec1af84890e91))))) (q (q (q (q (w 0x41c08082f10e7e 0x11e422e80f30212 0x24c43540f188e6 0x2b3c545412780f6) (w 0x53e22a8a8a8257 0x42439d88dd0d4d 0x27544ec41a582e6 0x19ec25d846108ba)) (q (w 0xee430d86250cea 0x23ec25789870766 0x1b2c35f86c90286 0x1ed408380fb0202) (w 0xfc0aa84cd09a2 0xb4e621889e84e7 0xbf40bb866b06b5 0x2a642a081e68683))) (q (q (w 0x1aa40bf87f3195a 0x33c099807b0106 0x185c546817302ee 0x13343a6803f006e) (w 0x1b1c5d783410e6e 0x2bcc23a41e784e6 0x79e1398baf03ce 0x1dc094803d0019)) (q (w 0x5bc00480d70496 0xdac073815302d2 0x4aa03bc5d91106 0x203c0b78b0b00e6) (w 0x79c0be8617006e 0x1dc3074073807e 0x185c01b880f0c22 0x1de01f81e702fa)))) (q (q (q (w 0x20c65287e50ea9 0x5a64e086b882a7 0x165c466416f8eb2 0xdc40784f3114e) (w 0xfc0f3817d0c2e 0x21045f781a48497 0x9f43ae41a58e9a 0xd5c07982d319a6)) (q (w 0xcdc0f087b506b2 0xfe422d898c83c3 0x20c42d817507f6 0x1bfc3a886a90496) (w 0x203c26681a503c2 0x1dc19b8617006e 0x28ac0f3880f029e 0x92a0a7c617006e))) (q (q (w 0x2e4a0a7c14f082a 0x1f9c2a081430ada 0xd44266814f0e0e 0x30120a7c03f00ee) (w 0x1bdc46381cf03a2 0x203c2f384f30a3a 0x79c0be80370c2e 0x2bfc37b41a5807e)) (q (w 0x203c26683a7007a 0x11620e8c617006e 0x39c094846f01b6 0x1aec29786b481b7) (w 0x2b3c0b785a902a6 0xf0c2c1860701b6 0x10540e881a509f6 0x203c26685e709e6))))))) (q (q (q (q (q (q (w 0x79c0be8617006e 0x53c04a8077007e 0x424178872282df 0x3540b341a581e6) (w 0x69206ac2bb01ba 0x3cc178810902ba 0x13cc23d80d508ea 0x25c44a183e507d6)) (q (w 0x185c01b84cd0bb2 0x53c01f81e702fa 0x18ac22b40d582de 0xdac24a80e709e6) (w 0xdc26680d506ce 0x53c01f81e702fa 0x2cfc1cf867681ab 0x1c5ad86551726))) (q (q (w 0x1f9c5af800b001a 0x53c04a80d51692 0x203c266807706a2 0x1de01f8617006e) (w 0x39430785d700e5 0xdc30b81ad069e 0xdc2039c03f03ce 0x18441f2880f11d2)) (q (w 0x79c0be849d09e6 0xdc30785d1007e 0x35603980770c2e 0x13ea073c6070be5) (w 0x185c3f383c3122a 0x59e58880ce829f 0x17d4394807b0126 0x12742798415122a)))) (q (q (q (w 0xd24554815282df 0x5bc5af80070caa 0x182c302814f09f2 0x203c266809501ce) (w 0x1dc24e84f30c2e 0x79c0be803700e6 0x39e01f80d506a2 0x1c2e8804701b5)) (q (w 0x284c42d8455089e 0x13cc30b880f01ce 0xdc0398077093a 0x3541a881e702fa) (w 0x276c35a403f807e 0x234a039c37b1192 0x171423c82e10a36 0x84302842b00e6))) (q (q (w 0x2542e4852d03ea 0x245450985f30bea 0x1ce01b803f099a 0x1c0c5cb85410659) (w 0xc3c30b880f0cae 0x2a3403d816680ef 0x2540108bb102ee 0x17d401f855103ea)) (q (w 0xfc4fc807700e6 0x2ec423a4073806e 0x36e0fa802101ab 0x11d407d89d50da5) (w 0x13e2073c47b093a 0x39c48c88ab0b26 0x185c01b880f099a 0x11ec24e80db0932))))) (q (q (q (q (w 0x10c06740db807e 0x2ec401081c901cf 0x36c308834d08ea 0x11ec01f8617006e) (w 0x1cc31c8095093a 0xfc01b89f900ee 0x36e1478c0080e7 0x271c0098111001d)) (q (w 0xdcc015819d00be 0x72c52681f90a52 0x202c27d807b109a 0x185c10f8097106a) (w 0xae5178b8c801f 0x2a2c0158b790159 0x15fc2c0859309f6 0xfec1fe84150762))) (q (q (w 0x1ec30b8037101e 0xfc04a800f0152 0x241c5454097899a 0x73c294802b0a5a) (w 0x15fc27d85830b26 0x2de4056806310ee 0x203c054809706e6 0x2540078617006e)) (q (w 0x2232015c4cd007e 0x4c428e85a919ce 0x203c5458181082a 0x12541b58617006e) (w 0x1bdc0798a2f187a 0x15340fd8b8d05de 0xdc40784cd0a5a 0x73c039803f0c2e)))) (q (q (q (w 0x176461b860e80c7 0x133430b838b06ce 0x2c040d04097806e 0xfc0e7852900c6) (w 0xe9405f889a80c7 0x7e40fd85570b56 0x13941d740a98a5a 0xd62020c041017a)) (q (w 0x1144020414f9136 0x3b4272846e8083 0x9da076ca8b03ee 0x10437b80ed082a) (w 0xd3430380a9029e 0x17422c8331066e 0x16042c1800910ea 0x13ec2bd8a8701b2))) (q (q (w 0x185c407809700c6 0x133404a800f019e 0xfc03b802b00e6 0x2e04294405d806e) (w 0x1e2031c5a90a5a 0x2a605f80c302fe 0xbc40a7c2a10b8d 0x2a444d4153805e)) (q (w 0x14b40fc81fb0b56 0x18c20a81530a52 0x185c1e4857f0b06 0x13ec27a81cd012a) (w 0x2a6266800301b2 0x2a41b2836b0ded 0x185c407802b00ba 0xdc03b800f019e)))))) (q (q (q (q (q (w 0x1cc266803f012a 0x1432889c68057 0x14a444d842c80bb 0x2a6266854d0082) (w 0x2ea0a9ca8902e9 0x139c2d6806304de 0x1bdc0a980ed082a 0x160c2c986070152)) (q (w 0x17c43a85b309f6 0x271c099814d00b2 0x17404b880f08b2 0x185c015872d069a) (w 0xdc03b800f019e 0x1cc266803f012a 0x138c27281f680b3 0x1e42bf860708de))) (q (q (w 0x133430b836b0792 0x17e01f834d006e 0x1bdc5a8854d0081 0x37c0a9805f12e2) (w 0xdc407813301a6 0x25400780cf0c2e 0x13ec01f834d00e6 0x106266800901b2)) (q (w 0x13d4020814f0669 0x16400480d9015a 0x1cb41a6805d012e 0x3c06786170056) (w 0xfc04a803700ee 0x299a015c073099a 0x1c643c587651136 0x2b3c28e8cf68083)))) (q (q (q (w 0x10401e818109e6 0x24c49d86d70bce 0x33c30b880f0056 0x25401b8077001e) (w 0x2e62015c4cd007e 0x17e04a805984f6 0x1b5c01e81810261 0x220c236805f1276)) (q (w 0x61430b860f0bb2 0xdc03b800f019e 0xac0ff803f012a 0x339202fc4cd00e6) (w 0x33c02f834d00b2 0x25401b8077001e 0xac0ff84cd007e 0x24ec09586d6801f))) (q (q (w 0x87c067818500b2 0x183c19685d703fe 0x221c31083470b26 0xdc40784cd001e) (w 0x3e04a803f0c2e 0x12ac1bd80f1095d 0x4cc48c85690f26 0xd940ff8b910aba)) (q (w 0x167c46d81a90c42 0x184430783170b06 0x5ca015c4f90c2e 0x1bc409b8059834a) (w 0xd0c66280ce80bf 0x16454b8137178e 0xd1c03b833706ae 0xdc01f802b069a))))) (q (q (q (q (w 0x13340398095001e 0xf44a780c480c7 0x248c5ca871280f3 0x11d404bc0f30212) (w 0xdac1f584a500f2 0x13944dc859f06ca 0x1dc30b847b09c6 0xfc0158337068e)) (q (w 0x1cc04a800f006e 0x280c64d4079899a 0x25e04a809702e6 0x5dc067828d024d) (w 0x201407340438086 0x10c07980a99762 0x2a2056c0950302 0x4a2054c0f3069a))) (q (q (w 0xf607980a9007a 0x11b401e862b0085 0x13cc567844b1286 0xc8c03c8097015a) (w 0xd1c1a6807700c6 0x203c266802b066e 0x1cc0078095007e 0x1c8a007c617006e)) (q (w 0x4cc5dd802b91de 0xfc266832f103e 0x183c2e489650c2e 0x66a01ec617006e) (w 0xcc403b84390266 0x183c01f88db13fa 0x10e0078617006e 0x1e6c65789670da9)))) (q (q (q (w 0x160c473804280c7 0x185c01b80630c22 0x1b2a021c073007a 0xf4021877512d2) (w 0x62201ec073099a 0x16439d82a111e2 0x13e437381371266 0x9e441f869e8087)) (q (w 0x2a341ac899701e6 0x24c39484150126 0x18e21c88f1019e 0xd0c1378127132d) (w 0xc8c031835706b2 0x1334021833709f2 0x2184478853080c7 0xcd41a187c303fe))) (q (q (w 0x1641ab8133026e 0x185c031805f076e 0x1334021833709f2 0xf41a3834d00ee) (w 0x1cc01b800f007e 0x2a8433e84fa807b 0x16342ce887f0c22 0x13340078a2b007a)) (q (w 0x1cc30b8037101e 0x265c4ad86e0801f 0x10e2118b14807b 0x91c120813304b5) (w 0xd2c04a861118ca 0xdc01f800f199a 0xde40e800f8c2e 0xfe25589a70b89)))))))) (q (q (q (q (q (q (w 0x16612280bd0535 0x188a02fc30b0d79 0xbe417d89cf0402 0x1ce08182a880c7) (w 0x1de0f781e50a31 0x1d5203cc36b0e95 0x1d1204bc75709ee 0x19bc03740a9958e)) (q (w 0x2ee10387ce815b 0x17dc2c689790b39 0x2b540f88b9a817b 0x2d7417b40c594e6) (w 0x1a74359863481a7 0x37e14987f681b3 0x50425a8171128d 0x12bc25484790906))) (q (q (w 0x329c32540e788e6 0x3c601082ef01db 0x299a081c3b110d9 0x136a093c2790102) (w 0x8a2094c77f19a2 0x102c17a412b993a 0xbe206802f029b 0xf2a0a7c80f0e05)) (q (w 0xc48485bb0b36 0xbc013814c82a7 0x53657d8474805f 0x59e3cb83270ef5) (w 0x5be34e8bd10d5d 0x33c13c808113b9 0xbd40e9806f02de 0x820c2c81d099a)))) (q (q (q (w 0x5ba0c2c185005a 0x1334067806f1a0e 0x3cc0a6416f903a 0x5bc3ea8003032e) (w 0x5be40e84cd030a 0x1b320c2c7d70efd 0x136c094878119b2 0x1054223844515f6)) (q (w 0x6120cec0cf02de 0x6163c086cd0616 0xddc214866112a9 0x1b5c2598bc715be) (w 0x2f4436c86bf0d92 0x61426d84d707aa 0xdda0c2cafb0b4e 0x1e543bd86d30616))) (q (q (w 0xdc57d81850f2e 0x6164b386d8806f 0x1af201bc037019d 0x328c257817f026e) (w 0x1334486888f0762 0x20420d0c16f013a 0x135c1bc83d50966 0x2bec366847309b6)) (q (w 0x1b3c36986c90342 0x16840b780af07de 0x2bc57d88d0815f 0x15c414a8b268343) (w 0x19445d185fb0242 0x941ef817f0796 0x104415884e91946 0xc266890d111e))))) (q (q (q (q (w 0x1e02012c16f013a 0x2bc01281a117a2 0x9627d819d006e 0x1e04239847d01cd) (w 0xde3c787670e3a 0x20f4533817b1389 0x1c24257847902e2 0xdc2d386fd0ebe)) (q (w 0x111c20883730762 0x2742238909006a 0x94067806f02de 0x23140f98424806f) (w 0xdc2668181121a 0xd404e8003088e 0xa6201bc16f004a 0x30c03380590356))) (q (q (w 0xe1a033c4450302 0x162401984a108ce 0xa640d581f10072 0x19c08780c300b2) (w 0xa6201cc09d006a 0x9401b810f174a 0xf2c44b822280b3 0x16400182470996)) (q (w 0x19c03784fb005e 0x5bc01b809d006a 0xf840174059804a 0x27401a806700de) (w 0x132c1e58908805f 0x2fc5a8802f00ea 0xc01c817b00b2 0xdc033806f09f6)))) (q (q (q (w 0x940b7809d006a 0x16bc1628218805f 0x9ec5e387d71876 0xe616c81670252) (w 0xe45e3823904ed 0x19c01784150252 0x9408a8035006e 0x96067816f013a)) (q (w 0x3cc33484450299 0x5bc01281d905ea 0x214c266814c805f 0x19a417a80f3005e) (w 0x5bc04e802503b2 0xacc18586c0804b 0x2bec1ad82ef030a 0x32b4135826f1956))) (q (q (w 0x5bc04e802503a6 0x2d141b680d2805f 0x325422284cd1782 0x74c1358cad0136) (w 0x5bc017809d1956 0x7cc5e0402f804a 0x1114266818115da 0x6c45d38472806f)) (q (w 0xcc1b9803701a6 0x32ac017810f006a 0x325404d8cad04d6 0x5bc04e802503a6) (w 0x5ec67385f2804b 0x1f1a017c12f025a 0x127424f849708d6 0x5bc01a809d005e)))))) (q (q (q (w 0x43c1788003032e 0x944238025112e 0xf2c4fd8652805f 0x185c10d834b0256) (w 0xc3e4840d0822 0xce01184fb013a 0x22e201bc5d11249 0x4846608153099a)) (q (w 0x2740198037088e 0x2db4159802309f6 0x5bc0108913112e 0xce0178025073a) (w 0x9401981d90041 0x1b444c283988067 0xbc0128033006f 0xbc0e98020805f))) (q (q (w 0x211c003402f804a 0x74c001802f155e 0xce0178c3f0146 0xbbc16885f701e1) (w 0x28c43180050066 0x2f5c00181d3005e 0x11b41b8403383a6 0x278409683a30be6)) (w 0x43c0ee8223108e 0x764014803300de 0x2f5c0118031039a 0x73))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74961887318280648151580769),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1843423),(9,1080966727188471920),(16,136901748514982),(18,1117006519592214663),(21,128656686366746),(23,113812004331655),(25,9187487468835623526535),(27,16711983256),(28,9187487468835623346311),(29,14832582812),(30,12215091214),(31,1126003273485942876),(32,1080943082922696718),(33,62129655373841),(34,1062978719843836079),(43,544750443661985150461935739019),(46,9224214310052062003335),(47,702645112874147868),(49,960671695807917995167299452962),(53,136905372664015),(54,70729023424472431063023751),(55,123160269013145),(57,32439284318227),(59,56631425966121),(60,75264524660125465786835149),(74,131956496654414),(75,1053968769124950074),(76,70729798237268071574225031),(82,67103057766500568564629638),(84,1053968768856514614),(85,9150670557827942441133),(86,569520126145240954462455267481),(88,74962256289212361784475745),(89,616566683526024975989897142417),(93,3948067134974747607087),(94,1085496717980967118),(96,1744953355),(98,75264524664630714949877934),(99,70729798237272470224715911),(100,14315218391733132083217),(103,1425454),(104,12483526681),(106,12215058520),(108,72846082666500015677177872),(109,1085496718316134569),(111,8892389116999087227068),(112,16616688715104353277841031299877453839),(118,619045284277981164669074866322),(119,1013426478417846350),(129,1663035),(136,508950193299922958),(137,927827290380279867),(139,35),(140,1116994974383554617),(141,136904701649097),(142,12281413691),(143,9150648032680161534131),(145,1121521666642010272),(146,100615112966278),(147,450396249775161361),(162,14942159969718018203654),(163,8486502173637977514081),(165,1121528813869990040),(167,1126020865135575208),(168,1026944424327389391),(171,70126220951324129169359015),(172,16710910041),(173,213011),(174,102266795638811),(175,66800826086393288456257672),(176,15101305032),(177,8191286714466965872779),(178,56825306493165181198278796),(180,1080943082922958907),(181,1035949973978701963),(188,5301813270),(196,1053968770466955314),(197,72846045714492562034884760),(198,123616354679162591376637986),(204,94018043199622),(205,11677589530),(207,14905419600110310195234),(209,95117554827398),(217,194620672491619),(219,684626314707804176),(224,2089335797133173826439968242941962),(225,10846928735012546469894),(226,10847144907794660253702),(227,247613398214211335395356065807),(235,1040445325121503367),(237,100067437764751),(239,1035927981128999046),(245,16442548327),(254,579424854020289055635369484460),(257,2170465435547780508135207559380998),(260,481917598876090382),(262,10994520702001000833034),(263,10994736874783114616842),(264,2150183023526277184971203076702218),(273,999912930488664206),(274,9150670557277918281902),(275,1053944579064430763),(277,1053944578930204810),(285,1121520016770343085),(287,132506252337312),(294,2007219),(299,269901153960467280018316476444),(323,2271877479334687806636249575604240),(324,113259898847258),(329,8892389114798788903100),(334,1121515062055010352),(337,16616688732438838410733783525577801734),(346,102266863665299),(348,1008908581582143544),(356,131953878499355),(358,1062970470822207634),(362,56631426146342),(363,57181517660233),(373,1080992568865325106),(374,130299309187114),(377,71637267527380069558861966),(384,66524144779289),(387,3221561369),(390,66528037232687),(402,596756016009306079611418411184),(403,8120967248),(404,75264044999740250368745617),(409,1121531013564604623),(418,1117005969499996217),(420,810742502202146832),(430,720963),(431,247613398214211335395356065798),(433,9150404814659709632569),(442,1121526064352821429),(443,544997683829080120),(446,137455329837229),(449,12027736546106405347334),(450,4746655844469714477678319724257484),(458,108807751488354105707266086),(461,1744969739),(464,70730646949648141362258124),(465,16711819465),(469,8892330556458223673479),(477,74962293182703809349656776),(479,614091105900292574227858055366),(480,8670969628123868012742),(481,9224435015574619824334),(482,8633778851816526987292),(483,9224430507025914781835),(486,1004405533187612826),(489,152464280833507669327833401870289446699042),(494,9224457507731615899821),(497,132505983885488),(499,8855491099951259574315),(500,999913480378474635),(502,1121528812863414350),(504,132506990485703),(506,127005875159086),(512,1121528811051475117),(513,1121521666642026703),(524,123314603015258981840576578),(526,3959767069),(531,123709890822172),(536,2271877492634163252127011237855298),(537,569519521129041418775824752775),(541,837755298772500508),(544,9187564043226314383566),(550,1080987066072694873),(553,1121528812594897041),(561,8892375604000712237256),(562,134156593750204),(571,56630755057686),(581,102265051119690),(584,8264979098123574673466),(593,1058470170803527855),(604,13282196222757367775281),(607,68010268667061703579771020),(609,606659536323589113011028336785),(611,125359158263965),(618,3691200537),(628,9150670557827942711496),(636,1917155),(637,1884387),(638,130307833077937),(649,8228094636421025251474),(655,619045283982882823827117916327),(659,8486502187386772455563),(669,132506990485680),(670,14942159963120948363279),(672,103915124400186),(674,999913480378236954),(675,1085494517749383337),(677,1053968771675086944),(681,72846414644858892733243558),(682,1126029663242092732),(684,1080992019110232232),(685,1117020816129196200),(688,1663068),(692,59380809195562),(694,7181295642),(697,16846184619),(702,1062978720112394410),(709,2271899778879121177442568313651206),(711,75566756115029123348938932),(712,9187564045425672847533),(718,1085496717980844236),(721,3154403342),(723,101),(743,1675405039931916340),(746,16779092154),(750,66527500714073),(751,127558852329543),(754,9187577558970112729134),(755,1058471271858905241),(759,262473513392659557448776220682),(767,1085496717980836013),(772,1058448728581857422),(777,1085497266461343889),(781,14351864145614343323654),(782,8486502186836680622214),(783,14499438098204019736582),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(788,15089887040847405711394),(790,8120508433),(791,14499591230488700059682),(792,136905372663886),(793,247606446115881701997610811420),(794,8892357587953001930905),(795,262474119626483820735846744098),(797,3186983),(800,3186987),(801,9150670557278186832060),(803,8892389114799862546608),(804,1026944424998019217),(806,436893149621870606),(807,6510190618),(812,2028448957264014187361744988487686),(813,3187015),(814,14647165200672710262850),(815,1859806),(816,14942313105852063088706),(817,15052993570294320398402),(818,6899906528621179781254),(822,3691397158),(823,8486322025807343861928),(824,8670987631525918793884),(828,132503030833198),(831,1040455772629557383),(832,16710967394),(836,127008761258150),(837,132506923376816),(839,1116972981198831736),(843,7301964596777753263759890567290920),(844,14942407690241203339330),(845,9187564045425471750222),(849,5302206534),(850,123160135016604),(853,1040455762427920406),(864,810742502202212376),(865,1630296),(878,58830784954447),(879,9187505493132355174560),(882,1117025214175510701),(892,1548336),(896,837749804301860922),(901,1008886590141939808),(903,483353),(907,3959881757),(909,138002401157258),(911,1085489570551292105),(914,8855274878243026100282),(915,17780452848009836217045239751548026898),(917,15052993577442018426946),(919,117570471193480834744139782),(920,75264524664624667032158396),(921,66528238903352),(922,136351656902704),(962,1035926881885814886),(975,30790016966671),(976,30226060373199390167662626),(977,96218407903247),(978,8855473083357954695207),(980,125359158403281),(981,1085462629361762350),(982,2454431560583041301546289728946210),(983,58827831894033),(984,9150621011627119288416),(986,483350),(987,136351925075990),(988,7583760401),(989,123157785346075),(990,544999334170386520),(991,126456320278555),(996,1026937277300465809),(997,1058448728514674830),(998,269902968788123804504984715298),(999,463901001410535466),(1000,8412557571358463312011),(1001,100617059221639),(1002,100617059246215),(1003,7583760431),(1004,56631627628582),(1005,483383),(1006,1080949679992578107),(1007,788223397036744726),(1008,837755302262030383),(1010,483342),(1012,481917598943272974),(1013,132506923434153),(1014,544997683829014576),(1015,8302034746099316695182),(1016,66524144877606),(1018,114904267309070),(1019,132506923630800),(1020,1013431975908974745),(1021,1044962122311065775),(1022,136904768757913),(1023,1126032413766205642),(1024,1085491219751624864),(1025,8892357587953002414240),(1026,8412557571358933221526),(1027,1130530513351958694),(1028,8301854576272678174774),(1029,1058448728514699406),(1030,125359426871496),(1031,16779092188),(1033,1040432131183337622),(1034,1117015865104736310),(1035,1117015865104793657),(1036,14315123807345938333762),(1037,16779092156),(1038,1818811),(1041,8486326528306989678726),(1042,1040433780786364591),(1043,32989308706842),(1044,16779059407),(1045,1121528813467713752),(1046,8634112177562647789606),(1047,1040432130981970062),(1048,1035930179346415677),(1049,842269348726947979),(1051,7637758287067730985106),(1052,1116994972370288697),(1054,123155772080155),(1056,113262180548635),(1057,134702658117778),(1058,1035913683047768091),(1059,2040037),(1060,8633913992245639692430),(1061,102816619372691),(1063,8228090126223656927371),(1064,7584096329),(1066,3758481425),(1067,8634076139426088599690),(1068,999912930018443345),(1069,1085492869623087313),(1070,1117024661197946937),(1071,8191291231259122057351),(1072,58830784905258),(1073,8633913992245169733770),(1074,32439351566358),(1075,1548344),(1076,136351656902713),(1078,606267),(1079,1085492868750647503),(1080,32439284351002),(1081,75566128632955950789484595),(1082,1126029114626760843),(1084,8120623152),(1085,132506923581610),(1086,137455329837117),(1087,132506923532469),(1088,6577152055),(1091,137454792966325),(1092,103915594293390),(1093,96218677321870),(1095,8892330556458223648903),(1096,1085497268072218825),(1097,58827831918639),(1098,1085491220020134095),(1100,481917599077490714),(1101,131951059410991),(1102,12282150963),(1104,1080963428250878096),(1106,75264524592565423122784444),(1108,1080977167783157775),(1109,1121521666642092236),(1110,100616455241779),(1111,1085491219147604166),(1112,972877035515871256),(1113,1126034609567867034),(1114,1130536013192208592),(1115,1085496718115152076),(1117,8486313016408595357767),(1118,9224430507025579278504),(1119,8892344075503845859467),(1120,213017),(1121,824258249356419210),(1125,6174621755),(1126,1026944424662892697),(1127,132502963167313),(1128,1085481867526471705),(1129,126456051843095),(1130,58830046748701),(1131,69823878608786598065922194),(1132,8892375597952793968813),(1133,1126034609567867050),(1134,5301813265),(1135,3959660566),(1136,5301985306),(1137,2150183024130998385228195511517224),(1138,1126029114627186893),(1141,508966138500882511),(1142,6510280733),(1143,450586),(1145,1121528813870391501),(1146,1035925232752582790),(1147,8633913981795178242106),(1148,74055192791440091363262632),(1149,7181295675),(1150,1117021362663014448),(1151,544997684231815238),(1152,14026547292),(1153,75264635367607107359219900),(1154,5906153527),(1155,114906549289064),(1156,999913480378728583),(1157,8191286724910715617415),(1158,1085491219147604103),(1159,8486502187386772472008),(1160,69520909405732027682111622),(1162,136904701575337),(1163,1121523315976364201),(1165,1044962121035997319),(1168,876555),(1170,1121530463741853863),(1172,1121523865866739916),(1173,3758546994),(1176,1013431976244936864),(1178,8597218666330316988586),(1179,1121528814205984976),(1181,5301985305),(1182,12282380423),(1183,12483526678),(1184,8634076139976448901318),(1189,8892344075504718160017),(1190,1013431975707648145),(1191,1450044),(1192,1450040),(1193,132506990542904),(1197,450574),(1200,9187564038277304017072),(1201,6510043165),(1203,720921),(1204,991257),(1207,1026919682966642856),(1213,1171515),(1214,5906030617),(1215,792729753094414482),(1216,12281339927),(1217,62128917282895),(1219,753723),(1220,136905372786904),(1221,66528238559257),(1224,9224457533572756660429),(1226,62129319829521),(1227,237582),(1228,204517216632916),(1230,16711950549),(1231,2068998919981883390543564107759622),(1232,1269782),(1233,1237006),(1234,9187564043226314293448),(1237,7181402191),(1238,110016382137542807137108011),(1239,1085494518957547718),(1240,51132592922694),(1242,1468229559522017352),(1243,6912860182),(1244,1126036262123962585),(1245,122105972343531937550663714),(1246,15234662450),(1247,15772401851),(1249,2250768515762013560846),(1252,96768767647759),(1254,596756016009306079611753595033),(1255,14315123789751940145186),(1257,247613398214211335395356106770),(1258,6912933967),(1264,1121521666105114777),(1265,136905372664009),(1267,1823994135250690054),(1268,262471398731836522570574807046),(1269,62128917250127),(1270,1026944424931295389),(1271,68917073752784910748811421),(1273,16712007861),(1275,1126034062026694837),(1279,247605539200129040543652315146),(1281,5301780497),(1282,842273746773524627),(1284,1121515066954801321),(1285,16711876789),(1286,129207381631133),(1287,3959857177),(1288,1925342),(1289,136905372663977),(1290,14905419600110645796898),(1291,1126002723327918234),(1292,127005874855996),(1293,15089945614031377539106),(1294,544992186337779753),(1295,3959816221),(1296,1026942225639629000),(1297,43985767284783),(1298,1338782651207984607975840436797446),(1299,6510207053),(1300,819754099772031030),(1302,9187564043223428407462),(1303,10201784459),(1305,1085463728873414798),(1306,1058449279075868826),(1307,1085463729074946190),(1308,8191286724913870004363),(1309,8486322025257252274310),(1311,262466865186225991416331493382),(1312,129757137567931),(1314,8302034753246746378385),(1316,481942341645951023),(1319,1126003273486385299),(1320,1121528813870252205),(1321,9150639005139001606187),(1322,576949579732901759349121204358),(1323,98416425255046),(1324,16949685328359529442341665865445228578),(1325,127005875363990),(1326,788210208669253766),(1327,32439351566374),(1328,8892339564757392293904),(1329,8265082711149895884847),(1331,3689646078708750237710),(1334,7785111607),(1335,15369764953),(1336,1040455770549117063),(1337,1121528813870399654),(1338,564568668182836511250916311197),(1340,8634121188615428358312),(1342,103916332572838),(1343,126458401448070),(1344,15772426447),(1346,1121528814205788361),(1348,113259361722383),(1350,5301985302),(1351,720951),(1352,927843788289327131),(1353,1080966175620202523),(1356,837768498281513018),(1360,71335294353921087464898728),(1361,1117022462577959092),(1363,58830784946218),(1364,1040455772562309254),(1365,1053944577050624047),(1368,1117025214175502509),(1370,129207784300717),(1371,9224214306203972616334),(1372,1008908581582118970),(1373,132506923630768),(1374,58829241442374),(1375,58829241442318),(1378,1008919572671488015),(1381,15504023758),(1382,544997684231733304),(1383,1026944424327389329),(1384,127005875372207),(1386,1121528814205984944),(1387,9224457533572756398253),(1388,9039909001650465210507),(1389,8633913992795529773222),(1390,544997684567400496),(1391,544997684567400495),(1393,72846193360510996046348500),(1395,486447590205251631),(1398,1013423729169260689),(1399,9187564026180326891665),(1400,58830784872486),(1402,1116992773347287094),(1404,123155503849561),(1405,136354475475033),(1406,1080994218401956011),(1408,1004405533523132563),(1409,1053965468308422745),(1410,96768768655499),(1411,102266863780006),(1412,73753330487613782400401580),(1414,8892344075503443116185),(1415,1085491219280551951),(1416,128104850071694),(1417,8634076139426289926282),(1420,136904567423128),(1421,8855364996965891448886),(1423,1026921332435419304),(1424,1103507266723184821),(1425,72846451628415734097707150),(1426,1582191371073917348503010435743750),(1428,58830852251686),(1430,1040455772025577647),(1431,130305752514731),(1434,8486340044054479618216),(1435,16175112368),(1436,614091105974070521880817033383),(1438,9187577558970112794774),(1441,14462490573459618586630),(1443,8412526041763293757582),(1444,1116991675178483832),(1445,58830449401898),(1446,74962256289192566078259256),(1447,1058442681200779430),(1450,1126032412759138461),(1451,1126036262459244717),(1453,124806650757288),(1454,8412557571359201657000),(1455,1026919682631073959),(1456,247606446115881703097323814922),(1458,544999334170386488),(1459,62128917282833),(1460,109413689245831),(1461,8412557571358731862166),(1463,18777373921608059924081185396179214370),(1464,134156257820859),(1466,8120377366),(1474,846779546565165203),(1475,8855491099955487432747),(1476,2028374673607142817089751238328326),(1477,127005875388591),(1479,121509860958346),(1482,100617059377302),(1483,1026919682631098536),(1485,75264524642109965081100456),(1486,927843781712404495),(1487,1008919573410086987),(1488,8633913996085943459883),(1492,70729023428980979902242951),(1493,8707854096975793406098),(1494,12483526683),(1495,102264782405655),(1496,12215058455),(1497,8634004068080235757582),(1498,12483526670),(1499,463901001410535438),(1501,100617260572810),(1502,1085497266461581488),(1503,43435675926575),(1505,3758546982),(1506,136123914136696357036982884273683326713862),(1507,7583793199),(1509,1819518574713471015),(1510,127005875363899),(1513,1080966172666945587),(1514,66526963687497),(1516,127005875183751),(1517,10847144907794660253719),(1518,138005421334744),(1519,8523395675534191108231),(1521,932341891634380939),(1522,14351864159359312551942),(1523,136905574195431),(1524,136905574064281),(1525,1085497267669303441),(1527,100609340956698),(1528,68917073752784907527233681),(1529,4027015223),(1530,91812912316438),(1533,1126036262459547853),(1534,14351864157160289263626),(1535,8412728726838752960665),(1537,1126032409806348445),(1539,10884029392041627942946),(1541,256731570193645609),(1542,3959832605),(1546,6510215197),(1547,3691102215),(1548,2028404386283927211470834052063238),(1549,481918149437308975),(1552,132506923434160),(1553,66524413354022),(1554,1085495068646301872),(1555,4966629391),(1556,1013431976445845649),(1558,7181492274),(1560,9187577550722299035792),(1561,136905305669813),(1562,110016382146554955670323242),(1565,544997684231667760),(1567,102266863739049),(1568,19940691821695221934719340174572306466),(1569,5302083631),(1570,481918149437284378),(1571,247607957051781782249547120655),(1572,1035911484024823897),(1574,127005875363866),(1575,102264245444630),(1577,6973711533059362496566),(1580,113262180294678),(1582,1171478),(1583,136351656640541),(1584,96218677100604),(1588,548886),(1589,96768164479022),(1591,932356183070220359),(1592,75264524651119363426238638),(1595,3691323409),(1597,247606446115877198397983440924),(1598,1777719),(1600,932341341543014539),(1602,837753100084912186),(1603,1080943082922696719),(1605,702645111263797276),(1606,1121528813870096557),(1607,16710516758),(1610,932341341542989959),(1611,1810458),(1615,8120967260),(1620,1121528812259319953),(1627,74962256293718160636829871),(1628,1008908579233275962),(1629,14462706763836066160646),(1631,247610677356250354299502420008),(1635,75263860491747876582695066),(1636,1126032412759253165),(1641,1116992772810154000),(1642,1117015865373171770),(1645,62125561430054),(1648,62129386946607),(1655,9187564041576711389341),(1660,8120664119),(1662,355825054036115463),(1665,123157786050656),(1669,123157785837626),(1672,824241199140651034),(1673,1121515066954801318),(1674,3959660558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283c4e78be51181 0x32145d7847480b3 0x19e01780390e9e 0x1d616488c10dad) (w 0x121c4588a091669 0x249204dc5db08f6 0x3cc17a81cd11f2 0x26e49e809b08ea)) (q (w 0xbc04d870f0d99 0x26e03380390066 0x1d943c5871900b1 0x1665e383590dae) (w 0x13e204ec5431235 0x1d2057c67f1502 0xcc01c80cf19c2 0x246c2968415015e))) (q (q (w 0x22b203ac09d005e 0x50c0b985c701e6 0x76433f84f500ce 0x27bc2348c3080cf) (w 0xdc4455893109d6 0x19c26683c117be 0x152428584f900ea 0x19e1c4891b0cfe)) (q (w 0x2fa4421810f05e1 0x5fc1944075800a 0x2760b98bad189e 0x1f4c43185771215) (w 0x28c0e98c951052 0x272057c4cd0006 0x1d401b84cd01e6 0x31c205fc0af019e)))) (q (q (q (w 0x28842cb85b7059a 0x110c03584991156 0x1401b8067121a 0x2eaa061c0af00ea) (w 0x12644558a2107be 0x131421d40d3800a 0xec406984eb0962 0x164201833d1212)) (q (w 0xdc26680110186 0x2fc05780cf00ea 0x1645d7809c80b3 0x33c03a8037099a) (w 0x217a02cc02f015e 0x10cc17a4075804e 0x164019806700ea 0x1442180ec80eb))) (q (q (w 0x185c02c8039005e 0xfb203ac075127a 0x17c204ec3ef08f6 0x131c19986150b62) (w 0x287c1ac86e9066e 0x136c21f874f14c6 0xe458c80cf013a 0x1d420a802f0066)) (q (w 0x16404d403380b2 0x31a019c0670066 0xa2c13340398006 0x192202cc1d30426) (w 0x6a44504067801e 0x26e13d87ec80eb 0x2762778bff09d9 0x2be5af8b5b14e5))))) (q (q (q (q (w 0x15cc4038b691551 0x30e624877a817f 0x24d2063c07b0c11 0x1c52069c23d191a) (w 0x39e0c881951696 0x2f92076c1390de9 0x1fe0bb817300fe 0x130c25f80711611)) (q (w 0x3c277894d159e 0x283c60c4071898a 0x45613a830681e3 0x1f32090c13d095d) (w 0x9c3e5412987ae 0x31c0ba4027805a 0xa4a063c35904de 0x7d456d412b8d16))) (q (q (w 0x6d456d414d834e 0x59e080817882a7 0x185c13484070b01 0x104c034885682df) (w 0x5ee0ff826482f3 0x13a2095c12b1841 0x2af20c2c3650b2e 0x5342de419786e6)) (q (w 0x68613c869c833b 0x20620d2c4430785 0x1cea0e5c4b3096a 0x1dd20e6c6a70106) (w 0xe120e7c6bb0106 0x25f436641d1801e 0x200c40689cc83b3 0x110c20741dd961a)))) (q (q (q (w 0x16ec29d855483c3 0x55e0ab852483cf 0x3e635e80f9127d 0x31a0f7cb110be9) (w 0x31e2fd8a4f066e 0x1ec42b8b130719 0x1409980c702ea 0x317a002c5110012)) (q (w 0x23bc3a440c79602 0x52406386f483e3 0x1e5c40981f0818f 0x35c06e80c7000a) (w 0x58c0f840058266 0x31e09981d70d1e 0x5ac347802f03e1 0x3182063c0c70266))) (q (q (w 0x28d206bc33718ba 0x144a06ec5fb10ea 0xec42c18a39023e 0x1dc5b0856b0ace) (w 0x1e6c57884f706e6 0x2e14347804901ba 0x13ec1ad8359058a 0x9bc0da81d30f2e)) (q (w 0x1e3c134826d105e 0x37606b824f061e 0x1a3c00282b70655 0x35c06e80a10146) (w 0x31745fa826c81bb 0xcac15080dd0e92 0x293a06bc9a101ae 0x99c13785f90df2)))))) (q (q (q (q (q (w 0x222c64080a30d1e 0x526084874881bb 0x6d419a82a10cd9 0x222c051868f000a) (w 0x3740e487491902 0x42406b40dd8bf2 0xcd415b81638e92 0x68a002c0050bf2)) (q (w 0x90c4448be30146 0x37450b83311692 0x2dac0a440a3800a 0x1e4412180d701e6) (w 0x35e002897f01ba 0x3743c88b5d02c5 0x37605180d7065a 0x374123811f018d))) (q (q (w 0x28c4bf80d7065a 0x742002c5f9000a 0x1f741ac40a38982 0x11fc1af40c78eb2) (w 0x3763cf835a81af 0x47e0a083b9095d 0x1d520b1c13d02cd 0x238a0b3c75911fe)) (q (w 0x5ae0f482ab05f2 0x29e20d1c28b169d 0x3c27641d18bee 0xc64117835883a7) (w 0xbe416e86230676 0x1f743ac41d785f6 0x7ce0ff887083e3 0x184430785971641)))) (q (q (q (w 0x15a439d41f78362 0x2fe0ea80be83f7 0x1dc4100c4f70acd 0x7fc17642198ede) (w 0x160c0ff856f0432 0x4044e986a28437 0x2f743cd848908fe 0xdec4ea89b708f6)) (q (w 0x1e4c2b787150f0e 0x7fc2c182190436 0x7cc3ab42198ade 0x1d5c0a1856f0bf2) (w 0x89c10c80bf0e8a 0x2fe2b782410bf2 0x1d320f9c5f90455 0x3ac0b6421b8ad2))) (q (q (w 0x8a6155866c82db 0x6d40ea821b03f6 0x2fc10c81ff0b06 0x2aa42b78241044e) (w 0x15bc001821909f2 0x9042b781f30bf2 0x7ce1b2838c817f 0x7ee3c089630de9)) (q (w 0x12dc64f42198eb6 0x91619e88268487 0x1d3c39e824b8272 0x308c37042438486) (w 0x2f9c10c82430dc6 0x180c0ea88d702da 0x19400485fd0c02 0x143417988bf00b6))))) (q (q (q (q (w 0x2c140da8b2f00c2 0x2fc30b83e909fa 0x9042fc82270456 0xc030861d0ade) (w 0x185c2fc822b165e 0x18605f82410ade 0xf942fc83e90455 0x90405f806115fa)) (q (w 0x2ca2030c6170ade 0x7e40a6416d8a5e 0x7e63d48614829b 0x17dc27c86c30a55) (w 0x5342ac421988f6 0x5362fb85f90752 0x2a2113c0970b81 0x2c1c2e085c50556))) (q (q (w 0x17e42e485d3044e 0x1ec42c42278bee 0x17dc54780a88487 0xef40e0425b88f6) (w 0x2ca457388610b0e 0x1d0c5d082af054e 0x22042e387450e8e 0x169c23d835d04b6)) (q (w 0x1cda12dc5f90bee 0x99e3ab87551492 0x33c0d48b0704b6 0x14b41d4814d0ab2) (w 0x17dc10c82270be2 0x10a45b7414d8bf2 0x1d3c55c84d68433 0x1d3c4f5874c844f)))) (q (q (q (w 0xaac44c425b8eb2 0x1b8423d88ec84d7 0x9de4f5874684e7 0xc7425780550e5d) (w 0xcf409c841d0192 0x10c204873a80ab 0x1d1c2c183e507be 0x1cdc2fc8bfb1372)) (q (w 0x1d2440686a700aa 0x127424d88cd00ce 0x1d0439c86fb0e7e 0x11d400e8373001e) (w 0x9cc39e847b08e6 0x11ec23a8bb10dc2 0x32623d80d480ab 0x1d140e68415157d))) (q (q (w 0x19c04e87f91012 0x3c064817d0bce 0x15602a8741098a 0x186c0a080c102e9) (w 0x136c26b83910396 0x32623a8101020e 0x1ce437d873f08e6 0x35602a873d08f6)) (q (w 0x4e65d88af508e9 0x3172139c17f17e1 0x154139428d9762 0x28d2139c741001e) (w 0x29d40e9429398a6 0xa1414e8734852b 0x1a9c0be84150533 0x131461484ed09d6))))))) (q (q (q (q (q (q (w 0xa6e02a8747001e 0x22540e68bb102ed 0xaa62518736853b 0xfbc0418bb30fca) (w 0x1cec14681e08563 0xaa43a2428d8562 0x1cec0e683b70fca 0x10c424089668553)) (q (w 0x12a41e782a907de 0x49c3908561051a 0x134439c86fb0e7e 0x1b1435385a109f6) (w 0x12c44f684e1071e 0x1543a0817d053a 0x12a2146c29b04e6 0x2754083874901ae))) (q (q (w 0x5dc1c789e302c6 0x1cec0e684b113da 0x9cc146880103a6 0x1bec39f87430536) (w 0x2ec206bc0550e82 0x1a9c501800f0c6a 0x74e39d874104e6 0x17042e382c31449)) (q (w 0x744f3867b0366 0x1f9455f80cb0282 0x73450188dd0222 0x1cec39c86fb0d4e) (w 0x9cc39d86a70846 0x35c28881d30e8e 0x13b40be8298803b 0x1a9c20a84cd00aa)))) (q (q (q (w 0x27b42218747088a 0x32e3a0801d087a 0x27bc0be811b0271 0x35c02a874109e2) (w 0x7600e80cb099a 0x32e3a78ab909b1 0x1d6c3a781190e65 0x33c0428bb681af)) (q (w 0x3322042c26f0516 0xd2c55141118bf2 0x109c30a411b835a 0x216c3988ae28273) (w 0x3c26286150ba2 0x6ce1a88599035e 0x1d3c3be80bb0ef5 0xa2c06781d109b6))) (q (q (w 0x1cc446c841504de 0x69c16c847b0bda 0x166408886150ba2 0x1d5c36e875483a3) (w 0x74e20a85c50556 0x69c56a828b1735 0x33c536826684e7 0x16ec2db828b0a5a)) (q (w 0x744318827303a6 0x2d5450685c909f2 0x166416c81110c2a 0x33ba088c1b306a2) (w 0x762146c111035e 0xa3423d89e109ae 0x6cc08884b10992 0xfc44d74111835e))))) (q (q (q (q (w 0x6cc0d784c68367 0xd445ab85f709f2 0x17a20d9c5990222 0x464363863519aa) (w 0x6bc16c898b14da 0x17245ab86170236 0xd440d986150222 0x29b43ad41d98b32)) (q (w 0x6cc30a85c903b2 0x4441a885990236 0x1d6c05d87968367 0x33c13788fd10f2) (w 0x17dc0d98ab10dca 0x166416c811b16ae 0x89a088c11106a2 0x254a0d9c75b1972))) (q (q (w 0x7ea0ecc4db082a 0xae40d981d9090a 0x2aac0a1826a8367 0x17dc2fc81110fc2) (w 0x16640d98181019e 0x2f0a0ecc5f90222 0x13e42218aa9036a 0x2ac53885bb0366)) (q (w 0x17e408885990516 0x2ae0ec85f709f2 0x17e405587db0231 0x1c5c3a640ab85b2) (w 0x9bc39a41b38dce 0x65c29541d985b2 0x2fac0c14197836a 0x13e40cb8a5f0196)))) (q (q (q (w 0x60e20a82d910d2 0x60c0d984430315 0x16640ec86e50b76 0x21a42fb85f90222) (w 0x1d5a0c1c2d90156 0x60c0c5c6f10e2e 0x44416c80ab10d2 0x3e2055c5f70bf2)) (q (w 0x4442fc8357067a 0xc0207cc2d910d2 0x1b942dd8415032e 0x13e42cc874d03b2) (w 0x17dc16c88690316 0x3e4363875b0222 0x2ae424841838bf2 0x3e43ad8183047e))) (q (q (w 0x3e605585f90222 0x25442dd84150195 0x6bc16c811903ba 0x17e430b81110b32) (w 0x2f8a055c0f90156 0x1f6c05540cb842a 0x1bc412587568157 0x3e62fb85f90222)) (q (w 0x185431885c903a5 0x17e422483e303a2 0x17dc27c80ab04e6 0x60e2cc85bb05b2) (w 0x62e4388aa71089 0x62c31885ed03f1 0x69c33780d303fe 0x2ac1398111035e)))))) (q (q (q (q (q (w 0x3e416c85f709f2 0x34e2cc85b90b76 0x33c1358a491089 0x4442dc852d01a6) (w 0x17dc27c80ab04e6 0x34e07c82d90b32 0x9ac10387cf1089 0x34c137828b019e)) (q (w 0x13e405582730222 0x3e416c85990bee 0x1a1434b85c681a7 0x3e617c82fb0c52) (w 0x174425e88ab1205 0x60c60a83710e9e 0x14ec2dd8337082a 0x25c07c895106ae))) (q (q (w 0x1b8c3a886ff0eaa 0x2ac2ed827301a6 0x16842fc85f709f2 0x166411681af05b2) (w 0xcdc0f340ab8222 0x1bfc07c895106ae 0x166411685a10ea2 0x9d462040d38156)) (q (w 0x84c3374183837e 0x1f640c1418b834e 0x25440c580cf037e 0x8b416c85a106b6) (w 0x3e416d87d88307 0x170c0c982a50306 0x34c1a58b710b92 0x34e2cc822d0b42)))) (q (q (q (w 0x17fc2ce83ef0d35 0x2a142314183835e 0x18c43b881978bda 0x1ada0d9c599035e) (w 0x16640f38453010a 0x2dc42e881b30156 0x13dc04b834b1482 0x60c2ed859901a6)) (q (w 0x464433408589f6 0x34e2cc8b570236 0x235431881970edd 0xd2c5208b710962) (w 0x2143aa87930dde 0x6bc16c80d30306 0x13ec05581110b32 0x211412286ee810b))) (q (q (w 0x65e125808481a7 0xf120d9c4f70de1 0x18345ab85c90306 0x6cc07c41838b32) (w 0x8f41ab887b05fe 0x1b6c3758183066e 0x21415580d3032e 0x44411685a109f6)) (q (w 0x26f413940858156 0x16643068b570b92 0x60e40b82b881a7 0x32344138cf901d9) (w 0xb6415580d3066e 0x34e04280ab0222 0x37c308844f0d49 0x150c49b8c8d09f2))))) (q (q (q (q (w 0x3b62cc81af04e6 0xcdc069811906ad 0x2140768b570236 0x2ac088859905b2) (w 0xb945ed82e2810b 0x34e2cb8bbc8157 0x185c293871b121d 0x1ec3f2870081db)) (q (w 0x46e3f287368223 0x17020cbc4851599 0xe5c16b41b388c2 0x74e5888b4683a3) (w 0x76639d82770e79 0x13e20eec48306bd 0x79e52e8aa90442 0x278a0dbc1b70d5d))) (q (q (w 0x1db20fcc9a50882 0x203c41484b11356 0x142402287890bf2 0xcf409c40458a1a) (w 0x14342878369066e 0x7ee45d8abc8273 0x9e42df84550691 0x6bc0d581b104de)) (q (w 0x9ec3c6850d0a16 0x143c5f48036848b 0x11d40798822806f 0x1e144ea876d004a) (w 0x960d881ab035e 0xd52139c9bf0f11 0x17842fc860d066e 0x9413984f70b82)))) (q (q (q (w 0x3c02280cf048a 0xdc3c8850d0a1e 0x6ac0d881af0f0a 0x6ac1278b34804b) (w 0x241c3c640458362 0x1eb4457880f01da 0x8142b181b30eda 0x15f43c484f711f6)) (q (w 0x11406787d5071a 0x12bc36883b107a2 0xa9c0ff84b112d2 0xda418e831f0956) (w 0x1d84386850d06da 0x1d4c0a181390f0a 0x940d581b1035e 0xa5a012c0370f22))) (q (q (w 0x6ac2db8b3708aa 0xde286850b035e 0x1c3427f81270d65 0x6d42ef40458ec2) (w 0x3bc049825d1446 0x9141b78415008a 0x142428587fb019e 0x9740da8524808b)) (q (w 0x3b628585090126 0x1ec20783b1184d 0x148c0da837304ba 0x3b43b680950a4a) (w 0x33c1228037008a 0x142c28480250ff6 0x1d4c09c8bf2804b 0x6c44238362806f)))))))) (q (q (q (q (q (q (q (w 0x206a022c1af0356 0xda022c04510ce 0x943a080450bf2 0xde4a78b36804b) (w 0x206c25889011169 0x143c01b83370c2a 0x943bc850d0a16 0xbfc2428376806f)) (q (w 0x25610c84d8808b 0x1fec42380390161 0x943bc850b0a12 0x17542fb8617006e) (w 0x3b43ed874081db 0x107c0fd40ed8ea6 0x6c4076876d1596 0x943bc81af0356))) (q (q (w 0x17dc3c480370f1a 0x51425540ed8baa 0x5c3c281b9033e 0x18543f485250962) (w 0xcdc19c833b036a 0x9ec103835904b2 0x17dc3c480ed019e 0x13fc28785090baa)) (q (w 0x1d84386850d0a16 0x1e340d781b10356 0x203a01bc753006e 0xde25880370bf2) (w 0x1de426b802514dd 0x19c012c037004a 0x19e3eb8758806f 0xa7a076c17904d9)))) (q (q (q (w 0x941b840ef987e 0x54601281508273 0x23320bcc0251155 0x9400641ab804a) (w 0x2e012800a801b 0x22da003c025000d 0x9436f41af804a 0x6e601289e08363)) (q (w 0x2b3a0fdc025098d 0x944374219804a 0x9ce0128b38848b 0x2e5a13bc0251541) (w 0x9458f428d804a 0xa6601283ba852f 0x27b214dc0250fa1 0x94591429d804a))) (q (q (w 0xac601288048553 0x191a159c025168d 0x9431a42b7804a 0xaee012896e8573) (w 0x1a6a166c0250f91 0x9405942d1804a 0x7f601281fc8167 0x100a169c02516bd)) (q (w 0x9409142d7804a 0xb6e01284628247 0xca216ec0251251 0x9403c42ed804a) (w 0xbbe012858e80f3 0x2ba06fc02501bd 0x9404e40af804a 0x1c60128070813b))))) (q (q (q (q (w 0x4aa179c0250649 0x94051412b804a 0xa5601282948147 0xd6a012c02503a5) (w 0x42463441d385be 0x9bc19b812a85bf 0x4ae17f835b19f2 0x13aa108c2310421)) (q (w 0x171a17ac4cd0146 0x3cc634430186c2 0xc1c44e8300860f 0x5da16fc2df0e72) (w 0x592180c35b0f46 0x1b3202dc06500b6 0x237435a406589aa 0x4c3ac41658ede))) (q (q (w 0x1f2c40581de8027 0x2adc50b82b2860f 0x25218bc21f1016 0xa0c31984b705be) (w 0xdcc482409584fe 0x2f1c42e83568633 0x1dcc1a287d68647 0x74c39f8a66864b)) (q (w 0x2a34049825d031e 0x74e192827b05be 0xb7c048808b0c35 0x23840288bfc8117) (w 0x273c045825f05be 0xb8c43c80cd0582 0x1e943ce885d05ce 0x74c3c587190e8e)))) (q (q (q (w 0x267a045c323064a 0x120c025813d0032 0x11d40bb817308f2 0x2f443f409185be) (w 0x12c4d88658817b 0xd7c1fe84a9095e 0x74e16f848908fe 0x63c0ca82d50e21)) (q (w 0x47c5fe81ca832b 0xb7c26d84d70836 0x72c1c98abc85ab 0x82171c2df09a6) (w 0xbba0fac5f503ea 0x4cc18b40bd817a 0xbbe4ad88ef00f6 0x3452191c1f106ad))) (q (q (w 0x31c18f832584a6 0xca60f886f30eb2 0x8bc0f480e11a29 0xc7c19180c7054e) (w 0x1e2c38c8173063a 0xb7c0f886f30eb2 0xb8423c40c79526 0x311c12c40e195e2)) (q (w 0x1e62104c2df0412 0x126c14e42e189ee 0x1dcc4ea8794853b 0xa5414e809c8647) (w 0x1334522409d82fa 0xa762fd82ee852b 0x5ca177c00f1851 0xed4254432b8592)))))) (q (q (q (q (q (w 0xedc4d68b4a865b 0x47c03e8434865f 0x72c32e8bfd0ce6 0x80a198c2df0966) (w 0xb7c34c420385be 0xd0616f8624866b 0x19821a1c2df0c4d 0xb7c40c434985be)) (q (w 0xd7616f866286ab 0x187a1b0c2df0c35 0xb7c4f3436385be 0x70616f81c086cb) (w 0x14f21b4c2df1789 0xb7c5fe436b85be 0xdbe16f8be486db 0x299a0a2c2df0289))) (q (q (w 0xb7c2c5437185be 0xe1e16f8726870b 0x1e82151c2df0545 0xb7c395438985be) (w 0xe3e16f84188717 0x49a1cbc2df1649 0xb7c078412785be 0xe6616f8a2481e3)) (q (w 0x72a03fc2df00fd 0xb7c06441cb85be 0xc4014840c8193 0xc600787f88053) (w 0xc5a16fc4cd117d 0x3c0d843178bf6 0xe762fb87fe8363 0x2b6a1cfc00f1055)))) (q (q (q (w 0x17dc05e43a59752 0x260048056817b 0x15e0ba89c306b1 0xd641ab828519a5) (w 0x296c08681e6874f 0xea61b0835483cf 0x154a1d6c1d51459 0x1b1a1d7c1d50522)) (q (w 0x1a721d9c74d1276 0x2ebc4db43b981f6 0x18621ddc74d0eaa 0xca21dec5f7001e) (w 0xdb431143299526 0xc6c028831c8783 0x13dc19d80f88787 0x1e6443c835906b6))) (q (q (w 0x23ba1e2c7190f16 0x1342f743c98592 0x21c43f2833b079f 0xbe417d82ab063a) (w 0xf6e1b0862287af 0x41c08081410685 0x5dc0ba84b50716 0xd7a1f0c4d909b6)) (q (w 0x58c351848308fa 0x1d1a1afc37b13aa 0x1341cb43e397a6 0xfae09983cc87cb) (w 0xe5a173c2fd05cd 0xb2c1ab43ed809e 0xdc2165c5cf0606 0x7d4504430384f6))))) (q (q (q (q (w 0x5d419884aa87f7 0xd840e5433182e6 0xfe400c83930807 0x47c09e84a707ee) (w 0xb54246835487ef 0xcc21fcc11f06da 0xcc620b841b083e 0xce419d81e3050d)) (q (w 0x102667c88790fe2 0x33a205c1ff1a21 0xa44067440d813e 0xbe0178038882f) (w 0x10663da8a2707f1 0x17aa20dc0190685 0x27da211c4db119e 0x4f40b944258bf2))) (q (q (w 0x5c00c8af0884f 0x144029856a8857 0x14e0f48c0a80a3 0x12ac64282a107d5) (w 0x1b3426989870b8a 0xfae26c86cc83d3 0x17240f4842d8962 0x16b425c85a88863)) (q (w 0x18442c185c109ee 0x28341a886831606 0x12dc25a86bd0692 0x1b3c57c861707d6) (w 0x7a4366848308fa 0x10b20f4c4310b92 0x174422981b70842 0x1b3423d8afb0c62)))) (q (q (q (w 0x6dc2008610836f 0x113404285990d8a 0x6de57d861703d2 0x171401f82ab0d8d) (w 0x322a01fc6c50c2e 0x2ec41a68173026e 0x1b345368c85007e 0x11ec57d83fb0d8a)) (q (w 0x11e4025841a807f 0x2ec41f0842702e6 0xfc25a84d30716 0xfec36686bf0d9e) (w 0x6dc360847b15f6 0x17cc57d85c90ba6 0x121c01fc47b15f6 0x7a6387803e836f))) (q (q (w 0x4cc41e829b0cc9 0x2bec26780331182 0x6dc0f4874f007e 0xf34663828c8537) (w 0x194099883d10e6 0x7a4647874f0542 0x3f457d847b0c2e 0x6dc01f829b0e7a)) (q (w 0x11e428a82e680cb 0x1cf448a80fd0186 0x7a43a785c103ea 0x17cc2e481b7007e) (w 0xfe23d8afb00ca 0x19630b88b30be5 0x259c01fc00f007d 0x3f61b98b2c8187))))))) (q (q (q (q (q (q (w 0x11ca0dbc33b14b1 0x3c36680c98192 0x30c35f86cf007e 0x840e48296807f) (w 0x101c40582b28187 0x196c0e541c98946 0x136c2398391136a 0x24841b041e989ae)) (q (w 0x49214dc1cb052f 0x1ec41982e79096 0xb9a1a6c03f02ee 0x1ec66a883317b2) (w 0x1bc0ea81770f6a 0x3cc52d42e7807e 0xfc03782e706a3 0xd8c0c986aa85cf))) (q (q (w 0xe0c18b866709f2 0x4cc66a83930032 0x11e4213807b0096 0x4244ad88ef0fb6) (w 0xfc03782e7102a 0xb9e26783ef0a22 0x1ec4178bd903cd 0x79e0ea803f02ee)) (q (w 0x3764ad881701b9 0xfc037835103cd 0x37606e873c83cf 0xc5e01f8a5b00dd) (w 0xc5c2d381e901b9 0x133c1f7847501e6 0x24fa173c2e70a22 0x2f9c14f82cf00b6)))) (q (q (q (w 0x2c1c53e8837042a 0x43452b8843187e 0x2b4401081e701e6 0x7545ec8a5b1716) (w 0x86173803f00de 0x16e0e283410c7d 0x1960328ab70565 0x9b413482470a3d)) (q (w 0x185c50582b3042e 0x7160bb807b122a 0x2420f3c47b1415 0x21240da82e90326) (w 0x5cc0ae81e70566 0x19210bc17700f6 0x11ec0e240658c2e 0x1ec03287bb042e))) (q (q (w 0x1bc0b981770266 0x11ec48a80210a22 0x133c1f7803f05ce 0x12bc51f8174838b) (w 0xa4c01e42178c9e 0x85c099817102ba 0x1bec08381010abe 0x72c196403d8212)) (q (w 0x24841a183610716 0x1cf4241803d0e8a 0x42408081070df6 0x133c1f785a7038a) (w 0xfc037847b122a 0x11d401ec02105ce 0x3544c481d8838b 0x8417381c50212))))) (q (q (q (q (w 0x7a439e41c5807a 0xfbc2d384750212 0x1444010803d038a 0xf61a9816a8043) (w 0x2a3c39b416b90ca 0x4345ca41c599aa 0xfc4618a5d0552 0x4240b5838883b3)) (q (w 0x1ddc3b4874f0e7a 0x21fc13b42478e12 0x101c0ec426d8b1a 0x1f5430b83c7073a) (w 0x1bc01084fb099e 0x232c06b41d9807e 0x1a941a784650b92 0x13a4136828d0962))) (q (q (w 0xec41ff82d10fd6 0xfbc2c6887b073a 0x13ec2678ad71322 0xfc03786170042) (w 0x1f6c40a40d783b2 0x4b414e80d484db 0x174013802301ca 0x72420383070f96)) (q (w 0x76406b821f0946 0xfc03784cf15ae 0x9e01084fb0c2e 0x30fc45e84070565) (w 0xf1c01f88c30392 0x1bec10b405d8c2e 0x11d40848101020e 0x157c0e2826d0286)))) (q (q (q (w 0x133c55a805d07de 0xfc037802109f6 0xe5c0e58b6681af 0xe4c1c0814106c2) (w 0x11d40b9842702ee 0x1bfc39b810908f2 0x93c3ac87550ea2 0x920a0c03f00de)) (q (w 0x282c3f285f500f6 0x1bc01084fb156a 0x2a3c06a4025807e 0xfbc0a0802508f6) (w 0x133c0138ab500ba 0xfc037802109f6 0x2ad402e8d0301ae 0x1bc01084fb099e))) (q (q (w 0xd40af4025807e 0xa7c18384250ce2 0x6a450b88db068e 0x7240b7840707fe) (w 0x174012821f0946 0x185c2678027156a 0x8427d803f00de 0xbc41508c2c804b)) (q (w 0xd82013c4850f36 0xd0a01ac101020e 0x193c1c58101020e 0xbc202ec1e90122) (w 0x3cc25880d7829e 0x185c23a84ab029f 0x282c3cb415f8286 0x1e140af847b090a)))))) (q (q (q (q (q (w 0x3cc3db415f8eaa 0x35a013c485004e 0x12c423a80f30c2e 0x30fc0af802709ae) (w 0x94010803f00de 0xacc0068110804f 0x2e01f806f0016 0x79c23a814f09ad)) (q (w 0x1f5430b800b004e 0x3601f806f187e 0x50c013c92100b9 0x35e38887930eaa) (w 0xfbc01280210f06 0x2ac4037414f899e 0x2eea0afc021007e 0xfc3ab8c2d0542))) (q (q (w 0x185c60186f082df 0x13dc3408b288393 0x6d40b789630392 0x940af81ad160e) (w 0x133c006828b0196 0x53e0a7803f00de 0x2fbc2e484b110f9 0x152c3dd85c10956)) (q (w 0x8430b814f0e9e 0x66446d414f804a 0x92420285ba82bf 0xa2c10983dd04d2) (w 0x1a3c10e800482df 0x30c56c815e8333 0x12140cc8a130be6 0xac4086861708f6)))) (q (q (q (w 0xac40798475007e 0xfc03784cf005e 0x1bc30b84cf02de 0x43c1a640c3807e) (w 0x43e01f806f01e6 0x281402c884f0e15 0xfc037810f0562 0xe64066842680b3)) (q (w 0x30b449085c10586 0x1640da8af10702 0x1c243be877b0a96 0xb640a7830f0186) (w 0x1b202cc0250042 0xa3c0ce402d805a 0x30e13681c480db 0x278c56d85b51221))) (q (q (w 0x30c50981df0bea 0x28ec034802508f6 0xfc03780210142 0x53e02c84cf0006) (w 0x53c26d8c6f08e5 0xc0508a3b00d2 0x8402c803f00de 0x268c096414f899e)) (q (w 0x11c03d811101c6 0xfc0378a3b0016 0x2e012822b0042 0x4bc09680e5030d) (w 0x264003802d0046 0x19bc4f182910016 0x1bc23d80c31426 0x133c0108059007e))))) (q (q (q (q (w 0x8e012814f0456 0x23f427b88810235 0x2a016c025038a 0x164337829113c6) (w 0x8401f806f0456 0x42406a400b804a 0x28ec03d802d0016 0x19bc137847511a6)) (q (w 0x8c26d841500da 0x53c115802100b2 0x2e01f806f004a 0xa41e583df110d) (w 0x1b40058099000e 0x135c26d84b1082a 0x185c267814f0046 0x1e012803f00de))) (q (q (w 0x105426c84b10c21 0x2b4120823d0b76 0x185c00381a70516 0x164010803f00de) (w 0x1cf42a58880800f 0x84003800b8e9e 0x192003c059004a 0x5cc0bb813300f6)) (q (w 0x4244ea873a8047 0xb6145818a8053 0x11e38888d30121 0xd8443083b506a9) (w 0x24840ff842b084e 0x1e6c38e810912b6 0x1962d38815000a 0x30b449082bd0731)))) (q (q (q (w 0x41c37d87451452 0x284c01181090202 0xc3c01f806f00ca 0x11f4241806d88f6) (w 0xa6c3a24099890a 0xe0454781010df6 0x11d426b847306f2 0x169c0238099015b)) (q (w 0x1bc01684cf07de 0x840038059007e 0x117c0364099804a 0x170407085db0726) (w 0x133c61680dd151e 0x1df43bd873d0a96 0x1bc01680250132 0x840038059007e))) (q (q (w 0x1dbc4f58794800f 0x4040838296805b 0x1e6c38e89870396 0x120c2428cd50f6e) (w 0x25c23887b480b3 0x14b40da85190a36 0x11ec02c85f5160e 0x133c1f785a701ae)) (q (w 0x340d68021004a 0x1e6c0f5837c80db 0x32204cc4b10c2e 0x1c6406440c38e2a) (w 0x1ef45e5816c81c3 0x7441a480e1032e 0xf5406184f70366 0x30e2d384d709b6))))))))) (q (q (q (q (q (q (q (q (w 0x38e59e824d05e1 0x135c07980c30132 0x34116806d08ea 0xfbc01f806f01ae) (w 0x9400384cf0b4e 0x7d4011400d8042 0x11d423d84850332 0xbc15880f3021a)) (q (w 0x144a017c03f00de 0x17241a585c50542 0x121400285f31096 0x1b6109803f08f6) (w 0x7a406180e30009 0x84c036847501e6 0x169c006802f045a 0xfc03784cf07de))) (q (q (w 0x30b2002c025000e 0x363a787b51302 0x1ec2017c10f05ed 0xbc0da882d124a) (w 0x30b42e082a10b92 0x1dec3bf854b001a 0x8400380050efa 0xf8c1754005804a)) (q (w 0x1d143ed8756801b 0x248437d8034805f 0x22044c387b50396 0x11c27b85a70282) (w 0x1426783ef005e 0x21440108025000e 0x940108007001a 0x94010800b000a)))) (q (q (q (w 0xa40164007800a 0x1ec0f7400b88ea 0x8e084895b0046 0x19401180a902b1) (w 0x120c23d803f00de 0x11c003848508fa 0x14267802507de 0x169c02380ad0042)) (q (w 0x9401084cf07de 0x31f40114021800a 0x1c010873d01ba 0x1601f806f000a) (w 0xc0a003c1690025 0x3c00240138126 0xe4c1b18cba800b 0x3e23a84790032))) (q (q (w 0x1f9200cc01d0dc1 0x1cdc0ae805d0182 0x1eea010c1170e7a 0x8408488ef0122) (w 0x2aa010c5a7022e 0xf9c12e4023980e 0x258c370402584be 0xfcc25640298e6e)) (q (w 0x102437a402f89b2 0x12dc15586db0dd6 0x60c014802f1572 0x3cc0ba88dd14b6) (w 0x16844708173019e 0xebc3544029975a 0x1d5c55e84150842 0x13e407e87bb0286))))) (q (q (q (q (w 0xd662680051422 0x5dc246808f0751 0x2f5413783f90846 0x1bfc08c875b06b6) (w 0x4f40ae8a270ea2 0xfe08f87bb0286 0x325c5aa888716b5 0x17dc2c680bd01b6)) (q (w 0x1cdc5ea83f8808f 0x19651387510eb6 0x1e6c16a836d05c5 0x1b608f878f0e92) (w 0x1a1c280832f0f0d 0xfc023802a80df 0xa6014803507de 0xedc15e8cfd0405))) (q (q (w 0x16643ab8a990436 0x16ec61085470b06 0x105401ac75107de 0xdc4326826f04ea) (w 0x1f943dd813d0ea2 0x168c1f788e118b2 0xa601480cf0126 0xd8201fc0650e9d)) (q (w 0x1d141aa83b70242 0x1ba023c11f0e7e 0x2f54023841906da 0x289c017806d0966) (w 0x23c0b9811f01ce 0x14508402f82ea 0x20e40b88300808f 0x2eb41b982b907fa)))) (q (q (q (w 0x140ea8c4d165a 0x4245ba86c680cb 0x1be00282b900db 0x1cdc0378109127d) (w 0x13e43ab83b700ca 0xd2032c75b008e 0x4f4354826f08aa 0x2a34093837104ea)) (q (w 0x194067809311c2 0xd601486ff0ea2 0x16340e6829117d5 0x50c1f7802b0256) (w 0x52406780f314b6 0x238407980cf14b6 0x50c01487b50fca 0x21a438b4029806a))) (q (q (w 0xd60e686e1006e 0x404257811713d1 0x1f94043808d0956 0x13aa032c1430f6a) (w 0x110c0d7889102c2 0xdac4dd406f97f6 0x311415782a70676 0x31343f280cf1126)) (q (w 0x1d3442087750ee2 0x266014876b0e0a 0x7ec23d889519a9 0x31345d6814308e6) (w 0x754596868906e6 0x1d3c66a80c88157 0x103a056c7510dfe 0x45c1d8805d14c2)))))) (q (q (q (q (q (w 0x21c04085a7095e 0x50c28887e500f6 0x33c01480ad000a 0x11c27c80990156) (w 0x30e01b86a88183 0x234409380d78d8e 0x36e3a886ff0eb6 0x1ec25783b103c1)) (q (w 0x11ec06d81430fca 0x30422180a309d6 0x13e404c80ab019e 0x1cea04cc005008e) (w 0x82051c7750256 0x16342fb80a300de 0x1404c80290a22 0x78c10582a280df))) (q (q (w 0x21c452f81050676 0x1ed43f2882710f2 0x1dd43b8873b068a 0x1dac382874d1082) (w 0x2ae28880208147 0x165c2dd81db0a55 0x15418c89410822 0x2ac22182f508f6)) (q (w 0x26403784f90146 0x3132014c0050052 0x26c26c80cf07ee 0x1d3c3ac841f13d6) (w 0x1d4437f874d0eb6 0x1be62680ce80ab 0x66c002865f196d 0x21c02e40998286)))) (q (q (q (w 0x2f3406783030137 0x2643b9876b0e0a 0x1ba04cc1430a22 0x2643b4806f91c2) (w 0x15601480550286 0xd5c17282a50129 0x1d642468879007e 0x1d6c39b81190e9e)) (q (w 0x1d4437f825b0e9a 0x13414183c08133 0x1f943da833b0672 0xaac18e83210712) (w 0x1e3c38e87490f3a 0x123c16a40c18286 0x1e2c19580db8832 0xa406087470e32))) (q (q (w 0x37420f832681bb 0x1cea06ec0290182 0x3743b98775008a 0x37601480550132) (w 0x21e404482830545 0x5cc19d81050fca 0x1ddc3c0877f104e 0x3743b4873d0e12)) (q (w 0x15401480990286 0x10c182825680ab 0x1c2021c7b90c5a 0x1aa404cc17f1422) (w 0x1d445d681370086 0x1419b87590dfe 0x1d6c3ac8a1900de 0x10e02a80290e9a))))) (q (q (q (q (w 0xa2206ec14300dd 0x31340678a89006e 0x10c06e81430fca 0xdc036404380aa) (w 0x1d643dc86a900db 0x3763ad87370232 0xd2071c3c90e8d 0x1f943da8109003a)) (q (w 0xa402a804301ba 0xa1421787ec806b 0xfbc28880908087 0xc0c1fa40558dfe) (w 0x1d4402a80f302e2 0x26c06740558dfe 0x15462681750137 0x1bfc3a883ef0a22))) (q (q (w 0x2c1a02ac7590e9e 0x33c0ea8ad100ea 0x1bfc3a886a9024e 0x266002809880eb) (w 0x27c27c8575105d 0x20e204fcaed196e 0x27c06787d7006e 0xa402a875900ea)) (q (w 0x313404d4055806a 0x50c1f785110fca 0x1e3c38e87810137 0x3763c5809a813f) (w 0x2962072c77f0e32 0x169c44c82070326 0x9ec03283050676 0x313406787d7178e)))) (q (q (q (w 0x50c16c83ef0a22 0xa404f80e500cb 0x186204fc055006a 0x5fc14a40e5800a) (w 0xca464384c501cf 0x50c3f28c4d019e 0x1aec04c86f481fb 0x28640408337067a)) (q (w 0x1943f28c4d019e 0x15404f80fd0286 0x38a02ac029006a 0x1d3a014c0550052) (w 0x1963ad811906ee 0xd404cc3ef0155 0x1f6c3a4409f80aa 0x12c407340ab8eb6))) (q (q (w 0xec447784a9175a 0x33c3dc86a915da 0x2ac39b8119061a 0xd402a809f0052) (w 0xcf43ed80188157 0x1ec2a24019874e 0x39e00281430fca 0xa40558019088a)) (q (w 0x6604f8055006a 0x16aa014c0db0f69 0x296201ac5030a0a 0x6341c34055840e) (w 0x12cc214810106ba 0x261c19387b50c9e 0xc2439f86fb0e8a 0x50c17f8817060a))))))) (q (q (q (q (q (q (w 0x2ae5448056813f 0x36e10783410c89 0xa8a07eccb7019d 0x9fc1418089011e) (w 0x1a7a086c38902ee 0x92c37a410f806e 0xc0a088c75b0e92 0x1414475412b958a)) (q (w 0x81418d412d8a06 0x49615a8124825f 0x336c38c413783aa 0x4c3ce413d831e) (w 0x4e3c7871d0eea 0x1bfc3ac8b9d0605 0x23dc3a741418ea2 0x2e7c25741498e9a))) (q (q (w 0x441b08686829f 0x47c0a3832f0242 0x1cdc04b8a27076e 0x1d343ad874f0eae) (w 0x33a0acc0050dfe 0x51c62180f30fa6 0x1df43b8879b0f6a 0x15b43ba415f800a)) (q (w 0x1400081470266 0xe4408b84028003 0x135c3f28473010e 0x1f4c067813389b6) (w 0x3cc2d380590002 0x57c3da8101020e 0x1eec0a740018032 0x640af800102c3)))) (q (q (q (w 0x600c84fb017a 0x1cf439d815d005d 0x13ec05e81590002 0x2f2000c5a10032) (w 0x57e00c815989f6 0x44c0c886eb0051 0x44441388710496 0xb645d681490306)) (q (w 0xb941178c7a8053 0x21e467c8aa7143a 0x4643aa8097007e 0x1bfc3a6875b0eae) (w 0x55400c82d90ea2 0x50c01740298052 0x2374204402f85b2 0x1c243bb87811886))) (q (q (w 0xaac051802f0f76 0x170a017c2d90052 0xfe31985cd0582 0x1684000815f005d) (w 0x243c0c283ca8003 0x49c35484470756 0x51c0018039019e 0x143ad86ff0ea2)) (q (w 0x342c0aa803e805f 0x21e450e8cf9046a 0x1d44000802f0e6e 0x25c3aa874f0dfe) (w 0xbe00c80470eb6 0x15ac2b281210709 0xfe3da87e5002a 0x103c20a805909b5))))) (q (q (q (q (w 0x193c03d803f0762 0x1e6c0a187e509ee 0x168400c878f0f2e 0x105419340a3800a) (w 0x223c14c83cb081e 0x51c4bd80050006 0x11c00080190146 0xfa001c005005e)) (q (w 0x4462b288cb07b2 0x14d40e1863b06a9 0x2bc428b87af0c5a 0x9141b986af08b6) (w 0xed42078413088e 0x1ec00a81110762 0x1e043bd87e50f6a 0x16842a5877d0eee))) (q (q (w 0x177428b4111800a 0x104c20a837309b6 0x193c01f83b1081e 0x1d14054811b00f6) (w 0x28c001874302ba 0x42d080190222 0xe002802f008e 0x108a01fc17b019d)) (q (w 0xbfc43c826f090a 0xc02380010146 0x18b41cb40a3805e 0x3fc102820b0546) (w 0x1ed4438826b0856 0x1ddc3c0877b0fca 0x28c3dd877d0e12 0x41f780190006)))) (q (q (q (w 0x252000c02f008e 0x33e45a6848d0b9a 0x1cdc08c806510f2 0x3cc3e980b08007) (w 0x4c3db8749019e 0x1c140644013800a 0x169c24280e113d6 0x6400080138026)) (q (w 0x1960608774805f 0xb241b7812d0c45 0x1ec0bd40959082 0x78c04a817510e2) (w 0xcec0da818f0036 0x1fc413788650672 0x19443c82ff19f2 0xb64155808b019e))) (q (q (w 0xbe00c8001005e 0x4044ea837b03a5 0x1da43f287b5011e 0x1c243bb87810ef6) (w 0x85a017c019005e 0x1f94032c0150202 0xfbc38e87b70286 0x105408189088117)) (q (w 0x2560028147064e 0x5743f280650f69 0x95401f40658df6 0x50c0ba887100f6) (w 0x21e43f8826f036a 0x22c04a80650556 0x28fa01fc3ef0032 0x12ac436810107a2)))))) (q (q (q (q (q (w 0x1f94032c7b5002a 0xfc3dd87090117 0x2b42af802f07de 0x2562fb88e4807f) (w 0x28e3bb87090255 0x400c82d90025 0xfc01487368027 0x2b2009c013005e)) (q (w 0x16423a81010266 0x4401c80cf0b4e 0x64000803f0162 0x1d62008c0050026) (w 0x1d4437f875b0006 0xe5c63b82a28007 0x9ac43882050416 0x50c3f2810501fe))) (q (q (w 0x1c743cd87b70e92 0x4841cb40298f1e 0x215c20980490762 0x1403d83ef049e) (w 0x33c04f87d6805f 0x23fc2158373005e 0x1d0c37d80a90236 0xa407180430e8a)) (q (w 0x4c1f780110006 0x1140008019007e 0x44001802901c6 0x401f801307de) (w 0x23ec3b440038032 0x1407640118efa 0xce415781c08027 0x2f1c44980870b0e)))) (q (q (q (w 0x4c067402995be 0x6d400880290027 0x1f940b6837300f6 0x1e043bd877f11fe) (w 0x152c3be874f0eee 0x64000803f0006 0x1e0c38880548003 0x218c06740038f26)) (q (w 0xa61b786228023 0x4ec15381c10411 0x294c6228c1b027e 0x1e6c38e878f019e) (w 0x73c3fa8774805f 0x1314177889509d6 0xec4002841d0dea 0x2fec2bc81ff035e))) (q (q (w 0x13ec2fb858d10f6 0xc4461a8566807f 0xcec314868d0b8e 0x50c1c340438672) (w 0x1e3c2e182af054e 0x8dc2b340458e3a 0x54c1ca4049840a 0x18a401786851562)) (q (w 0x9bc02282c70092 0x1e3c03b804306b2 0x1e6c27b85a10e3a 0xbe3ad803f0f2e) (w 0x7b402ac1e31651 0x13dc1ab835b0086 0xfc3cd802f00b3 0x1c743c780010b42))))) (q (q (q (q (w 0xbe3ad80190f2e 0x15ac00a804f0681 0xc4c188817302ea 0xcec0cf85c7055e) (w 0x11844c3403f8672 0xdc34a86d90596 0xa1416386bb1436 0x1dc01f8359008a)) (q (w 0x11627b871d0f1e 0xd5c1ad8283007d 0x11c3cd84f7008a 0x1e5c3ad802f0f3a) (w 0x400c878f0e3a 0x1bbc15c86d2805f 0x10445c74045800a 0x1844130844f07e2))) (q (q (w 0x17dc2c682b70c86 0x308204fc0050442 0x16341ac826f034a 0xe7404f83370bee) (w 0x6427d822510f6 0xe6c1a0409f8002 0x1fc07b80f501e2 0x1fe0cf8623050e)) (q (w 0x2ed2056c10910c9 0x2c600282b90106 0x6140d5803b1129 0x2c43a6803b8886) (w 0x1415c80370d52 0x80465f85648183 0x9cc59485830a6e 0x1d5c3a88adb036a)))) (q (q (q (w 0xb7c11540c9849e 0xa1c50187df1522 0x1cdc50e810909aa 0x1684371833f0192) (w 0x9bc36386ff0ea2 0x93c41c835b046a 0x7f415e80c881c3 0x18cc16082e48193)) (q (w 0x32439b8a1d0212 0x1d4455880e102aa 0x9bc04b87550dfe 0x30441c835b046a) (w 0x2ca4128820081c3 0x3094309852d0b06 0x49c35483b304de 0x20e41ad80e1019e))) (q (q (w 0x1d5c37f87510182 0x2ac406440c18eaa 0x1aa4093827d019e 0x46441c826f006e) (w 0x25c060835706b2 0xbc3a886ff0eaa 0x30600c809f0002 0x70c2f1801b08ed)) (q (w 0x13dc1bd8af10a2e 0x225453f83be8037 0x6c36584430072 0x1b1431784c50c7a) (w 0x1b5436786bf0d7a 0x6e002824f008a 0x1a7c058803b0dcd 0x2c615c803b806e)))))))) (q (q (q (q (q (q (w 0x6e00280190036 0x1b2c34e817f047d 0xc408740c98d7a 0x24c58780810192) (w 0xd4c00d80cf00ae 0x417f830b0612 0x6e19d8339067a 0x1af403f853700a9)) (q (w 0x1bc437786db0dd6 0x115400480a680ab 0x1842de8c2504d2 0xd9c07581f70ab6) (w 0x165c0d484c505e6 0x2b6c004c273000a 0x15400e81fd074a 0xd6c13785a1015a))) (q (q (w 0x140588ab1049e 0x13dc10383d280ab 0x1bbc36d86eb00c3 0x144a540818de2) (w 0x1a843588060814f 0x131405386b70d6a 0x33c13c82750102 0xcec00d835b00aa)) (q (w 0x419b833d0672 0x6404f85a1005e 0xabc1c3401b8182 0x1b3c35f8135181a) (w 0xc2c182805f0daa 0x345202ac3570612 0x9bc01d841d1392 0x204192841c8077)))) (q (q (q (w 0x15401d80cf04e2 0xc2418283590b42 0xd3c004403b86ae 0x2ac40fe83a515b6) (w 0x400e826f0032 0x33c13c80d88013 0xec26280a70012 0xd5c1ac8cf90616)) (q (w 0x400c80c10036 0x26002809f005e 0x2b742d782390251 0x14bc182830906a6) (w 0x122c1c783ec8037 0x1b1c2d480f701ea 0x160c49f8bb50962 0x1834307803705de))) (q (q (w 0x172c23d86a90c52 0x9fc14185c90b9a 0xd6c5a68acd0f72 0x419b801b00ce) (w 0x1d6429786ff0ea2 0x643aa802f0012 0x30a00dc5f70abe 0xd5c1ac8839050a)) (q (w 0x161c0938b888077 0xd4c01b8add0d52 0x20e417f83050612 0x15601d86ff0ea2) (w 0x18bc31e806d0385 0x9fc14185cd0d52 0x19c1ad8b4d0f72 0x5b40b3801f00aa))))) (q (q (q (q (w 0xec00d8757012e 0x1d4437f87550eb2 0x64004802f0002 0x7c43dc810e8037) (w 0x10741e78d148077 0x1862c1890680ab 0x1b63798285021d 0x13400a82af01b5)) (q (w 0x30340c88253045e 0x20620e88df1a2a 0x185419a85c90f79 0x67c26285830b0a) (w 0x1afc369805f15ba 0x17e36a86d70d9e 0x1a7c31e81270385 0xdc31788ff003e))) (q (q (w 0x1b6c37584f702da 0xbfc0f888310de2 0xc2c184835300be 0x50c0b2409f866e) (w 0x2c60028037013a 0x306002809d0645 0x105423d80b11876 0x13140be803109da)) (q (w 0xc241a9805f013e 0xce419e83370616 0x2d0a018c0050676 0x18bc28b801f803e) (w 0x1f5c141816d09ee 0x1bc436d86eb0a5e 0x1c202fc1f11062 0xa0403f407182fe)))) (q (q (q (w 0x1b5c038889b0d72 0x1ad203fc7190f16 0x18430a407180e2 0x2d9423d85c909d6) (w 0x1ee4038852f159a 0x2b402f84c500fe 0xcec19c833d066e 0x17e002803106b6)) (q (w 0x2c423d8acd0181 0xec262817d09da 0x1419e803100be 0x18bc00f88fe8063) (w 0x13dc0b6804904f6 0x1b5c36786bf0da6 0x5b43c1401f8daa 0x9940638387036a))) (q (q (w 0x7fc03d82af019e 0x30340408c450322 0x1b409a841d1a2a 0x9bc1ab8309060a) (w 0x47400e403b86b2 0xc2c184801f0076 0xd5c1ac8cf9060a 0x400d80470062)) (q (w 0x600c8009005e 0xc7406682a7070d 0xfdc4c1400982e6 0x9fc1514019883e) (w 0x6e1c480890506 0x1ee403e836d03ad 0xe4067401f82e6 0xcdc1d180de805f)))))) (q (q (q (q (w 0x1fdc55d826f06b2 0x7e2018c0010a86 0xc6000803109f2 0x209201cc5d10271) (w 0x1e2c198403b9416 0x12616487730e32 0x4343f280150035 0x134c0f4401b8e7a)) (q (w 0x17e0a089871886 0x8458d841f0091 0x144402f80cf0076 0x1bc12340498b4e) (w 0x1da43dd814f1886 0xc400080490e9e 0x18640ea814c8093 0x186051877e80bf))) (q (q (w 0x296c06781410266 0x41c08085a701aa 0x11ec23a80f30212 0x1dfa024c0310092) (w 0x1c243bb87690036 0x9c10b401b8e9e 0x11c451181171082 0x40408385a709b6)) (q (w 0xea013c06118b2 0x144401380cf00be 0x644774027800a 0x1bfc3ac87370033) (w 0x21b40e387e480bf 0x17c3ed86fb02c6 0x6c26d848308fa 0x12401385a70042)))) (w 0x6e01885110002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031802),(1,38884584083475230939862803614034944044),(2,223),(3,8855261410329325600847),(4,32342455293754488253595674),(5,8855473096556792258648),(6,8855491124149710405744),(7,30830486245383025811644426),(8,8633913987295756763182),(9,8634008580481728233518),(12,34155844189826113520197666),(13,127008627081402),(14,123707273224246),(15,279804674200949825227244838927),(17,16949685325883951595234815622439567394),(18,8855491099951125282830),(20,247605841431574934802063908870),(21,128656686366746),(22,8855473096551423549528),(23,8634008573885799260206),(25,136903090692231),(26,7584129072),(27,15100747921),(28,136905641001160),(29,9187518998981018837167),(30,32040223834346132827676718),(31,32342455464892374880419874),(32,1080943082922696718),(33,277330911255390073952284246050),(34,8892366595144202551320),(35,235),(40,58830448975883),(41,31339235852329),(42,262473513650940997178052902941),(43,32438814629902),(44,33853871016367131896250402),(45,252553672137058329290067755014),(46,30831298185879832955666442),(49,960671695807917995167299452962),(50,3911061056835234775055),(51,1080966169043075119),(53,136905372664015),(57,32439284318227),(58,8855477589161370845242),(59,56631425966121),(60,9187564045425069121741),(64,58278076096541),(66,16174653495),(69,477424445414457370),(72,459420493540507670),(74,129207784562893),(75,1053968769124950074),(76,1040454673117954230),(77,69823103859005064493883426),(78,1013431975841865881),(82,67103057766500568564629638),(83,1085491220019650705),(84,1053968768856514614),(85,927820692035338287),(87,9187564043223227007144),(89,75264487721589774805606545),(93,3948067134974747607087),(94,132506923581646),(95,138004615774379),(97,1013412181007876112),(98,75264524664630714949877934),(101,932341891634405515),(103,1425454),(104,12483526681),(105,132505044361392),(106,14564114486),(107,1013412174632255504),(109,262457192598933338477446643718),(110,594281041960841543613143277602),(114,250),(115,13960339515),(119,72542412189929220768891024),(124,2434166482140530021330793972203554),(126,74962256293718160636829742),(129,1663035),(134,34155844108744825942327318),(137,927827290380279867),(138,3154452505),(139,35),(141,102266795638798),(143,647179),(144,606227),(145,136904298848416),(146,837770147146055814),(147,54978735783953),(151,481918149437308973),(155,8523233532201562882182),(158,131944549793827),(160,1080977172749303855),(162,1823990286959992838),(165,1121528813869990040),(166,1130540411775557798),(168,123709286916303),(171,8560329705972183736494),(172,132506923614414),(173,213011),(174,102266795638811),(176,1008919578711777376),(178,1035941173657387034),(181,32040223834345032913371158),(188,136904298930380),(196,1053968770466955314),(202,15435685923),(207,14905419600110310195234),(208,684626311486234648),(209,1085496714558021798),(216,136904298856608),(219,138851822291063284518041120235633787617314),(220,136903761952921),(224,255045873156951779398740230154),(238,2028481147634487301423542430744582),(249,126457596141702),(253,14832697501),(254,70729023460508926341406892),(257,264949393471234821048244518918),(262,10994520702001000833034),(264,2150183024433192946639856491315210),(267,32040113239437437160275974),(268,123709286916241),(273,999912930488664206),(275,1008908581582078010),(276,3959873574),(285,1121520016770343085),(287,132506252337312),(289,999912930017943567),(301,8855446074959296397370),(307,70730646787499306342891567),(309,481917599413035034),(324,113259898847258),(337,2028387053914156230609478617219078),(345,810744151738220686),(349,98967926169768),(356,131953878499355),(358,116562259992721),(360,1121528814138654798),(361,98967590600871),(363,136904298864847),(365,1085495068377948360),(366,136904768757964),(368,1080992560946405475),(369,117269752556264099083395151),(374,9187491980680044454033),(385,508961736628649998),(396,13355384887),(404,1080966175620202543),(407,13429734147649268473932),(409,1121531013564604623),(417,1841990940500246534),(430,1837523629186318408),(431,3800479692478520508422),(432,1751918947952836614),(434,222653386547206),(436,16616587303057544092882480982233595910),(437,1823983689890152463),(439,1751932692922064902),(442,1121526064352821429),(453,1837523630058840140),(460,143617366974359995321851920390),(463,136905372737752),(464,70730646949648141362258124),(470,9187564043223428407471),(473,927843788020727855),(476,83572547575824),(477,1035941176476368954),(478,1925345),(481,32989308665867),(482,72544182757564033626726448),(491,32040223834346132827652122),(493,247603725516224686323537100806),(498,193132550362018013742803050502),(500,999913480378474635),(506,127005875159086),(517,824252750119788570),(518,113809185431598),(523,132503030603822),(526,3959767069),(531,180243),(533,58830784421895),(636,1917155),(637,1884387),(659,8486502187386772455563),(672,103915124400186),(712,9187564045425672847533),(723,101),(743,1675405039931916340),(754,9187577558970112729134),(782,8486502186836680622214),(785,14315123789751604543522),(792,136905372663886),(795,262474119626483820735846744098),(800,3186987),(807,6510190618),(828,132503030833198),(907,3959881757),(909,138002401157258),(911,1085489570551292105),(914,8855274878243026100282),(981,1085462629361762350),(983,58827831894033),(986,483350),(988,7583760401),(989,123157785346075),(991,126456320278555),(999,463901001410535466),(1003,7583760431),(1006,1080949679992578107),(1010,483342),(1012,481917598943272974),(1015,8302034746099316695182),(1021,1044962122311065775),(1022,136904768757913),(1038,1818811),(1043,32989308706842),(1044,16779059407),(1046,8634112177562647789606),(1047,1040432130981970062),(1048,1035930179346415677),(1056,113262180548635),(1066,3758481425),(1067,8634076139426088599690),(1074,32439351566358),(1078,606267),(1080,32439284351002),(1100,481917599077490714),(1101,131951059410991),(1106,75264524592565423122784444),(1108,1080977167783157775),(1136,5301985306),(1143,450586),(1145,1121528813870391501),(1146,1035925232752582790),(1149,7181295675),(1163,1121523315976364201),(1168,876555),(1173,3758546994),(1181,5301985305),(1183,12483526678),(1197,450574),(1200,9187564038277304017072),(1213,1171515),(1219,753723),(1220,136905372786904),(1226,62129319829521),(1227,237582),(1228,204517216632916),(1230,16711950549),(1243,6912860182),(1273,16712007861),(1279,247605539200129040543652315146),(1281,5301780497),(1285,16711876789),(1289,136905372663977),(1290,14905419600110645796898),(1295,3959816221),(1299,6510207053),(1303,10201784459),(1305,1085463728873414798),(1307,1085463729074946190),(1320,1121528813870252205),(1322,576949579732901759349121204358),(1327,32439351566374),(1337,1121528813870399654),(1342,103916332572838),(1343,126458401448070),(1348,113259361722383),(1351,720951),(1356,837768498281513018),(1363,58830784946218),(1365,1053944577050624047),(1374,58829241442374),(1389,8633913992795529773222),(1398,1013423729169260689),(1399,9187564026180326891665),(1411,102266863780006),(1417,8634076139426289926282),(1453,124806650757288),(1475,8855491099955487432747),(1488,8633913996085943459883),(1495,102264782405655),(1499,463901001410535438),(1503,43435675926575),(1507,7583793199),(1525,1085497267669303441),(1527,100609340956698),(1547,3691102215),(1549,481918149437308975),(1558,7181492274),(1561,136905305669813),(1567,102266863739049),(1570,481918149437284378),(1589,96768164479022),(1606,1121528813870096557),(1620,1121528812259319953),(1645,62125561430054),(1665,123157786050656),(1673,1121515066954801318),(1674,3959660558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1d32010c28306b5 0xbec01040278e4a 0xc60478c168043 0xd84106837f177d) (w 0xcbc11986870c82 0x15ac513811f0aca 0x25c3ab83b70242 0x12637f87550e9a)) (q (w 0x17e3f283f310d9 0x16403b80430011 0x1dac382877109ee 0x102c51b40438ede) (w 0x11ec5058a130566 0x136c079807b019e 0x17c3da87e511c2 0x2f402481430086))) (q (q (w 0x10e27d80010b42 0x1d344db810706bd 0x1263a886ff0eaa 0xd82021c01b0085) (w 0xb8c1bf8121023e 0x136c55e84d9076e 0x1d543a680270eae 0x11ca013c7510dfe)) (q (w 0xd741c5802d06f2 0x13c00a81010686 0x1ed43f2864f0966 0x9c0a1898710da) (w 0x6c2d38117008e 0x5843be40278086 0x96a013c027008e 0x1d343ac87370032)))) (q (q (q (w 0x1cea00cc7510dfe 0x11f4080811703ba 0x169c08484af0016 0x1ed43f28143002a) (w 0x9c00d81590032 0x1240a1802a8017 0x340c00580270036 0x3544c4400b804e)) (q (w 0x23419d82a28033 0x9ac1818bc7027e 0x63c02d401b8042 0x219409d82e903ca) (w 0x90c26d40278556 0x272015c00502ee 0x8c406d402d800a 0x21c407f8191009a))) (q (q (w 0x560ba8015104e 0x10e3aa89b70e99 0x103a024c0050821 0x14052404f800a) (w 0x17e002881c80b7 0x1c7a030c0050a4d 0x14589406d800a 0x1c60028a5480df)) (q (w 0xfa203ec0050c39 0x144b0407f800a 0x23e00283a08113 0x88a04ec00510ad) (w 0x14176409f800a 0x1e600280788147 0x33a002c0050fdd 0x98c06740a583aa))))) (q (q (q (q (w 0x28605080ce815b 0x16a058c215019d 0x2bb4067405b849e 0x30651980ce817b) (w 0x33a063c82f019d 0x1fec067407180e2 0x36612788f48193 0x33a06dc2b3019d)) (q (w 0x93c06240df83fa 0x3861278156818b 0x33a071c1a3019d 0x2b6c06740cb8196) (w 0x3b607780ce81d7 0x33a077c3ad019d 0x30fc0674007800e 0xee01d80ce81e3))) (q (q (w 0x17ca067c137019d 0xda201cc5490072 0xba403981910216 0xc44079c1bf0f9e) (w 0x1f3c026821081eb 0x13637f8755176e 0xcec07987110c6d 0x1f5c162804d0556)) (q (w 0x13613d8bc70042 0x3ce28385010b85 0x23bc00b818f0051 0x86207bc95b0452) (w 0xdbc00a4107933a 0x8d419c81050c46 0x3cc1ab835b10ca 0x5fc05140158556)))) (q (q (q (w 0x1b1c17e87b88147 0x24fc059802d0d52 0x6f4014402d8212 0xfbc04a82d08053) (w 0xb1417d80f4812b 0x3d61ac835b0f9e 0xce40f1818f0045 0xd5c1ad8a5f0676)) (q (w 0x17d2011c2ab01e6 0x173a01cc1b90072 0x117c21583650d26 0x256c47782a5151e) (w 0x1bfc2ed8c2d0b82 0x11c3ab80970eaa 0x50c1eb410f8002 0xaac0798715002a))) (q (q (w 0xfc0a180088223 0x8415580f309ee 0x3fc08283e48233 0x1ed43f28871003e) (w 0xaac07981190f7e 0x45c02380210222 0x1641a98826803f 0x1e543cc83c50592)) (q (w 0x11c15580f30e32 0x3fc1f7801e81ff 0x3fe005801f821e 0x2082c2e10f29) (w 0xb607f8759005a 0xa944ff8051095d 0xedc2b285870b8e 0x1d44016874d154e)))))) (q (q (q (q (q (w 0x843ab80970eaa 0x432016c0470eb2 0x3cc0c48109032a 0xb4023801f0556) (w 0x3602382d9001a 0x10ac10182ad0b8d 0x14cc17c802519b6 0x1d5c3ac8067037e)) (q (w 0x1d443aa809704ce 0x7e006804705b2 0xaac079804d0f31 0x96023800d003e) (w 0x6fc05d835314bd 0x336a016c2ab1836 0xb43ca80210052 0x306c09e83390676))) (q (q (w 0x3cc012820704d6 0x36006801f0556 0x23bc09f8017004d 0x7e114810912b6) (w 0xfbc04840258a22 0x34288800b0212 0x3a013c74f0dfe 0x1bfc28883ef084e)) (q (w 0xa9413f83da801f 0xbf4495835b055a 0x1d340188a0301ae 0x256c477804b001e) (w 0x1d4437f800d0212 0x3e01387590042 0x9aa012c00d004a 0x4f2013c7990592)))) (q (q (q (w 0x6c31b40298322 0x1f5c5e382f90676 0x9c15580f30042 0xa40068511001e) (w 0x3aa006c025008e 0x29a007c1b504de 0x424015401b898a 0x2c035847b0632)) (q (w 0x863a78001001a 0x3842cb80390295 0x9627c8543018a 0x63c0dd80590029) (w 0xaac0798a5f0046 0xd6419d80f6802b 0xbe415580f3007a 0x1684010801505f6))) (q (q (w 0x4bc07c4015801a 0xaac07984f7007e 0x7c010402385f6 0x841558015185a) (w 0x297c007835a802b 0x3e0068085008e 0x94450a814510e1 0xd6c0c781bd0672)) (q (w 0xaac0798a5f06ae 0xf0a013c021002a 0x1cc07a836106a6 0xba438a80630216) (w 0xaac07981bf005a 0x96400b81448057 0xcec1a9819f0fd2 0x1c4410388991836))))) (q (q (q (q (w 0xbe417d802b0f26 0x11c15580f3004e 0x5401280150042 0x4006804705b2) (w 0x3e007810e802b 0xd5c35a801b1061 0x297c0078855037e 0x3e0878015001a)) (q (w 0x8c19d816b06b1 0x42400f80f7031e 0xbe415580f30452 0x3c00685a105f6) (w 0x5e00085db021e 0x1e4c022833d1835 0x3c17e80170056 0x34023810f0556))) (q (q (w 0x23cc16e400f802a 0x3400a800f0a86 0x40c03e400d8002 0xd0c34a400f92f6) (w 0x40425989211332 0x46c21587b5130e 0x1cf437d87370bb6 0x43a180a90e8a)) (q (w 0x2200ac00d008e 0x1794583401780ee 0x30cc04b85c10b92 0x3c0238001002a) (w 0x3e00080150066 0x37a00ac077007d 0x264007401b8196 0x3940a68d12803f)))) (q (q (q (w 0x3c00f80a50002 0x7e05080ce801f 0x2dc05c84970261 0xaec07682cd01d2) (w 0x31ac058807f145e 0x3c41fa80c70022 0x2041ac4011814a 0x860068737067a)) (q (w 0x8bc14182bf00a9 0x10741ac831d06ae 0x82011c135067a 0x3c00e86e10abe) (w 0xef40074021801a 0x15942d28516804b 0x103400283b106e6 0x287c14286a7017a))) (q (q (w 0x74370874309ee 0x3439b87470e8a 0x6a002c025001e 0x20a40bc871b0476) (w 0x36c024804f03e6 0xbc0078c3305ae 0x2eba00dc0f1004a 0x265c0bb86e302fa)) (q (w 0x1ec00787e50246 0x1600280010036 0x6e04e806f0719 0xd64004c2830011) (w 0x3439f86fb0e6e 0x1b8419e8747026a 0x1d1439b800f003a 0x3f2007c00d0042))))))) (q (q (q (q (q (q (w 0x94002800f09f2 0xbc00f80108043 0x14010800f004a 0x3406a8630800b) (w 0x14007c3ef0002 0x15040fd88a48023 0x136c20a8227011e 0x11ec07880470e9e)) (q (w 0x44000806b00da 0x27cc169401f800a 0x1a400987ab00e2 0xbc03e801b14fe) (w 0x1f9400f4013800a 0x14035801300f6 0x44023800101e2 0x18405681248037))) (q (q (w 0x6c22180130112 0x11c017806b00da 0x4400080f1000a 0x6e68a86bc8027) (w 0x2bc27c86790b21 0x407780f114e6 0x4400980a5000a 0x1f5c19c81b6800b)) (q (w 0x81c008c27b178e 0x1ddc384877d0efe 0x5740324013801a 0x1bec39b83ef00ae) (w 0x14006874704f6 0x14c01f401f8abe 0x2a45e387d70043 0x1cdc3a2873f0df6)))) (q (q (q (w 0x340028ba10e8e 0x942888010804b 0x1bec39b801f1742 0x1400687470e7e) (w 0x2cc068400f801e 0x1d44093807501ae 0x400780050dfe 0x21c1cc85c6803f)) (q (w 0x3342e34025811a 0xc0c1628025084e 0x1d6404b8067178e 0x11c00686ff0ea2) (w 0x85c4164025800a 0x9642998207062a 0x2341b581c1033e 0x56a013c035010e))) (q (q (w 0x9c001402b8276 0x1f5c02b82c50676 0xfbc006827b178e 0xfc18f4027800a) (w 0x414164805900a6 0x1e2c3ca8b870f32 0x11c014802b004e 0x242013c025000a)) (q (w 0xc0c043805d02e2 0xfbc3a887590e9e 0xae00280290a22 0x1413d80350135) (w 0x1444015801301ba 0x11c01380050052 0x2cc3784013801e 0x11c00080051556))))) (q (q (q (q (w 0x13dc01040278026 0xc0138021840e 0xce419d85a70052 0x945e387d7067a) (w 0x1413d8047001a 0x544073801e8007 0x4c0008003133a 0x1ae405983288007)) (q (w 0x43ac87990f5e 0xc0098005008e 0x427d80950007 0x165c1ba8a988027) (w 0x89c0478aef0a82 0x12c43548ca900da 0x136c26b8127082a 0x4c37f87510e9e))) (q (q (w 0xc035847b000a 0x50c045401f8002 0x4c1f7801f0e2a 0x17b453e8614804b) (w 0x34c2cb80d90b6e 0x136c2588415011e 0x14007803309ae 0x4001806b08f6)) (q (w 0x1640108c44804f 0x1ddc384877b0f76 0x4c2d08025004e 0x4e00f8003000a) (w 0x7e1f7807905a1 0x294464683330c29 0x29cc48b82d30b32 0x1b416d801f09f2)))) (q (q (q (w 0x7e2a1806b13e6 0xc00780010026 0x27c05a805a8027 0x8fc044817914fe) (w 0xc009844300d6 0x14000800f0066 0xc000800f003e 0x5a002c00b0007)) (q (w 0x4d438b833d09ee 0x743a186e10046 0x3439b86fb0e7e 0x13dc00a83588017) (w 0x1ab43b882850f72 0x2eba007c7050ed6 0x1d3402189950186 0xdc35e40138006))) (q (q (w 0x50c07d8bef067a 0x5600280a3127e 0x5e00080050016 0x3c4ca88fb0d6d) (w 0x4c00b8003008e 0x540b2400f800a 0x2c00787550f7e 0x2e0008003000a)) (q (w 0x1c5f780a30fb9 0x1d1c3ac87730592 0xc002800d0016 0xc0a040078002) (w 0xc44d80aa8017 0x2f1a007c0070016 0x50c19488e10226 0x2c002800f0146)))))) (q (q (q (q (w 0x1e00380010006 0x287a007c1070361 0x8c09a833d0012 0x1cfc3a3801d0dc2) (w 0x1400687370df6 0x2940a6803a8013 0x4004800701ca 0x3c0c086bc8013)) (q (w 0x79412e8a890146 0x1f5c13d8003022a 0xcec10383110c6e 0xd40088339067a) (w 0x9ec0058029178e 0x1c2888005001a 0x102003c0090002 0xc45483290146))) (q (q (w 0x140048001000e 0x24ec049801a800f 0x12741cf80068013 0xa22005c001000a) (w 0xeea007c0031082 0xee43da40118006 0x105c05f8bea8027 0x1ec04180130182)) (q (w 0xc00780110fca 0x14005800701ca 0x15c05181a08023 0x3c04980091276) (w 0x2c00080098766 0x2e00280030022 0xe00080030011 0x3c427c80e316b5)))) (q (w 0x6406480ef014a 0xc0038543001a 0x2c2a180050ffa 0x2f8001000e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  intro h15 h16 h31 h32 h43 h45 h55 h57 h59 h61 h64 h79 h92 h95 h96 h97 h107 h109 h119 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have u121 := (R u57 Z2912 57)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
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
  have good : Claims4 f s2404182 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1025,Z1988,(R u126 Z3211 126)⟩,⟨(R u15 Z308 15),(R u32 Z1199 32),(R u43 Z2227 43),Z3795⟩,⟨(R u43 (R u15 Z525 15) 43),Z1404,(R u34 (R u18 Z2551 18) 34),Z3986⟩,⟨Z821,(R u43 Z1766 43),(R Z2752 u119 119),Z4139⟩⟩,⟨⟨(R u65 Z116 65),Z1065,Z2020,Z3321⟩,⟨Z342,Z1235,(R Z2270 u107 107),Z3898⟩,⟨Z600,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2630,Z4017⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),Z2859,(R u82 Z901 82)⟩⟩,⟨⟨Z186,(R u82 Z1109 82),Z2044,Z3517⟩,⟨Z403,(R u18 Z1293 18),(R u126 Z2369 126),Z3921⟩,⟨(R u45 (R u15 Z633 15) 45),(R u32 Z1514 32),Z2673,Z4043⟩,⟨Z936,Z1881,(R (R (R (R u57 (R Z2933 u41 41) 57) u59 59) u61 61) u185 185),Z936⟩⟩,⟨⟨(R u65 Z232 65),Z1158,(R u34 Z2134 34),Z3639⟩,⟨Z486,Z1355,Z2465,Z3944⟩,⟨Z707,(R u34 (R u1 Z1669 1) 34),Z2706,Z4088⟩,⟨Z970,(R u98 Z1938 98),Z3087,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1039,(R Z2005 u119 119),(R u126 Z3222 126)⟩,⟨(R u15 Z315 15),Z1211,(R u43 Z2231 43),Z3813⟩,⟨(R u43 (R u15 Z531 15) 43),(R u32 Z1412 32),(R u98 (R u82 Z2577 82) 98),Z3999⟩,⟨(R (R Z828 u79 79) u96 96),Z1791,(R Z2778 u62 62),Z4144⟩⟩,⟨⟨(R u65 Z126 65),Z1072,Z2028,Z3328⟩,⟨(R Z350 u79 79),Z1247,(R (R (R (R u45 (R Z2297 u41 41) 45) u47 47) u61 61) u173 173),Z3902⟩,⟨Z613,Z1491,(R (R Z2645 u119 119) u123 123),Z4025⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u82 Z907 82)⟩⟩,⟨⟨Z194,(R u82 Z1120 82),Z2051,Z3559⟩,⟨(R u1 Z411 1),(R u18 Z1305 18),(R u126 Z2375 126),Z3926⟩,⟨Z650,Z1534,Z2681,Z4048⟩,⟨Z948,(R (R Z1900 u97 97) u109 109),Z2965,Z948⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3651⟩,⟨Z501,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2476,Z3952⟩,⟨Z720,(R u98 Z1737 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4105⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨Z88,Z1048,(R Z2009 u119 119),(R (R u126 Z3227 126) u128 128)⟩,⟨Z319,Z1218,Z2242,Z3847⟩,⟨(R (R Z560 u79 79) u107 107),Z1452,Z2594,Z4005⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2783,Z4150⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1081 18),Z2032,Z3489⟩,⟨Z363,Z1256,Z2329,Z3910⟩,⟨(R Z617 u92 92),(R Z1497 u95 95),Z2653,Z4029⟩,⟨(R u82 Z914 82),Z1852,Z2897,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1130,Z2055,Z3598⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),Z2435,Z3933⟩,⟨(R (R Z668 u79 79) u109 109),(R u126 Z1546 126),Z2691,Z4057⟩,⟨Z953,(R u34 Z1910 34),(R u126 Z3003 126),Z953⟩⟩,⟨⟨Z287,(R u32 Z1184 32),(R u43 Z2179 43),Z3690⟩,⟨(R Z510 u66 66),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2486 u128 128),Z3956⟩,⟨(R u15 Z735 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2736,Z4109⟩,⟨(R u82 Z997 82),Z1959,(R (R (R Z3119 u92 92) u123 123) u128 128),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1057,Z2014,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z330,(R Z1230 u96 96),Z2266,Z3866⟩,⟨(R (R Z588 u16 16) u140 140),(R (R Z1468 u31 31) u157 157),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4009⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),(R u126 Z2794 126),Z4158⟩⟩,⟨⟨Z175,(R u18 Z1094 18),Z2040,Z3496⟩,⟨Z399,(R Z1285 u121 121),(R u45 Z2336 45),Z3914⟩,⟨(R u45 Z628 45),(R u32 Z1501 32),Z2664,Z4036⟩,⟨Z924,(R u45 Z1867 45),(R (R Z2907 u119 119) u128 128),Z924⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R (R Z2116 u97 97) u107 107) u109 109) u121 121),Z3632⟩,⟨(R u65 Z446 65),Z1341,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3938⟩,⟨Z701,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2696,Z4061⟩,⟨Z963,(R u34 Z1922 34),(R Z3015 u121 121),Z963⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1190 32),(R (R (R (R u43 (R Z2196 u41 41) 43) u47 47) u59 59) u171 171),Z3765⟩,⟨(R u15 Z518 15),(R u32 Z1395 32),Z2511,Z3982⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u43 Z1754 43),(R Z2747 u119 119),Z4134⟩,⟨(R u82 Z1009 82),(R (R (R Z1982 u47 47) u55 55) u167 167),(R u127 (R u126 Z3154 126) 127),(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1027,Z1989,(R u126 Z3212 126)⟩,⟨(R u15 Z309 15),(R u32 Z1200 32),(R u43 Z2228 43),Z3799⟩,⟨(R u43 Z528 43),(R u32 Z1406 32),(R u34 (R u18 Z2557 18) 34),Z3991⟩,⟨(R (R Z824 u79 79) u96 96),Z1769,Z2753,Z4141⟩⟩,⟨⟨(R u65 Z117 65),Z1069,Z2021,Z3323⟩,⟨Z345,Z1236,(R Z2271 u107 107),Z3899⟩,⟨Z604,Z1478,(R (R Z2641 u119 119) u123 123),Z4018⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),Z2871,(R u82 Z902 82)⟩⟩,⟨⟨Z187,(R u82 Z1113 82),Z2045,Z3521⟩,⟨Z404,(R u18 Z1297 18),Z2370,Z3922⟩,⟨(R u45 (R u15 Z634 15) 45),(R Z1525 u62 62),Z2678,Z4044⟩,⟨Z938,Z1882,(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),Z938⟩⟩,⟨⟨(R u65 Z233 65),Z1161,(R u98 Z2154 98),Z3641⟩,⟨Z488,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2466,Z3945⟩,⟨Z713,(R u34 (R Z1729 u2 2) 34),Z2710,Z4091⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),Z3091,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1043,Z2006,(R (R u126 Z3224 126) u128 128)⟩,⟨Z316,Z1212,(R u43 Z2233 43),Z3816⟩,⟨(R u43 Z532 43),(R u32 Z1413 32),(R u98 (R u82 Z2583 82) 98),Z4000⟩,⟨(R Z829 u96 96),(R (R Z1794 u97 97) u107 107),(R Z2779 u62 62),Z4145⟩⟩,⟨⟨(R u65 Z127 65),Z1074,Z2029,Z3382⟩,⟨(R Z351 u79 79),(R u57 Z1248 57),(R (R (R (R u45 (R Z2299 u41 41) 45) u47 47) u61 61) u173 173),Z3904⟩,⟨(R Z614 u92 92),(R Z1494 u95 95),(R (R Z2646 u119 119) u123 123),Z4026⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u82 Z909 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1121 82),Z2052,Z3561⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),(R Z2377 u109 109),Z3928⟩,⟨Z652,(R u126 Z1535 126),Z2682,Z4051⟩,⟨Z950,(R (R Z1903 u97 97) u109 109),(R u57 Z2968 57),Z950⟩⟩,⟨⟨Z244,(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3661⟩,⟨Z504,Z1381,(R Z2482 u128 128),Z3953⟩,⟨Z721,(R u98 Z1739 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4106⟩,⟨(R u18 Z982 18),(R u98 Z1950 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1051,(R Z2010 u119 119),(R u126 Z3228 126)⟩,⟨(R u15 Z320 15),Z1224,Z2261,Z3848⟩,⟨(R (R Z564 u79 79) u107 107),Z1453,Z2598,Z4006⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R u126 Z2787 126),Z4153⟩⟩,⟨⟨Z139,(R u18 Z1083 18),Z2033,Z3491⟩,⟨Z386,Z1262,(R u45 Z2330 45),Z3911⟩,⟨Z618,Z1498,Z2654,Z4030⟩,⟨(R u82 (R Z916 u66 66) 82),(R u45 Z1854 45),Z2901,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1132,Z2056,Z3602⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),Z2446,Z3934⟩,⟨(R (R Z670 u79 79) u109 109),(R u32 Z1617 32),Z2692,Z4058⟩,⟨Z960,(R u34 Z1911 34),(R u126 Z3004 126),Z960⟩⟩,⟨⟨Z288,Z1186,(R (R (R (R u43 (R Z2191 u41 41) 43) u47 47) u59 59) u171 171),Z3691⟩,⟨Z512,(R (R Z1391 u92 92) u123 123),(R Z2487 u128 128),Z3957⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1746,Z2744,Z4110⟩,⟨(R u82 Z999 82),Z1962,(R (R (R Z3120 u92 92) u123 123) u128 128),(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1058,Z2016,Z3317⟩,⟨Z332,(R Z1232 u96 96),Z2267,Z3868⟩,⟨(R (R Z590 u16 16) u140 140),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4010⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),Z2795,Z4160⟩⟩,⟨⟨Z176,(R u82 Z1103 82),Z2041,Z3498⟩,⟨Z400,(R Z1286 u121 121),(R Z2355 u62 62),Z3916⟩,⟨(R u15 Z630 15),(R u32 Z1502 32),Z2665,Z4038⟩,⟨Z926,Z1868,(R (R Z2909 u119 119) u128 128),Z926⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2117,Z3633⟩,⟨(R u65 Z447 65),Z1343,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3941⟩,⟨Z702,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2697,Z4063⟩,⟨Z964,(R u98 Z1932 98),Z3071,Z964⟩⟩,⟨⟨Z300,(R u32 Z1191 32),Z2223,Z3773⟩,⟨(R u43 (R u15 Z519 15) 43),(R u32 Z1399 32),(R (R Z2538 u97 97) u121 121),Z3983⟩,⟨Z814,(R u43 Z1763 43),(R Z2748 u119 119),Z4135⟩,⟨(R u82 Z1012 82),(R (R (R Z1983 u47 47) u55 55) u167 167),(R u127 Z3165 127),(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1032,Z1993,(R u126 Z3220 126)⟩,⟨Z310,(R u32 Z1202 32),(R u43 Z2229 43),Z3800⟩,⟨(R u15 Z529 15),(R u32 Z1407 32),(R u34 (R u18 Z2560 18) 34),Z3993⟩,⟨(R (R Z826 u79 79) u96 96),Z1778,Z2756,Z4142⟩⟩,⟨⟨(R u65 Z118 65),Z1070,Z2025,Z3325⟩,⟨(R Z347 u79 79),(R u57 Z1239 57),(R Z2273 u107 107),Z3900⟩,⟨Z606,Z1479,(R (R Z2642 u119 119) u123 123),Z4020⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),Z2872,(R u82 Z903 82)⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1114 82),Z2046,Z3524⟩,⟨Z405,(R u18 Z1299 18),(R u126 Z2371 126),Z3923⟩,⟨(R u45 Z637 45),Z1532,Z2679,Z4045⟩,⟨Z940,Z1888,(R (R (R (R u57 (R Z2935 u41 41) 57) u59 59) u61 61) u185 185),Z940⟩⟩,⟨⟨(R u65 Z237 65),(R Z1176 u95 95),(R u98 Z2157 98),Z3642⟩,⟨Z497,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2468,Z3947⟩,⟨Z718,(R u98 Z1735 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4095⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1044,(R Z2007 u119 119),(R (R u126 Z3225 126) u128 128)⟩,⟨(R u15 Z317 15),Z1214,Z2235,Z3817⟩,⟨Z541,Z1418,(R u98 (R u82 Z2586 82) 98),Z4002⟩,⟨Z830,(R (R Z1796 u97 97) u107 107),(R u126 Z2781 126),Z4146⟩⟩,⟨⟨(R u65 Z128 65),Z1076,Z2030,Z3385⟩,⟨(R Z352 u79 79),(R u57 Z1251 57),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3906⟩,⟨(R Z615 u92 92),(R Z1495 u95 95),Z2647,Z4027⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1126,Z2053,Z3582⟩,⟨(R u1 Z420 1),(R u82 Z1319 82),(R u127 Z2416 127),Z3931⟩,⟨(R (R Z666 u79 79) u109 109),(R u126 Z1536 126),Z2683,Z4053⟩,⟨Z951,Z1905,(R u57 Z2969 57),Z951⟩⟩,⟨⟨Z275,(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3670⟩,⟨(R Z506 u66 66),(R (R Z1388 u92 92) u95 95),(R Z2484 u128 128),Z3954⟩,⟨Z722,(R u98 Z1740 98),Z2733,Z4107⟩,⟨(R u18 Z983 18),Z1955,Z3111,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1052,Z2011,(R (R u126 Z3229 126) u128 128)⟩,⟨Z323,Z1227,Z2262,Z3849⟩,⟨Z565,Z1455,Z2610,Z4007⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R u126 Z2788 126),Z4154⟩⟩,⟨⟨Z172,(R u18 Z1087 18),Z2034,Z3493⟩,⟨Z387,Z1264,(R u45 Z2331 45),Z3912⟩,⟨(R u15 Z621 15),(R Z1499 u95 95),Z2655,Z4032⟩,⟨Z917,(R u45 Z1860 45),Z2904,Z917⟩⟩,⟨⟨(R u1 Z213 1),Z1135,Z2057,Z3603⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3935⟩,⟨Z671,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2693,Z4059⟩,⟨Z961,(R u34 Z1916 34),Z3007,Z961⟩⟩,⟨⟨Z289,(R u32 Z1187 32),(R (R (R (R u43 (R Z2193 u41 41) 43) u47 47) u59 59) u171 171),Z3742⟩,⟨(R u15 Z513 15),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2488,Z3959⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u43 Z1751 43),Z2745,Z4112⟩,⟨(R u82 Z1000 82),Z1971,(R (R (R Z3122 u92 92) u123 123) u128 128),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1063,Z2017,Z3318⟩,⟨Z333,(R Z1233 u96 96),Z2268,Z3895⟩,⟨Z595,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4013⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R u126 Z2799 126),Z4163⟩⟩,⟨⟨Z184,(R u82 Z1107 82),Z2042,Z3500⟩,⟨Z401,Z1288,(R u126 Z2367 126),Z3918⟩,⟨(R u45 (R u15 Z631 15) 45),(R u32 Z1503 32),Z2670,Z4041⟩,⟨Z934,(R u45 Z1872 45),(R (R Z2910 u119 119) u128 128),Z934⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z2128 34),Z3635⟩,⟨(R u65 Z449 65),Z1344,Z2462,Z3942⟩,⟨Z704,(R u34 (R u1 Z1663 1) 34),Z2699,Z4079⟩,⟨Z966,(R u98 Z1936 98),Z3085,Z966⟩⟩,⟨⟨(R u15 Z302 15),(R u32 Z1196 32),(R u43 Z2224 43),Z3793⟩,⟨(R u43 Z522 43),(R u32 Z1400 32),(R (R Z2539 u97 97) u121 121),Z3984⟩,⟨Z816,(R u43 Z1764 43),(R Z2749 u119 119),Z4136⟩,⟨(R Z1021 u92 92),(R (R (R Z1984 u47 47) u55 55) u167 167),(R u126 Z3208 126),(R Z1021 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1038,Z1999,(R u126 Z3221 126)⟩,⟨(R u15 Z314 15),Z1205,(R u43 Z2230 43),Z3810⟩,⟨(R u43 (R u15 Z530 15) 43),(R u32 Z1411 32),(R u34 (R u18 Z2561 18) 34),Z3994⟩,⟨(R (R Z827 u79 79) u96 96),Z1779,Z2757,Z4143⟩⟩,⟨⟨(R u65 Z125 65),Z1071,Z2027,Z3327⟩,⟨(R Z348 u79 79),(R u57 Z1242 57),(R u45 Z2285 45),Z3901⟩,⟨(R Z612 u92 92),Z1490,(R Z2644 u123 123),Z4022⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),Z2878,(R u82 Z906 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1115 82),Z2047,Z3546⟩,⟨Z406,(R u18 Z1303 18),(R u126 Z2374 126),Z3924⟩,⟨(R u45 Z638 45),(R u126 Z1533 126),Z2680,Z4046⟩,⟨Z941,Z1894,(R (R (R (R u57 (R Z2938 u41 41) 57) u59 59) u61 61) u185 185),Z941⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2158 98),Z3644⟩,⟨Z498,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2470,Z3949⟩,⟨Z719,(R u98 Z1736 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4099⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1046,(R Z2008 u119 119),(R (R u126 Z3226 126) u128 128)⟩,⟨(R u15 Z318 15),Z1215,Z2240,Z3823⟩,⟨Z546,Z1447,(R u98 (R u82 Z2587 82) 98),Z4003⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2782,Z4149⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1077 18),Z2031,Z3488⟩,⟨Z353,(R u57 Z1254 57),(R (R (R (R u45 (R Z2302 u41 41) 45) u47 47) u61 61) u173 173),Z3909⟩,⟨(R Z616 u92 92),(R Z1496 u95 95),Z2652,Z4028⟩,⟨(R u82 Z912 82),Z1850,(R (R (R Z2884 u55 55) u64 64) u184 184),(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1129,Z2054,Z3586⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),(R (R (R Z2430 u79 79) u107 107) u109 109),Z3932⟩,⟨(R (R Z667 u79 79) u109 109),(R u126 Z1545 126),Z2690,Z4056⟩,⟨Z952,(R u34 Z1906 34),(R Z2991 u62 62),Z952⟩⟩,⟨⟨Z282,Z1182,Z2166,Z3689⟩,⟨(R Z509 u66 66),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2485 u128 128),Z3955⟩,⟨Z723,(R u98 Z1742 98),Z2735,Z4108⟩,⟨(R u18 Z985 18),Z1958,(R (R Z3118 u123 123) u128 128),(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1053,Z2013,(R u127 Z3255 127)⟩,⟨Z329,(R Z1229 u96 96),Z2265,Z3854⟩,⟨Z575,Z1464,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4008⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),(R u126 Z2793 126),Z4156⟩⟩,⟨⟨Z174,(R u18 Z1089 18),Z2039,Z3495⟩,⟨Z398,Z1273,(R u45 Z2333 45),Z3913⟩,⟨(R u45 (R u15 Z622 15) 45),Z1500,Z2656,Z4034⟩,⟨Z922,(R u45 Z1866 45),(R (R Z2906 u119 119) u128 128),Z922⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1150 u31 31) u151 151),Z2060,Z3613⟩,⟨(R u65 Z443 65),(R Z1337 u92 92),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3936⟩,⟨Z699,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2694,Z4060⟩,⟨Z962,(R u34 Z1917 34),(R u126 Z3010 126),Z962⟩⟩,⟨⟨(R Z296 u66 66),Z1189,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3756⟩,⟨(R u15 Z517 15),(R (R Z1393 u95 95) u123 123),(R u57 Z2499 57),Z3981⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1752,Z2746,Z4133⟩,⟨(R u82 Z1008 82),(R (R (R Z1979 u47 47) u55 55) u167 167),(R u127 (R u126 Z3152 126) 127),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1064,Z2019,Z3319⟩,⟨Z336,(R Z1234 u96 96),Z2269,Z3896⟩,⟨Z598,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2624,Z4014⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),Z2802,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z185,(R u82 Z1108 82),Z2043,Z3505⟩,⟨Z402,(R u18 Z1290 18),Z2368,Z3920⟩,⟨(R u15 Z632 15),(R u32 Z1512 32),Z2671,Z4042⟩,⟨Z935,Z1875,(R Z2911 u128 128),Z935⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u34 Z2131 34),Z3637⟩,⟨(R u65 Z450 65),Z1349,Z2463,Z3943⟩,⟨Z706,(R u34 (R u1 Z1666 1) 34),Z2700,Z4085⟩,⟨Z967,(R u98 Z1937 98),Z3086,Z967⟩⟩,⟨⟨(R u15 Z305 15),(R u32 Z1197 32),(R u43 Z2226 43),Z3794⟩,⟨(R u15 Z524 15),(R u32 Z1401 32),Z2541,Z3985⟩,⟨Z818,Z1765,(R Z2750 u119 119),Z4137⟩,⟨Z1023,Z1986,(R u126 Z3209 126),Z1023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
