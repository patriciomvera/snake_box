import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2520326 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15705350250) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167022219) (lf 14832804051) (lf 3227907)) (node (lf 43433863553039) (lf 32439284424723) (lf 123709890928797) (lf 3391835)) (node (lf 972861642219094152) (lf 33539064504349) (lf 108807751456828358694338600) (lf 138548129792016)) (node (lf 1417385) (lf 7181295691) (lf 132506990739632) (lf 15369355310))) (node (node (lf 9597689991) (lf 7315234829) (lf 1777753) (lf 3244315)) (node (lf 792713258540826760) (lf 12685058227) (lf 53332555800657) (lf 3342697)) (node (lf 12550627467) (lf 4094042145) (lf 1630362445917470794) (lf 136349643374616)) (node (lf 100617059377319) (lf 15906513101) (lf 8389566517) (lf 136351656640566))) (node (node (lf 110511187435657) (lf 1360112928808026126) (lf 136904298930389) (lf 3506479)) (node (lf 12013756563) (lf 450613) (lf 128658163130530) (lf 3277173)) (node (lf 14966546583) (lf 125358554317000) (lf 68726792478797) (lf 138548935098396)) (node (lf 335911) (lf 62128917192783) (lf 136905574121688) (lf 827459))) (node (node (lf 13624270987) (lf 7583703081) (lf 1558297153620230170) (lf 3178821)) (node (lf 14429659287) (lf 1414163272302936090) (lf 128108608413863) (lf 3506559)) (node (lf 53328528744465) (lf 5973352521) (lf 9298240007368016167084) (lf 15436374118)) (node (lf 58827831877675) (lf 1728595) (lf 139105067245789) (lf 1753189)))) (node (node (node (node (lf 1204363) (lf 16912449637) (lf 1204363) (lf 1204363)) (lf 8633913990596238000266) (lf 16443449557) (lf 3416479)) (node (lf 9731956871) (lf 92484965266054652776169490) (lf 139103053717661) (lf 3408225)) (node (lf 118757524668552) (lf 8389107757) (lf 132506789404841) (lf 95667712540696)) (node (lf 1876141) (lf 1679437) (lf 7852548179) (lf 136351119769646))) (node (node (lf 11208351879) (lf 15906218155) (lf 53332287234073) (lf 3195173)) (node (lf 936845489248256136) (lf 16443220149) (lf 12986944728738332016672) (lf 3244397)) (node (lf 85837127663781805736280084) (lf 614467) (lf 138004616012003) (lf 95667980976156)) (node (lf 127005875314855) (lf 44535523106831) (lf 136905641074869) (lf 14362820666))) (node (node (lf 1812062219) (lf 96768768688294) (lf 123709622395033) (lf 3522871)) (node (lf 86321931657363) (lf 8120623129) (lf 958565) (lf 3424633)) (node (lf 122056126677134) (lf 12027628456416746422278) (lf 110016382146554406048989228) (lf 12215148598)) (node (lf 335881) (lf 62128917192777) (lf 16712007896) (lf 16643981379))) (node (node (lf 7453250302387237781643) (lf 97318524493969) (lf 8389402717) (lf 3293509)) (node (lf 12282159251) (lf 102816351084699) (lf 1044962122311188646) (lf 10939924496)) (node (lf 319523) (lf 14027399367) (lf 1974385) (lf 16107462768)) (node (lf 58827831861259) (lf 118211795902611) (lf 139104664395965) (lf 16107880560)))) (node (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 16443416725) (lf 3383707)) (node (lf 11745222791) (lf 819754100241744018) (lf 1826911) (lf 3162467)) (node (lf 3959644179) (lf 103916399599773) (lf 136905372803241) (lf 10201186328)) (node (lf 30239724216359) (lf 6241787981) (lf 203417436569650) (lf 12214452278))) (node (node (lf 13356032135) (lf 12684992653) (lf 136903762043093) (lf 3326245)) (node (lf 5570224147) (lf 3691405351) (lf 123709958095064) (lf 3375473)) (node (lf 121506572230805) (lf 630857) (lf 1126029664987136170) (lf 14362574876)) (node (lf 127005875298439) (lf 12322848423588720590862) (lf 1135041811574325428) (lf 126456320278586))) (node (node (lf 5033385995) (lf 1450033) (lf 8265118743802991411352) (lf 3522875)) (node (lf 954862087519248530) (lf 991273) (lf 2007269) (lf 3375485)) (node (lf 122056126677134) (lf 127008023044231) (lf 132507057873101) (lf 639011)) (node (lf 15637749927) (lf 123709085556881) (lf 16846250171) (lf 827470))) (node (node (lf 112709673787531) (lf 132503030800529) (lf 6241755165) (lf 3342663)) (node (lf 14429642887) (lf 1126003273486450842) (lf 66528037642343) (lf 9664225296)) (node (lf 1368227) (lf 14564335817) (lf 62129454063665) (lf 16912769148)) (node (lf 102816082665643) (lf 5973385299) (lf 1139548160517701820) (lf 126458870415456)))) (node (node (node (node (lf 2617368583) (lf 138554169589866) (lf 2617368583) (lf 2617368583)) (lf 3288702989) (lf 999917878962176150) (lf 3375377)) (node (lf 82209907429036952849072140) (lf 7852171315) (lf 15101321431) (lf 3457383)) (node (lf 10537361547) (lf 139100905906333) (lf 1925227) (lf 15369175064)) (node (lf 56628540203047) (lf 14027432139) (lf 8389599349) (lf 15369420854))) (node (node (lf 84122371432583) (lf 26941189349391) (lf 123709622509721) (lf 3244331)) (node (lf 12013707411) (lf 12282380454) (lf 1859683) (lf 3506545)) (node (lf 990895282651873428) (lf 1876169) (lf 1941613) (lf 126454307012636)) (node (lf 8486322021408760414342) (lf 62127843434573) (lf 8121131097) (lf 138550948364346))) (node (node (lf 11476770955) (lf 7583703087) (lf 6241738779) (lf 3473729)) (node (lf 100615582834835) (lf 33539064422427) (lf 1612345848116297766) (lf 3383707)) (node (lf 2214830097) (lf 1646665) (lf 139104396091597) (lf 15033172003)) (node (lf 1044931881915957384) (lf 132505178546321) (lf 1711436585663037532) (lf 16107044942))) (node (node (lf 112710479126669) (lf 1466419) (lf 68725987057741) (lf 3490127)) (node (lf 5972893705) (lf 4094124085) (lf 66527500754985) (lf 126453501706256)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 1657386792259289136) (lf 11677581358)) (node (lf 129205167038635) (lf 7852466261) (lf 2056415) (lf 138553498501216))))) (node (node (node (node (node (lf 1138823) (lf 16107044965) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 16443416787) (lf 3293443)) (node (lf 43433863536651) (lf 3959873587) (lf 139103322218701) (lf 3490139)) (node (lf 118757524684948) (lf 68723570860061) (lf 108807751488355205353373736) (lf 85772107743256)) (node (lf 1482921) (lf 5302214667) (lf 132506990543024) (lf 126455514972206))) (node (node (lf 11208302727) (lf 11879686315) (lf 66526963769429) (lf 3375389)) (node (lf 936828446616682632) (lf 12148170901) (lf 12986944728738600517712) (lf 3391851)) (node (lf 837755303000948874) (lf 401441) (lf 1630362445917470762) (lf 138548666662936)) (node (lf 96218610196615) (lf 14027432077) (lf 112434676557187076642734132) (lf 138550679928886))) (node (node (lf 900803498022609030) (lf 97318524510375) (lf 123709622493337) (lf 3522863)) (node (lf 14161240211) (lf 450601) (lf 827491) (lf 3342709)) (node (lf 14966546575) (lf 1630279) (lf 68726792478765) (lf 11677319203)) (node (lf 7046766631) (lf 53331750412305) (lf 16712106216) (lf 15435874371))) (node (node (lf 11476885643) (lf 7583703057) (lf 1810525) (lf 3195205)) (node (lf 100615582834823) (lf 1414162721943142426) (lf 127008828350631) (lf 3539327)) (node (lf 6509830169) (lf 7047094345) (lf 8855504637150434525356) (lf 15704342563)) (node (lf 32438747488267) (lf 696403) (lf 139105067180253) (lf 1876182)))) (node (node (node (node (lf 1335435) (lf 16913309820) (lf 1335435) (lf 1335435)) (lf 8633913991695749628042) (lf 14564368533) (lf 3482023)) (node (lf 96216999387271) (lf 102816619602099) (lf 139103053652125) (lf 3490145)) (node (lf 1269787) (lf 8389107741) (lf 136904835915977) (lf 100065759117336)) (node (lf 1876149) (lf 5436448843) (lf 7852548147) (lf 138550143057966))) (node (node (lf 13355835527) (lf 12685025453) (lf 66526963769369) (lf 3227941)) (node (lf 936845489248239752) (lf 16443154581) (lf 123710025212113) (lf 3309933)) (node (lf 85837127663781805736280076) (lf 680003) (lf 138004616011947) (lf 100066027552796)) (node (lf 100617059360903) (lf 43435743043599) (lf 139104664330421) (lf 123157785346106))) (node (node (lf 2885804043) (lf 96768768688270) (lf 136904298930329) (lf 3359035)) (node (lf 99516339658901) (lf 434201) (lf 1876195) (lf 3449251)) (node (lf 14899429526) (lf 12027736542807803314182) (lf 110016824868412175078228012) (lf 12482723875)) (node (lf 860201) (lf 53331750363153) (lf 136905574121688) (lf 16912449603))) (node (node (lf 9887797121271134789642) (lf 132503030849705) (lf 6510321693) (lf 3342661)) (node (lf 14429642899) (lf 138001260109995) (lf 127558852591782) (lf 95667175669776)) (node (lf 352291) (lf 14564270279) (lf 62129722695761) (lf 16643981347)) (node (lf 90067113590792198824411146) (lf 14363033811) (lf 1139548161054703836) (lf 16644751480)))) (node (node (node (node (lf 2617319431) (lf 138553901154406) (lf 2617319431) (lf 2617319431)) (lf 3020251149) (lf 119311441649815) (lf 3293449)) (node (lf 783705509597364358) (lf 837768498751226002) (lf 794719) (lf 3309923)) (node (lf 3959644171) (lf 139100906021037) (lf 8855486620552901755048) (lf 14362542104)) (node (lf 56628003282983) (lf 7315529805) (lf 203417436438578) (lf 14362787894))) (node (node (lf 7305658333200028598407) (lf 15906349229) (lf 119311441764505) (lf 3162407)) (node (lf 5570256915) (lf 1396146124410372118) (lf 123709958095056) (lf 3408241)) (node (lf 121508719730837) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 123155772080156)) (node (lf 6715398561535624495238) (lf 12322848423038629232654) (lf 2039929) (lf 128655343566906))) (node (node (lf 5033517067) (lf 3288719405) (lf 9150562459341049888920) (lf 3350935)) (node (lf 1237015) (lf 991257) (lf 1892455) (lf 3391869)) (node (lf 18143888220177) (lf 126458200129735) (lf 132507057873069) (lf 1335374)) (node (lf 11879653513) (lf 132505178579089) (lf 138555311341754) (lf 1876046))) (node (node (lf 95118293049483) (lf 797232803100295312) (lf 8389369885) (lf 3359055)) (node (lf 14429905047) (lf 1126003273486385306) (lf 62129454243913) (lf 9664315408)) (node (lf 1400995) (lf 15638077641) (lf 1657386792527921232) (lf 100067235512366)) (node (lf 96218878664843) (lf 6241820755) (lf 9335178535360133824700) (lf 128657893703776)))) (node (node (node (node (lf 4764852231) (lf 136355548954736) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 972895731106496662) (lf 3490065)) (node (lf 82209907429036952849072136) (lf 499765) (lf 1843423) (lf 3211625)) (node (lf 12550643867) (lf 1135011022027194524) (lf 59930565173323) (lf 126454038577176)) (node (lf 56628003266567) (lf 14832738507) (lf 8121131093) (lf 126456051843126))) (node (node (lf 92918464454791) (lf 1360113478899417126) (lf 136903762043081) (lf 3309867)) (node (lf 10403111059) (lf 12282380438) (lf 7181492323) (lf 3539313)) (node (lf 990895282651873420) (lf 1745101) (lf 68727060930667) (lf 128653330300956)) (node (lf 8486322024707295297670) (lf 53331750412361) (lf 8121032793) (lf 639043))) (node (node (lf 13624254603) (lf 62125695688721) (lf 1558297154291384394) (lf 3506497)) (node (lf 118207768879251) (lf 32439015923739) (lf 1612345848116068390) (lf 3408255)) (node (lf 53328528777233) (lf 5436416071) (lf 139104396091565) (lf 15033720928)) (node (lf 1400875) (lf 132506252353681) (lf 1711436585663037500) (lf 16643981390))) (node (node (lf 112711552868493) (lf 3691421747) (lf 53332555702301) (lf 3539279)) (node (lf 119307280507029) (lf 4094124077) (lf 66528037642313) (lf 128652524994576)) (node (lf 1384611) (lf 15638012041) (lf 132507057856721) (lf 14362722350)) (node (lf 102816082649227) (lf 5973385237) (lf 2048222) (lf 15435874405))))) (node (node (node (node (node (lf 1204359) (lf 16643981413) (lf 1204359) (lf 1204359)) (lf 8633913991695816810658) (lf 14295916693) (lf 3326211)) (node (lf 43433863536647) (lf 3691405331) (lf 123709890863261) (lf 3318163)) (node (lf 972861642219094152) (lf 8389107765) (lf 136905372803303) (lf 10200834072)) (node (lf 1876137) (lf 58829174300683) (lf 132506722107568) (lf 128654538260526))) (node (node (lf 13355786375) (lf 12684992683) (lf 53332287332377) (lf 3490077)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 12986944728738600517664) (lf 3457387)) (node (lf 1286173) (lf 175925887369248) (lf 1630362445917274154) (lf 10469269532)) (node (lf 127005338443943) (lf 15906611405) (lf 139104933028053) (lf 12482797626))) (node (node (lf 900812294115631238) (lf 96218744414351) (lf 136903762026649) (lf 3326259)) (node (lf 14161436819) (lf 450585) (lf 860261) (lf 3252619)) (node (lf 14966513807) (lf 56630151028807) (lf 68727060930637) (lf 11678277678)) (node (lf 401449) (lf 62127843434513) (lf 16712106200) (lf 15704342595))) (node (node (lf 13624369291) (lf 97318524526737) (lf 6510321749) (lf 3227973)) (node (lf 118207768879239) (lf 103916399648939) (lf 127558852821190) (lf 83572547584016)) (node (lf 6509830161) (lf 7047159881) (lf 9298226494919463764140) (lf 15704809578)) (node (lf 58827831894059) (lf 5704933395) (lf 139104664527069) (lf 15436791910)))) (node (node (node (node (lf 1335443) (lf 128658296356966) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 16443482325) (lf 3514795)) (node (lf 11745239183) (lf 100617462112403) (lf 1008927826794610844) (lf 3514795)) (node (lf 1946378251) (lf 103916399665309) (lf 136904835915945) (lf 102264782405656)) (node (lf 1026919682631073954) (lf 6241755211) (lf 7852417075) (lf 102266795671606))) (node (node (lf 11208417415) (lf 11879686285) (lf 12691900403601361141784) (lf 3260709)) (node (lf 1204243) (lf 1098981675319574676) (lf 123709890961617) (lf 3342701)) (node (lf 86322065875085) (lf 811075) (lf 138004481728683) (lf 102265050841116)) (node (lf 127005875364007) (lf 12322848423588720623686) (lf 1135043461982748852) (lf 12483076154))) (node (node (lf 5033287691) (lf 96768768655502) (lf 136903761928345) (lf 3391803)) (node (lf 117108525703317) (lf 991285) (lf 1908965) (lf 3187075)) (node (lf 14899429518) (lf 127008023060679) (lf 110016824881924623227781164) (lf 12483584058)) (node (lf 11879653543) (lf 62128917192721) (lf 16980599019) (lf 1753166))) (node (node (lf 86321394720907) (lf 132503030849681) (lf 8389369941) (lf 3162439)) (node (lf 118209782145171) (lf 846779546229620890) (lf 127008761233574) (lf 100065222246416)) (node (lf 417827) (lf 15638012103) (lf 62129722695729) (lf 16644333688)) (node (lf 90068884478223274941366282) (lf 14228807826) (lf 1139548161054703804) (lf 16913186940)))) (node (node (node (node (lf 4764803079) (lf 131957099724906) (lf 4764803079) (lf 4764803079)) (lf 7315234859) (lf 999917878962176198) (lf 3326217)) (node (lf 1187857) (lf 1482805) (lf 6510338127) (lf 3342691)) (node (lf 10404224881745549475850) (lf 139100906021021) (lf 9150634525732254580904) (lf 123155503644696)) (node (lf 56628540153895) (lf 5436448781) (lf 203416228479026) (lf 123157516910646))) (node (node (lf 1122313) (lf 8707709976289488486540) (lf 123709622509769) (lf 3211559)) (node (lf 10134659219) (lf 100617327796375) (lf 123709958062288) (lf 3457393)) (node (lf 846763051944411276) (lf 1679561) (lf 1126029664986939562) (lf 10469810204)) (node (lf 8486322024707362447522) (lf 1712209) (lf 66528306077785) (lf 131953878499386))) (node (node (lf 9597722763) (lf 3288719401) (lf 9150593986187708924056) (lf 3375425)) (node (lf 1252013892092182534) (lf 1531963) (lf 57731273482311) (lf 3416479)) (node (lf 2214830105) (lf 117661167575174) (lf 139104127639757) (lf 1753123)) (node (lf 15637815465) (lf 132506252353737) (lf 2072701) (lf 15435874382))) (node (node (lf 112710479093899) (lf 1080961229026328744) (lf 68725987057749) (lf 3408207)) (node (lf 118209782145159) (lf 1126002723126591642) (lf 62129454243881) (lf 14362476560)) (node (lf 1466531) (lf 14027399305) (lf 1657386792527921200) (lf 102266258800686)) (node (lf 129204361732267) (lf 7852433491) (lf 1139544861982818492) (lf 131956428636256)))) (node (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 4094009357) (lf 999917878962077846) (lf 3522833)) (node (lf 114908697059469) (lf 434197) (lf 1827031) (lf 3228009)) (node (lf 102814874558603) (lf 499761) (lf 59930564976683) (lf 128653061865496)) (node (lf 88858040197222780681601030) (lf 15906480331) (lf 8121131061) (lf 128655075131446))) (node (node (lf 92919001325703) (lf 1360113478899417102) (lf 119311441666201) (lf 3359023)) (node (lf 12013723795) (lf 12282282134) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 8117414155484147122316) (lf 1876173) (lf 62129722712141) (lf 131951865233436)) (node (lf 1384489) (lf 62127843434569) (lf 1693419988130267224) (lf 1753155))) (node (node (lf 10403045515) (lf 3288702993) (lf 1558297154291384346) (lf 3522881)) (node (lf 10268893319) (lf 1414163272303001642) (lf 1612345298024710182) (lf 3441023)) (node (lf 6509830173) (lf 5973286983) (lf 132507057627309) (lf 1335397)) (node (lf 32438747504683) (lf 1008921229187940496) (lf 1711436585662906428) (lf 16912449614))) (node (node (lf 112711552966797) (lf 3959857203) (lf 68725987057693) (lf 3211609)) (node (lf 119307280507017) (lf 4094124061) (lf 66528037642281) (lf 131951059927056)) (node (lf 1417379) (lf 1663051) (lf 132507057856689) (lf 123156980039726)) (node (lf 129205167055019) (lf 7852499029) (lf 3162371) (lf 15436914790))))) (node (node (node (node (node (lf 1335431) (lf 16644874360) (lf 1335431) (lf 1335431)) (lf 8633859947400709554314) (lf 14832836821) (lf 3350935)) (node (lf 9731956875) (lf 3959840787) (lf 139103322218653) (lf 3375457)) (node (lf 118757524684936) (lf 4094009373) (lf 132506789404873) (lf 10939990040)) (node (lf 1482925) (lf 13691871370) (lf 1085497268139327664) (lf 131953073193006))) (node (node (lf 10134610055) (lf 11611234445) (lf 66526963769417) (lf 3178789)) (node (lf 936845489248256140) (lf 12685058197) (lf 12986944728738600452128) (lf 3178861)) (node (lf 51131384569869) (lf 581699) (lf 1630361895557480490) (lf 10940022812)) (node (lf 100616656707719) (lf 14832738445) (lf 139104933028021) (lf 12482887738))) (node (node (lf 900812294652502150) (lf 792729753094504590) (lf 136904298930377) (lf 3408183)) (node (lf 7748434236364146507923) (lf 991287) (lf 893029) (lf 3375481)) (node (lf 10335993998) (lf 56630151012359) (lf 68727060930605) (lf 12214255651)) (node (lf 7046832169) (lf 62128917192781) (lf 136905574121688) (lf 16107044931))) (node (node (lf 13624500363) (lf 132503030849709) (lf 6510321741) (lf 3260741)) (node (lf 118209782161559) (lf 103916399648923) (lf 127558852821158) (lf 85771570872336)) (node (lf 1335331) (lf 5973286921) (lf 9298240007367613317292) (lf 16107044899)) (node (lf 58827026554891) (lf 679955) (lf 139104664527037) (lf 15705227370)))) (node (node (node (node (lf 89070240874630) (lf 131956831289446) (lf 89070240874630) (lf 89070240874630)) (lf 3288703019) (lf 14832803989) (lf 3547567)) (node (lf 11745222795) (lf 102816619585683) (lf 1135028616360984732) (lf 3539297)) (node (lf 3959660571) (lf 139100906021045) (lf 136905372803273) (lf 10201096216)) (node (lf 1368103) (lf 7315497035) (lf 203417436569682) (lf 12214362166))) (node (node (lf 13355901063) (lf 15906250925) (lf 123709622509781) (lf 3309861)) (node (lf 1812127763) (lf 1499191) (lf 1013431976714764496) (lf 3285391)) (node (lf 103914386186389) (lf 696387) (lf 1126029664987136202) (lf 10469621788)) (node (lf 127005338427527) (lf 12322848423588720623630) (lf 1117027413064843444) (lf 15369453626))) (node (node (lf 2885902347) (lf 96218677297294) (lf 9150593986187843240136) (lf 3506491)) (node (lf 954862087250813074) (lf 335897) (lf 1941733) (lf 3219847)) (node (lf 14899396750) (lf 118210990497927) (lf 139104396091627) (lf 548899)) (node (lf 11342766217) (lf 132506252353741) (lf 16980598971) (lf 15033172046))) (node (node (lf 95117487743115) (lf 132503030833297) (lf 6241820701) (lf 3211591)) (node (lf 12282159239) (lf 1126003273486450858) (lf 1908841) (lf 102264245534736)) (node (lf 811043) (lf 13490512009) (lf 62129722499121) (lf 16912449571)) (node (lf 90068884532266470469812234) (lf 1744981) (lf 1139548161054572732) (lf 15033213024)))) (node (node (node (node (lf 1543626759) (lf 136355146301546) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 8191327264458147414166) (lf 3293453)) (node (lf 44533509398541) (lf 434227) (lf 778319) (lf 3424615)) (node (lf 10537361555) (lf 139100905971869) (lf 9150666052578913616040) (lf 10201374744)) (node (lf 30239724199943) (lf 7315628109) (lf 2007157) (lf 12214640694))) (node (node (lf 9740205152083657170950) (lf 1433647) (lf 136904298930391) (lf 3162411)) (node (lf 10403094675) (lf 100617260679318) (lf 123709823844560) (lf 3482023)) (node (lf 990878240020267148) (lf 1745097) (lf 1126029114627145898) (lf 15369207836)) (node (lf 8486285992611741450374) (lf 53331750412365) (lf 8121131113) (lf 136351925076026))) (node (node (lf 10403029131) (lf 3288719377) (lf 6241804363) (lf 3408193)) (node (lf 10268893331) (lf 33539064487979) (lf 1612345848116297798) (lf 3359103)) (node (lf 53328528777241) (lf 126457260597382) (lf 139104127639725) (lf 1753251)) (node (lf 15637749897) (lf 123709085524113) (lf 68727329366077) (lf 15704342606))) (node (node (lf 95118293082253) (lf 1080961228892078224) (lf 53332555767837) (lf 3457359)) (node (lf 7896026202252887867526) (lf 1548349) (lf 66527500755017) (lf 123154966773776)) (node (lf 1859747) (lf 15638143177) (lf 1657386792527724592) (lf 11677491246)) (node (lf 102815948431499) (lf 6241853525) (lf 3129438) (lf 136354475212896)))) (node (node (node (node (lf 4765048839) (lf 138555109113976) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 999917328870719638) (lf 3162391)) (node (lf 114908697059465) (lf 958517) (lf 1843297) (lf 3309929)) (node (lf 12550627475) (lf 499745) (lf 58830516477995) (lf 131951596797976)) (node (lf 88859811120682653817520134) (lf 14832771277) (lf 8389566549) (lf 131953610063926))) (node (node (lf 92919001391241) (lf 1360113478899384334) (lf 136903762043033) (lf 3457327)) (node (lf 14161207443) (lf 100617260679318) (lf 126459139874978) (lf 3424627)) (node (lf 990895282651824268) (lf 1876181) (lf 62129722712109) (lf 136349911810076)) (node (lf 3288670247) (lf 44535523123217) (lf 136905641238745) (lf 15033172035))) (node (node (lf 11476787339) (lf 7583703085) (lf 1558297154291318810) (lf 3547567)) (node (lf 12282175639) (lf 1414163272303001626) (lf 128108608643239) (lf 3473791)) (node (lf 2214797329) (lf 7047028807) (lf 139104127393965) (lf 15435874339)) (node (lf 58827026571307) (lf 1080978823225868432) (lf 1711436585126035516) (lf 15034138720))) (node (node (lf 1171471) (lf 3557187603) (lf 139103322218709) (lf 3359067)) (node (lf 84122707067016) (lf 8389107771) (lf 108807456308923179341512744) (lf 136349106503696)) (node (lf 1482915) (lf 5302231115) (lf 132506990739664) (lf 11677769774)) (node (lf 129204361715851) (lf 14564368595) (lf 3187075) (lf 15704342629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208637b825b0ef9 0x1baa411c4c70a95 0xeb2412c26304b2 0x135a413c3c1092a) (w 0x1362414c327065a 0xd02415c16902de 0x10ac38d482d86e2 0x20c636c8654905f)) (q (w 0x206c3fa842b0e3d 0x1976307865c9067 0x20be408882f0fe1 0xd02364c6cb0d91) (w 0x1b6431e4835887a 0x20e627885bc906f 0x184630886d70bed 0x1b5a41dc6d90d0d))) (q (q (w 0x17dc343883d8db2 0x192a420c4a9107f 0x182c34c464b8db2 0x1b1a421c4dd0d33) (w 0x18f241ec5f7107a 0x74428b463d9062 0x211e1cc882c908b 0x1b5c424c6d90d61)) (q (w 0x21362fb85791097 0x18ac427c6c50d51 0x213c33248518a96 0x186a2a5c3330a96) (w 0x66411d461b8d1a 0x214e41b86b0909f 0x17da42ac46b0e79 0xbf439e46e18dc2)))) (q (q (q (w 0x396072841c90af 0x15e242cc1e50479 0x1ac4254885b8b76 0x3cc0a8485d8d0e) (w 0x2186011804690bf 0x218e12580610a69 0x15fa432c49b029d 0x6b427348678a9e)) (q (w 0x21ae21f85c890d3 0x1a22436c4490969 0x52a437c6d30daa 0x3840a7487181c2) (w 0x21d6438877a90e7 0x52c06f80e10f25 0x21e63ab800e90ef 0x23c007487b811e))) (q (q (w 0x1a2a43ec7730e92 0x220632d887f8d1a 0x1adc33b4883894e 0x22161ea84b48cef) (w 0x195a33cc68d0cf1 0x19fa32bc6d30daa 0x221e343867f8db2 0x1932306c60d0c9d)) (q (w 0x1834341464d8daa 0x222633f86d08c1b 0x3a441c8830649 0x1d6c007488b8ee2) (w 0x1d363a6800e8eb7 0x19aa446c1170232 0x223e31883330c0e 0xd0236ec6dd0bed))))) (q (q (q (q (w 0x20d2448c48308fe 0x125c3e648358866 0x2256305863e9127 0x17aa44bc659047e) (w 0x3a44cc4cf09a2 0x1adc36f47498e92 0x8fc31fc5f70c7e 0x190e30786429137)) (q (w 0xb1c3f5489d847e 0x1b4a450c793113f 0xb1c3fb48a38daa 0x48400748a58f2a) (w 0x1f8c3ab818c914f 0x22ae33083329153 0x22b626784d10bd9 0x1dc640587710319))) (q (q (w 0x181e0bc86070c61 0x18c6199829d0cd6 0x182630486bd0b25 0x17ea457c05d049d) (w 0x23c0a648b18b9e 0x22d606b814a9167 0x12642fd48b7823e 0x1d5e3ab88a69173)) (q (w 0x229e178806305dd 0xafa440c8810649 0x54245dc17102ea 0x7f429a48bd811e) (w 0x21440bc48bf8ba2 0xb7c326864690a3 0xa0c16f46478566 0x225e44b83249183)))) (q (q (q (w 0x1a1c36cc6d90ce5 0x23161ea88909187 0x12ba340c6d50d01 0x143c4488341079e) (w 0x231e2e285c90b4a 0x1e643d188c50f3d 0x1fa428287e4918b 0x232e2ac85829193)) (q (w 0x93a466c1ad09d5 0xbf43a048cf835a 0x20c436b48d185fe 0xc2c418c5f7064a) (w 0x1ec417e873891a7 0x1ca4185878a91ab 0x1cec185881891af 0x236e27884da91b3))) (q (q (w 0x17e40fd88af05e5 0x23763a2800e915f 0x34245dc8bb001d 0x237e05b840f0262) (w 0x1fca3a9c753001d 0xa8c06848e18976 0xfa61f4841891c7 0x14520dbc171036d)) (q (w 0x23962c1858106e6 0x239e26684d10b85 0x364474c28f0575 0xdc41bb858491d7) (w 0x182e30586b491db 0x1ad639984730ff1 0x23be26783a10acd 0x177235fc6cb0d7d)))))) (q (q (q (q (q (w 0x1409148f18b32 0x23d608b814a91e7 0x23de07880eb001d 0x1f3a47cc4cf0ac9) (w 0x1b342fe48fb892e 0x5e4000862711fb 0x79e0ef81e711ff 0x90235ec6d50d79)) (q (w 0x102c068490183ca 0x24161bc80449207 0xc92483c2c7102d 0xada31ec23d0c7a) (w 0x242e0c7890984f2 0x17f62ff85fd0001 0x164a2ffc8a30d65 0x88c10446b38b32))) (q (q (w 0x93a486c24f049a 0x2436486817102e6 0x243e16282c70e41 0x1e220dac1710369) (w 0x1dca488c7b703ca 0x124c47d4913858e 0x183e307865091f7 0x1372328c0f1029d)) (q (w 0x132c25f49158332 0xdcc1ee44bf82ee 0x14da48bc5810b06 0x14c248cc05f00c2) (w 0x165c2c8491b8a9e 0x19ce4248672923b 0x17aa424c1db049d 0x1fc11e491f8a9e)))) (q (q (q (w 0x248e14185949243 0x2496031805f0299 0x16ba493c0bf0295 0x1adc35249298812) (w 0x17c415485ea8d4b 0x894115824a8d6f 0x24b60e6824a9257 0x93a497c2a50b5d)) (q (w 0x1a8a498c90d00c6 0x14e42f846a38daa 0x24d630782dc9267 0x8f249bc5070afd) (w 0x63c274485390a6 0x24e6075814a89d3 0x17c249dc5390afd 0xde4055493d881a))) (q (q (w 0x25062d285ee927f 0x250e3c382570df9 0x250a4a2c23704b2 0x14ec2ef4943904a) (w 0x25261b58356928f 0x15da4a5c41f0832 0x1b2c34b494d8a76 0x1b2e079814a8d2f)) (q (w 0xd024a7c0630299 0x10042584951880e 0x2556248814e92a7 0x15fc2c181d50a29) (w 0x255e20483408a2b 0x256620483790681 0x256e21784350681 0x12d24aec4470681))))) (q (q (q (q (w 0x1244259495f92b6 0xafc060814a92c3 0x259613c82f492c7 0xfb24b3c4ef0b91) (w 0x7fc12749698802 0x25b6352852492d7 0x52c4b7c0c10575 0x1c1c007497181d2)) (q (w 0x25ce24b87d28e0f 0xccc00088fd0cc1 0x23f624b87da8cc3 0x1d4a0bdc17b001d) (w 0xf541a04975892e 0x25e6043814c92ef 0x1c424bdc4970f21 0xffc1f6497d892e))) (q (q (w 0x260620f841d12ff 0xe7c25849838056 0x223c0bc4985896a 0x12cc1b884b0911f) (w 0x262620485ea930f 0xd524c5c10f0e61 0x2204252498d86d6 0x263e1e684a89103)) (q (w 0x39235cc68d0d71 0x126c45b40e5906a 0x107c1b584189323 0x26562f7878a9327) (w 0xaea4cbc4e3097d 0xf442594999851a 0x267641f84a49337 0x116c4cfc6810db5)))) (q (q (q (w 0xe0c33049a18bee 0xda427549a386fe 0x10dc20c49a586e6 0x15961d28564934f) (w 0x26a629382db0b29 0x16124d5c53b0a41 0x110c1a049ad8a0a 0x11044ae49af8892)) (q (w 0x25de1e7897692bb 0x16142bf822f0ac9 0x16042ae83408acb 0xaa417749b191da) (w 0x8402349b3854a 0x117a4dac0ab014e 0x24b412749b788d2 0x117444384a4925b))) (q (q (w 0x1a2e35c868a910f 0x15ca35cc3210bbd 0x51a4dcc4f30792 0xf042b949bb810e) (w 0x6a428484e6937b 0x27061dd84a8937f 0x26724e1c6db0bed 0xc5439449c588fa)) (q (w 0x271e234846b0f16 0xaf24cac469132a 0x11a44ce49c9834e 0x265623189949397) (w 0x17dc36986d50db5 0xcca36ac5d90da7 0x40c384466b8cd6 0x273636885da8db7))))))) (q (q (q (q (q (q (w 0x177a4e7c0e70e11 0x20ec25146578cae 0x183c37146d78dae 0x27462fb82e31077) (w 0x1062324c65f0c91 0xb7a4e9c415005e 0xd5c20a49d58606 0x10dc25749d793a6)) (q (w 0x20f641e883893b3 0xae415d802d036d 0x212e42585f693b7 0xaea4eec4f109ad) (w 0x14342e449df817e 0x14340d484e693c3 0x1996332833293c7 0x27962b985ff0bb1))) (q (q (w 0x1394273803106a9 0x139442284ec93cf 0x27a628285c0908b 0x14d24f5c74511ed) (w 0x1baa4f6c1db06fa 0x74428949ef82ca 0x27ce2cb85dc93e3 0xcca4fac3b5096d)) (q (w 0x86c2a546698cd2 0x27e61e9858293ef 0x135c26e81c30a05 0x27ee21b89d68387) (w 0x3a36bc6d70bed 0x23dc0a781170112 0x21d439486eb0232 0x1d163a2815d02ca)))) (q (q (q (w 0x17da341c68d0d05 0x19c1c3483b9076 0xb7a47bc5310a5e 0xb4c4e7483b9076) (w 0x17ac3c549139226 0x11724e7c46308d2 0x12d24cfc5f7133e 0x15fa4fec4b3080e)) (q (w 0x1740a749ff8a0a 0x280e1a183b09403 0x281615d802d0571 0x238a430c1cf10c1) (w 0x5d414940b98172 0x6ce0b881b28527 0x16ba0ddc1710375 0x13442d845af89a2))) (q (q (w 0x13060bb84c08b63 0x80a148c1750521 0x5cc102420382e6 0x8260b98208840b) (w 0x6e2103c173040d 0x13442d641b982e2 0x82e0b9820a8b5b 0x144a2b1c4cf0ac5)) (q (w 0x133428b4513899a 0x159e26785668a2f 0x25622b0c4cf0ac1 0x134449448e389a2) (w 0x24be268892e9253 0x27624acc49b1309 0x5ac0f649d98932 0x13fe26284fe83db))))) (q (q (q (q (w 0x7ba1a5c3270695 0x131428041ef82d6 0x140e26285028a03 0xa222d1c4c90b45) (w 0x5a40ce428982da 0x1536263854c833b 0x7aa2a4c4c70a91 0x5a40cf41eb82d6)) (q (w 0xd261938348833f 0x25e225ec16f0979 0x23c4b54a078936 0x272607189c892d7) (w 0x79a4dbc493136d 0xca44d141e782d6 0x272e24989ca9347 0x231a443c493110d))) (q (q (w 0x180c00048c791ce 0x181630280008c07 0x5e2000c6010001 0x18a40bc46018c4e) (w 0x18a631581788c4f 0x5e2315c62d02f1 0x198c19941798c5e 0xcce33383328c5b)) (q (w 0x17da317c6e30bed 0x1a3431245f78dbe 0x187632f861c8c4b 0x19b232fc6cd0d21) (w 0x1b3430f46638d9a 0x18ce36686328c3f 0x189a31bc6cd0c6d 0x1b3c31646278d9e)))) (q (q (q (w 0x199e362869c8c5b 0x18a2000c6c50001 0x1b1433246298d8a 0x18ae357862a8ccb) (w 0x184a199c6af0665 0x1a1430b46138d0a 0x180e34286028c2f 0x1852334c6850cd1)) (q (w 0x194c32246158ca6 0x181632986048c8b 0x3a0b8c171001d 0x5dc007417f82fe) (w 0x59e0b3800e82ef 0x3a0b9c173001d 0x5f4007417582ea 0x194e3ae800e82fb))) (q (q (w 0x3a336c761001d 0x1c9c00746858ed2 0x1a463b6800e8d1b 0x3a34ec765001d) (w 0x1c0c6400f8dd2 0x2e005818c800f 0x12f2006c00d0319 0x13020c6c4c3065a)) (q (w 0x100c49744bd8996 0x1abe08789d48983 0x228c2ba831d0bb5 0x1b162fb89c30c16) (w 0x1b36005800702e9 0x223a367c3a50b05 0x125c3bc46df86c2 0x13dc27c888e8dc7)))))) (q (q (q (q (q (w 0x1ba6031820689ef 0x15da393c6110ca9 0x42c0a6475d9096 0x161411788f88ec3) (w 0x1a942fb47658afe 0x1da63c287871356 0x117a3b6c3090c0d 0x11cc08785df1112)) (q (w 0x15409b48898606 0xc92497c119029a 0xa9c06746578cae 0x52c09b813b016a) (w 0x2756242899a854f 0x2372504c6550649 0x282e005800d000e 0xaea506c1e1111d))) (q (q (w 0x94432b4a0f84f2 0x14142bf85850a72 0x284629d875c8caf 0x268a509c8a30bb9) (w 0xd0c1d649a387ce 0x285e36985dc942b 0x126c25a48d791ae 0x120423188d69433)) (q (w 0x11fc3c587890b32 0xa4246bc7810682 0x286e17982ef023e 0x101c50c84ab0bf5) (w 0x1762255c7810682 0x228c22d858f0a36 0x235e37188d68a37 0x1774357858d08b9)))) (q (q (q (w 0x1b4432686810b1b 0x43c18186111386 0xeb250fc775143b 0x12d2510c5730ce6) (w 0xe045108a23876a 0x287c2e887850a76 0x13bc39487870ef2 0x17e420a83430b82)) (q (w 0x287c4f489fa943f 0x1e2c20084630ef6 0x235c2fc848108fe 0xd0420384ab081a) (w 0x12c2255c6e30f02 0x285420a46e38936 0x1b6a46bc3e108ae 0x1b8a36dc91305a6))) (q (q (w 0xa40b844ab8956 0x287e2cb858e93f7 0x1aaa510c54f11ed 0x1aae10f85490cd2) (w 0x2372512c089029d 0x289e20c89d30176 0xd04255842f0ef5 0x151444744ab8f02)) (q (w 0x212c2b94a298a8e 0x28ae29d85729097 0x1712516c5530b01 0x28c62ee8a2f8b2e) (w 0x1632519c2ff1061 0x12aa2c6c473021e 0x3144ef4a3592b2 0x28de15485f093bf))))) (q (q (q (q (w 0x33a51cc2a90b5d 0x28ee09f813b016e 0x1c2251ec4ef0afd 0x290621c8a3f85a6) (w 0x1dea4d0c3811341 0x17c2520c7891482 0x28d251cc5eb1472 0xe6c2974a359482)) (q (w 0xf4c4f783249483 0x27be2c0857f04a2 0x290e29082150a99 0x1e045054a458a4e) (w 0x291e0ae88809417 0x271e23189c70be1 0x209c524c01b0695 0xb82525c3c1075e))) (q (q (w 0x5e43ba82f7041e 0x165c2ce89950bde 0x265623187430efe 0x6344ca84570b1d) (w 0x1a4c525838108b2 0x13ec31686690cde 0x15cc2bb84f109fa 0x119423387770efe)) (q (w 0x1afc317860f0782 0x1ac437086790dba 0x12742fd44598c22 0x1b5a526c77b132b) (w 0x72c27f46d78782 0x1b2425d85890b7a 0x1a6c3548a450dba 0x26841f1862d0cca)))) (q (q (q (w 0x13fe4e186a30702 0x1e141c084bb0a41 0x1b6a522c5390a9e 0x1e244e78a390822) (w 0x12ec5244a4f88c6 0xe0429083af075a 0x11643c3854f0f0a 0x1a8c33c8a4f0a72)) (q (w 0x19bc3c489c30dc2 0x1dfc23384a10c5a 0x108c213877b0eee 0x181433844598f12) (w 0xf9c02786718036 0x117c41383af1496 0x1a041c089a10a4a 0x1b8433c89c30d46))) (q (q (w 0x12433845258782 0x209c1d78a4b07ce 0x1261e0845b08be 0x19c624e80e10831) (w 0x6342c78a5187c2 0x1241bf86690d26 0x15cc2da84f10a4a 0x109c3a187770efe)) (q (w 0x1afc21587090846 0x19e44e186810dba 0xf0430886b10dc2 0x122424583408a4b) (w 0x268252ac5f114a7 0xaac2f64a5194a2 0x282c19282f70db6 0x1bac128827104de)))))))) (q (q (q (q (q (q (q (w 0x129c1da83c30b06 0x209c26a857294af 0x19e435885211496 0x270c37086110d46) (w 0x296630386ac89ab 0x165c39483170bd9 0x13bc50585bd02ba 0x160c2bf827104de)) (q (w 0x128c1da83c30dd6 0x1b744ce887f0d92 0x262252dc78b0dc2 0x297651c8989880e) (w 0x19824d4c9a908c1 0x7a44d483e307ce 0xd142b985270a7a 0x21143c184f10976))) (q (q (w 0x209c1d783430036 0x1dfc3c087870782 0xe043c487430eee 0xeb43378a4894bf) (w 0x109c250862d075e 0x235c25d89a894c3 0x119c1c084a114c2 0x244c20c48d788ca)) (q (w 0x1b6e20286da9227 0x42c36d892707d9 0xe0448983e108c2 0x1e243bd89c30d02) (w 0x1b6e2fc85cd0f0a 0x1e042ac8835147d 0xeec1db84fe9227 0x10cc51f44ff8946)))) (q (q (q (w 0x13bc1d1857e924f 0x24a415585bd027e 0x298e21085f50b2e 0x12a428483b50a29) (w 0xc5c505874513de 0x115453182f70632 0x11ac39489270682 0x108448984ff08c6)) (q (w 0x297c2b4877b0db6 0x1a8c33c887f0c16 0x197435f86c90d02 0x1b744e186e10bee) (w 0x1e1425e87750c5e 0x29342fc85cd0b9e 0x1ddc3bf87810f16 0x1b6e3bc87890efa))) (q (q (w 0x244e27e81c50af1 0x19a4489829b02f1 0x17642ee85470a8a 0x228c30584270846) (w 0x16644e185f70dae 0x5e22a2c4690782 0x13ec12f8669059a 0xf042b9857709fa)) (q (w 0x119423385f70c16 0x151424f86da9227 0x1dfc3bb87430f12 0x14962108524924f) (w 0x163c4f7c3e10829 0x16d43c1818d069a 0x208c10d857909e2 0x199433486a90d26))))) (q (q (q (q (w 0x10841ac87770efe 0x27be1a189ee8b6b 0x16d41bf882708b6 0x127421184210782) (w 0x19e452887890ef6 0x151436e86bf0d06 0x249c3bf87770e86 0x10ac38484210dc2)) (q (w 0x182c36b877b0a4a 0x116222dc7890bee 0x15143c587850b9a 0x1e243bf87770e86) (w 0x26a222cc42108b6 0x12c0f5860507ce 0x14fc1a384bb0a4e 0x135441383af14c2))) (q (q (w 0x19e43a184590702 0x1a8c36e86bf0d06 0x18b4337866b1386 0x1dfc23386650c72) (w 0x1b8449383590eee 0x116c23287890782 0x28e429c891288b3 0x116c2318927066e)) (q (w 0x15143c587850b9a 0x1dfc3bb87430f12 0x16740df81788a4b 0x12ec41c84d90af2) (w 0x1354525853f09e2 0x1b7436486970782 0x14941c085f70c16 0x18b4334866f08b2)))) (q (q (q (w 0xd6422d846708ca 0x1dfc3708679124e 0x6fe3c487430eee 0x107420a80bf07d9) (w 0x1dec24e8744817f 0x11663c4842b0e12 0x116e2e6854f14ad 0x17642ee821f0a91)) (q (w 0x1aa422d878b0b32 0x116425383b70cca 0x19743c387770efe 0x10844e188a30c5e) (w 0x1e2421184270ef6 0x1aa42a444598f0a 0x135628384e488b7 0x294422c4525869a))) (q (q (w 0x10843bd842b0e12 0x1e24370887f037e 0x17342a78a5a88b3 0x13bc49d45458f16) (w 0x15142cc85bd0bb2 0x270c45186dd0d92 0x1b8443f84a3076a 0x72c2a181788a8b)) (q (w 0x16f42ec85dd0536 0x13fc1f185990cd2 0xedc2a287851342 0x228c22c84a30776) (w 0x1b744e1887f0d92 0x1d0c3bb877f0dc2 0x11660df87870f12 0x17ea27fc4b90b21)))))) (q (q (q (q (q (w 0xe0453045458ba2 0x1dfc2a78a450f0a 0x1e2c23284670eee 0x293c3c5454988d2) (w 0x16d63bd842108d2 0x173c3c288d70ee9 0x15242da85f90b9a 0x19e434186bf0d46)) (q (w 0x1dfc37086dd1386 0x11a43c587890eee 0x10840df878708b2 0x149436d45498ef6) (w 0x153c52284bd0f06 0x1d12292c78b093e 0x1b6c19b8a390bf2 0x2fa2dac78b093e))) (q (q (w 0x28e42fc857f06da 0xed436d8337087a 0x1e2c24f85b50952 0x1b8443f8525147e) (w 0x270c351877b0f12 0x1e1c22c846908c6 0x15fa0dfc549037e 0x160222cc36d06d2)) (q (w 0xeb2292c58306e6 0x10722a4c3af1492 0xb440bc45b581ce 0x15e41cb89f68db7) (w 0x14823a2c4f10ae6 0x1aa246bc397071a 0x181c35046678cce 0x13b41b684e69227)))) (q (q (q (w 0xbd41898206924f 0x27de51e84d69277 0x15fa51ec2fd148d 0xa841484a3f876a) (w 0xbd4523c2f3148b 0xdc41bb88669493 0x47608e82f29497 0x28d43be4a4f8402)) (q (w 0x25dc2594a35837e 0x295e2dc85dc94a3 0x1264528842f0961 0xcdc1b480be94b7) (w 0xcdc1a680be94bf 0x298e52f84b494c3 0x9e4532c3e10b25 0x29a60c6858e94cf))) (q (q (w 0x126451a843514c5 0x6fe0df877d0ef6 0x219c47b8507097d 0x34251ac5cd0a9e) (w 0x3460838109016a 0x170a535c6070d85 0x1a2445185dd0b2e 0x195e32b83b5094e)) (q (w 0x1a26314863903d9 0x129a32bc5050cad 0x29b61e0883f907e 0x1c2404381610dd5) (w 0x52c43a814d13d6 0x3ac3bd48758ef6 0x534013808711ba 0x1fc0a648dd8296))))) (q (q (q (q (w 0x139401881b293d7 0x6c415e4a6f89ce 0x10ec20e4a7181de 0x10842e2434d869a) (w 0x280a53ac99d14e7 0x280e0a8841d00fe 0xd0253bc50f0681 0x279a53cc43b0862)) (q (w 0xd0253dc4e506d6 0x172253ec44d088a 0xe7c4164a7f8a0a 0x143c2e4482d880e) (w 0x2a0e2a8857e9503 0x170a542c2ff0649 0xfcc3354a878b4e 0x155c18985f09513))) (q (q (w 0x169c18785ee9517 0xbcc0608290951b 0x180431b81ea951f 0x1b7435f858e9523) (w 0x171254ac4bb1527 0xa2c17845a98b52 0xaa42d84a97861a 0x2a6e24e877a9533)) (q (w 0x46422e83e1144d 0x1ca425388750216 0x1b8450e86870d06 0x21d63bd84690c22) (w 0x6fc53f87870782 0x1dd42fc877d0f16 0x237250eca4d0ba2 0x275c1f0845d0216)))) (q (q (q (w 0xf0c3c386eb1502 0x1a0c0df88750782 0x1e2c234877b0dc2 0x17e42e88775143a) (w 0x17c2375c77d149a 0x21d62e685570632 0x1bac46ec5cd0bf5 0x1722375c77b093a)) (q (w 0xcec2554a1d8a22 0x26142554a27866e 0x144c0c185b08957 0x2a762d385c4949b) (w 0x12aa54fc97710cd 0x1bac3bd849914c6 0x14ec2c489e48957 0xe043c387690782))) (q (q (w 0x1bae3c284691342 0xd1402785410cc1 0x135c2938521068e 0x1bac28287830976) (w 0x1a0c34b86a3136e 0x1b744e183e307ce 0x1ddc3bf89a10dc2 0x1e141c081bf0e86)) (q (w 0x6fa375c4ef08d2 0x1e2c37589e58b92 0x271a531c4ab0efa 0xc6450549c78b9e) (w 0x169405f4aa1862e 0x2a842f885f50bf2 0x118c23587290ef6 0xd740244aa38686))))))) (q (q (q (q (q (q (w 0x15cc29c8aa30dae 0x14343c383c1104e 0x1d0c3bb84d30a0a 0x298c3be8381037e) (w 0x19e430886b109de 0x12ac3c286e10d06 0x7a41f386048093 0x271c33587751352)) (q (w 0x1ddc3bf846708ca 0x148429c85270e86 0xf8424e84148c0b 0xd143bd86051342) (w 0x12ec26b8343068e 0x1afc35180490f06 0x1b744e186830d2e 0x12ac3c283810dc2))) (q (q (w 0x1262778a630efa 0x15fc27283b51429 0x12602489e48e87 0x27d23a1c7430f0d) (w 0x16242ec477588c6 0x1b442b987751342 0xe0430887690d62 0x1e143c3853b0092)) (q (w 0x172427785050956 0x2fa3bac78b037e 0x26a61a1877b0932 0x25dc290853913ee) (w 0x270c3b486970d46 0x1dd43c184bb0dba 0x1e141c087810f16 0x1da60248a270956)))) (q (q (q (w 0x1e043b488910dc5 0x17240df850b0092 0x199c2a64775837e 0xe4c2b582150386) (w 0x135c290852706c6 0x19e434b86a3075a 0x26a437086dd1386 0x17543ba87830976)) (q (w 0xe040248a270ed2 0x16cc3bf84ab0f0a 0xf8c4d14049837e 0x1c240b189ca8387) (w 0x10840df877b087e 0x23743c544ab8092 0x2a842fa46678956 0x118c23585390e52))) (q (q (w 0x1ac41e086d70ae6 0x141428686110f0e 0x12421084ef0b7e 0x1ca60df84ab0f16) (w 0xed41e088670f0d 0x209c2af87428ed3 0x13944f183431416 0x6fc3c08a79150e)) (q (w 0x1ca4255878b0092 0x52a3a1c6e10cf2 0xed42c247758216 0x73441383ad0f0e) (w 0x13942738a6f0686 0x1b8433c877b0e86 0x199e3948667097a 0x199c1c088dd0f09))))) (q (q (q (q (w 0x199e54d84ab0f16 0x1df2394c10b028d 0x12ac3be46678cce 0x1d0e0b184a48957) (w 0x10fc2aa8709139e 0x1df4210878114f2 0x17342df86110d0e 0x6fc02484ab0f16)) (q (w 0xd1430287428eff 0x12ec3c584d7068e 0x1dfc3c286eb0702 0x1844343877d09de) (w 0x1b7435f86970d06 0x10fc38489c30d46 0x199c3c186e10ef6 0x1bae02481bf0842))) (q (q (w 0x1e2c3b481630951 0x1844343877d0956 0x10843bd843f0e12 0x1bae3758049037e) (w 0x184434387430ef9 0x10843bd843f0e12 0x18123a1c1bf0092 0x12ec1c08347068a)) (q (w 0xeec00c86048ed3 0x1da41d683b309ba 0x12ec255878b0e86 0x1a8c37587850702) (w 0x19e434186970d7e 0x1e0c37086dd1386 0x2a0a255c77d0cce 0x10dc3bd460592ee)))) (q (q (q (w 0x1260df80490956 0x195a0dfc26f0b0d 0xf0451544ab85fe 0x1bae03b80a08ccf) (w 0x16323a1c55b0bd9 0x15441a0458d8606 0x1df607588f48ed3 0x1dfe2888505036d)) (q (w 0x163c2ca82990b45 0x160a3c0c18d0533 0x165c2e3478384de 0xd042aa8a388f0b) (w 0x173448f47878b9a 0x19be316866e8f17 0x181a47ac3370919 0x13624d1c25f04c2))) (q (q (w 0x254227cc4f9032a 0x26241a049518736 0x113a4d4c54f1496 0x1de2227c3350676) (w 0x1a2c25440498092 0xd8c26b468b8ae6 0xcec2ac8a38938f 0x27961668606939f)) (q (w 0xb824fac0e90295 0x2244259460d8c1a 0x22443c349f7888e 0x282e13c82b88f0f) (w 0xa2614486450cd5 0x1702322c40d0681 0x12d250ac5eb105a 0x224425849f793ee)))))) (q (q (q (q (q (w 0x28ae30782e0944f 0x28e61a083a50afd 0x17ac531c5bf0afd 0x10242d84a838ab2) (w 0xaf407482929537 0x37c0a74aa18572 0x2a96087845c9547 0x7ba553c4ef0af1)) (q (w 0x18c2554c6010c6e 0x71410c839507f6 0x1d22318c12b0252 0xb4c3d04aab822e) (w 0x2abe070870a955b 0x5ca558c1fd05e9 0x10ac5574ab380c6 0x1e8a557c7a10f26))) (q (q (w 0x13f45144ab58616 0x46455544fd89f6 0x2aae10082f49453 0x177255bc5990f41) (w 0x180255cc305053e 0xd0255dc25304aa 0x28f255ec4850902 0xf4c4654abf88d6)) (q (w 0x94c12a81789197 0x184417e8a089583 0x3400587489413 0x2ad43954ac38f32) (w 0x1bb255ac4850906 0xb443034ac58786 0x2b0e0038ac2958f 0x92a045c08b0499)))) (q (q (q (w 0x7f41794ac984da 0x24b40dc824e9597 0x2b3e2e785f0959b 0x2b46220860512b9) (w 0x17ea569c26d0499 0x53256ac5830a56 0x1d2256bc49b0236 0xe1a56cc121023e)) (q (w 0x2b6e29b8531073a 0x4fa561c7991585 0x26d256ec13b016e 0x2b7e05581d706f6) (w 0x922570c1d10371 0x3041774ae3834a 0x8ac2c14ae585e6 0x2ba61d2851495cf))) (q (q (w 0x1dcc3c8808d1589 0x2bae1e08790958b 0xb14452843f0e29 0x172452685c495db) (w 0x2bbe1528290949b 0x2bc605e802702e9 0x2bce0c0826711c9 0x214a57ac6430479)) (q (w 0x1fe2429c94d03ca 0xe641ee4af79356 0x2bee15a82f495f3 0x5d257ec0f10eb5) (w 0x6b415e4aff817a 0x5cc0b8824e9603 0x13b40e881b29607 0x79411d4b0589ca))))) (q (q (q (q (w 0xbf40ac8324960f 0x2c2e06481029613 0x1c1a576caed0f29 0xaea586c71301d6) (w 0xaf40db81830526 0x66c0c988fe961f 0x25960ed89648337 0xd22588c4bf0a65)) (q (w 0x8ea1a4c3270cde 0x130c47f466f8c86 0xdb420e48ff865a 0x20411f4b1386ee) (w 0x10640158948962b 0xa415e4949883e 0xac2764b17961e 0x95c5424b198052))) (q (q (w 0x3bc07488789637 0x24ee49d82f0963b 0x2c7e001800901ed 0x282a490c1db1241) (w 0x282e11d82dd031e 0x2bfa590c6430c1e 0x2c8e15e82b901de 0x139a592c1990fe1)) (q (w 0x157c2f84b278a0a 0x2cae25e8a6e9653 0x2a3b4c8ed0ed1 0x4640a64b2d846a) (w 0x2cc625d8590965f 0x14da599c50f0afd 0x15e21cec531073a 0xf043454b35878a)))) (q (q (q (w 0x2c9659287948d17 0x52a59bc30b0e65 0x154c2984b398236 0x2cf61e083ae9677) (w 0x18ba59fc2590ae9 0x2d0617f8935926a 0x18ee0f586030c75 0x1ebc00580070e99)) (q (w 0x374048814e9687 0x2d1e2c1879e968b 0x2d260fd808f0495 0x92c124805d13f5) (w 0x2d0e0068b4293f7 0x5ca5a5c29105d9 0x4841794b4d83f6 0xbcc57289fa969f))) (q (q (w 0x16ba5a8c1f115cb 0x2d4e2f885ed081a 0x16042c283a111f1 0x35c08f815096ab) (w 0x2d66210810096af 0xd525adc0df0295 0xc4c50d4b5d924e 0x24f649e85ae96bf)) (q (w 0xbca579c55b15e5 0xfb2495c1f11256 0x2d8620e8357066e 0x1f622d6c93d0b59) (w 0x1d0249ec3c3079a 0x93a5b1c46908d6 0x47c3ad4b658356 0x24a5b3c7ab0242))))))))) (q (q (q (q (q (q (q (q (w 0x2d825b4c949035a 0x10ac3814b6192fe 0x25dc2c24b6b8e7e 0x2dbe0d582bc96db) (w 0x1cb25b8c4bd09cd 0x16025b9c7ab08d6 0xe041d64b758a9e 0x2de61c083ae96ef)) (q (w 0x121425983a3027d 0x127408f893896f7 0x234047800e9273 0x3cc45d4b7d8122) (w 0x2e060d582be96ff 0x52a5c1c5d115b5 0x22445d4b858242 0xbca5c3c0f3010e))) (q (q (w 0x2e26090814d00be 0x2e2e2588985091d 0xbc25c6c5d1040d 0x2d2a578c14d15e2) (w 0x1e6a05ec2ed017a 0x2e245784b8f8976 0x41c48180fe95e3 0x51a01ec0dd007a)) (q (w 0x2e0a481c11f01ae 0xcdc2474b8383fa 0x2d8c35a4b89866a 0x118c21084b08d6b) (w 0x2c640d7824c9723 0x2e560d1808a9727 0xd025cbc5d116e1 0x9325ccc3d107ae)))) (q (q (q (w 0x2bfc5cdc027005a 0x2e7e15e82b9173b 0x294c1cf88910919 0xddc4f84ba1881a) (w 0x17225d1c5c30b8a 0x16c4204833713e2 0xe4436f4ba59746 0x15cc10b81c50536)) (q (w 0x85e2ba85db0bb2 0x4e1b38013006d 0x84c009861302f1 0xf72009c0990136) (w 0x18c17842138676 0x17e415282a91366 0x184e1e084a68ae7 0x9645d3c4f10ae9))) (q (q (w 0xd9c00a80369753 0xf0c04d84a90762 0x153c51b891e802b 0x17b45d085f0806f) (w 0x247e282858086cf 0xe043708679075d 0x1fc1254a37892e 0x169c18785ec9743)) (q (w 0xed441f4bab8b9e 0x2ebe4bb84ae975b 0x117a5d8c54f0bd9 0xf641a04bb38702) (w 0x2fc0028356976b 0x14ec4254bb787da 0x2ee60f285229097 0x17c25ddc50d09cd))))) (q (q (q (q (w 0xc642fa4bbd88c6 0x210c2fb4bbf94a6 0x5c459148438976 0x1f7c21587129783) (w 0x258e07489629787 0x261425883730c89 0x2a82322c49b096a 0xf7a4c2c1830342)) (q (w 0x12bc5e2c3370676 0x2f0e5e187ea978f 0xae25e4c3811031 0xdec0524bcb854a) (w 0x10541b689d6979b 0x2f4602f8248979f 0x17d25e9c40307d9 0x158e19d847f0ac6))) (q (q (w 0x932431c1ff10c5 0x26bc4424bd197a2 0x10243b44bd5866a 0x1da62e48b550b86) (w 0x22ea5ebc0eb1605 0x14445aa4bd9823e 0x10541b685c897b7 0x23a607488e8882b)) (q (w 0x2f7621085c91785 0xbc417981fb15fd 0x270c18f8a1297bf 0x15da509c4691396) (w 0x1ac4499c4631266 0x2f861e086110dae 0x14d2575caeb0f3d 0x4225f1c23d03b6)))) (q (q (q (w 0x5744414be58196 0x3743a4488385fa 0x30c4b44be781ae 0x27c626689f092d3) (w 0x2c72546c5cf1519 0x127442f4b1d81e6 0x2f9e06f8be690bf 0x293a439c49d10e5)) (q (w 0x17345454a4f8ba2 0x1b3600686cc9517 0x2bca5f4c0dd1449 0x173401b4af38312) (w 0x2e0607a8b80806f 0x1a2a52fc37114bd 0x5bc47f468b892a 0x2fae2fc898091ff))) (q (q (w 0x26a220ac43b0829 0x5ac31d49a98b9a 0x191626686448c77 0x2efa5d1c8e71745) (w 0x60c01e4bbf8312 0x2f6e0c08bda807b 0x13f24d8c1891361 0x5a40cd44fd898a)) (q (w 0x13de26284f68337 0x280a5b4c02916d1 0x125400a4a03893a 0x2f8624a8be0802b) (w 0x184a59ec4951679 0x124c55f4613892a 0xf6002803c957f 0x268236bc4950dad)))))) (q (q (q (q (q (w 0xcd451a49a1892e 0x1ebe3d78b42946b 0x223a58fcb1f0245 0x12ec26c4b43843e) (w 0x54400188f297db 0x67600f819c91e7 0x2fbe3ee83c30e01 0x2fc637383c30e5d)) (q (w 0xe1a4ccc0e91331 0x140db4bf38732 0x133c2c04bf58526 0x6844724bf7899a) (w 0x45c4fa4bf9835a 0x2ff603189fa97f7 0x145a5ffc52d0979 0x3228bc4e7124e))) (q (q (w 0x23c59749279332 0x300604688649333 0xcec20083df095d 0x6a45504c03866e) (w 0x14bc0338202980b 0x1402604c531180f 0x7345504c0b9226 0x303e2e985fa981b)) (q (w 0x304659181ab02e1 0x3042609c08d029d 0xaa42e14c15924e 0x1bdc1e287ce982f) (w 0x306e065813e9833 0x30762e182a50575 0x159a60fc30311e1 0x2c0a2b3c531073a)))) (q (q (q (w 0x343484c21801a 0x308e40380070016 0x13b2612c0ef0579 0x3a44b74b5d96ba) (w 0x30a6079814e984f 0x149a615c5990fd9 0x17e40a64c2d8702 0x30c60698146985f)) (q (w 0x1062619c49d1295 0x7d41244c358806 0x30e61bd8046986f 0xbc261dc1a1056d) (w 0x2405d82ed171a 0x30f607382ba971b 0x17c25a9c5cf16a5 0x16b43a14c3f8ab6))) (q (q (w 0x8a41774c418ab6 0x3116242895a9887 0x202e40385991015 0x3434885991115) (w 0x202e40580070016 0x1c005800d02ed 0x76c17744cb8996 0xa2c3664c478a46)) (q (w 0x312e00681709893 0x2072626c4030b61 0x8445484c4f8b32 0x117a029c16b00a6) (w 0x10345264c5186fa 0x251c2ff894c949b 0x251e62482ba8bff 0x19aa629c02d034e))))) (q (q (q (q (w 0x22fc25e4c559346 0x31662e785ec98af 0x130626089690bdd 0x316e2d284070b89) (w 0x317601480270579 0x317e1b983710b91 0x2f42630c28b0b61 0x75428b4c638456)) (q (w 0x319e07682ba98cb 0x3122634c1ad0571 0x31ae15d82bd0352 0x1722636c6d311e1) (w 0x3cc5804c6f9536 0x29c40d68b5c98e3 0xbc263ac4bd18e7 0xeca63bc5cf061e))) (q (q (w 0x12d263cc6e10cf2 0x3c45864c7b886e 0x2c0068706961b 0x31f638c80070e32) (w 0x3400580070d39 0x68415e48019002 0x34003817298ff 0x2c00387529903)) (q (w 0x1e42641c7d3001a 0x1602642c7d50332 0xae2643c5c30bce 0x173448d428d851a) (w 0x32262828a6e9237 0x1f3a645ca7d0b95 0x7943ce4c8d8702 0x11ac3ad4c8f8f1a)))) (q (q (q (w 0x55c3724c918d1a 0x2de43c84c9382b6 0x19bc3174b798f3a 0x1e840cc88108cdf) (w 0x325e12c8324992b 0x326605782810565 0x61c2b98b8d02e1 0xae415d802d0552)) (q (w 0xa0c5a04573854a 0x171432285c8971b 0x29ca64dc44b0c8b 0x27c0224a738b2e) (w 0x13342e0409f86ea 0x1545964c9d89a2 0x2f445914b2d80be 0x2b260468ac8993f))) (q (q (w 0x932306c60d08bd 0x126c0a641a38346 0x328e06e81469943 0x19a2652cb1d0295) (w 0x16642ed4ca788ea 0x1db6182876c9953 0x21e2655c5991079 0x32be5a28cad8232)) (q (w 0x2d0a656ccad0299 0x32c62bc8575078e 0x46c578caf10295 0x99413488a89967) (w 0x11e423a866a996b 0x270621389c0996f 0xaf2653c479194d 0x319265cc1b101c6))))))) (q (q (q (q (q (q (w 0x67a632c869035a 0x67e11d823d0032 0x32c4211859b0b79 0xbec17c8ac69963) (w 0x22d2563c259064a 0x18cc0cf4cbb822e 0xff441c4cbd8c02 0x108c319899d033e)) (q (w 0x18bc33586010c86 0xc940f28ac705f6 0x5320cfc2d1059a 0x67426c4633811a) (w 0x152a0cec4f113ba 0xa34550454b872e 0x32fe3528522851b 0x2672660cb1916b9))) (q (q (w 0x32dc30886d114ae 0x1a1c16689c10c0e 0x4644bc4a578c22 0x33160478c109987) (w 0x170a663c09110f1 0x6945dd4cc98a0a 0x116e314845a9777 0x332e48f822916a9)) (q (w 0x22a2515ca2b0c5d 0x2e62666c26b04ce 0x12d4667c4b10902 0x26be4ea89af19a3) (w 0x1cc2669c2631669 0x57c0ac87131976 0x24404786f510f2 0x18c43c4cd5811a)))) (q (q (q (w 0x33665a2871299af 0x336e06b8117028d 0xbfc32b8a6d0fd1 0x224c308465788d2) (w 0x76c128824a99bb 0x1bd266fcb411466 0x11a441f8ce18786 0x337c3e687df011a)) (q (w 0xa0c2fd84910936 0x6e266fc7a90f26 0x93c12580dd039a 0x1c4c37a808d028e) (w 0x42c0ed816302ca 0x126c41d8b410fbe 0xa0c17f85fb0922 0x337e66f87a90f26))) (q (q (w 0x93c069818f0565 0x59437a808d028e 0x11a463687eb0cae 0x1f7c324810b03b6) (w 0x18bc41d8b410f9a 0x337c2fd84910936 0x1ea417f87930506 0x29ce53985dc8caf)) (q (w 0x326c3ef84691396 0x1e4c45082c50e26 0x92c5cd8cd699bf 0x147422f4b9b8176) (w 0x32bc3984cd78bbe 0x2ec0af81590e26 0x32be66a814f029a 0x23ec4e188a319bd))))) (q (q (q (q (w 0x228416287131936 0x21e266fc79305fe 0x93c03182c519b2 0x42c05d8647031e) (w 0x33540a7814d01a6 0x195c2fc828319be 0x191e3d4879305fe 0x125c32bc98b1075)) (q (w 0x126c3ef4cd98f9a 0xc5c18c88a899bf 0x33962848b7499c7 0x156c2f8852514a5) (w 0x129c29c8bbc99cf 0x196c305887f0aee 0x155c4544bbd8cb2 0x2b860148ae099d3))) (q (q (w 0x168a552c46b1549 0x169c4544ceb87ea 0x144453e85c899db 0x156c4544cef8ab2) (w 0x1ea2678c7e319de 0x2992679c7930506 0x143c5b64a658b2e 0x16945cc84b696db)) (q (w 0x9444184cf58896 0x21ea67cc89319ef 0x21ee0a5814d01ae 0xe04159801d0765) (w 0x9243e6807f031e 0x18dc2fe81ed0496 0xb040ed820f0c02 0x44c08882dd0586)))) (q (q (q (w 0x20ec324860f0cf2 0x33e431788310dc2 0x1d543f087bd1126 0x33cc11b87930f52) (w 0x294422084b083db 0x59466f8cae99e7 0x4e4085883a995f 0x1c4a66fc0cb1126)) (q (w 0xa0c66f8cf9858a 0x9941348ce31152 0x32b266fccaf0dea 0x24d2656ccdb168a) (w 0xa0c449824b03b6 0x32bc37a808d19be 0x1fb43c987a903da 0x45c43c41ed8c8e))) (q (q (w 0x2d14656887b011e 0xf0418e8576995b 0x169c3058cf10fd2 0x1f7c29c88a10bee) (w 0x17e424d85ef0be2 0x1fb444987cd195a 0x7b60f682f70c8e 0x2e6e0a78b9b0299)) (q (w 0x52c0a78117198d 0x45c05a8138998f 0x2440478879198e 0x7b467c40b59736) (w 0x102c09f41ed8f26 0x12cc2218b98998f 0xa0c32b4cdf8962 0x42c449883a8caf)))))) (q (q (q (q (q (w 0xa0c67c8b4510f6 0x7b439882fd0f26 0xa0c41d487b8f52 0x1cc417e879319e3) (w 0x1ea40f6898b0922 0x21b458f41ed90f6 0x304c1eb814d0176 0x191c3f687e31122)) (q (w 0x33e243dc08d03da 0x1f3258fc793195a 0x9b467dc6f50786 0x7b423188fb1106) (w 0x1ea458f87310fbe 0xf043e64cfd84a2 0x33f4680c7e919ff 0x118c47d87df1106))) (q (q (w 0x1ea458f873103da 0x192c4604cfd84a2 0x2c24682c6551a07 0x33f443d898b0dea) (w 0x1cc417e879304a2 0x195a584c7a9163e 0x1e4c39888fb05fa 0xc9232bc7a9163e)) (q (w 0x2db43f482631a0a 0x1cc40ac82fd0fc6 0x11fc43d898b0dea 0x2c2445086571122) (w 0x1e4c3d487e3163e 0x195e0f686470fda 0x21ee44884471109 0x9ac584ca871151)))) (q (q (q (w 0x1d7258fc50f04ce 0x169c2f6875d8a72 0x9941348ce31152 0x20fa5b6c7e904a2) (w 0xf045b686f5195e 0x1f8c5298b1f0fd2 0x9b437a4b1f88c6 0x29b41e187e916db)) (q (w 0x2c7c398815d1106 0x1702441c46304a2 0x143c47685250bca 0x10462f80a8963f) (w 0x58c37a8713011a 0x2c7c3f48a6d195e 0x29b623187e314a6 0xfec1ca82190dbd))) (q (q (w 0x129c25282c30582 0x1a1c19281290256 0x57468186550c46 0x29b4398898b05fa) (w 0x1f343ef88a11106 0x195c24885f90936 0x1f843de81ed08c6 0x1fb43c987a90eaa)) (q (w 0x11ac41f41ed8c8e 0xe5620489b08433 0x247c66487690b92 0x1f943f187e91192) (w 0x191e12c8a3287f7 0x195e3f381e51719 0xec436fc3bb0a05 0x8e406a801d09b6))))) (q (q (q (q (w 0x23045a082b31932 0x181c30f86a10506 0x94c16082c51576 0x1d543f08a3304aa) (w 0x19e40cc85b305fe 0x18bc30786490dc2 0x20ea06ac6dd0d2e 0x18042fe82810222)) (q (w 0xb040f181dd010a 0x1ef411d823f0586 0x66417f87550fc2 0x187e191862f0c86) (w 0x187c519825901a9 0x140a06ac7e50f9a 0x187e26c84dd06be 0x19241408c991075))) (q (q (w 0x9641fd42818c5e 0x1fb451983fb84a2 0x15441e989fe9107 0x1fa446485c914fa) (w 0x128a536c4d30fc6 0x13bc2e4842108d2 0x21fc53683c10af2 0xfec30886b10dc2)) (q (w 0x1bd40b187130f9a 0x354269888302ca 0x22843f686570fda 0x1e4c3d488fb0fbe) (w 0xd0206ac1ed0ef6 0xfee2c188ed074a 0x27f45288657896a 0x1c4a441c6f507b6)))) (q (q (q (w 0x161a55dc2c51936 0x112c1d283a715be 0xf6c25a84b312ba 0x96412b87e90dea) (w 0x2b7e24d87e304a2 0x1e4c06a8abb1141 0x2aee21384a281ab 0x177258fc46918d9)) (q (w 0x79449a4b8d88d2 0xacc03f8c30926b 0x12144ae4c31847e 0x1ea264cc4b3096a) (w 0x2dd43f44cfd9316 0x136c128825909de 0x180c00b801d047e 0x1f9c0f181dd02f2))) (q (q (w 0xa0c49a82dd0566 0x192434b82c30582 0x1b74140864d0c86 0x1f843de89c30c5e) (w 0x1e4c0cc88fb0eaa 0x3540f6877b0f52 0x164467585948503 0x197c361818d19d7)) (q (w 0xb04681c6010c0e 0xb740ee8d058586 0x24d44e1864d0d7a 0x1ea43aa87e10506) (w 0x17540f6877b0f26 0x22842d988fb01aa 0xff444342818502 0x2c42c985a307f2)))))))) (q (q (q (q (q (q (q (w 0x78c16c80170c06 0x181c11d823f0d86 0xb0c18f831d02f2 0x190c32482830566) (w 0x6644e1862f0d7a 0x17543aa87e10f7a 0xbe417d87df11f6 0x2c1c68240178b66)) (q (w 0x2c614182fb063a 0x44608981110c05 0x33ac0c681e513a2 0x1804303865f0d86) (w 0x2c40cb819102f2 0x270c31786bd0c86 0x1f843de80170506 0xbec47d85d50eaa))) (q (q (w 0xa0445085b305f2 0x7b43bd87930f52 0x269449b401781aa 0x6342ce85908163) (w 0x160a089c69302f2 0x1bd41ed81918a9e 0x94412c82570fd2 0x7b61ed84b283c7)) (q (w 0x2472140c40707f5 0x153c48d85ed0972 0x76c0f287e70b9a 0xfe632686bd05c6) (w 0x2b742fa85a7019d 0x11045bd83a30742 0x3264258895d0896 0xbdc17e8731090e)))) (q (q (q (w 0x33621fdc49b0fc6 0x1c4c22584b1090e 0x126c14183fb058a 0x5c06a87930f52) (w 0x22443c40179142 0x2c7a06ac1471376 0x1fb43ef82ff11f6 0x22a22d1c7eb0f52)) (q (w 0x19f421646938a22 0x8bc29a442d8c5a 0x157453b462d8446 0x2ed233ec5830b0a) (w 0x19f633e888787a6 0x22a248ec1e505b9 0x1bd453bc27104de 0x2c1e128863d0102))) (q (q (w 0x29d258fc1191821 0x2be458849f393e6 0x2b2448f85830a4a 0x2e7257cc1f50aa6) (w 0x6b458082b917a2 0x1b4423489f2973b 0xbfc3ef88fb0c22 0x2ed62d187a90fda)) (q (w 0x23466d8b1f028d 0x17e42984b1f81be 0x76c2ef88770a72 0x20ec5a086d10216) (w 0x23ec53684bf0c22 0x1f7c23487a905fe 0x37c15d8279055e 0x24d43f34a6d802e))))) (q (q (q (q (w 0x1ea417f88fb14da 0x5c06f82bb04f2 0x2e8c1528ba494db 0xb7c03f872899b3) (w 0x1ca641b864b047e 0x1a1c3688a730945 0xbfc12c83c10e52 0x63c58f877b14da)) (q (w 0x1f3415d82bd04f2 0x1c4c37a80df08d2 0x5740b181650e62 0x1ea43f685a3176a) (w 0x168e3ef88fb002e 0x1ca65fc8863173d 0x99c0fa8bf90491 0x29ce169871294db))) (q (q (w 0x12fc48d4bb58fd6 0x30444b581ff035a 0x1ca4536826b124e 0x1ca63f185cd0a9e) (w 0x12ec26c85b70b21 0x2c0413c818f0fca 0x1a5c06f82bb057a 0x270c36e8bb50d7a)) (q (w 0x5c47d87290fce 0x1ca63f485a30fd6 0x294c2108a3d0e61 0xdc28785c508c6) (w 0x9446668a870b4e 0x17d2493c7a90fc6 0x2674418846305ee 0x169c2be85c50842)))) (q (q (q (w 0x1fa41288ccd150e 0x2be42888c14947b 0x153c493858110c6 0x1f7c47d87e30b9a) (w 0xe544544863802e 0x13bc54385c90b86 0x12ec36e869709b2 0x327c3f2818f0342)) (q (w 0x218c3f38a3d173a 0x23ec00b87e90e52 0x1d121cac5a30fbe 0x210423286b1084e) (w 0x1ef43f2883f0c22 0x2172394c7eb0fc2 0x36443c48638c22 0xf1c168885081b3))) (q (q (w 0x217417d82f9174e 0x249e30888310d62 0x14643e683c10e51 0x184467f885c8e53) (w 0x2e7412887df11f6 0x1dec3ef88fb0e52 0x1ca62ea87eb002e 0x20c442e83c91961)) (q (w 0x18d425d819c947b 0x1d543f0825f0c4e 0xb341688017055e 0x28f447d86dd0d2e) (w 0xb4416686b10d8e 0x1ef43f284f10c22 0x1f7c47d87550fc2 0x12f4632419d8fd6)))))) (q (q (q (q (q (w 0x67400b8569173a 0xe542d187290fce 0x24cc41f419d8ef6 0x20c435882f719fe) (w 0x18d612885cd0c22 0x6845d181f519d9 0x14c20fac24d0496 0x2e8c12285a719d2)) (q (w 0x173448c8b9f0342 0x15a431a84bf03ea 0x294c24641f5802e 0x17b42f7855518b6) (w 0x2a1c2d382a10a16 0x7d40d68c691542 0x1f7c47d87e30b9a 0xddc2e241f5802e))) (q (q (w 0xa8654385a70a26 0x21044ce83c71511 0x172413e84210c0e 0x13d410685911526) (w 0x22a42cb84ef09e6 0x63c0d08ba309b2 0x1d543f087bd1542 0x270c35e80170ad2)) (q (w 0x1ea43f286dd0d2e 0xa860c182a08c6b 0x23ec3f284bb0c6a 0xd5231ac5690fbe) (w 0x31d431a4729805e 0xe540ce81f50fce 0x6762d180170ef6 0x7d6454822b1881)))) (q (q (q (w 0x61c25f8c071235 0x168c2a785cd046e 0x8946204395833a 0x246c29780670406) (w 0x67411b8395097e 0xe562d1854f0b9a 0x19fc17089ed08bd 0xbf419286550c96)) (q (w 0x1f8c529898b0e62 0x24da31ac4630b9a 0x9cc31a893387b2 0x64249bc54f04a2) (w 0xdc2318937175a 0x23ec3d48183030e 0x168c0ce82370fbe 0x7d46068016926f))) (q (q (w 0x137c55041f58b9a 0x22a41b382251236 0x6445ba8ce50a4a 0x153c1ca893703ea) (w 0x168c2e680170fc6 0x146412c892683eb 0x1ea43f087550baa 0x7d43f487eb0fca)) (q (w 0x23ec3ef85a3033a 0x2a4c1f984a4872b 0x19ac0c6859b0846 0x2b1c1e383c90d2a) (w 0x184432a868710ba 0x1fa412c839509a6 0x1f843de851903ea 0x1f7c47d87a90eaa))))) (q (q (q (q (w 0x15320fac7eb033a 0xbe4168839594b2 0x1992493c83105f6 0x135c3e683ef068a) (w 0x13bc1e983410d52 0x160c29286f50a9a 0x94412b82530b02 0x149c29c838f124e)) (q (w 0x1ef42b484bb1772 0x17543aa87e30fc2 0x1a8c3f281e50fd6 0x23ec36e86971386) (w 0xf240cf49278f52 0x9640cfc85d078e 0x195436389270fd2 0x1d543f087bd0c22))) (q (q (w 0x1f7c47d8017055e 0x249e3f387a90fd6 0x149c49bc38f0a99 0x32f24f6c6a31772) (w 0x190c17d82f905a2 0x1d543f0862f1062 0x1fac47d8017055e 0x28f626987a903ca)) (q (w 0x26941aa803b03b1 0x14240d4858509d6 0x141c1ec85848077 0x294c065813886ab) (w 0x22a40858cfd19c6 0x5c3f1803b05c2 0x141e1aa87a903ca 0xd0413c85ab0559)))) (q (q (q (w 0x4fc085807907f2 0x294c3d480cb0272 0x33f417042ad8fc6 0xfe63d482f719c6) (w 0x33f403b8a530275 0x1f8c17085070216 0x141e1aa87a903ca 0x4fe09f84110b5d)) (q (w 0x22a42ad8077177e 0xbf43988a53055a 0x183c4df83f90a0e 0x12f431789c3176a) (w 0x94412b86f506aa 0x23ec00b87e3147a 0x249c3d487e703ca 0x1954363819e855b))) (q (q (w 0xab43f482590c22 0x1ef43f581f50fce 0xabc3d487550fc2 0x168c3ef88fb002e) (w 0x88c673419f833a 0xbdc17e82030e62 0x246c297883100ce 0x17343d487e3097e)) (q (w 0x16942e241f58a9e 0xf4c4d48341055b 0x95c0c885250dea 0x1f8c2a781f504a2) (w 0x64c1ca41f5846e 0x2ee4293823b071e 0x270c2fb86a3112a 0x20c417d82f90976))))))) (q (q (q (q (q (q (w 0x15a42ea87550fc2 0x15320c9c7a903ca 0x149c303838f0d5a 0x24d4351827d1772) (w 0x1d543f084bb1386 0x1ea40f285690baa 0xd560c9825304aa 0x1ab425d89ed1385)) (q (w 0x94c1aa82f90c0e 0x1f9c0f2819304aa 0x1d543f087e503ea 0x64e2b485d50f52) (w 0x76c2e488470a69 0x1f8c3e682f7160e 0x7d462f836683eb 0x219c5ba8a150b4a))) (q (q (w 0x2a1c3f185cd0a9e 0x2dc20fac1930a0a 0x195441b823b031e 0x22a21fcc1e5064a) (w 0x247c37a855b0076 0x1ea41fc825104ae 0x1f9c00b8505150e 0x156c22c89e68077)) (q (w 0x12f44f184e51152 0x64c2828a8703ea 0x20c20c9c01711f6 0x96447d81f585ee) (w 0x6740cf81930fd2 0x11944ce43f98b46 0x172430384210cd6 0x15dc27784f5078e)))) (q (q (q (w 0x302429c85751372 0xbe425f86110d62 0x1f843de883105f6 0x1f7c47d87a90eaa) (w 0x1722283c7e50b9a 0x8f437a807f179a 0x22541da83cd0842 0x26740ed8223044e)) (q (w 0x18d429885f7107e 0x155c2f884bf08c6 0x1f7c47d87a90a0e 0x64c3f48259046e) (w 0x33fc5de42278b9a 0x17343ef88fb0a0f 0x211e1b584ea8b57 0x22a428581a913c2))) (q (q (w 0x17b42f885a70c6a 0x249e3d480170b9a 0x29f40d4884708a1 0x170c2e488a90b4a) (w 0x2502423c7e3150e 0x211c285834114a6 0xbf439889270aaa 0x1ea43f185ab064a)) (q (w 0x16ae2e688fb002e 0x173412c85070649 0xb6462885348a0f 0x190c33f823b03b6) (w 0x13ac3478687031e 0x1724210836b094a 0x118c31a850b0a0e 0x89c2d585570be2))))) (q (q (q (q (w 0x23ec3d485cd07f2 0x64c3f482590fbe 0x89e0ce85a3033e 0x33aa0fac25903e9) (w 0x66c30382870d86 0x216411d81c1009a 0x1a8c35e88950a4e 0x1ef425d89c30bee)) (q (w 0xbe40f287550fc2 0x17543f2883105f6 0x1f9c3f482590b66 0x20dc3258a0a8337) (w 0x79412c83250caa 0xfe600b87a90fce 0x17d429c868b0f99 0x142c2e28a530842))) (q (q (w 0x22a454385a709de 0xbf439884bd13c6 0x7d40cd87e307f2 0x1f7c00b81930fd2) (w 0x20c20fac7a911f6 0x29ec2e443f984b2 0x1ac467f85788a0f 0x2a840c7823b106e)) (q (w 0x5c3ef850709de 0x61c0c987e904b2 0x16ae0c78aa08a0f 0x66c0fa84bd0a0d) (w 0x64c11387e703ca 0x23ec3d4819d033e 0x4bc06a41938b46 0x338c01f80ff0192)))) (q (q (q (w 0xf6451a412f81be 0x1f8c2a785f114a6 0x13c4426419b8b9a 0x67e3f587e5033b) (w 0x1b5c02080cb16b1 0x118c2068a530b5e 0x1f343f185ed0be2 0x1d740cd87e90b9a)) (q (w 0x1f340cd87e90782 0x37c0cd87e904b2 0x5c58f877b025e 0x42c48482e283eb) (w 0x8ec03f818f028e 0x31a113c1e510b2 0x42c06a80c913be 0xc8449a82e104f2))) (q (q (w 0x17dc3268895044e 0x57439888fb1386 0x1c4c06f81650dea 0x7943ef801702c6) (w 0x21e2063c77b0f52 0x21dc0a78be900ba 0xb8e06f82af17f6 0x89a190c93314a9)) (q (w 0x1f9a113c6430c1e 0x2c7c47d81f5018e 0x58c38981650dea 0x1f7c00b815d0e62) (w 0xa4c2108b0a818f 0x1fa45d185a717c2 0x142c22685c883eb 0x21d467685ee889b)))))) (q (q (q (q (q (w 0x7d40d4844d14a6 0x1f8c0cd87e904b2 0x149a0cdc7cd002e 0x7d625d89c30d46) (w 0x2cfc12c82270d75 0x17c427788c90a72 0x1f942268a5313ce 0x12f40f2838103ea)) (q (w 0xaf415d819b0fce 0x1dec17185f9018e 0x37c3e6812f163e 0x59439887130dea) (w 0x1f8c0c9815d02c6 0x1f7c47d80170f52 0x259c2bc40c78b46 0xe5c10d845a825f))) (q (q (w 0xb446158c6d0bb6 0x28cc30886d1059a 0xbfc3aa87e10ad2 0x64e28c87a90fda) (w 0x30ac6368b911079 0x31c0c987e90936 0x1f943d487ed05fe 0x66e6628b9a8327)) (q (w 0x13dc334834509ad 0x150c1f987cd02f2 0x12ec2ed88d70b1e 0xb341688c2b18da) (w 0x1b4435186bd0d2e 0x1f9c30889c30dba 0x1f843de87e50326 0x1ea43f682ff0eaa)))) (q (q (q (w 0x9445ce41938fd6 0x1fb40c98727150a 0x1dec44980170f52 0x160c29c8ca88327) (w 0x95c3f486f507b6 0x28cc368825104b2 0x1ea417f80c70c22 0x224c0c987ed0fd6)) (q (w 0xb8e4fe86568327 0x66a226ca330fd9 0x1a0c2c6873117f6 0x18bc37086d10c1e) (w 0x113412887ed19ba 0x31c24d87a9002e 0x2b7c226419b9126 0x1dec0c987a9018e))) (q (q (w 0x32920c9c8930336 0x5c0858761011e 0x153c2aa83de8337 0x17c42598987135e) (w 0xb4c3988713090e 0x1f8c19282f705fa 0x23740c9444d8b9a 0x1cc465687128a0f)) (q (w 0x2d22c7ca0905a6 0xbdc17e8731090e 0x1f341a38842816b 0x180412485fd031e) (w 0x76c0f481e1050e 0xb8416f82d1059a 0x19342c78251016a 0x1d543f087bd1386))))) (q (q (w 0x2d463987e4816b 0x1ea43f580c70336 0x64c28384bd0fce 0x1c9c22640b5802e) (w 0x1fac0c980c703c6 0x78e3d480b50ef6 0xb4c38980df10c9 0x31c3d4885900fe)) (q (w 0x220c3f441e9802e 0x7a4128825904ae 0x78c3f3862f0c86 0x1dec3f580c70fc6) (w 0x156c2c040b5816a 0x13bc5438ccd1152 0x6843f284bb09b2 0xf1c18f035a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,203543699398976242476939802418115188018589915515330574),(10,3925385817382702699704222881551757502893400078),(11,14362820790),(27,1139543212648267957),(29,42041886283447103365878844087712735264),(30,92919202783367),(36,11677712430),(41,247610677466957843638193053736),(69,792729752825897095),(79,941344690694856838),(88,1085497268072161446),(90,9150584977337441042464),(92,116560246309013),(94,56826413423925238221193367),(95,999917878962192582),(99,15034138810),(104,7969948301930045579400),(106,963854992720150673),(108,7896030706402270986374),(114,68916963040788673358667911),(136,14942159969718018203654),(137,67133518578305132504567109716080394274),(142,9224218816400468451467),(151,13577925153312284999728),(159,74962440711598410707476620),(179,80273610948643),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(191,99515601338502),(198,194620672491619),(200,1139543212648169648),(201,138552827920416),(205,999916777504104475),(206,4464621029226762076208),(207,74961887282213364198670384),(209,792729753027199111),(217,819750800968704134),(218,1035927981531660455),(219,1035923583082487942),(220,1035927981128999046),(221,1035927981531652230),(223,8892393620597372199057),(225,30226208005707572233650182),(241,7261729111031700979717346363236459),(243,2170465435547780508135207559380998),(245,10994520702001000833034),(246,1085491220154384529),(247,10994736881380184383498),(250,481941791286313002),(257,837765199746654346),(258,1053944579064430763),(259,1053937981860438154),(260,1053944578930204810),(261,1053944579064422538),(265,1008923428546740368),(267,4237642504136466491770432380115204790121152546),(268,436900846270414877),(275,130872972157213357795311663),(320,8892357585753643548848),(324,16617053857906804222975521130776256530),(326,102266863665299),(328,100067639189650),(329,102266662445202),(332,112443752373287389384835154),(336,1139547611030405301),(339,67103500510853794400239756),(342,139104932790485),(369,72846193360510996113391792),(400,5132068672590003842837173687787665),(409,14794739153262386675778),(420,30226244894692669781499910),(421,1468229558448218118),(422,9187519002281500024982),(426,42041723957307000345977061698911461408),(435,76473782525637020488368316),(458,2515296122368525333366585419956258),(462,1126029114627170474),(500,8191327264458348347539),(508,508958438966288416),(509,9335174021313668292667),(522,1121518367436062921),(534,297135835857880420980431011864),(551,1117015867454570701),(556,132506990485703),(557,2271899778577775211286597128749090),(597,5050916748228279694519476251222048),(606,1917155),(607,1884387),(608,76473782579670868758519963),(613,124806650757288),(618,1085494518957547718),(628,1044962122311188519),(635,2454431560583041301546289728946210),(636,13208413748962376736809),(638,2535600816102142132265419658395682),(639,203424885801010),(640,13282196222757367775272),(641,13282196226605859799080),(643,1058467972585570336),(649,1080992019110232232),(650,74962293209726508034818248),(651,9150666051479267508390),(653,8458680984928513353349667094233170),(658,132506990485680),(674,15772401851),(676,827042477460491789297842208840),(677,2515288693821595332952751874785324),(678,13429788193594314162220),(688,1135039063399415980),(689,626471413208890032881357258924),(690,76171219020335037466517712),(691,76171551088751611135492266),(697,9039909001651203514542),(710,114860719424487787386593309),(724,136903694917813),(725,102266863779879),(726,9224489064268377325748),(727,136355885252788),(728,138554908508340),(730,8191327264457341984921),(763,3473502),(766,14351864145614343323654),(767,37783101309053563100954672),(768,14315123789751604543522),(769,14942159955973048975366),(770,72846451646456524242059469),(771,15089887040847405711394),(772,229255959691314),(773,3481969),(774,28413151295152709897109530),(775,3547451),(776,3383390),(777,12987016787981905813536),(778,3350793),(779,3318029),(781,3514641),(782,3547409),(783,891425031574052344718489354278),(786,3514653),(787,14499591230488700059682),(788,14647165183078376472610),(789,14794739135668052885538),(790,1126029113016328365),(791,3539038),(792,25942769225122153660684405521167819130019365756954),(793,122057535996049),(795,3186987),(797,163425616307353245215308726278),(798,2213825487468602064910),(799,2482270),(801,3547439),(802,16711950552),(803,4612194976866287083552),(804,3547447),(806,3416379),(808,122060220252295),(809,80273610948709),(814,3547457),(815,3187043),(816,2028448957264014187361744988487686),(817,3187015),(818,14647165200672710262850),(819,111225787599529900205940815),(820,14942313105852063088706),(821,15052993570294320398402),(822,1035908187906162790),(823,423364756406353958),(824,118761685926041),(825,3023183),(827,3481935),(828,3514703),(830,75264524628591469214933137),(832,3416411),(833,3514715),(834,1080944184179867760),(836,2150183021712667094620374800023562),(838,702641815480746012),(840,1116972981198831736),(841,9187564044325020401836),(843,3449191),(844,3481959),(846,1053922586415644778),(849,3416427),(850,3481963),(853,2271899778577775247328590166507581),(855,1414199006430904349),(857,1666400589724663858),(858,138553498763357),(859,1139548160517701813),(860,14020088505352482856993),(862,3416435),(863,3449203),(866,4612208498113818460254),(868,3449209),(869,122060220588186),(870,1026919683100868776),(871,1085489020191482032),(873,3121246),(874,563013732344250460),(875,508960090381549647),(876,3383631),(877,14905514202091300945954),(878,3440734),(879,891353100192605840606174502952),(880,3506270),(881,15101296856),(884,1053937981860438171),(885,6494033123002691993736),(899,684627416971264024),(916,117661167575191),(929,9335178535360469106861),(930,4103505916690493054526937070523963172245274690),(932,819735405792378934),(934,837749804301860922),(937,80273610948686),(939,963873134997553286),(941,1008886590141939808),(946,9298244509318241714380),(948,623997044324500793413625839788),(950,15089999657227509891106),(952,1135006073687965820),(954,14899396635),(958,122060220375187),(959,9187564044322335940742),(960,7545972555182002948027001007145042),(961,1085497266528428177),(962,136904768684149),(963,76473708734157127096631496),(965,1139544862318485724),(983,837768498281513018),(1024,1053941280395296874),(1029,9298276004824792498293),(1040,8264925050529462878257),(1041,13429788191944845393964),(1042,95667176218673),(1043,12322934001327489499206),(1044,196819561537603),(1045,196819561537571),(1046,125359158403281),(1047,9150621011629736509529),(1048,51681073430560),(1049,9150666047626010296409),(1050,1026940026482163865),(1051,3383599),(1052,13872496542763753201752),(1053,423371354281492506),(1054,4464634545523806421080),(1055,436900847076114464),(1056,436900846807679008),(1057,481941791286280230),(1058,74962256293719262832951494),(1060,96218408665131),(1061,4612194984016132948048),(1063,11142297321521979711530),(1064,2515288693821595256373964144181282),(1065,309519165923712734181814820878),(1066,1080949679992873053),(1067,1080949679992578107),(1068,11142315338119512449038),(1069,13577348635933522133040),(1070,1020099166546597750554042433568),(1071,118209782169742),(1072,109962371203209),(1073,36574175444404037164072992),(1074,15100723342),(1075,1139543212648366288),(1076,1044962122311065775),(1077,136904768675993),(1078,1013431975909335193),(1079,3121505),(1080,122060220350617),(1081,14429659278),(1082,1139539913106366621),(1083,122056126701622),(1084,117657543196806),(1085,76473745654666872280039645),(1086,6715272446999947296814),(1087,3514721),(1088,29319919527920163138961440),(1090,1085491220154351817),(1091,1085492868750647441),(1092,4612172458869156962333),(1093,1134987379708313724),(1094,837755852756664378),(1095,2028448957264014187371642338213922),(1096,1139536065151606984),(1097,1753183),(1098,3481903),(1099,2213825487468333629454),(1100,139105000005852),(1101,423364756406321166),(1102,1950085030084919310),(1103,16644751415),(1104,16644751542),(1105,3416445),(1106,136354475720800),(1107,1126003273486450827),(1108,117659825176744),(1109,14315123807345938333762),(1110,139105000005820),(1111,8228094636420488282251),(1112,16980361403),(1113,122057535996043),(1114,122056126701715),(1115,122058341294227),(1116,16779059415),(1117,824241204979908742),(1118,999895334879674507),(1119,1062978718233223343),(1120,1414163272303042586),(1121,2892111),(1122,68010231755555856700014646),(1123,9335174030110500831448),(1124,1121524414682103910),(1125,1139543210634641553),(1126,1044962120432017583),(1127,1040432130981970062),(1128,138548934582331),(1129,563001633689305117),(1130,1035930179346415677),(1131,1630361895557636173),(1132,1135035759427665981),(1133,13208413754460270542886),(1134,16980467934),(1135,121508115734677),(1136,1053965465020031072),(1137,134704738697353),(1138,74962293209726508034556072),(1139,2040037),(1140,12550856851),(1141,102816619372691),(1142,132505715417264),(1143,1135039063399211180),(1144,1711436585998450748),(1145,8191192124029706289287),(1146,1008927826257715356),(1147,1126029664987136204),(1148,1135037413930401964),(1149,1835103),(1150,16643981407),(1151,29922832695026112912244742),(1152,11142315338119445266446),(1153,102814606057614),(1154,977373487780929670),(1155,136355146186807),(1157,100615380688935),(1158,8633913992245169733770),(1159,16644243511),(1160,9150422825756194070571),(1161,13318999609771288756258),(1162,13208332681418425950255),(1163,8892393616199057277072),(1164,1126029114626662539),(1165,1139543212648317098),(1166,11585037196439035723823),(1167,1121528814205984944),(1168,1360181105307025455),(1169,1666385743700254775),(1170,14899568779),(1172,136355885293748),(1173,9224214306203972616334),(1174,96218677321870),(1175,999920074092609675),(1176,8633913992245169840270),(1178,3948026603128125538351),(1179,13429788193594314154028),(1180,14429937811),(1181,626473226376046830916977508490),(1182,131947905556497),(1183,8006823787225169404044),(1185,131953073455153),(1186,131951059410991),(1187,8412557571358731862166),(1188,8486502191235264069775),(1189,8486502191235264069766),(1190,13577366650333239574576),(1191,122057267462283),(1192,1026942225639629000),(1193,1013431976446304467),(1194,10067492959),(1195,1103507267595632840),(1196,15101264077),(1197,1026944424662982860),(1198,1121521666642092236),(1199,8412728729587934691532),(1200,123709823778911),(1201,122058072965267),(1202,1126002721515003947),(1203,16711876713),(1204,14832787611),(1205,129204361674891),(1206,1914089222441615402),(1207,100615717044371),(1208,14899667091),(1209,1876063),(1210,80273610948703),(1211,1085492869623087313),(1212,122056126636171),(1213,12214591542),(1214,10201325592),(1215,14564352146),(1216,999917328065020050),(1217,8191322725120096723079),(1218,102266863739049),(1219,123709958095049),(1220,1139548160517677269),(1221,117658213638171),(1222,119311374540934),(1223,106389641527148872540094481),(1224,123707608735891),(1225,999917328870744214),(1226,2048215),(1227,15235342503),(1228,122057536020619),(1229,1013431976714674321),(1230,436900847076180000),(1231,51683221192730),(1232,58830046773327),(1233,15089945614031377539106),(1235,9187491980683735875734),(1236,9335137998015148269772),(1237,13356005721448725102666),(1238,1121528813870252208),(1239,8412728729584041926801),(1240,8892375597952793968813),(1241,1126034609567867050),(1242,62871522110316104501043340),(1243,1558314197057093658),(1245,84672462856331),(1246,13577312604388730871887),(1248,106389936675054051289276448),(1249,3407966),(1250,4612122919274195189789),(1251,13208332681419164295238),(1252,100616656593031),(1253,68725987016736),(1254,1855551773738893372),(1255,9335178537559492624589),(1256,423370803921633306),(1257,999917878962176135),(1258,1013431975707648145),(1259,8486502191785355919560),(1260,1121520017039089872),(1261,1035928531555958952),(1262,13208413754460270772294),(1263,14161469587),(1264,136904701575337),(1266,15089981642827859558434),(1267,1044962122311319752),(1268,1121530463808970968),(1269,14899429391),(1271,999917878961135687),(1272,1080992019110232231),(1273,940909690101282938863923724320),(1274,122058072866963),(1275,9335174022963675250896),(1276,1085497266327126161),(1277,792729753094414482),(1278,123709958037712),(1279,1121528814205984976),(1280,122056193785995),(1281,827009236169686802115452338255),(1282,12282380423),(1283,123705394077835),(1284,423370803787333661),(1286,145657470096019569166547312004427082432546),(1287,12282150963),(1288,4612194984015461744688),(1289,563013731606052952),(1290,626473226929705890196754301137),(1291,563013731404709948),(1292,15101264080),(1293,9224218816401273946282),(1294,136905372663977),(1295,203426093613138),(1296,9335178533710799323340),(1297,123709958062161),(1298,122055858200711),(1299,9335079445722031653064),(1300,819741454247182390),(1301,423371354281426970),(1302,1085496718383251629),(1303,16711876725),(1304,14020647011082119643196),(1305,563001634427633696),(1307,58829241442318),(1308,72846340947973834312122568),(1309,66498742345067553988214924),(1311,132506990739537),(1312,9224435015574619922637),(1313,7383693401798483610300883088785451),(1314,103916064104594),(1315,75564763627951440673325202),(1316,9224214310052061986962),(1317,1139543212648243401),(1318,623997044472088255702203302088),(1319,1058449279075721355),(1320,8892357587953002447060),(1321,1139536064882999453),(1323,1393961288191071254361907394508569213296459808),(1325,1085492869623152855),(1326,9335178537559157080281),(1327,122060220801225),(1328,1040453574210543817),(1329,9187582063123053093072),(1330,203426094538802),(1331,203423812575348),(1332,13652184952591946137682),(1333,13761721467540317995042),(1335,8560329705972183711912),(1336,15503646855),(1337,14362542201),(1338,9187577480349058039840),(1339,1085485170021507217),(1340,1121521666105204940),(1341,1044962122311344342),(1342,1121521666105114777),(1343,136905372786904),(1344,136905372664009),(1345,626473226929692370600772370637),(1346,1441220604195110944),(1347,139104932921525),(1349,1139539913106481325),(1350,1139547609687875765),(1351,75564800543959236168016042),(1352,2028384577127457100133599765872650),(1353,63778251849810),(1354,522476387560046674),(1355,9224214310602556022938),(1356,138554908508349),(1357,138554908549300),(1358,139104932790453),(1359,76473450479742294387597524),(1360,102266863780006),(1361,122058072858766),(1362,12765583799853414572061),(1363,1657452763560935472),(1364,2150183023526277184971203076702218),(1365,9224430485583491711115),(1366,136351656099865),(1367,9150404798711757217846),(1368,9224430485583491883162),(1369,94018647244934),(1370,8302030241399103266870),(1371,1116992771535577142),(1372,208915598639157),(1373,106389936675054052161749065),(1374,1026944424931295389),(1375,436897546326376477),(1376,14905419600110645796898),(1377,819754099772031030),(1378,6715258910908740976686),(1380,132502896590993),(1381,9224430486133851676826),(1382,8486322025257252274310),(1383,1139540462862303419),(1384,75264524660127665212891353),(1385,1085463728604979342),(1386,8892389111500186714283),(1387,123707608768654),(1388,842273196279382070),(1389,1126029114626883722),(1390,990895282651816076),(1392,1049465169229701263),(1393,1040428282691272873),(1394,9224218816400871252138),(1395,1085497266528559277),(1396,614091105752709613889171071176),(1397,1080963972637270070),(1398,1008925627972501600),(1399,134702389682322),(1400,1126021965251305626),(1401,9335169526511208620205),(1402,1950085030084952078),(1403,896344759033901351275193958474),(1405,75564763632450092297044119),(1406,8265109701964690702432),(1407,98416425255046),(1408,127005875363990),(1409,788210208669253766),(1410,8523413684433464967302),(1412,9335174025161959899304),(1414,968357492902936600),(1415,69520097640890996886749318),(1416,1062978720112394410),(1417,1049460773398061206),(1418,11142189231282564939793),(1419,69520097640890996886749327),(1420,127008760782983),(1421,11806479189566281744401),(1422,12282159242),(1424,130872971751863002314694698),(1425,12282282122),(1426,8486511180284925698087),(1427,1121528813870399654),(1428,9335178522163913654445),(1429,8634121188615428358312),(1430,584376614251204040031361687691),(1431,122056327938187),(1432,1666395640982986802),(1433,1121528814205796553),(1434,13577312602188029493265),(1435,1008892086827352125),(1436,122058341326998),(1437,9224457533572756381866),(1438,12322934001327489499150),(1439,1657386792527921199),(1440,563001634427650090),(1441,18112759891526742782501747786997104674),(1442,122057535987847),(1443,8707800051580771631158),(1444,102816149790859),(1445,56826413423925238221193362),(1446,842269349062525062),(1447,1126003273486385291),(1448,9224218816400871252141),(1449,9335169523759611076788),(1450,9298244509318241452204),(1451,999901931882307726),(1453,122058072866969),(1454,1040455773099180166),(1455,76473782304935348033396906),(1456,69521425950599833015435398),(1457,138548934877277),(1458,824254950485901447),(1459,1008891537675518010),(1460,4503227309702921337917116584681610),(1461,9150287705671201398812),(1462,1085485169820164112),(1463,100617059221639),(1465,1008908581582118970),(1466,1139543212648366256),(1467,12322906978080524984390),(1468,100953939833754846755209230),(1469,8302034744999134077076),(1470,96217066496016),(1471,968374534997622918),(1472,968374537145409671),(1473,1058470169796796554),(1474,122058341269643),(1475,968374534997680271),(1476,138553297805468),(1477,9298172445126060310684),(1478,1711436585662947388),(1479,1035927977034801206),(1481,1040455770549117063),(1482,792729753027223687),(1483,1130531065322496166),(1484,1026944424327389329),(1485,999916776833015950),(1486,127005875372207),(1488,96768768688143),(1490,76171514195260715071602855),(1491,13577348635934797389872),(1492,13577348635934797389871),(1493,1139547610761617589),(1494,941305654743367712),(1495,72846193360510996046348500),(1496,9335178535360469491900),(1497,12765628835850359529498),(1498,16644751512),(1499,69521425955105635827343560),(1500,13355929156955920621615),(1501,1121523315976298665),(1503,9335151509361906786461),(1504,100615112966278),(1505,1117015867252736089),(1506,131955691233424),(1507,72543851211630997833162896),(1508,1135035757279961163),(1509,134702456807590),(1511,8597218688323234226386),(1512,96768768655499),(1513,16443400338),(1514,8892357587953002291353),(1515,7932888164652555518086),(1516,6899906527521399718022),(1517,9298280541963685331113),(1518,1044958273214808153),(1519,75564800543955386132258950),(1520,626473224678613065227280441392),(1521,747791350300017260119726612494),(1522,972877035851686024),(1523,84122774093878),(1524,122056059527303),(1525,1130521717258764434),(1526,1612347497450889254),(1527,1134986279256858705),(1528,702640713217220636),(1529,14027415690),(1530,69520097627382948394500263),(1531,16175112368),(1532,614091105974070521880817033383),(1533,122058072891539),(1534,792729752087707787),(1535,16846184619),(1536,123706803404945),(1537,72543851211628798608564368),(1538,1040433780786364585),(1540,75566571647587284057178284),(1541,2434149150677748454006948261855266),(1543,138554170392762),(1544,100617059188874),(1545,122057535963281),(1547,136904768463029),(1548,1008885488952279121),(1549,8117414168678488023180),(1550,1121523862846480534),(1551,14020088512499308519453),(1552,564555066033151200969620537478),(1553,1116991675178483832),(1554,12282282119),(1555,12282192019),(1556,122060220588174),(1557,138552827388021),(1558,1630361895557521450),(1559,16845586574),(1560,767614103938161575113206915110),(1561,1035946125889290374),(1562,9039904513996642492566),(1563,1058442681200779430),(1564,1049431082355728518),(1565,824256600089108630),(1566,118209782366361),(1567,9335178533709792379053),(1568,76473782579687361432944813),(1569,9224439493333106442413),(1570,8412728729038313152669),(1571,896344153243159276059278270562),(1572,8412557571359201657000),(1573,68915413320611904489603206),(1574,138554908500148),(1575,1135039055613829232),(1577,8412557571358731853959),(1578,2292159898610742275262896285294626),(1579,1062974320186712239),(1580,1139544861982556347),(1581,139104932831445),(1582,12282093703),(1583,16711819465),(1584,9298262511619103187123),(1585,851276548451647627),(1587,118209782366355),(1589,8523422685585472848022),(1590,563016480183779388),(1591,1135044011738595508),(1592,127008022913199),(1593,1040455773099319471),(1594,1053969320760500399),(1595,1139513522210095258),(1596,423381800648753166),(1597,1121520017173307600),(1598,810742502202212376),(1599,100617059377302),(1600,8412526040113959207050),(1601,98967590600782),(1602,1035927975088218151),(1603,9335174030110970323120),(1604,75264524642109965081100456),(1605,9187577554575086420121),(1606,123152483745867),(1607,8633913996085943459883),(1608,8264843986837359870045),(1609,684626314707345437),(1610,9150620988537844391975),(1611,1441214007192444960),(1612,9187505493132355174557),(1613,16711950489),(1614,16711983320),(1615,100617126535334),(1616,15100756110),(1617,84672664158343),(1619,122408351372412926619615298),(1621,4612231016111619686488),(1622,999916776765759641),(1623,117659488493585),(1625,1126021965251305629),(1626,963869288183488657),(1627,123315045737123898500644930),(1628,127005875183751),(1629,122056328028307),(1630,411078048925814595148352666896638757109794),(1631,1914089222441812010),(1632,1040455773099180175),(1633,122056327962763),(1635,8117544790661948219532),(1636,136905574195431),(1637,623997044324487282614945054891),(1638,1085485170021507247),(1639,68917073752784910815568017),(1640,8412728729588001382545),(1641,1657386792259280913),(1642,999916776765644833),(1643,7708172341677700133828067770851354),(1644,76171514195260715071594663),(1645,86321931640974),(1647,8412728729588269785233),(1648,963849491604709455),(1650,9335137998015349260457),(1651,626473226634485901031325933725),(1653,112443752373287389384572978),(1655,76473745654671820283256985),(1656,423371354281533466),(1657,9187564041576979874012),(1658,626472924550604970307626410129),(1659,97313087782944),(1660,14362542135),(1661,117657408643153),(1664,131955757424721),(1665,503638508511075218679651362702857299361826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520326,get4 s2520326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a4125826316f9 0x78c15d81db0fd2 0x183c34b827905c2 0x327c31786dd1076) (w 0xfec0cd832504a2 0x1f9c0c987a9018e 0x2d430886550a0e 0xec3f2419b802e)) (q (w 0xc9412c87e906aa 0x64c06383fb0fce 0x141c3d4819b0ef6 0x126c05a86110caa) (w 0x333a01dc893018e 0x2d64ea8c9912ba 0x12cc1e8895d0961 0x66e1eb88908327))) (q (q (w 0x1c4a0f1ccaf16d9 0x1bd422181e982be 0x1f8c0f684b114a2 0x33540f18b9a850f) (w 0x1ea417f8c6c83c7 0x143c4a8853286ab 0x2c842e185c503b6 0x177c2ee85390b2e)) (q (w 0x12fc30886d10c5e 0x118c3d482ff0fc6 0x2b4453f43fb802e 0x1fb43f183fb0a0a) (w 0x78c3bd80c7050e 0x25dc64c43fb8076 0x18344c5844d8902 0xfec3f381e50702)))) (q (q (q (w 0x78c3bd83550fd6 0x31c3f1828708c6 0x1ea43f682ff0076 0xfee063849b0f9a) (w 0x141e0aa886d0e25 0x95c37a83db05c5 0x1f8c14381e30ef6 0xec1fd849b04a2)) (q (w 0xf5428341e3818e 0xa1c24388910e62 0x31c0f1849b0fc6 0x55439841e38076) (w 0x337c58e87130232 0x335437a814f029a 0x21e2143c7e3195e 0x21dc5fd811914e2))) (q (q (w 0x57c0ac87130e62 0xb8e00b803b055e 0xb8c37a8cdf14e5 0xed43f187eb033e) (w 0x78c3f480c70966 0x112c0f486f4833f 0x67c25887e30326 0x1dec12c80c70076)) (q (w 0xec0638017050e 0xd520cfc1e30fd2 0x2e6464c41e388c6 0x55437a87310902) (w 0x1f8c64d871302be 0x7a40f187ea83d3 0x1fb401d80c7033e 0x67a0f1c0c70936))))) (q (q (q (q (w 0x21b20cfc0c70936 0x1bd424d81e987ae 0x1cc40aa81590e26 0x78c0cf84871122) (w 0x224c01d80c70fc6 0x31e3b485808077 0x8f20cfc5990e81 0xb1c39541e38102)) (q (w 0x4760fd811c850f 0xafa171c34309d5 0x34003800b02e2 0x1b4c4f943559892) (w 0x141e63785c287f7 0x22022c7caf50c5d 0xc2c39745a38842 0xaa61548a748c1b))) (q (q (w 0x18d6119822b123d 0x1bf21bdc37b0089 0x192e49e86f30782 0x13aa32bc5f9114d) (w 0x103463044eb8a1a 0x1a2e23484a48cff 0x1b4e37682c50dc9 0x1612393c469142d)) (q (w 0x92a3aec51104e2 0x1c2a3b0c1f104ca 0xb8a3b4c90f155a 0x102463042e3831e) (w 0x211e2828cc90b92 0x3162426c00b1901 0x163a441c4d1099e 0x155453e48a783b6)))) (q (q (q (w 0x226e0cc889a9213 0xbca493c1cd14dd 0xc4c62148a7914e 0x8a454749338bf2) (w 0x160249ec5f9030e 0x21024a0c51104e2 0x20431e498b8782 0xc4c61f463d84ae)) (q (w 0x25024dcc5f9134b 0xb1c37649bf99de 0xc9412b89e38dfe 0xcfc246889893db) (w 0x286a44cc5f9067a 0x11a438049f38bf2 0x285e1cf83dc9417 0x28d62c183d30919))) (q (q (w 0xc9432c860b025d 0x19aa097c3c104b2 0x28d223bc47b08ee 0x1d0c2ad89b9081a) (w 0x1f32206c26f0bf2 0xc6461f447b893a 0x1d0e53e8a9c8cb3 0x28d639e81910e75)) (q (w 0x28f626484c50b79 0xb3416882fb02f1 0x29561e588310cd2 0xaf223bc9e508ed) (w 0x30f24f2c23f031e 0x293c3364a5984f2 0xe4c3554a6d901a 0x21322ecc5d90bba)))))) (q (q (q (q (q (w 0x1aae2fc82ef1266 0x220c355893d0d99 0xe2c22f46ab8be2 0x119c4e1883f0d02) (w 0x24f62fc8a969267 0x2e2539c0770275 0x29d608380ff0816 0x2a260058c4918ed)) (q (w 0x7642868511101d 0x1aaa547c18f0332 0x29d2355ca8d0bf2 0x38c50282bd0046) (w 0x29ce18c8a72940b 0x2a5e53e8a810681 0xfc03c8a7d0211 0x2ab6064800d026e))) (q (q (w 0x2ca2563c0cb01fd 0x2b7e18c85f90916 0x2be606583170271 0xaf40038023158d) (w 0x2a82071c0e31392 0x19f422285c90efe 0x223a583c8e7030e 0x1b40504b0b88ce)) (q (w 0x24464888816963f 0x10362fc8ce70819 0x31a31fc63f0481 0x2c1e65c8505160e) (w 0x2842590cc610b89 0x29ec53f4b298782 0x5744694b598a0a 0x4310811496db)))) (q (q (q (w 0x45609083868003 0x1ce408d8ca314d9 0x63c5ae46219206 0x9e406e8c3102ee) (w 0x46c52782f1028e 0x2536c9030bf2 0x268434189b70166 0xe0423486e116da)) (q (w 0x1f343aa87bd0fce 0x2ce06e88788003 0x2dc608d8a4f01aa 0x45b88b6d0e61) (w 0x20c04280810dea 0x1fb403f89030f9a 0x293c5f381468003 0x401d4b718236))) (q (q (w 0xb1c3ed40018092 0x2e6e1c0873a9723 0x1e345cfc2c70f6d 0x26dc5cd872e9747) (w 0x76c179810b0236 0x2db43418643047a 0x2e6e2fc86e10c5e 0x19243108a6d0e61)) (q (w 0x226c3178b6d0c86 0x229a310cb9b0a32 0x17e431081438286 0x2e6c5b8872a8c43) (w 0x17e4310814316da 0x1172000c0010092 0x207a0a1c45f0386 0x43f641c3858e))))) (q (q (q (q (w 0x17e456d40018076 0x2eac4848a9c88bb 0xf601e884c8c43 0x229e0ae81650dcd) (w 0x2a341d284450919 0x27cc08d8bab153a 0x2322222c5f905e6 0x139c1c08343104e)) (q (w 0x1f343f287e709da 0x19bc33c818f0332 0x5ca484c4bd0dc2 0x80408d8621007a) (w 0x1884148403d83f2 0x220c2fc803d05e2 0x1fc2c7403d9206 0x11140ed8909007a))) (q (q (w 0xec3c9889f0092 0x5dc22e40018002 0x24840a3403d940a 0x19ba148c5f905e6) (w 0x281443c458f831e 0x190c148811b0242 0x12406f88eb0c5e 0x484174803c8523)) (q (w 0x37c15d88eb0236 0x4148803a807b 0xa461dd8aba8003 0x27e2000c49d0001) (w 0x9643f442e98aa2 0x14e435c883e8c43 0x9442c28581076a 0x20fa35cc6110da2)))) (q (q (q (w 0x76c12083230752 0x42c0cc82f309b6 0x1ae422f84ef1192 0x1f9c3f684690702) (w 0x190c34c87cd0f26 0x1b8431785f70d06 0xea631082590bf2 0x232c3558c5b152d)) (q (w 0x1aae44186f3137e 0x103446587431001 0x1d0e44186fb137e 0xe0464481f50fc9) (w 0x1aac3a186f5137e 0x111425e81db0fd2 0x96412883a91106 0x401d804904ae))) (q (q (w 0x1aae5c887908753 0x1e7c3a1c2c71035 0x101c2078100913f 0xea61d488a09207) (w 0x154c17981151621 0x31a08ac5f903f2 0x11a435c40c797ee 0xd042d488a88d73)) (q (w 0x14142878511022a 0x1fb417486b914fa 0x9443108bf70dea 0x12400088a104ae) (w 0x2eac42641158752 0x1fa45ba854f0a22 0x1116441844503f2 0x227a484c089028d))))))) (q (q (q (q (q (q (w 0x11161288259088a 0x6442a7837306cd 0x454441844516ea 0x412880490bf2) (w 0x295a08ac03b0752 0x51a191c323063a 0x6dc5028c5d0236 0x2f6c15d82bd108e)) (q (w 0x1504335437381be 0x1b543b684270846 0x30ac2348c6d1426 0x1d543f387ed0fd6) (w 0x9441b987bd0fc2 0x8c37580e28753 0xaf40db8a0518ba 0x8e5fb8bdb160e))) (q (q (w 0x8c071c3230f6d 0x1eb437787a70f72 0x9441d4874b0f4a 0x37c12a825704a6) (w 0x12400081150c42 0x76c03f82408047 0xbcc0a3818f0c86 0x17e401e82bd0c5e)) (q (w 0x1044081403d81be 0x38c53e8a970b8a 0x1bbc3d387b905d2 0xf43a587a50f5a) (w 0x37c3108bf70046 0x95412b825304a2 0x8e08a80490002 0xaf40b8812101a9)))) (q (q (q (w 0x251c15d89c9051e 0x2fdc06f86f5081a 0x188401d825704a2 0x12400081150046) (w 0x14ec3ec4001893a 0x259461840238fae 0x192432185f90cde 0x2ab40bd403d8c5e)) (q (w 0x2ac0438089105a 0x29f403c803f0142 0x17043588aa68157 0x1b5c2cb86110842) (w 0x1fb423487270782 0x188417b87cd0fd2 0x9c454740e38092 0xc344544115807e))) (q (q (w 0x160c115873105d3 0x144421084a3076a 0x165c29c85c30b8a 0x1b4423487270bbe) (w 0x1b843088b6d10fe 0x4543b843a985ee 0x46c188830d007a 0x5740b287410e02)) (q (w 0xbdc1d487a31062 0x1cc201ec0490ad2 0x2d8c1fd811582ba 0xfee17b83110753) (w 0xfec18686930d71 0x2eb21d4c2f70752 0x2d8c3a0858302ba 0x28721fdc3110466))))) (q (q (q (q (w 0x46c18687710156 0x57415440ab97ee 0x2ac5b187410636 0x9441d4870107f6) (w 0x38c024803d04ae 0x2ae143873e807b 0x38e56182c71845 0x160c1da8115107d)) (q (w 0x228208ac3110466 0xf601d8001007a 0x4ba143c15d1061 0x1cc40ae846b0b46) (w 0xc5417b87cd0fd2 0x168c50e412f9142 0x1cc4454815d08d6 0xbdc18a8313061e))) (q (q (w 0xbdc14380aa8553 0x12409782a9062a 0x22a42888c86825f 0x34346428784a2) (w 0x2282154c00b000e 0xc4c0978621050e 0x401d8049061e 0x1a1201ec49d007a)) (q (w 0x5ea097c9431376 0x211c0db84bf1232 0x94412c812f06e6 0x1fc62e8643047e) (w 0xb9c0c781470c5e 0x23ac06f82bb057a 0xf400080490bf2 0x1dc44058726850f)))) (q (q (q (w 0xdce17b8311061a 0x51c317807f1139 0xaec15e82e7031e 0xc8c3ec42e781be) (w 0x207440d88030f8e 0x95412982590ece 0x2fdc08a89468647 0x37c1b98b630646)) (q (w 0x246422e411584a2 0x12fc0a3812f16aa 0x31ac08d82e503a2 0xc6c15d88eb057a) (w 0x60c0c081851392 0xb9c1288259022a 0x1242fc828701be 0x29d208ac03d0002))) (q (q (w 0xd5415d82bd039e 0xc5418980df1132 0xf40008115061e 0x40a000c49d0076) (w 0x574504403d819a 0x4560ae872e819b 0x1d9c40187c7111d 0x73e2348818825f)) (q (w 0xa1e40b82c70f39 0x127400082d50075 0xb9624e87de8003 0x15644ff40018002) (w 0x754111884c85cf 0xd560cc8bec8647 0x205a1b9c4bb1859 0x20521d4c7b703ca)))))) (q (q (q (q (q (w 0x1bd21fdc7b503ca 0x58c38f440d8102 0x1c4421587da888b 0x168e21587b688bb) (w 0xf0c37f842b0dc9 0x188625284a708ba 0x324c38181610dcd 0x1c8c215881e8d73)) (q (w 0x168e2d1870c8ee3 0x12a4252846917dd 0x188423487709017 0xf0441946219016) (w 0x127c25284a708ba 0x8e01187dc88bb 0x211e38f81570e79 0x1772441c11b05e5))) (q (q (w 0x223e3f687eb1856 0x33a44cc11b1279 0x227609a813b081e 0x1b2436a856b0b79) (w 0x153c604456b8dba 0x107c018894a8d93 0xcec22a4921857a 0x67c41c873888ab)) (q (w 0xaf40188b0e833f 0x20e620c841d13be 0x312a49ec1831809 0x16ba4b2c00b000e) (w 0x2d524dfc929186a 0x15ac25149c98a12 0x2632251c6e110fe 0xae2209c02f0826)))) (q (q (q (w 0x11a4251456b8b1e 0x1c8c390871f0b32 0x163e01881b68947 0x26364ed8bf51541) (w 0x1b524fcc3cd1299 0x1cdc1544a058a76 0x80e49282028553 0x1cde5e081b11645)) (q (w 0x30a2492c0ef1449 0x1740494a09970e 0x29c1ba80469427 0x4640a54a578142) (w 0x52c509814e94db 0x75c61c4a1381e6 0x27e010809e94eb 0x2c32000c4910001))) (q (q (w 0x126c4364a8f81c2 0x2a5e24b8b7690db 0x2a920f6c49b03d9 0xcf43024aa58926) (w 0x270624a89c08c0b 0x2822364c5cd0d91 0x2fdc4724a09893a 0x24ee2e7893a91cb)) (q (w 0x3102553c4c51815 0xffc6014aad830e 0x2a460b58a9087ff 0x152a22dc4c708b5) (w 0x131c1ca454b898e 0x19f60c4867c872b 0x31e255dc8e71749 0x239c66c4adb892e))))) (q (q (q (q (w 0x4e0b58012960f 0xa42586c33917a9 0x125c5d94291892a 0xa065fb8280892b) (w 0x1c9a33ec26f0cf9 0x125c0a144938926 0x84e19b82128287 0x160a24bc17505e9)) (q (w 0x4fc2fa47278ab6 0x42c4f58858827f 0x23cc4a54b118c86 0x43c39d48f39292) (w 0x25c462e88ba96e3 0x3cc0a5814f00ba 0x2e4629d87f296ef 0x146e34086bd0a35))) (q (q (w 0x1d6a5cdc9710e6d 0x331c2584ba59986 0x1ad463644818902 0x29425d6c7f70ff2) (w 0x2ef62588bb38886 0x26d25e6c07f10c9 0x1ce249fc4b5127e 0xa3c0ba4bd5821e)) (q (w 0x2fd60d6851697df 0xd22601c5990e45 0xfb21a4c4d9003e 0x3cc15d43ff87fe) (w 0x2dae5b58732980b 0x301e12581db05c1 0x236a604c473183d 0x1372605c343031e)))) (q (q (q (w 0xf841a185951216 0x319a26ec419083a 0x12ec26e4c0d851e 0x1ed465587b089bb) (w 0xb4c2514c158f72 0x307e16987068947 0x1c325bec16516f9 0x14ec10b4c3182c6)) (q (w 0x20a441587170e3a 0x108c41787711066 0x1a5c2dd85b90856 0x1b7425186b10da2) (w 0x85e2a2849f0c22 0x1dc417f85990925 0x85e10b84a30b46 0x128e06f8b7d029d))) (q (q (w 0x16ee3368cab1115 0x85c06f88eb170a 0x1cf466186fc8ee3 0x20744e5815d02ca) (w 0x85c47587710d0a 0x106453382ba8ee3 0x39c45d48eb81ce 0x30d63b6866a94cf)) (q (w 0x1f9c278853b0d89 0x29642c946c58fca 0x166447586c48b27 0x1b164e186bd0842) (w 0x1fb440c80e709b9 0x10842a286c51026 0x1b7434b89c30d7a 0x20541f08a9489bb)))))))) (q (q (q (q (q (q (q (w 0x1fa42a280e70832 0x108426e880f189e 0x16ea26ec2170ee2 0x2fec0a5814f00ba) (w 0x964066819f01be 0xb840858b5a8b77 0x11d427b81dd0d8b 0xbfc2ee85bd08f2)) (q (w 0x1f1c40e880f189e 0x305416685bb0ece 0x1b443638049042e 0x1374317860f0c22) (w 0xec07388388b77 0x137410b85bb0842 0x16642b785da8b77 0x1dc640982ff1466))) (q (q (w 0x5e44d182fb1061 0x20f41fe86690cd6 0x1dc427888291056 0xb341e383c9147a) (w 0x1b1c368869705a2 0x184436e8841133a 0x20e65fd84a28ee3 0x1dc4363815d033e)) (q (w 0x13742dd8c150c22 0x854362419f842e 0x11d42de85db09ee 0x1b4430782cd08f2) (w 0x18443178c6d0d8e 0x313c40787c70ece 0x30540cf881d05fe 0x124a0cfc21709ba)))) (q (q (q (w 0x16642c9447585fe 0x39c210841907c2 0x204c4e186bd0076 0xd0c36e869711b6) (w 0x108415e818f083a 0x67c10b803b01ce 0x313c23a419f89ba 0x13740cf881d0f6a)) (q (w 0x85e6618684833f 0x173c17983131511 0x124e043815088eb 0x11d623a81f71511) (w 0xbdc5d485390be5 0x20c4358859708c6 0x964308883d133a 0xb4c38d44dd8b9e))) (q (q (w 0x13760cf804909ba 0x2e1424f80f31785 0x10ac5e18c0d0e0e 0x32ca26ec49f09ba) (w 0x5740b18703062a 0x13760cf85cf09ba 0xbcc178828f02e5 0x164e5ad84dc89ef)) (q (w 0x37c5ec45bb8242 0x137626e85930b76 0x1a3206cc0e701b1 0x4842c9c11f0236) (w 0x52c07987e88b77 0x47c34245f389ba 0x13742f986c58242 0x1374079803a89bb))))) (q (q (q (q (w 0x192c41288628be7 0x2d0a3b8c151010e 0x20ac16882cd098e 0x1a5c5d483c71052) (w 0x1b741fc86b110ba 0x209627882590c22 0x1b922f9c5f30ee1 0x5940b18b5b12f2)) (q (w 0x166c41e45f38be6 0x6741e488250846 0x2096024877184b2 0x17cc41289f50cd9) (w 0x218e5ad8706904b 0x17cc412816313ea 0xf2433486da8be7 0x24cc17d82f908ca))) (q (q (w 0x1b6e1fc899d1082 0x1fec3e1875f0216 0x1242f987710f62 0x39c587482589ba) (w 0x1dc4412882f0076 0x2426e8049093e 0x1f0c3af86da904b 0x1243b887b10ff6)) (q (w 0x108420c803a8db7 0x2ec06186db11b7 0x17cc08587710cda 0x1b6e412804909ba) (w 0x1dc605d80d90e0d 0x53c08c80df0e05 0x1b6c412c16302ba 0xb7a475c5f300ba)))) (q (q (q (w 0x183c3d3823f1216 0x18bc18f83c10c86 0x242e03f8259033a 0x242c33681170e71) (w 0x1dc40ae810b029e 0x1b6c02488eb02c6 0x29522f9c4dd0be6 0x119466186fd128a)) (q (w 0x21044ce839110aa 0x1b6e40187c70ece 0x127c15788771065 0x13743da80490db6) (w 0xa7456048338be6 0xbf406681290cd2 0x1cf442a8423084e 0x1f1c3b381190db6))) (q (q (w 0x24cc30886231006 0x20cc3da80490216 0x1a12094c4dd0be6 0x45c42a429d93ea) (w 0x30c36dc8db133a 0x4a4342829d0176 0x85a094c5f309ba 0x59439e86fd17f6)) (q (w 0x4a62f9812902ba 0xbdc15a8cf7048d 0x173c0fd8bdf05ea 0x23c0a8885f0076) (w 0x2e9a10bc129033e 0x268c3038831043e 0xb4416683fd0cd6 0x13c4414882b107a)))))) (q (q (q (q (q (w 0x28f436e86970d62 0xea14ec6110d8e 0x137602e81211852 0x26741e383c90539) (w 0x137410b429d9082 0xc4c61d800c842f 0xa3c27b80d918ee 0x173c43c87130fc6)) (q (w 0x3666068bc0801b 0xf1e14e842b001a 0x267412f83c908ed 0x1f9223bc8311082) (w 0x6f423b882f187a 0xc54189884d0e72 0x13dc17a8c7705ee 0x1fec3fe866d051e))) (q (q (w 0x173c1e3875f0f86 0x302c15e43c7893e 0x1c1a23bc0ed083a 0x10ac01d847714ce) (w 0x1b7434b829d0842 0x13764c587d488ef 0x236c2f9c0c518cd 0x1374417803b01ce)) (q (w 0x127c1e384770cda 0x39e10b8129033e 0x67e0fe828f05e9 0xa7421587711175) (w 0x85c08f829d8cda 0x236c26e42f581ce 0x39c14e80c30176 0x39e10b82f508ee)))) (q (q (q (w 0x22cc10bc16310c5 0x173c18a84f6853b 0x4a44fa829c85eb 0x58c381429d81ce) (w 0x24251811902ba 0x11de2e68536878f 0x128e09484a3183d 0x1ae4081890501fd)) (q (w 0xadc0a781a1011a 0x30405d80b717f6 0x39c14e83c70946 0x2fec47940b78252) (w 0xec58e8bc10186 0x23c42f87e881cf 0x108450187e8853b 0x192c37088410cf2))) (q (q (w 0x3a40a8808d0fb2 0x2dc094829d0d0a 0x188c04b812a853b 0xbf430880cd0432) (w 0x1c7c06f8c130dfa 0x1ed439e885505a6 0x25e08581210232 0x1b6a095c60f180d)) (q (w 0x1a1405d80c3023e 0x2dc094829d012e 0x57441c873c812f 0x4a405b8097088a) (w 0x205c59487da812f 0x2db417b873f149e 0x206c12c881f07f2 0x33ac29f8a6a816f))))) (q (q (q (q (w 0x80440b84bb0a46 0xbcc14d827903b6 0x1a8c35e82f705e2 0x20143b589c307f2) (w 0x17542e78475037a 0x1e244088807016e 0x76c2b540b79036 0xa3c1fc82f705da)) (q (w 0x1e2412c80b70d22 0x13cc58540b79036 0x15e441f83f709ea 0x1ac434383cd131e) (w 0x25e437f41298c22 0x20143e4876b0252 0x1edc1fc82f905f6 0x20443c4881b04b2))) (q (q (w 0x1a4205bc097016e 0x22cc04b80b713ea 0xfc414b8c54816f 0x2674499883b0792) (w 0x3340878219154a 0x1b8434182fd08d6 0x6f6047885e8253 0x280a14ec0970fd5)) (q (w 0x1f6c1e0898b0842 0xa7407686e10cf2 0x25c40d80b70d22 0x1cfa14ec121016f) (w 0x1f243b581290232 0x2dc14e87b7100a 0x1a4214ec0971036 0x2dc04b829d023e)))) (q (q (q (w 0x4a408b873e878f 0x1edc40287c90ed6 0x2dc14e86911036 0x1a4205bc097078e) (w 0x1cfc37f8bfb1986 0x25c05b815d02ca 0x37c06a8ce0812f 0x20fc4ce8bc30f9a)) (q (w 0x1cc205bc009093e 0x2de05b80d588d6 0x16bc02c84110279 0x17bc17982f1054a) (w 0x202c23185cf062a 0x330c3088687133a 0x127c05b8b5b1786 0x3cc5b08948816f))) (q (q (w 0x2dc14ec00910be 0xf9c1c98288816f 0xc1428d86d50b22 0x270c44787ed1856) (w 0x184436886dd0d7e 0x12ec144c7e10f7a 0x108c21387e50fce 0x127c35a899d107e)) (q (w 0xabc43c828f1276 0x272c3f642a585aa 0x12ec144883e860b 0x1fb43f287e708d2) (w 0xa261828423084e 0xb5415282f5055e 0x20fa152c0b701b2 0x1f8461584690bb2))))))) (q (q (q (q (q (q (w 0x108c21387ed0f7a 0xc1630886d1060a 0xed441882511469 0xf1e4ce884108d6) (w 0xbdc1e388b71785 0x246c0b982f509ee 0xa9428c85d1060a 0x36425f80970ad2)) (q (w 0x125a152c49f016e 0x67e2e8819f03fa 0xa2417a80d51339 0xabc16a80b7033e) (w 0x10ac00642f5854a 0xb54157828905ea 0x36405b82a5033e 0x2de01d800d816e))) (q (q (w 0x2dc00480f3161d 0x2d844a540b7801a 0x340de803a81b3 0x27d45e0400d816e) (w 0x894556400d801a 0x2de2e686c91236 0x9220cfc5f31295 0x1b220d0c26b0342)) (q (w 0x24ea144c91b044a 0xdbc08242a582ea 0x4845e042f586d6 0xc16006811f001a) (w 0xec0798a011781 0x39a1b5c305001a 0xc14006836b0012 0x5940b186e4801b)))) (q (q (q (w 0x85c06f897901cf 0x85e00689f50296 0xc16090815d0b25 0x22ea1b5c05d1049) (w 0x341b58b1d12de 0xa743f5400d842e 0x85e4fa800d0d22 0x193c14eca0f05bd)) (q (w 0x224c07a895486d7 0xf1e002898286df 0x224c07a849106de 0x33e067813c86df) (w 0x27d209ec28f1275 0xfc64a580d90186 0xdbc248889301e6 0x11164b088fa8823))) (q (q (w 0x125e26684cf0afd 0x24fc29982230405 0x6b44cb8b69181e 0x22ec4b189390352) (w 0x22441d283a7083e 0x256c4b4805d12a2 0x52c0a78439086a 0xdbc47d8491096a)) (q (w 0x104444980f312e6 0x1744ba4203888a 0x52c0a783a78186 0x256c1d08a5c883f) (w 0x258c4ba4445886e 0x53c509805d035a 0x12442178b990296 0x3cc101836f11f6))))) (q (q (q (q (w 0x107a101c9730822 0x80c20c836f0922 0x80e44980f30922 0x17121b7ca091425) (w 0x5643724411949a 0x128e0788a24883f 0x23f2267c20312f5 0x23ec21c897d0592)) (q (w 0x38460944cf899e 0x124426784b489bb 0x1b9a267c89311f6 0x1c0a27bc15502be) (w 0x5ec28b441f883e 0x98c2ff451b82e2 0x164e0af800e8ad7 0x1e443768cd30f3d))) (q (q (w 0x139c0e68bda8bdf 0x224a2f9cc890a0a 0x23ec24884b5086e 0xb244bd44cf899e) (w 0xf1c1d342038406 0x38433888730296 0x80c47e43a78872 0x17fe21b84b08407)) (q (w 0x25f22b5c30b0ad5 0x12b432242038406 0x133e10184cf11f6 0x124444985ff0405) (w 0x281a101c4cf11f6 0xe9c44944cf8242 0x80e10188fb0922 0x18421d3c4f7083d)))) (q (q (q (w 0x12543ee441f8406 0x9c20e44919032 0x10741ab85ff8056 0x1bca1abc0f310be) (w 0x1bea308c7cf02ca 0x58c38e462382ca 0x193e4428abc8c8b 0x1bda311c6230fe5)) (q (w 0x39e073871502be 0x18fe10181990c7d 0x2ba2367c39f0d9d 0x18b436746db873e) (w 0x2e443fa46cf8736 0x1e265fd8a088ee3 0x12d23fdc3811355 0xd3c07243d787ae))) (q (q (w 0xd3e32287f281cb 0x36e06480db0201 0x23d2322c54f0a49 0x10d444847fd866a) (w 0x1b5c0ae873c9017 0x456101899d022a 0x1b9236bc4b90ff5 0x5540ac8707099e)) (q (w 0x48450384f6904b 0x13de41287030d1a 0x3c40a78089074d 0x13de49c849909ee) (w 0x15aa306c60d0fb9 0x664376456b878a 0x6044e446f98df2 0x137624e84dc904b)))))) (q (q (q (q (q (w 0xd2a045c1af0115 0x1274438434b8cc6 0x12d2415c11b1053 0x694275482f8872) (w 0xd440d784ec834b 0x13ae3b887f8835f 0x1dc6200840713ad 0x15fa419c203133d)) (q (w 0x1dc45db48398a22 0x3b40b9477193ae 0x12a215fc2bf1702 0x80c25244a98406) (w 0x117e101845e894b 0x1182253c203094d 0x80c42e44618406 0xebe10183ae909b))) (q (q (w 0xeb21d8c2030761 0x80c1d943ad8406 0x217610188d28767 0x2202431c2031339) (w 0x80c4c748718406 0x18be101862e90ef 0x270a36ec2030db9 0x80c37048818406)) (q (w 0x17de10185f68dc3 0x27422a4c2030a91 0x80c2c6488f8406 0x222610188888b1b) (w 0x280a255c2030955 0x80c02448938406 0x22ee1018a328093 0x2d02420c2031081)))) (q (q (q (w 0x80c42548d38406 0x210e10188429097 0x20fa46dc2031525 0x80c41e483f8406) (w 0x23ae1018b78907b 0x31b236ac2030da9 0x80c41d48f38406 0x23d61018cd69077)) (q (w 0x284247dc2031269 0x80c32348fd8406 0x20c610188308c8f 0x7d210cc2030431) (w 0x80c33741f58406 0x226e101889a8cdf 0x28aa345c2030d15 0x80c22e49058406))) (q (q (w 0x33610180cc88bb 0x33c21fcc20307f1 0x80c502490b8406 0x24d61018bac9267) (w 0x2712310c2030c41 0x80c006493b8406 0x25e1018096801b 0x67249fc2031315)) (q (w 0x80c094419d8406 0x80e10182168253 0x3324282855b18dd 0x31fc4a34217923e) (w 0x5d4013824e928f 0x2d924a4c28f056a 0x318c4574951804e 0x255634186e0915f))))) (q (q (q (q (w 0x1fc040824b0091 0x92c01481b892c3 0xf3c2bd88f68373 0x924570824a8af7) (w 0x25a61c087e692c7 0x15e42bb821f154d 0xf1e01383c692e7 0x19aa4bac5cf16bd)) (q (w 0xec24bdc4250852 0x21c050497d8686 0xb9e1e782e69307 0xf3e1288b9d0091) (w 0x2c024c5c325192e 0x27840d284470e52 0x18462b8b5c834b 0x8bc46789511292))) (q (q (w 0x2e7415c8aa10446 0x12d2030c1ad1602 0x119c25344478502 0x2c4c2894729876e) (w 0x25465e58cc89293 0x2b9a4c7c1c10475 0x16944f449978ab6 0x27fc11789ac933b)) (q (w 0x67e002819e845f 0x208a2a9c553123d 0x2a9a4cfc1e5150a 0x263c65e49c38396) (w 0x271632189e4931f 0x40625888df0201 0x237e09085d11555 0x22024e4c3a10a69)))) (q (q (q (w 0x245fe48a39146 0x279632e862e93a3 0x325a500c1e5111d 0xa3c0b84a038616) (w 0x281615e82bb0356 0x2a508c5d11561 0x24ae0fd892b125a 0x17445658a451421)) (q (w 0x253433983ae9423 0x253633b8a968ce7 0x30821c3c39b070d 0x922005c00b000e) (w 0x24745b841b98372 0x247624184b28737 0x1bfa241c483139d 0x27ac1d749cf84ae))) (q (q (w 0x12c24f5c4b3076a 0xf5c5134a13890e 0x28ae5e785c0944b 0x22145134a3393d2) (w 0xfae5db83ea944f 0x2efc51ac5a50cf9 0x48423a4a4d8ab6 0x293e2a7836688eb)) (q (w 0x23de297839911ed 0xf843e680f30831 0x29661338b5094ab 0x246c36782250be1) (w 0x16ac26c46cf8ab6 0x16ae25d86dd0d2e 0x164452ec6bf0db9 0xc4c52c89db04f2))))))))) (q (q (q (q (q (q (q (q (w 0x1b3c3eb84bb0b56 0x1724277850f0682 0x2a7464187d50fa6 0x12fc2d28597143a) (w 0x236a2d5ca7f0b8a 0x17343eb84bb14aa 0x17142cb85ab0bf2 0x1f322d5ca7f0faa)) (q (w 0x16542cb83e11466 0x12ec36e86bf0b22 0x17343d387d70506 0x276e3ea85f90b9e) (w 0x1afc1418a2f0b21 0x28be2d587910dba 0x118c2f28a3f107d 0xc4c50e8c829467))) (q (q (w 0x179c6234a3f8be2 0x1a8c4ed8a3f0a72 0x169c51787a71102 0x1afc2cb859104f2) (w 0x16ac3c88a7f0dba 0x14443088a32947f 0x22e464189410f9e 0x17a42f285a714b2)) (q (w 0x259c26c45e58f9a 0x1f542f28779190a 0x1e9c36e869713b6 0x16ac3c88a7f145e) (w 0x1f5425d85c5147e 0xe1c3c545e594fe 0x276c2a7852f00ce 0x246c53f85ab0f22)))) (q (q (q (w 0x20c22f4c5e50fae 0x2a7c44382510c22 0x320c288883916ea 0xe1c2f882f7044a) (w 0x19c2f485a70b4a 0x276c3e9891b0a5e 0x153c53f85ab0f22 0x29fc25f85e50fae)) (q (w 0x16ae24d8a248a5f 0x17962bc841f0d61 0xda64f3836909c9 0x346448804101a1) (w 0x216a2f4c2630aed 0xeba308c5f70c16 0x1824440477992d2 0x1e2e046824a8c13))) (q (q (w 0x1f9c3f683810ce5 0x17da339c5d10b9e 0x216e1d787d38cee 0x24b413b862d06fa) (w 0x21e404881fd13f6 0x24b601d811f0242 0xc9404c812708bd 0x19d432e861d0d02)) (q (w 0x1f9c1c083af0cf6 0x19cc04a810b125a 0x1cc465787e9078a 0x124565803b0236) (w 0x180431b81ef047a 0xbdc14d821d0392 0x187419280990136 0x1d543f0865d0c86))))) (q (q (q (q (w 0xf14339856905aa 0xe043f383830076 0x1ac5018822824f 0x5e431486170d52) (w 0x72c04c82210536 0x20dc32a83250c36 0x22fc3bd8be30c82 0x1aec59a85770a72)) (q (w 0x19cc3aa87e1024e 0xdfc1be803b078a 0x1ae1c087e70706 0x37443c8a4511bd) (w 0x26446598b5b0296 0x1c4c3ef811b0936 0x5640af81650e62 0x19cc1c087e700d6))) (q (q (w 0x216a035c03b078a 0x28b44544099878a 0x33341248ae309be 0x111c0f6412783fa) (w 0x26ba0e4c3db0936 0x22dc43c41ef8936 0x7bc0008be91986 0x133c43c421d8fc6)) (q (w 0x1f7c24d899117d2 0xec0aa815d0e26 0x2c744ae87688443 0x281c59c89d519a2) (w 0xec3f1849b03de 0x17da1bfc2210e62 0x46c1bf438392da 0xdfe11087310076)))) (q (q (q (w 0x21e45ef830d1255 0x17e40a38cdb01ba 0x87408d8cad011a 0xdfc3ef81630e26) (w 0x1f8c01d82210e62 0x1bd40b287de8443 0x46c01d430d8442 0x117e5e282a686ff)) (q (w 0x133e5868abd1779 0x1fa4035c06b0131 0x1dec3e68257099e 0x126c56b8caf00fe) (w 0x57c0ac87130e62 0x88437a830d0076 0x96c03540998fc6 0x32b43bd87cd0102))) (q (q (w 0x133c3f489af0dea 0x2d6c00b406b8fc6 0x95c17b88708443 0x3ec4978463026a) (w 0x1f7c3bd80990842 0x32b410e86f500d6 0x52c06e887900aa 0x4d6110814d116e)) (q (w 0xbdc01a8be51695 0x197430e83250136 0x11a43f6403584ae 0x96e231813b062a) (w 0x26425380350d1d 0x1f341e1813504b6 0x1fc43c805500be 0x52c0a686f501ba)))))) (q (q (q (q (q (w 0x88445b821d16b6 0x1ac3ef8cad0ef6 0xc44174403586fe 0x4d63f181ee80d7) (w 0x32408484211081 0x68c1da81fb10f2 0x1f7c04c80a90496 0x465a8017007e)) (q (w 0x1612054c183026a 0x32409b41358a12 0x87404680a8826f 0x51a054c017006a) (w 0x23408e8cdb0166 0xd408d821d0bf2 0x1ae00b80a900d6 0x18d452c40a98e26))) (q (q (w 0x47635285f68167 0x68e29d841f1399 0x2d5c5f487570299 0x87620f868683df) (w 0x2110c6490c5d 0xbdc1fc425b8936 0x96c2fd42e98132 0x1e4c2e782c50e26)) (q (w 0x96c01a430d802e 0x280c16287310e26 0x18bc32e877b0132 0xdfe3c9830d0fda) (w 0x2a639882c50151 0x185e3c9809910ba 0x187666f81e91121 0x22a2314c3c10951)))) (q (q (q (w 0x12fc4f085c51366 0x17222b3c5d10ace 0x9240dc853109be 0x60450d822b0466) (w 0x17440fe8567030e 0x228400b837f0ad2 0xc744b3857486ff 0x14ec2e285970bb6)) (q (w 0x1ac4450837f0fce 0xdfe3f6841f0da2 0x1084225868b0fbd 0x228404c87ed06fe) (w 0x1a1c3c982c50e26 0x1ac06a437f883e 0x1f7c25288770dea 0x137e04c84210896))) (q (q (w 0x1f7c23586130f99 0x107c34380990acf 0x34467a46378e62 0x34654e85c50b4a) (w 0x1f34320c4ef19a5 0x344339c6f50b92 0x137c35887e30c6e 0x1c4c20f868706fe)) (q (w 0x3464508793058a 0x137c068806b0ce5 0x1c4c20f86870d62 0x1ae3c988a1058a) (w 0x159a068c49b0c39 0x27e21bfc0990936 0xbdc41844df84c6 0xc3c4d98c588acf))))) (q (q (q (q (w 0xb1c3c946378b9e 0x19d60fe891a8ce7 0x14e45d586930b01 0x1a060ed81f10a46) (w 0x179c349cc8b0e25 0x258c2c082c50ab2 0x1f8c3c9868115ca 0x17dc35280170b9e)) (q (w 0x1a4a2f3c06b0fd2 0x2eac16285590afa 0x12ec2f38ccd0b4e 0x1f8c3c980170fca) (w 0x179e03587e90fce 0x2eec28280b31611 0x19d433987eb0bce 0x1ac3f480170b9e))) (q (q (w 0x1fa45ac87ea8167 0x33e22f3c67300d6 0x26cc2be85cb14fa 0x1f8c2e8839d0a62) (w 0xac430f45cb999a 0x1db42c886a10ceb 0x20c434c86bf0586 0x1f9c25d85f70dba)) (q (w 0x1f9404c87550fc2 0x1a040fe85ca8d03 0x1a063f587e904a2 0xed41be885b0f99) (w 0x161403f85d10a6e 0x6e44b1824b17b6 0x1a4e03587e9002e 0x5e430183850f99)))) (q (q (q (w 0x7c0ca8543050a 0xa5426c85230b22 0x1a6435286bf09ae 0x17dc36e84ef1152) (w 0x2d545ed84bb03ea 0x76c0fe81f10fce 0x1d543f086810d26 0x1fa400b87930f7a)) (q (w 0x1f9405987ed00d6 0x7e33987eb0bce 0x181c33583450f99 0x148c0ca85430a82) (w 0x1a6435284d709b2 0x2d5425d85f709de 0x76c0fe81f10fce 0x1d543f080170d26))) (q (q (w 0x1ac3f487930f7a 0x1fac2cf85a10fca 0x148a0cac7ed0b32 0x17dc41886a50bae) (w 0x76c0fe87e70976 0x148a0f8c7e50132 0xb0c2eb852100a6 0x12ec2fb88310d4a)) (q (w 0x9440f885cb0fce 0x16642d087eb032a 0x1fb42f387e5003e 0x1e4c04c87e10166) (w 0x1ac3f4801705aa 0x3324450401f846e 0x12fc09385d11366 0x12f40fe806b0fd2))))))) (q (q (q (q (q (q (w 0x228200fc017003e 0x219c1cc89a913c2 0x18dc4ba88a90a12 0x174429a84bf0fc6) (w 0x1fa425e854f002e 0x169c450405380d6 0x1fa42a78c591152 0x2782059c01700d6)) (q (w 0x17442f88b53105a 0x142443381830a9e 0x1f32093c4bd097e 0x1bd409382f70c7a) (w 0x49e3f1809904e2 0x5c454830f0165 0x2cc0938ce48167 0x1ac3f4801f0ef6))) (q (q (w 0x14c0fc81db097e 0x29fa029c4bd002e 0x1fac093ccc91536 0x12fc03587e90ce6) (w 0x1414063419580a6 0x14c25f806b0fd2 0x6540c3818304e6 0x1fb20f8c8a1003e)) (q (w 0x7c60f880530c2e 0x14140f88251018d 0x14c0ca81871142 0x14e03587e9097e) (w 0x2a63c9847d0151 0x2a43f682ad1141 0xf6c3ef87e3110e 0x20fc210806b0fd2)))) (q (q (q (w 0x1fa41ed87df1082 0x2a61da809900d6 0x18fc12084e90fc9 0x174429b857b03b6) (w 0x1bd404083810fce 0x520cac37d0f9a 0x185412b82c3058a 0xfdc1c6835d0cd6)) (q (w 0x6543ef883f1082 0x2041d783b10686 0x190c33c80a90dea 0x18bc37086190d0e) (w 0x1f8400b87cd083e 0x1fa43c980990f7a 0x14c00f877b00d6 0x7540594015876a))) (q (q (w 0x246c0c8886703f2 0x14c03587e9002e 0x2ce206823c8153 0x34c38980390065) (w 0xa1443c82b3058a 0x94c37a88ff015a 0x20c042808104aa 0xa5411d84d900fe)) (q (w 0x66431f8353036a 0x2324282850f1152 0x13bc33987eb0a22 0x190c03587e90f26) (w 0x17dc34c862f0c92 0xce00f877b0f9a 0x944041c6170165 0x8040fc80330b0a))))) (q (q (q (q (w 0x1ac3f4801703b6 0x18bc32180a90fda 0x543e6801f0ef6 0x7c041877a815b) (w 0x246402d80a68107 0x95c2c286f50066 0x2a43f6808304a2 0x7c3bd862f0c86)) (q (w 0x1fa459d80150f9a 0x14c056853700d6 0x177a019c0170ba2 0xebc3348391063a) (w 0x107c36882391582 0x226a02dc6e10cf2 0xd1402d8617081a 0xd0414a84db07de))) (q (q (w 0x232428788a90332 0x13bc33987eb0a22 0x1e4c3de87550fc2 0x1a6403587e90fc6) (w 0x1fb400f877b0bee 0x1c4c4f9803480b7 0xbdc16280358306 0x217441882730e62)) (q (w 0x16c2c282510c2e 0x1fb43c980990066 0x543e6801f0152 0xe7403587e91676) (w 0x14c429c853706fa 0x5c2e88053015a 0xd5446488a08067 0x7c186405389de)))) (q (q (q (w 0x1ac029879280b7 0x7c2fb86990ef6 0xb140ed803480a7 0x20c139873105ee) (w 0x94430b885d1062 0x1d942bf85850aba 0x190c02d87ed00a6 0x1f3401987e70c5e)) (q (w 0x1fa43c98099002e 0x5600a801f00d6 0xe0a00bc41f0d8d 0x1ba4177401f8702) (w 0xe04230403385e2 0x14e45185de806b 0x16e1de83b90cd5 0x2412035c47d107d))) (q (q (w 0x20c2041c10f05fa 0xbf441840a984c6 0xc0c47940ad82b2 0x656514814a8167) (w 0x19420dac46b10c5 0xbfc02941f18122 0x7d62cc86d480a7 0x12644ec84370ee1)) (q (w 0x2064239873a83fb 0x47608e8526852b 0x8fc156c6430c5d 0x237c1008a46861b) (w 0x6042ad88e4861f 0xdf6141888e86a7 0x2b8a11dc2590475 0x14843e2426b84d6)))))) (q (q (q (q (q (w 0x144a1c1c329065a 0xc54441438586ee 0x13a61288ce4871b 0x1f72100c201169d) (w 0xa02284c7f9167a 0xddc5904281905a 0xa2c2838513066e 0x92413386cc866f)) (q (w 0x31820d0c28b0342 0x10dc2e2867f178e 0x1b3419b88af00c2 0x7ec47381a10516) (w 0x23843f84061856a 0xe661cc89c8866f 0x161a289c0ef17dd 0x238c021855907a6))) (q (q (w 0x10e0ec837901fa 0x2cea07ec1fb0341 0x2cc439d41a18ba2 0xc44039889c83b3) (w 0x144c09080df051e 0x239c28385110d9a 0x1ae443140738516 0x1ad42fc89790fbe)) (q (w 0x3cc09080df05e6 0x260c10985828623 0x110418882330456 0x7dc00180df14ea) (w 0x141c28886cd0a26 0x1cc210828b11ce 0x26412b885c8467 0x1dec37a87ed0e62)))) (q (q (q (w 0xbca188c451140e 0x8cc02a8231185e 0x48406f80730622 0x3cc15a80fd0a1e) (w 0x1444366851303ee 0x1ce14588e70a0e 0x1afc4648b310fcd 0x1cc2e285970dba)) (q (w 0x12fc36681f70342 0x9e428381270a22 0x3cc47385690516 0x26419240738a26) (w 0xbcc17b841f0caa 0x1f32093c5cf01e6 0x18bc321823d081a 0x9c409381db0ef6))) (q (q (w 0x28742e1804304a2 0x48403984750a22 0xad447380fd01e6 0x2cfa021c5130006) (w 0x1284039c7f509d6 0x1ac42ea884b1266 0xba402440fd883e 0x1bda0d0c7e9024f)) (q (w 0x251459a85790782 0x75435880a10f9a 0x12420f84ef14ea 0x1f32050c7e917ba) (w 0x45442a825917c2 0x2274050877b0fbe 0x17e40d082f300b2 0x24fc3f440598006))))) (q (q (q (q (w 0x2863ef87cd0132 0x3f43f6805908e9 0x171402484ef0b2e 0x10843f387e917ba) (w 0x17e40a2892b0142 0x16609080df01e6 0x1f9c3f6866700e5 0x2f742e784ef0fd2)) (q (w 0x107c35887cd0bf6 0x37c07980a10092 0xa2c289804300b2 0xa3c02c88b3051e) (w 0x144c09080430516 0x133422885c680b3 0x16419c84d1067e 0x141a02cc0df01e6))) (q (q (w 0x182050c49b1162 0x7ec12381d508ea 0x144c0908a07056a 0x250c418406191ce) (w 0x204030877a81fb 0x1ac436c83af00fe 0x1bd41c08cd3078a 0x13bc3f387e90f9a)) (q (w 0xa2c02c8a070142 0x144c09080f30086 0x1744093820080b3 0xad402c896b0fd2) (w 0x10e28980f30086 0x1664bf8bd30b89 0x1863258c190fe9 0x286001806f14ad)))) (q (q (q (w 0x270a08ac3c50761 0x25dc228412786c6 0x29fc4d6840911da 0x17220a2cbf71992) (w 0x13844f841a192ba 0xae402182bc83ab 0x8c612c83fa83f7 0xe32119c33b0c09)) (q (w 0x17345d842478b9e 0x8062e88200851f 0xf5a15ac49d16ed 0x121c25942b98936) (w 0xc4624d898685d3 0x39219fc49d06fd 0x2409e40e5866a 0x7be43981ee827b))) (q (q (w 0x282140cbf70501 0x125c2b240a18302 0xdfe24b851486f3 0xdba1b3c8ad06cd) (w 0xcd436d436f893a 0xf5e2e68a20871b 0x257a1fdc16b0d11 0x48449544098932)) (q (w 0xc3e004830e881b 0x4a2220c215133d 0x126c509412982ba 0xba624d82e889a3) (w 0x392006c5b30019 0x173436740e58672 0xcf619e838c8673 0xd5a10bc187042d)))))))) (q (q (q (q (q (q (q (w 0x3b40cf4357893a 0x67e2e68a4e81db 0x10321c6c49b19a1 0x1744187440d811e) (w 0x11162568444861f 0x1362256c4990ee1 0x43c39944e1898a 0x11c4237866889d7)) (q (w 0x7561b681d488df 0xaf21b6c0810df9 0x2c52238c2bb160e 0x2aea289c6f71042) (w 0xe142e145158306 0x14c612b86f6870b 0x1eaa29bc49d16d1 0xc8c2bf45419862))) (q (q (w 0xe742a888f70b06 0x1c3416987b68647 0x13b4016841a873b 0x734412402d86a2) (w 0x2f24284441b8366 0xf5a284c7dd103a 0x24fc40d43238646 0x87610e845c8abb)) (q (w 0x1f7222ec2691729 0xc2c3dc456588d2 0x8a2bdc8d10e5a 0x161e2bc85750782) (w 0x12be1bf8435095d 0x28e224bc497099d 0x1bda2cfc407105a 0x171e453873302b2)))) (q (q (q (w 0x20e22e5c3c10f69 0x2e9c3d045d78aa2 0x32da2f3c79f0f36 0x180e25284a90776) (w 0xb74027820f07f5 0xd8431843fb85be 0x284c4c3895686c3 0x256c6674605890e)) (q (w 0xde230ac9d50812 0x29fa1bcc57f0bc6 0x12522bfc5050b3e 0xe041d745e392aa) (w 0x14d61c385348c2f 0x1f5a30cc2fd0e5d 0x95c056463183ca 0x199e35285208c7b))) (q (q (w 0x15da2f4c3c50bd1 0xd2426b467384b2 0x19fe5ff84ec8693 0x15763ed855d0fed) (w 0x1c8437f861d0fed 0x201c0aa815902ba 0x1a0612d8b5a8c3b 0x2343fb81650dfd)) (q (w 0x1a260a581470936 0x2fc2349cc050fd5 0x1ae6431884108d6 0x148235dc2d30e05) (w 0x13621c5c38b0726 0x26b226cc1cb0382 0x1c52366c91f0742 0x1cca367c70302ba))))) (q (q (q (q (w 0x1b56367816302aa 0x1b663d984bb0f61 0x236dcb8f0f39 0x79442746e98372) (w 0x2d1406b8ab28eaf 0x1d9660986331592 0x3cc3b6c49d0295 0x153c52083d68ef7)) (q (w 0xd1c33047e38b9a 0xf9c1f18c2d009e 0x12541d9838b06b6 0xe0430b89a10976) (w 0x1a0c2fb86a50cee 0x734644435b8dc2 0xdea0e6cb27123e 0x67c43341d783ae))) (q (q (w 0xe2e5fc824c86f7 0x5861e181611081 0x1fd43f9833715ed 0x1fd432387f88cc3) (w 0x126441748078f56 0x20fc2b780529043 0x184442048239176 0xa5c089461184b2)) (q (w 0xa5e25e88688227 0x124a412c4990961 0x45c34844938232 0x20430b482f8232) (w 0x25942658b26906f 0x216e21f86709073 0x2346618bd7029d 0x2d7401782bc90f3)))) (q (q (q (w 0x2fea017cbff0cfe 0x12743be467f8936 0x194624e86508efb 0x220e112863512c5) (w 0x5ac0b78c2d0ec5 0x1fcc2f187ce82df 0x148c2c588d2911f 0x68c2fb86a50a76)) (q (w 0xd8c506458b85fe 0x15d416183910b16 0xff42fb860b11fa 0x14ec02982ff0346) (w 0x147c1d687da86c7 0x115c4d5451f8cf2 0x19ac1af851f0b2a 0x1a9437088050f92))) (q (q (w 0xff444086bd0bee 0x14ec02982ff0346 0x12ec553451f8f6e 0x15c428f833111ae) (w 0x268c02985f70d4a 0x1dac12f87b70a76 0x1f6a12fc80504c2 0xa0c12f884b00b6)) (q (w 0x1dac1b1858b1346 0x68c1fe88050f92 0x205c29d805305fe 0xea12fc2c10f6e) (w 0x3a434980c50a6e 0x92c0d5808f0d22 0x76c128878b0492 0x1db401d40c59222)))))) (q (q (q (q (q (w 0x9240c782b301a6 0x19243d082510216 0x43c39f42498c5e 0x98624e803a8497) (w 0x244408586ff0c66 0x59465087f68663 0x35c39043639062 0x1a44418868902be)) (q (w 0xd8e1b18091011e 0xcc41b180c50491 0xb6c085891103b6 0x158a062c7b705b2) (w 0x2e64302848100ee 0x121c24d84b313aa 0x11941dd866a80ef 0x1ca44bd88631082))) (q (q (w 0x26a124c6e110fe 0x58437080f90c36 0x2041e1825702c6 0x3e622384b28137) (w 0x24ec035862506c1 0x2142035c47d0dc2 0x90c5aa42d98726 0x67e322819e85b7)) (q (w 0x862198c0df1601 0x1414665421982ba 0x6460cf819086c7 0x199413f83e50b29) (w 0xe5435386a90bfa 0x86c0e3856d0a9a 0x19bc1af804d0036 0x18bc3218bed0482)))) (q (q (q (w 0x220435e85f70d32 0x13625d811d071e 0x1c643c38c031079 0x10bc21a84210e42) (w 0x12ba0cfc4370e36 0x1c7c4bb833d0aa2 0x256c21b8499033e 0x16f20cfc42f0e32)) (q (w 0x1e1c3918599002e 0x10dc39084350842 0x10bc4ad823309de 0x197c53440178e32) (w 0x87c27e860107c6 0x11b461a42338b32 0x1c1414d823303ea 0x1b7435f87170e1e))) (q (q (w 0x44a119c4fb0396 0x11b42a384fd0cd2 0x1c1411985dd0bb6 0x1b442cc87170e1e) (w 0x72c36e86bf083e 0x107c36385bd09f6 0x256c1c484210b32 0x67c26985190e32)) (q (w 0x5c38f84370e42 0x5c3c38722802f 0x10d438c8437085e 0x104c5e68ada802f) (w 0x16f427784e50686 0x16641c0841f0d8e 0x22e42e784bd0e46 0x1c7421b87210842))))) (q (q (q (q (w 0x2532089c711002e 0x21140cfc5f70686 0x1c7a119c569078a 0x1b9425e823314b6) (w 0x10dc4ad84991336 0x224400b87110e3a 0x296a13fc4350e32 0x2cc381433d8e32)) (q (w 0x1c6419e8463157a 0x1c3421b8721086a 0x2ce13f87230226 0x17dc11986a50dad) (w 0x222438186150dca 0x1c8c059871f0a76 0x44c386838104fe 0x10dc21a84990e32))) (q (q (w 0x2ce38880170e3a 0x22442e784450965 0x126441e85990e46 0x1c7c38c84350842) (w 0x2cc38d84370e42 0x14fc0f085228227 0x27741a2866b0c0e 0xa7c26c859b0d4a)) (q (w 0x1b7441e85f70d2e 0x1c7c25d81130e1a 0x108438b870f0e0a 0x1c7438c895b0712) (w 0x2cc38d8711002e 0x199a089c4370e42 0x17dc29c84bb0702 0x10d438e871b06fe)))) (q (q (q (w 0x44c4bb80b30e22 0x10dc00b8719085e 0x2ce2cc8720802f 0x1774185864f0e05) (w 0x5c24c871908c6 0x107c36884b10e46 0x1c8c05980170932 0x44e00b88248167)) (q (w 0x5c0898a810959 0x126425a41138166 0x9fe3e98a968467 0x5c0898a7f0165) (w 0x5c24c8719144e 0x44e51188fc8167 0x2d243728a8f1801 0x1c74089825104c6))) (q (q (w 0x126445885450e46 0x44e059871f002e 0xa7e54784990295 0x12643b48059134d) (w 0xcf6547811f056a 0x52a1bfc89b0e35 0xcf65478499067a 0x29221bfc37f0e15)) (q (w 0x63c2f284ef172e 0x1c441e2837f061a 0x52c03f805f01e6 0x1c2412c8499029a) (w 0x24059871f0226 0xcf40908a070dca 0xc3617e890a8227 0x328408581190e06))))))) (q (q (q (q (w 0x30a4089870d0e16 0xb8c08a41138932 0x225433b84ef047e 0x226c38d85f70bca) (w 0x250c1e286cb0e16 0x17437287110e12 0x44c03f8087011e 0x44e059871f0932)) (q (w 0x30c20c4115853e 0x2a3c0a7429f8e0e 0xa7a171c4990226 0x2a3c08a82e30bfe) (w 0x44e00b84990226 0x1fea08ac2ff1461 0x297c1ef429f8976 0x114a171c39f0932))) (q (q (w 0x17342a78a4b1312 0x46408b8172867b 0x183c18f88c086ff 0x119c455431f8c5e) (w 0x1274389438988ca 0x330c3be8706873f 0x1c4c1cf83df8946 0x2bc21f1c0e70d9e)) (q (w 0xc5608d83150b9e 0x296a1f2c67b0761 0xff624d8a271016 0x2c3451388911765) (w 0x32742bf84ac888b 0xbd40128044888f 0x1062022c417020a 0x126463d4105893a)))) (q (q (q (w 0x160c292836685eb 0x105e49384e686cf 0x126c4fb819b0325 0xc0413e82de8327) (w 0x9f651b88168337 0xd1c33289c704fd 0x4740f5863b0c72 0x7ae36e86970702)) (q (w 0x2a180c4390ed1 0xfea005c26904ca 0x9960e282830582 0x32121a3c267186d) (w 0x1f621fdc6f90102 0x1734595436d86da 0x140410a884e88a7 0xd94334869f02f2))) (q (q (w 0x22543398579072e 0x20143e4876b0c16 0x215c3da421584b2 0x11b624e841c872f) (w 0x194223ec0e90579 0x323433044818122 0x1366234883e895f 0xc6a272c4730bc5)) (q (w 0x5fc08d849d1162 0x47c090848102fa 0x173c272888a89f7 0x1a743a985bb0216) (w 0x48424081771706 0x4fd823e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(3,1026919682631073927),(5,8412526042863006523534),(6,8486502173637977514081),(7,657604719695413264),(9,24846642993039092099235815724867576661325478240270),(10,1753270),(11,1013429227599626264),(15,59380809195562),(17,1135039063197065294),(22,8523413694331284504711),(23,9261305974176143990950),(25,75566497648920365718945964),(26,1558304300445851674),(27,1139543212648267957),(29,1753274),(30,972894628037730454),(33,1121499123834839191),(34,4503229787095153311881182464606352),(36,1425454),(38,168798166894700920821188868643951332343842),(41,68726725247035),(44,16711835794),(45,123314603015258981840576578),(48,131956428898385),(53,20771215915279992792381778674554478618),(57,911200040096166724809433808943),(59,626470204061682467768225734801),(65,3959767069),(69,1040428282691068039),(75,74962256289212361784475745),(76,1753121),(77,436892597718556689),(79,114910240563337),(80,6494033120253912924299),(84,62126433763345),(85,136351656935452),(86,32438814482449),(88,1085497268072161446),(89,1085491219684065304),(90,9187505493132354756753),(91,76473708761182573218447534),(92,116560246309013),(94,56826413423925238221193367),(95,999917878962192582),(98,9150639005135377096731),(99,9298280541963551113388),(102,53330273763357),(103,4462655056206179551408873255616652),(104,1139536065151049873),(106,117658213949533),(108,8486502191231237505158),(109,7969961800084342595720),(113,1116992775227015336),(114,999917328266371207),(115,123155504037921),(118,1035949974515802259),(124,1085491220154286256),(126,1080959577744703520),(128,557140121031213908621675118728),(130,118761685926038),(136,14942159969718018203654),(137,123709487775768),(138,14020647011082119643195),(142,58830449360938),(147,36271648864106049949761570),(148,34155844189813467794128925),(149,130872714015405558066536474),(151,594245071879327059109264850984),(154,1085494517749383337),(155,8117274542246364078220),(158,76473192009125538680750227),(159,626472621987072624182892404876),(161,856684733725530249477381898246),(162,9187564043225508741272),(176,436897547668365329),(179,80273610948643),(183,199027308748835),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(191,99515601338502),(198,194620672491619),(200,9335137998015148032176),(201,1139547610225057937),(202,8191174110180952555574),(205,1414162722144362522),(206,544997684231667760),(207,109408588267599),(208,1121523865866739916),(209,563013732679901244),(210,75264155680200296123195561),(215,1040455773166362759),(217,819750800968704134),(218,53332219789341),(219,1035923583082487942),(220,8486322025807343861928),(221,1035927981531652230),(222,968374536943911051),(223,8892393620597372199057),(225,138555109113911),(228,132506252083345),(230,75264524664630714949877934),(231,1135035756072149085),(234,131957033328807),(235,128102769434758),(236,111834272093205015187308572),(241,11142189231282564972561),(243,2170465435547780508135207559380998),(244,1013431975439179921),(245,9774940824157369107820706218047308518519583424522),(246,132506252443793),(247,999901931882291342),(248,122060220522631),(250,68727597793372),(253,136901748514982),(254,9187514500331140153544),(256,129205234262155),(257,74961887318280648151580769),(258,1053944579064430763),(259,1053937981860438154),(260,1053944578930204810),(261,1053944579064422538),(265,123159598211216),(266,4739245934736455067874795538843840301515530280),(267,1121528813869990061),(268,6510215197),(270,9150666008039900545056),(272,311),(275,130872972157213357795311663),(279,1121528813870252205),(280,8855491099951259574315),(281,123709555400912),(285,1360149213027319846),(291,139100771664029),(292,123314123386399516724035609),(293,1116978477548396571),(301,14966702233),(303,74962034730071763123576887),(304,1827002),(306,777458384895057663468616687662),(309,1085494515534741673),(318,9150638968848809320462),(319,58829241442374),(320,132505983983792),(323,136355146809450),(324,76473450479738993235148974),(326,102266863665299),(327,1139544862318485692),(328,12987052816778924777545),(329,102266662445202),(330,1135035759427666013),(331,1053969871657164975),(332,112443752373287389384835154),(334,11585379519488806314010),(335,13356005721448725143631),(336,1139547611030405301),(338,626468388938715869480406302854),(339,67103500510853794400239756),(340,810742502202245148),(342,303),(346,1761463),(348,123709555286161),(351,64986515114354248252702858),(364,2515288693821595278891962281033762),(365,623994626214584597785366323367),(369,8855450586807208124560),(370,15034212448),(371,9335174030110903509197),(372,139103322112157),(378,136904298914000),(384,1117016417210392758),(386,842258351462817825),(390,32439284244506),(391,1058448728984338571),(392,15101296841),(394,139103120613533),(399,32439284277274),(400,5132068672590003842837173687787665),(401,76473782548158868191199412),(408,127005875363993),(409,14794739153262386675778),(411,1053968771675086944),(412,9335137998015013953709),(414,76473708761182572614697112),(415,193529012690973),(419,1085496714558021798),(420,7261360160768999016160686343028808),(421,1751956334972559366),(422,9187519002281500024982),(423,1053965468308422689),(425,9335169526511208628397),(426,13208350699117684908079),(427,8486475169636829028506),(429,264950301936689644872428437518),(432,3166841946426044148030950735705782375495737370),(433,76171514199766513923522731),(435,9335178533710866120880),(436,1044962122311319761),(437,15791237168294584082458),(438,1080943082922696719),(439,968374536876736646),(441,1630361895893065770),(444,9261351021170822717648),(445,76473450479742294387392700),(446,32439284351002),(447,94018781536390),(449,199027308986435),(450,9187577558973267255464),(451,14832722058),(452,14315123814493904764994),(453,614091105974070521880817033358),(454,1026944424595398801),(458,307042983687456028022492430370),(459,1080966175620202557),(460,1126029113486319786),(461,777497072587320667857341505563),(462,136351925338170),(463,14966521880),(467,85772108693537),(468,9150639005135377129515),(470,1504246261309063238),(471,1504246261309063182),(472,1504246261309030414),(473,1504245711217672206),(483,122060220260487),(487,127005874331694),(491,1139543212648317132),(495,8191322728968790089752),(497,123155503128600),(498,1945599024791339022),(500,8191327264458348347539),(501,8486502191785154601160),(504,8486502191233452130438),(508,62126433886240),(509,8486322008206566809615),(510,1139543212178546903),(511,8855450587356694986896),(516,1026944424528707788),(518,9224398960386234507403),(520,76171514195260714602135752),(521,14564253847),(522,1121518367436062921),(523,8560329705972183736494),(525,623994626214580098034163835014),(527,413),(534,297135835857880420980431011864),(544,7383589410300383433029353218596896),(546,9335137994166656286873),(547,75264524615085620819845320),(550,75264524628598619127914653),(551,1117015867454570701),(553,76473819401112416853278888),(554,9150593986187239162008),(556,132506990485703),(557,277331515939561726010775109666),(558,96218610016391),(559,4868328016752475135566624815448204),(560,190221015138330),(566,118761685827734),(567,14942313110799596929053),(568,9298280541413661139094),(570,9335079424828693086347),(571,1139539913509257386),(573,1826894),(574,12282282131),(576,14429839495),(577,9335178537559492665549),(584,12766281934764289785882),(585,999885439006548107),(586,1558304301116940314),(587,8892344075503912853657),(593,122060220276871),(594,1585320401323098144),(595,1585320401323032608),(596,1585320401054597152),(597,616566985867709923647262515232),(598,8486515705333084250312),(599,896344759624742164817232355424),(606,1917155),(607,1884387),(608,76473782579670868758519963),(613,124806650757288),(615,8892357587953001930905),(616,139103322177693),(618,1085494518957547718),(620,68725986951200),(622,118209245290641),(623,13577366650333239713809),(624,1612345298226266150),(626,563008782595235866),(628,9335137998015349202993),(629,1008892084880891931),(635,8302003209903990308897),(636,13208413748962376736809),(637,968377836284272795),(638,1130521716520771739),(639,203424885801010),(641,13282196226605859799080),(643,138555177107636),(644,100954604177827254164750350),(649,6125842350033990642884361899597862),(650,9298280541413661024423),(651,9150666051479267508390),(653,74962256293718157952106630),(658,132506990485680),(663,1139547611097399374),(664,1008885487811043375),(666,9224435015574283960458),(672,1008908581313396769),(674,15772401851),(676,100957333674368742474727496),(677,307042076882487431396084695084),(681,9187564045425672847533),(686,9150666047623862616096),(688,1135039063399415980),(690,138544975421518),(691,12683968544),(693,37783101309053563033591825),(697,9039909001651203514542),(701,138550948626493),(707,911200040096166663786538475568),(710,14021083914122044071965),(711,1035937327380496551),(713,5387097863744825597977),(719,8892375604000712237256),(721,9150422813660022513722),(724,136903694917813),(725,1139536065151565969),(726,9224489064268377325748),(727,136355885252788),(728,138554908508340),(730,8191327264457341984921),(733,102814740168732),(739,123155772473377),(741,8855274878243026100282),(747,9187564045424129581225),(748,517249969260297448407461202620828797698114),(754,62129386946608),(755,911198831170329072692273528880),(756,1657386792527716369),(759,13577884602226021564470),(761,623997044324487282064853745838),(763,424),(769,8276094665860160089353458796740640),(771,15089887040847405711394),(772,7785300018),(773,3481969),(774,138548934721597),(775,3547451),(776,4464621025927287398432),(777,12987016787981905813536),(778,8412728729587934273681),(779,1504261104783187982),(780,85767141957691),(781,3514641),(782,9335169516058465017885),(783,891425031574052344718489354278),(784,106394770402076797124223008),(785,1053965467771551777),(786,3514653),(787,14499591230488700059682),(788,12987016787981637378080),(789,14794739135668052885538),(790,1126029113016328365),(791,432),(792,1053885197717987371),(793,122057535996049),(794,1121528813870096557),(795,1139540460647653546),(798,32438747373585),(799,463901001343385614),(800,1657452763560927249),(801,3547439),(803,563012079788089376),(804,3547447),(805,131951059804241),(806,3416379),(809,80273610948709),(811,1004406083547447435),(812,9335178533709792256157),(814,3547457),(815,3187043),(817,3187015),(818,14647165200672710262850),(820,14942313105852063088706),(821,15052993570294320398402),(822,1035908187906162790),(823,26391433527334),(824,118761685926041),(826,7302553858654636807933865796984872),(827,3481935),(828,3514703),(830,1121528812594897041),(831,123707340333203),(832,100616992145561),(833,3514715),(834,1080944184179867760),(837,1585335794821431328),(838,702641815480746012),(840,1116972981198831736),(843,3449191),(844,3481959),(846,1053922586415644778),(849,3416427),(850,3481963),(853,16644489294),(855,1414199006430904349),(857,1666400589724663858),(858,138553498763357),(859,1139548160517701813),(860,702640713217277984),(861,85772108505116),(863,3449203),(866,1080966725309087856),(868,76473450479738993033724076),(870,1121528813870227632),(873,100065759854608),(874,123155772538913),(876,1053968769124950074),(877,1053968768856514614),(878,420),(879,891353100192605840606174502952),(880,428),(881,15101296856),(884,569520126145240954462455267481),(885,6494033123002691993736),(899,684627416971264024),(915,1139543210835968173),(916,1585320400450592800),(923,127005875126410),(929,136355548889143),(930,4103505916690493054526937070523963172245274690),(932,819735405792378934),(934,837749804301860922),(937,80273610948686),(939,91277847448039477437923375),(941,1008886590141939808),(942,1121528812326428817),(944,842269349196734606),(946,1085489567732277393),(948,16644489368),(952,8486502194534202138824),(954,14899396635),(956,12323479001203898703886),(957,14429905050),(958,14429692051),(959,9187564044322335940742),(960,7545972555182002948027001007145042),(961,1085497266528428177),(962,136904768684149),(964,999917327058444433),(983,837768498281513018),(1001,335),(1009,1139543212648317149),(1022,123160135016604),(1024,1053941280395296874),(1027,76171182081785596146475040),(1029,9335079445721964552407),(1040,123709488234649),(1041,4612194978517769216032),(1043,12322934001327489499206),(1044,14429667481),(1045,118210050629785),(1046,125359158403281),(1047,1116979029653635192),(1048,4026925088),(1049,6174687258),(1050,1026940026482163865),(1051,12322906970383876218897),(1052,75264524642111064458494120),(1053,32989308665882),(1055,53332488618016),(1056,53332220182560),(1057,58830784872486),(1059,8855139800492855271457),(1060,96218408665131),(1061,563012083009781840),(1062,124523824041332732282142752),(1063,11142297321521979711530),(1065,309519165923712734181814820878),(1066,1080949679992873053),(1067,1080949679992578107),(1068,11142315338119512449038),(1069,136903627784345),(1070,68722698223645),(1071,118209782169742),(1072,109962371203209),(1073,53332488683552),(1074,15100723342),(1075,1139543212648366288),(1076,1044962122311065775),(1077,136904768675993),(1078,123709018415257),(1079,3121505),(1080,3579082729847909646368),(1081,14429659278),(1082,1139539913106366621),(1083,12987016787981636993041),(1084,8191322738864730284166),(1085,76473745654666872280039645),(1086,6715272446999947296814),(1087,3514721),(1088,416),(1089,616566985941785177053134708909),(1090,1085491220154351817),(1091,1085492868750647441),(1093,1134987379708313724),(1094,837755852756664378),(1095,1053965464550211610),(1096,1139536065151606984),(1097,100953275899619970961244239),(1098,3481903),(1099,2213825487468333629454),(1100,1004405533523222685),(1101,463901001410535438),(1103,136355549462640),(1106,136354475720800),(1107,85771571437601),(1108,117659825176744),(1109,14315123807345938333762),(1112,16980361403),(1113,122057535996043),(1114,122056126701715),(1115,122058341294227),(1117,68723436552224),(1118,999895334879674507),(1120,1414163272303042586),(1121,2892111),(1122,68010231755555856700014646),(1123,9335174030110500831448),(1124,1121524414682103910),(1125,1139543210634641553),(1126,1044962120432017583),(1127,1040432130981970062),(1129,68723436568618),(1130,1035930179346415677),(1131,1630361895557636173),(1132,1135035759427665981),(1133,7785431122),(1134,16980467934),(1139,2040037),(1140,12550856851),(1141,12323478983611712454670),(1143,1135039063399211180),(1144,1711436585998450748),(1145,68727597662268),(1146,940939006552453628516024803354),(1148,1135037413930401964),(1149,481918149437308975),(1151,29922832695026112912244742),(1152,11142315338119445266446),(1153,995412625906122888),(1155,136355146186807),(1156,84672462856327),(1157,32989308706842),(1158,8633913992245169733770),(1159,16644243511),(1161,13318999609771288756258),(1162,13208332681418425950255),(1163,8892393616199057277072),(1165,1139543212648317098),(1166,1139534415682732237),(1167,1121528814205984944),(1168,8486502191235264340118),(1169,1666385743700254775),(1170,122058072793223),(1172,136355885293748),(1176,8633913992245169840270),(1178,9298276029012973977660),(1179,13429788193594314154028),(1180,14429937811),(1181,563003285641101341),(1182,127006076756137),(1183,508960090113040416),(1186,131951059410991),(1187,8412557571358933221526),(1188,72544146395566073649102998),(1189,8486502191235264069766),(1191,122057267462283),(1192,9187564043223428407462),(1193,1013431976446304467),(1196,15101264077),(1197,1026944424662982860),(1200,792726998207307791),(1201,8597218666330316988586),(1202,1026919682631073959),(1203,16711876713),(1205,129204361674891),(1207,100615717044371),(1208,14899667091),(1209,500915584819723041118006952914951292125218),(1211,1085492869623087313),(1212,122056126636171),(1213,123314123386405014953541657),(1214,1504311682318065678),(1216,999917328065020050),(1218,102266863739049),(1221,11806956639300933353504),(1222,8486340044054479618216),(1223,50180425894264476946820393908281098274),(1225,999917328870744214),(1226,2048215),(1227,1139543210836074669),(1228,122057536020619),(1229,1013431976714674321),(1230,9335174030110903435477),(1232,58830046773327),(1233,15089945614031377539106),(1234,9335178533709792370861),(1235,9187491980683735875734),(1236,9335137998015148269772),(1237,13356005721448725102666),(1239,8412728729584041926801),(1240,8892375597952793968813),(1242,62871522110316104501043340),(1243,1558314197057093658),(1244,9335137991417541386413),(1245,84672462856331),(1246,13577312604388730871887),(1247,9150688564528863936662),(1248,12987052816778052313120),(1249,36271648864101102147436578),(1250,15975704609030874193934),(1253,68725987016736),(1255,1116971880478548015),(1256,96768768565387),(1257,999917878962176135),(1259,8486502191785355919560),(1263,14161469587),(1264,136904701575337),(1265,136351656837136),(1266,321),(1268,1121530463808970968),(1269,100953607972574779276910666),(1270,96723215973965194959642656),(1271,999917878961135687),(1274,122058072866963),(1278,123709958037712),(1279,1121528814205984976),(1280,481917599077490714),(1281,11806479219253095694365),(1282,842273747377504394),(1283,123705394077835),(1284,118209782104209),(1285,1134986277444886544),(1287,12282150963),(1288,8670811987841110982802),(1289,1139534415682797725),(1290,626473226929705890196754301137),(1291,1008927826593251472),(1292,15101264080),(1293,9224218816401273946282),(1294,136905372663977),(1295,203426093613138),(1300,819741454247182390),(1301,75264635318068610969821394),(1306,9335174032310597427345),(1309,66498742345067553988214924),(1310,206716307021912),(1313,7383693401798483610300883088785451),(1316,9224214310052061986962),(1318,76473745654651475627057297),(1320,8892357587953002447060),(1321,1139536064882999453),(1323,53198934853679317580349574),(1325,1085492869623152855),(1326,371),(1327,122060220801225),(1328,1040453574210543817),(1329,9187582063123053093072),(1330,203426094538802),(1334,122056328003723),(1335,8560329705972183711912),(1336,15503646855),(1337,9335043388333347782801),(1339,1085485170021507217),(1340,1121521666105204940),(1341,1044962122311344342),(1342,1121521666105114777),(1343,136905372786904),(1344,136905372664009),(1345,626473226929692370600772370637),(1346,1441220604195110944),(1347,139104932921525),(1349,1139539913106481325),(1350,1139547609687875765),(1351,118207634554904),(1352,247605539200129040543652315146),(1355,1504261104783188038),(1356,138554908508349),(1358,139104932790453),(1360,102266863780006),(1361,122058072858766),(1364,2150183023526277184971203076702218),(1366,9335178537559492362413),(1367,9150404798711757217846),(1370,8302030241399103266870),(1371,1116992771535577142),(1372,208915598639157),(1374,1026944424931295389),(1375,436897546326376477),(1376,14905419600110645796898),(1377,819754099772031030),(1378,6715258910908740976686),(1379,815237854485725320),(1380,132502896590993),(1382,8486322025257252274310),(1383,1139540462862303419),(1384,75264524660127665212891353),(1385,1085463728604979342),(1386,8892389111500186714283),(1387,123707608768654),(1388,842273196279382070),(1390,990895282651816076),(1391,1139533315029967005),(1397,1080963972637270070),(1398,1008925627972501600),(1399,134702389682322),(1401,9335169526511208620205),(1402,1950085030084952078),(1404,9335043392731394293913),(1405,75564763632450092297044119),(1406,8265109701964690702432),(1407,98416425255046),(1408,127005875363990),(1409,788210208669253766),(1410,8523413684433464967302),(1415,69520097640890996886749318),(1416,130874410809569934146134043),(1419,69520097640890996886749327),(1420,127008760782983),(1421,11806479189566281744401),(1423,6493961058811382947976),(1425,12282282122),(1426,8486511180284925698087),(1427,1121528813870399654),(1430,584376614251204040031361687691),(1431,122056327938187),(1433,1121528814205796553),(1434,13577312602188029493265),(1435,1008892086827352125),(1436,122058341326998),(1439,1657386792527921199),(1442,122057535987847),(1443,8707800051580771631158),(1445,56826413423925238221193362),(1446,842269349062525062),(1449,9335169523759611076788),(1451,999901931882307726),(1452,1121528813870399702),(1453,122058072866969),(1454,1040455773099180166),(1457,138548934877277),(1459,1008891537675518010),(1461,9150593952648576835612),(1463,100617059221639),(1465,1008908581582118970),(1466,1139543212648366256),(1469,8302034744999134077076),(1470,788210208736026657),(1471,968374534997622918),(1475,968374534997680271),(1476,138553297805468),(1477,9298172445126060310684),(1478,1711436585662947388),(1481,1040455770549117063),(1484,1026944424327389329),(1485,127008492675210),(1487,136351924568119),(1488,96768768688143),(1489,136351925583930),(1490,67708036959933376402341984),(1491,13577348635934797389872),(1495,72846193360510996046348500),(1498,16644751512),(1500,13355929156955920621615),(1501,1121523315976298665),(1503,9335151509361906786461),(1504,100615112966278),(1505,1117015867252736089),(1506,131955691233424),(1511,8597218688323234226386),(1512,96768768655499),(1514,1035913683047768091),(1523,84122774093878),(1524,122056059527303),(1525,1130521717258764434),(1526,1612347497450889254),(1527,842273747645841542),(1529,14027415690),(1530,74962256293718160435437736),(1533,122058072891539),(1536,123706803404945),(1538,14429905074),(1540,1711436585998180381),(1544,100617059188874),(1545,122057535963281),(1547,136904768463029),(1549,8117414168678488023180),(1550,1121523862846480534),(1551,684627416971264121),(1553,1116991675178483832),(1554,12282282119),(1555,12282192019),(1558,1630361895557521450),(1559,16845586574),(1561,1035946125889290374),(1566,118209782366361),(1570,8412728729038313152669),(1572,8412557571359201657000),(1574,138554908500148),(1577,8412557571358731853959),(1580,1139544861982556347),(1583,16711819465),(1592,127008022913199),(1593,1040455773099319471),(1594,1053969320760500399),(1598,810742502202212376),(1604,75264524642109965081100456),(1606,123152483745867),(1607,8633913996085943459883),(1608,8264843986837359870045),(1610,9150620988537844391975),(1611,1441214007192444960),(1612,9187505493132355174557),(1613,16711950489),(1619,122408351372412926619615298),(1629,122056328028307),(1630,411078048925814595148352666896638757109794),(1631,1914089222441812010),(1632,1040455773099180175),(1633,122056327962763),(1636,136905574195431),(1641,1657386792259280913),(1647,8412728729588269785233),(1653,112443752373287389384572978),(1657,9187564041576979874012),(1661,117657408643153),(1664,131955757424721),(1665,503638508511075218679651362702857299361826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d427e84fb05dd 0x484240811f169a 0x118c4f5875a82eb 0xbbe1c08495136e) (w 0x20ac27dc2c50e0d 0xb0c54844fd8902 0x150c2d08589023a 0x4342ef89a10bba)) (q (w 0x13f4346830b08e6 0x8dc2e7888b05de 0x194c0ba82d5093a 0x1a0c33c841f0da2) (w 0x12043a983810dc2 0x4340b98a48821b 0x43624082af02ea 0x12040868a110d39))) (q (q (w 0x43649c82af02ea 0x24e4177cb7f0e91 0x22ca086c481021a 0x4340ba84fd893a) (w 0xc0c47a82e0821b 0x2b320bac10f08e6 0xb86001808f03fe 0x22f2181c3b5094d)) (q (w 0x4ac34745018232 0x4ae43884a504a2 0x63c127806309f9 0x23c14182210566) (w 0x6bc16287070e1a 0x43407080eb01a6 0x233c0ff8c74835f 0x6b401741ff811e)))) (q (q (q (w 0x17dc25d8cbe805f 0x13f63ea87d70443 0x13f40ed8539003d 0x7e29c81db0a56) (w 0x108427ec3eb13ad 0x7f43f9834f1396 0x44a28fc5f9187a 0xa543f9849705a6)) (q (w 0x147c40b81f508d2 0x173c40c85390bf2 0x125c16481128a3f 0x7d423482950fe6) (w 0x7d62e788190bf2 0xd3a14ac5f909f9 0xa5421089cb087e 0x7d440b81fd0fe6))) (q (q (w 0xbac29c851f0f3a 0xcd400f88190ac2 0x173c47c83a10676 0x7c3f3852b0452) (w 0xb1438e41f58a56 0x3640de80e10f3a 0xc00480630076 0x7c0fa8209040a)) (q (w 0x7e114852b0bf2 0xbe0d682bf005d 0x6f6593824306c5 0x30ba0fac2db09cd) (w 0x2d72031c05f00c6 0x1da40868b57048a 0xbac01781bd0bf2 0x7d42be8b9302e6))))) (q (q (q (q (w 0x158400f84bd040e 0x14ac03182090b9e 0x13c45f6401f8452 0x15dc0938574805f) (w 0x49e41685f480c7 0x1ecc3d883550f19 0x7d62e7803a837b 0x2efa0fec2c50f35)) (q (w 0x58c1f142058abe 0x90e2518ba48453 0x1df42fc80e70452 0x10dc21f82458daa) (w 0x7f60fe871a857f 0xb263d58b7310c5 0x11ac38182c50e55 0xb141ef86e485b7))) (q (q (w 0x1b0467542eb8bf2 0x12ec19982cb069f 0x200c40a87c70e3e 0xa0c17588770796) (w 0x1b8443f85cd0baa 0x21041c886dd0d7e 0xbae210886308ca 0xbac3cf893f0f21)) (q (w 0x108443181fd05b6 0x24fc3d341fd95da 0x7f4175c7b50f56 0x16cc15f85cf056a) (w 0x10840fa843f086e 0x21e413a89b483fb 0xb6c03c82050bf2 0x210443183b50c96)))) (q (q (q (w 0xd0415e824515da 0x14342df841306a2 0x7f427384ed099a 0x10ec21f84370862) (w 0x173425e842103ea 0x7f61418a0083eb 0x50a0cacbe70329 0x1b84341887f0522)) (q (w 0x57421081b4840b 0x10dc18042458e56 0x1152122c2450f2a 0x24fc3cf4275866a) (w 0xafe06886ec8523 0x52122c2450029 0xe8c15342db8872 0x10bc00a43018682))) (q (q (w 0xe46078801486c7 0x126c43283c70029 0xc041228a290722 0x1e6418884b306c6) (w 0xc0616d82450936 0xc044168c990ed1 0x91424d879905b6 0xc0653185f485b7)) (q (w 0x21041da893f168d 0xc4621082db0f2a 0x224439581570f29 0xae21b1c79914a6) (w 0x1cac0a986ed048a 0xd8c0b18795090e 0xafc3ca41538e16 0xae63cc815d02b2)))))) (q (q (q (q (q (w 0x5943ca42bf82a6 0xd8e15f872b090e 0x36c24980e50e91 0x10424e80e1087a) (w 0x28c0368be68083 0x10400a40db8292 0xd8c376879914a6 0x1060a982bf0e56)) (q (w 0x22451481370e91 0x2760a6809d010e 0x274072cbe91451 0x5265f380fe813b) (w 0x28c06d806d025a 0x2240ca406d813a 0x2b0a036c06d010e 0xfc5148a7315f2))) (q (q (w 0x2c7c5f3403f8072 0x23457c81470016 0x2c3758ac2813b 0x50422e8ac70f32) (w 0x4046809d1452 0x344020803f00da 0xae4395400b8f32 0x9142d5400b8016)) (q (w 0x1e6439581570f2a 0x284a04ec00b0e16 0x36e3ca849b05b6 0x274005870b02c6) (w 0x1bb40b280da8017 0x914371409d8016 0x274395815b0f2a 0x2e020800b0dda)))) (q (q (q (w 0x1004020c6710029 0x1e5424d8cdf080e 0x564376879902ba 0x27639581550e16) (w 0x126c04e82db1715 0x2c395815d0f2a 0x274072814c813b 0x21c044874881b7)) (q (w 0x522096c0c901cb 0x36c09680db010e 0x28a445a412d813a 0x4b401c809d01ca) (w 0xb6c371403981b6 0x1bb406dc1650f2a 0xdd408440e58072 0x1e5455e844910da))) (q (q (w 0x1bb404e879902ca 0x36a072c0e50072 0x1bb45f3814b0262 0x36e04e80e50072) (w 0xbfc4798c9b0f41 0x118c0998b4b0f1a 0x1e8c0b287950dc6 0x1bb406480cb0016)) (q (w 0x3940a580fb0072 0x27408c814d00be 0x127400a400b81b6 0x57c376400b8016) (w 0x1c2c04e8799071a 0x1e5201cc2db0016 0x2c385803902c6 0x2af452f80148017))))) (q (q (q (q (w 0x126c25a87990962 0x14142f7403985b6 0x31416e409d89de 0x32e2ad8b328193) (w 0x99c02480811135 0xf640df40db84a2 0x3ee56485c681cb 0x1e0a084c5cf1349)) (q (w 0xd045df85c707a6 0x156c0c481870b5e 0x4c630e873e825b 0xdc455683790be9) (w 0x156c5df831906ee 0x2d4a099c1871252 0x2fa0a0c1870626 0x4fc2448a5308b2))) (q (q (w 0x171c24e88dd0266 0x6240c3826f045a 0x2cb4050413f8ab6 0x61c33880eb02fa) (w 0x84c050c1890302 0x24a420189bf005a 0x10620a3c1870bea 0x10042e3802d0142)) (q (w 0x4b40a384890502 0x17342928353097a 0x2ab409f87270bf2 0xb60c483fd0ab6) (w 0x8d2050c2c70261 0x9bc043806f129e 0xb400a406f8ab6 0xc64050402d855e)))) (q (q (q (w 0x3ec000412d805a 0x894487812d0936 0x1b52016c02d0632 0x18d40c0849b0dd2) (w 0x3ee112822b0632 0x4b6396815d0f55 0xa0c48582890735 0x18bc307812d097e)) (q (w 0xbdc2e38ac90092 0xc4c11283190c6a 0x21ec6794131805a 0xabc07d8131027f) (w 0x5f207dc02d0312 0x1dc2098c8b717d2 0xabc3fe8015106a 0x51c51a85f4828f))) (q (q (w 0x4c4105823500f6 0x247c36a876500de 0x6242e3826f0322 0x1be2ad802d01f6) (w 0x156c526850f01c9 0x5f45a2804880f7 0x4ec08581191402 0x1f448b40e595ba)) (q (w 0x21d431180e5045a 0x10203ec07b0ab6 0x17042cb860907c2 0x122c5298a7d0a1e) (w 0xf8c377828300fa 0x624157816502c6 0x1bc07d807b062a 0x298400a4041805a))))))) (q (q (q (q (q (q (w 0x14bc48b80db0fe2 0x1f42458a5314fa 0x1bdc3d580e70506 0x1bc03d83150082) (w 0x156c07d8189055e 0x317c5994041805a 0x16940c48adf0682 0x1be2ad85f90bda)) (q (w 0x171c246826f1195 0x17c42f685a500de 0xb42ad80410bf2 0x126c09f404181f6) (w 0xb60c4802d0082 0x16944bb8301175d 0x62424d84870bea 0x1fc2020c3190ab6))) (q (q (w 0x190c3d587f30eae 0x124229862f1082 0x26c41da825104ce 0xabc21085bf0602) (w 0x17d42d2802d0302 0xa52037c55b0212 0xabc00a85f914be 0x247c1338c8880f7)) (q (w 0xa5400a407d8302 0x1bc03e807b1666 0x196443a85a5097a 0xc642ad82af0bea) (w 0x32c529406f8082 0x2fa03dc06f0312 0x9fc1a18015093a 0x12fc3f1883f0fe6)))) (q (q (q (w 0x2fe297848908c6 0x18b40d9800317e5 0x99c2f084bd0162 0x247c4f4807d14a6) (w 0xabc03d83b5017e 0x156c01681890302 0x52020c06f0082 0x122c020807b94f2)) (q (w 0x1060c482af00de 0xc6455685cd0265 0x116426a406f8082 0x2c40c48a528163) (w 0xc6455685cd097a 0x243a058c55b0082 0x1bc15780150ce2 0x1040c385af0806))) (q (q (w 0x156c18c80b10bea 0x1edc3ab881080df 0x18bc3218287058e 0x2bcc1a9804904a2) (w 0x50455685cd00de 0x10418c855b055e 0x1be1a1846c8083 0x1fda058c5cf173d)) (q (w 0xb1c05584450432 0x17e40208189055e 0x2c4431740bf921e 0x944133804903fa) (w 0x160c1da80be8197 0x17e42ad80b10196 0xc32058c5cd120e 0x1cec3d980bf821e))))) (q (q (q (q (w 0x32e2e685cf0082 0xdf4352837317a9 0x16fc09340e58bee 0x220c0ed80e50a5e) (w 0x1040c481810372 0x173425e80b100fa 0x16042c180cb055e 0x1a5c1aa40e58ab6)) (q (w 0x1240fe86dd17aa 0x1042c084ef01ca 0x173425e80b100fa 0x39606582af0ab6) (w 0x7945ea81990cdd 0x944133804903fa 0x2c403e804101ca 0xabc2ad85cd097a))) (q (q (w 0x19d467540cb8196 0x18ac30386c10d42 0x1afc072c2c10586 0x1b6436e869701f7) (w 0x32c3d6874b0f62 0x12f405885b300fa 0x17542b485cf0b9a 0x2c62ad820d055e)) (q (w 0x15a43d6874b01c9 0x1afc34b820d0baa 0xac427040cb8dba 0x165c2c8816d01ca) (w 0x15a4065831318b2 0x1a5c2ad820d0baa 0xf5a065c6dd0d7e 0x36c37d41098672)))) (q (q (q (w 0x2c42ad83670cfa 0xc4c62c85a50fae 0x156c06584bb0db2 0x32e25f81090b66) (w 0x36e2ad81411745 0x26841f0885b0029 0x118c162871b0faa 0x1ec44068313159e)) (q (w 0xabc06d81090196 0x1ce2065c4bf0ab6 0x32a06dcbd5061a 0x12ec39d40bf817e) (w 0x165c08481d8824f 0x392084c55b0bda 0x89448d82c7024e 0x2fc39287350212))) (q (q (w 0x1b7434b86bf01b6 0x15a425f80cb0506 0x2c4020820d0baa 0x32e128891e817f) (w 0x2ab42cb84ff00f9 0x229206dc55b0bda 0x17ac23f8463107e 0x16441cc85970682)) (q (w 0x1b7435f84b9097a 0xb1c0624109876a 0xb7429281091236 0x8ac11289971182) (w 0xa0c06d82f70c6a 0x156c0c482af05aa 0x183c05f80b1005a 0xb636e86bf0c5e)))))) (q (q (q (q (q (w 0xdec2f883d50ff9 0x14144ff8635097a 0x1f62ad818900fa 0x1f40a0802d1745) (w 0x1042ad82af017e 0x103c081402d8162 0x1f60758afc8083 0x39c16287890015)) (q (w 0x1cfa058c3e3093a 0x272a05fc6ff02b2 0xb6c3ca84210016 0x1ee3cc807a818b) (w 0x1e643b488350029 0xfc036407b80f6 0xb6c13a82450916 0xf0c3c8403f80f6))) (q (q (w 0x2104000803f0dda 0x1e54005842104ea 0x23aa01fc07b05b6 0xf0c04084a91186) (w 0x1b63b9800b0f22 0x21dc1da85d70f3d 0xc9432d887f0952 0x17c456182f704ae)) (q (w 0x17342aa88750d6e 0x1dcc036848b0016 0x9c4188406d8f46 0x156418083171586) (w 0x2c1e0879f149a 0x122c19a82db0f2a 0x1e441da807b048a 0xfc210806d0dda)))) (q (q (q (w 0x1e5403d87a3048a 0x2c210884105b6 0xfe06282db0f2a 0x28a2036c49d0945) (w 0x9d424e8829168a 0x7c401f40c5889e 0x26643be82ee81b7 0x36e01f824501b6)) (q (w 0x2b145f38a2902a1 0x11444208999168a 0x914005842101b6 0xcec19a82db0f2a) (w 0x36e01f823700f6 0x118c1da8a830f45 0x218c42089cb0f3e 0x36c2fc8791127e))) (q (q (w 0x1e5403d803f018a 0x1084005824505b6 0x2445be875a807f 0xa443ca407b811e) (w 0x23ca062c00b0f22 0x24fc38f40db85fe 0x127419880148213 0x1d6a093c49b0002)) (q (w 0x340a098c00f02ca 0xb143ca413385f6 0x4fe16987ea8277 0x50638a82d30fed) (w 0x1bfa09dc13b0e29 0x1f320a3c6e505a6 0x1f7c38986f50136 0x26e093849b093a))))) (q (q (q (q (w 0x6b424e81ff1645 0x26c024849d002a 0x2a3453b85848137 0x1fa446483b50fda) (w 0x24fc42089cb08c6 0x52601d809910c6 0x54e2108a7f1a01 0x152422b83810f01)) (q (w 0x198c0a9883f09b2 0xccc45586c10cbe 0x1ca40a48429084a 0x1b7433c887f0d7e) (w 0x1ef42d984d30dc2 0x1f3404c87df0fc2 0x155c29a8a8a8293 0x2a7423a88a903f2))) (q (q (w 0x52409f41538076 0x26e24e849b0136 0x5260d481fb1279 0x49c24e809b0e25) (w 0x173c093c5fb0137 0x27e04f810082af 0x6140c581891151 0x239c0714101856a)) (q (w 0x4040c481850316 0x40621c867081c7 0x25c07ac0f516dd 0x34607180d082b3) (w 0x56e37b8a0b094d 0x18520aec8490a4d 0x1444435416d81c6 0x18bc1fd8af48303)))) (q (q (q (w 0x38c1a041858cde 0x62e071895a8313 0x1a0cac0e312ed 0x38c53c400781c6) (w 0x6fe07189a88373 0x29420ecc0e314b5 0x38c50a41f181c6 0x7fe0718a7c83f3)) (q (w 0x2e62105c0e315a1 0x38c624422581c6 0x8d60718c528457 0x337a122c0e30641) (w 0x38c64c426781c6 0xa0607189ae84eb 0x3112148c0e31015 0x38c55e429581c6))) (q (q (w 0xae607188868563 0xe3215fc0e30b55 0x38c20642db81c6 0xc4607184748603) (w 0x1022189c0e3099d 0x38c4b2431581c6 0xcc607189468643 0x68219ac0e30b3d)) (q (w 0x38c05a41a181c6 0xc8e0718322816b 0x20e219cc0e306f5 0x38c1c5433b81c6) (w 0x1de07180768683 0x64a1a9c0e319e5 0x38c0c8419381c6 0xd8e071844c8323)))))))) (q (q (q (q (q (q (q (w 0x7ea071c0e302a5 0xeca0a9c187046a 0x47433c81db1742 0xcb419483270dc2) (w 0xb1c4ff87c8846b 0xeb41c183b50a72 0x1b8444086790d46 0xd9e28c8329064e)) (q (w 0x1eea1b8c2c70f91 0x994542436786ce 0xcb4491437585fe 0x49a1bbca5d0656) (w 0x1f141bb87a50ba2 0xddc3d2436786ce 0xdee34c85f686f3 0x135c277886b0f79))) (q (q (w 0x1f2438786dd0d2e 0xcb419382c7058a 0x24521b3c3670f86 0x18aa1bec32d064e) (w 0x16cc14c86c10586 0x9ec197874f0f82 0xcb436e86bf0b2a 0x77c4d583710656)) (q (w 0xca42fb811d0d4a 0xcbe1b387c7065a 0x1a5c1be81270f85 0xcbc3e285d10dba) (w 0x844554432f8eee 0xcbe197837886e3 0x1f2a1bcca5d0b29 0x76c13483210c6e)))) (q (q (q (w 0x8d40ae89ab0a72 0xcb43e28383023a 0x1bc43b085f70d4a 0xddc3d283ad078a) (w 0x19e41d9807f065e 0xd9c3e387bb0dc2 0x12642a28329064e 0xddc3df87a50f7a)) (q (w 0xca419387bb104e 0x1b8433c83670f8e 0x456210811482bb 0x9e4195832d06f1) (w 0x1e3c3de80f30576 0x174425e415d82ba 0x3c4075888a846b 0xc863be8a0884d3))) (q (q (w 0x86c12c82550729 0xca64cd818a864f 0x107c32a8c97113d 0x99c55a81888657) (w 0xfbc59281e983d2 0x13c402d83c10bde 0x1e5c3cd8607033a 0x70464a8211058e)) (q (w 0x182c11f823d02d2 0xcac14d85f7112a 0x1da4355825904b6 0x7a20e0c15d046e) (w 0xef4334879507de 0x6740bc83b90782 0x1e843cd821f05a2 0x182c3a387970bce))))) (q (q (q (q (w 0x96c14d82590bee 0x6760ae82370ed2 0x280c3db8ad70155 0x1da4068881f0c8e) (w 0x184c1fb821481a3 0x344452855d0782 0x278c0ce82c70586 0xa6c0e0807f0102)) (q (w 0x1954370887f0bee 0x227c355832b083e 0x924167860681a3 0x1f8c01b419d82ba) (w 0x7061628714806f 0x12841c4835d04fd 0x7440fd41e982ba 0xdc19141d18b92))) (q (q (w 0x8561568858806f 0x185c40a4249902a 0x25bc45a425b8fb2 0xe5c48542ad81ae) (w 0x45c3da82ad0f3e 0x1445a810b0d8a 0xab424e87e8855b 0x215442384a4855b)) (q (w 0x43c507883a8647 0xb5439e83970657 0xcbe165819c865b 0xcb21b3c77d0fd1) (w 0x1c7a196c36701d2 0xcb43cf82ad058a 0xab449c87b4855b 0x12640b642ad8fd2)))) (q (q (q (w 0x126c48e831482db 0xe045218c2c865b 0x79e0ae81e686cf 0x19921bbc15d0e89) (w 0x574199437982ba 0xdf60ae866a8667 0x152a1c1c15d194d 0x5742ec438982ba)) (q (w 0x4460ae81108717 0x25ea094c15d0251 0x574216438d82ba 0x16e0ae805a8723) (w 0xd821cac15d08dd 0x574301436182ba 0xd6e0ae835a8733 0x132035c15d00d5))) (q (q (w 0x5740f5404d82ba 0x7ae24c89a682bb 0x18ca1cdc49b16b5 0x127c11443a18936) (w 0xd8e1b183528453 0x6ea1d6c49b118d 0x173401b41bb8836 0xee60868014806f)) (q (w 0x278a1dec2511061 0x1a21e5c83104c6 0x1422034c1f3045a 0x95c0f141f38fa6) (w 0x8b60d6895083c7 0x25ca1bdc37b17d9 0x20c435881cb05f2 0x15ea1e9c41f0bca)))))) (q (q (q (q (q (w 0x207a1eac1210232 0xb7a1ebc72305a6 0x3ea16fc2dd009e 0x1b7425d82fb0d32) (w 0xb1c45d88310bee 0x3ee3b38803102a 0x20c2026c04d0441 0x122035c30b00d6)) (q (w 0xd944e142219602 0x1a1c19286290536 0x21bc25343658caa 0x1b340dc89e887b3) (w 0x141410b80c687f7 0x4d61388134818f 0x15e42bb821f06c9 0x9c653f879e842f))) (q (q (w 0x222a1fec8cd0091 0x282c661806d08d2 0x90a200c77d093a 0xf1a121c77d093a) (w 0x25e43ad43c7893a 0x127416a893916ce 0xa44194440380da 0xa9a148c49d057e)) (q (w 0xa9e24e842f052a 0xb8e62f844705c5 0x75a194c43f1539 0x1274083841d004a) (w 0x1fcc10a87aa804b 0x85624e898083af 0x101e24e83c7029d 0x1274259440981e2)))) (q (q (q (w 0x127421f80a0881b 0x286085890b0af6 0x4b405089710015 0x48c0618671093a) (w 0x38424e814b0daa 0x21c0a740a18daa 0x1b542e380e10142 0x103e12180a1893a)) (q (w 0xf220dc0e10451 0x284114841b0866 0x74c023403d881e 0x4da023c0a3014e) (w 0x1b2428b40a3822e 0xbfc34e843f1116 0x36448581fd0ce2 0x5dc190800b07da))) (q (q (w 0x5ec0be874d02e2 0x102424980790146 0x1dd424e8c130092 0x23ec34e4079893a) (w 0x222c299828305fe 0x1df40bb81730e9a 0x1e41c3848b074a 0x10241148c130092)) (q (w 0x106c24983210016 0x1e6050849d007a 0xfb424e89930311 0x28401e841b0efa) (w 0xf6050824300f2 0x29b4204877d0261 0xf407380e1093a 0x57c377403d8142))))) (q (q (q (q (w 0x1bfc06d870080f3 0x1e603c846302be 0x10e408c8075054d 0x12dc21c80170b26) (w 0x5e20484850efa 0x127425a8439074d 0x1d400b831480eb 0x20a404f8872802f)) (q (w 0x57c0898a8f0872 0x1274007817f02f6 0x117a03ac77d0812 0x27e414849d03b2) (w 0x134404f82e300f1 0x20a402a8113054e 0x127403a8119165e 0x30c0804017802e))) (q (q (w 0x21cc0a5805d0246 0x127400b83a701c2 0x10140814017807a 0x38421c82250ce2) (w 0x1d624e8439096a 0x1d0203ccac90091 0x15ec0aa873f11e6 0xcb42068463052a)) (q (w 0x1d40898233086e 0x55416d82a8813f 0x10240bf817d02f6 0x284075814e8143) (w 0x3ac1f440a1893a 0x14cc40040a3893a 0x1a1412c88ef10a6 0x5fc0be817b1116)))) (q (q (q (w 0x28c0bb81730e9a 0x28403f808d0092 0xed42048225057e 0x2fcc0c5811307b6) (w 0xf403a809f07a2 0xb14005409f802e 0x2450481130143 0x28e01e8017013e)) (q (w 0x62c05189530ce1 0xf424e83d1044a 0x1c402340a3802e 0x208425a84350316) (w 0x28c0438409093a 0x5e01e8017013e 0x16d201ec25f103d 0x9b40244047893a))) (q (q (w 0x52c07980a080e3 0x52c0708113093a 0x27e00b849d0242 0x5f40af887318f9) (w 0x3c049817f02f6 0x102400b8939021a 0x1d40b684f68143 0x1d604f80a1002e)) (q (w 0x38420183050295 0x102424e86d50b8e 0x2c204fc075002e 0x5c03a809f1056) (w 0x1d616283de802f 0x24e419087491056 0x12746618b3901e2 0x53c1628a8e813f))))))) (q (q (q (q (q (q (w 0x2a3c06c40a1893a 0x1df4051c49d058a 0xc840508748814f 0x1b424e8cc30efa) (w 0xf4c1ae83b08143 0xb1c12c83c1127e 0x1a42058c6e10cf2 0x222c20082c70956)) (q (w 0x1a7206dc77d002e 0x127406d838111ba 0x2c141a183b30efa 0x1b8433c80b10d0a) (w 0x29c26980a100fe 0x1d2404a80170092 0x1d4c0b381770e9a 0x1b43be849d1986))) (q (q (w 0x137403a40958642 0x90c6618749012a 0xc8424e806d0efa 0x4243884075813e) (w 0x1724435842115da 0xd4410a4095802e 0x1be210806e813f 0x210a050c0170131)) (q (w 0x472053c0190036 0x1712027c04f00a2 0x127400a803b0ae6 0x2a6432b8c1080a3) (w 0x16a414588e90b8a 0xec00a8051153a 0xcfc3984051893a 0x1aa40ed8367048e)))) (q (q (q (w 0x1f9c1bc84bb06e6 0x26c07187290fca 0x220443f86a308f6 0x10842fc87ed0dc2) (w 0x5421284291786 0xe7c24e87e10076 0x2ae40ce87cc8137 0x26c234841f0da2)) (q (w 0x1f843aa88a9041a 0x12742108bc300a2 0x5401d81d1073e 0xb9424e8bc30842) (w 0x14624d849d0132 0x263a04dc49d027d 0xbec19240b185f6 0x26e04d839e81b7))) (q (q (w 0x218a071c26b0675 0xec3ef889901aa 0x54028849b093a 0x26e445440d5893a) (w 0x118c1da87e90eba 0x210449f87ed0dea 0x1f7c4e5816110c6 0x14424e803b08f6)) (q (w 0x14606a849b0136 0xe7c028849d0131 0x26618e826480a3 0xc9204dc93d17e9) (w 0x24fc40740d58266 0xc0450241018faa 0x37c1308331030e 0x602880010bf2))))) (q (q (q (q (w 0x52028c3c91081 0xdd2000c49d0002 0x2204326841f0caa 0x2084c6470207) (w 0x8c411f40018936 0x60c139410d8482 0x64414782450b5a 0x48e2a785cd155a)) (q (w 0xc6419284e91845 0x4c609182f7062e 0x1e8440f82ff1181 0x4fe00088dc826f) (w 0x55613183cd1099 0x57e1e083650af1 0x15d20b6c9ef152d 0x129a0c5c4c5098e))) (q (q (w 0xe620cec3b708f2 0x6741658607071a 0x201428c810283a3 0x57a106c81f03a7) (w 0xf04308415f8d62 0x26e04d8048844b 0x36e32a80db02bd 0xbf41e582670ed1)) (q (w 0xe4000872b0f3e 0x233c033890c8453 0x1eac11287b480cf 0x131c4de42258f4e) (w 0x78416e4231898a 0x6b41468bc08467 0x5a411d87668483 0x9161a080488487)))) (q (q (q (w 0xf212fc6470fb9 0x12201ec89f058e 0x30c06c426196de 0x44a580010406) (w 0x407a83f084cb 0x566000815884cf 0x184c4e0842306ed 0x8c611883c1127e)) (q (w 0xe2a135c2c70f35 0x13644e58423084e 0x9b620f86d108d2 0xb5c29189370239) (w 0x181c35686c319d6 0x1b7435f82f905f6 0x78410d8522823b 0x15e410f82d883c3))) (q (q (w 0xb34168831d174e 0xd741be421b89e2 0x9ce0008312843f 0xd63ce80350f21) (w 0x20c417b8c5f0671 0xa2e4338b7504a2 0x219c0fc85a50571 0xcea0fcc54f0b9a)) (q (w 0x14141178135150e 0xda4218899c826b 0x4d628281350572 0x2a82146c5a50311) (w 0xa5a147ca9d035a 0x1ee214bc00111ba 0x172c3d342a789b2 0xae627787848553)))))) (q (q (q (q (q (w 0x68e17f884b0346 0xfec0dc8c4d0831 0x2d6216cc0010d9a 0xa2e282828b097a) (w 0x31e5428251018d 0x64216dc0010bf5 0xa2448d86c90446 0x88e21d8a808323)) (q (w 0x14140fc84bd0269 0x7e601f8a7e826b 0xa2625d81e101c9 0xb763ff81031031) (w 0x20c2171c8d31025 0x85e20f86b1042e 0x275c2e283e1143d 0xa2407d42e58002))) (q (q (w 0xc060f2873a8513 0x9b2028c42700a1 0x1374030426d8b32 0xa9a10ec21d107e) (w 0x2d1434843058552 0x119402883488627 0x1f6c25d84f108ce 0x1a5c3ea87d10fb2)) (q (w 0x451540518dba 0x13bc4258298862b 0x16cc18a85c107c2 0x165c0b688da862f) (w 0xd6419986c1062e 0x10841fb88d705ca 0x1b6417582a90c26 0x21fc33c87ad0f6a)))) (q (q (q (w 0x1a8c36e86bf0dc2 0xc4a0b6c0011102 0x1cf2189c00105c2 0x184c154881d02ea) (w 0x21fc3418b63107e 0x1b44317860f0dc2 0x13643d14175883e 0xc662c68702862f)) (q (w 0x582196c6bb0e7d 0x1c3437787a70b46 0x53e000814e82c3 0x52a0a8c00102a1) (w 0x40a6414b8002 0xcc600089d2829b 0x22c219cc00113ad 0x40f8433f8002))) (q (q (w 0xd06000888483e3 0x2b521a4c00113e9 0x42a243658002 0xda60008b4486cf) (w 0x2f3a1bac00117d1 0x45c543778002 0xdf60008b7a86f3 0x25c21c3c0010829)) (q (w 0x44fe438b8002 0xe660008bfa871b 0xa0213ac00104e9 0x45cd42818002) (w 0xede0008920873f 0x24921e4c0011985 0x400643cd8002 0x25e0008096801b))))) (q (q (q (q (w 0x3621e8c0011165 0x410140d98002 0xf4e00089788407 0x18ca1efc00116b5) (w 0x44a443e98002 0x3b600080ec87db 0x32ea1f5c00107d5 0x40f743f18002)) (q (w 0x2d600080b483df 0x26621fdc0010ec9 0x455144018002 0xd4e00083528807) (w 0xd8a07cc00101f1 0x402243638002 0xffe00083fe808b 0xd32202c0010a01))) (q (q (w 0x163440f40018002 0x1fc0a6434d8f6e 0xa541a082b08813 0x5dc28d41d983b2) (w 0x6ce11b81b2852b 0x1220d5c1ab0091 0x8dc04940918122 0x93612680488127)) (q (w 0x122103c237040d 0x6b4024424f849e 0x23e0478048835b 0x6da046c08d0091) (w 0x24c402441b7846e 0x10364b580488683 0x122207c23714dd 0x8dc5874415959a)))) (q (q (q (w 0x106e58180488833 0x2c5a20ec2371609 0xda40244423846e 0x1096579804886d3) (w 0x122213cbd10091 0x8dc3bf442d9822 0x10c66008048885f 0x122219cc750091)) (q (w 0x31c4024443590d2 0x10ee11b8c888873 0x2da21ec2371319 0xf4402440b7846e) (w 0xdbe11b836e87a3 0x642152c2370549 0x8dc2f94191846e 0x111e5dd8048888b))) (q (q (w 0x122045c08b0091 0x258c02441a5834a 0xfa61f480488893 0x122226c2370b1d) (w 0x8dc09e444f93a2 0xce11b8032827b 0x144a228c4dd0091 0x8dc3404453846e)) (q (w 0x3f611b80fc88ab 0x7320ddc2370375 0x31cc02441cd846e 0xfee1fd804888af) (w 0x12222ccad30091 0xe8402444018802 0x105e11b84168743 0x1221a3c3470091))))))))) (q (q (q (q (q (q (q (q (w 0x6bc024412b8256 0xb861708048835f 0x1221dcc3b90091 0x1ec0244405880a) (w 0x8b6116804880f7 0x122034c0690091 0x56402440e381c6 0x1176240804882b3)) (q (w 0x4c214bc2970091 0x8740244131846e 0x117e4c28048843b 0x48a147c28f0091) (w 0x99c0244123846e 0x99e1898048846f 0x122033c0670091 0x3d402442418482))) (q (q (w 0x3d61f8866c8093 0xda41f884010e99 0x119e06b814a8627 0xa36285828d0b89) (w 0x1c8a237c5d305b5 0x112c4ac43198632 0xbec279838888eb 0x26441885e50aee)) (q (w 0xfc403d841a8713 0xf8c1fd8369114e 0x1464084407b82c6 0x28440f881b100a) (w 0x11e609f82c70f6e 0x171a23dc2e100f5 0xda41fd875b07e2 0x11e423d820c88ff)))) (q (q (q (w 0xabc09f87b70fee 0x1b7c1d8420d858e 0x23fc00e87db09b6 0xacc16f80af0472) (w 0x187c141890b11a6 0xb0412986270d36 0x20143b588bb0586 0x18bc307864905fe)) (q (w 0x1b7434b86e10cf2 0x20441068c950142 0xb1c3db87f7103e 0xabc09f84790ad2) (w 0x764139833c803b 0x12fc0c840af89a2 0x10c406b8266841b 0x206c15783cb0ed2))) (q (q (w 0x45c05f423985fe 0x99c06b84310296 0x35e1578239121e 0x207c06b80a10c8d) (w 0x206c3db801d027e 0x92c18640d7858e 0x1edc00e80af0e7e 0x2fa057c2c701ae)) (q (w 0x74c48783fb04e6 0x1edc00e80af103e 0x722057c0d7058e 0xbfc45d89ed04a2) (w 0x83440f80a1017f 0xabc057841f0caa 0x7406b82c70f6e 0x17145328376803b))))) (q (q (q (q (w 0x12c1b840af8b92 0x1d2c3d8889b109e 0x1324261859081af 0x72621f80ae822f) (w 0xfe416182c101ad 0x190c3d687b504b2 0x10dc05740d78c5e 0x136c15c8608815f)) (q (w 0x11b4082834307c2 0x18bc32482b301a6 0xe42069c6dd0d2e 0xc143d541d387de) (w 0xe2211cc13f041b 0xf0449f861307ee 0x1fe4409881d0fba 0x183c35f81170206))) (q (q (w 0x18bc36e86870d62 0xa0c09f8519083e 0x10fc06942398472 0x99e0cc80d3802a) (w 0xace16288130e46 0xae614182af0c8e 0xb0422d846900a5 0x22ec0ce825304aa)) (q (w 0xae440e87670fb2 0x201c06b841f0d0e 0x4fc00e85190472 0x1bbc44683e881af) (w 0x1504096816506d2 0x42c18f412d8f56 0x35e05080d682cb 0xbd43718c5f0821)))) (q (q (q (w 0x326c3864239886e 0x326c39142df858a 0x1afc08b8103058a 0x5217ac2830dba) (w 0x4fc15782398472 0x5e206bc01d01ae 0x14a0cbc1970222 0xa0439e405388b6)) (q (w 0xa0c15782b28503 0x11a408a89ca8567 0x1c8a08ac41f0da2 0x40c3ee4305858a) (w 0xa0c36e86bf022e 0x1c41b28078861b 0xa9c1da83c30dde 0x12fc01b87ab0f4e))) (q (q (w 0x7243f6431f81ae 0x45c08182c50e46 0xcf614186dd0d7e 0xc7a07ac36901e9) (w 0x7428c8037067a 0xf8a18fc0d7097e 0xc7c03d847f058a 0x1ee06b82af05c2)) (q (w 0x74a18fc8bb0609 0x88c19c83eb058a 0x272c1dd80150842 0x1e9c3dc82a7033a) (w 0x1a1c2d982af0f5a 0x454159419d883e 0x72400a4115833a 0xa0c1628715033b)))))) (q (q (q (q (q (w 0x1afc15781150f56 0x12fc0c8801d0dba 0x1ee050807b01ae 0x45611184ad06a5) (w 0x35c1578015086e 0x35200ec01d00f6 0xb0c16080990ed6 0x1afc08b8103058e)) (q (w 0x18bc36e86550c1e 0x14645cf8283083e 0x1ee050801d09a6 0x10041b483f11115) (w 0x20bc233869081ab 0x340a06bc40106d2 0x33416182c104a6 0x14642ea81310e7e))) (q (q (w 0x45c20f865509a6 0x1dac14186dd0d7e 0x5403a824a8393 0x207c09b8b1b0dfe) (w 0x183c16387f70392 0x2e7c20f862f0caa 0x11e403d801d055e 0xbf415f89ec826f)) (q (w 0x4c4241873f037e 0xb1c05f881f0b9a 0x4dc5cf841f0caa 0x11e403d801d055e) (w 0xa342e4407b8142 0x29ec4f040bf83fe 0x96410b41318a1a 0x1d2c3da87a70552)))) (q (q (q (w 0x6fe12f87d8826f 0x247c62f807107b9 0x36c40e41c993fe 0x40c04c876f0ff2) (w 0xc3430786bf022e 0xa0c20f862f0dba 0x742698519041a 0x28409f807b0b66)) (q (w 0xb0c16081328207 0x1dbc40e813387f2 0x14a0e9c283022e 0x1d9c0ee82550582) (w 0x1ca446988bb08d2 0xa0c0df81d30c8e 0x134c28c8807041a 0x1a1c09f85b3003a))) (q (q (w 0x1ec36e86bf083e 0x29fa029c1030142 0x1ee4081c9cb0842 0x1ec029813f0f56) (w 0x11a425541bf803a 0x29fc21f830483bb 0x4fc02982af002a 0x306a0ffc01d00f6)) (q (w 0x10fc53f420d982e 0x77400a81c104ab 0x7415781bf03fe 0x171a0dfc07b00a6) (w 0x285c1d180e7041a 0x72403c80e318be 0xb6c294852d13fe 0x14140df801716b2))))) (q (q (q (q (w 0x38e03d801d00a6 0x1c8c18f8253065d 0x520dfc8090ede 0x1fe43ee81bf04aa) (w 0x1ec00e82af0f72 0x38e0718053027e 0x31a081c1030f55 0x38c081841f0caa)) (q (w 0x14c09f807b003a 0x16c466440c78142 0x8bc2a9826f0426 0x1ec063818700a6) (w 0xb7c029c13f003a 0x146417a40c780f6 0x3f4140871e81c7 0xbfc32382c50d5e))) (q (q (w 0x1b7430786bf03a6 0x31c14180e30c5e 0x742d984d30a32 0x31e03d8053027e) (w 0x31c282820b0b91 0x28403d8053003a 0x1e9c0b68014803b 0x1eac00e87b3055e)) (q (w 0x8c44064053973e 0x1fcc40a88170fae 0x1ee20f86b10d0e 0x2042063c21d0029) (w 0xd1413f40e384d6 0xf042dc82c50722 0x107c34380510c52 0x16442ca83f5022e)))) (q (q (q (w 0x235c14186dd0d7e 0x38c25d88810d46 0x7840974051855e 0x1f6427c859d1382) (w 0x235c028881b01f6 0x1a5c20f8687018e 0x16541fa88810d46 0xabc07184bb0b22)) (q (w 0x229414186dd0d7e 0x1a72028c2af00f6 0x1cec200836907e2 0x205416281290e3a) (w 0xa0c08b87f30ec6 0x18203dc6dd0d7e 0x1cbc42080c780ea 0x1d4418a81290842))) (q (q (w 0x1b7435f81170f9a 0x108418a801481f7 0xf842cb80fb0c52 0xabc25d85950b22) (w 0x1afc141841f0d0e 0x119410f40fb8dba 0x184c4d1872904fe 0x1f5406d82c10782)) (q (w 0x1a1c07d875f0202 0x1afc1418117083e 0x3ee03d85b30dba 0x1a5c3b38289101d) (w 0xa0c08b88810d46 0xc52081c6dd0d7e 0x541f0859715da 0x3ec19b85950b22))))))) (q (q (q (q (q (q (w 0x1442d9807b0206 0x1b7435f82af0baa 0x1460298283003a 0x5d416280d50e45) (w 0x1ee00e82dd0fba 0x282c485810b07d1 0x1ec26f82ff1046 0x14416e841f0d62)) (q (w 0x136203dc053003a 0x20743ec8175018e 0x14416e807b0fd2 0xb742578053003a) (w 0x2204351805300a2 0x5940a64051803a 0x234030877880a7 0x19e43e6805300fe))) (q (q (w 0x14409680170dc2 0xabc01e4017803a 0x159c2fa403d803a 0x12541d784630ade) (w 0x165c0ae804f0096 0x16542c883f507ce 0x1afc37086830cf2 0x14fc29c83730dba)) (q (w 0x1a8c1c085210a7a 0xfcc02d40519102 0x12c24a8461075e 0x9ec5488607009e) (w 0xe04290853f00a2 0x1a0c33c87a706e6 0x1d2c44086a30dc2 0x1ecc36c87b10f5a)))) (q (q (q (w 0x12e00e87b50586 0x12c3dc829f0f4d 0x1a8c3d887b30f6a 0x241a025c01d1102) (w 0x2bc00a404f803a 0xa0c157804f00a3 0x33aa027c6dd0d7e 0x45c31586c1058e)) (q (w 0x1b7435f84bb0586 0x14e17d82f90506 0x16e0b583730ea1 0x183c16380c91215) (w 0x1ee141801d0c5e 0xabc071805b00a6 0x13c02888810d46 0xa0c36e86bf055e))) (q (q (w 0x12e00b804b0baa 0x5c15782390079 0xd3a00bc0a10096 0xf60f3862b050a) (w 0x43411d8211014e 0x13c427a8c970582 0x6f43d987b50332 0x1d2c3d687b10db2)) (q (w 0x190c20f8655055e 0x1b7435f86970c5e 0x1c72025c017003a 0xa0c157880d04ce) (w 0x205c00e80170096 0x13e00e82c7058a 0xa0c47d831d0ead 0xb0c0cb823a80a3))))) (q (q (q (q (w 0xbec028880f00a7 0x7f447d824305f2 0xa0c08b804f03ca 0x1afc31786430096) (w 0x2842ea80170dba 0x4341d587a68097 0x1ee40cc89151356 0x1ec436c87b30f6a)) (q (w 0x1b7434b862f0c86 0x5c00e88810d46 0xae4143404f8096 0x5c00e82af102a) (w 0xb8a02dc04f0096 0x2be14181e500a2 0x13c05780a100b5 0x18bc32180170096))) (q (q (w 0xaa4037827e802f 0x12f40d782eb0f4e 0x1eac00b801d0f66 0x2e7c16f82af002a) (w 0xbf406b873e8097 0x13e163807b121e 0x1c44228843f0049 0x2640cf846c804b)) (q (w 0xf0431480db0842 0x1bda02dc2c70d0e 0x334c02d871508a2 0x107c358802502de) (w 0x2204351862f0c1e 0x1b7435f8283022e 0x216a012c4ef058a 0x94156871f00b2)))) (q (q (q (w 0x12f415781af012a 0xabc00a84d3058a 0x5c025804f003a 0x5464d8112804b) (w 0x12c162804f004a 0x90a012c0a1055e 0x134c09b404b82d6 0x16c23a87aa80b7)) (q (w 0x18a02dcba3017e 0x16c3dc853b0612 0xb1c16282c10e1a 0x1ecc3da825907f2) (w 0x5c26982af0e96 0x74012841f0d62 0x964204885880b7 0x42c3a1862f0c86))) (q (q (w 0x1be157828703fa 0xa0c08b81331029 0x190c02586dd0d7e 0x45c02940958c5e) (w 0x190c02586dd0d7e 0xbe40fe81e50c5e 0x26614188fb05f6 0x78c37e80750029)) (q (w 0xbf404c873d0fb2 0x16cc04a81e511f6 0x190c26982af00de 0x2be2ea82830c5e) (w 0x1dc1da836d04b5 0xbdc17e873d05d2 0x16cc04a88fb0132 0x134c2ea80af00de)))))) (q (q (q (q (q (w 0x943708679002e 0x5e02d8283003a 0x45c40a81091031 0x1be36e86bf0506) (w 0xbe417d80531039 0x7940fe88fb11a6 0x45c00b804b00de 0x18bc321805b0506)) (q (w 0x7401286dd0d7e 0x14741d740178142 0x78c2f48081078a 0x13e0278b9e804b) (w 0x1d437f81e30d55 0xabc00a862f0c86 0x74163804f0752 0x1cfc17e807a80a7))) (q (q (w 0x14e16387b700a6 0x13440f8840b0271 0xbf4085873f090e 0x14c03d81fd05ee) (w 0xb1c40b87b7002e 0x1c32027c04f003a 0x140a029c313058a 0x974377405b9226)) (q (w 0x1c3418383fb1062 0x1afc36c82c501ca 0x743d886dd0d2e 0x13c2d985d50ad2) (w 0x1cb400b87ad0e96 0x169c4f4406f80a6 0xb2422384210f5e 0x74029806f097a)))) (q (q (q (w 0x14e0278017005a 0x1be0ef8253109d 0x5c2b486d901c9 0x1eb43a585b30baa) (w 0x1bc36e86bf0d2e 0x1ec4027862f0c86 0x512037c01d0f66 0x15644f080bf0372)) (q (w 0x14140e6843b082e 0x1bc03dc4bd00ef 0x5c00e82af00a6 0x8cc0724053809e) (w 0xabc0ce871c80df 0x1b7435f8283003a 0x1ba04ac2c5009e 0x18bc30784bb023a))) (q (q (w 0x45c44086a30d2e 0xb0c36e86bf0506 0x26620080f480df 0x26446a8bd51181) (w 0x17542b4806f0e36 0x13c317860f0b66 0x1c12037c2c5002e 0x1bc0b4875f01a6)) (q (w 0xabc14182c5012a 0x3322037c04f00a6 0x12f4223833b0b4e 0x5c00e806f005a) (w 0x34c38e406f809e 0x190c157819900a2 0x14616282830c5e 0x216433780190221))))) (q (q (q (q (w 0x23ec17d831d02f2 0x20343af81e51402 0x45c16082c300a2 0x18bc321801d0506) (w 0x13c02986dd0d7e 0xabc037807b00de 0x660278017003a 0xabc00a84370759)) (q (w 0x5e0278019002e 0x6628282e70341 0x7423780a1002d 0x5dc0b88b26802f) (w 0x13e25e809a803b 0x39c3ad83c90e65 0x8641b084a480a3 0xbf4066846b021e))) (q (q (w 0x14e370887f0c4a 0x1dac417806f8e7e 0x1ee0068203100a 0x110204ac53103ad) (w 0x16dc59f85e50726 0x1a54356818d0b22 0x1afc65e860705ae 0xb4432a86b10c86)) (q (w 0x18bc36e82f905f6 0x26612c83f9083e 0xfe432182f90161 0x1c8204dc2590c5e) (w 0x79404d40af859e 0x1fbc3ac87f30fea 0xbf41fc40b1802e 0x1e343cf80390e56)))) (q (q (q (w 0xc0404d40bf802e 0x114438540c785fa 0x3140aa842b0dda 0x1e7c3d08793083e) (w 0x10e40ac40c9802e 0xc5a064c0c90076 0xe1a066c017027e 0xccc360829907c2)) (q (w 0x1b6c46b82e506b2 0x1e7401f87970b66 0x1a8c36e86bf07ee 0xd2a069c0171102) (w 0x9fc0f4801b06ba 0x68c06984d30c2e 0x314370883f0cf2 0xfc3cb878d0192))) (q (q (w 0x2bac066879d0f22 0x6e01d80170f3e 0x18442084210b91 0x364061885f011a) (w 0x32422f8c3307da 0x10e400d80f30092 0x36200dc03b0036 0x12407982bd035a)) (q (w 0x326156803b018b 0x10e400b82370f29 0xec00b879501e6 0x259c2f2401b8036) (w 0x18443d0803f04b2 0x5c3cf801b15d6 0x1acc017821a819b 0x11b4210855d0202)))))))) (q (q (q (q (q (q (w 0xfe41db844d07c2 0x9e436e86bf0d2e 0x107c358818b180a 0x18bc321804b04b2) (w 0xbe07982bd031e 0x184411283c10c31 0x85427184770752 0x1cdc1ea80650232)) (q (w 0x76c1498183005e 0x63c42f823b184e 0x190c4e282bd00fe 0x3cc1fc862f180a) (w 0xbe00d8259019a 0x60c079844d0429 0x57c08c861880cb 0x1942698737026e))) (q (q (w 0x30411d82930422 0xaf415d885f031e 0xfe44e2804b00fe 0x107c317864304b2) (w 0x16cc06680f30036 0x18c43d3402f805e 0x3064e283e480cb 0x964308876b042d)) (q (w 0xbc01d40d38782 0x3560188214805f 0xbc15682bd012e 0x271206bc0cd01e6) (w 0x3cc03f8b87128a 0x464029873c81b7 0x29c434280db10be 0x200c3b380cd01ae)))) (q (q (q (w 0xbc31782ad0f6a 0x106206bc03b0036 0x3cc15e801b01aa 0x356066802f055a) (w 0xdac052887f0605 0x215c42a810b00ae 0x25145c3832110be 0x29607982ad04a2)) (q (w 0x1f64030836d0181 0x1a0c214814281c7 0x225c1b58abf010a 0x215c39e88550216) (w 0x38c5c3832110be 0x21ac38f8861014a 0x1a1410a834303aa 0x63c06a8a710002))) (q (q (w 0x1d9c00d80f3057a 0x1f6415687b51006 0xec06680d7005e 0x89c10d8098805f) (w 0x1e54169871501be 0x191c12c87590fde 0xfe420f86b10c5e 0x63c1e48452810b)) (q (w 0x10f455081a702f6 0xe643e787f50542 0x2c2052c0170f2a 0x1fdc05284d3027e) (w 0x190c17e8733010a 0x1fd4403862f07f2 0x5c00d802f0f56 0x5c032809a8037))))) (q (q (q (q (w 0xbe3e887510f4e 0x17bc47882bf0f45 0x1ac4368846305fa 0x107c114872b09e2) (w 0xe401f879b0f42 0x6c00b878d0f3e 0x216056873e80cb 0x3cc61989df01b1)) (q (w 0xec03280a58092 0x934048868480cb 0x1bb2058c2ad084e 0x20c43d18263057e) (w 0xfc39582fd0b1a 0x1b4400b878d0072 0x1a0c317860f083e 0xfb42e440cd8dc2))) (q (q (w 0x35622f843701e6 0x2a206bc0ef04c1 0xcaa054c6f30c32 0xea071c6e705fa) (w 0x6c03280cd01aa 0x194064879e80cb 0x10042164065802e 0x2fc00d40c98cfe)) (q (w 0xea032c065017f 0xaf2032c065056a 0x3b410a80d90062 0x15ea018c03b01e6) (w 0x33605a83f90326 0xe8c51d82ab0b85 0x62415884ef06fa 0xed45e28c5f0bca)))) (q (q (q (w 0x2f9a06ac2751936 0x1da421883a1089e 0xbf441883cb04a2 0x1e343cf80390e56) (w 0xa52072c01b002e 0x3094027840d08fa 0x13e0728065035a 0x2d42bd81f5051d)) (q (w 0x19400d8127035a 0x2ec227841a81cb 0x10c41d0808d0116 0x20c412882630dda) (w 0x1e7c01c872b05fa 0x19400d80170f1a 0x172420982208177 0x98c59a84ef07fa))) (q (q (w 0x17dc30587a70dde 0x106c0bb8cc081db 0x309433f8401018a 0x190414b40f5835a) (w 0x3d4054857b0dce 0x262c17e85f70c16 0x394076841f0caa 0x13c20f86551316)) (q (w 0x2a603280bb0036 0x19c03483a104ed 0x694047840d0682 0x88407780f30d0a) (w 0x6b405482ad0162 0x19400d804f0176 0xe7a033c0bf009f 0x1a61cd840300ba)))))) (q (q (q (q (q (w 0xa6c04c80af1a05 0xbec32386dd0d7e 0x62c04d82d703ca 0xfe412c85f70c16) (w 0x22540258069073a 0x134c00d80170bee 0x23e027806700ca 0x21c20182d30e3d)) (q (w 0x207409f82488133 0x1ed44a2836d1176 0xf3404c86848137 0x23c40d82ad0136) (w 0xfe2047c067009e 0x182c12c818b018e 0x943d940998bee 0x4fc01780990dde))) (q (q (w 0xbdc06680d50af6 0x5c12c804b07f2 0x19e400d806509a6 0x17dc44a860b0dc2) (w 0x295a017c04f011e 0x9440348057127a 0x1a144188087140e 0x26c05a83cd072e)) (q (w 0x19c047802f055a 0x284032801b009e 0x1741c58bc08037 0xf245e0402f8806) (w 0xbc1ef404f8732 0xe640b18050805f 0xbc1f186d5024a 0xe7c2114051879a)))) (q (q (q (w 0x46406f8403085a 0x171c073839907be 0x14600b800b00a2 0xbfc47883831581) (w 0x20c202bc8bb059a 0x19617e805d879e 0x19e45d825303a1 0x117c25e83470995)) (q (w 0x23e21a822d035a 0x26600d801703f1 0x23e00d8505011e 0x6c122801f05b5) (w 0x26e1bf83e8803f 0xfec038801f0ed1 0x7e00d8079011a 0xdc28c826d0f45))) (q (q (w 0x41408583e1006a 0x210401d8aaf1126 0x1b841e186770d06 0x1e8401f86ed0bee) (w 0x5c3cb87950f22 0xd600d84bf0ad2 0x1d6a054c0370035 0xda41cc882f001a)) (q (w 0x3606f840507be 0x12601d804904c9 0x37c006857b126a 0x502058c035015f) (w 0x107c05ac6870c42 0x7c25f80a90162 0x13ac17e829c8153 0x3402487ab0e66))))) (q (q (q (w 0x18bc307803501be 0x244104824e801b 0x582024c0030356 0x34024814100f6) (w 0x7c01a801b084a 0x2bc05a400d8152 0x7c01a841f001a 0x1e746478372801b)) (q (w 0x270402b87a3016e 0x17dc34386d10d4a 0x1e443cd87a1083e 0x1e343a387970f2a) (w 0x7e25f801b002e 0x8fc42082cd0025 0x95c1e182d103c6 0x1eb43d386ef0102))) (q (q (w 0x18bc32186e10c36 0x1bcc31e872e8027 0x34018801e806b 0x11ac087812a801b) (w 0x1c2c395842b05fa 0x6b43c687950f42 0x1c4045809b08b2 0x5c03c808d07f6)) (q (w 0xf645c6401f8036 0x1c655b82ff08d2 0xd0c01d8aaf08d9 0x17343ce827f1082) (w 0xb6c1e180710f46 0x1e543c8803f0dda 0x38c0170f1a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121523315238314134),(3,98967590600839),(5,12214255649),(6,1117019166458986528),(7,657604719695413264),(9,460557220408216535803321647128),(10,1753270),(11,1523767),(12,1139547611097522401),(13,1966266),(14,9187564043220945027206),(15,74961924220777643488165920),(17,1135039063197065294),(18,911224825362320089969479507985),(22,139104395567159),(23,12282175622),(24,15436562615),(25,75566497648920365718929455),(26,702640711941972015),(27,139104396075234),(28,123707273224246),(29,1753274),(30,276878198151845932704339443063459993365985138363875334),(31,14564114486),(32,995414279200120982),(33,1121499123834839191),(34,534855084482477764892679110800),(35,972895730301067417),(36,8633913996643618840622),(37,166042362306595),(38,2515283741154743727621145616498722),(39,100615851221126),(40,15033909281),(41,3689785696343640244253),(43,63140865400595676653278862936253939744),(44,16711835794),(45,2434166482744992814041768730624034),(46,1040432123263434784),(48,131956428898385),(49,7464223873909382567507512227364898),(50,8523219953224301936669),(51,479138343840596640478195840298101009285145),(52,127008694001817),(53,37782621648639761320222746),(54,14429593735),(55,614065412020182577871082242080),(56,9150593969143264968736),(57,911200040096166724809433808943),(58,123159732002961),(59,76473745654668521614262319),(62,1008924524165546080),(65,3959767069),(66,9150287688076464881681),(71,136904701329454),(73,648596970684858415),(74,70730425426549530570383374),(75,9150666050926625734753),(76,136904701329590),(78,111230362932560310414999606),(79,1040449721490096263),(80,33),(81,8486470628099889348663),(82,126458267099182),(83,58830784421895),(85,136351656935452),(86,32438814482449),(89,1085491219684065304),(90,124528657696335817700671520),(92,116560246309013),(94,56826413423925238221193367),(96,453131392048519603857350057998),(98,118209782104110),(100,123707340333102),(101,1121528814205984817),(103,4462655056206179551408873255616652),(104,9150666050926557913120),(105,74957570239688160798171168),(107,12282028078),(108,1035946121862725766),(109,130875075378813523744383023),(113,6752210974992601931792),(124,132506252345520),(126,1080943079433035808),(130,118761685926038),(137,123709487775768),(138,9187564042676491452631),(142,492749472769620044640452281518257154097186),(145,626472622171607642554435346479),(147,2048231),(152,1121523315976618153),(154,1139547611097522321),(157,123157517369440),(158,76473192009125537338515503),(159,2072811),(163,136349643571216),(164,136904701305001),(165,1261718),(166,1261710),(167,1228942),(168,10335993998),(169,1121499123834855559),(171,16980435131),(173,106394770293986003725320208),(176,9150422813663176695866),(179,80273610948643),(185,94018043199622),(187,124804368777350),(188,14905419600110310195234),(190,95117554827398),(191,99515601338502),(192,1121528812796190873),(194,8486322008206633984042),(200,9335137998015013797935),(201,139104932864145),(202,132506252378321),(205,1414162722144362522),(214,127005875298350),(217,819747502366441519),(218,53332219789341),(219,1035920284480225327),(221,76171219020307545581469743),(225,138555109113911),(231,1135035756072149085),(236,132506252402845),(245,1121520016703504534),(246,132506252443793),(247,102814606041230),(249,9298240005718076784654),(253,136901748514982),(256,129205234262155),(257,9150620989089882620001),(258,299611716231635117153318027270),(259,1053936882281431087),(265,123159598211216),(266,118210788769938),(267,2434168957718266375670545084858400),(273,136905372655817),(277,842273747646120104),(279,1121528813870252205),(282,16846184635),(288,8523233532199079821358),(291,139100771664029),(293,1116978477548396571),(308,1135025313731919996),(312,9187518998980749819958),(313,132506251927705),(318,9150638968848809320462),(325,9335174030110903418912),(328,139103322169489),(338,626468388938625793089275478063),(342,16107331696),(346,1761463),(356,8264979100320383057952),(364,623997044324473762466791555222),(368,1058472368484212782),(375,968354193495605302),(391,1058448728984338571),(392,1139513522344231051),(395,9297978721613478543392),(396,940939013525975945514750271512),(401,106394327265887860229415000),(403,37480722140563735369343010),(404,1139547609352282265),(406,136349912072220),(408,118761685926023),(410,1085495068377948360),(412,1035946675981140168),(413,9187564043223227007144),(415,2072763),(420,12282183827),(422,940939013525975996094567350301),(425,136905372737756),(426,13208350699117684908079),(427,8486475169636829028506),(429,32342566154381060164829198),(433,136905372737693),(435,1925307),(438,1080943082922696719),(439,968374534997590063),(441,1630361895893065770),(442,10268844167),(444,1135030815652741276),(445,58830852251686),(450,9187577558973267255464),(451,136903627784393),(453,1499283),(454,15101239504),(458,1824012830908153885),(460,12282208403),(461,123707340308633),(462,136351925338170),(463,15503646858),(467,85772108693537),(473,1504245711217672206),(476,12550848558),(478,11878760480),(483,14429577351),(484,10537279627),(486,12282110087),(488,10335903790),(489,10335953035),(491,138555109343356),(500,10335952942),(508,62126433886240),(511,1080987619788210320),(512,10537230382),(513,12282175630),(515,14429634695),(518,129203757473838),(519,8560329705972183662639),(521,14564253847),(522,8486322022506594091054),(524,69520097640877802478682159),(526,8523413684433464639535),(527,413),(529,69520097640877802478755887),(530,9335169526511208603694),(534,100615112966190),(535,9187564044321865908271),(537,1053969320760500270),(540,127008022913070),(546,623997044324487282064853745711),(548,8597218666330316947502),(554,100615649959983),(555,1040455773099319342),(558,14429511726),(566,118761685827734),(567,16913350842),(568,9298280541413661139094),(574,12282282131),(584,12766281934764289785882),(586,1558304301116940314),(606,1917155),(607,1884387),(608,76473782579670868758519963),(620,68725986951200),(626,563008782595235866),(637,684627416971264055),(643,138555177107636),(650,9298280541413661024423),(690,138544975421518),(693,37783101309053563033591825),(701,138550948626493),(707,911200040096166663786538475568),(733,102814740168732),(763,424),(774,138548934721597),(775,3547451),(776,4464621025927287398432),(777,12987016787981905813536),(784,106394770402076797124223008),(791,432),(794,1121528813870096557),(799,463901001343385614),(801,3547439),(809,80273610948709),(814,3547457),(823,26391433527334),(827,3481935),(828,3514703),(833,3514715),(834,1080944184179867760),(837,1585335794821431328),(838,702641815480746012),(840,1116972981198831736),(843,3449191),(846,1053922586415644778),(849,3416427),(850,3481963),(853,16644489294),(858,138553498763357),(860,702640713217277984),(863,3449203),(866,1080966725309087856),(873,100065759854608),(877,1053968768856514614),(878,420),(880,428),(881,15101296856),(923,127005875126410),(932,819735405792378934),(937,80273610948686),(948,16644489368),(956,12323479001203898703886),(957,14429905050),(1044,14429667481),(1048,4026925088),(1049,6174687258),(1051,12322906970383876218897),(1055,53332488618016),(1057,58830784872486),(1066,1080949679992873053),(1070,68722698223645),(1071,118209782169742),(1073,53332488683552),(1074,15100723342),(1086,6715272446999947296814),(1087,3514721),(1088,416),(1093,1134987379708313724),(1095,1053965464550211610),(1097,100953275899619970961244239),(1098,3481903),(1101,463901001410535438),(1103,136355549462640),(1106,136354475720800),(1117,68723436552224),(1122,68010231755555856700014646),(1132,1135035759427665981),(1141,12323478983611712454670),(1152,11142315338119445266446),(1153,995412625906122888),(1156,84672462856327),(1178,9298276029012973977660),(1180,14429937811),(1181,563003285641101341),(1183,508960090113040416),(1186,131951059410991),(1200,792726998207307791),(1214,1504311682318065678),(1226,2048215),(1245,84672462856331),(1248,12987052816778052313120),(1250,15975704609030874193934),(1255,1116971880478548015),(1263,14161469587),(1266,321),(1270,96723215973965194959642656),(1281,11806479219253095694365),(1283,123705394077835),(1284,118209782104209),(1285,1134986277444886544),(1291,1008927826593251472),(1292,15101264080),(1293,9224218816401273946282),(1294,136905372663977),(1300,819741454247182390),(1310,206716307021912),(1316,9224214310052061986962),(1336,15503646855),(1343,136905372786904),(1388,842273196279382070),(1397,1080963972637270070),(1398,1008925627972501600),(1399,134702389682322),(1405,75564763632450092297044119),(1407,98416425255046),(1420,127008760782983),(1426,8486511180284925698087),(1427,1121528813870399654),(1435,1008892086827352125),(1445,56826413423925238221193362),(1452,1121528813870399702),(1454,1040455773099180166),(1457,138548934877277),(1459,1008891537675518010),(1461,9150593952648576835612),(1471,968374534997622918),(1475,968374534997680271),(1476,138553297805468),(1498,16644751512),(1500,13355929156955920621615),(1504,100615112966278),(1505,1117015867252736089),(1525,1130521717258764434),(1527,842273747645841542),(1540,1711436585998180381),(1550,1121523862846480534),(1551,684627416971264121),(1558,1630361895557521450),(1561,1035946125889290374),(1606,123152483745867),(1607,8633913996085943459883),(1608,8264843986837359870045),(1611,1441214007192444960),(1661,117657408643153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520326 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x6b4538840d0481 0x115c23e80c480f3 0x1c40d68079097a 0x1bea00fc00d003e) (w 0x63c4e2890104ae 0x3cc42f82bd00fe 0x48c47540718c86 0x27b404083c305ee)) (q (w 0x1e8c01d80750dda 0x19dc39589c100ae 0x14c32a86870da2 0x1e443d0841f0bee) (w 0x1e343a387970f2a 0x7c00d800d002e 0x52c0618a0880af 0xb240798421020a))) (q (q (w 0x21c1cf40798f52 0x14a03dc0df029e 0x10ac5b587050e2e 0x1c1402987028117) (w 0x1ec0458a3d05a6 0x13c03c841f0d8e 0x1ee02b800d14e2 0x1be402876b00dd)) (q (w 0x29c4027807900f6 0x1fca03cc00d00ae 0xbf40f28935027e 0x1e43d587330106) (w 0x15c538801f009e 0x1c401d404f801a 0x115405a8161027e 0x7c1cc8bc10232)))) (q (q (q (w 0x13c006805714e2 0x4a006c62f083e 0x302009c7b70856 0xd0c04082570786) (w 0xec06f804701c6 0x4c01a84210116 0x1ae4009806f0d72 0x13c02b801f001a)) (q (w 0x22ec09f87f8801b 0x1bdc0408257012a 0x13c00687ab0f9e 0x307c348400d803e) (w 0x6c13983990792 0xa4401d4013879a 0x20c41288582803f 0x7c247857b074a))) (q (q (w 0xfc0f68013071a 0x5c00d83db1432 0x231450c4013801a 0x1cac37186d11812) (w 0xe43d0803f083e 0x6c2b480170f1a 0x6c0ec803a803f 0x1043714035801a)) (q (w 0x37c07c81950886 0x10418c839c8083 0x15ec418825105a6 0x12fc317860f006e) (w 0x1b443708683006a 0x6c006801f083e 0x3144ef8c328083 0x1094024803b01e6))))) (q (q (q (q (w 0x3400f801b0082 0x10ca020c04108de 0x3242bd813f0872 0x3400f804100ba) (w 0xd6c1df83948083 0x25840bc881704fa 0x83c12881c5006e 0x20c056834d03b6)) (q (w 0x1b4430786830336 0x18bc370824b0e7e 0x12fc4088035083e 0x1dac40287b70036) (w 0x4c02086ff0fb6 0x324032873e808f 0x7c02087b7008e 0xc400f4041801a))) (q (q (w 0x1a40594047801a 0x6c023803b05a6 0x212006c00d003e 0x1edc37f8257006a) (w 0x2840098041001a 0x1e740ed8c2c801b 0x21f417084150db6 0xec44980eb0e92)) (q (w 0x28a41f486ed0786 0x19dc00b803f0f22 0xea009c5f70d4a 0x5c3ca801308ba) (w 0x10045e04013811e 0xd8c00980d70732 0x25f2009c00d0036 0x1bb423680810786)))) (q (q (q (w 0x1e5401d807501c2 0x6c1b180170f22 0x342fb8677007e 0x20c200fc013002e) (w 0x474293838f064e 0x1b6c3ce8c8f1772 0xb2c03387a30322 0x1a9400f870b059e)) (q (w 0x12fc20f85f70d0e 0x1e3402885b30ad2 0xd8c3ca87970e8e 0x5c3c8801b001a) (w 0x342b482710026 0x7e00b803f0036 0x18d41098a17019d 0x307402a833b045e))) (q (q (w 0x141400081a902a2 0x2dfc20c82bd0232 0xe6400d807501e6 0x6c1b1802f0076) (w 0x6009801f001a 0x29c40778423029d 0x4c00f83990002 0x11240ed80828003)) (q (w 0xbf441882510b92 0x2c01f872b011e 0xea009c0170f1a 0x340008013014a) (w 0x14a009c00d011e 0x439587970e8e 0x7e00b800b0f1a 0x7c3ca83db1431)))))) (q (q (q (q (q (w 0xbf441882570dda 0x1e34005803f0e56 0x4c000801b002e 0x1cbc49d87dc8017) (w 0xc400540178f9e 0x53c00480928017 0xb6200fc0f306de 0x7c09a857b077a)) (q (w 0x29c428280f3183a 0x4c00580990036 0x32a009c00d0002 0x174c5ac88310a52) (w 0x4c00d828b0af6 0x34000800b024e 0x29fc5c483348027 0x4c02883530032))) (q (q (w 0x34000800b0a0a 0x2e16a80018036 0x2006c5d10001 0x46c00040138242) (w 0x6e08f80008033 0x200fc2f30001 0x173c000402f85e2 0xd617680008063)) (q (w 0x201dc1f70001 0x2b64000403f867e 0x11e1b380008083 0x2005c00b16cd) (w 0x2d2c0004049817a 0x14649c8000809f 0x2029c22b0001 0x16ec0004055854a)))) (q (q (q (w 0x176362800080af 0x2032c1570001 0x4f400040679436 0x1be188800080d3) (w 0x2038c2470001 0x7bc00040338066 0x1ee187800080f3 0x2041c2010001)) (q (w 0x10c000408583f6 0x22e52480008087 0x2046c3b90001 0x2fbc000408f82a6) (w 0x25611a80008123 0x1cf2000cafb0001 0x200c3fa881d00d6 0x24fc00b40998ece))) (q (q (w 0x26e59b87f8802f 0x1e42052caeb062d 0x1cba054c79b06e6 0x1252056c1b5127e) (w 0x13943a940af88d6 0x6c009810b00ae 0x1f3405787308163 0xe2c21640b58fce)) (q (w 0xc9205dc013016f 0xe439587a30616 0x2a6054879c817b 0x1c4205fc9e50179) (w 0x2dc04640c1858a 0x23604680bb07a2 0x18fc0e381df00b5 0x225411e405b9136))))) (q (q (q (q (w 0x344ca40b78bee 0x30e03f80b68177 0xf2026c04d1085 0x1afc05382c70396) (w 0x77c36e869706aa 0xf60cc82c1009a 0x8fc12c82c700b5 0x18bc32182c1007a)) (q (w 0x1b7434b835506be 0x6da01ec1991086 0x16e04680850a2a 0x10bc0db81830a0d) (w 0x9c04940a7810a 0x2422013c14d0296 0x13ec02040c581e2 0x2dfa020c01b0026))) (q (q (w 0x542063c013080e 0x326046809315fe 0x1a32061c1db0185 0x32e44586851406) (w 0x23641d986131919 0x54464b807f0c1a 0xd0c06580eb055a 0x12f404686b5083a)) (q (w 0x1974370887f0cf2 0xf0438f40cb8c5e 0x29441f80c1058a 0x104c2e484ef00e6) (w 0x54403c86b5083a 0x107c35880cb010e 0x31403a803f011a 0x1e600a8047097a)))) (q (q (q (w 0x2965ae81310365 0x54403e84d904d1 0x8a03ec08d0126 0xdb40b48577042e) (w 0x2dc337813b0d62 0x2de0308945083e 0x17140ed8aef0069 0x16cc0708413016e)) (q (w 0x2bb434581f2816f 0x544082807f0842 0x3f417b8059016e 0x2420e86e110fe) (w 0x234269803f00fa 0x11c25e807900c2 0x544061808a80fb 0x141a880f117d6))) (q (q (w 0x23403c894500fa 0x1f425e80a480fb 0x1c7a052c08d008e 0xb1406e80730b0e) (w 0x103c0a884ef013a 0x1ac405281311632 0x11c25e807d083e 0xfc0468079128a)) (q (w 0x1e6044814c80e7 0x1fc3098b25047d 0x9641fc81510c1a 0x1b8443f82ad01d6) (w 0xc8a03ec62f0c86 0xce42108aed002e 0x36402c80e1070e 0x21fc03a86b500fa))))))) (q (q (q (q (q (q (w 0x1cc01f80150dc2 0x171200bc079011a 0x13c5778183070a 0xd40648009009f) (w 0x61407e81db05ee 0x23400b894500e6 0xbdc02780348013 0x140c280fd03b6)) (q (w 0x1cc00b89450012 0x184c04d4009811a 0x26443f83f90c1a 0x42c00c86b50dc2) (w 0xfc0468009002f 0x36c12c82ac8013 0x217c03f80f3138a 0xec029404f8c5e))) (q (q (w 0xc9417b801f005e 0x18bc32e83d3128a 0x2040118062803f 0x8fc14d821106da) (w 0x1840ad80fd0cde 0x2d740c783d3128a 0x1cdc00f800d012a 0x21fc0a484d30b66)) (q (w 0x12c20f86b10dc2 0xfc027862f0c86 0x2712006c08d0012 0x24240a8894500fe) (w 0xe2c006801f81de 0x16c004808d0c5e 0x18bc00f803f0012 0xfc00b8009011a)))) (q (q (q (w 0x280c3814009811a 0x3616287230e3e 0x2292004c0a10011 0x34426986ab01a6) (w 0x5e0468009113e 0x24401a838b02e5 0x134c06987cc803f 0x37c4dd4023812e)) (q (w 0xb4c01287150dee 0x8c3e787f70fe6 0x1ac417b801f0106 0x107c1fc86790c86) (w 0x23402786e10c5e 0x1fa200fc0170012 0x5c046801f009e 0x1fc4e2862e803f))) (q (q (w 0x3bc0a88909128a 0x7e00b808d003e 0xdd403086110fd5 0xad43ef80ad1786) (w 0x4c00d8bc1011a 0x2400f8019002e 0x206c42a82048047 0x1f6440187670fea)) (q (w 0x4400c810b0046 0x7c009801b1782 0x260508009002e 0x4600e80a305dd) (w 0x5e04680770889 0x1c7200ec2c50e35 0x30400e82c506e6 0x7644086a30152))))) (q (q (q (q (w 0xf2450583c3106d 0x19e42b28b63039e 0x16419c401f8dc2 0x88c00f88630842) (w 0x740ed808b0062 0x364070813b00f6 0x4403d84bd002e 0x4600a8009011a)) (q (w 0x4400bc0510029 0x4441487688023 0xf1c0a84011802a 0x46008801501e2) (w 0x36200ec4550c41 0x1343f2401f81e6 0x40ed87550fce 0x1f7a000c18f0fc2))) (q (q (w 0x21c02f80710d72 0x1084042800102a2 0x1bc01885d5143a 0x80c3ef400180ca) (w 0x1a402a801f0002 0x1f7a000c065011a 0x19e43e6877919f6 0x1fc01582150dc2)) (q (w 0x4077890902a2 0x42000c08d00d2 0x2d64053401f8ef6 0x425e808d0047) (w 0x7c0048011008e 0x1f7c1e98620804b 0x21fc06f80e91782 0x7c012814b0dc2)))) (q (q (q (w 0x2400880470002 0x1b8443f801c803f 0xa410a80850fbe 0x3bc48481510056) (w 0x11c000801f000a 0x6004808d0022 0x1a0c01b84950d39 0x59c03586e11116)) (q (w 0x1d4c0bb8c910ca6 0x4c08580570016 0x27a002c01b0032 0x2ec00a400b8036) (w 0x54078800a8023 0x2e0048001000a 0x1c1400ec4bb0079 0xb1438b871d0e36))) (q (q (w 0x2bc3ce401f8baa 0x1a012c7910e56 0xb400f81810652 0x7e0128794800f) (w 0x13040c182a30089 0xbdc210803300ce 0x1da41ba89ed0d72 0x3c4317865d0032)) (q (w 0x9600982070062 0x1fbc3f9801d0fe1 0x1c01680250eb2 0x1a0c00f80050baa) (w 0x1e08580190dc2 0x108441983e10661 0x1c35a888f10c6 0x540858019000a)))))) (q (q (q (q (q (w 0x2404680110016 0x6c06340058002 0x16002800101e6 0x1f7c37086830169) (w 0x640858047000a 0x9a000c0a10002 0x2652001c00300f2 0xc6c02440058062)) (q (w 0x52c0be817302fe 0x32003c001140e 0x251431780bf0cba 0x452004c001011a) (w 0x10dc00481bb164e 0x23402384bd0002 0x163b48005000e 0x44c00282c50071))) (q (q (w 0x3405e40058002 0x3dc0a54007928a 0xd5a002c017000a 0x7ac1ff8a7f0446) (w 0x217c5c380f3086e 0x271416989ce8013 0x1fc5c380090c5e 0x44c079885f00a2)) (q (w 0x2e5e080048013 0x76c0a880430069 0x63c11f866f00fe 0x3f432182f7010a) (w 0x12f401189450c5e 0x245da400d811a 0x217412b81468023 0x4200bc3d7065a)))) (q (q (q (w 0x2c503803f001a 0x402380050012 0x160028349011a 0xe00280030119) (w 0xe6c0a580e10029 0xe05080030002 0x16020806d0029 0x2634e80b11115)) (q (w 0x40c98005079a 0x11c001801b0026 0xb140598014800b 0x1c3698257017e) (w 0x4317865d007e 0x6400283a7011a 0x11cc2b540078006 0x1d4c007888b00ba))) (q (q (w 0x6c00980570d3a 0x4c39b84708017 0x2c07780030036 0x4c004400b8006) (w 0xc01f80098036 0x6c4593400d808e 0x1f9c1bd87e4801f 0xad4283818f09de)) (q (w 0x34007808f010a 0x14003803f0016 0x2f02002c047097a 0x6c0098769079a) (w 0x5a003c0050006 0x1c01f8019074e 0x16001808d000a 0x37443280211205))))) (q (q (w 0xc2c0e180be800f 0x19744f680ab063a 0x110c05c400b8c5e 0x3608380ff056e) (w 0x6c00980b10d39 0x118c3418491000e 0x112c37183790dc2 0x1400180190216)) (q (w 0x1e01f80470002 0x241ba80a10015 0xdd4004400b8032 0x84014800c8013) (w 0x37c20180090126 0x11c01f80070016 0x4c000808d000a 0x30032))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h28 h31 h32 h43 h45 h55 h57 h59 h61 h64 h79 h80 h95 h96 h97 h103 h109 h119 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2520326 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4144,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1069,(R u98 Z2148 98),Z3321⟩,⟨Z310,Z1247,Z2368,Z3735⟩,⟨(R Z613 u80 80),Z1506,Z2671,Z3917⟩,⟨(R u82 Z906 82),(R u45 Z1866 45),(R (R Z2907 u119 119) u128 128),Z4027⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1095 18),Z2223,Z3445⟩,⟨(R Z400 u80 80),(R u82 Z1319 82),Z2446,Z3800⟩,⟨(R u79 Z658 79),(R u32 Z1620 32),(R (R Z2721 u55 55) u61 61),Z3938⟩,⟨Z948,(R u98 Z1943 98),(R u57 Z2972 57),Z4048⟩⟩,⟨⟨Z185,(R (R Z1155 u31 31) u55 55),Z2261,Z3542⟩,⟨(R u65 Z449 65),(R u32 (R u28 Z1395 28) 32),(R (R Z2539 u97 97) u121 121),Z3847⟩,⟨(R u79 Z763 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2761,Z3960⟩,⟨(R u28 (R u18 Z972 18) 28),Z2019,(R (R Z3118 u123 123) u128 128),Z4087⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1200 32),(R (R u45 Z2302 45) u61 61),Z3632⟩,⟨(R u79 Z545 79),(R (R Z1471 u31 31) u61 61),Z2630,Z3885⟩,⟨Z795,(R u34 Z1810 34),Z2801,Z4006⟩,⟨Z1032,Z2064,Z3209,(R Z4116 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4151,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1074,(R u98 Z2157 98),Z3331⟩,⟨(R u79 Z331 79),Z1256,Z2374,Z3759⟩,⟨(R (R Z617 u80 80) u92 92),(R u32 Z1515 32),Z2680,Z3922⟩,⟨(R u82 Z912 82),Z1905,(R u57 Z2920 57),Z4032⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1109 82),Z2241,Z3489⟩,⟨(R Z404 u80 80),(R u82 Z1332 82),(R Z2460 u64 64),Z3813⟩,⟨Z694,(R u34 (R u1 Z1666 1) 34),Z2731,Z3943⟩,⟨Z952,Z1965,Z3007,(R Z4054 u43 43)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1177 u95 95) u119 119),Z2267,Z3579⟩,⟨Z486,(R u28 Z1404 28),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R (R u79 Z772 79) u80 80),(R Z1768 u43 43),Z2776,Z3984⟩,⟨(R u28 (R u18 Z984 18) 28),Z2028,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4099⟩⟩,⟨⟨Z244,Z1214,(R u45 Z2332 45),Z3639⟩,⟨(R u79 Z550 79),Z1490,(R Z2643 u119 119),Z3899⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2859,Z4010⟩,⟨Z1043,Z2094,Z3222,(R Z4120 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4156,Z88,Z88⟩,(R u18 Z1081 18),(R u98 Z2163 98),Z3341⟩,⟨(R u79 Z343 79),(R Z1285 u121 121),Z2382,Z3765⟩,⟨(R u45 Z637 45),Z1534,Z2691,(R Z3928 u103 103)⟩,⟨Z922,(R u34 Z1916 34),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4038 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1119 82),Z2252,Z3496⟩,⟨(R u1 Z421 1),(R u28 Z1343 28),(R (R Z2484 u80 80) u128 128),Z3826⟩,⟨Z704,(R u34 Z1719 34),(R Z2748 u119 119),(R Z3950 u43 43)⟩,⟨Z963,(R Z1983 u55 55),(R Z3016 u121 121),Z4059⟩⟩,⟨⟨(R u1 Z212 1),Z1182,Z2271,Z3596⟩,⟨(R Z510 u66 66),(R u32 (R u28 Z1412 28) 32),(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨(R (R u79 Z776 79) u95 95),Z1792,Z2782,(R Z3993 u103 103)⟩,⟨(R u82 Z1000 82),Z2052,(R u127 Z3165 127),(R Z4106 u103 103)⟩⟩,⟨⟨Z277,Z1227,(R u45 Z2338 45),Z3651⟩,⟨(R u79 Z556 79),(R Z1496 u95 95),Z2652,Z3904⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z2878,Z4016⟩,⟨Z1051,(R u34 Z2119 34),(R Z3227 u128 128),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4161,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1088 18),(R Z2219 u123 123),Z3392⟩,⟨Z377,(R u18 Z1297 18),(R u127 Z2414 127),Z3789⟩,⟨(R u79 Z646 79),Z1546,Z2700,Z3933⟩,⟨Z935,(R u98 Z1932 98),(R u57 Z2966 57),Z4043⟩⟩,⟨⟨Z172,Z1132,Z2256,Z3521⟩,⟨(R u65 Z440 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2488,Z3831⟩,⟨(R Z720 u80 80),(R u98 Z1737 98),Z2753,Z3955⟩,⟨Z967,Z2014,(R u28 Z3087 28),Z4064⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1191 32),(R u45 Z2285 45),Z3617⟩,⟨Z541,Z1455,(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨(R u32 Z791 32),Z1799,Z2793,Z3999⟩,⟨(R Z1021 u92 92),Z2056,(R (R Z3198 u61 61) u64 64),(R Z4110 u103 103)⟩⟩,⟨⟨Z288,Z1235,Z2343,Z3686⟩,⟨(R u28 Z585 28),(R u32 Z1501 32),Z2656,Z3912⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R (R Z2884 u55 55) u64 64),(R Z4022 u103 103)⟩,⟨Z1058,(R u34 Z2131 34),(R u127 Z3255 127),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4145,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,(R u98 Z2151 98),Z3325⟩,⟨Z316,(R u57 Z1248 57),Z2369,Z3739⟩,⟨(R (R Z614 u80 80) u92 92),Z1510,Z2673,Z3918⟩,⟨(R u82 Z907 82),(R u45 Z1867 45),(R (R Z2909 u119 119) u128 128),Z4028⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1103 82),Z2235,Z3451⟩,⟨(R Z401 u80 80),(R u82 Z1322 82),(R Z2456 u64 64),Z3803⟩,⟨(R Z669 u109 109),(R u32 (R u28 Z1623 28) 32),(R (R Z2722 u55 55) u61 61),Z3939⟩,⟨Z949,(R u98 Z1944 98),Z2991,Z4049⟩⟩,⟨⟨(R Z189 u66 66),Z1156,Z2262,Z3543⟩,⟨(R u65 Z450 65),(R u32 (R u28 Z1399 28) 32),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R u79 Z765 79),Z1746,Z2762,Z3981⟩,⟨(R u18 Z974 18),Z2020,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4091⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1202 32),Z2329,Z3633⟩,⟨Z546,(R (R Z1473 u31 31) u61 61),Z2636,Z3886⟩,⟨(R u32 Z796 32),(R u34 Z1811 34),Z2802,Z4007⟩,⟨Z1037,(R u57 (R u45 Z2070 45) 57),Z3211,(R Z4117 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4152,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1075,(R u98 Z2158 98),Z3335⟩,⟨Z332,Z1262,Z2375,Z3762⟩,⟨Z618,(R u32 Z1516 32),Z2681,Z3923⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),(R u57 Z2921 57),Z4033⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1113 82),Z2242,Z3491⟩,⟨(R Z405 u80 80),(R u82 Z1334 82),Z2463,Z3816⟩,⟨Z695,(R u34 (R u1 Z1668 1) 34),Z2735,Z3944⟩,⟨Z960,Z1971,Z3010,Z4056⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1179 u95 95) u119 119),Z2268,Z3589⟩,⟨Z497,(R u32 (R u28 Z1406 28) 32),(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R Z1770 u43 43),Z2778,Z3985⟩,⟨(R u28 (R u18 Z985 18) 28),Z2029,(R (R Z3123 u92 92) u128 128),Z4101⟩⟩,⟨⟨(R Z272 u2 2),Z1215,(R u45 Z2333 45),Z3641⟩,⟨(R u79 Z551 79),Z1491,(R (R Z2645 u119 119) u123 123),Z3900⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2871,Z4013⟩,⟨Z1044,(R (R (R Z2111 u97 97) u109 109) u121 121),(R Z3224 u128 128),(R Z4122 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4157,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1082 18),Z2205,Z3357⟩,⟨(R Z349 u103 103),(R Z1286 u121 121),(R u63 (R u45 Z2385 45) 63),Z3773⟩,⟨(R u45 Z638 45),Z1535,Z2696,(R Z3929 u43 43)⟩,⟨Z924,(R u34 Z1917 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4039 u43 43)⟩⟩,⟨⟨Z139,(R u82 Z1120 82),Z2253,Z3498⟩,⟨(R u1 Z424 1),(R (R Z1367 u31 31) u59 59),(R (R Z2485 u80 80) u128 128),Z3827⟩,⟨Z716,(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),Z3952⟩,⟨Z964,(R Z1984 u55 55),Z3071,Z4060⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1184 32),Z2273,Z3613⟩,⟨Z512,(R u32 (R u28 Z1413 28) 32),Z2594,Z3874⟩,⟨Z788,(R (R Z1793 u97 97) u103 103),Z2783,(R Z3994 u103 103)⟩,⟨(R u82 Z1008 82),Z2053,(R (R Z3175 u109 109) u121 121),(R Z4107 u103 103)⟩⟩,⟨⟨Z281,(R Z1229 u96 96),(R u45 Z2339 45),Z3680⟩,⟨(R u79 Z557 79),(R Z1497 u95 95),Z2653,(R Z3906 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),(R (R Z2880 u55 55) u64 64),Z4017⟩,⟨Z1052,(R u34 Z2122 34),Z3228,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4163,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),(R Z2220 u123 123),Z3397⟩,⟨Z378,(R u28 (R u18 Z1299 18) 28),(R u127 (R u79 Z2418 79) 127),Z3794⟩,⟨(R u79 Z647 79),(R Z1552 u96 96),Z2706,Z3934⟩,⟨Z936,(R u98 Z1936 98),(R u57 Z2968 57),Z4044⟩⟩,⟨⟨Z173,(R (R Z1151 u31 31) u55 55),Z2257,Z3524⟩,⟨(R u65 Z443 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u57 Z2499 57),Z3832⟩,⟨(R Z721 u80 80),(R u98 Z1739 98),Z2755,Z3956⟩,⟨Z969,Z2016,(R u28 Z3091 28),(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z227 65),Z1192,(R (R u45 Z2297 45) u61 61),Z3618⟩,⟨Z542,Z1464,(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨Z792,(R u34 Z1800 34),Z2794,Z4000⟩,⟨Z1023,Z2057,(R (R Z3199 u61 61) u64 64),(R Z4112 u103 103)⟩⟩,⟨⟨Z289,(R u57 Z1239 57),Z2344,Z3688⟩,⟨Z595,(R u32 Z1502 32),Z2664,Z3913⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),Z2897,(R Z4023 u43 43)⟩,⟨Z1063,(R u34 Z2132 34),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1071,(R u98 Z2152 98),Z3327⟩,⟨Z319,(R u57 Z1251 57),Z2370,Z3756⟩,⟨(R Z615 u92 92),(R u32 Z1513 32),Z2678,Z3920⟩,⟨(R u82 Z909 82),Z1868,(R (R Z2910 u119 119) u128 128),Z4029⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1107 82),Z2236,Z3456⟩,⟨Z402,(R u82 Z1323 82),(R Z2458 u64 64),Z3806⟩,⟨Z671,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),Z3941⟩,⟨Z950,(R u98 Z1948 98),Z3003,Z4051⟩⟩,⟨⟨(R Z190 u66 66),Z1167,Z2265,Z3561⟩,⟨(R u65 Z452 65),(R u32 (R u28 Z1400 28) 32),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R u79 Z768 79),Z1752,Z2767,Z3982⟩,⟨(R u28 (R u18 Z981 18) 28),Z2021,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4093⟩⟩,⟨⟨(R u65 Z238 65),Z1211,(R u45 Z2330 45),Z3635⟩,⟨Z547,Z1478,(R (R Z2641 u119 119) u123 123),Z3895⟩,⟨(R u32 Z797 32),(R u34 Z1813 34),Z2804,Z4008⟩,⟨Z1038,(R u57 Z2074 57),Z3220,(R Z4118 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u98 Z2160 98),Z3337⟩,⟨(R u79 Z334 79),Z1264,(R Z2377 u109 109),Z3763⟩,⟨(R u45 Z627 45),Z1532,Z2682,Z3924⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),(R u57 Z2922 57),Z4034⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1114 82),(R Z2247 u43 43),Z3493⟩,⟨Z406,(R Z1337 u92 92),Z2472,Z3817⟩,⟨Z702,(R u34 (R u1 Z1669 1) 34),Z2744,Z3945⟩,⟨Z961,(R Z1979 u55 55),(R Z3013 u121 121),Z4057⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1180 u95 95) u119 119),Z2269,Z3591⟩,⟨Z498,(R u32 (R u28 Z1407 28) 32),(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),Z1780,Z2779,Z3986⟩,⟨(R u82 Z997 82),Z2031,(R u127 Z3152 127),(R (R Z4103 u43 43) u103 103)⟩⟩,⟨⟨Z275,Z1218,(R u45 Z2335 45),Z3642⟩,⟨Z554,(R Z1494 u95 95),(R (R Z2646 u119 119) u123 123),Z3901⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2872,Z4014⟩,⟨Z1046,(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3225 u128 128),(R Z4123 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4158,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1083 18),(R Z2217 u123 123),Z3359⟩,⟨Z353,Z1288,(R u63 Z2390 63),Z3774⟩,⟨(R Z639 u15 15),Z1536,Z2697,Z3931⟩,⟨Z926,(R u34 Z1918 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4041⟩⟩,⟨⟨Z141,Z1126,Z2254,Z3500⟩,⟨(R u65 Z434 65),Z1381,(R (R Z2486 u80 80) u128 128),Z3829⟩,⟨(R Z718 u80 80),(R u98 Z1735 98),(R Z2750 u119 119),Z3953⟩,⟨Z965,Z2011,Z3085,Z4061⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1187 32),Z2275,Z3614⟩,⟨(R (R Z534 u15 15) u43 43),Z1447,Z2597,Z3875⟩,⟨(R u32 Z789 32),(R (R Z1794 u97 97) u103 103),Z2787,(R Z3995 u43 43)⟩,⟨(R u82 Z1009 82),Z2054,Z3177,(R Z4108 u103 103)⟩⟩,⟨⟨Z282,(R Z1230 u96 96),Z2341,Z3682⟩,⟨Z558,(R Z1499 u95 95),Z2654,(R Z3907 u43 43)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),(R (R Z2881 u55 55) u64 64),Z4018⟩,⟨Z1053,(R u34 Z2125 34),(R Z3229 u128 128),Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1093 18),(R Z2221 u123 123),Z3399⟩,⟨Z383,(R u28 (R u18 Z1302 18) 28),(R u127 (R u79 Z2427 79) 127),Z3795⟩,⟨Z652,(R u32 (R u28 Z1617 28) 32),Z2710,Z3935⟩,⟨Z938,(R u98 Z1937 98),(R u57 Z2969 57),Z4045⟩⟩,⟨⟨Z175,(R (R Z1153 u31 31) u55 55),Z2258,Z3536⟩,⟨(R u65 Z446 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2511,Z3835⟩,⟨Z722,(R u98 Z1740 98),Z2756,Z3957⟩,⟨Z970,Z2017,(R (R Z3092 u59 59) u64 64),(R Z4081 u43 43)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1196 32),(R (R u45 Z2299 45) u61 61),Z3619⟩,⟨(R u79 Z543 79),(R (R Z1469 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨(R u32 Z793 32),(R u34 Z1801 34),Z2795,Z4003⟩,⟨Z1025,(R Z2059 u103 103),(R (R Z3200 u61 61) u64 64),(R Z4113 u103 103)⟩⟩,⟨⟨Z293,(R u57 Z1242 57),Z2345,Z3726⟩,⟨Z600,(R u32 Z1503 32),Z2665,Z3914⟩,⟨(R u82 Z902 82),Z1852,Z2898,Z4025⟩,⟨Z1064,(R u34 Z2134 34),Z3317,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4150,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1072,(R u98 Z2154 98),Z3328⟩,⟨(R u79 Z328 79),(R u57 Z1254 57),Z2371,Z3758⟩,⟨(R (R Z616 u80 80) u92 92),(R u32 Z1514 32),Z2679,Z3921⟩,⟨(R u82 Z910 82),(R (R (R Z1900 u97 97) u103 103) u109 109),(R Z2911 u128 128),Z4030⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1108 82),Z2240,Z3488⟩,⟨(R Z403 u80 80),(R u82 Z1331 82),(R Z2459 u64 64),Z3810⟩,⟨Z691,(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3942⟩,⟨Z951,(R u98 Z1949 98),Z3004,(R Z4053 u103 103)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1176 u95 95),Z2266,Z3574⟩,⟨Z455,(R u32 (R u28 Z1401 28) 32),(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1765,Z2768,Z3983⟩,⟨(R u18 Z983 18),Z2025,(R (R Z3121 u92 92) u123 123),Z4095⟩⟩,⟨⟨(R u65 Z239 65),Z1212,(R u45 Z2331 45),Z3637⟩,⟨Z548,Z1479,(R (R Z2642 u119 119) u123 123),Z3896⟩,⟨Z830,(R u34 Z1814 34),Z2805,Z4009⟩,⟨Z1039,(R u57 (R u45 Z2083 45) 57),Z3221,(R Z4119 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4154,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1077 18),(R u98 Z2161 98),Z3339⟩,⟨(R u79 Z340 79),Z1273,(R Z2380 u109 109),Z3764⟩,⟨(R u45 Z628 45),Z1533,Z2690,Z3926⟩,⟨Z917,(R u34 Z1911 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4036⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1115 82),Z2250,Z3495⟩,⟨(R u1 Z417 1),Z1341,(R Z2482 u128 128),Z3823⟩,⟨Z703,(R u34 Z1716 34),(R Z2747 u119 119),(R Z3949 u103 103)⟩,⟨Z962,(R Z1982 u55 55),(R Z3015 u121 121),Z4058⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1181 u95 95) u119 119),Z2270,Z3595⟩,⟨(R Z509 u66 66),(R u32 (R u28 Z1411 28) 32),(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),Z1781,Z2781,Z3989⟩,⟨(R u82 Z999 82),Z2051,(R u127 Z3154 127),(R Z4105 u103 103)⟩⟩,⟨⟨Z276,Z1224,(R u45 Z2336 45),Z3644⟩,⟨(R u79 Z555 79),(R Z1495 u95 95),Z2647,Z3902⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),Z2875,Z4015⟩,⟨Z1048,Z2117,(R Z3226 u128 128),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4160,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),Z2218,Z3378⟩,⟨Z369,(R u28 (R u18 Z1290 18) 28),(R u63 (R u45 Z2396 45) 63),Z3787⟩,⟨(R u79 Z645 79),Z1545,Z2699,Z3932⟩,⟨Z934,(R u34 Z1922 34),Z2965,Z4042⟩⟩,⟨⟨(R Z165 u2 2),Z1129,Z2255,Z3517⟩,⟨(R u65 Z437 65),(R (R Z1388 u92 92) u95 95),(R (R Z2487 u80 80) u128 128),Z3830⟩,⟨(R Z719 u80 80),(R u98 Z1736 98),(R Z2752 u119 119),Z3954⟩,⟨Z966,Z2013,(R u28 Z3086 28),Z4063⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1190 32),(R u45 Z2281 45),Z3615⟩,⟨(R u79 Z539 79),Z1452,(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨Z790,(R (R Z1795 u97 97) u103 103),Z2788,(R Z3996 u43 43)⟩,⟨(R u82 Z1012 82),Z2055,Z3195,(R Z4109 u103 103)⟩⟩,⟨⟨Z287,(R Z1234 u96 96),Z2342,Z3684⟩,⟨Z562,Z1500,Z2655,Z3909⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),(R (R Z2883 u55 55) u64 64),Z4020⟩,⟨Z1057,(R u34 Z2128 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4167,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),(R Z2222 u123 123),Z3422⟩,⟨Z386,(R u28 (R u18 Z1303 18) 28),Z2435,Z3799⟩,⟨(R u79 Z656 79),(R u32 (R u28 Z1618 28) 32),Z2719,Z3936⟩,⟨Z941,(R u98 Z1942 98),(R u57 Z2971 57),Z4046⟩⟩,⟨⟨Z184,(R (R Z1154 u31 31) u55 55),Z2259,Z3540⟩,⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),(R (R Z2538 u97 97) u121 121),Z3837⟩,⟨(R Z723 u80 80),(R u98 Z1742 98),Z2757,Z3959⟩,⟨(R u18 Z971 18),Z2018,Z3111,Z4085⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1197 32),(R (R u45 Z2300 45) u61 61),Z3620⟩,⟨(R u79 Z544 79),(R (R Z1470 u31 31) u61 61),Z2624,Z3884⟩,⟨(R u32 Z794 32),(R u34 Z1802 34),Z2799,Z4005⟩,⟨Z1027,(R Z2060 u103 103),(R (R Z3201 u61 61) u64 64),(R Z4115 u43 43)⟩⟩,⟨⟨Z300,(R u57 Z1245 57),Z2367,Z3733⟩,⟨(R (R Z612 u80 80) u92 92),(R u32 Z1504 32),Z2670,Z3916⟩,⟨(R u82 Z903 82),(R u45 Z1854 45),(R (R Z2906 u119 119) u128 128),Z4026⟩,⟨Z1065,(R u98 Z2145 98),Z3318,Z4143⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
