import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s1091536 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1908841) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 4362346513) (lf 1121531563521933528) (lf 4362346513) (lf 4362346513)) (node (lf 1414163272302936090) (lf 3539291) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14832804051) (lf 12214337590) (lf 14832804051) (lf 14832804051))) (node (node (lf 112159850864778) (lf 129758144512170) (lf 112159850864778) (lf 112159850864778)) (node (lf 1450151) (lf 1024097) (lf 1450151) (lf 1450151)) (node (lf 1745097) (lf 3424627) (lf 1745097) (lf 1745097)) (node (lf 123709622493337) (lf 15435874368) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1237015) (lf 1085497268139327664) (lf 1237015) (lf 1237015)) (node (lf 96768768655502) (lf 3408159) (lf 96768768655502) (lf 96768768655502)) (node (lf 5302231115) (lf 136349106503696) (lf 5302231115) (lf 5302231115)) (node (lf 123709890863261) (lf 128657893703776) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 1286173) (lf 136355885498580) (lf 1286173) (lf 1286173)) (node (lf 1396146124410372118) (lf 3227973) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 62127843434513) (lf 136349911810076) (lf 62127843434513) (lf 62127843434513)) (node (lf 1013431976446263456) (lf 136355548954736) (lf 1013431976446263456) (lf 1013431976446263456)))) (node (node (node (lf 2617368583) (lf 16175145191) (lf 2617368583) (lf 2617368583)) (node (lf 53330676293657) (lf 1121530463204868280) (lf 53330676293657) (lf 53330676293657)) (node (lf 102816283967642) (lf 3408231) (lf 102816283967642) (lf 102816283967642)) (node (lf 16443482325) (lf 131953610063926) (lf 16443482325) (lf 16443482325))) (node (node (lf 7674638247921714299016) (lf 132507057873101) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1908913) (lf 991297) (lf 1908913) (lf 1908913)) (node (lf 5302198343) (lf 3252619) (lf 5302198343) (lf 5302198343)) (node (lf 136904298930329) (lf 16643981376) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 450583) (lf 1666395090623021106) (lf 450583) (lf 450583)) (node (lf 16174686383) (lf 3326245) (lf 16174686383) (lf 16174686383)) (node (lf 14027432139) (lf 10201071640) (lf 14027432139) (lf 14027432139)) (node (lf 1843297) (lf 138553498501216) (lf 1843297) (lf 1843297))) (node (node (lf 157232310468630) (lf 16712130791) (lf 157232310468630) (lf 157232310468630)) (node (lf 1107986125593821334) (lf 3457359) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 132506252353737) (lf 16107044899) (lf 132506252353737) (lf 132506252353737)) (node (lf 133606435250403) (lf 138555109113976) (lf 133606435250403) (lf 133606435250403)))) (node (node (node (lf 10268844169) (lf 16175145161) (lf 10268844169) (lf 10268844169)) (node (lf 123705863905425) (lf 139104127525053) (lf 123705863905425) (lf 123705863905425)) (node (lf 68723570860061) (lf 3309929) (lf 68723570860061) (lf 68723570860061)) (node (lf 188022394601494) (lf 123157785346106) (lf 188022394601494) (lf 188022394601494))) (node (node (lf 12013723795) (lf 138554371817676) (lf 12013723795) (lf 12013723795)) (node (lf 10994520700901422022666) (lf 3162371) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1646665) (lf 83572547584016) (lf 1646665) (lf 1646665)) (node (lf 190221686226970) (lf 827470) (lf 190221686226970) (lf 190221686226970))) (node (node (lf 7969822190145161576596) (lf 1099011914909499570) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 63225610018867) (lf 3506487) (lf 63225610018867) (lf 63225610018867)) (node (lf 15906513101) (lf 136349643374616) (lf 15906513101) (lf 15906513101)) (node (lf 123710025179297) (lf 133056342933606) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1318945) (lf 16577781943) (lf 1318945) (lf 1318945)) (node (lf 66524279136281) (lf 3424599) (lf 66524279136281) (lf 66524279136281)) (node (lf 1008921229187940496) (lf 1425486) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 958565))) (node (node (node (lf 10403045515) (lf 1630362445917470762) (lf 10403045515) (lf 10403045515)) (node (lf 1368103) (lf 2023647) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 3506539) (lf 614467) (lf 614467)) (node (lf 5973385241) (lf 548928) (lf 5973385241) (lf 5973385241))) (node (node (lf 14161436819) (lf 132506990739664) (lf 14161436819) (lf 14161436819)) (node (lf 128655344099466) (lf 3482023) (lf 128655344099466) (lf 128655344099466)) (node (lf 15638077641) (lf 123154966773776) (lf 15638077641) (lf 15638077641)) (node (lf 105181121531399715324264476) (lf 16241279054) (lf 105181121531399715324264476) (lf 105181121531399715324264476))) (node (node (lf 237595) (lf 139104933028083) (lf 237595) (lf 237595)) (node (lf 133053390676114) (lf 3522875) (lf 133053390676114) (lf 133053390676114)) (node (lf 1504246261309063182) (lf 10469621788) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 123709622460577) (lf 133056611369066) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 6509830173) (lf 136905775554793) (lf 6509830173) (lf 6509830173)) (node (lf 136901614297241) (lf 3391835) (lf 136901614297241) (lf 136901614297241)) (node (lf 679955) (lf 16107552880) (lf 679955) (lf 679955)) (lf 1108013067185963174)))) (node (node (node (node (lf 1204359) (lf 13282196226605860028488) (lf 1204359) (lf 1204359)) (node (lf 6509830161) (lf 1121531563521933496) (lf 6509830161) (lf 6509830161)) (node (lf 103916399648939) (lf 3244381) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832836821) (lf 12214452278) (lf 14832836821) (lf 14832836821))) (node (node (lf 112160656171146) (lf 129207784521898) (lf 112160656171146) (lf 112160656171146)) (node (lf 1515687) (lf 1024065) (lf 1515687) (lf 1515687)) (node (lf 1745101) (lf 3473779) (lf 1745101) (lf 1745101)) (node (lf 136903762026649) (lf 15704342592) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 3691192343) (lf 1990771) (lf 3691192343) (lf 3691192343)) (node (lf 96218677297294) (lf 3440927) (lf 96218677297294) (lf 96218677297294)) (node (lf 7181295691) (lf 138548129792016) (lf 7181295691) (lf 7181295691)) (node (lf 139103322218653) (lf 131956428636256) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 85837127663781805736280084) (lf 138554908754132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1107986675685277862) (lf 3293509) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 132506252353741) (lf 138548935098396) (lf 132506252353741) (lf 132506252353741)) (node (lf 1013430876934635680) (lf 138554572243056) (lf 1013430876934635680) (lf 1013430876934635680)))) (node (node (node (lf 11208351879) (lf 16712016103) (lf 11208351879) (lf 11208351879)) (node (lf 53330676293649) (lf 2072701) (lf 53330676293649) (lf 53330676293649)) (node (lf 1548349) (lf 3424615) (lf 1548349) (lf 1548349)) (node (lf 16443416725) (lf 136351656640566) (lf 16443416725) (lf 16443416725))) (node (node (lf 7674638256168252850316) (lf 139104127639757) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1908921) (lf 925793) (lf 1908921) (lf 1908921)) (node (lf 6912860231) (lf 3449251) (lf 6912860231) (lf 6912860231)) (node (lf 136903761928345) (lf 16912449600) (lf 136903761928345) (lf 136903761928345))) (node (node (lf 100065692762246) (lf 1108019665061036242) (lf 100065692762246) (lf 100065692762246)) (node (lf 132503030849681) (lf 3309867) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832738507) (lf 10201186328) (lf 14832738507) (lf 14832738507)) (node (lf 123710025212121) (lf 16107044965) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 157232310468622) (lf 16712130743) (lf 157232310468622) (lf 157232310468622)) (node (lf 1515577) (lf 3490127) (lf 1515577) (lf 1515577)) (node (lf 123709085524113) (lf 12215238710) (lf 123709085524113) (lf 123709085524113)) (lf 15705358563))) (node (node (node (lf 110511187435657) (lf 16712016073) (lf 110511187435657) (lf 110511187435657)) (node (lf 88521156264080) (lf 139104597410012) (lf 88521156264080) (lf 88521156264080)) (node (lf 139100906021021) (lf 3391851) (lf 139100906021021) (lf 139100906021021)) (node (lf 188022394503190) (lf 131953878499386) (lf 188022394503190) (lf 188022394503190))) (node (node (lf 14161207443) (lf 7584194641) (lf 14161207443) (lf 14161207443)) (node (lf 129205167055019) (lf 3293443) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027399367) (lf 85771570872336) (lf 14027399367) (lf 14027399367)) (node (lf 190221015138330) (lf 15435874382) (lf 190221015138330) (lf 190221015138330))) (node (node (lf 7969822190145161576584) (lf 2007157) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 63225878470707) (lf 3522871) (lf 63225878470707) (lf 63225878470707)) (node (lf 15906611405) (lf 138548666662936) (lf 15906611405) (lf 15906611405)) (node (lf 123709890961617) (lf 136354877866086) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 2214830105) (lf 1117028513516142774) (lf 2214830105) (lf 2214830105)) (node (lf 66524816023577) (lf 3473751) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728595) (lf 15033811040) (lf 1728595) (lf 1728595)) (lf 1612345848116297798))) (node (node (node (lf 11476787339) (lf 1630362445917274154) (lf 11476787339) (lf 11476787339)) (node (lf 12282355879) (lf 2015454) (lf 12282355879) (lf 12282355879)) (node (lf 680003) (lf 3539307) (lf 680003) (lf 680003)) (node (lf 6510288921) (lf 639040) (lf 6510288921) (lf 6510288921))) (node (node (lf 86321931657363) (lf 132506990739632) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234859) (lf 3514795) (lf 7315234859) (lf 7315234859)) (node (lf 15638143177) (lf 126453501706256) (lf 15638143177) (lf 15638143177)) (node (lf 139103322218709) (lf 16643981390) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 3959660571) (lf 136905641320661) (lf 3959660571) (lf 3959660571)) (node (lf 7852171315) (lf 3522881) (lf 7852171315) (lf 7852171315)) (node (lf 1504246261309030414) (lf 123155772080156) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 1013431976714764496) (lf 136355146301546) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2214797329) (lf 136905775554777) (lf 2214797329) (lf 2214797329)) (node (lf 16711622809) (lf 3440987) (lf 16711622809) (lf 16711622809)) (node (lf 14228807826) (lf 16241770610) (lf 14228807826) (lf 14228807826)) (lf 1044962122311188646)))) (node (node (node (node (lf 1204363) (lf 136905372803303) (lf 1204363) (lf 1204363)) (node (lf 6510092321) (lf 1121531563521802424) (lf 6510092321) (lf 6510092321)) (node (lf 103366643826858) (lf 3318163) (lf 103366643826858) (lf 103366643826858)) (node (lf 16443449557) (lf 123157516910646) (lf 16443449557) (lf 16443449557))) (node (node (lf 1171471) (lf 1941613) (lf 1171471) (lf 1171471)) (node (lf 1908903) (lf 991345) (lf 1908903) (lf 1908903)) (node (lf 14228750536) (lf 3506547) (lf 14228750536) (lf 14228750536)) (node (lf 136904298930377) (lf 16107044928) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 204823) (lf 1666395641519816786) (lf 204823) (lf 204823)) (node (lf 1450033) (lf 3473695) (lf 1450033) (lf 1450033)) (node (lf 5302214667) (lf 85772107743256) (lf 5302214667) (lf 5302214667)) (node (lf 1135028616360984732) (lf 133055940280416) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 8117288054694580748428) (lf 138555110105300) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1107986675685277846) (lf 3408207) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709085556881) (lf 524323) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859683) (lf 136355683172466) (lf 1859683) (lf 1859683)))) (node (node (node (lf 11208417415) (lf 136905372803273) (lf 11208417415) (lf 11208417415)) (node (lf 123705863938201) (lf 139104664527069) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026781) (lf 3457383) (lf 35738222026781) (lf 35738222026781)) (node (lf 5973368903) (lf 138550679928886) (lf 5973368903) (lf 5973368903))) (node (node (lf 3422773267) (lf 139104396091597) (lf 3422773267) (lf 3422773267)) (node (lf 1044936280432230536) (lf 925761) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302181895) (lf 3187075) (lf 5302181895) (lf 5302181895)) (node (lf 190221686292554) (lf 16107044931) (lf 190221686292554) (lf 190221686292554))) (node (node (lf 1253401) (lf 1108019665061036210) (lf 1253401) (lf 1253401)) (node (lf 16174686353) (lf 3408183) (lf 16174686353) (lf 16174686353)) (node (lf 15906480331) (lf 123155503644696) (lf 15906480331) (lf 15906480331)) (node (lf 123710025212113) (lf 128658296356966) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 157232310435854) (lf 16577880295) (lf 157232310435854) (lf 157232310435854)) (node (lf 35737953558553) (lf 3539279) (lf 35737953558553) (lf 35737953558553)) (node (lf 132505178546321) (lf 12483674170) (lf 132505178546321) (lf 132505178546321)) (lf 16242229475))) (node (node (node (lf 1812062219) (lf 1925227) (lf 1812062219) (lf 1812062219)) (node (lf 352291) (lf 139104597278908) (lf 352291) (lf 352291)) (node (lf 12685099164) (lf 3441003) (lf 12685099164) (lf 12685099164)) (node (lf 188021991850006) (lf 136351925076026) (lf 188021991850006) (lf 188021991850006))) (node (node (lf 12013756563) (lf 132507057856721) (lf 12013756563) (lf 12013756563)) (node (lf 129205167022219) (lf 3350935) (lf 129205167022219) (lf 129205167022219)) (node (lf 14564270279) (lf 9664200720) (lf 14564270279) (lf 14564270279)) (node (lf 1810525) (lf 15704342606) (lf 1810525) (lf 1810525))) (node (node (lf 7969822190145161560200) (lf 68727597867123) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 102266796662930) (lf 3391803) (lf 102266796662930) (lf 102266796662930)) (node (lf 15906480269) (lf 100066027552796) (lf 15906480269) (lf 15906480269)) (node (lf 123709890961569) (lf 138553901154406) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 2214830097) (lf 2039929) (lf 2214830097) (lf 2214830097)) (node (lf 12416639129) (lf 3490135) (lf 12416639129) (lf 12416639129)) (node (lf 696403) (lf 15436464230) (lf 696403) (lf 696403)) (lf 1612345298024710182))) (node (node (node (lf 13624500363) (lf 1630361895557480490) (lf 13624500363) (lf 13624500363)) (node (lf 15503581351) (lf 1024121) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565911115726914) (lf 3482023) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 5973286937) (lf 15033172032) (lf 5973286937) (lf 5973286937))) (node (node (lf 117108525703317) (lf 132506990543024) (lf 117108525703317) (lf 117108525703317)) (node (lf 96768768688294) (lf 3547567) (lf 96768768688294) (lf 96768768688294)) (node (lf 15638012041) (lf 128652524994576) (lf 15638012041) (lf 15638012041)) (node (lf 123709890928797) (lf 16912449614) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 221203) (lf 139104664576213) (lf 221203) (lf 221203)) (node (lf 1396146674501828630) (lf 3547567) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 1504245711217672206) (lf 126454307012636) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 1013431976714764448) (lf 138554169589866) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 4362346521) (lf 136905775456473) (lf 4362346521) (lf 4362346521)) (node (lf 32439015923739) (lf 3473755) (lf 32439015923739) (lf 32439015923739)) (node (lf 1744981) (lf 16644423800) (lf 1744981) (lf 1744981)) (lf 1108013067185733798)))) (node (node (node (node (lf 9799024774) (lf 132506789404873) (lf 9799024774) (lf 9799024774)) (node (lf 35736342700049) (lf 1121531562716496056) (lf 35736342700049) (lf 35736342700049)) (node (lf 103366643761306) (lf 3514795) (lf 103366643761306) (lf 103366643761306)) (node (lf 14564368533) (lf 126456051843126) (lf 14564368533) (lf 14564368533))) (node (node (lf 5301739535) (lf 139104396091627) (lf 5301739535) (lf 5301739535)) (node (lf 1515697) (lf 991329) (lf 1515697) (lf 1515697)) (node (lf 1630279) (lf 3342709) (lf 1630279) (lf 1630279)) (node (lf 123709622395033) (lf 16241279040) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 3691192343) (lf 1666395641519685682) (lf 3691192343) (lf 3691192343)) (node (lf 35737416605713) (lf 3522847) (lf 35737416605713) (lf 35737416605713)) (node (lf 13691871370) (lf 100065759117336) (lf 13691871370) (lf 13691871370)) (node (lf 1835231) (lf 136354475212896) (lf 1835231) (lf 1835231))) (node (node (lf 1812127759) (lf 16712130803) (lf 1812127759) (lf 1812127759)) (node (lf 1107986675685179542) (lf 3440975) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 132505178579089) (lf 639011) (lf 132505178579089) (lf 132505178579089)) (node (lf 63229100089443) (lf 138554706460786) (lf 63229100089443) (lf 63229100089443)))) (node (node (node (lf 13356032135) (lf 16712081641) (lf 13356032135) (lf 13356032135)) (node (lf 123705863938193) (lf 139104664527037) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723839311931) (lf 3506535) (lf 68723839311931) (lf 68723839311931)) (node (lf 188022394601542) (lf 12482773050) (lf 188022394601542) (lf 188022394601542))) (node (node (lf 12013707411) (lf 131957302051020) (lf 12013707411) (lf 12013707411)) (node (lf 1400875) (lf 794689) (lf 1400875) (lf 1400875)) (node (lf 13423403142) (lf 3416479) (lf 13423403142) (lf 13423403142)) (node (lf 190221686292506) (lf 15033172046) (lf 190221686292506) (lf 190221686292506))) (node (node (lf 48929945346069) (lf 1108019665060905138) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466419) (lf 3424567) (lf 1466419) (lf 1466419)) (node (lf 14832771277) (lf 131951596797976) (lf 14832771277) (lf 14832771277)) (node (lf 123710025179345) (lf 131956831289446) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 157231907782670) (lf 16577880247) (lf 157231907782670) (lf 157231907782670)) (node (lf 66524816023607) (lf 3408215) (lf 66524816023607) (lf 66524816023607)) (node (lf 132506252353681) (lf 1425472) (lf 132506252353681) (lf 132506252353681)) (lf 16242262243))) (node (node (node (lf 11476770955) (lf 1630362445917470794) (lf 11476770955) (lf 11476770955)) (node (lf 1315106070263595042) (lf 139104060407996) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 11806208974138999439392) (lf 3457387) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1777753) (lf 138550948364346) (lf 1777753) (lf 1777753))) (node (node (lf 14161240211) (lf 132507057660081) (lf 14161240211) (lf 14161240211)) (node (lf 128654538793098) (lf 3449251) (lf 128654538793098) (lf 128654538793098)) (node (lf 14564335817) (lf 9664315408) (lf 14564335817) (lf 14564335817)) (node (lf 8389369885) (lf 16107044942) (lf 8389369885) (lf 8389369885))) (node (node (lf 1269787) (lf 112434676557187076642734132) (lf 1269787) (lf 1269787)) (node (lf 133053122240658) (lf 3440955) (lf 133053122240658) (lf 133053122240658)) (node (lf 1504246261309063238) (lf 10469507100) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 123709890896033) (lf 131957099724906) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 4362346525) (lf 8121032793) (lf 4362346525) (lf 4362346525)) (node (lf 16711622839) (lf 3539287) (lf 16711622839) (lf 16711622839)) (node (lf 942163) (lf 15704899690) (lf 942163) (lf 942163)) (lf 1108013067185963206))) (node (node (node (lf 112710479126669) (lf 129758144512202) (lf 112710479126669) (lf 112710479126669)) (node (lf 15503646887) (lf 1024113) (lf 15503646887) (lf 15503646887)) (node (lf 1679561) (lf 3391859) (lf 1679561) (lf 1679561)) (node (lf 136904298930389) (lf 827456) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 116558702747794) (lf 132506722107568) (lf 116558702747794) (lf 116558702747794)) (node (lf 96768768688270) (lf 3522845) (lf 96768768688270) (lf 96768768688270)) (node (lf 1663051) (lf 131951059927056) (lf 1663051) (lf 1663051)) (node (lf 139103322218701) (lf 126458870415456) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 483355) (lf 139104933028053) (lf 483355) (lf 483355)) (node (lf 1396146674501730326) (lf 3178821) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 1712209) (lf 131951865233436) (lf 1712209) (lf 1712209)) (node (lf 1013431976714698912) (lf 133057014022256) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 6509830169) (lf 136905641238745) (lf 6509830169) (lf 6509830169)) (node (lf 1414163272303001626) (lf 3490139) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 14564368595) (lf 16912859260) (lf 14564368595) (lf 14564368595)) (lf 1108012517094375590)))))
set_option maxRecDepth 65536 in
private def p1091536 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a21f5c1370249 0xaf416d43ed80be 0xae615c830c85b7 0x3a607480a301c9) (w 0x30a163c2bd058d 0x20419c430d8166 0x2341ce43ef810a 0xfce113823887e3)) (q (w 0xfd61d58113071d 0x7821fbc31d05d1 0xabc1a643f982d2 0xc1c17543fb8692) (w 0xade15b82ce85d7 0xf22167c32f05a9 0x6ec09242d58546 0xaec16843c9837e))) (q (q (w 0xb4619582f08577 0xff60c982f18586 0xb9a15bc2b70585 0xad416443ff85a2) (w 0x9641424097812e 0x3fc16782cc856b 0xcbc17c40e181c2 0x6bc166c2ef0593)) (q (w 0xa8c14e83a8859f 0xf5410283e28803 0x99c12c82808807 0xa9415683a8880b) (w 0x56c1fb82c4880f 0xe7415383a88813 0xabc15483c68817 0xae417943c78816)))) (q (q (q (w 0x10361fe806c8817 0x436087810d06c5 0x8fa087c0a5047d 0xc82207c1370276) (w 0xb5e16b84118656 0xc7a158c32d0561 0xcbc184432d865e 0x3bc1a84309863e)) (q (w 0xaf416c40ef81da 0xb6605980be857b 0x7b218fc2270525 0x7b2209c26904ce) (w 0xc5a20ac26f04e2 0x28405f4317863a 0x3fe06980fe882f 0x8ba189c32f0625))) (q (q (w 0xcac18a4419846e 0xc8612282170642 0xc2a078c0f10751 0xa041d4430b8656) (w 0x8f212ac25304aa 0x492195c2390152 0x98c140441b834a 0xa040558284883b)) (q (w 0x415882de8157 0x5a409242b1823a 0x107e0c2829285bf 0x108615082af0755) (w 0xad2211c1890495 0x11403442b584ce 0xcbe19782c0884b 0x109e0a081450561))))) (q (q (q (q (w 0xade06e82b700d9 0x922118c1530461 0x8fa07ec21d01fa 0xcbc17c4429840a) (w 0x17c0d883ed05f3 0x5e40ba82b0865f 0xac6134828282f3 0x69e0d381a10249)) (q (w 0xb7a1f6c19f0835 0x1640d842df82c6 0x8c411c441b8286 0xcc403a83448463) (w 0x30e20b80c28857 0xdfa15dc2bb05e9 0xa640554417844e 0xa7420b8378885b))) (q (q (w 0xbc40364417854a 0xff4034442f8322 0x27c10481f887fb 0x10ce133829a8863) (w 0x2aa21ac2350501 0xbd221bc373033e 0x2440f042f5860e 0x10ee0af81568873)) (q (w 0xa12169c2dd05a5 0xfb41b9443d81f2 0x10fe1bc80ab0556 0xdfc150c2a1086d) (w 0x99c12d843f044e 0x105e091841706fa 0xdfc114829f06f1 0x105e20b81250456)))) (q (q (q (w 0x76a21bc04900d1 0xdf221fc15302a2 0x28c14344418156 0x472221c20b03f2) (w 0x3c09742e185c2 0x402007c1f703f2 0x814140410180be 0x111e104800e888b)) (q (w 0xf24224c2590525 0xa7c155837f06e6 0x11360f281f28897 0x113e1bc84170895) (w 0x92a08ec2e30239 0xa941be426584ca 0x113e227837905c7 0x8e2101c20303e5))) (q (q (w 0x71c14d4451841e 0x71c0b18450838f 0x71e2278125082e 0xcac16f82a706e5) (w 0x113c20b81c706fa 0xc74162806a838f 0xba6013815b05d2 0x2aa17fc30705fd)) (q (w 0xc1e1bf84490306 0x96c183825b0541 0x51a150c1c7082e 0x76110821f003a) (w 0x974183c1bb0525 0xa9c1bf8373063b 0x9c0ad444f853a 0x71c227837c88a7)))))) (q (q (q (q (q (w 0xcaa0e3c2a1082e 0x4ac0ab42a185be 0xde4150837288ab 0xdf415282a7089e) (w 0x71e20b81c704ce 0xa6a150c20b001d 0x81411c42a784da 0x113e013806a882f)) (q (w 0xfa171c44b05c5 0x9a4222402f805e 0x7c60f88256807f 0x110a058c0950161) (w 0x464213425784d2 0x46e08d81788233 0xafa000c2b30001 0xca4170417985ba))) (q (q (w 0x618280008567 0x106208ec3050239 0x102c0f942bf82a2 0xdfc151836e85bb) (w 0x654033815c85c3 0xa741bf43058366 0x50c22a432986fa 0x106616482e48817)) (q (w 0x932213c1530479 0xcaa221c17b0072 0xcc0744445845a 0xdc05b81088067) (w 0xb8c1bc4037800a 0xdba05bc15102c6 0xb8e1be80e98552 0x10da225c29b04ce)))) (q (q (q (w 0x11141bc445580b2 0xa74152837f08af 0x6042114459816e 0x97412d83288847) (w 0x5fc07484408653 0x7ac09283290496 0x3a60e3844b0532 0x9d4152845704c9)) (q (w 0x96417042658246 0x7ac125826506fa 0x2dc22581c70532 0xb340d9426581d2) (w 0xdb4024805f032a 0xe4019803706d6 0x48c132817302f6 0xdc40a1812b01d2))) (q (q (w 0xddc1ba844b0532 0x8bc1834033838e 0x3a612d803e806f 0x77a0bdc08f03c5) (w 0x9960e08165011e 0x1092152c2c700d9 0x114206430780b2 0x3a60cf80e886d7)) (q (w 0xa7c14e837906fa 0xdc07482e286db 0xdb41bf8329038e 0x116401bc033024a) (w 0x71e156836e81d3 0x81411c822d05c1 0x3a41be81c706f2 0xde01b80b70066))))) (q (q (q (q (w 0xb9a05bc07505d1 0x6b2074c2450822 0x9a414d43298832 0x6b417f830e86db) (w 0x10360a1812b03e6 0x1a20cc2f9035d 0x89c00e40078016 0x1106013806c8017)) (q (w 0x63c10b831705e5 0x5dc0a1812b03ce 0x115e12f80aa8897 0x7ca22cc205001d) (w 0x6dc0d7445b8256 0x80411c41b780b2 0x117e130829288bb 0xddc0a181e7042d))) (q (q (w 0x107a230c225044e 0x117e22f841f8306 0x87a231c1770489 0xa3411c446583d2) (w 0x117622e81f288cf 0x7a4232814b0039 0x11a606b810888cb 0x11ae09b813b07e5)) (q (w 0x63a236c2df03bd 0x81c0f6446f8256 0x81e11383f3003a 0xa4a04bc097064d) (w 0x4d40074327845a 0x68c092413583ee 0x62420e41ab8356 0x11c61028269007e)))) (q (q (q (w 0xfae0c1814f07d5 0x1076090820d0839 0xa1a239c2290471 0x11de11d8475814e) (w 0x4d223cc0fb050d 0x35a23dc269040a 0x35e0828107006a 0x11de113820f08ed)) (q (w 0x4d223ec2df07e5 0x5dc237447f83de 0x11ce16f847288df 0x8fa240c2a703d5) (w 0x8b42244483814e 0x110c1254485824a 0x92406d81f08887 0x97c09240db848a))) (q (q (w 0x121e024806c83e3 0x89c235841f0249 0x1226241828288d7 0xc92245c4570249) (w 0x27c0ff448d85ea 0x82c23c409f84e2 0x111409241ff84d2 0x11e60bb8190888b)) (q (w 0x10ba247c177031d 0x652217c04502ee 0xdba166c1ad059a 0xdda248c373055e) (w 0x65c1f682290896 0xa741be829f06f2 0x6941e4429d844a 0xa4a1bec1e103be))))))) (q (q (q (q (q (q (w 0xfb413f81d50456 0xa4c13d829a83ab 0xade02182b68927 0xb7224ac1c706f1) (w 0xddc095846f03ce 0x80410281d506ea 0xdc116837b0472 0x7560cb81a507da)) (q (w 0x8fc14680a70511 0x76c1e4820d0472 0x12441b8837d03aa 0x75624a82e105c6) (w 0xdf60b183ed05c5 0xddc20582eb0631 0xdd4149831f08c2 0x57c1b8825f007e))) (q (q (w 0xdc1bd82df0376 0x7541be82e302d2 0x75624882e1092a 0x8b411c827f0525) (w 0xdae013836a86fb 0xa740f7813506e9 0xa64107823908e6 0x67c1f681cf06e2)) (q (w 0xdc1bd81c706f2 0xa760ea8491034a 0xde414e837d06fd 0x73c0e583ed038e) (w 0xa7617181d50922 0xc121bfc18904c5 0xc3c17582f505fe 0xddc0a181e703e6)))) (q (q (q (w 0x4ac1bd847702ee 0x81410683750066 0xabc1b983710402 0x71c1bc82e106de) (w 0xce0ea8299053a 0xa1c12f82df0905 0xdcc01982818502 0xde4170836f055e)) (q (w 0xa740ea8299038e 0x9f414d403385c6 0x7560c28262838f 0x862131c26b0535) (w 0x16c0d7427d815e 0xb861358286853b 0x492079c0f30715 0x92a0dec1c1037a))) (q (q (w 0xb3a171c18502fe 0xfb2167c48f02ee 0x9ca182c19f08e6 0x51a139c1eb04a2) (w 0xdc61118221029a 0x41608380350209 0x1aa010c02100c9 0xae422e406580b2)) (q (w 0xc26184824486e7 0x8e21bac0d3048d 0x9642214377841a 0x117613382e306f3) (w 0x536110814d0445 0xca110c16105d1 0x20c19a44618166 0xf8a041c3ef073a))))) (q (q (q (q (w 0x4ac0ae43ef855a 0xb2a239c3b7079e 0x1a000c0b10002 0x41405f80bd0032) (w 0x4ac1d04007820e 0x29c05180bc8033 0x41616f823e8163 0x55a083c2270475)) (q (w 0x50408d42cb8286 0x2cc1b8411b828a 0x51613682728167 0x9ce08f81210389) (w 0xdc60b2816b0249 0x6e060801b0171 0x2e605380a30162 0x12460c783ff02ad))) (q (q (w 0xb8224ac2df03b5 0x97c24a449781ee 0x5b60b681248933 0x7e2184c30903e5) (w 0xc097449b8416 0x108416a839c8007 0xb360bb82cc825f 0x39c071803101b1)) (q (w 0x11e424682488063 0x2740f540d982ee 0x926039830681c7 0x81a000c0950001) (w 0x32c0824095823e 0x6e00d80bc840f 0xb561de812b07a9 0x8a183c1430365)))) (q (q (q (w 0x4dc143402382aa 0x5dc20641398272 0x108606980dc82ab 0xa0a0aac1e702a9) (w 0xcba24ec26704b2 0x1141a3432f8286 0x34c1f2449f8092 0xdd60bb83748943)) (q (w 0x56409581430799 0xaa41f043cd82b6 0x4ac0ad44a3855a 0xac610282b0894b) (w 0x126a253c1a90509 0x824083449b813a 0xee01d804a8953 0x78a025c2f90835))) (q (q (w 0x83408242f982de 0x12b61e481bb0957 0x7740ef81a106e1 0x12c612c8294895f) (w 0x77c0f081c107d9 0xe601c80d48383 0x7720efc2270479 0x59c0b644b38792)) (q (w 0x9c6138843082db 0xc2218c2110249 0x24425744b58136 0x2640608032895f) (w 0x8fa062c0c5004a 0x82c0fe44b7841e 0x3bc07983468973 0x3bc078834881e7)))))) (q (q (q (q (q (w 0x3c6178847881df 0xd1e1f0822707b5 0xd7a017c18b005d 0x12c032418b80b2) (w 0x33408780e68097 0xa1a073c29901ea 0x3d614c80fb041e 0xf60d1803d00a1)) (q (w 0xa6412580390499 0x43e0f2800e8073 0xd5a0d1c3f506ad 0x1fc1a4407980f2) (w 0x2d4111407f810a 0x88e09084aa816b 0x9360f4826d0495 0xcca1f0c05b06c5))) (q (q (w 0x6d425744ab80f6 0x10ac03984aa8977 0xef416a836a8857 0x1e21b5c34306a6) (w 0xc1c1cd4079810a 0x641cd40858746 0x22c0448330860f 0x22e05380c08113)) (q (w 0xc22060c2d701fd 0x99c05542d783ce 0x5160a2824e8663 0xd22077c0ef0701) (w 0xd12039c35700e6 0x21c19c434580fa 0x109a043c089069a 0x83c24b4089829e)))) (q (q (q (w 0xa7c15183a4884f 0xd1603b8344853f 0xeea0b5c16b0871 0xe9221cc39b0552) (w 0xd6a203c4070946 0x1e603c839d00ee 0xaae15582af0749 0x10041f482a90755)) (q (w 0x1ce1a2807286b7 0x12e21a2c1b706b1 0x28c0fe4359813a 0xa7c1f783aa87d3) (w 0xd5c02583a287df 0xf2406482228097 0xdf61be83ec8947 0xe9a1bdc4a306f5))) (q (q (w 0x11d21f3c3e70546 0x8341bd81db0532 0x122a1bdc1a50446 0x76c14c8451045a) (w 0xdec1e4837d0792 0x50c10d437b87ce 0xc4c01980bd015e 0xf661ec83b905ca)) (q (w 0x22e012808b0065 0xa2405183d9094a 0xa4c11282bf046a 0xf4418f815f0772) (w 0x5a41e4825f007e 0xf9c1bd82df033e 0x81424182b086f7 0xfb4228822903d6))))) (q (q (q (q (w 0xee6133824b05be 0xf540c7c2dd031d 0x63c1d042dd85aa 0x80416e82a3060e) (w 0x7940cb81eb060a 0xc5c0a18216831f 0xb76023819105e6 0xd241d1839b0702)) (q (w 0xe3416e83bc87a3 0xf4415183dd06a6 0xac40f4822501ee 0x79416f818f082e) (w 0x69424281a9032e 0x99c22183b902e6 0xe341518380831f 0xd24151835283d3))) (q (q (w 0xf5415183a08563 0x414064803685bb 0xde0c7827f034a 0x11d20c7c2df03c5) (w 0xee61338223041a 0x83c13384750209 0xa8c1cd4037806e 0x3e415843d1877a)) (q (w 0xf66024804503d2 0x99c12dc25b0155 0xde1bd8037033e 0x716133825b0389) (w 0x6f40e2815308a1 0xdec0e681cb0772 0x54e1bd8433006e 0x11320e2c2a307b9)))) (q (q (q (w 0x55c17384230616 0xbc40ca425b827e 0xf9e095819485e3 0xee220bc2a30685) (w 0x54c0df83c907da 0x7201bc37b006e 0xa221dcc163046a 0x5dc1a24423860a)) (q (w 0x6dc1ae4345877a 0x5dc1a282d50256 0xd1612f803e836f 0x11ba1aec1e70741) (w 0xa5a1ffc4a507fe 0x1ba219c01d037e 0x7b41dc406f85e2 0x1136064803285e3))) (q (q (w 0x11d61e3820f0476 0x7b2241c39d0556 0x11d41e1425b84b6 0x11d624182af055a) (w 0x49c09581fd077d 0x1f408b44838532 0xfdc06f815b018a 0xbdc17982db05a6)) (q (w 0x65c0af84830326 0x11c051810b01d6 0xfac14a80f7070a 0x6ac1a682350506) (w 0xf0c1168299086a 0x11d4097839d055a 0x35a062c3af078e 0xb041c8831304fa)))))))) (q (q (q (q (q (q (q (w 0x10c15b806d01a6 0x79c1c283c5004e 0x3ac1df834d010e 0x4cc0fb842701ea) (w 0xce41d7840f0272 0x5b409283c503de 0x314147825f04b2 0xf1c14c82bf046a)) (q (w 0x89c1e0822d044a 0x11d41ce82ad0786 0x83c2444043825e 0x6ac07a40878532) (w 0x34e226823e818b 0xab41e18043041e 0x62021c3c7073a 0x6614c812703ee))) (q (q (w 0x49c06e82bb0325 0x7ac12781fd019e 0x11c09282e302fe 0x3dc0558381081e) (w 0x96407580a70146 0x89c1168299093a 0xabc23a812f041e 0x10c0cd83c70556)) (q (w 0x57c165839a81af 0x4bc15582270746 0x123c17983f708ea 0x66c15780d7074e) (w 0x7e41ae41338086 0x8fc12980a1048a 0xbbc1968133010e 0x83c1d18299091e)))) (q (q (q (w 0x89c0f7819b078e 0x5dc09784750556 0x10c15780d7074e 0xc5c13e80c28267) (w 0x11e401282f306de 0x79c03f8045085e 0x4cc09381f70742 0x66c06b83a703de)) (q (w 0xe8c1128299009a 0x11d4097820f044e 0x10c15783c70556 0xabc11680c50692) (w 0x4bc23a80430556 0x83c1404043878e 0x72c0e7837c809b 0x21a026c299009a))) (q (q (w 0x62061c1cf03aa 0xb44122819503ca 0x1b416082c3065a 0x5bc19a802700f6) (w 0xa1c12a80a7047e 0x5dc02683ab0186 0xa6401b820f0486 0x30e02180450736)) (q (w 0x6540f28257060d 0xb0c19682d1048a 0xa6405582530582 0xdc419a40d782ee) (w 0x1ee038807b03c6 0x110419a837102f5 0x9241ab81c300f6 0x97c12c83a701ae))))) (q (q (q (q (w 0x1141cd82990156 0x1ee06183ef0086 0x8940f282170745 0x964221824d0236) (w 0xc1c09681290892 0x11e40c98173074e 0xb0c18982d10322 0xd941cf82990582)) (q (w 0x2e41b740d78736 0x44c0f5820b093a 0x96425884430456 0x17c04240b98892) (w 0xa4c14a822b07ea 0x42c08083f4810b 0x8ac0a68433015e 0x4d41d081e70746))) (q (q (w 0x94c13f824503ca 0xaf4164832d010a 0x5dc23c82f705de 0x9241ab80b9074e) (w 0x72c1f6819f01ae 0xfbc14f807b032e 0x10c14c80450186 0xcd402c822080f7)) (q (w 0x1c41f8809106ae 0x8ac10f814903c6 0x5dc18481e70746 0xe9c0f683c9024a) (w 0x94c12c82010426 0xfbc1d0830708ae 0x7fc0558287074a 0xd240d480fb01ea)))) (q (q (q (w 0xe6c0e4829900f6 0x58c222407b8086 0x11f2042c11f0246 0x113425440b98862) (w 0x7405c831d03da 0xd6c0218227010a 0x123a042c07b080e 0xc24192827705ea)) (q (w 0x641d081e7048a 0x5dc1cd8299001e 0xe8418382d68187 0x5dc06182010412) (w 0x48412e83a703de 0x1ec203835b0752 0x21612980850746 0x30e108844d0209))) (q (q (w 0x10c03d8407010a 0x10c04282df088a 0x21603d840706b6 0x35e03d80d3080d) (w 0x3d602f80590345 0xfdc06b80190875 0x89418b821703ca 0xc7c1d181430526)) (q (w 0x1ec1ad8407010a 0x2f401940198736 0x2bc00c80a9014a 0xa4c11283170436) (w 0x21418f83a30286 0xe6c03d835b080e 0xcd401381588033 0x35c175815f02de)))))) (q (q (q (q (q (w 0x7ac10b82090632 0x5dc1d3824b03ca 0x6417e81b302e6 0x8941d1814301ea) (w 0x214149831f052a 0xd6c021839b0532 0x6603d84070802 0xf240e6821101a5)) (q (w 0xd6c0218019010b 0x2da00cc07b080e 0x111c1e9407b82c2 0x984190812103ce) (w 0x94c121817703de 0x492052c3bb0286 0x2941f2825d0186 0x8b4113804d068e))) (q (q (w 0x89415682a90532 0xf3a052c295052e 0x50c19081e70542 0x8bc1eb81ef023e) (w 0xf7c0bb83b7044a 0x9142468194816f 0x95c0fe81e5024e 0x2f614c82870146)) (q (w 0xbdc163808b090d 0x2f41e7812b032a 0x28c024834f00fa 0x125c143838901f6) (w 0x8ac1f681250426 0x97c1ef8177016e 0x29420383b70962 0xa6414b829504a6)))) (q (q (q (w 0x10c0e18019055a 0x28e06083748117 0xe2407b84b50065 0x94c12c83df0146) (w 0x3061c9805f0532 0x4ac0198359079d 0x1f402283fd024e 0x2ac0cb81a9069e)) (q (w 0xedc1c9805f0182 0x641568299080e 0x73c05540c18086 0x382043c299010e) (w 0xe2c01c80490942 0x6c04c809b01c6 0x17c04380330192 0x6c02683948037))) (q (q (w 0x6415480c1063e 0x204174401b8086 0x57c0b7812b0682 0x2a4104823d07a6) (w 0x28c1c540398552 0x29c12e83e50062 0x8e411d82df0142 0xeec1ca805f0072)) (q (w 0x6c129828f009a 0x22c08581130182 0x70c00c82a90532 0x92c1f2401b8086) (w 0x85c0b9817703ca 0xc616483130366 0x2e201cc0850149 0xf92042c1bb037e))))) (q (q (q (q (w 0x7412e81e508c6 0x58c042829304a6 0xf6a042c32b05be 0xfdc04281590286) (w 0x113c16082c5065a 0x57c0b78341004e 0x39a042c3bb0656 0xd04020838b02de)) (q (w 0x113c034845506a2 0x50c01882c10492 0x2141128347051e 0xeec03b80590072) (w 0xab4154829906c2 0xe60f3840c8063 0x64021804d0061 0x92c1ef40318036))) (q (q (w 0x85c23c817303ca 0xb2418982d10366 0xf5c16082c30286 0xd3c11580450492) (w 0x10b40cb81a907da 0x13611283b70532 0xf9a042c22b016d 0x2f416183cf05a2)) (q (w 0x125c1c48049086e 0x21409283ed0426 0x97c12c83df02ee 0xedc14c804d04a6) (w 0x4c07c8052809b 0xd3c1c4833f0122 0x92422a844f0082 0x5940f1401380d2)))) (q (q (q (w 0xcfc1e481250122 0x9242278013069e 0x79410f83d68027 0x6cc122813f0286) (w 0xd3a042c2c9065a 0xb0412480130352 0x9641ef8177010a 0x2aa042c25304be)) (q (w 0x13404282930396 0xd7c20383b700ee 0xa6400d80310316 0x6e00c82ad0086) (w 0xc61028305007d 0x6540cb83d90509 0xc41ea81b708de 0x54c0bb83bd0532))) (q (q (w 0x6c1ad82ad07c6 0xc600c82a30086 0x95c24f81b70329 0x8a41f680c5084e) (w 0x94c12281e5043e 0x4fc0a183dd0062 0xb2419682d10366 0x5dc1de82c10586)) (q (w 0xd6c15683e302a6 0x6415180430036 0x39401780508063 0xd0c0d484a70122) (w 0x1041ec8353071a 0x1a41248455089e 0xa641b180770062 0x641518043077a))))))) (q (q (q (q (q (q (w 0x63a017c01b06b6 0x1141a9808d007a 0x10740de804107b2 0xd6c14c81530486) (w 0x6415182ad07c6 0x912018c0430036 0xb541968403021e 0x113c17482c10256)) (q (w 0x57c0b783430102 0xa8c1de82ad07c6 0x79420181f6807b 0x914093812b05aa) (w 0xb04013832d00de 0x1c404780690686 0x6f4018803d03c6 0x90c1de8299083a))) (q (q (w 0xab41f1815302ee 0xa8c021801b06b6 0x94c0ea802f0032 0xab41f181530486) (w 0x6c1ad80190546 0x3c4212403d8086 0x6a41a9807d008a 0x23c17c4041832e)) (q (w 0xb5403780270686 0x107401f8031037a 0xa64017803d0082 0x54c0bb8243077a) (w 0x6c1ad82ad07c6 0xbe00c82a30086 0xf7201ec08707c5 0x33c0f3810908c2)))) (q (q (q (w 0xbbc1968247048a 0xa8c1ea82d5032a 0x13410280bc809b 0x5dc018803d04a6) (w 0xd6c15683e302a6 0xe5c02c836300ae 0xa8c021802f00be 0xaa018c01b0032)) (q (w 0xd0c019801f0196 0x1f42178025004e 0x73c0d483ed06a6 0xd8c018819703a2) (w 0xd6c0a9802f00b2 0xab400d83e3077a 0x6602180190546 0x814134830508fd))) (q (q (w 0x1c40d4819706d6 0x90c00c81c104ca 0xd6c1f6816302a6 0x10200dc12f07de) (w 0xd8c1f7815300b2 0xeac097835b0036 0xcd4220839a8037 0xd5c0e0826500e2)) (q (w 0x11e417b82c70492 0x65c0a98019008a 0xfb40b181a90562 0xa8c09783ef06b6) (w 0xdfc211401b8036 0x98c0f4401f814e 0xbe0a581468057 0xc61c782a3072d))))) (q (q (q (q (w 0x11c40f6843f043d 0x90c00d801903b6 0x4bc1ad83ef02a6 0xac4135843c807b) (w 0x3fc0ca804f03d2 0x5e415e82d100c6 0x106167830105f6 0xd5c02d829d0222)) (q (w 0x54c0bb801b0756 0x10e097835b07de 0xd8c1f080410539 0x6c02182a3021a) (w 0xd6c1f7815302ee 0x2cc0194041825e 0x4940c480410062 0x784038802f007a))) (q (q (w 0xb7409581ed036a 0x9cc1e8824308e2 0x54c00d801903b6 0xbe097835b07de) (w 0xc4020825306e9 0x4fc177832d016a 0x1c402482cd032a 0xd6c1f7815302ee)) (q (w 0x784017802b025e 0xb7409581ed036a 0x90c00c81db08e2 0xfbc00d812f02a6) (w 0x88a017c3d106b6 0xbc0de820d003e 0x54c121801903b6 0xd6c1f7801b025e)))) (q (q (q (w 0xbe0e283a2803f 0x8c410081770072 0x11c416e81b507a2 0x54c121801903b6) (w 0xd6c1f7801b025e 0xf64170401f803e 0xb440ca804903d2 0xb7409584a505ce)) (q (w 0x940af83d106b6 0x49c1f440398036 0x91419183f702b6 0x94c143800f03ca) (w 0x54c01c803f04d2 0x57c1e8801b06b6 0x4bc1f7801f02d2 0xfbc0a98177004a))) (q (q (w 0xaa00dc12f06b6 0xbc2015c1950092 0x54c121801b040a 0x4bc1f7801f06b6) (w 0x3ac12984228037 0xb4c196842106ea 0x5dc0ca82f705de 0xdb40f6801f0772)) (q (w 0x1241f781530486 0xd6c14d826b03d2 0xca01cc12f0032 0x58c00e823705b2) (w 0xdb40f6801b003e 0xd6c1f781530486 0xe4018812f0032 0x7620b83348037)))))) (q (q (q (q (q (w 0xb7400c836d06b5 0x6e1e8801b0256 0x7cc18782eb08a5 0x81416e812b03ce) (w 0xf441ad81530402 0x7c0b7801d02be 0x6c017812f07de 0xb9c168802a803b)) (q (w 0x54c00c81770596 0xf44097835b07de 0x6c017801f02be 0xb74134800e8057) (w 0x7bc00e802b0256 0x90c00f81690036 0x4bc1ad83ef02a6 0x6414d400f87a2))) (q (q (w 0x9c20484408037 0xf0c156839c803b 0xaa41c7401f8556 0xaa41f2402b872a) (w 0xabc1d0402f874e 0xab41d34031877e 0x3ec049403987be 0xabc1d1403d8512)) (q (w 0xabc1c040418782 0xabc1d34043870a 0x69400f404d878a 0xaa41d1404f880e) (w 0x64131405187b6 0xd44154834880b7 0x1a600c82a680c7 0xd5a037c2670495)))) (q (q (q (w 0x11a2040c3610552 0xba042c40704e2 0xab41c74087854e 0xab41ab408b8726) (w 0xab41a4409b86be 0x5dc01c40a3869e 0xe412c8330814b 0xb240d781770153)) (q (w 0x6d400784250582 0xeba059c0a3080e 0xbca05ac39b055e 0x112c237822506e6) (w 0x7c0cb81e70256 0x117402640b7816a 0x7ac1e3800f016e 0xfca05bc0310082))) (q (q (w 0x3c00c80b7038e 0x7ba05bc01f078e 0x8141f98135054e 0x3c00c80b704d2) (w 0xc205bc01f078e 0x65c112844b08f6 0x59c2358041016a 0x5fc0c2806f009a)) (q (w 0xf1c00f80b702da 0x2dc0b6841f001e 0x7aa05cc01f001e 0x2e423581ef00d2) (w 0x7c05b800f02ce 0x2e6064801e80d3 0x2e411d827f064d 0xcc034817102a2))))) (q (q (q (q (w 0x7c05b83eb026e 0x142034c00f078e 0x10e205bc06907da 0xba05cc06907da) (w 0xfb41e9402f86f6 0x2f603483a10552 0x3c00c841f08d9 0x30603481d903a6)) (q (w 0x30e034816307d9 0x1244093809d03f5 0x65c12181ef02ee 0x14010409d82be) (w 0x1606a8035022a 0x50c11a809d010d 0x2dc05c80c30032 0x58c060800f044e))) (q (q (w 0x10ac152402180d2 0x940ac82ed093e 0x140898103017e 0x944171829504de) (w 0x69c11b816f02be 0x5fc0a18187030a 0x640e981d908da 0x1a40b180b70172)) (q (w 0x304113802103d6 0x112c0174005801e 0x2dc01080bd000a 0x30411282270172) (w 0x1a40b18197001e 0x93c20a8144800b 0x14019402184a2 0xd240238380800b)))) (q (q (q (w 0xd44023838a806b 0x37201ac0350552 0x21e1d4838b01e6 0xaa41c080ef01b9) (w 0x64c17b82d3010e 0x9bc05e812b006a 0x84067801b04da 0x6840bf8185032e)) (q (w 0x3c091846b0172 0x7ea010c069033e 0x8fc05080850006 0x86c05e80af0412) (w 0xac22f82250896 0xb240d9805700be 0x65c17982ef062e 0x2e40a180050242))) (q (q (w 0xbc0bb81ef016e 0x60c091846b0042 0xe034819f001e 0x2f401a8127013d) (w 0xc2378479091e 0x11ac010802f03de 0x48c0cf81a10172 0xe0348197001e)) (q (w 0x140018445001d 0xaa41d040218276 0x8411c403587a6 0x3242074005800a) (w 0x1411681250066 0xde2001c00f0006 0x67c00c82670902 0x3c0348003080e))))))))) (q (q (q (q (q (q (q (w 0x9a424d4005842a 0xf3a010c003080e 0x102c1838057855a 0x50c00181970922) (w 0x24016800080bf 0x36410e80fd0176 0x4ac22581f5002a 0xeb41e7847303ce)) (q (w 0xbcc18b82b907ee 0xbbc16481b3065a 0x60a181770322 0xab4119844b0741) (w 0xfdc010805f0002 0x7bc0cb819105e6 0x1401c8177042a 0x15c1d040018006))) (q (q (w 0x28c0228000800b 0xc03484070352 0xab41db40018066 0x8ac24940098736) (w 0x6fc00c82ad07ae 0x13c203819f024a 0x24000800f00d2 0x9ec00d40158006)) (q (w 0x3c0df822b0526 0x13c203819f024a 0xc00480010746 0x772000c01500d2) (w 0x6ba001c1c3011e 0xb2412483490976 0x11e417b82ef058e 0x2a402c801902ee)))) (q (q (q (w 0x3c00c80030136 0x5600f84070002 0xfdc0c8811b02b1 0xb14096812905a2) (w 0x9c036801d0586 0x7740e1809a8037 0x58400d807100ea 0x3c00c8015066a)) (q (w 0xd941cf801f0002 0x7fc0024015874a 0x58401383ff0043 0x3e415a8039074a) (w 0xe0400080450692 0x101c00780150092 0x12bc0b583c8805b 0x1141a4802d066a))) (q (q (w 0x40078019002a 0x1cc0594015803e 0x26c02c83c902d6 0x3c000801f0006) (w 0x9a4055402d8032 0x101c007825f0002 0x99c05281948093 0xb440248457060e)) (q (w 0x28c02282490586 0xb40ed84af06e2 0x3c00c80030136 0xb600f84070002) (w 0x1ec04981ff060d 0xe94203806100b2 0x40ee802d066a 0x6ba024c01f0032))))) (q (q (q (q (w 0xacc02e83030372 0xfdc0ac81410232 0x634096804f8592 0x1b400e82c1058a) (w 0x28c022819d0332 0x1c4024809b011a 0x3c145801903ba 0xe7c00f82ab0002)) (q (w 0x58400a839906ca 0xb419a8027074a 0x1940c684188093 0x26c03a805900f6) (w 0x9c02481b50386 0x3c00a802d066a 0x3a200ac3a5003e 0xb60bb840b03ce))) (q (q (w 0x4ac0bb832902ad 0xf5c18680328093 0xb2c04c808b004a 0xfdc06f8421094a) (w 0x65417b82f305a6 0x9ac1c480ed008e 0x140958015055a 0x99c01c817704d2)) (q (w 0x62c1744057880e 0xd3c257808d067e 0x9a4002812b00ae 0x57c00a82ad080e) (w 0x40ee807103b6 0x8202bc01f0032 0xcfc0c582e90256 0xab420384af011a)))) (q (q (q (w 0x1c40ed815f002a 0x7c00c800103ba 0x6340cc804e8043 0x110400d82c1058a) (w 0x24c022802700c2 0xda4155800f0516 0x76c0af83cb075a 0x6400081dd00e2)) (q (w 0x4b401080a3003e 0x54156833f0252 0x13e22b83708037 0x76c203800f0036) (w 0x15c00f80190002 0x101c027800e8037 0x7c00c800103b6 0xcfc022801c809f))) (q (q (w 0x54156801b009e 0x77403881db02be 0x15c00f80190002 0x80a00dc0210146) (w 0x92c188800503ca 0x4b412c8267049a 0x46c0a08039023a 0xf5c0b9817702ea)) (q (w 0xc2c20d81af0362 0x4c16082c30592 0x9d4000818b00ee 0xf2c1d68369080e) (w 0xf2409881bb036a 0x70c04d8015055a 0x16007801f0036 0x1252009c3f90965)))))) (q (q (q (q (q (w 0x97c13c82df08ce 0x2c0a48450802b 0x6e1e3800f043e 0x6d40ed815f0815) (w 0xc6417582ff035a 0x760a181e7042e 0x7e1e481d70129 0x861a082a90669)) (q (w 0x114031808d0101 0x1c41e3806d00ca 0x794231802e8073 0xc7c005831d04a6) (w 0x5640a18051044e 0xb04162832d07ee 0x58c0eb82df0072 0x141e3801302be))) (q (q (w 0xbe00c800f0002 0x8040f2845b0069 0x7c23e800b08ca 0xc2c0df81bb044e) (w 0xbc0ed80390586 0x400283c70026 0xd8201ac019001e 0x144025841b0552)) (q (w 0xe416082c9006a 0xbc0ed81b50386 0x141e3801300e2 0xbe00c800f0002) (w 0xac0118017000d 0xa44028832f0052 0x6d41e48045027a 0x18c11f823d03be)))) (q (q (q (w 0xc04880cb03b6 0x9c019802102de 0x4c038802f004a 0x40078019078e) (w 0x11541c34003800a 0x16c199801d007e 0xddc1038225051a 0x400c83c9041a)) (q (w 0xb1c00781c30376 0xdc0bb81ad0602 0x6d40a180050006 0x9c01981d700e2) (w 0x6cc0338194800f 0xb9417382c905a2 0x5e0a1812b0816 0x5c19d826908b1))) (q (q (w 0x5a40b7802702ee 0x7bc00381db02be 0x90c0008019042a 0x1e0028003006e) (w 0x9c19e81f1063d 0x76c0b1816902de 0x7e00f833c803b 0xcc00f80cb0959)) (q (w 0x64003801d004e 0xdc1218001001e 0x6400980050006 0x1e0028001001e) (w 0x7619c82af0669 0x89c10f84130155 0x804209825a803f 0x97c083801f0016))))) (q (q (q (q (w 0x124026400b868a 0x1040f5814300de 0x604018812b0016 0x53c0b6825f068a) (w 0xc000800f02be 0x2e0da80050196 0x60403781550099 0xa3402081eb024a)) (q (w 0x77c0188201041a 0x10a411f8089047a 0xc00781b50016 0x12005c0050196) (w 0x13200fc003096e 0x5c0b9817700de 0xc7c018804103d6 0x57c0b6825f068a))) (q (q (w 0x74065800b003e 0x3c00380270066 0x1e00180050002 0xfec03f807d0739) (w 0x14c006803a8017 0x3ec00880ad00aa 0x361078427019a 0xc7c008c3f70799)) (q (w 0x121c0af825f058a 0xc41c381db092a 0x421380070032 0x5e0018005001e) (w 0x1640ee808d06a9 0x121c035849f0086 0x109c003801900da 0x7600180050002)))) (q (q (q (w 0x76c1f981430081 0xfdc252815d02be 0x64095801d058a 0x83c0038001001e) (w 0x7ba00ec003000a 0x1014134825708ee 0x7400b401f841e 0x40028003003e)) (q (w 0x441624017801e 0x4624f815f00da 0xa3405380fb0482 0x1c23b80ab050e) (w 0x5c00f8427041e 0x3c00080050006 0x8fc0838010803b 0x83c00380a701f6))) (q (q (w 0x14001801f084e 0xb2003c00f0002 0x6c020823902be 0x54146804d0062) (w 0x7b4003828904a6 0x5c1078405003e 0x3c00080050006 0x2a003c01d0032)) (q (w 0x40418079001a 0x1c0388003000a 0x6400380710026 0xe0028001001e) (w 0x3c00c84990525 0x2421c80b50002 0x34404b40058006 0x45c06e80db018e))))))) (q (q (q (w 0xb6c169841102ee 0x2bc10c831b062a 0xd2c02380330162 0x9ac07580fb0706) (w 0x89411a84350512 0xed408581e7000a 0xcdc18f82950766 0x5bc0be825f068a)) (q (w 0xec414581db092a 0xdc1cd82a906ce 0x2d400980710872 0x3c00080030012) (w 0xa3401e40058032 0x8fc0e180cb06ee 0x141e4820d03ae 0x3c00c80010026))) (w 0xc0048439016a 0x66 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1091536 : (runProg 5 (evenMask 217) (s1091536,get4 s1091536 0) p1091536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h15 h23 h31 h43 h45 h55 h59 h61 h64 h79 h84 h95 h96 h97 h103 h107 h109 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1091536 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2647,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u15 Z785 15),(R Z3118 u128 128),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3741,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u98 Z2148 98),(R Z4035 u96 96),(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z2748 u119 119) u125 125),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u64 (R u63 Z3267 63) 64),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R u98 Z1736 98),Z3837,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2262,(R Z4073 u96 96),Z2262,Z2262⟩⟩,⟨⟨Z512,(R Z2911 u128 128),Z512,Z512⟩,⟨(R (R Z1180 u95 95) u119 119),Z3462,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u45 Z1854 45),Z3916,(R u45 Z1854 45),(R u45 Z1854 45)⟩,⟨Z2370,Z4136,Z2370,Z2370⟩⟩,⟨⟨Z671,(R (R Z3015 u90 90) u114 114),Z671,Z671⟩,⟨(R (R Z1367 u31 31) u59 59),Z3635,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z2021,Z3959,Z2021,Z2021⟩,⟨(R Z2486 u128 128),Z4163,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u84 Z2680 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z796,(R Z3123 u128 128),Z796,Z796⟩,⟨(R (R Z1499 u95 95) u125 125),Z3786,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u98 Z2160 98),Z4046,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨Z402,Z2782,Z402,Z402⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u64 (R u63 Z3271 63) 64),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u43 Z1751 43),Z3854,(R u43 Z1751 43),(R u43 Z1751 43)⟩,⟨Z2268,(R Z4077 u96 96),Z2268,Z2268⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R (R Z2938 u59 59) u61 61),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨(R u84 Z1215 84),Z3496,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u98 Z1932 98),(R Z3925 u96 96),(R u98 Z1932 98),(R u98 Z1932 98)⟩,⟨Z2435,Z4140,Z2435,Z2435⟩⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u127 Z3049 127),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R Z1393 u95 95),Z3684,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2054,Z4009,Z2054,Z2054⟩,⟨Z2525,Z4167,Z2525,Z2525⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R u84 Z2692 84),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z821,Z3223,Z821,Z821⟩,⟨Z1510,Z3799,Z1510,Z1510⟩,⟨(R (R (R u43 Z2193 43) u47 47) u59 59),Z4056,(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R (R u43 Z2193 43) u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2804 u86 86) u114 114),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1044 u23 23),Z3317,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1799,Z3895,Z1799,Z1799⟩,⟨(R (R (R u45 Z2300 45) u47 47) u61 61),(R Z4106 u103 103),(R (R (R u45 Z2300 45) u47 47) u61 61),(R (R (R u45 Z2300 45) u47 47) u61 61)⟩⟩,⟨⟨Z614,(R Z2963 u125 125),Z614,Z614⟩,⟨Z1239,Z3578,Z1239,Z1239⟩,⟨(R u98 Z1943 98),Z3938,(R u98 Z1943 98),(R u98 Z1943 98)⟩,⟨Z2468,Z4155,Z2468,Z2468⟩⟩,⟨⟨Z777,(R u127 Z3062 127),Z777,Z777⟩,⟨Z1404,Z3719,Z1404,Z1404⟩,⟨(R Z2059 u103 103),(R (R Z4022 u23 23) u103 103),(R Z2059 u103 103),(R Z2059 u103 103)⟩,(R u34 (R u18 Z2561 18) 34)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2722 u55 55) u61 61),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z917,(R u127 Z3258 127),Z917,Z917⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3808,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R u43 Z2227 43),(R Z4065 u96 96),(R u43 Z2227 43),(R u43 Z2227 43)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2906 u119 119) u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z3335,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u98 Z1837 98),Z3909,(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨Z2355,(R Z4111 u103 103),Z2355,Z2355⟩⟩,⟨⟨(R u45 (R u15 Z622 15) 45),Z2992,(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨(R (R Z1286 u81 81) u90 90),Z3596,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z1982 u47 47) u55 55),(R Z3949 u103 103),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩,⟨Z2479,Z4159,Z2479,Z2479⟩⟩,⟨⟨(R u15 Z781 15),Z3099,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1430,Z3735,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2077 43) 45),(R Z4030 u23 23),(R u45 (R u43 Z2077 43) 45),(R u45 (R u43 Z2077 43) 45)⟩,(R Z2642 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2673 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z786 15),(R Z3119 u128 128),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1478,Z3745,Z1478,Z1478⟩,⟨(R u98 Z2154 98),(R Z4038 u103 103),(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z2752 u119 119) u125 125),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u64 (R u63 Z3268 63) 64),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u98 Z1739 98),Z3839,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2265,(R Z4074 u96 96),Z2265,Z2265⟩⟩,⟨⟨(R u15 Z518 15),Z2912,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3463,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u45 Z1866 45),Z3917,(R u45 Z1866 45),(R u45 Z1866 45)⟩,⟨Z2371,Z4137,Z2371,Z2371⟩⟩,⟨⟨Z694,(R (R Z3016 u90 90) u114 114),Z694,Z694⟩,⟨(R Z1389 u95 95),Z3639,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2051,Z3960,Z2051,Z2051⟩,⟨(R Z2487 u128 128),Z4164,(R Z2487 u128 128),(R Z2487 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u84 Z2682 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z797,Z3177,Z797,Z797⟩,⟨Z1500,Z3787,Z1500,Z1500⟩,⟨(R u98 Z2163 98),Z4048,(R u98 Z2163 98),(R u98 Z2163 98)⟩⟩,⟨⟨Z403,Z2787,Z403,Z403⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u64 (R u63 Z3272 63) 64),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u43 Z1763 43),Z3861,(R u43 Z1763 43),(R u43 Z1763 43)⟩,⟨Z2269,(R Z4078 u96 96),Z2269,Z2269⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z2959 u125 125),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨Z1218,Z3524,Z1218,Z1218⟩,⟨(R u98 Z1936 98),(R Z3928 u103 103),(R u98 Z1936 98),(R u98 Z1936 98)⟩,⟨Z2462,Z4145,Z2462,Z2462⟩⟩,⟨⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u127 Z3051 127),(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1394,Z3686,Z1394,Z1394⟩,⟨Z2055,(R Z4017 u23 23),Z2055,Z2055⟩,(R (R (R Z2537 u81 81) u97 97) u114 114)⟩⟩,⟨⟨⟨Z185,(R u84 Z2693 84),Z185,Z185⟩,⟨(R (R Z824 u79 79) u96 96),(R (R Z3224 u125 125) u128 128),(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨Z1536,Z3803,Z1536,Z1536⟩,⟨(R (R (R u43 Z2195 43) u47 47) u59 59),Z4061,(R (R (R u43 Z2195 43) u47 47) u59 59),(R (R (R u43 Z2195 43) u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R u64 Z2873 64),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1064,Z3325,Z1064,Z1064⟩,⟨(R u98 Z1826 98),Z3896,(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨(R (R (R u45 Z2302 45) u47 47) u61 61),(R Z4108 u103 103),(R (R (R u45 Z2302 45) u47 47) u61 61),(R (R (R u45 Z2302 45) u47 47) u61 61)⟩⟩,⟨⟨Z616,Z2965,Z616,Z616⟩,⟨Z1248,Z3579,Z1248,Z1248⟩,⟨(R u98 Z1948 98),Z3939,(R u98 Z1948 98),(R u98 Z1948 98)⟩,⟨Z2472,Z4156,Z2472,Z2472⟩⟩,⟨⟨(R u15 Z778 15),(R Z3068 u107 107),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1413,Z3721,Z1413,Z1413⟩,⟨Z2064,(R Z4025 u23 23),Z2064,Z2064⟩,(R (R Z2615 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z2724 u55 55) u61 61),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z948 84),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3809,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R u43 Z2230 43),(R (R Z4067 u96 96) u103 103),(R u43 Z2230 43),(R u43 Z2230 43)⟩⟩,⟨⟨Z486,(R (R Z2907 u119 119) u128 128),Z486,Z486⟩,⟨(R u18 Z1083 18),Z3337,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u98 Z1839 98),Z3912,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨Z2367,(R Z4112 u103 103),Z2367,Z2367⟩⟩,⟨⟨(R u45 Z628 45),Z2994,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u18 Z1297 18),Z3619,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z1983 u47 47) u55 55),Z3952,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩,⟨(R Z2482 u128 128),Z4160,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u15 Z782 15),Z3100,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u84 Z1440 84),Z3737,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2112 u97 97) u107 107) u109 109),(R Z4031 u23 23),(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R (R Z2112 u97 97) u107 107) u109 109)⟩,(R Z2643 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2678,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z787 15),(R Z3120 u128 128),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3756,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z2157 98),Z4041,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨Z300,Z2753,Z300,Z300⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u64 (R u63 Z3269 63) 64),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3840,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2266,(R Z4075 u96 96),Z2266,Z2266⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R (R Z2933 u59 59) u61 61),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1182,Z3464,Z1182,Z1182⟩,⟨(R u45 Z1867 45),Z3918,(R u45 Z1867 45),(R u45 Z1867 45)⟩,⟨(R Z2380 u109 109),Z4138,(R Z2380 u109 109),(R Z2380 u109 109)⟩⟩,⟨⟨Z719,(R (R Z3017 u90 90) u114 114),Z719,Z719⟩,⟨(R Z1390 u95 95),Z3682,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2052,(R Z3987 u96 96),Z2052,Z2052⟩,⟨Z2488,Z4165,Z2488,Z2488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2690,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z816,Z3220,Z816,Z816⟩,⟨Z1503,Z3789,Z1503,Z1503⟩,⟨(R u43 Z2172 43),Z4049,(R u43 Z2172 43),(R u43 Z2172 43)⟩⟩,⟨⟨(R u1 Z423 1),Z2793,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u84 Z1021 84),(R u64 (R u63 Z3273 63) 64),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u43 Z1764 43),Z3866,(R u43 Z1764 43),(R u43 Z1764 43)⟩,⟨(R (R (R u45 Z2297 45) u47 47) u61 61),Z4095,(R (R (R u45 Z2297 45) u47 47) u61 61),(R (R (R u45 Z2297 45) u47 47) u61 61)⟩⟩,⟨⟨Z565,(R Z2960 u125 125),Z565,Z565⟩,⟨(R u84 Z1227 84),Z3574,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u98 Z1937 98),Z3931,(R u98 Z1937 98),(R u98 Z1937 98)⟩,⟨Z2463,Z4153,Z2463,Z2463⟩⟩,⟨⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u127 Z3055 127),(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1400,Z3688,Z1400,Z1400⟩,⟨Z2056,(R Z4018 u23 23),Z2056,Z2056⟩,(R (R (R Z2538 u81 81) u97 97) u114 114)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z2700,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z3226 u125 125) u128 128),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z3805,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R (R (R u43 Z2196 43) u47 47) u59 59),Z4063,(R (R (R u43 Z2196 43) u47 47) u59 59),(R (R (R u43 Z2196 43) u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z449 65),Z2897,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1069,Z3328,Z1069,Z1069⟩,⟨(R u98 Z1827 98),(R Z3903 u96 96),(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨Z2329,(R Z4109 u103 103),Z2329,Z2329⟩⟩,⟨⟨Z617,Z2966,Z617,Z617⟩,⟨(R (R Z1282 u81 81) u90 90),Z3591,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u98 Z1950 98),Z3944,(R u98 Z1950 98),(R u98 Z1950 98)⟩,⟨Z2474,Z4157,Z2474,Z2474⟩⟩,⟨⟨(R u15 Z779 15),Z3071,(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u84 Z1428 84),Z3722,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u45 (R u43 Z2065 43) 45),(R Z4028 u23 23),(R u45 (R u43 Z2065 43) 45),(R u45 (R u43 Z2065 43) 45)⟩,(R (R Z2620 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z2726 u55 55) u61 61),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z950 84),(R u64 (R u63 Z3265 63) 64),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3830,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R u43 Z2232 43),(R Z4070 u96 96),(R u43 Z2232 43),(R u43 Z2232 43)⟩⟩,⟨⟨Z498,(R (R Z2909 u119 119) u128 128),Z498,Z498⟩,⟨(R (R Z1177 u95 95) u119 119),Z3339,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 Z1841 98),Z3913,(R u98 Z1841 98),(R u98 Z1841 98)⟩,⟨Z2368,(R Z4113 u103 103),Z2368,Z2368⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z2997,(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3620,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R (R Z1984 u47 47) u55 55),Z3955,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩,⟨(R Z2484 u128 128),Z4161,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u15 Z783 15),Z3105,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1464,Z3738,Z1464,Z1464⟩,⟨Z2117,(R Z4032 u23 23),Z2117,Z2117⟩,(R Z2645 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2679,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z794,(R Z3122 u128 128),Z794,Z794⟩,⟨(R (R Z1497 u95 95) u125 125),Z3763,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u98 Z2158 98),Z4044,(R u98 Z2158 98),(R u98 Z2158 98)⟩⟩,⟨⟨(R u15 Z309 15),Z2781,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u64 (R u63 Z3270 63) 64),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1746,Z3849,Z1746,Z1746⟩,⟨Z2267,(R Z4076 u96 96),Z2267,Z2267⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z2935 u59 59) u61 61),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1196,Z3467,Z1196,Z1196⟩,⟨(R (R (R Z1900 u97 97) u103 103) u109 109),Z3923,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R Z1900 u97 97) u103 103) u109 109)⟩,⟨(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109),Z4139,(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109),(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109)⟩⟩,⟨⟨(R u15 Z735 15),(R u127 Z3045 127),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1392 u95 95),Z3683,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2053,(R Z3993 u103 103),Z2053,Z2053⟩,⟨Z2499,Z4166,Z2499,Z2499⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u84 Z2691 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z818,Z3221,Z818,Z818⟩,⟨Z1504,Z3791,Z1504,Z1504⟩,⟨(R (R (R u43 Z2191 43) u47 47) u59 59),(R Z4050 u96 96),(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R (R u43 Z2191 43) u47 47) u59 59)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2802 u86 86) u114 114),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1023,(R u64 (R u63 Z3274 63) 64),Z1023,Z1023⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),Z3875,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩,⟨(R (R (R u45 Z2299 45) u47 47) u61 61),(R Z4105 u103 103),(R (R (R u45 Z2299 45) u47 47) u61 61),(R (R (R u45 Z2299 45) u47 47) u61 61)⟩⟩,⟨⟨Z569,(R Z2961 u125 125),Z569,Z569⟩,⟨Z1235,Z3575,Z1235,Z1235⟩,⟨(R u98 Z1942 98),Z3936,(R u98 Z1942 98),(R u98 Z1942 98)⟩,⟨Z2466,Z4154,Z2466,Z2466⟩⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u127 Z3057 127),(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1401,Z3718,Z1401,Z1401⟩,⟨Z2057,(R (R Z4019 u23 23) u96 96),Z2057,Z2057⟩,(R (R (R Z2539 u81 81) u97 97) u114 114)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z2721 u55 55) u61 61),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R Z3227 u125 125) u128 128),(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R Z1627 u31 31),Z3806,(R Z1627 u31 31),(R Z1627 u31 31)⟩,⟨Z2223,Z4064,Z2223,Z2223⟩⟩,⟨⟨(R u65 Z450 65),Z2901,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z3333,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u98 Z1836 98),(R Z3906 u103 103),(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨(R u45 Z2339 45),(R Z4110 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z618,Z2991,Z618,Z618⟩,⟨(R (R Z1285 u81 81) u90 90),Z3593,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z1979 u47 47) u55 55),(R Z3946 u96 96),(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩,⟨Z2476,Z4158,Z2476,Z2476⟩⟩,⟨⟨(R u15 Z780 15),(R u64 Z3088 64),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u84 Z1429 84),Z3724,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u45 (R u43 Z2076 43) 45),(R Z4029 u23 23),(R u45 (R u43 Z2076 43) 45),(R u45 (R u43 Z2076 43) 45)⟩,(R Z2641 u119 119)⟩⟩,⟨⟨⟨Z288,(R (R Z2747 u119 119) u125 125),Z288,Z288⟩,⟨(R u84 Z952 84),(R u64 (R u63 Z3266 63) 64),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u98 Z1735 98),Z3835,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2261,(R Z4071 u96 96),Z2261,Z2261⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z2910 u119 119) u128 128),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3458,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1852,Z3914,Z1852,Z1852⟩,⟨Z2369,Z4135,Z2369,Z2369⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),Z3003,(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3632,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z2011,Z3957,Z2011,Z2011⟩,⟨(R Z2485 u128 128),Z4162,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u15 Z784 15),Z3111,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3739,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u98 Z2145 98),(R Z4033 u23 23),(R u98 Z2145 98),(R u98 Z2145 98)⟩,(R Z2646 u119 119)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1091536 ok1091536)
