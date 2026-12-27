import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9663963152) (lf 90119) (lf 90119)) (lf 88859811120682653817520134) (lf 6107537483) (lf 136905372803241)) (node (node (lf 918828892453707914) (lf 1966115) (lf 918828892453707914) (lf 918828892453707914)) (lf 26941189316623) (lf 114912858316945) (lf 66528306077785)) (node (node (lf 117108257235091) (lf 16107880534) (lf 117108257235091) (lf 117108257235091)) (lf 16443154611) (lf 12617996333166656897094) (lf 3244331)) (node (lf 120407060603019) (lf 846779546229620890) (lf 1008927827197329564) (lf 3539287))) (node (node (node (lf 4765048839) (lf 85772107743256) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 6241755211) (lf 1941613)) (node (node (lf 96216999387275) (lf 16107552814) (lf 96216999387275) (lf 96216999387275)) (lf 3288719405) (lf 8855378520966094717072) (lf 1794235)) (node (node (lf 47832447000599) (lf 15435874405) (lf 47832447000599) (lf 47832447000599)) (lf 1396146124410372118) (lf 53332287348761) (lf 3424567)) (node (lf 8117414157133615939732) (lf 11953940565911115726914) (lf 1585320401457348696) (lf 3539297))) (node (node (node (lf 900812294115631238) (lf 136349643374616) (lf 900812294115631238) (lf 900812294115631238)) (lf 3959808043) (lf 15906480269) (lf 1990771)) (node (node (lf 114909770817679) (lf 113262180548666) (lf 114909770817679) (lf 114909770817679)) (lf 1080961229026295952) (lf 133605361361107) (lf 3449251)) (node (lf 963853893275631750) (lf 66524279136281) (lf 12765570287955625000986) (lf 3522881)) (node (lf 123156108116120) (lf 98530627489893313900199942) (lf 860261) (lf 3457387))) (node (node (node (lf 11476885643) (lf 11678277678) (lf 11476885643) (lf 11476885643)) (lf 7315267629) (lf 936862535504150670) (lf 16309182643)) (node (node (lf 3422773267) (lf 16241279043) (lf 3422773267) (lf 3422773267)) (lf 102816485367955) (lf 7852466261) (lf 3408159)) (node (lf 828750302635262088) (lf 1116994424628740248) (lf 6241869901) (lf 3359055)) (node (lf 1482915) (lf 5973286983) (lf 127558852821190) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 102264245534736) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 6107521035) (lf 9150666052579048063144)) (node (node (lf 43431850270731) (lf 16643981347) (lf 43431850270731) (lf 43431850270731)) (lf 1360112928808026126) (lf 132506252353743) (lf 1693419988130267192)) (node (node (lf 117108525703317) (lf 14630559834) (lf 117108525703317) (lf 117108525703317)) (lf 12685058197) (lf 118211661586583) (lf 3440943)) (node (lf 981870491076804746) (lf 103915929829532) (lf 6510338135) (lf 3473755))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 7315628109) (lf 131957302001868)) (node (node (lf 113811198713999) (lf 12214362166) (lf 113811198713999) (lf 113811198713999)) (lf 3288670225) (lf 63227757764691) (lf 25502318700)) (node (node (lf 5838659591) (lf 16241279077) (lf 5838659591) (lf 5838659591)) (lf 100617327796375) (lf 66526963769429) (lf 3211577)) (node (lf 6375563287) (lf 1745101) (lf 15101296848) (lf 3408231))) (node (node (node (lf 1812062219) (lf 100066027552796) (lf 1812062219) (lf 1812062219)) (lf 102816082665643) (lf 44535523139599) (lf 63228563054643)) (node (node (lf 114910844559497) (lf 12483076154) (lf 114910844559497) (lf 114910844559497)) (lf 63225610018867) (lf 120410953375891) (lf 3383707)) (node (lf 1253401) (lf 8120639529) (lf 14832853203) (lf 3227973)) (node (lf 319523) (lf 127007486189767) (lf 1908965) (lf 3359091))) (node (node (node (lf 9887797121270329483274) (lf 12483584058) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11611234445) (lf 1712209) (lf 66528306159701)) (node (node (lf 12013707411) (lf 123159127523406) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 14832804051) (lf 3522847)) (node (lf 3959660571) (lf 32439015923739) (lf 6510321741) (lf 3539279)) (node (lf 1482925) (lf 7047159881) (lf 127008761233574) (lf 3416479)))) (node (node (node (node (lf 89070240874630) (lf 119856431841296) (lf 89070240874630) (lf 89070240874630)) (lf 127005875298439) (lf 120410282221707) (lf 7315677259)) (node (node (lf 5301739535) (lf 11677491246) (lf 5301739535) (lf 5301739535)) (lf 96218744414351) (lf 123709085556881) (lf 16712106216)) (node (node (lf 954862087250813074) (lf 133055537627226) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499191) (lf 118211594469526) (lf 3211569)) (node (lf 1286173) (lf 21475295280) (lf 6376087631) (lf 3293533))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 14832738507) (lf 132507057856689)) (node (node (lf 927820697673220230) (lf 123157516910646) (lf 927820697673220230) (lf 927820697673220230)) (lf 97318524493969) (lf 63227757748243) (lf 3162371)) (node (node (lf 100615582834835) (lf 16108011622) (lf 100615582834835) (lf 100615582834835)) (lf 828762948696850582) (lf 66526963769369) (lf 3506491)) (node (lf 157236471218190) (lf 1630279) (lf 15101198496) (lf 3539303))) (node (node (node (lf 5033385995) (lf 119857237147676) (lf 5033385995) (lf 5033385995)) (lf 837765199746654370) (lf 12322848423588720623630) (lf 1666395090623021106)) (node (node (lf 7674638247921714299016) (lf 133053390143546) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610002451) (lf 1089988771796639890) (lf 3227925)) (node (lf 101715631349911) (lf 136901614297269) (lf 14698504347) (lf 3162439)) (node (lf 1368227) (lf 118211393151111) (lf 1612345848116297798) (lf 3539315))) (node (node (node (lf 95118293049483) (lf 14362001443) (lf 95118293049483) (lf 95118293049483)) (lf 15906250925) (lf 44535523123217) (lf 112434528969722038816768052)) (node (node (lf 14161207443) (lf 16107814990) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 14832803989) (lf 3260709)) (node (lf 6107127827) (lf 172627285327898) (lf 123709890978005) (lf 3162451)) (node (lf 1368103) (lf 13490512009) (lf 13282128667113555558440) (lf 3383707)))) (node (node (node (node (lf 2617368583) (lf 126453501706256) (lf 2617368583) (lf 2617368583)) (lf 8486322024707295297670) (lf 119860459298954) (lf 199018853187658)) (node (node (lf 3154239495) (lf 123156980039726) (lf 3154239495) (lf 3154239495)) (lf 96768768688270) (lf 132505178546321) (lf 16712007864)) (node (node (lf 1677910035) (lf 126458870415456) (lf 1677910035) (lf 1677910035)) (lf 30239992635415) (lf 66526426882133) (lf 3309875)) (node (lf 121506572181645) (lf 811075) (lf 778319) (lf 3408225))) (node (node (node (lf 92919001391241) (lf 15369175064) (lf 92919001391241) (lf 92919001391241)) (lf 15637749897) (lf 15906513101) (lf 1085497268139327664)) (node (node (lf 10035389090457605734408) (lf 16107618358) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 132503030800529) (lf 102158438020455122562727954) (lf 3260675)) (node (node (lf 118209782161559) (lf 16644964472) (lf 118209782161559) (lf 118209782161559)) (lf 3825655861) (lf 51133398278171) (lf 3408193)) (node (lf 123705863938201) (lf 56630687948871) (lf 106994141352965631956762658) (lf 3342697))) (node (node (node (lf 13624254603) (lf 16107405340) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 114912858300559) (lf 134706483716307)) (node (node (lf 1204243) (lf 14630469699) (lf 1204243) (lf 1204243)) (lf 92487031319405306755432466) (lf 5973385299) (lf 3326235)) (node (lf 720660063086346376) (lf 136901614280857) (lf 53332555817037) (lf 3162443)) (node (lf 434217) (lf 1035941177416278150) (lf 128108608643271) (lf 3375481))) (node (node (node (lf 112710479126669) (lf 15033172003) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488486540) (lf 12396644407632502292552) (lf 1117027414004498644)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852204085) (lf 48934106587207) (lf 3211559)) (node (lf 85232590957988797898440714) (lf 102816351084699) (lf 121510733389981) (lf 3359063)) (node (lf 56628003266567) (lf 1044949476249747592) (lf 132506789404841) (lf 3506559))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10939924496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059377319) (lf 6107553867) (lf 132506789159081)) (node (node (lf 918828892453732493) (lf 1966243) (lf 918828892453732493) (lf 918828892453732493)) (lf 1360113478899417126) (lf 123709085573321) (lf 66528305946681)) (node (node (lf 99516339626131) (lf 133055269191766) (lf 99516339626131) (lf 99516339626131)) (lf 12685090997) (lf 12617996333166656897046) (lf 3309867)) (node (lf 120409073885339) (lf 103916399665309) (lf 1008927827197264028) (lf 3211609))) (node (node (node (lf 9597689991) (lf 10200834072) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 6241787981) (lf 893005)) (node (node (lf 113809185431691) (lf 133052584837166) (lf 113809185431691) (lf 113809185431691)) (lf 3288719401) (lf 8855446076609772716176) (lf 16242131130)) (node (node (lf 3691175955) (lf 15436914790) (lf 3691175955) (lf 3691175955)) (lf 101717107957927) (lf 66526426882121) (lf 3473719)) (node (lf 8117414157133615939724) (lf 1679561) (lf 1585320401457348688) (lf 3309923))) (node (node (node (lf 900812294652502150) (lf 10469269532) (lf 900812294652502150) (lf 900812294652502150)) (lf 3154468875) (lf 8707854109071898132620) (lf 64329148555347)) (node (node (lf 114908697043081) (lf 117660227125306) (lf 114908697043081) (lf 114908697043081)) (lf 1080961228892078224) (lf 120410819158163) (lf 3482023)) (node (lf 963870386017198226) (lf 3825639449) (lf 12765570287955624935450) (lf 3547567)) (node (lf 123156108116112) (lf 98531217785703672605851654) (lf 893029) (lf 3539307))) (node (node (node (lf 13624369291) (lf 12214255651) (lf 13624369291) (lf 13624369291)) (lf 7315234829) (lf 114363102478478) (lf 1099011914909499570)) (node (node (lf 5570256915) (lf 16643981379) (lf 5570256915) (lf 5570256915)) (lf 102816619585683) (lf 5973385237) (lf 3440927)) (node (lf 1269787) (lf 1116994424628641944) (lf 6241869853) (lf 3408207)) (node (lf 1417385) (lf 7047028807) (lf 127558852821158) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 9664225296) (lf 1204363) (lf 1204363)) (lf 100617059360903) (lf 99739700883462732043010058) (lf 8855486620552901755048)) (node (node (lf 1140973575) (lf 16644333688) (lf 1140973575) (lf 1140973575)) (lf 97318524510375) (lf 123709085573265) (lf 1693419988130136120)) (node (node (lf 117110136316053) (lf 15369715802) (lf 117110136316053) (lf 117110136316053)) (lf 16443220149) (lf 14430126278) (lf 3457327)) (node (lf 981886983818403986) (lf 21475295280) (lf 6510338127) (lf 3490139))) (node (node (node (lf 11208351879) (lf 102264782405656) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 6241755149) (lf 131957302001836)) (node (node (lf 113811198697611) (lf 113261912113206) (lf 113811198697611) (lf 113811198697611)) (lf 11215841098488869093392) (lf 63228026200147) (lf 25502318684)) (node (node (lf 5838921751) (lf 16242221170) (lf 5838921751) (lf 5838921751)) (lf 828762948696850582) (lf 53332287332377) (lf 3359035)) (node (lf 6375563279) (lf 1876173) (lf 123709823778976) (lf 3424615))) (node (node (node (lf 2885804043) (lf 102265050841116) (lf 2885804043) (lf 2885804043)) (lf 96218878664843) (lf 44535523106831) (lf 1666395641519816786)) (node (node (lf 114910844690577) (lf 15369453626) (lf 114910844690577) (lf 114910844690577)) (lf 63225878454323) (lf 133605092909203) (lf 3244301)) (node (lf 48932092846103) (lf 8120639513) (lf 121510733439131) (lf 3260741)) (node (lf 352291) (lf 113812943986823) (lf 1941733) (lf 3391859))) (node (node (node (lf 86321394720907) (lf 1335363) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 53331750412365) (lf 7852679253)) (node (node (lf 14161191059) (lf 13825253454) (lf 14161191059) (lf 14161191059)) (lf 8929061901273753084066) (lf 16443416787) (lf 3178789)) (node (lf 6107144219) (lf 1414162721943142426) (lf 53332555702301) (lf 3211601)) (node (lf 1876141) (lf 99135754527527676485877768) (lf 1908841) (lf 3441021)))) (node (node (node (node (lf 1105927) (lf 123154966773776) (lf 1105927) (lf 1105927)) (lf 6715398561535624495238) (lf 120410416439435) (lf 7315677227)) (node (node (lf 43433863553039) (lf 113261375242286) (lf 43433863553039) (lf 43433863553039)) (lf 792729753094504590) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 954862087519248530) (lf 136354072559706) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772796967) (lf 14430027926) (lf 3244337)) (node (lf 1279072873654468628) (lf 581699) (lf 778331) (lf 3342685))) (node (node (node (lf 13356032135) (lf 119856968712216) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 15906480331) (lf 132506789224625)) (node (node (lf 927837190347636870) (lf 12214640694) (lf 927837190347636870) (lf 927837190347636870)) (lf 132503030849705) (lf 63228026183699) (lf 3187075)) (node (node (lf 118207768879251) (lf 133056342933606) (lf 118207768879251) (lf 118207768879251)) (lf 101167352037526) (lf 103972048106303450790821912) (lf 3522875)) (node (lf 157236471185422) (lf 47834058006599) (lf 123709823778976) (lf 3178857))) (node (node (node (lf 5033517067) (lf 123155772080156) (lf 5033517067) (lf 5033517067)) (lf 783720904639398026) (lf 12322848423588720590862) (lf 16443662563)) (node (node (lf 7674638256168252850316) (lf 136351925076026) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878437907) (lf 1089990970819895442) (lf 3211543)) (node (lf 101715094462601) (lf 101717107875993) (lf 990912328639266970) (lf 3211591)) (node (lf 1400995) (lf 127007486173319) (lf 1612345848116297766) (lf 3309941))) (node (node (node (lf 112710479093899) (lf 14362632278) (lf 112710479093899) (lf 112710479093899)) (lf 12684992653) (lf 53331750412305) (lf 136905641320661)) (node (node (lf 12013756563) (lf 133054732320846) (lf 12013756563) (lf 12013756563)) (lf 3825639475) (lf 16443416725) (lf 3309861)) (node (lf 3959644171) (lf 1414162721943142426) (lf 123709890977997) (lf 3277139)) (node (lf 56628003282983) (lf 15638077641) (lf 13282196222757233557544) (lf 3408255)))) (node (node (node (node (lf 4764852231) (lf 16107307024) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 119860593516682) (lf 199018853187626)) (node (node (lf 5301723143) (lf 11677769774) (lf 5301723143) (lf 5301723143)) (lf 96768768655502) (lf 132506252353681) (lf 136905574121656)) (node (node (lf 1677910023) (lf 16107962464) (lf 1677910023) (lf 1677910023)) (lf 1396146674501828646) (lf 48934106603545) (lf 3326259)) (node (lf 121508719730837) (lf 630857) (lf 1843297) (lf 3440993))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 14027432077) (lf 132506990543024)) (node (node (lf 79724190736521) (lf 133053121708086) (lf 79724190736521) (lf 79724190736521)) (lf 797232803100295312) (lf 120410953392339) (lf 3293443)) (node (node (lf 118209782145171) (lf 136355683172466) (lf 118209782145171) (lf 118209782145171)) (lf 3825655849) (lf 51133398212635) (lf 3440961)) (node (lf 123705863938193) (lf 47834057990151) (lf 126459139874978) (lf 3359083))) (node (node (node (lf 10403045515) (lf 133051376877596) (lf 10403045515) (lf 10403045515)) (lf 3288703019) (lf 114912858267791) (lf 134706483585203)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 102816619602099) (lf 6241820755) (lf 3375389)) (node (lf 828750302635278484) (lf 136901614182553) (lf 6510321755) (lf 3195211)) (node (lf 10773348927599370633250) (lf 1035945575462789254) (lf 128108608643239) (lf 3408249))) (node (node (node (lf 112711552868493) (lf 15033720928) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 12396576851988690042896) (lf 1103514964915290292)) (node (node (lf 10182981059645284720658) (lf 14362124374) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12416622771) (lf 48934106587159) (lf 3260711)) (node (lf 102814874558611) (lf 12550824107) (lf 123709890928797) (lf 3408215)) (node (lf 56628540137479) (lf 1663051) (lf 136904835915977) (lf 3539327))))) (node (node (node (node (node (lf 1138823) (lf 95667175669776) (lf 1138823) (lf 1138823)) (lf 127005338443943) (lf 50033081278475) (lf 136904835670185)) (node (node (lf 1171471) (lf 16241279011) (lf 1171471) (lf 1171471)) (lf 1360113478899417102) (lf 132505178595529) (lf 66527500640313)) (node (node (lf 117108525670547) (lf 136353804124246) (lf 117108525670547) (lf 117108525670547)) (lf 12416622741) (lf 12617996333166656798742) (lf 3359023)) (node (lf 120409073868947) (lf 103916399599773) (lf 995415378645057692) (lf 3359067))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 7315529805) (lf 892973)) (node (node (lf 96216999387271) (lf 136351119769646) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 1728595) (lf 7852630109)) (node (node (lf 5838659603) (lf 1966181) (lf 5838659603) (lf 5838659603)) (lf 101717107957911) (lf 48934106505241) (lf 3506487)) (node (lf 8117414155484147122316) (lf 1745097) (lf 1585320401457315920) (lf 3342691))) (node (node (node (lf 1138699) (lf 10940022812) (lf 1138699) (lf 1138699)) (lf 3959775243) (lf 1695823) (lf 64329148555315)) (node (node (lf 114910844559501) (lf 119859250413626) (lf 114910844559501) (lf 114910844559501)) (lf 1466419) (lf 133604958691475) (lf 3514795)) (node (lf 963870386017198214) (lf 8120639541) (lf 12765570287405265141786) (lf 3178821)) (node (lf 123156108083344) (lf 98531217821732469624815622) (lf 958565) (lf 3285391))) (node (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (lf 11879686315) (lf 114363102445710) (lf 2007157)) (node (node (lf 5570453523) (lf 117661569302606) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 7852499029) (lf 3473695)) (node (lf 1946378259) (lf 1116994424494424216) (lf 6510321749) (lf 3457359)) (node (lf 1482921) (lf 5973352521) (lf 1044962122311188646) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 113259361976336) (lf 1335435) (lf 1335435)) (lf 127005875364007) (lf 120410416455883) (lf 9150634525732254580904)) (node (node (lf 43431850270727) (lf 100067235512366) (lf 43431850270727) (lf 43431850270727)) (lf 97318524510351) (lf 132505178595473) (lf 1693419987324829752)) (node (node (lf 117110136348821) (lf 126458467762266) (lf 117110136348821) (lf 117110136348821)) (lf 16443154581) (lf 118211594469526) (lf 3522863)) (node (lf 981886983818403978) (lf 2621496) (lf 794719) (lf 3539291))) (node (node (node (lf 13355835527) (lf 10201096216) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 7315496973) (lf 130307430383788)) (node (node (lf 113811198697607) (lf 117659958689846) (lf 113811198697607) (lf 113811198697607)) (lf 97318524526737) (lf 63228026216531) (lf 25502253148)) (node (node (lf 47832446984199) (lf 16643981413) (lf 47832446984199) (lf 47832446984199)) (lf 101167352135846) (lf 66526963769417) (lf 3391803)) (node (lf 157231907782670) (lf 1876181) (lf 15101296800) (lf 3457383))) (node (node (node (lf 5033287691) (lf 113260167282716) (lf 5033287691) (lf 5033287691)) (lf 102815948431499) (lf 43435743043599) (lf 1666395641519816754)) (node (node (lf 6493974569610265067656) (lf 126456320278586) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32439284424723) (lf 1089990970954121427) (lf 3244303)) (node (lf 48932092846089) (lf 94300641405253634983526424) (lf 14832853195) (lf 3293509)) (node (lf 417827) (lf 127008023060679) (lf 2007269) (lf 3424627))) (node (node (node (lf 95117487743115) (lf 13825064995) (lf 95117487743115) (lf 95117487743115)) (lf 12685025453) (lf 44535523155985) (lf 7852679221)) (node (node (lf 10403111059) (lf 15369617486) (lf 10403111059) (lf 10403111059)) (lf 8929043885775664726162) (lf 14295916693) (lf 3195173)) (node (lf 50031738724379) (lf 172627285393450) (lf 6510321693) (lf 3244369)) (node (lf 1876149) (lf 14027399367) (lf 66527500755017) (lf 3539325)))) (node (node (node (node (lf 1006706695) (lf 9664503824) (lf 1006706695) (lf 1006706695)) (lf 8486285992611741450374) (lf 119860593524939) (lf 7315480619)) (node (node (lf 3154239499) (lf 117659421818926) (lf 3154239499) (lf 3154239499)) (lf 96768768688294) (lf 132506252353737) (lf 16712106168)) (node (node (lf 954862087519273109) (lf 15033213024) (lf 954862087519273109) (lf 954862087519273109)) (lf 31339772796951) (lf 118211594469526) (lf 3162419)) (node (lf 1279072873654468620) (lf 614467) (lf 6376054863) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 123155503644696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524425) (lf 13758980237) (lf 132506990739664)) (node (node (lf 1187857) (lf 15369420854) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 102157552558725185994768402) (lf 3195139)) (node (node (lf 100615582834823) (lf 136354877866086) (lf 100615582834823) (lf 100615582834823)) (lf 100617260679318) (lf 1794139) (lf 3350935)) (node (lf 1288081172219478030) (lf 56630151028807) (lf 1859683) (lf 3211625))) (node (node (node (lf 9597722763) (lf 10469810204) (lf 9597722763) (lf 9597722763)) (lf 837764100167843978) (lf 12322848423038629232654) (lf 16443662547)) (node (node (lf 7674638256168252850312) (lf 13825065027) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92484965266054652776169490) (lf 1089990970954113170) (lf 3244315)) (node (lf 101715631349897) (lf 136901614297257) (lf 1810525) (lf 3342663)) (node (lf 1466531) (lf 127008023044231) (lf 1612345848116068390) (lf 3342709))) (node (node (node (lf 112711552835723) (lf 14630469667) (lf 112711552835723) (lf 112711552835723)) (lf 15906349229) (lf 53331750395921) (lf 136905641320629)) (node (node (lf 14161240211) (lf 136353267253326) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 1098999269653364884) (lf 3326245)) (node (lf 6107127819) (lf 12685107379) (lf 123709890977949) (lf 3293523)) (node (lf 56628540153895) (lf 14027399305) (lf 136905372803303) (lf 3441023)))) (node (node (node (node (lf 2617434119) (lf 133050571571216) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 1679437) (lf 199018852991018)) (node (node (lf 5301985295) (lf 15369355310) (lf 5301985295) (lf 5301985295)) (lf 96218677297294) (lf 8855446076609906966728) (lf 1990875)) (node (node (lf 3691192343) (lf 133055940280416) (lf 3691192343) (lf 3691192343)) (lf 1396146674501828630) (lf 53332287348809) (lf 3359031)) (node (lf 6936696433977169445004) (lf 696393) (lf 53332555800657) (lf 3490145))) (node (node (node (lf 110512261177481) (lf 16107372568) (lf 110512261177481) (lf 110512261177481)) (lf 3154485291) (lf 15906611405) (lf 132506722107568)) (node (node (lf 88520417992841) (lf 136351656640566) (lf 88520417992841) (lf 88520417992841)) (lf 1080961229026328744) (lf 133605092925651) (lf 3326211)) (node (lf 118209782145159) (lf 3825655833) (lf 50033349713947) (lf 3473729)) (node (lf 123705863905425) (lf 56630151012359) (lf 133056209641634) (lf 3391851))) (node (node (node (lf 11476787339) (lf 136349911810076) (lf 11476787339) (lf 11476787339)) (lf 7315234859) (lf 113813078204559) (lf 16309313747)) (node (node (lf 3422740499) (lf 15435874371) (lf 3422740499) (lf 3422740499)) (lf 100617462112403) (lf 7852433491) (lf 3391773)) (node (lf 828746454143238280) (lf 833265998702641304) (lf 53332555816989) (lf 3244363)) (node (lf 1384611) (lf 1646665) (lf 128108608413863) (lf 3424633))) (node (node (node (lf 112711552966797) (lf 15435874339) (lf 112711552966797) (lf 112711552966797)) (lf 26941189349415) (lf 123709085573325) (lf 1117027413064843444)) (node (node (lf 86321931657363) (lf 15369683030) (lf 86321931657363) (lf 86321931657363)) (lf 12685058227) (lf 48934106488855) (lf 3309863)) (node (lf 120407060603027) (lf 12550824091) (lf 123709890863261) (lf 3424599)) (node (lf 88858040197222780681601030) (lf 50033081294923) (lf 136904835915945) (lf 83572547584016))))) (node (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 5302214667) (lf 9150666052579048063176)) (node (node (lf 1140973579) (lf 16241680498) (lf 1140973579) (lf 1140973579)) (lf 1360113478899384334) (lf 114912858284177) (lf 1693419988130267224)) (node (node (lf 99516339658901) (lf 123159932829786) (lf 99516339658901) (lf 99516339658901)) (lf 16443187381) (lf 12617996332616565440534) (lf 3408175)) (node (lf 120409073868939) (lf 103916332548268) (lf 6510338139) (lf 3391835))) (node (node (node (lf 13355786375) (lf 95667712540696) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 5436448781) (lf 132507057627309)) (node (node (lf 113809185431687) (lf 102266795671606) (lf 113809185431687) (lf 113809185431687)) (lf 3288702993) (lf 50033618231379) (lf 208914994790492)) (node (node (lf 3691175943) (lf 1966309) (lf 3691175943) (lf 3691175943)) (lf 101717107859607) (lf 66526426882073) (lf 3522871)) (node (lf 1812127759) (lf 1876169) (lf 123709890896033) (lf 3359079))) (node (node (node (lf 1006739467) (lf 95667980976156) (lf 1006739467) (lf 1006739467)) (lf 90067113590792198824411146) (lf 44535523139655) (lf 64329148424243)) (node (node (lf 114909770817673) (lf 123157785346106) (lf 114909770817673) (lf 114909770817673)) (lf 32439284441139) (lf 133605361377491) (lf 3547567)) (node (lf 963870385950048390) (lf 3825541145) (lf 121510733439179) (lf 3195205)) (node (lf 1335331) (lf 118211393167559) (lf 1876195) (lf 3482023))) (node (node (node (lf 7453250302387237781643) (lf 12482723875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992683) (lf 113813011087502) (lf 8121131123)) (node (node (lf 10134659219) (lf 119860592590926) (lf 10134659219) (lf 10134659219)) (lf 133602945163411) (lf 7852433429) (lf 3490079)) (node (lf 1946378251) (lf 1531963) (lf 53332555767837) (lf 3490127)) (node (lf 1876137) (lf 7047094345) (lf 127558852591782) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 117657408552976) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 113813212455051) (lf 9150666052578913616040)) (node (node (lf 3154255887) (lf 102266258800686) (lf 3154255887) (lf 3154255887)) (lf 97318524477583) (lf 132506252353741) (lf 136905641238713)) (node (node (lf 810733705035423890) (lf 16107913306) (lf 810733705035423890) (lf 810733705035423890)) (lf 9002857885867424759956) (lf 14430126230) (lf 3178801)) (node (lf 981886983751221386) (lf 2621488) (lf 6376087639) (lf 3244381))) (node (node (node (lf 11208417415) (lf 113259898847256) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 14027432139) (lf 132507057856721)) (node (node (lf 783705509597364358) (lf 119858981978166) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030849709) (lf 50033618214931) (lf 3129438)) (node (node (lf 84023517546404981246148614) (lf 16644874360) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101167352135830) (lf 53332287234073) (lf 3473723)) (node (lf 157236471218198) (lf 125358554317000) (lf 123709823778976) (lf 3506535))) (node (node (node (lf 2885902347) (lf 117658213859356) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 12322848423588720623686) (lf 1666395641519685682)) (node (node (lf 7674566190327676371080) (lf 16107651130) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878470707) (lf 981902380739747986) (lf 3490065)) (node (lf 101715094462613) (lf 101717107974297) (lf 14698569931) (lf 3342661)) (node (lf 811043) (lf 127008023109831) (lf 1892455) (lf 3506547))) (node (node (node (lf 112709673787531) (lf 13825761358) (lf 112709673787531) (lf 112709673787531)) (lf 11879686285) (lf 53331750412361) (lf 8121131061)) (node (node (lf 12013723795) (lf 126457662455886) (lf 12013723795) (lf 12013723795)) (lf 8929061900174174208146) (lf 16443482325) (lf 3227941)) (node (lf 3959644179) (lf 172627285393434) (lf 105180088500219139439820828) (lf 3260753)) (node (lf 1026919682631073954) (lf 15638012103) (lf 66527500754985) (lf 3359103)))) (node (node (node (node (lf 1543626759) (lf 15369109520) (lf 1543626759) (lf 1543626759)) (lf 8486322021408760414342) (lf 113263389532298) (lf 6644391979)) (node (node (lf 5301723147) (lf 119858445107246) (lf 5301723147) (lf 5301723147)) (lf 792729753094504590) (lf 123709085524113) (lf 136905574121656)) (node (node (lf 1237015) (lf 15369764960) (lf 1237015) (lf 1237015)) (lf 31339772698647) (lf 53332287348821) (lf 3277107)) (node (lf 86322065875085) (lf 680003) (lf 778327) (lf 3375457))) (node (node (node (lf 84122371432583) (lf 10201374744) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 14832771277) (lf 132506990739632)) (node (node (lf 26939175854093) (lf 126456051843126) (lf 26939175854093) (lf 26939175854093)) (lf 132503030833297) (lf 102158438002440724053245970) (lf 3227907)) (node (node (lf 118207768879239) (lf 16242311282) (lf 118207768879239) (lf 118207768879239)) (lf 1515577) (lf 52233044189267) (lf 3375425)) (node (lf 88521223381137) (lf 56630687899719) (lf 7718363235) (lf 3309929))) (node (node (node (lf 11476770955) (lf 126454307012636) (lf 11476770955) (lf 11476770955)) (lf 837765199679471754) (lf 114912858300615) (lf 16443662515)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92487031301390908245950482) (lf 1744981) (lf 3293467)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 53332555817045) (lf 3424585)) (node (lf 1859747) (lf 963883583378350214) (lf 1612345298024710182) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 14631067738) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 53331750363153) (lf 136905641074869)) (node (node (lf 14161436819) (lf 119861129461846) (lf 14161436819) (lf 14161436819)) (lf 3825639445) (lf 1761367) (lf 3162407)) (node (lf 6107389979) (lf 12685107371) (lf 121510733455517) (lf 3342675)) (node (lf 56628540203047) (lf 15638012041) (lf 132506789404873) (lf 3473791)))) (node (node (node (node (lf 4764917767) (lf 136349106503696) (lf 4764917767) (lf 4764917767)) (lf 2751782921) (lf 5436448843) (lf 199018181902378)) (node (node (lf 81605370723237347941498886) (lf 126455514972206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1450033) (lf 8265082710607389065360) (lf 1990843)) (node (node (lf 5838675991) (lf 136354475212896) (lf 5838675991) (lf 5838675991)) (lf 1396146674501730326) (lf 66526963769431) (lf 3408183)) (node (lf 8117288054694580748428) (lf 827477) (lf 12986944728738600517712) (lf 3514795))) (node (node (node (lf 756688309946753158) (lf 133051108442136) (lf 756688309946753158) (lf 756688309946753158)) (lf 3959791659) (lf 14832738445) (lf 1085497268139327664)) (node (node (lf 97317584773263) (lf 12482797626) (lf 97317584773263) (lf 97317584773263)) (lf 1080961229026328720) (lf 118211795902611) (lf 3350935)) (node (lf 819738705199775878) (lf 8120639543) (lf 12765570287955625001034) (lf 3506497)) (node (lf 88521156264080) (lf 56630687883271) (lf 827491) (lf 3441003))) (node (node (node (lf 13624270987) (lf 11677319203) (lf 13624270987) (lf 13624270987)) (lf 3288702989) (lf 114363102478534) (lf 16309313715)) (node (node (lf 5570224147) (lf 1966147) (lf 5570224147) (lf 5570224147)) (lf 133602945179827) (lf 6241853525) (lf 3359007)) (node (lf 828750302635278472) (lf 1116994424628740264) (lf 6241869909) (lf 3342667)) (node (lf 1417379) (lf 5436416071) (lf 127008828350631) (lf 3449251))) (node (node (node (lf 918828891648401546) (lf 15436374118) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189349391) (lf 132505178595533) (lf 2039929)) (node (node (lf 99516071190675) (lf 126458199326806) (lf 99516071190675) (lf 99516071190675)) (lf 12148170901) (lf 47834326425623) (lf 3162411)) (node (lf 102814874558603) (lf 12550758555) (lf 1008927827197329612) (lf 3490135)) (node (lf 88859811084653856798556166) (lf 5302231115) (lf 136905372803273) (lf 85771570872336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174249ec4c70a15 0x118a49fc3930732 0x17424a0c46707da 0xec428549438762) (w 0x1fc43d349458ba2 0x1b7e3f886de8f4f 0x25260d789478e6e 0x1c263d587df0e11)) (q (w 0x1cda4a5c5311075 0x251c1c7494d8fe2 0x246c298883c929f 0x5dc0d749519272) (w 0x2a4240846292a7 0x1d06363874092ab 0x252c48c49578722 0x1b1439f494b926a))) (q (q (w 0x1f724acc6e70722 0x257639d895b8fbe 0x1c124afc177118d 0x16342d249618fe2) (w 0x259636f879692c7 0x1b144b3c7f90d5d 0x6cc4b5c6e712d3 0x1b243f786ae92db)) (q (w 0x1fba4b8c7d912df 0x1abc4b9c7970fe2 0x1caa4bbc5a512eb 0x1e54379472b8fe2) (w 0xe844bcc1db0e9a 0x25f64b8868a92f7 0x175c4bfc6c30f59 0x260e115832e9303)))) (q (q (q (w 0xcba382c94d0e09 0x8b43074985866e 0x26260148464930f 0xeba4c5c3a30831) (w 0xcba4c6c481090e 0x1ba24c7c13105ce 0x5dc0d886e98d8e 0x1b3a4c8c6af0ff6)) (q (w 0x7dc14146cf8f3e 0x1c2c3e386e49327 0x265e1d88464932b 0xcd24ccc117065d) (w 0x6c24cdc5d703e2 0x164c483499d82ee 0x904142499f8b1a 0x203c1e788189343))) (q (q (w 0x23dc1e7890c9347 0x269e2458464934b 0x1bac38ac7e10e29 0xc6a4d4c1db05ae) (w 0x177430649ab867e 0x103c22f49ad87de 0x11fc1d749af88fe 0x6c24d8c3ed07b2)) (q (w 0x4740d949b3932a 0xba617d82e8936b 0xdb44dbc72b0e6d 0x1f5c36849b9871a) (w 0x1f5c3a446cb8d96 0x1b462b783a10f1e 0x1a623c7c20d0bc5 0x251c0d949bb8bea))))) (q (q (q (q (w 0x12242d849bd871e 0x27064398010937f 0x1e724e1c6c90fc9 0x271639f879d8f3e) (w 0x1f1c3b249c78b46 0x272e24a85b09393 0x1c823b3c79f0ecd 0x25942d147218d82)) (q (w 0x1f9c3f48738939b 0x424e8c38f139f 0x1e124e9c17d0302 0x1b1439849d58fe2) (w 0x27663f4872c93af 0x275c3c549db8dc2 0x21a44e988c493af 0x21de43b801093a7))) (q (q (w 0x274c0c1817b02fe 0x27764ea87e493a7 0x424efc87b0021 0x120c1d7486990d2) (w 0x278e1e7845e93c3 0x1aba4f0c57313c1 0x165447b47f58fea 0x1b0c38549e58b22)) (q (w 0x1cf639e82870d87 0x62e0c6800b0315 0x23920c6c47d075d 0x1c724f3c5990b2e) (w 0x27a639b871d8fe2 0x1b1439249eb863e 0x1df63ef877c8e4b 0x1fc43bc49ed8dc6)))) (q (q (q (w 0x27be39086e28ef3 0x1fda432c8650021 0x1abc38589f18f8e 0x1c324f9c2870e17) (w 0xcfc482470d8d8e 0x83419a49f5915a 0x22b428f88bc93ef 0x1de43cb49f99162)) (q (w 0x27f63f487e693f7 0x247a362c6c50dcd 0x1bb2373c8b1067e 0x1ca60ed87290fc6) (w 0x7ba4ffc357065d 0xe82439c8fd10e6 0x1afc37a4a018e8a 0xbdc4bc46bf83b6))) (q (q (w 0x27141c742f78742 0x25e6264850e8deb 0x280e0e881d50669 0x1d8239ec73d071d) (w 0x1fa43c347618fe2 0x1b923bdc77b140b 0x23fa372c4531392 0x6ca503c9010bea)) (q (w 0x2ba504c8930dca 0x282e232845f00be 0x19a506c59711f9 0x283e21885730316) (w 0x23da508c5991125 0x179a509c5970b26 0x83414e4a15841a 0x118c1ed8065142f)))))) (q (q (q (q (q (w 0x1fba50cc0ab08ca 0x1fbe357838f129a 0xabc31d826b0529 0x166447a4a1b8912) (w 0x287e2cb8904943b 0xd324acc9590365 0x421a6c92d0e52 0x280c008472990c2)) (q (w 0x21be437801090c3 0x280e2cb858d11f1 0x2472510c58d1231 0x44a511c58d0b6e) (w 0x163448b411385fe 0x21ee2c6887a944b 0x241a513c579033d 0xa62514c85302d6))) (q (q (w 0x28b60558a2b849e 0x28be14389950365 0x143a518c9b10c79 0x74410a4a33897e) (w 0x18dc1f9860c842b 0x195c1774a358c76 0x5a442b46578602 0x1e7c3fc4a37919a)) (q (w 0x17242e686928ff3 0x225428f88a49473 0x214c2b189069477 0xe941d484a2947b) (w 0x1eee3f887ba947f 0xdc2520c3d308c9 0x7941b04a438482 0xa941c8436186c6)))) (q (q (q (w 0x1f363ef87cc86c7 0x1194233842f0831 0x1fc63f887c8948b 0xe32523c3d108c9) (w 0x292e3558a49939e 0x293630c87bb0fc9 0x1c7e3e587e90e3d 0x1faa3e4c9c30f91)) (q (w 0x1b063ee86ab0d82 0xe323eec5cb0c59 0x26dc1b749c38e6e 0x1ac2528c38d149f) (w 0xc3758a538fc2 0x8f41218a5583b6 0x29663f487ca94af 0x1c7e326871f0639))) (q (q (w 0xa2252dc29f0c75 0x1fa43d44a5d8482 0xfec30c47cb8f96 0xa14382838e94bf) (w 0xa531c2a514c3 0xf6a358c6b30d62 0xc423246b387da 0x299e33286a894cb)) (q (w 0x118a534c6670c9d 0x952359c4670d66 0x1fa43834a6b84ca 0xcf419f88408e0f) (w 0x26de4db837094db 0x29be46982411149 0xa22538c485075d 0x1b1c3994a7383ee))))) (q (q (q (q (w 0x1cce31086ac8d8f 0x175a53ac6670d55 0xcfc1c84a7783ee 0x16342cc88e894f3) (w 0x29f611d829c94f7 0x22c253fc58d1069 0x21ec0084a818b1a 0xe344f4831c90f7)) (q (w 0x2a16099850c9507 0x76c3b887e10dd5 0x2a262c68898950f 0x1cbc3e0c7c70f81) (w 0x99c13682989517 0x2a3e1148298951b 0x1ef2548c2cf06dd 0x2a2c30d4a938fd2))) (q (q (w 0x13ac2684a8b86e2 0x2a5e2428464952b 0x1ef254cc6c706d9 0x1c1e30f82850e0e) (w 0x1dc23dec6210c69 0x2a6e3a287718fc2 0x174254ec3a1096a 0x1f843ac4a9f8bd6)) (q (w 0x27862b889e08eb3 0x16a2550c5ad0b62 0xa9440d4aa38912 0xcba553c8a1154b) (w 0xf1c2894aa9858a 0x2ab601584649557 0x8523d5c7df0f55 0xf3c23349839306)))) (q (q (q (w 0x2ac602d8462955f 0x16a2559c573075d 0xcc2304ab58ae2 0xf1c22f4ab78056) (w 0x2aee01985129573 0x7a41614abd805e 0x18ec119860c957f 0x122431d4ac18c6a)) (q (w 0x2b1616283349587 0x1432563c1e306c9 0x13a41d7450d8a8e 0x1a64183867a9593) (w 0x15c45594acb8d22 0x2b36293868a9567 0xafe16081e3057d 0x1a62160c4570a15))) (q (q (w 0x8dc3054acf8bd6 0x1ab2568c6910d2a 0x1f0430e4a4d949a 0x636241818c95a7) (w 0xcd256ac48908bd 0x209400849839306 0x1b243f286ac904b 0xc52987448d93)) (q (w 0xb3452a47458742 0x77400842c7858e 0xb3624a83ae83bb 0x294e34885cd1595) (w 0xcd2545c2411515 0x10dc2d64ad785ca 0x163c4724ad98b62 0x225a4f2c9e511ce))))))) (q (q (q (q (q (q (w 0x16ea56dc8950b1e 0xf41d745bb8b8e 0x1bd42d0403d83ce 0x16041d4858283cf) (w 0x160e03184668b03 0x1a5237aca4f071d 0x201a56ec691046e 0x2b864468adf811e)) (q (w 0x139c216826312f5 0x1aac35683450692 0x1f941c68193032a 0x6ba131c7370db6) (w 0xcba216c597023e 0x1fa437044e785ba 0x2b96333897c95c7 0x1fca573c9750b41))) (q (q (w 0x1abc29f8ae9940a 0x2bb62c3855b15d7 0x10161fe84050e89 0x179a577c16b04c5) (w 0xdc2578c3f307da 0x27bc0d94af393b6 0x6ec25049ef863a 0xea41d285a90b5a)) (q (w 0x18b621e862c95eb 0x2bde30f83690ca1 0x1b2629f86c90f09 0x9e01383f10085) (w 0x17d431e4af9846a 0x14144fd85a495f7 0x1e1e571878693f7 0x2b8e0bb854312a6)))) (q (q (q (w 0x2bf625784a70e89 0x1a3414f85eb0c79 0xb3257fc34b0722 0x5ac2a142cd891e) (w 0x9c43164b018806 0x7ba581c63d0c6a 0x83c10280110496 0x6c44b285a4960b)) (q (w 0x6ba583c09108e6 0xf3c28a4b0982d2 0x2c362ad85429617 0x2ac2547ca8f0539) (w 0x1fcc3574ab180c6 0x25a64b4878a961f 0x1aba392c7250efd 0x1d943e387f78fee))) (q (q (w 0x6ba3e3c4550ecb 0x2444b64b1192d6 0x140c4f681b29627 0x8242fc85e2962b) (w 0x2c6623785a4962f 0x1fe635787f90efd 0x25ac4a94b1b8a0a 0x2c762b68ae692d7)) (q (w 0x1f9c58fc7e9161d 0xcca591c6a71643 0x2b9a592c20706a6 0x1fa43f94b278ab6) (w 0x1d3c1d047e78fce 0x1abc4f887ac8e9f 0x1ab23f9c5d10f5b 0x11a42d149cf939e))))) (q (q (q (q (w 0x118c594c79713e3 0x1dfe3cf877e9657 0x1ab258dc12b1635 0x113a3f3c6af0fce) (w 0x1b1c3fd4b2d88d2 0x1c9a597c6af06e6 0xc428747278e86 0xd5c34b47438a16)) (q (w 0x118c016845e9663 0x2cd601484669667 0xc8259bc4891665 0xf642854b398e4e) (w 0x2ccc1ed4b3b8e86 0xbc10a4b3d88be 0x6ba59fc32d065e 0x10e42d44b418256))) (q (q (w 0x3c41974b43887a 0x178c1158698968b 0x8242f14b478bfa 0xe825a5c5fd1693) (w 0xcc1eb47498e92 0x17a25a6c5e10bc6 0x261c2f44b4f87a6 0x2c7c39649878bc2)) (q (w 0x1a4258fc3710e5b 0xfec59e4b518bea 0x1e5c2d14b5388d2 0x2d5e2c9896c96ab) (w 0x182a288c3b10a21 0x19943554b59845a 0x2d760bb854296b7 0xed43a6c74d0741)))) (q (q (q (w 0x1aba5afc5d10f2a 0xd2c1c64b618b26 0x2d96249863a96c7 0x17442eb82210be5) (w 0x143c09988268443 0x2a6c1d04b678a62 0x1e2e3cf878a9537 0xc723c2c94d0f09)) (q (w 0x1fc0d2479f8256 0x2da62448ac0929b 0xe32396c72d06dd 0x25cc2d1495d92ba) (w 0x168a4b9c55b16c2 0x2d862aa897592ea 0x15025b5c765089d 0x113a574c6af15d2))) (q (q (w 0x17ac3434b6d8772 0x2dc61e7850a96df 0x174a5b9c5f50c69 0x2440d84b7583e2) (w 0x24437281b096ef 0x2de604888048dcb 0x16ea089c0e90225 0x75417745bb83ae)) (q (w 0x84e0e8821285df 0x19e210cc1d10431 0x173433d46798b9a 0x16f60eb85bc8cf7) (w 0x942176c1d505d9 0x74c12a425183a6 0x94e0e9825284ab 0x26b210bc1d1042d)))))) (q (q (q (q (q (w 0x75417549ad8b92 0x19f62e6867c85d7 0x182212bc1d304ad 0x172430346098b92) (w 0x182e2e4860a8c0f 0x18a2307c5c90c1d 0x172c31546298b96 0x18362e4860c8c57)) (q (w 0x195a174c1d505d1 0x74c535465783aa 0x17c62e085f094d7 0x102a1e2c3930789) (w 0x17042f9440b872a 0x19c62e286708be7 0xb5a16cc1cd05b1 0x73416a42d7839a))) (q (q (w 0x7f60e481fc85ab 0x12d225cc3970971 0xe5c25b44b5872e 0x91e0e58246896f) (w 0x7fa100c1c90401 0xe4c1e141ff8392 0xf061c983c08787 0x26d22dcc1cf0b71)) (q (w 0x4cc51949b58b1a 0x254e2c9895296f7 0x2c32592c1351649 0x16344ce4b0d8b0e) (w 0x26a60e689a896fb 0x2bd21a6c8890699 0x74c5824af58af6 0x283e2be8a0e960b)))) (q (q (q (w 0x27ea52bc1cb14ad 0xe5420245898b12 0x27ee2cc8b06880b 0x2bf2583c587164d) (w 0x16643724afd872e 0x25ce2c689728dcb 0xa504ca111411 0x1af400146bb8d76)) (q (w 0x1ad635a80028d7b 0xa35bc6b70005 0x1bac0ed40038d72 0x1bae37681da8d73) (w 0x76a376c6ef03b5 0x1bcc0ed46ef8de2 0x1bc63a383a083b7 0xfaa1d0c74b0741))) (q (q (w 0x1fec35743eb8eae 0x1b763f486dc8d5f 0x1d421f5c7df07d5 0x1f8437b46f38fc2) (w 0x1bfe3f086fe8def 0x1ad23a3c7e30eb5 0x1f8c37546b58fc6 0x1bc63f186f08dd7)) (q (w 0x1bb235bc7d70d6d 0x1f5c3a446ed8fae 0x1bee3e286fa8e93 0xa3a5c7c50edd) (w 0x1f1437740038f8a 0xe863e283a08ddf 0x1dd236bc7950dad 0x1e543c847518f2a))))) (q (q (q (q (w 0x1aee3ca86ba8eaf 0x1b623a6c7950e99 0x1cd438d46d98e6a 0x1af639a86bc8e37) (w 0x420e8c1d10021 0x75c00841e183c2 0x71e0e3801083af 0x420e9c1d30021)) (q (w 0x77c00841d583aa 0x1cd6435801083bf 0x423adc87f0021 0x220c008476f910e) (w 0x1e4642280108eeb 0x423cac88b0021 0x240f740119006 0x3600681ee8013))) (q (q (w 0x16e2007c00f03dd 0x16f20f7c5bf0732 0x8b44d645b98b8e 0x1f162cb8b408b7b) (w 0x283a3ebc59315c5 0x1450c47df887e 0x1f8e2cb8b1a8fc3 0x146629185190e99)) (q (w 0x151428381a708a9 0x1fdc502877d1392 0x2db23f4cb0f0fea 0x200e44987fb8806) (w 0x16a23b1ca050ec5 0x1224401484588d2 0x183431e480388d2 0x21ae3ee827103c6)))) (q (q (q (w 0x2284401887f9582 0x225c44e87f71392 0x220e44f889515b6 0x211c443c16d06dd) (w 0x276440185a90af6 0x2b443fb8b0f1392 0x227c44a8adb1106 0xb1444b889d075e)) (q (w 0x18845b44883911e 0x1cac3f286ad1142 0x15ec423816d06de 0x2282445c89d0aaa) (w 0xb1444589ad9546 0x1a5419282e89117 0x143c59d80ef1116 0x225c44e83af1106))) (q (q (w 0x16ec34f888f0cc6 0x272440188a09107 0x225456d888b8fee 0x283e2d4889f112e) (w 0x2cea50cc59312dd 0x220c2778a0f135a 0x1aa2441c89d075e 0x2252507cb0f13fa)) (q (w 0x22741d784bd1116 0x13a444b85a9113e 0xebc44184bd15b6 0x752441c69d113a) (w 0x10b2445c00d0012 0x2b8e0dc882702ee 0x16bc58dc48f1141 0x221c423857d15c6)))))))) (q (q (q (q (q (q (q (w 0x259c58786c513b2 0x221e44b889515b6 0x103c231808516ad 0x45c077872908fa) (w 0x221c28787431676 0x198c34f82c5111e 0x221e44b88830b76 0x15f42a0816d108d)) (q (w 0x1e2c58d85a90aaa 0x223c2c984a512ce 0x225c44188870d3e 0x2c9e21e863a910f) (w 0x2d062f685ef12f5 0x164444a87650ff5 0x11a423e88931676 0x28643f24b578b52))) (q (q (w 0x2d5c44b85550d56 0x199444b8883113e 0x3c44c14883910e 0x19544414a19800e) (w 0x25bc39b4883910e 0x2d5e3c381b0910f 0x2cf25b4c6bb0e31 0x1a744414b6d881a)) (q (w 0x2dfe02f84189107 0x224a5c0c46508be 0x9c43ee4b8396e2 0x2daa5c2c6350c7a) (w 0x2b6a5b5c50b0762 0x1af25c3c4c1097a 0x2e260d98129024a 0x5b45c5c9690a85)))) (q (q (q (w 0x223c2aa857b108e 0x27742a14b8d8806 0x27762b1816d0d5a 0xecc2b1816d04c5) (w 0x1d9c571844f108e 0x22944b3896f0d8a 0x225442f88911136 0x2b8e3398b5084c7)) (q (w 0x2b8c13184bd16d5 0x98e2d485ad08d2 0x2dae1dd83b30e89 0x11a424d8b7908a1) (w 0x2e3413188a0971f 0xebc44188930806 0x225c34f888f113a 0xb1439642638d3a))) (q (q (w 0x2b545c285d90cc6 0x13bc1fd88a10912 0x15ec423816d09d2 0x2e4614f838e971b) (w 0x1d042448b938c76 0x150c310878d1142 0x211c0b68b8d13ba 0x27764d685550af6)) (q (w 0x2e364b7873716c5 0xebc44189dd04c5 0x225c34f888f113a 0x16445c142638d3a) (w 0x225c1318b8715b6 0x22741d788830d3a 0x220e2b18b0084c7 0xe423f3c5550fcd))))) (q (q (q (q (w 0x273c1c749dd910e 0x1d963b28450939f 0x1dda56dc1bb0b5d 0x2e1e25b8b838d7a) (w 0x3400780090e51 0x2e5e0b5842c972b 0x1f9c4ec861506e1 0x15f4423816d161e)) (q (w 0x211c0b685551716 0x1a7c44782630afa 0x16a458d826282db 0x17d4581416d82da) (w 0x1f9e162898484c7 0x18f4310829f139d 0x2c6e2fa89858c6a 0x225a5c5c26d0575))) (q (q (w 0x5b60b68b998d3a 0x1a745cdc593112d 0xef4229416d82da 0x12cc2024b9d811a) (w 0x200c3b1853e973f 0x224c2018591095a 0x2c8435548038912 0x14fc3c587ae9643)) (q (w 0x1ebe20183b90ba2 0x18ea5d0c8870719 0x2e8e14f86ad0c42 0x1f3431087eb0d4d) (w 0x16dc401864b1582 0x2294333889d095a 0x1fae44f816d1146 0x2e1431681e30c19)))) (q (q (q (w 0x225459d84891582 0x225c27485550fd6 0x228444e83af0ae2 0x27543f286aa8fd7) (w 0x224c201853f174b 0x199c44a84ad0912 0x2e9e0b688a30aaa 0x14fc32586110d4d)) (q (w 0x27543f88ba993fa 0x1f6e33387d90fb6 0x2bbc0b589d50a81 0x17ac3ed86870a46) (w 0x22542568ba7170a 0x155442f88911136 0x15c444b857b108e 0x5b445188a50cce))) (q (q (w 0x1f6e450889d075e 0x220a5d3c9c908a9 0x224c5d5cb0f140a 0x13a43f587db16e2) (w 0x15c444b857b108e 0x225c2c9889d075e 0x1f6e44e83af0ae2 0x17c00283db08c9)) (q (w 0x2cf45d6c4190fd7 0x16dc40187af1126 0x12b44508b51113e 0x15c444b8555112a) (w 0x1a442f5816d1146 0x22741d784ef0fb6 0x200e32386aa8f5f 0x2d4444f85b70fe5)))))) (q (q (q (q (q (w 0x1ebc28583b11142 0x17ac0b688a309d2 0xebc27787db0d22 0x15c444b8593113a) (w 0x14023d7c89d075e 0x4a422684050a46 0x1b1458881b1024a 0x28142a289670efe)) (q (w 0x27443554523961e 0x144a3edc6670ac6 0x5ac42347f3822e 0x2ebe01581d093a3) (w 0x1a2a4ccc2c51331 0x1b0633385630d82 0x1eda5d8c6650c95 0x47c58a4bb38e9a))) (q (q (w 0x5ac2914bb58a4e 0x217c44d81b9108e 0x2ede02f87288a47 0x2ed25dcc4bb1675) (w 0x1d9c5c74bb58122 0x47c5884b8f92ce 0x6ec5da88049777 0x149c1a586c1108e)) (q (w 0x148e2568523104e 0x211c0dd8b791411 0x45c4498b1102d6 0x2254285850f0762) (w 0x16b44d688930a46 0x1512291c5a908d2 0x2e3c3c58af513a2 0x16a4449840312ce)))) (q (q (q (w 0x1ebc4528523094a 0x228c44e83af09ae 0x148e3d789ad02da 0xaac2b7816916ed) (w 0x1bac35f87110f26 0x88c13083450c46 0xe3c1c686ab0d52 0x1abc39b87e50dd2)) (q (w 0x166c42f889b12de 0x26b444946c18cce 0x225c350888f0d82 0x22741d784d70a46) (w 0x5b445188a50f5e 0x1b06162864c8a47 0x148c3c9c9ad1421 0xcdc1c645238f5e))) (q (q (w 0x25b2504c69513a3 0x1d541e14b79823e 0x17d45a64bb58d7a 0x2efe252850e977b) (w 0xcdc5e0c6650d29 0x143a5e2c6ab1787 0x100c5c74bc7864e 0x1ebc2d488931142)) (q (w 0x143a5c7c7af135a 0x2c4444a81170976 0x211c41381691776 0x16a42508af5037a) (w 0xebc2d686a1111e 0x2e3c44b87af113a 0x2eee1dc85d0971f 0x227c59d85b7112a))))) (q (q (q (q (w 0x1a542f585f509d6 0x1eac1c683370d32 0x2e3c4b787f50e6e 0x148c44e83af1126) (w 0x1ebc4d6816d1146 0x15023c9c7af0f26 0x28623d7c16b0ac6 0xa7c3ed49ad81ee)) (q (w 0x28662f586348fb7 0x2e52575c40315d5 0x2a6c25b4b8f913a 0x14fc223859e9537) (w 0x1df4502879d0a02 0x111e3fa8b0f12ce 0x17c25cac01b0789 0x25f43438bc9844e))) (q (q (w 0x2f2e15b8b8e92fb 0x114422787531729 0x2e56296859d0de2 0x142a5e6c4691581) (w 0x2f3e29f83b1094a 0x144c28580f109a5 0x2f4e2fb85e097a3 0x26c35e4bd5879a)) (q (w 0x142c1d8817508aa 0x150c3b3885f1122 0x12944b3878b0806 0x11ac3a78aeb0966) (w 0x28ec296852912ea 0x2f5e45288911136 0x1a1c35385eb0f79 0x27f43fa895b0cce)))) (q (q (q (w 0x1e742cf8469161e 0x22844528bd712ce 0x2f6609c821297af 0x17825ebc55b17ad) (w 0x1dcc25b4bdb879a 0x11ac2a183a102e2 0x2bac5878975140a 0x14a4448889b0806)) (q (w 0x18d25eec52d0a3e 0x2f725efc3ef07da 0xe425eec8a517ae 0x13743534be1853e) (w 0x11bc2358a9b0c42 0x1e742a1859f01c6 0x2c3c4b38a0513fa 0x224444d840315d6))) (q (q (w 0x28643434be389ee 0x11bc2358a9b09ba 0x150c2cf80e308d2 0x259c4ad8a050f3a) (w 0x100c57587f5161e 0x224444d84f717c6 0x22845ee8bd7114a 0x141400b845497c7)) (q (w 0xee40f74be58776 0x12402784550c3e 0x28043d18be50d62 0x167c237846b0e9a) (w 0x2a4c3b3879d0a86 0x2c3c4b3877d140a 0x12bc25384030fea 0x226c5f18895088e))))))) (q (q (q (q (q (q (w 0x2f745eb885f1122 0x4e428944478ab6 0x5418b81fc97af 0x114c2ea868d043e) (w 0xe8423785ed07d6 0x1eac448889b0df6 0x199c354401592b6 0x15a400a87730972)) (q (w 0x1d9c58789fd0c42 0x141406f84db12ce 0xee43fa877d0a02 0x108c210844e83fb) (w 0x13404686bc843f 0x1264229844f100a 0x217c448863508d2 0x173c44e8bcc87d7))) (q (q (w 0x13400b86bc8df7 0x1bea5e6c453089e 0x140406f8bcd07d6 0x22541dc8a3b0a0a) (w 0x17b43a7889110be 0x12e433386870bd6 0x7f410f80150ee6 0x140428284db01be)) (q (w 0x259c3be895b0ece 0x224444d83b90fea 0x28ec44a8447114a 0x141406f84b8802b) (w 0x1a7445141fd8a02 0x256c4be43eb912e 0x1bee37887b50fea 0xfac2b486671632)))) (q (q (q (w 0x111c45288911136 0x259c3ce80151476 0x2f2434540158aca 0xc5416a43eb8d0e) (w 0x1bc43da83ea92fb 0x5600a88a09793 0x193432580e50969 0x1aa4130838e97bb)) (q (w 0x217c44d834503b6 0x1a1c2f785ed0e9a 0x224444d8ae50cce 0x1fd44ad86af0e82) (w 0x15942b48b0f13fa 0x2f9621a80ce97c7 0x226c2378be30df5 0x199c2b285691122))) (q (q (w 0x229434e88a30b4a 0x259c3ce8447112e 0x2f8e26487288df7 0x16dc5ca86110d51) (w 0x14a427b88911136 0x1d9c5ee86670ad2 0x2c3c4b387cd13fa 0x199c50087710fea)) (q (w 0x13dc448889b0ad2 0x6ba5cac5290a5a 0x2e5437d4be7822e 0x562238015114a) (w 0x186237dc3b10a25 0x228a5cac4290842 0x111c44b869d002a 0x2fa63338b20802b))))) (q (q (q (q (w 0x225c00a869d1146 0x2e0a00ac8a5088e 0x192c3268bdd01ca 0x175c022868103f6) (w 0xec4394888d0ba2 0x143c28587430272 0x147c42f889116ce 0x111e29888270a52)) (q (w 0x178a5b3c11302b9 0x17425f5c5e907de 0xa7c06a4a199432 0x2fbe1ea851297db) (w 0xe425f8c9cd035d 0x4cc3944bf38e6e 0xb342d44bf5826e 0x2fe6094850697ef))) (q (q (w 0x5444c848f0b51 0x2ff62aa86aa97f7 0x2fec29184950b51 0x148e45080151132) (w 0x199c58789fd17fa 0x1a745fdc8a51146 0x3006310863e97ff 0x1402601c1290809)) (q (w 0x1a0c3554c058772 0x2bbe2b18aee980f 0x16a424a848f0f25 0xfb45e84c099142) (w 0xf345e84c0b874a 0x17ac6004c0d874a 0x5b44e588a09803 0x303e00a889917f6)))) (q (q (q (w 0x30461d185f71709 0x209a609c117177d 0x2ffc2c281b9171a 0x5b41d283a3114a) (w 0x22642918c0f17f6 0xb941964015802a 0x2fee35f87d48a47 0x15e62bc8577075d)) (q (w 0xcdc5ffc6650d25 0x1d044fe838d0d56 0x11a42d187a10f32 0x84a3ccc5f51636) (w 0x2c6e2f185e10066 0xcd419982fb05dd 0x30565f0863e981f 0x127a60bc3370721))) (q (q (w 0x18dc31a822f1796 0x306619b8692893f 0x306e25881250a0d 0x178260ec5ff075d) (w 0x17ec5ed4c1f8bf6 0x308609e8bee97b7 0x1a4c19783010cf5 0x4ac413888d06ae)) (q (w 0x2b2a446c117023e 0x17d45a88c2389de 0xe942ff8aca984b 0x2c6c25d8bc6984f) (w 0x2b2c5a686990bc6 0x2f1e2fa8c27168e 0x22825f1cbe30a15 0x54222889d178e)))))) (q (q (q (q (q (w 0x18843544bc78b72 0xea433b8665093e 0x309c56586910d32 0x113457b4c29913a) (w 0x1f342db896d1622 0x45c5878a930fea 0x22542858513094a 0x17ac2e883b10772)) (q (w 0x1114350888f1852 0x25bc3f285b7002a 0x2f1c44f87f50f56 0x2bde44b88a11146) (w 0x2b2a5e3c7b70441 0x2bda614c3a507e6 0x1bfc1234c2b9812 0x309c45046ff8d72))) (q (q (w 0x225c61585730f26 0x2bde44e801515ee 0x192a615c139037d 0x16dc616c7f50f9a) (w 0x30c61718334985f 0x19ea619c3510d29 0xd5434c4c358616 0x30e601c815e986f)) (q (w 0x30ee1d283a90f25 0x16a261ec177111d 0x19ea61fc42f0862 0x1512620c60b03ca) (w 0x188c3a24c4387f6 0x18641de83b5009e 0x227c2db85d10c3e 0x2a4c58688a10bea)))) (q (q (q (w 0x12ac259878b0f56 0x2bac4b387f5161e 0x5442f88911136 0x2bdc2ad84031146) (w 0x127c4504c458bd6 0x199433b86a70c42 0x1a4434c83a50752 0x22744b787e51596)) (q (w 0x2bdc2ad8015088a 0x228224fc899188a 0x22745658c458bea 0x311e24f8c3b002a) (w 0xec41dc8bd11129 0xb3430c86211432 0x2c3c45087ab1526 0x311c44f85b70fea))) (q (q (w 0x100c4518535113a 0x127e24f8c3b15ee 0x2c3a57bc4ab173d 0x12b46024b9f94b2) (w 0x11a431d47f98ff2 0x30ce33a8c32980b 0x2e3a5a3cb471635 0xd5c34a4b8f8c4e)) (q (w 0x209c29085a4988f 0x11a43de4c4986ae 0x1e5c3f2859f0d4e 0x19944b787bd8ab6) (w 0x5445085f516a2 0x311400a4c4b9132 0x11bc1f0844e989b 0x2c3426c80e31536))))) (q (q (q (q (w 0x1a9c2018aeb0c46 0x1d9c3c586910cca 0x226c4b789670fca 0x5424f86411122) (w 0x313462588990ab6 0x2bac2528b3a9897 0x5422288a10bfe 0x312c44a88990ab6)) (q (w 0x13641f08a9a9897 0x2f2a627c59f089e 0x11cc31f8805045e 0x2c340718c4f08d2) (w 0x22842018aeb0c46 0x199433a86a70c42 0x1e2c62586910d32 0x259c3cb87e50ece))) (q (q (w 0x1904448889b12de 0x22642ad8015093e 0x12400c8744900b 0x129c257846f08d6) (w 0x2bac3fd8b0d08aa 0x1e2c3b3855b0806 0xee42ea83b912ce 0x31343fa889f0f56)) (q (w 0x217c448889b0bd6 0x1a4400a47fb9132 0x18d427c8b2c9797 0x1f9435386210f7a) (w 0x100c57588a10ab6 0x259c3b38bcb0cca 0x1fec44c855b12de 0x127e24f8b99100a)))) (q (q (q (w 0x2e823dec0770199 0x201634a87fb866e 0x19945904015802a 0x17fc5c24015802a) (w 0x542aa8c08965b 0xf3c2f04015893e 0x2e660bb8b0c893f 0x227c5e5c5b70ba1)) (q (w 0x117c4f18c098762 0x2dc4604850a9897 0xfec5768c09894a 0x2144ce4c4d9896) (w 0x31344494c4f88c6 0x1fd43d585eb002a 0x19dc34a4c4d9146 0xaac375871098a3))) (q (q (w 0xf444c485128e23 0x188431a88a09313 0x19944b787e50d4e 0x14fa626cc4d0d22) (w 0x302662583fb1812 0x22644b78b291899 0x18042fa82149653 0x118c0428b88989b)) (q (w 0x54449885f1122 0x1a646248b4698a7 0xefc2e84c49988a 0x38434886b10bd6) (w 0x16dc32586510cca 0x3154624889e98ab 0x28043a78c5308d2 0x224444d85b90802))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c28b851d10be 0x1f343d586c512de 0x1441fd8ae70fea 0x259c3c5853f0a82) (w 0x672200c8a3095a 0x100444a4c5380ee 0x312a200c8991652 0x1e5c3d5840d13e2)) (q (w 0x25bc3fa83af0bd6 0x12ec2dc8bdb093e 0x228c44e889516e2 0x2d1a594c0151126) (w 0x209c622869906ae 0x2ca42dc8ae70a42 0x100620088971132 0x2b2c1d48b851141))) (q (q (w 0xec45f14b29913a 0x16dc62585d10826 0x18845c94b479312 0xfec45086191727) (w 0x17ac2e883b108be 0x16dc00a88931652 0x1fd43d5896f0e6e 0x227c4518b0f1526)) (q (w 0x10044b7879713e2 0x2edc23244019132 0x2ca61e789e31312 0x140c280801f0785) (w 0x2ca40788512976f 0x2f42594cb71079e 0x118a5edc3a5078e 0x2fd44134be380ba)))) (q (q (q (w 0x1ca25fac5310a26 0x2ca44494c459312 0x199c3434c57802a 0x167c3cd895b18b3) (w 0x17ac45188a51132 0x127c62b840108d2 0x1e6e00a88930b72 0x144c413800517b1)) (q (w 0x1e6c5ecc53117ea 0xf3c24f85e9045a 0x16e420088a51132 0x2b9a3cdc0151126) (w 0x22643cd8bf59476 0x129428a479b8802 0x14f45f3850e98af 0x18843258619094a))) (q (q (w 0x22846048ac10d02 0x227444b8ae717b6 0x1b142db80151126 0x1f343d589670f16) (w 0x227c5878a930fea 0x2d1a29ec8a3114a 0x111c252864b0d02 0x224c29e853515ce)) (q (w 0x1f343d585b7002a 0x228c452889f0fea 0x2fd44b7879713e2 0x14f63788752888f) (w 0x100444c879b088d 0x111e57388988803 0x1e6e2f781f50ba5 0x26a24f8c12b0365))))) (q (q (q (q (w 0xfec2314b4785e6 0x1d343e986709813 0x316e04284628fa7 0x117a5fdcbfb0ce1) (w 0x4ec2874c5d87de 0x10cc31a4c5f8996 0x313e2078c4e98c3 0x127a538c47f14e1)) (q (w 0x17d45a88b710cb2 0x1a54192866298c7 0x319625e86730a1e 0x311623f8c4f1889) (w 0x2cb61d784851659 0x2e3a55cc4851571 0x18f45c28675045e 0x17d45a886990c6a))) (q (q (w 0x1fac34e8418971f 0x313e59683a5167a 0x1ab4072861506e5 0x168c26c83e51536) (w 0x27f43cb85410a86 0x1b8436f89d9140a 0x225c0428177133a 0x103c20e869d08c6)) (q (w 0x3194394888f165a 0x226c44e8c5f0d3e 0x16ec27b86411122 0x224c4c488a518c6) (w 0x18444a24373802a 0x225c6228b990996 0x17ac34f869d111e 0x1f9435686210c6a)))) (q (q (q (w 0x259c3c586c512de 0x318c44f87f50f56 0x1ca600a8893114a 0x198c34f80ef05d1) (w 0x19cc174c50f0d2a 0xdcc3948b2d097a 0x229463185bb113a 0xba21b9c0151126)) (q (w 0x2cb425e867318ca 0x318c2dd837308fe 0x229400a8893113a 0x150c34f8c3c86e7) (w 0x2db459e889707f6 0x259c3c58c4f0746 0x22941b9889d171e 0x25d21b9c0151126))) (q (q (w 0x2264223837308d2 0x18f21b9c8a10802 0x2dfc2324447845e 0x29c2394c3cf13c6) (w 0x22745b88b29097a 0x11a43998ac0928b 0x2ca633f889d0b46 0xe8c5bfc3c71701)) (q (w 0x1f942d18b2908d2 0x251434e896f0f2e 0x21aa4a2c0151126 0x19fc5fa486b8866) (w 0x2e3e6308b849653 0x2cf4435c86b1581 0x2e041f78b849733 0x2fd624283a30d3a)))))) (q (q (q (q (q (w 0x100444c89451651 0x2b221b9c3731142 0x25c434644018862 0x25c638b82d4928b) (w 0x5cc30e804d0361 0x17d424f4b29848a 0x17442f58b84987b 0x119423183b1081a)) (q (w 0x313e22e8552988b 0xda430d4c618a2a 0x129432586510d4a 0x6c408b816318c2) (w 0x16dc622808512da 0x16942348c3d113e 0x29643d586e90f2e 0x1fd4357896f1526))) (q (q (w 0x1a844478555161e 0x156c44b85b91142 0x224c451889906e6 0x102c30c4369802a) (w 0x18843ac85b71652 0x11a431a8a011792 0x1a1c2d285eb07ce 0x2a4c4ad86e90f2e)) (q (w 0x2c3c3fa86af12de 0xda4594c8a50cce 0x15a42b288911136 0x225c45086a1111e) (w 0x228c44c83730ab6 0xb042a94369802a 0x311423f8b2d0976 0x25b4588808502c6)))) (q (q (q (w 0x312a160c7f50f56 0xf4456589b10bd6 0x143c28984bb0a9e 0x1eac2db82c1022e) (w 0x227461e87f5113e 0x5444988a30b72 0x17a42fc8bd88583 0x2f725e4c3cf093e)) (q (w 0x2f2444f85b7173e 0x199c2968a010ee2 0x22541b482c1114a 0x15942aa88911136) (w 0x228400a88930ad2 0xdcc2ad88970b72 0x1412160c8a31132 0x17841d483b1111a))) (q (q (w 0xda62dc85f5170a 0xf7c446c3e70ba1 0x4940b986bd0e9e 0x2144b681b10252) (w 0xda444f85b7188a 0x1ba43cb85a508d2 0x1abc4b7877d0f56 0x217c448889b0fea)) (q (w 0x2ca445180151126 0x15a42b288911136 0x2284350888f002a 0x22641b9855b112e) (w 0x31521b4c8a30582 0x13e427e8b1102e6 0x312444f85b70442 0x25bc52c87ab0f2e))))) (q (q (q (q (w 0x224444d8b0f0fea 0x13dc51d851f10be 0x28043a687b70a3a 0xb041b4859d0a3a) (w 0x226c350888f0b72 0x225c2b485651122 0x228c44c83730ab6 0xda61678a828583)) (q (w 0xb0242fc2450c3d 0xdcc2ad88970d3a 0x8445a742c19132 0x8441e985e686e7) (w 0x144c0788b709133 0x3b4585489b879e 0x1dfc3e74a3b81ea 0x2ca61e48c1e8f9f))) (q (q (w 0x1a4a5cfc2290425 0x117a5e4c5fd06aa 0x12b42814bd98866 0x31262568500983f) (w 0x16c25bccb791129 0x224c62acc3b031a 0xb040dd889d002a 0xf1c265850a98c3)) (q (w 0x47c2568b1498c7 0x31960c685a8962b 0x5444982c11876 0x31541604c67913a) (w 0x315644e80151126 0x1dee29f877b0a0d 0x1dec256869f1145 0x225408f87d7111e)))) (q (q (q (w 0x11941fd83b1078e 0x224c61d818d08c6 0xb043c9889d002a 0x2624505488f904e) (w 0x223c0428b79078e 0x225c62a81b9104e 0x15542be85750f26 0xb0461d818d18ce)) (q (w 0x318444e80151126 0x17ac3d68c4a904f 0x10c45a188a10c6a 0x6342d488270b0a) (w 0x54449889d1876 0x275c1b847ad8582 0x18ec3ed88a4911f 0x1eb459e88a1184a))) (q (q (w 0x16141d18b430862 0x30ec0c688970b52 0x227400a88930582 0x1eb63208827108e) (w 0x25b2423c54d08bd 0x14340428897822e 0x6341e3846508be 0x227400a88931876)) (q (w 0x143616085730f26 0x1a1a4c2c5ff1309 0x256c2e8864b09f2 0x16dc3fa87ab0f9a) (w 0x3044581889f0bd6 0x22544c288a50cce 0x15cc3c988a10a1a 0x6343d685a90aaa))))))) (q (q (q (q (q (q (w 0x5444982c11876 0x16142d4450d913a 0x544498c3b031a 0x5b41d18827113a) (w 0x1a74160850d1146 0x142a00ac50d1146 0x1c6c3a7416d878e 0x4744f742c185aa)) (q (w 0x1e4e5ab88828a1b 0x154a3d6c43500fd 0x3c40e8482789da 0xf442894893805e) (w 0x227e2ad81e6913b 0x97c21384e305ed 0x97e0ca81930446 0x22f20f3c56d03cd))) (q (q (w 0x271c1c742f78696 0x120420c44278ab6 0x8ec14c448188ce 0x22862988ae689c7) (w 0x118a4c2c2610d59 0x5cc35e49c78156 0xd141c649d782de 0xe3417c86aa96af)) (q (w 0xa8415186b896f3 0x31564db838e9897 0x31860b881750d75 0x319e2be857b075d) (w 0xd0c1c64c698b52 0xa8415181da98d7 0x3c006886498db 0xa3c5cf4c6f916a)))) (q (q (q (w 0x246374b9f8056 0x31c6052829a98df 0x16e2639c2af0531 0x2ac2334c758d3a) (w 0x2a3c10b829c98ef 0x31ee07289a898f3 0x29ae14d8a6b0539 0x31ba63ec2050bc5)) (q (w 0x5ec0d04c6f916a 0x8b410b4c7f8206 0x320e10282949903 0x67c0d0827300fd) (w 0x5ac2c981b0990b 0x32261e483ae990f 0x1cc43628c5b0359 0x2a0262dca7b06de))) (q (q (w 0x25fc50c4c8b958a 0x290c545872f0c42 0x28664cf869d1446 0x2a2e1e880a708c9) (w 0x21ea646c1f1050d 0x323e501813b027a 0x2b42611cc230d21 0x117a620cacb1882)) (q (w 0x1f2c3254c91890a 0x32363868c8c9927 0x1d7264ac30105d9 0x224c289475d8dda) (w 0x16e42f44c978a16 0x326e34e899e9933 0x327653d8b711405 0x298a64fc50b1405))))) (q (q (q (q (w 0xabc51a4ca1811e 0x143c5014ca383c6 0x199c1a0871e994b 0x1a444bf8a9e8683) (w 0x1c7c18e86650e46 0x17443e5864c8e3f 0x1a6434a85eb0cca 0xd0448f871f066e)) (q (w 0x45c6478a81059e 0x29fc35088c7194a 0xec44cf887b16f6 0x29ec5018c9f07a2) (w 0x326c511858d123a 0xa621a0cc9d1442 0x2d6410a871f8c66 0x184558832d045a))) (q (q (w 0x2a045fe855300b6 0xf4432682c5059e 0xf1c1a08413123a 0x28944cf8a0314f6) (w 0x1ea44fe8a590b1a 0x326c51185eb0ba2 0x32745108c9f0762 0x2a22391c6991782)) (q (w 0x1f2e11d82410532 0x5a42a9857710a5 0x1b1c1b8457782c6 0x18cc3e54a7f8f62) (w 0x90454480ab08c6 0x17ac2e88ad114fe 0x267c2098a21144a 0x32823e5c66514f6)))) (q (q (q (w 0xabc5448a7f8482 0x188431b822f001a 0x12344098a490d52 0x19dc2a98ab11236) (w 0x326c3488c230cca 0x29ec2098723066e 0xd04512899f0b1a 0xc140a7810e953f)) (q (w 0x2ff42a984f50302 0x1f2c2e887a913fa 0x15dc54f85eb0d1e 0x326c51183b10e46) (w 0x104c0058c9d1442 0x29ec64f83c70682 0x280c287858d133e 0xb2c2f78a86821f))) (q (q (w 0xdbc2e88bdd047e 0x1b1c3d387f106e2 0x165c5fe87ed0fca 0x21e448a899f0a6a) (w 0x53e33384d70b1a 0x175c54481f10539 0x1f9436387a71486 0x23c38345ef8fda)) (q (w 0x1d64544840b0482 0x18dc500829d053e 0x175c2f585ed03e2 0x14d453d84450ba2) (w 0x163448a88db133e 0x1c1e5c882988d1f 0x1d043638a431512 0x10a4310868f0f62)))))) (q (q (q (q (q (w 0x204c2f786ab0d52 0x184558891b091a 0x199c0a7855300b6 0x231c2bb810f123e) (w 0xd0402284130d42 0x3274510899f1446 0x247453d8c9f0762 0x43e26b858d1936)) (q (w 0x154c0c0817d10f5 0xebc20683d10af2 0x280c64f83c7021e 0x53e4cf8a7b144a) (w 0x316a1a0c58d1235 0x45c6478a81059e 0x286454480ab0a1e 0x5a41a0847f08c6))) (q (q (w 0x1a84463814f10a6 0x247408783af081a 0x327c1d883c71936 0x267c53d8a03144a) (w 0x43e64e8a210b1a 0x163453d847f1235 0x280c08784bb075e 0x322a0a7ca25133e)) (q (w 0xa24539865103e2 0x1f0c3df870d0f9a 0x188446382410c36 0x2a242218a230d42) (w 0x288404280ab00aa 0x278c231887b0a12 0xebc0a7898908be 0x13242528a7b144a)))) (q (q (q (w 0x43c263891d0976 0x53e2c68a03133e 0x29ec0a78ab91235 0x43a0a7ca030b1a) (w 0x15244cf814f0a9e 0xe42087c99f021e 0x3bc0ea414f93d6 0x85c0f182548683)) (q (w 0x31e40308a6b18f2 0x17be31286a88aef 0xcca347c4170aa5 0x74414e4723841a) (w 0x19463c475983a6 0x1efe2328463079e 0x84a3e1c33d029d 0x1f2e2f085e9045a))) (q (q (w 0xa9448d848d1025 0x267e1e785e890f7 0xcba4f5c3cf0f95 0x8540f2822b05de) (w 0x7cc52a4a03981e 0x16dc32541f383f2 0x28861e38c409433 0x14f61c9853d0781)) (q (w 0x193a251c4370945 0x127c491464f94b2 0x144a511c5c70b92 0x1c141414a25879e) (w 0x29ce20784628e0b 0x29ee1cc85bf14a9 0x144a540c3fb0c3d 0xac6074a8787de))))) (q (q (q (q (w 0xb42f44a899406 0x199c3444a9f8056 0x316e1208a6297fb 0x3022645c2a5071d) (w 0xf2c54b4c8f88d2 0x2e141f78464952f 0x17d42f14c9b890a 0x16c42bd818c993b)) (q (w 0x1dac23c4c9f8b5a 0x7c456244798de2 0x2b1621884188ed7 0x32650c3ef07b5) (w 0x13bc2d44ca584f2 0x13bc34a4ca78d2a 0x32ae2db864c9953 0x2032656c5ff0c69))) (q (q (w 0x52657c09d011e 0xee42294cb19422 0x32d638582889967 0x213265bc09d12d9) (w 0x216265cc8c102d2 0x214a65dc8cf02d2 0x2a643574cbd82d2 0x91c35d87029533)) (q (w 0x34004876e8e07 0x244344cbf9256 0xa52660c8cb001a 0x3400481d303a2) (w 0xa5402d8bae9987 0x3c6604baf8532 0xe0434f82ec9983 0x330e0078cc2998b)))) (q (q (q (w 0x152e2a584e909a5 0x18dc31e84390fb9 0x33261e98034998f 0xa52665cbeb07ad) (w 0x133a666c22f0456 0x144c2674ccf89d2 0x334e23988f099a3 0x208266ac20b0539)) (q (w 0x20ca66bc85d0a62 0x183266cc9130a62 0xb3431e4cdb950e 0x1afc3d281ee99bb) (w 0x337e201844e8f4b 0x143a670c40308a1 0x2e9c3c44ce38996 0xcd23c4c53f0762))) (q (q (w 0x17743484ba78416 0x156c2b6885099cb 0x33a633388f299cf 0x1612675c6671221) (w 0x3312676c5ad15b2 0x22da677c38101de 0x10fc03f4cf18b6e 0xe8c1d2858499e7)) (q (w 0x28f66738a3c99eb 0x4fa67bccf50b59 0xa6a67cc50f0e86 0x178a67dca9f041e) (w 0xeba67ec69f0b72 0xa6a248c491092e 0x1a6267fc029005e 0x1a5433d83a516b2)))))))) (q (q (q (q (q (q (q (w 0x340e145832c9a03 0x333414d805d04a9 0x3336117822b03c6 0x25f2682c03b02b1) (w 0x30424bec2f301ba 0x18da683c3a5059a 0x100c3b24d098bea 0x21414c47658b22)) (q (w 0x34363e686509a17 0x343e2cd810f15cd 0x9045878a930c35 0x344e20185429a23) (w 0xd0268ac499075d 0xcb419980ab015a 0x324c2e84d178536 0x2f4400383d89927))) (q (q (w 0x43c44f4d1989a6 0x76416b489f8b36 0x1aec37e87190402 0xdb41b8801901c2) (w 0x25843958283050a 0x766120838b0e6e 0x1cac142804906e1 0xe2c0ec873712c2)) (q (w 0x90430d41d98482 0x346e2fe85e28507 0x347624580a908c5 0x2cf41ed84311701) (w 0x16dc4c087f69a3f 0x1dee256877a9303 0x348646985271055 0x28d2691c3f30c1d)))) (q (q (q (w 0x20d2692c1eb04ea 0x247a693c51f0a4e 0x349e69388410a42 0x34a647c85311061) (w 0xc0432d80f705dd 0xfcc38f860a8cb7 0x349c69489048e3f 0x34ae180832c9a53)) (q (w 0x34b628583ef1675 0x34be41f85211239 0xbba698c05d0529 0x34ce199832d01de) (w 0xa6a3dfc0ab0f7d 0x126c6574d319a62 0xdd41964d358912 0x1f3c3284d379a66))) (q (q (w 0xa6a3e7c4ad183e 0x119269cc233045a 0x326a69dcca10e3e 0x10644a04c9b8746) (w 0x18046634d3d8746 0x17342e486909a7f 0x20602c80808b9b 0x22aa6a0c10702c1)) (q (w 0x25435e4d43813a 0xd646a04d458e9e 0x30d62778c349a83 0x1eb22a5c0f50a95) (w 0x172c31647ad80b2 0x2d662e48b588c5b 0x31fa5aec59316b9 0x3c4454c7f8706))))) (q (q (q (q (w 0x12162428cac9117 0x2e9a60fc58f183d 0x16445804ba7827a 0x1ebe2c987ae9603) (w 0x220a5bbc59916ed 0x164c4ce48838b22 0x309e1d38c26933b 0x27c260dc5971835)) (q (w 0x16344b349f18b2e 0x29ee0e78a7a995b 0x1f4a54dc3971535 0x16443fc47d38b8a) (w 0x1efe00287be8ff3 0x34fa381c1cb0e05 0xe8c5b64d3f83c6 0x109e2c3842696db))) (q (q (w 0x7ca58ac5931629 0x17045a041f38392 0x2e262cb8b889683 0x5123f4c5990fd1) (w 0x31220a1c143000e 0x7ac65141458b1e 0x2bae2c88aea9893 0x34ea3bdc58f0ef5)) (q (w 0x1b3404f4ca3951e 0x232c6604d3b8d6e 0x351e1058c0e9983 0x32026a4c5b70ba5) (w 0x21326a5c0330bba 0x9526a6c7ff08e6 0x353e14a8d3104d6 0x1f726a8cca108bd)))) (q (q (q (w 0xee42ea4d538746 0x355e2f58cc69aab 0x35662e485cb0c6d 0x144a6adc45b0bd1) (w 0x80c51a4d5d87b2 0x354c3064d5f841a 0x358669e83da9aa7 0x183a6b1c061175d)) (q (w 0x16a26b2c5e317d6 0xe941d484e90942 0x359e18586928943 0x1d626b4c0ad14c9) (w 0x3c3ca4d6b801e 0x35b64978009001a 0x23e2665cccb0bd1 0x35be48e8907183e))) (q (q (w 0x187a6b8c6671205 0x3b40c44d738806 0x34c401480b09aeb 0x2e943d74d778536) (w 0x35e61fb8042974b 0x35ee22f854d1545 0x2c07682530701 0x35fe09c832e9afb)) (q (w 0x75a6c0c4ad0c95 0x171c004800d001e 0x360e16d888a8b8f 0x19ea6c2c00f03a1) (w 0x199c49b4d8789d6 0x362e33388bc9b13 0x31026c6c11f183d 0x16dc5dd4d8f89de)))))) (q (q (q (q (q (w 0x182c1f98c5c9777 0x59c0b286bc98bb 0x364608d86bc82cb 0xe026c9c2b50531) (w 0xcca6cac38305b6 0xbc1974d978062 0xcba6ccc2e50a46 0x366e01782071b06)) (q (w 0xe026cec14906c9 0xa41994d9f81da 0xfcc34c4da18056 0xb9416d867a9b47) (w 0x369e0bf8d949b4b 0xb8c1c080ed065d 0x354e6a98cc69b53 0xcb26d5c13b065d))) (q (q (w 0xb3c18e4dad841a 0xd441aa85c69b5f 0x19ec27587429b63 0x142c2a3845e9b67) (w 0x3400788248a8f 0x36d641c80091072 0x74a4c8c0911321 0x21ba6dbc00f0012)) (q (w 0x23b4007800d0012 0x23bc0fb88aa9b73 0x1c2638482869b77 0x21426dec2dd0659) (w 0x6c44ce8dbf82d2 0x2c6e2fa8b1a9b83 0x24325d9cbb30be5 0x100c4834dc38b6e)))) (q (q (q (w 0x5dc6df4dc591d2 0x371e20187d69b7f 0x20c2564cac90e85 0x229a6e4c12b023a) (w 0x22844154dcb8482 0x277a6e6c10f118e 0x373e006800f0012 0x1401582550531)) (q (w 0x374e0b5884a9ba3 0x3756415811f1185 0x3724414811f1159 0x338667088aa9baf) (w 0x373a6ecc00d0021 0x243ad4917922e 0x373e491800d001e 0x18f265fc00f197d))) (q (q (w 0xfbc49e4ddb891a 0xee404e84549bbb 0x3786095831e9bbf 0x76a6f1c33d0719) (w 0xbe62e2821d05f2 0x4de099813703a5 0x141ac8351027d 0x2744744de58016)) (q (w 0x67403c857e9bcf 0x1dfc6b74de98342 0x19c438d87d49adf 0x329216bc2f505ae) (w 0x2772338c05d00aa 0x158c5d247d5867e 0x2b1e0f48ac693bb 0x6c25d2c88f0a85))))) (q (q (q (q (w 0x273a652c177011e 0x155414f8bdf0c42 0xebc1f7863d17ee 0x37ae47e82cd15aa) (w 0x23944ce80851281 0x1cc41fd84030d8a 0x25ba6f6c371174a 0x15943a64def821e)) (q (w 0x37ce6d089c09be3 0x37d62b485650e9d 0x37c258cc52d1631 0x4d41994df18ad2) (w 0x37e63208d329bef 0x1aa4333866f0f49 0x1e961078b4e8cdf 0x35925a7c3e70d0d))) (q (q (w 0x27026fdc5e31a72 0x136c54e4dfd82f6 0x21423245378a6e 0x37fe0538a40953b) (w 0x2a02604c0851811 0x2845154a818476 0x380e3e0861a9c03 0xa6a702c0ab0531)) (q (w 0x38260568e078416 0x25bc3f28c0715cd 0x2c6435f8df5180f 0x25bc3cb8b57071a) (w 0x25bc60389c29c17 0x25bc39b8e0a980f 0x383620988929c17 0x383e051841308c5)))) (q (q (q (w 0x1ac2708c4d9096d 0xa7c3f74e1382e6 0x385e2fa86929c2b 0x346a70cc58d1741) (w 0x24444b4d1b840a 0x2e4e5c986ac912f 0x386e684826b198d 0x203c70ec49b0c75)) (q (w 0xacc15788729c3f 0x2cf41d28dea9c43 0x6a41b74deb8912 0x1c74395896f1b5e) (w 0x16c20d4c903059e 0x15ec2484e238916 0x270a712c5b10b5a 0x1dcc25a41a98352))) (q (q (w 0x193432886ef0cd6 0x296411f816f02ee 0x389e5878a990e5a 0x2a8c5b685711659) (w 0x38a648088fd0912 0x389c08789e71426 0x6a44fa833b0672 0x21c447d88ff0b6e)) (q (w 0x389e4568903059e 0x292c715c5551545 0x6a44564e2d9ae2 0x38be50386988353) (w 0x2e8439683151621 0x1a7447b8a1302ee 0x173c7174e31915a 0x6a419b89f51c4e))))))) (q (q (q (q (q (q (w 0x25d20d4c8c31c62 0x7c41904e2788e6 0x1ab430a85429c63 0xdc404284e29c67) (w 0x21414d44e38362 0x38de23e8b6c9c6b 0x138a71ccdf103b5 0xa4a71dc6e90d8e)) (q (w 0x49c358429383e2 0xa5e11d82969c7b 0x16340bb855b17e1 0x1b7c39584e29c7f) (w 0x390e19b8e189c83 0x39161fb83f50c79 0x3202723ce3b0d5d 0x43c3f74e498056))) (q (q (w 0x1a6a726c29f1c97 0x3372727c35b0c02 0x37bc39b4cdd8bfe 0x3946167872c9bdf) (w 0x128e4a084a308c5 0x16c2729c69d1425 0x395e24d8e55837a 0x2822533c62114cd)) (q (w 0xf8c2f94a098e82 0x376a72cc5d30bae 0x384a72dc901140e 0x397635c8e1382de) (w 0x1cac3f28e2b14e9 0x2b0c4804e2b86da 0x48c71e4ac38c42 0x167e296859e9c7b)))) (q (q (q (w 0x1aea72fc2411531 0x2b6a730c099012a 0x122431e4adb8936 0x399670c88f89cc7) (w 0x156c733c69d11ed 0x23e4482810f180e 0x39ae6f88c6c9cd3 0x37d42968b4f12ed)) (q (w 0x1f9435482610d7e 0x2fa44b787ef0fb2 0x43c43888fb11ae 0x35c4481890511f2) (w 0x39941a483451cd2 0x38cc1b84e65920a 0x1ce439589d513fa 0x37b45a94e698e6e))) (q (q (w 0x8347198b5d0b46 0x345c3c687a10fda 0xe3c19b829f1c76 0x156c0bb8e69071a) (w 0x230c087869d11ee 0x39a25a9c1a911f2 0x2d726f6c1770ab6 0x38ec3c68e698806)) (q (w 0xa7c736c8c302ee 0x43c2ad8ded071e 0x2d4c47288f91186 0x2e741554b539cce) (w 0x76c37686bb0e26 0x1bb63568b790c4a 0x14ce37887830a65 0xfec3f289d516b9))))) (q (q (q (q (w 0x17fc3108b3d0d5a 0x203c2468ddb0c76 0x1e641c78c8b053e 0x23e4087855b1bda) (w 0x225473288c31cce 0xb5a389c90116a6 0x150435584dd01ca 0x276450289fd06de)) (q (w 0x156c0bb899d0dc2 0x18f43138c1c85af 0x124c68a47838c76 0x18fa68ac783183b) (w 0x399a533c69314ce 0x1c4c472809d05ae 0x43c1888b53112a 0x399433f88c311f2))) (q (q (w 0xdb216bc6410352 0x1f4c17a87138482 0x1ab4355842509c2 0x1ce41f2872b13fa) (w 0xe3c213889f0e6e 0xadc43944278ab6 0x3845a344e18572 0x20125a3c37106da)) (q (w 0x37c43db480596b6 0x26042e98e5907c6 0x36f46f94b538b6e 0x7c414d8d331a62) (w 0x1f943d5880516a6 0x88c717896f0fea 0x37bc1c6838f066e 0x43c47d88d71c9a)))) (q (q (q (w 0x240c732867f11f2 0xb5e0d4889505ae 0xd023fdc10f0ff5 0x1c8c1968d3119fe) (w 0xb1459f4805841a 0x34fc71785cf1cbe 0x24043fd8e4b053e 0x9ec0d48e65021e)) (q (w 0x340216bc2d71186 0xdba3fdc6950602 0x1b7c39589531332 0x2d4e0bb838f0e6e) (w 0xa526f6c5b70ca1 0x27026f7cd3104aa 0x8dc5a44df38262 0x392e0f885d49693))) (q (q (w 0x2d1a726cb470719 0x76439b83490e56 0x187a0ecc241071e 0x39962db8b0f1526) (w 0x1afc733c7b91cb1 0x23dc0bb84e29cdf 0x2d7a271c8c30d3a 0x136c47281db1682)) (q (w 0x2e543258ac30c4a 0x35c45f485b70d52 0xe341a484e31206 0x2a4c52c87ab16ae) (w 0x1cdc3f286c513b2 0x259c58787f5053e 0x235c47f87ef12de 0x241416b887111f6)))))) (q (q (q (q (q (w 0xa7c19b880489c7 0x221c5afc38f071a 0x2e62271c1a909c6 0x1a744f2848917ea) (w 0xf8434349e591fa 0x2d0429b8b998ba2 0x3941658b950c4a 0x32ac53a86a909b6)) (q (w 0x1fc44fe895b1432 0x1ce439d87a70f76 0x293229bc5b70e6e 0x37ac55183fb0aaa) (w 0x284c4f38e371586 0x16dc29b838f053e 0x235c4f289031ae2 0x230c16b887111f6))) (q (q (w 0x240447f84e3120a 0x2a8c4f347a7912a 0x240c53a85551202 0x1ce44fe8a130d3a) (w 0x225427187a716be 0x138e48282d70352 0x1aa43338241168d 0x203c24d863b0c42)) (q (w 0xa8c150838d1202 0x1f94363829f054a 0x25bc35787ef0e6e 0xb5c0d4831111f6) (w 0x23da3d3c9051186 0x1eee461869d02ee 0x76414f82a51c3d 0x23ec46b86210c4a)))) (q (q (q (w 0xb5c0d4831110e2 0x19bc14141d99186 0xa8c15087c10fca 0xdc462a872f0e56) (w 0x7660ec87bb0482 0x2402141c7a709c5 0x19be14182d713ca 0x190443888fb03b1)) (q (w 0x19bc2e789011186 0x20c20ecc4e3120a 0x203c1a5849b1caa 0x14dc645838d1202) (w 0x14de43888fb11ae 0x2140518a63101d 0x4c44e0841308c6 0xcb419788310422))) (q (q (w 0x38ac19b834b058a 0x230c16b84891c5a 0x1a8c4f381a91206 0x35c429b88ff0482) (w 0x138c14181d91206 0x240446182d7120a 0xa0e04e899c83b3 0x122c271c1bb0b61)) (q (w 0x329404e880f11ca 0x240229bc1770362 0xa7c5a983511c42 0x5dc0d487371c82) (w 0x2f04354466f9186 0x31ea3d3cac30e5f 0xdc41b7823f05e6 0x26c06f8b868f77))))) (q (q (q (q (w 0x1b144ce8953012e 0x15142af87bb0e62 0x1e9c47284031cda 0x390471d87e50f1a) (w 0xe3414f83370446 0x235c0bb866f071e 0xb5c188887111f6 0x19040d481d91186)) (q (w 0x1cca337c8f70d46 0x126c427863b0ac6 0x1f94480880f0a6e 0x1cac14f82a50d8a) (w 0x5dc1b88c550e62 0x23dc33788950482 0x2dd229bc2d71186 0x18ec5338d4f0bd6))) (q (q (w 0x2441da84528cdf 0x135c4078b950da2 0x11a4166849b0dda 0x23f447d88d70cde) (w 0x76416b859b10e2 0xe341118337053e 0x2a4c4b38767071e 0x23fc3fa87ab161e)) (q (w 0x24040d4889516be 0x25bc3f287a711ca 0xa7c19b88ff0b6e 0x221c1c7838d16be) (w 0xb5c0b7817302d2 0x240c29a81d91186 0x6a429b88950d3a 0xe3c14f8e468cdf)))) (q (q (q (w 0x230c337896f0e6e 0x1884688466f912a 0x126c717863b0b6e 0xa7c40783371202) (w 0x221c1c78c8b071a 0x76446182d71206 0x14de29b866f0d3a 0x38a42e78a070f1d)) (q (w 0x6a434e85b905ae 0x76429b89e71426 0x1b4655a87828cdf 0x298c14f8e5b101d) (w 0x38a40d585cf1342 0x1cdc4b0872b06e2 0x6ae4f382411426 0x1b442e78e370fb9))) (q (q (w 0x240424d8e5b0c76 0xe3c645829f101e 0x284c47e89e70356 0x76429b866f112a) (w 0x31b20d5c2d71186 0x80c69941d99cc2 0x14de604861c85af 0x216a337c1bd0b59)) (q (w 0xcfc42446d18cce 0xb665b482d88ddb 0x27c2399c55b1225 0xe1463747a78122) (w 0x1b540bc47bb8706 0x6d58d6e 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,11677712430),(19,109412682498185),(30,954875282531164297),(64,918845935957803149),(135,1835103),(137,116560246309013),(155,968367938397724810),(161,117659959230615),(162,12618090910408166268998),(167,252231818924048406),(178,15089733908563463725062),(182,118211594543305),(197,119859250954395),(198,1026944424327389391),(212,117660227911766),(213,14362820694),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,247607957051781782249547120655),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(243,436900846807416861),(247,194621209362531),(249,2089335797133173826439968242941962),(254,6937420966373282454330931436748870),(255,10847144907794660253702),(256,10847144912192706764806),(265,819750800968704134),(266,1035923583082487942),(267,1035927981128999046),(268,1035927981531652230),(271,12322848430735546228806),(272,891425031574011810672575840326),(291,10994520702001000833034),(296,102266259734699),(297,95669055742090),(298,102266125508746),(299,102266259726474),(303,3166841946426044148032764345832170247262806042),(305,9187564043226448634064),(321,1288079526509109295),(329,792729753094307879),(331,792729752825872427),(351,131953275027600),(352,16617053857906804222975521130776256530),(355,16616688732438838669006218255830958086),(358,1085492869623087313),(362,11289668611578937106450),(363,73146875104243433854066857),(364,2312358120432819174024336059219974),(372,75264635376617605081743542),(373,1089973376620331187),(374,1089971177462849682),(375,1089973376486105234),(379,1116992766971658265),(380,14905496164052754554914),(416,98416425255046),(422,614054529363309102598229131288),(432,136351858475160),(433,175925618925585),(436,517946396499173398),(441,1040455772629557383),(464,14794739153262386675778),(480,12027664488512367419398),(481,12027736546106405347334),(482,12027736550504451858438),(501,113652309244507546731610184),(512,1026942225236975816),(514,2028466290842674116885172300431366),(517,12175256455500821782538),(531,297140067393428497060856201263),(534,157236001456153),(547,1085495067505270953),(572,247617025176164644919093821506),(576,65894168840374084862853258),(578,1121528814205788361),(584,1026944424327389329),(591,1044962122311327951),(592,8855450582408893153424),(593,72543814313632103021019278),(602,12470404365078758055954),(603,12470512451469814947858),(604,12470512453668838203410),(624,8892294512816187121750),(625,123709018054801),(627,828762948898046099),(646,3468240117676453863438),(648,118211594076231),(652,122408203798455938494070850),(657,1094477526137757862),(665,2434136767347830231678982132613144),(667,13356379571894910009359),(670,247614002861602096447494873094),(675,8154447287109476278470),(677,133055739748507),(699,69520097636387947350704262),(700,1026942225773822109),(704,123160135155868),(705,932353984919879819),(708,3579064714900986707990),(719,106389936675054052161749065),(732,1982691),(733,1884387),(734,136355079839911),(739,124806650757288),(742,2040037),(759,25502318637),(760,1621353597059530792),(761,1621361843598065704),(771,1117024664621465800),(772,1117024664621465768),(773,1080992019110232232),(774,1117020816129196200),(775,1117024664621220008),(788,16108069068),(789,16108069036),(790,15906611372),(807,1878064824006098994),(811,134702658117778),(813,134704335896755),(823,123709823328401),(824,584376614251204040031361687691),(828,136355885498580),(829,134706416484532),(830,136355885252788),(839,66499000698578074529382538),(855,3539038),(856,14351864145614343323654),(857,8486466158039661658246),(858,14499438098204019736582),(859,14647012050793696149510),(860,14315123789751604543522),(861,14942159955973048975366),(862,15089733908562725388294),(863,15089887040847405711394),(864,1666430276203339874),(865,3481903),(866,3514655),(867,3547451),(868,3984920108869878431818),(869,2269453),(871,3514641),(872,1089956879851757596),(874,1825580289944514897476308764278790),(875,3318043),(876,3350811),(878,3416349),(879,3383583),(882,360331405596770321),(883,1117015865104793657),(884,3547423),(885,14499591230488700059682),(886,819740902209036316),(887,14794739135668052885538),(888,14499591248083033849922),(889,3187015),(890,32438948855834),(891,3186983),(893,14429634631),(895,2028384577127457100133599765872650),(897,163425616307353245215308726278),(898,1445681871819456550),(899,175933605888142),(900,1616818657659502606),(901,2482270),(902,3547439),(904,247603725700719154157431570448),(905,172627285393455),(906,3186995),(909,3350835),(910,3383607),(911,70428415436174596618125454),(912,3449143),(913,1040432681274695830),(914,2810167),(915,3547447),(916,8523377664984039940300),(917,3383611),(918,51681006338074),(919,208923920892012),(921,1117012562409168989),(922,80273610948675),(926,26391433494542),(928,3547457),(929,14430126215),(930,2028448957264014187361744988487686),(931,3219787),(932,14647165200672710262850),(933,3285329),(934,14942313105852063088706),(935,15052993570294320398402),(936,3318099),(939,3318109),(940,788210208669253766),(941,1035908187906162790),(942,12212194965348715659298),(944,3383631),(945,2842959),(946,50033148420110),(947,3514703),(949,100615380688935),(951,1089951383434608754),(952,3187027),(954,131951194357894),(956,3383639),(957,34760011924705551143452694),(958,3449175),(959,3514711),(961,75264524628591471362441389),(962,2842945),(963,2842911),(964,492728548786953075409384194062),(965,3514715),(967,1044962122311065775),(968,702641815480746012),(969,3468397756856142086158),(970,1116972981198831736),(972,9187564043217656332380),(973,13208413748962376736809),(974,3514721),(975,1396163716999209010),(978,1040455772629491847),(979,1288077327485820945),(981,3449191),(982,111611974123661),(983,190221619183645),(989,6973711533059362496566),(990,53199119357155448965939336),(991,7933036814229268979851),(992,3481963),(993,247724370334785558),(994,157236001693722),(995,423381800648753166),(996,3121523),(997,8523413684433464967302),(998,3449203),(999,284755831186615783449415794710),(1001,297140974714950986839901093940),(1002,66526762164272),(1003,414381198463688726),(1005,797203662216323101),(1006,15906472108),(1007,68010231737543660301041803),(1008,64685206127272410331078795),(1009,48384350666807),(1011,100615380738099),(1012,3357699279667998572614),(1013,69521130771167260804972683),(1015,770096),(1016,3383667),(1017,14430027799),(1018,3440734),(1019,3473502),(1020,4243215057748501389391),(1021,616567288431679170616388640935),(1025,1711431086494081075),(1026,1040432681274704047),(1042,684627416971264024),(1043,8117553797862142460053),(1058,15101296721),(1059,995415928132460742),(1071,1630356946144419851),(1072,824241204979908742),(1074,819735405792378934),(1076,837749804301860922),(1077,74962293182703809416749256),(1079,927821796849270862),(1081,963869287847886934),(1083,981864992377716826),(1085,8265082711149895884847),(1087,74962293182703809416757448),(1089,190221619159069),(1091,2629726),(1093,1026919683100868776),(1094,13208332681419164295238),(1095,190769227186202),(1097,116009685147786),(1099,83019436777489),(1100,1044962121035997319),(1101,127008023109779),(1102,118211392749703),(1103,53332421574704),(1104,544988887534764057),(1163,1008905284121591904),(1182,133605361377478),(1183,196819561537603),(1184,113813011112078),(1185,1612398074985767010),(1186,544992735825428536),(1187,2629919),(1188,176477924704278),(1189,9150621011629736509529),(1190,4462635249165255837419295248351370),(1191,2351152),(1192,1117024664016846937),(1193,157236270161942),(1194,932357836364963985),(1195,29058596912),(1196,423369154519810062),(1197,3449209),(1198,3088440),(1199,1008908577555570715),(1200,3383599),(1201,193520556769360),(1202,2892063),(1203,3506270),(1204,2842718),(1205,51683153895446),(1206,6308413454),(1207,3383390),(1208,14757656497436332810258),(1209,6510305360),(1210,53332622934096),(1211,53332622901328),(1212,120410952876179),(1213,2028448957264014187371642338213922),(1214,1378133375638200343),(1215,3481959),(1216,517970588305244198),(1217,8486326530506415587462),(1218,208913383694381),(1219,74962256293719262832951494),(1220,118211460325511),(1221,119860392173706),(1222,1026937277300465809),(1223,1094475876802961555),(1224,423388398053974033),(1225,11142297321521979711530),(1226,2482463),(1227,114363101986887),(1228,101167351095319),(1229,108205613165563492789141574),(1230,157236270161934),(1231,1040455773166624934),(1232,1360119526280519694),(1233,7637848342013284106256),(1234,8043712770668483002454),(1235,1013423728900579470),(1236,282280554095039643588122443794),(1237,1396182408629731366),(1238,1035943925054292115),(1239,1085481323408703627),(1240,72846267160992591470190726),(1241,166582320054286),(1242,1288082823433101326),(1243,176475576025114),(1244,32439351525418),(1245,136905372786872),(1246,51680267911182),(1247,132506252337312),(1248,963850593868234838),(1249,3375160),(1250,2892097),(1251,936862535503962251),(1252,3481935),(1253,132506252288160),(1254,1292586425678266448),(1255,7248511024),(1256,2621625),(1257,707150362641645626),(1258,3383643),(1259,15089733922307694616582),(1260,3416379),(1261,2580767),(1262,63777781989405),(1263,1008886590141939808),(1264,8412728729038447321295),(1265,1040449725382910154),(1267,14362984543),(1268,2629943),(1269,69823804979453883109982342),(1270,2810143),(1271,3468240117676453838862),(1272,157236001693710),(1273,423364756406321166),(1274,1117010367546572857),(1275,1040432131183337622),(1276,9150593984536427307062),(1277,436897547668373521),(1278,3416445),(1279,1121496924475826326),(1280,14315123807345938333762),(1281,599232499111764944048062873734),(1282,3416411),(1284,29060178164),(1285,7674777888649368436870),(1286,15369683039),(1287,7785513054),(1288,113261375381550),(1289,14631485535),(1290,1044962120432017583),(1291,1040432130981970062),(1292,1666395641519857746),(1293,8892344067255361183910),(1294,136353267253343),(1295,136353804124255),(1296,5050919226832315765706500391690439),(1297,125908511481958),(1298,127008023109782),(1299,66196252509633430609363084),(1300,1008926173768187931),(1301,842269899086741643),(1302,932347939015483531),(1303,3468204084480583057422),(1304,596757225119620152176533700742),(1305,118211795402899),(1306,74962293209726508034556072),(1307,1035930179346415643),(1308,16711983288),(1309,1040449725315375251),(1310,123159933321309),(1311,1080987070167130256),(1312,1040445877024571527),(1313,172627285368858),(1314,981898531508961418),(1315,968388282986643591),(1316,3121208),(1317,7785381944),(1319,176475576090650),(1320,32439351525402),(1321,136905439903956),(1322,2028404384168011861222355525255174),(1323,247607957051772772851671777286),(1324,3416435),(1325,132506990542897),(1326,1360119526213337102),(1327,199025228611682),(1328,26391433527310),(1330,936862532081139847),(1332,1666398390298755122),(1333,837765749099577482),(1334,136349642858551),(1335,1116994973847191595),(1336,1085492868750647503),(1337,936862535705018507),(1338,208915330392156),(1339,13208332681418425950255),(1340,175929981067312),(1341,29922832695026112912244742),(1342,96218408665131),(1343,3959808017),(1344,199025229127778),(1345,30790016974870),(1346,968389381894381715),(1347,128107534688406),(1348,599232499111764944048062873743),(1349,968388282986668167),(1350,103915594293390),(1351,96218677321870),(1352,1414193508872806426),(1353,3416427),(1354,1103514963975757970),(1355,1085481323139809415),(1356,51681006338090),(1357,282280555275775397087943393298),(1358,114363102445583),(1359,127008760782983),(1360,1026944424797135008),(1361,132506252443855),(1362,131951059410991),(1363,131953073455153),(1364,101167351906355),(1365,118211393167510),(1366,936862535235461255),(1367,1040449725315760270),(1368,114363102093451),(1369,1026944424931451080),(1371,936862535503896711),(1372,1085485721589465289),(1373,118208708395143),(1374,14429773959),(1375,1080963428250878096),(1376,74962293209726508034818248),(1378,121510666264714),(1379,136351858401432),(1380,8412710711340396249223),(1381,1121529363693338836),(1382,13872496542762007986201),(1383,16711614569),(1384,9187577558973267345608),(1385,233653469265962),(1386,1085491219147604166),(1387,1094477526070509718),(1388,15101173920),(1389,1085491220019650705),(1390,16712106153),(1391,819734300642893839),(1392,819750799357165583),(1393,1121529914053157077),(1394,544998783139381304),(1395,53332622934104),(1396,423388948615282714),(1397,50583642456143),(1398,53332421525578),(1399,1020099166066955370944262324253),(1400,127007620407462),(1401,157783878352922),(1402,1080987619922919581),(1403,2332724719933924086383570313297926),(1404,109413823348873),(1405,1121528813870252208),(1406,2028466291749516060052333485178886),(1407,113650834045464184061886489),(1408,1558296054712623133),(1409,1085495068847743184),(1410,69823878608786598065922194),(1411,6510305368),(1412,1288081174434127894),(1413,1040449725517127830),(1414,1558298803491651610),(1415,3407966),(1416,6308446230),(1417,51682348285969),(1418,4243161012903637884942),(1419,1085494518957400233),(1420,12987052816779058995273),(1421,75264524642109965081100456),(1422,53332622901277),(1423,51681006272538),(1424,7785398364),(1425,63778922938460),(1426,100616656593031),(1427,1085489020191482032),(1428,1121523315976560841),(1429,124526997282158517313847388),(1430,9187564041576107335884),(1431,423370803921633306),(1432,1121530463204597913),(1433,114363102478471),(1434,932356186828890247),(1435,1085491219147604103),(1436,1950088878576943126),(1437,1035946125889749192),(1438,8486466158589753508040),(1439,8486331036855090659496),(1440,2454431560583041301546289728946210),(1441,15906644173),(1442,950360688727310483),(1443,6368958896100904042723409526079528),(1444,1040455771153162409),(1445,1121523315976364201),(1446,8560329705974331457736),(1447,13872496542762075299913),(1448,136905574195431),(1450,1855536379099578448),(1451,21475827765),(1452,1080992019110232231),(1453,25503375452),(1454,1558296054712582203),(1455,175937364091055),(1456,121502545199184),(1457,21475827737),(1458,1085497266327126161),(1459,64079857647624576849592456),(1461,16617114724944771795730637837180223498),(1462,8486488679886492393677),(1463,1693481561117065304),(1464,127008023134415),(1465,1121528814205984976),(1467,157235464585233),(1468,208928684867637),(1469,118211795427475),(1470,1288082825849298958),(1471,8043748804420351656137),(1472,981899081869263046),(1473,12507189738243388162054),(1474,132506722107596),(1476,123623216985055448723996682),(1477,851277648030400656),(1478,8120942617),(1479,132506722107595),(1480,2621617),(1481,1711543796436172892),(1482,199018182058061),(1483,1288079527045734425),(1484,931039112868096016611281748041),(1485,119858445148206),(1486,100949106390483070995275783),(1487,100067437764751),(1488,770104),(1489,1711500363511332913),(1490,28413151371721600143802394),(1491,968374537145409671),(1492,8458680984928181307445593735127122),(1493,51683154059293),(1494,569518312424587249826945130696),(1495,792729753094414482),(1496,1666466560019808338),(1497,297137347420983308888509530152),(1498,2068998919981883390543564107759622),(1499,6937391252185562137352696987500616),(1500,8486488680436583743688),(1501,13208386727914704134223),(1502,75264524642109967228846280),(1503,14429634643),(1504,16711614581),(1505,16711065657),(1506,208923920138297),(1507,1000363755031125274863698772038),(1508,1121530463137489065),(1509,1612351895497400390),(1510,67963555842068352477073370509482319890),(1511,104580015920006067334496327),(1512,1089990971021230278),(1513,1085494518957547718),(1514,1085494518957662409),(1515,118210789040281),(1516,1067467474789310662),(1517,1089990971021189321),(1518,916177787583101432530488442964),(1519,132506990485703),(1520,21476286520),(1521,936862535503929483),(1522,62871706699349633019265160),(1523,157240296980506),(1524,66528171769948),(1525,127008761258150),(1526,7674566190327676338225),(1527,127008022642823),(1528,3579091739247529639958),(1529,27649310768),(1531,1085492869623152852),(1532,12617996332616565440519),(1533,2434178864865468816020628893401122),(1534,1693419988063158328),(1535,136904768422005),(1536,1085481871217631337),(1537,16617195862012337906097615701350211602),(1538,132506990280785),(1539,66526963810396),(1541,1089990971021205705),(1542,1089998118048161993),(1543,8929061901822569136274),(1544,132506654998729),(1545,14429085719),(1546,11807001704442252361784),(1547,21476352048),(1548,136905574121529),(1549,1540294300318351379),(1550,1085492868750647441),(1551,12618090910408166268950),(1552,127008022913159),(1553,1121529363693338845),(1554,9187568552323835527389),(1555,136905439977673),(1556,1121529363424747721),(1557,7932924198948072251536),(1558,522480785271013458),(1559,522480785606557778),(1560,842273746773524627),(1561,136905506611381),(1562,134706416558269),(1563,136904768413865),(1564,6789163015433339715729),(1565,123709353738286),(1566,9187564043226314367183),(1567,15101173963),(1568,75264561576132711257112776),(1569,12766061181414520012826),(1570,886437913989574825051809439842),(1571,136905573720217),(1572,9150670557827942441133),(1573,14315123789751940145186),(1574,9187564044322335940742),(1575,66499000698578623949652111),(1576,136903493353653),(1577,56825896815999337094086801),(1578,32438814588954),(1579,118210788769875),(1580,1693419988063158360),(1581,32438747275278),(1582,8855486620551492485288),(1583,133605092679827),(1584,14942272563556993163270),(1585,1094492920844198035),(1586,1026944424864284879),(1587,1026944424931295389),(1588,1026944424058880157),(1589,21475270681),(1590,14905419600110645796898),(1591,819754099772031030),(1592,792729752825897095),(1593,1085463729074946190),(1594,1859803),(1595,932356186829086859),(1596,8486322025257252274310),(1598,1044962122311000233),(1599,8117409665079062012051),(1600,1049465169229701254),(1601,1040428282691272873),(1602,544755278406032920444406988938),(1603,157236269916174),(1604,8523422699330979070151),(1605,21475221521),(1606,1950150451093954574),(1607,113808983597131),(1608,1085481323207401670),(1609,35063091988392191936053318),(1610,1103514961828012178),(1611,118210788909194),(1612,133056410730662),(1613,132505044328590),(1614,1121528813870399654),(1615,1026944423991443613),(1616,1049465171377447046),(1617,576949579437753854169768378502),(1618,10551960998558575222801),(1619,1121520016569270456),(1620,136904030462136),(1621,1666395641519857714),(1622,3506273),(1623,113259361722383),(1624,13825851438),(1625,100949106390486919353589774),(1626,423364206314962958),(1627,51682348490774),(1628,927843788289327131),(1629,131953878859803),(1630,1008892084880891931),(1631,8929251051358054056050),(1632,837768498281513018),(1633,8412526042313250930856),(1634,56826413423925238221193362),(1635,132506721845420),(1636,69823103782471361639809159),(1637,8523413693231168536710),(1638,102266997956777),(1639,995415378779332754),(1640,8043735295270132564114),(1641,1080977166776803345),(1642,824254950485901447),(1643,9150287705671201398812),(1644,9150566928848098377817),(1645,9150634525731381903510),(1646,75264524628598618456662192),(1647,12322848429636101726278),(1648,827006212637382408263510179854),(1649,133605092409491),(1650,1121530463137620135),(1651,119857237205085),(1652,1089984367642452046),(1653,1089990964712218714),(1654,1013429777154179228),(1655,56826413423925238221193367),(1656,1035927977571672118),(1657,995390085313699978),(1658,121510666248348),(1659,1013429776415981724),(1660,968389380820631698),(1661,1040455770549117063),(1662,127558852501670),(1663,96768768532615),(1664,616567288431679170616388649127),(1665,6789226075725338370219),(1666,7416311777694326096017),(1667,1085494519091962057),(1668,1121528814205984944),(1669,96768768688143),(1670,1896078671618916402),(1671,6510313560),(1673,12765570287955624976410),(1674,75264524628591469214933137),(1675,7637780809464317075622),(1676,599232500292500700848365093064),(1677,1121523315976298665),(1678,1013423729169260689),(1679,569519219266552935536223912070),(1680,9150422813659485626426),(1681,1117024664621293736),(1682,74962293182682366792278184),(1683,1117015863091470423),(1684,1117015867252736089),(1685,1103483076057931942),(1686,1049465171444646094),(1687,8929233021562488823895),(1688,96768768655499),(1689,8929061902373466046630),(1690,1085491219280551951),(1691,8929075413172348158118),(1692,128104850071694),(1693,1582191371073917348503010435743750),(1694,981898531710288010),(1695,136905372336297),(1696,9187293788211378331784),(1697,927841582420713487),(1698,16617053857906804222925970537476907014),(1699,73146875099735434166681735),(1700,1612351895497400358),(1701,128106460790951),(1702,7600761199081552486428),(1703,1067455378080784550),(1704,70428415458710739180142726),(1705,74962293214230104172232872),(1706,13208337187767973437478),(1707,132502963716201),(1708,16175112368),(1709,8523413690482456576143),(1710,8486470661089399062662),(1711,614091105974070521880817033383),(1712,569518312424582741825109966982),(1713,792729752087707787),(1714,9150666051479267508390),(1715,1121523863249158325),(1716,936862533691826311),(1717,564555066033151200969620537478),(1718,1116991675178483832),(1719,1062225701984066208323351543830),(1720,1089988765688963158),(1721,1630356947285434410),(1722,981870491076845706),(1723,7600851288121161212048),(1724,1049431082355728518),(1725,8892344073854645821638),(1726,56826413405907541311021203),(1727,968375087236792473),(1728,13651113095330339184727),(1729,8412557571359201657000),(1730,68915413320611904489603206),(1731,134706416476340),(1732,133057014079605),(1733,1116992770998689846),(1734,12618090910408166268953),(1735,616568195199875894981846343880),(1736,123615100178949695544115210),(1737,1085463728873414798),(1738,6899906541816393212058),(1739,896317493198766215),(1740,1094477526137757831),(1741,68915671629080378624761991),(1742,1116994424494424089),(1743,6936818042713054306451),(1744,101167351849095),(1745,136903225057464),(1746,1103498469489172659),(1747,6899906541816393212043),(1748,6936818046012461760659),(1749,968375087236792467),(1750,1040432681274720431),(1751,11437499272096421175318),(1752,1121521114201645228),(1753,1103514964042612871),(1754,810742502202212376),(1755,8412526040113959207050),(1756,927840490828922958),(1757,8486430115490425069607),(1758,828762948898177171),(1759,119857236893723),(1760,10552519480648845975566),(1761,1035947768780972122),(1762,1008926177123631179),(1763,414381198799233046),(1764,117657945169943),(1765,837769589873303595),(1766,8264979098123574673466),(1767,1035926881885814886),(1768,6862981525173181931655),(1769,837755298705260571),(1770,963872585039691799),(1771,117659959230487),(1772,564555065922452710034360025104),(1773,1085495067438088337),(1774,1094502817254269129),(1775,100949106390486919286439983),(1776,1396163716999208998),(1777,21475287065),(1778,1121498024188764299),(1779,1008919572671488015),(1780,4543799557155107736773363735101585),(1782,1666395090958565426),(1783,837766299459616934),(1784,14942313113000029519938),(1785,64684283546847403920375894),(1786,15052993577442286829634),(1787,828762947891437703),(1788,6863017558368784269427),(1789,74962256293718159898493070),(1790,64684431138816591129526358),(1791,1040445877024596103),(1792,842269899086766219),(1793,233653469462570),(1794,932341891634380939),(1795,824255500577259655),(1796,932345739992227975),(1797,2454419179369628666713869511884834),(1798,8080624277619236724887),(1799,986402681496150155),(1800,12470512453119216607250),(1801,14351864159359312551942),(1802,1450078),(1803,1121530463808970936),(1804,794680),(1805,9187564043776405405867),(1806,1085497267669303441),(1808,8892294512816187367510),(1809,123708950970513),(1810,1026944420837302417),(1811,436900847076106257),(1816,1396207697397170198),(1817,114860718433677727221768218),(1818,96768768655375),(1819,8486515704233438339277),(1820,2028481148842970340620963707944994),(1822,14351864157160289263626),(1823,436899197003194390),(1825,1515617),(1826,132504641470601),(1828,1049465169229701263),(1829,1612380482799722566),(1830,6491148533971281228049498232930344),(1831,1121530463808463001),(1832,517965638153986074),(1833,16309207135),(1834,123709018022033),(1835,132506251894929),(1836,108816532174561988472799270),(1838,2028404386283927211470834052063238),(1839,51681006338095),(1840,14942159963120948363279),(1841,1085495068646301872),(1842,517970588305276970),(1843,123323642009937538569273382),(1844,1558296054712623163),(1845,2028481148842970340620964043546658),(1847,59485386955573298366970991795922845730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31b43a684250d59 0x265414449e58672 0x180445c49958366 0xe5c2834a0798de) (w 0xa6c00a4a4d8726 0xa7c04281f10502 0x73407082d894c7 0x299e154839085b3)) (q (w 0x2ac5474ab58676 0x2d4e02b81a49587 0x26f25b4c55b0d55 0xce435c49bd811e) (w 0x25c04d86d496eb 0x9d41368d08970f 0x1474237858897eb 0x2b414e45898766))) (q (q (w 0x31be3908e309813 0x1b8a4dec2a51379 0xfdc0204c6f98de 0x3446669881a98f7) (w 0x179a6f5c4ad0f5d 0x13bc6d24e1f8bfa 0x25bc39b83629c53 0x156c23988e69c57)) (q (w 0x2c822d2c5a10b4a 0xae431e4b218ab6 0xa62716c48d0c02 0xeba717c249055a) (w 0xbdc4144e3180f2 0x2740d942f794da 0xa6a720c11f1c77 0x36da158c2b10406)))) (q (q (q (w 0xd6434a4db7801a 0x1e2c27d85409c8f 0x27ce0fb89f289f7 0x136420f80991a89) (w 0x15042a18c870966 0x2b9c50283e50dd2 0x157458789750d5e 0xae44454d4582d6)) (q (w 0xcdc1b14e5b856e 0x21746a2893a86c7 0x39b6471892d1112 0x2b9c4b384fb1621) (w 0x1dfc29c850289f7 0x14e64b38ae71622 0x201a65fc92b197d 0xa94738c81f067e))) (q (q (w 0xcb2739c38f071a 0x156c4084e7583a2 0x21640b5890e9cef 0x39ee23989729cf3) (w 0x159e2b585670e9d 0x321a2b5cc8d0665 0x5dc27d4c8d8dd2 0x7dc38485d49cfb)) (q (w 0x32dc65c8b108e13 0x1abc08b856a9cff 0x824699456b92da 0x3a0e1ef81fc9d03) (w 0x2c7c362827f1339 0x3a160bb89670fde 0x3a1e2e285c10d0d 0x25bc2b5873706c5))))) (q (q (q (q (w 0x15ae114863686c7 0xe440f883370665 0x4ac4574e89850e 0x5c43a24e8b91ee) (w 0x3a3e3628c869d1b 0x25d4502841f0a85 0x213a748c559161e 0x23ec43888f71a8a)) (q (w 0x3322749c90311ae 0xdc09a80a70422 0x37f60bf8dfc9993 0x62274ac469019d) (w 0x37620c4c005000e 0x63a6ecc009001e 0x229a74bc005000e 0x23c1b14e9982ee))) (q (q (w 0x39d60ea8e7486c7 0x3a6e3a4876d08f5 0x3a76489855b1cf9 0x1a6274fc9d71be9) (w 0xd4c61c4ea18c02 0x4be369812e9873 0xd8a369c10702b5 0x1bdc1004363854a)) (q (w 0x369434a4ea39896 0x167e237859e9d4b 0x2bde2a18af70a81 0x3a9e1ac86750d29) (w 0x391a754c3b90bad 0x12c35d4e478cee 0x3ab61c188729d57 0x23d2376c6ed10b9)))) (q (q (q (w 0x56a757c8ab067e 0x11bc4bb4eb18212 0x3c3ba4eb38a3a 0x25ea75ac00d0012) (w 0x3ade484887511b2 0x220449288df12f5 0x18dc13a8cc692f7 0xe1c139819e9d73)) (q (w 0x3aee2548744870f 0x10260ba84090a89 0x352275ec2651b6d 0x32343c64ebf83ee) (w 0x3296652880c991b 0x234c42e81691485 0x3b0e12088ce9d83 0x35fa646cc8d1105))) (q (q (w 0x23025b3c13916ce 0x5a43ff4ec5813a 0x47c29c4ec79012 0x2443b45398a42) (w 0x3ad2764c00f001a 0xee44984eb5924e 0x20bc29888f49d97 0x3b264858ec89d9b)) (q (w 0x1ff2767c53111a5 0x3b34239881f0a62 0x3762768c5a10b46 0x3b3c4154817902e) (w 0x20bc65c842c9bb3 0x3b4e2b6885c9d9f 0x216276ac56d1099 0x156c7684ed78ada)))))) (q (q (q (q (q (w 0x166c4a885a09db3 0x24146b886aa92a3 0x6c43c38d129db7 0x39dc66c85a49dbb) (w 0x17a22d2ced11db2 0x342768c3270a12 0x5dc4044ed980da 0x6cc0d7808f1022)) (q (w 0x4ec09e81d69dbf 0x3b8e0c085529dc3 0x3b9647984731039 0x32964608ca511cd) (w 0x278a773cae5126d 0x348c5b88c0d1c1a 0xf3c511849f130e 0x3a02706cd650b9e))) (q (q (w 0x3b9c49c4e8183ca 0x2dc42758bd09dcf 0x246c24ee9879e 0x5dc4734d85801a) (w 0x6cc0d7809d1d8a 0x3bb62fc8cc69dd7 0x3bbe425816b1189 0x143a273c13109cd)) (q (w 0x3bc609c8d7f0cc2 0x143c0ad84ed0225 0x34ca089c1391afe 0x852699ca391a02) (w 0x36246554ef38066 0x254c4284ef5926e 0x8cc2f14ef79612 0x26cc1424ef98412)))) (q (q (q (w 0x25dc2b68d4c9367 0x14844804d4d95ce 0x14844614efb907a 0x14844274efd9056) (w 0xfd40214eff9042 0x35e2066c0cd01a6 0x72417c4d798472 0x341e1d38d0685f3)) (q (w 0x337a659c5951965 0x164c2044cdf8b22 0x35f60778d7c8813 0x2c626efc5951bbd) (w 0x356451a4b198b16 0x30a61d38c28946b 0x337237fc1cb0dfd 0x6dc7124cdd874a))) (q (q (w 0x16562ca8e409e03 0x2fc2518cd591461 0x734163458d8b1a 0x1e0e0f58782858f) (w 0x32da0f5c1eb1a29 0x28e46804bf18b32 0x1f1e2c887c6996f 0x35123fdca390ff5)) (q (w 0x162c2cf4d018b0e 0x167e2c88d128b17 0x7aa2c7c58f0f9d 0x161c59041eb856e) (w 0x1f3e2c88af68b0f 0x24c22c8c5911321 0x235a4c8c9391dea 0x2bde1c988e1028a))))) (q (q (q (q (w 0x24e44808d891599 0x9ac6db4acd907a 0x281452c8ba89643 0x207c29387fc9753) (w 0x345608f8b089a27 0x351646285631095 0x3702720c3b91219 0x235a781c9670d8a)) (q (w 0xb8c0ea4f05949a 0x3c261068d649e0f 0x230e461851f118d 0x28d24b8c00312e1) (w 0x39140204d539aa6 0x3c2e650863c9c8b 0x1ab435485630da1 0x215a368c6a919d6))) (q (q (w 0x23fc466883b1a2a 0x231c58e884a99d7 0x34966928d52963b 0x331c6a9822d1bdd) (w 0x3c3e1d887f29e1b 0x118a66bccd710a5 0x351453a4f11851a 0xb5e0f282d69e27)) (q (w 0x267c512822d1c19 0x5a41b74e0d893e 0x15cc68383ae9e2b 0x1d42214f178ae2) (w 0x35b428f891680eb 0x147c48d4f1990e6 0x234a78dc9391202 0x1bec2e848c39186)))) (q (q (q (w 0x20fc58485b7022e 0x1dac2eb4cd799ae 0x144c25283b10ca2 0x7c4535476b8a1e) (w 0x3c7e1718daa9e3b 0x1daa790c2491b6d 0x80c6984f238b6e 0x25e609d89789e4b)) (q (w 0x702793ca3d15cd 0x3ca606a80d100d6 0x20f2793c59b1e4d 0x4ec4c14f2b96c6) (w 0x1cdc7954f2d85c6 0x1a844874f2b92de 0x1fba798cb071e5f 0x3cce5738df118da))) (q (q (w 0x57279ace151459 0x4e44304f3781fe 0x3c8e09c8f229e73 0x4e428784a5185d) (w 0x24c46c489371e36 0x1a7c795859b1e62 0x2d0413087ee985f 0x15a42b286870d52)) (q (w 0x2fa43ec87e5068a 0x237c440896f1dce 0x3cc649b8d891262 0x303a79dc6830719) (w 0x24da79ec33501ee 0x3cf40f889311302 0x4e428785130762 0x3cac798851f0356))))))) (q (q (q (q (q (q (w 0x1a744874f31985e 0x1ac0694f3f960e 0x3cc27a0c1b70142 0x18442e84f3f9e7e) (w 0x1f943d586810d5a 0x2bb44b787f50b0e 0xec4498890f0ab6 0x143c28984a5098e)) (q (w 0x3cfc28f81ab0272 0x18467958c2f1e62 0x20844198d01107d 0x30be41b8823105a) (w 0x215c4868d011265 0x340643e88dd1242 0xe3a6f9c1391be5 0x25ac47347058e0a))) (q (q (w 0x19045014f2b9182 0x3f40db81569e63 0x147c28781aa9e7f 0x3b46f988249e87) (w 0x37644a98cd89e8b 0x2c427a3c1170272 0x4ec6184f49822e 0x3ce679c88249e97)) (q (w 0x36727a6c1b70339 0x3ce473a81dd03c2 0x3d3e14f8d309b3b 0x1b347598477013d) (w 0x49435e86b70e9e 0x5c755409f802e 0x184449c46b783b6 0x3360e080cc8c23)))) (q (q (q (w 0xebc4ea840f1655 0x129425e83c70a82 0x16320e0c50f0a26 0x70408b87d7191e) (w 0x244c4698177125e 0x1e2c5df85408383 0x2c4408b86cd92ce 0x1d8e3b18cde8faf)) (q (w 0x386439681170fcd 0x13ec4824b2b9622 0x2efe27981a489f7 0x357626983a51ab9) (w 0x1942755c5590e9d 0x1af47a8c1cd039e 0x4a409283b70e9e 0x3d4e2568c1f028a))) (q (q (w 0x3b6e4b787e51db5 0x3d56583851f0ab6 0x3941604f578d3e 0x1a1c326864b0bda) (w 0x2e545ab85650cce 0x1cdc3ec87cd1526 0x16dc3fa8b0f15ce 0x23641b3831112de)) (q (w 0x23dc28f890d1212 0x3d5e34f8f571222 0x30bc791cf2310b5 0x2b9c3eb853102d6) (w 0x34043d587cd19ce 0x20a617c0150fea 0x3c8c42b408388fe 0x1f5c298816b1042))))) (q (q (q (q (w 0x1eac3e68ce715ce 0x2f8a680cf570fea 0xf1c4354be380ca 0x28c791c46508c6) (w 0x3b342468f229eb3 0x2fc441c87fd010a 0x1dac08b813912da 0x1fd43e687ab0b6e)) (q (w 0x692766c53106c6 0x134c276838509d2 0x260c2878c391b06 0x3c8e0358139036e) (w 0x2c495881d107e 0x252c79188189eb7 0xd8c7ad8ecd1246 0x166c00a8b070a62))) (q (q (w 0x34047ab800b0c22 0x3b360508d929247 0x80c791c2af0019 0x20e4042829d0532) (w 0x3d6e08b813912da 0xf645168ac31e45 0x144c26983a5075a 0x2c1c2988f5b0a1e)) (q (w 0x369c7ab800b0c22 0x1a7c6808923049e 0x340651e8be89247 0x2fa43a885650969) (w 0x30b407282d50e32 0x1fd43e683670c9a 0x1cdc5ab85b70cce 0x13dc488831112de)))) (q (q (q (w 0x1a7c491890d1eae 0x2b9c28f8eda896b 0x3672491c59b147a 0x12b46f64edb9e5a) (w 0x12d476d8f549bdb 0xe4414f8a309e47 0x144c25f8887910e 0x3c7c19b813b0a1e)) (q (w 0x4ec618820319b6 0x18447918f551b3a 0x3cca518c69f096a 0x199c5ab86870bda) (w 0x25bc39b87f512b6 0x19342f682c09e47 0x199c5ab85650d0e 0xd9c1888ae7172a))) (q (q (w 0x16dc06c890911b2 0x1cdc3fa87cd12b6 0x24345878a9312de 0x23dc6f9876a8583) (w 0x1f34160851f19b2 0x24442db87f50f56 0x28c425a8877121a 0x147c58342c18d3e)) (q (w 0xb04518c1ab096b 0x3d240bb882a99b3 0x1fd44ad813915fe 0x25dc234896f0e6e) (w 0x2c3088a031eaf 0x3d6c7a38a029eb7 0x2c4b386c519b2 0xf7c57e4f5b8582)))))) (q (q (q (q (q (w 0x14142818885077e 0x3d7660f8933183e 0x26726aecd5d0a1d 0x2344442809f813e) (w 0x259c3bf86c51ea6 0x15642ab87f50f9a 0x3d4e13d804515ce 0x3d4c43e809f1199)) (q (w 0x156457b8e871eba 0x1b143bf895b0aae 0x259c3fa8ae712ee 0x6ac28f827b008a) (w 0x2f8c70a8298813f 0x11a47ab8d5d0156 0x2bde04f800b12ee 0x1eac2ea86851c31))) (q (q (w 0xd245334f538fea 0x23340bb8b2a94cf 0x303c1d881f11ea6 0x1b1457b8f470a26) (w 0xb0404f800b12ce 0x219a04fcf5b0c22 0x2bde0e581cd165e 0x260a7a9c1770d99)) (q (w 0x28c47a38f430cc2 0xb044b386c5013e 0x271c460409f960e 0x12945768aeb07f6) (w 0x230c09c84690a1e 0x156c5838dcd12ea 0x3d1c7a949c78b36 0x2c1c2ad89670d8a)))) (q (q (q (w 0x27c4e384b50356 0xacc792409f8582 0x271e62f8d9c896b 0x28c6583851f0356) (w 0xe8c1d584331581 0x221a6e6cb8108be 0x3cf46d585bd066e 0x3d0c28984bf01ee)) (q (w 0x33646ce813b160e 0x28c4308809f0582 0x2d0204fc2c1013e 0x2d5c34386a904c2) (w 0x1cdc2b286670fde 0x108c4b787e50fb2 0xa52443c97715ce 0x39aa518c2b30406))) (q (q (w 0x1fbc5ab8be90a5a 0x33664b787371e46 0x14b42b483491d6d 0xe3435482610a52) (w 0x1fbc4438b5717d2 0x1cdc43a88d90cce 0x2444486896f0fca 0x1d447414f25813e)) (q (w 0x15945ab8c6d1e66 0x147c4bb8ae70fde 0x259c3bf896f0e6e 0x190443a890911b2) (w 0x3adc1ef85d48ea3 0x2d0643a88d91682 0x2d041538f411021 0xa7c2348d3103e2))))) (q (q (q (q (w 0x3a0c4c788769d07 0x2d8c19b83491066 0x15a42b28b57071a 0x1fbc39b87ab147a) (w 0x25bc3fa8ae712ee 0x1d4400a898f8b36 0x1d4648681ab0a3e 0xa8c5a3827d1681)) (q (w 0x2d5c2b2838d0542 0x25bc39b89090fde 0x1abc36387f50f56 0xc4457389770846) (w 0x1aaa5a0c90d0c82 0xe3463686831be2 0x1f9439b87ef16ae 0x2d045b1c52d12de))) (q (q (w 0x21d448488d9002a 0x26c431c4b41918a 0x144c66d8621097a 0x1a0c7a386a91e86) (w 0x38643f286c5053e 0x25bc4b3898f0fde 0x1d445a089c7096a 0x27c485890d1e4a)) (q (w 0x240a04fc6110582 0x3c1447f88711e46 0x221470542c18a06 0x18e63338ce911c2) (w 0x263e47088851e65 0x26c63438c010d51 0x280a600c6a1013d 0x208c66c4cdb822e)))) (q (q (q (w 0x20ec66cc83f105a 0x1f647438139171a 0x2d5c7354b8d92de 0x1aaa705c87d071e) (w 0x22145b14e6b9e76 0x382a5b1c92911c2 0x192c50c83990b7e 0x14b479d8e6b16c6)) (q (w 0x1f344b787e50e6e 0x2e341604b638fea 0x12944d68a03022e 0x259c3bf80150aa6) (w 0x15544b787d91d0e 0xf744c742c195ce 0x1724343886b0cce 0xb045ab8b8f0bd6))) (q (q (w 0x18444bb8e8708d2 0x27c4b787d90e6e 0x3362160cc01002a 0x280c09c894b106e) (w 0x147c29881ab12f2 0x27c2cd80150582 0x117c31c42c19802 0x26c412c8d4f0b7a)) (q (w 0xd24786863b0c7a 0x1cdc3f7838d053e 0x3a1c4bb84690fca 0x1afa31cc96f0fb2) (w 0x22146fa861d047e 0x199c1ee88d111c2 0x1a1c43583490d4a 0x2e3c2f585c9128a)))))))) (q (q (q (q (q (q (q (w 0x2d5c743863907f6 0x1cdc3ec8a9308d2 0x25bc5878ae712ee 0x118c25d8a708c73) (w 0x3dc5a249458d66 0x300431c82c0931f 0x188451a46398c22 0x3cec3f786a9053e)) (q (w 0x25bc3f28737096a 0x147c0d589791b3a 0x27c60082c10c72 0x26b450142c18c22) (w 0x16dc3408c2c8c73 0x37644a5883f19ae 0x1eac4b386c50b36 0xb02340c5310fea))) (q (q (w 0xfe204fc09f0d3a 0x117a01ec603007a 0x3d2428742c194e2 0x54573851f1d26) (w 0x252e0b1817f19ce 0x3c9a4d6cb0710ed 0x26b64d68a0382f6 0x26b428f8dfd1245)) (q (w 0x2442491c09f1db6 0x135461789ad9a02 0x248c005817f1296 0x6aa491c09f0b36) (w 0x252e28f8f431e8e 0x23644868f231221 0x25bc3ec8b071d0e 0x6ac7a38638968b)))) (q (q (q (w 0x1b145a2851f1296 0x248c00a8af712ce 0x3c9a491c09f02c6 0x34024a5c09f02fe) (w 0x166c7aa891113a6 0x280c6ce49d386ce 0x252e04f894b13a6 0x2c0308e15175d)) (q (w 0x248e491809f1407 0x248c4e98f450a1d 0x252c298851f013e 0x166c3eb89ac9247) (w 0x135479c817f19ce 0x252c298892301ea 0x248e351809f02c6 0x1e443b7856d17d1))) (q (q (w 0x1e460c18185030e 0x166c58e8241163d 0x35342348ab09297 0x252c00a8ecd12ee) (w 0x252e0b180610302 0x1cd43ad81c7110d 0x199c4d841c78ede 0xa7c111825b1352)) (q (w 0x1fbc58f838d05e6 0x1f942348e870e5a 0x2c744bb87370fb2 0x3640be859b12de) (w 0x58c188894b038e 0x305c08941c78f22 0x3b345d781c3053e 0x12943408b63002a))))) (q (q (q (q (w 0x25bc7a487371e86 0x166c28f81ab02c6 0x6ac4bc818100c2 0x390c19841138a3e) (w 0x44c7a281d503a2 0x147c29881ab12f2 0x18444918791038e 0x16c3594113813e)) (q (w 0x1a7c08941c780c6 0x147c58387508663 0x1a0619881130356 0x44c1988b071681) (w 0x1b362ad86cc8e6b 0x58c35786e91e8e 0x44c5a08681013e 0x3672198c7350662))) (q (q (w 0xcc4340809f1406 0x1a74089868118be 0x16dc6b9409f8226 0xcc624689968227) (w 0x2292340c48d08c9 0x12c475d47359916 0x23d404283308ea3 0x1dfc5f8896d0a0e)) (q (w 0xfc43f5433192ce 0x28c3598465019e 0x145c50043f1891a 0x377c3fc8eb307fa) (w 0x4a435883f111ea 0x21040db8331024a 0x222448284ad0a72 0x24ec022892d11c6)))) (q (q (q (w 0x39b403589670ece 0x45c71d4331926a 0x3d621f8c8f51aba 0x207c19883f1091a) (w 0x244c497861106c6 0x27c3ca89670d8a 0xd8e74288d28663 0xcc604f83311149)) (q (w 0x38ea1f8c48d1c1d 0x207c1f888f519b6 0x1b1439b86a10e6a 0x1e54308896712de) (w 0xcc6198809f114a 0xcc4452869f06c5 0xcc434e809f1226 0x3cd473d88f48663))) (q (q (w 0x244c1278ecd103e 0x1acc2568c4286c7 0x1f343b583fd920a 0x1fd408b878b0f56) (w 0x2ac2db896b12ce 0x5dc49d8795126a 0x8ec089473591a6 0x2a4c5bb881f1d9a)) (q (w 0x23d44b38b0f0d8a 0xd8c46981770e6a 0xcc43ca89351226 0xd8e04f893b0c22) (w 0x25142348b610aa5 0x1cd620980ab08c6 0x39641de8e130f65 0x88c69881f11302)))))) (q (q (q (q (q (w 0x1fbc70c8b2b053e 0x1a84469873511ea 0xd8c2db87f50f56 0x24bc47188891276) (w 0xcc404f8795126a 0x2ac0e043638c22 0x2ddc766881e8383 0x1e345d286e90476)) (q (w 0x23d40bb859f0806 0x5dc2ad84fb0382 0x184404f88d31226 0xcc41b1869f0d3a) (w 0x24120e0c09f0f2a 0xefc5fc43319d3a 0xbd416a87170006 0x1e2c3e684090ca2))) (q (q (w 0x259c3fa8c2d0efe 0x222418883670b6e 0xff21b1c4ad11c6 0x1b143c58b7d010a) (w 0xd8c4698cad02ee 0x70406c8935120a 0xd8e04f89131276 0x30c40f886fb1301)) (q (w 0x4ec36643fd8276 0xd8c1fe88d302ee 0x244c49a81c11276 0x1f9c1b74363813e) (w 0xff639f8731071a 0x145c3f48c030a0d 0x12b43fc8eb30772 0x263a27dc9670efe)))) (q (q (q (w 0x241409d850f1c86 0x24ec1b188f509f6 0x36449a892d1112 0xd8e04f89130382) (w 0x1a7c4e3833111a5 0x704005809f06c6 0xcc6550810e8383 0xd8e35085970355)) (q (w 0x13ee2c9859911cd 0x2272366c22f0585 0x2b45354735827a 0x166447647918416) (w 0x1fae2cc88ee8fcf 0x4f40038abb181d 0x23c2443c69d06c6 0x8bc79048a58b32))) (q (q (w 0x221a491c29b053a 0x251650988878d42 0x25124a5c5931219 0x221e44384fb0e6a) (w 0x21ba4a2c5931215 0x164c43b49978b32 0x26b62c9890e9353 0x2b424d8c05f08c9)) (q (w 0x1a744d649c78ce6 0x63425e850e93a7 0x4e41b28e749407 0x2a8644381dd03c2) (w 0x6fa55dc5931221 0x16644794af78302 0x2cae5dc8c40963b 0x1f2635387c91431))))) (q (q (q (q (w 0x115c2a98af71541 0x12ec287850b0272 0x16a4245836312f2 0x249c0c6810f0b5a) (w 0xeba550c10f0b52 0x142c1e38af7924e 0x43c2b985710a92 0x2a8645283631542)) (q (w 0x154c0df81810ee9 0x143c285813908ae 0xcc4245818d0976 0xd8c2d489790b9a) (w 0xcc65508887021e 0x28340c68d511595 0x17345104b41821e 0x15242a68b410a16))) (q (q (w 0x221c08783310ae2 0x34b2198caa113a6 0x2b2c2d48a218a92 0x1f9c59583a51852) (w 0x43c550833113ce 0x35ea198c9ad13a6 0x284c5b68b851942 0xcc40878489110e)) (q (w 0x21ac2e48b8e93a7 0x2e142e4887e90d7 0xf1c560843d10ff 0x17241d74aa19b9a) (w 0x15c42a68b851572 0x12245518b2b8ae6 0x2d064e98331021e 0x28c00682b71db1)))) (q (q (q (w 0x2be41a881bf1352 0x143c34a813b0272 0x2e042c284e909de 0x17fc6348601137e) (w 0x12244438aa31606 0x2d9a57cc945021e 0x2fc02081bf06ae 0x30fc5a184630c76)) (q (w 0x17fc6348af90752 0x12245508b030c02 0x2d04443894513a6 0x43c1988aa3137e) (w 0x17242e5863493a7 0x2d064e989e695f3 0x43a5a2c5991181 0x34b45814b618b52))) (q (q (w 0x1f9c27d8b610a92 0x2d8e5a089d30662 0xb325b3c3ef07b1 0x274c3f384fb1772) (w 0xcc45b184951682 0xd8c5094331821e 0x325c0eb899e86c7 0x17c4e9c3cf1136)) (q (w 0x278c1e78b4188ca 0x2d8e1b18331110e 0xf345bec5490a15 0x2d842b98571075e) (w 0xd8c198810f0fce 0x2d8e5b184fb16c6 0x15c42d6849b037d 0xebc25d850f0272))))))) (q (q (q (q (q (q (w 0x1f9c4f3848f092a 0x2d8c087848909f6 0x2fe62cc880c971b 0x285c5088d3518b5) (w 0x2d142a9805f00ca 0xcc45c686a10302 0x279c4bc89970976 0x1f9c24a83af0ae2)) (q (w 0x2fe427d8887091e 0x2d8c08784890936 0x6324cbc8a5110f 0x43c5b88a118976) (w 0xcc42e78a2316c6 0x3b4434a4b8d932e 0x144c2dc8b711c1a 0x221c1e78b8d1dd2))) (q (q (w 0xd8e1b189970662 0x634443c4bd16e1 0x265c19885cf1446 0x394c1b1810f16c6) (w 0x2d24740433186c6 0xcc42cc88aa86c7 0x2c076868e8b33 0xcfc4dd8a1c8d1f)) (q (w 0x1a3c09f815106d2 0x12ec3a1850f022e 0x1f9c4f3833117ee 0x2ee4087848f0b32) (w 0x43c24a85ad059a 0x2d8445287e713ce 0x123e58e86a1168a 0x1662347ca490d51)))) (q (q (q (w 0x165c0d44599867e 0x2b8436f81ac932f 0x1bd41c782cf0e6e 0x7dc0a741ad8662) (w 0x2a9449888b9067e 0x115c2a985771876 0x143c285811708b6 0x1a8419884bb0e86)) (q (w 0x123c2d4848b1546 0x249c0c6414f821e 0x16e470685a9029e 0x24e4087848f1546) (w 0x53e087848f1546 0x2a9446781ad126d 0x154c0b185771876 0x142c08b845b08ae))) (q (q (w 0x12ec3a18b710a1e 0xcc40a785cd031a 0x16a42458aa30d42 0x1a844cb810f091e) (w 0x165c456414f8662 0x165c6b841ad8662 0xcc42c988ae88af 0x13ec551810e891f)) (q (w 0x53e0a789ad029e 0x4fa2bbc5931189 0x2a8c4d6459382a2 0x6b619f81ac8b2f) (w 0x274a0a7c69d029d 0x1bd64f18729081e 0x53c27d8597021d 0x287461388a4829f))))) (q (q (q (q (w 0x341c45245978b32 0x34b45c24599821e 0x1d0e087814f0ae6 0x1f6434485eb1829) (w 0x1f443f886210e82 0x1d0c2528a190f92 0x53c3338555114a 0x15c41d785990fd6)) (q (w 0x43c0a785730fce 0x2b2c2fd8a208b33 0x165c58e8599143a 0x15cc3f38571075e) (w 0x43a2cbc14f021e 0xf1c2a345999656 0x15cc2cc8927075e 0x43c0a785970ae2))) (q (q (w 0xfb45be45478d3a 0x53c2b88573075e 0x165e2a387e7021e 0x1666244892713c1) (w 0x151c0a78597021e 0x15540d68a4a8a8f 0x6b62a3814f08ae 0x309c302854d18b9)) (q (w 0x6b450f8acb0bf6 0x28342b88573075e 0x151c08789e7029e 0x10c439441ad8d3a) (w 0x1224550845793c6 0x13ec509814f021e 0x6b44d681ad128a 0xa346cf89a88a8f)))) (q (q (q (w 0x15dc1438b9b0156 0x143c65582cf0626 0x21414f870d14b2 0x18ec3d887a9094a) (w 0xc042e88c9308c6 0x19ec1d88431087a 0x30d42778bd1075e 0x123c19b86950cca)) (q (w 0x2aec2db84fb1312 0x284c2a38c230bd6 0x15ce0a781ad128a 0x21421e8a5b050d) (w 0x10042748463075e 0x1c9c18f81170a1e 0x7dc2e987b10e1a 0x123c4a284fb029e))) (q (q (w 0x3cda2bbc1ad1426 0x1040df813306b2 0x26a431d800f056a 0xcc450d87bf0c5a) (w 0x2514634814f0b62 0x43c2a384fb1312 0x165e5cd81ad1426 0x16dc30085730aee)) (q (w 0x32042f5894b1576 0x1bd40a789451846 0x284c27d85471312 0x2b422b9c331035a) (w 0x25142b985779b1e 0x151c4c486f5029e 0x15ce0d68a1309f6 0x21414f87090b2d)))))) (q (q (q (q (q (w 0x2b54231863b0762 0x252c2478431087a 0x2c0c64085eb0c02 0x262437a814f128a) (w 0x284c27d8547021e 0xba2247c331035a 0x53c19884bd09de 0xba60d68a130a8e)) (q (w 0xba41d7848f1359 0x262437a85bb0ae6 0x6b44a28a1309f6 0x123e0dc8cf485d3) (w 0x2aac2478989027d 0x16c41748bdb18c6 0x43c27d814f0662 0x2b42174c1ad1426))) (q (q (w 0x63427484ef16e2 0x151c17484890906 0x6b450984fb128a 0x26aa087c10f029e) (w 0x1994525414f8592 0x6b634c8691066e 0x34fa174caf91659 0x17d42f183318452)) (q (w 0x12f459d448f9636 0x198a2a3cae309f7 0x16b22b9c4e909de 0x93c63c459798ce) (w 0x1c2620c84668deb 0x442394c3ed0a15 0x9045d2474381d6 0x203440888090806)))) (q (q (q (w 0xa7c14c8015054a 0x3b0c58f47a9821e 0xa7c14c8015119e 0x43c4b747b1821e) (w 0x1d8e3b1859e8f7f 0x21da3e4c8c51182 0x26da3f3c86f15d6 0x19c14f83910476)) (q (w 0x2d0c21f84310c76 0x293c1c847eb8b4e 0x15cc69882c5053e 0x13a428585d90b7a) (w 0x34e430687eb0b0a 0x169c57c8b0319ea 0x1fc64b4859e8fd7 0x270a452c26f0585))) (q (q (w 0x243a4a2c3710e56 0x43c502894b8a82 0x26a66a58c96932f 0x16142f48b431581) (w 0x33d428584e90cba 0xbdc525465d95f2 0x4cc33285551357 0x1424331867d03c2)) (q (w 0x33d41ec85d90ae6 0xd042d38af91606 0x2c0c4d4865d0062 0x1f9a2ecc5a715f2) (w 0x16145a18ac117de 0x143c25284cb09d2 0x197657c8cf50aaa 0x197233ecd4f0c75))))) (q (q (q (q (w 0x1fba2ecc5a70bb2 0x1f9e14f865d821e 0x151c2c28b430c76 0x17662d38cf50bb2) (w 0x4cc33186651355 0x132c2ef850f0682 0x325c55e81d107b2 0x1a7c67a855514d6)) (q (w 0x24e43d887d48fdf 0x95c0878dbf1172 0x95e2ec869f0fde 0x23144608bab1095) (w 0x1bba3f7c10f0f63 0x96c2e287730446 0x137425b838f16f2 0x3940e6838d0d56))) (q (q (w 0x265c39b836f06e2 0x1b8436f89d913fa 0x26ae6df8dc109bb 0x43c34f87ef0c82) (w 0xb40148512935b 0x270e04289ac936f 0x155427b87ef04ae 0x315212bc5d90d3e)) (q (w 0xcf44a247ef8482 0x2a940de883d1d86 0x32c46df88b90fde 0x1fbe0d689a914d6) (w 0x43c6df8af31ded 0x1fbe34f87ee9353 0x2144d5c10f1355 0x233c32084f70fde)))) (q (q (q (w 0x1a7c2aa85d904ae 0xe3c11d87a884af 0x1b7c4ec873706e2 0x2ddc73845d98dc2) (w 0x32bc00a87eb1d5e 0x62c2aa85d91b82 0x62e0878dbf0d3e 0x1ea611d87df0b09)) (q (w 0xbdc67c894509d2 0x1a7c6df818b037a 0x1cdc5c9418b8016 0x370437086df13fa) (w 0x15540c58085021e 0x164c34a418b8b4e 0x2cec1ec86550a26 0x1ec22c9caf904c6))) (q (q (w 0x169c67a85930316 0x95c00580050d3e 0x244738418b821e 0x265c39c838d1d5e) (w 0x3bdc08b850f094a 0x1ec60878dbf0bb2 0xe3425289970e71 0x1ec40de82f719f2)) (q (w 0x36fc34f84f7135a 0x1cc43c5894a8e73 0x1ce2398c10f06e2 0x13dc4e1800b0aaa) (w 0x29f439847398aaa 0x143c28984a51a96 0x32bc77b8015022e 0x17660878dbf0bb2))))))))) (q (q (q (q (q (q (q (q (w 0x129427487a90e61 0x17640de8cf90e63 0x155427b89ab035a 0x1ce4005869f0c82) (w 0x13dc4d580851b7e 0x62c46786410aaa 0xcd20c5c69f04ae 0x143c28986610b7a)) (q (w 0x21bc6e3887684af 0xcd22dec117027a 0x218433085d9957a 0x16f662f85bd0a1e) (w 0x6fa39cc2411961 0x26a411d87391d9a 0x16f412b81170272 0x144c0f58c2a8e73))) (q (q (w 0x30cc30083d9001a 0x2c0c002854704c6 0x1ce42a3c5a715f2 0x169c67a8af91606) (w 0x1ce62aa818b0b7a 0x3bdc08b87310a1d 0x13dc4d5808509ba 0x36fc34f86410aaa)) (q (w 0x1ce42aa85bd021e 0x2f9c12b47318316 0x4f42ec4739821e 0x151c59d88690cc2) (w 0x169c581873904c6 0x233c34f88cb18be 0x5ac580878d0dd2 0x1cc446288c11096)))) (q (q (q (w 0x33d434f85550316 0x151e12089a88317 0x2c453585df0ae5 0x5822b9c69f0682) (w 0xa7c19b8c831c8a 0x8ec39b838f071a 0x33e477b89a90dbe 0x151c00a85730016)) (q (w 0x2b641d68ac909e2 0x126c28781171676 0x33b4274850b19ea 0x13c6087818b0b62) (w 0x43c6df84dd1ded 0x13dc2aa8641022e 0x33b4274850f09e2 0x5ac3e444dd8316))) (q (q (w 0x2e42278c8c51096 0x8ec10682950e6e 0x3bdc4d480150dbe 0x1a7c23484f10a8e) (w 0x45c27884dd021e 0x2cec285850f0762 0x16c4676846909d2 0x1a7c2aa8cf50316)) (q (w 0x23b40bb87f08317 0x204226ec2cd1216 0x43c4b5896d0122 0x1502278c10f1e56) (w 0x13c22a3c10f02ee 0x2c0c6338a87022e 0x15ce2d381bb15f2 0x16c226ec10f09b9))))) (q (q (q (q (w 0x15ec2aa84dd0ae6 0x1ba45bb881a89bb 0x143c25285470f1a 0x243c0bb8dc7022e) (w 0x15540dd857391e2 0x176634f818b09ba 0x16c42b989270921 0x13742bd85550bb2)) (q (w 0x202226ec69f0316 0x2c0c0dd8a87112e 0x319c2bd82cd1396 0x2304467810f1196) (w 0x62e34f818b09ba 0xabc3e982f11b71 0x227c00a852f0a56 0x18ec525829f084e))) (q (q (w 0x107421b843d066e 0x13a432a857f0d2a 0x6b43cc86011a5a 0x239c41788a111ea) (w 0x19042aa88e911aa 0x18ea0d6c10f0316 0x1e34310874117c2 0x109e087853f0d92)) (q (w 0x1cdc3f28ba30715 0x100c21344dd92de 0x27545e78cde884f 0x15ce08784030ec2) (w 0x239c0bb85550fad 0xd5c12b457b821e 0x13722ecc1391de2 0x1f5a26ec10f0dce)))) (q (q (q (w 0x20422efc10f02ee 0x43c2ef89071c4e 0x19860c585550af6 0x137626e82f71c31) (w 0x22bc486809d13e5 0x18ec658829f15d6 0x26dc21e82551b26 0x164c2bf81eb000a)) (q (w 0x34b425284cb09d2 0x6dc26e82630bfe 0x19842c0869f0aaa 0x2be4581818b0af6) (w 0x35e40674593821e 0x37a474b818f00b6 0x10fc1ae83050606 0x13a432a857f0d2a))) (q (q (w 0x98c3008d2d0996 0x160434f855509ba 0x2be4581818b0cc2 0xcfc70c418f8b26) (w 0x177c48388af1226 0xd642138ec8887f 0x19540f58695066e 0x180469684a509d2)) (q (w 0x15ec0c7843f04c6 0x19842aa8af91606 0x38fc473418f8316 0x25d4483442791d2) (w 0x143c08b84271b8e 0x11a421b857f09d2 0x43c0c58555031e 0x109e0bb8762831f)))))) (q (q (q (q (q (w 0x20ca21fc4e903d5 0x137648389131142 0x176412b81171b8e 0x10fc0064257821e) (w 0x98c3008c331a5a 0x15542de81ad04ae 0x63c57c8b030bb2 0x137212bc18b0cc2)) (q (w 0x109c0d64263821e 0xec409c8b5104c6 0x13bc285850f1676 0x10dc24c857f09d2) (w 0x15540c7825708d2 0x2d520c7c6610316 0x243a0d6c10f0ae6 0x63e0c785550bbe))) (q (q (w 0x1f5c26c81711535 0x190427b8aeb15ce 0x6b4235846f021e 0x232446088c50aaa) (w 0x1a7c0c7818b118e 0x63e08789688317 0x39a448741ad8b3e 0x378c08e894884af)) (q (w 0x19d45a84263821e 0x10fe0878c06884f 0x137608781f71969 0x43c23989cd16ed) (w 0x15ee21b8b268ae7 0x151e0bb888f0a8d 0x35fa2bfc601186d 0x1734568459386ae)))) (q (q (q (w 0x176619e8b468b7b 0xa6a2efc4971ca9 0x4cc0ac4655856a 0xd1435c466181fa) (w 0x1cc60bb836e8d93 0x2e8239cc10f1741 0x20ca3b1c10f05ee 0x1ebc426478d8696)) (q (w 0x43c73c87928f53 0x20640fb88068f27 0x1f260f18eec8f63 0x31c2385c10f0e15) (w 0x43c76e47d7841e 0xadc15c8cc08fd7 0x1fc62948a9a8fdf 0x223e035807704a5))) (q (q (w 0x143c28984a50f11 0x81470f4789821e 0xf5410785e8912f 0x43c2018454913f) (w 0x232e12781d29143 0x22e2476c4e91675 0x16f24a4c93103ee 0x244404494b89de)) (q (w 0x1fd608787f492d3 0x2ba23eac10f0fa9 0x23b468c496f821e 0x23d2476c18b1676) (w 0x3034633499799d2 0xa7c04282929353 0x1c9c1c881b3063e 0x26ae08787410dd2))))) (q (q (q (q (w 0xcd45d3813b03a5 0xcdc1628a50935b 0x270e1068723066a 0x6ca0d7c10f035d) (w 0x43c28041b3821e 0x168608785a08a03 0x6d20d8c10f0361 0x43c2a141b5821e)) (q (w 0x150608785408a87 0x168a29fc10f0a7d 0x43c28245a3821e 0x141e08785068a0b) (w 0x1512281c10f0a05 0x43c2284545821e 0x114e087845288a3 0x1152227c10f089d))) (q (q (w 0x43c4b64455821e 0x27360878a2e92db 0x27ba4acc10f12b1 0x43c57249d5821e) (w 0x279e0878b0893c3 0x1aba4f7c10f141d 0x43c58746af821e 0x259e0878966941b)) (q (w 0x2f323fbc10f0fed 0x43c5974a0f821e 0x7f608781fc9427 0x2e7250cc10f1621) (w 0x43c10f4a1d821e 0x1e660878798843f 0x2eda00ac10f0029 0x43c4bb4a1f821e)))) (q (q (q (w 0x28860878a9892ef 0x26020f3c10f03cd 0x43c6164981821e 0x25d60878974945f) (w 0x2c8a527c10f19c1 0x43c6e04a51821e 0x29f60878be894b7 0x38ca396c10f0e59)) (q (w 0x43c72f4a99821e 0x2aee0878e649543 0x27ca55ec10f1cf9 0x43c53149f3821e) (w 0x2b260878e9094c7 0x2932565c10f163d 0x43c4de4a4d821e 0x2b460878b12937b))) (q (q (w 0x3a124a8c10f12a1 0x43c29c4ad5821e 0x1436087850c8a73 0x26ca572c10f1ca1) (w 0x43c77349b3821e 0x2ba60878ca495cf 0x3c0a4cac10f1329 0x43c77b4b01821e)) (q (w 0x2c3e0878ede9613 0x3452588c10f19d5 0x43c2d24b13821e 0x2c6e0878e7e8b4b) (w 0x2ea258ec10f1dd5 0x43c04f4b1f821e 0x2c8e0878e2a813f 0x25aa308c10f0c21))))))) (q (q (q (q (q (q (w 0x43c71d496b821e 0x43e08781c0964f 0x259a0e0c02919a9 0x63c4414b2b9d1e) (w 0x2cf42198bac965f 0x23b25a2c4890c76 0xa6400a48ed9566 0x2d5604280931693)) (q (w 0x365a5b0c77f0a09 0x9044c94b638066 0x2e3614d801496fb 0x347c59e80051589) (w 0x27b64f685069737 0x16a25cec02b042d 0x2c414d4ba19566 0x15025d1c2171a62))) (q (q (w 0xa622a0c6e1140a 0x1ea25d2c2951c92 0x1ea647288e7095a 0x2ea60d789531ba5) (w 0x2eae5fb857b0b09 0x39625d6c08f101d 0x2440d94bb783e2 0x2f3e04781b2979b)) (q (w 0x168a5f3cf0f08a5 0xc1c6c3496592ca 0x67a5f4cb511376 0x15d44d44bf980d6) (w 0x14ac297874e9353 0xd76183835c8a5f 0xcc62fa833119f9 0x2674600c9470719)))) (q (q (q (w 0x301e40280149807 0x30361a88d2b0d29 0xab43eb85b91995 0x8441e98c98855b) (w 0x2b1e5638dee8faf 0x30561c789470361 0x28c2324c2b82d2 0x30be35088d0985b)) (q (w 0xb746d54c359222 0x28ce09d8a32986f 0x1d261dc09d08a5 0x15642d140758c4e) (w 0x4ec3b74c4388d6 0x1276217849c98b7 0x182a62dc13d18b5 0x9dc0d24a87950e))) (q (q (w 0x32060b481b098e3 0xb5a649c1190d79 0x34ac70b4c99845e 0x2c0a04ca586a2) (w 0x1e5c4b14cb1800a 0x38c3a24cb58dbe 0x13245854cd589b6 0x7402786bc99af)) (q (w 0x6c4143828501b6 0x27436f8961164e 0x2dcc1388afa850b 0x33663a0838e84e3) (w 0x336e3a0870d1d11 0x1a641f78b590665 0x1aba670c3570a26 0x27f45064ce78dd2))))) (q (q (q (q (w 0x33ae0058d6299d3 0x2442676c7271bc1 0x9045094cf5960e 0x1b8c3908de09427) (w 0x34060508e2e99f3 0x345660480ab03a9 0x19a695c2911489 0x742041c4630106)) (q (w 0xccc197820b05c6 0x354610685e89a9b 0x9c26b1c0331489 0x45407c4d7b8912) (w 0x12b44b74115899a 0x363e3bf81449aff 0x15126cbc4ad0a89 0x25fc5e547878f0e))) (q (q (w 0x1da437481b09b3b 0x340048d6a9b3f 0x106478882529ad7 0x36da132c26517c6) (w 0x526e0c35b06b2 0xb3c4674dd3852a 0x1a6e1ac869a9bb3 0x377e40387d5103d)) (q (w 0x382e5a88d2d0d21 0x114268ccd190999 0x17fc31e4d9f9b3e 0x2fce3df8bf29c1f) (w 0x229a70ac08f0361 0x387e4d088cd13e6 0x17440fb85b71175 0x2145354e278baa)))) (q (q (q (w 0x38ce25685069c57 0x2fca71dc1631431 0x2144b64e43866e 0x25d45148a189c8b) (w 0x2c245d488c49c93 0x1c2600287089613 0x1fd25d4cc4d0066 0x4743e14e518f9a)) (q (w 0x27a64f48de08f87 0x394e5a683ed0bc1 0x194272ac77f12cd 0x1dfc2834e5f9ca2) (w 0x39a60958a189ccb 0x2832735c40308a1 0x1024746464f8c9e 0x28142b0855f0a8a))) (q (q (w 0x283457583bb0766 0x28ba1d9c4030fd2 0x187a1ddc5c50b7e 0xeca736c1cb039e) (w 0x12b43f483bb0726 0x100c5068a931cda 0x6d422685068767 0x27243fb43bb8a8a)) (q (w 0x39f6246863a9cdb 0xe0273fc3370e71 0xc1417d819d111e 0x314e6298d7c911f) (w 0x165a569cad30fed 0x156c2d045979396 0x240427080d69afb 0x65c01481589d03)))))) (q (q (q (q (q (w 0x3a0e01b80d701aa 0x45c0148e950b19 0x168c0428e949d0b 0x1cfc36f879d0362) (w 0x57c19b83910e6e 0x58c0cb855b1d0a 0x37f401b818311ee 0xe444a381ae9d0b)) (q (w 0x5840ac8337022e 0x37f401b81631d0a 0x23f478088f90356 0x3a2660e89009d0b) (w 0x4240cb8e8d81ae 0xa7c6fe803711fa 0x11a42ad858c832f 0x65c0ac8e83022e))) (q (q (w 0x23dc0b18e85053e 0x6ac6fe80370306 0x60e47e8f0111f2 0x3c020cbc3851d59) (w 0x6dc0c1458d91fa 0x45c60081b29d07 0x2140b08159066e 0x1ac1178e8c9d0b)) (q (w 0x23f40a381dd02be 0xe474280fd0212 0xfe47184e8f836e 0x8bc11b8e8901ae) (w 0x3a3c014802d02be 0x6dc47e8e850212 0x17e431e4e318072 0x1e424980d69d0b)))) (q (q (q (w 0x2c9c49180149d1f 0x5840ac822b022e 0x42447287a10dd2 0x11a460e848d12c6) (w 0x23f448084e101aa 0x7942c688f9036e 0x138671881a90072 0x38436a86bd1d55)) (q (w 0xc7c2d180190092 0x1e740d981af063a 0x1cdc39f86df0e3a 0x14b42948469071a) (w 0x8bc08b890501aa 0x5840ac833706b6 0x22b446b887111f6 0x23e40db819106ce))) (q (q (w 0x38c40d480390b1a 0x23f4744435b89c2 0xfe2270c35b0212 0x57c0ee83af0062) (w 0x8bc119806b00f2 0x3f427080d5019e 0x23f4718835b0212 0x1f521adc039036e)) (q (w 0x241467f84e1853e 0x21cc0838d4102b2 0xd6c45680371c5e 0x2fb2718c1b70352) (w 0x54c4b98bf308d2 0xb8407c830f066e 0x1ac27784e91382 0x41c0d0819d1bd2))))) (q (q (q (q (w 0x1a8471788f710e6 0xd6c0cb858d11f2 0x38c40db81830352 0x1dc74480ce82a7) (w 0x23f4084810710e6 0x223c4394bed836e 0x6dc0ce815b00ee 0x9344e0488f832e)) (q (w 0x2fb46628873006e 0x65c44780fd020e 0x6dc0a9818306b6 0x3f4629488f8352) (w 0x23942328031028e 0x11a4447811717e2 0x60c35088f712e6 0x23e40db8153112a))) (q (q (w 0x6a41ad81970b1a 0x35044fa838c82a7 0x67403b80bb10e6 0x51c36f80fd0e6e) (w 0x45c01481b31bfa 0x6a41ad8197036e 0x5620c1c153010a 0x65c0db819d0176)) (q (w 0x60c0a981a906b6 0x223e2348e808307 0x1e8466c829f1d19 0x23f401b888f0b46) (w 0x270402e8cc4911f 0x1dc0d18555111e 0x42407e810710e6 0x65c0a98e830306)))) (q (q (q (w 0x6dc2c688f906b6 0xc0c6b341538352 0x1a441ae86988307 0xd6e3e087f6832f) (w 0xd7614c8b9d0529 0x23da2c6c97f0fed 0x1034644488f8d42 0x27064c6846308ca)) (q (w 0xe32176c0f705d9 0xec44c04b9d8e82 0x314e1078c0897db 0x20c2644c6651955) (w 0x17920a9c1531bc6 0x179614d863d08b6 0x21cc71085f9040a 0x92422d829890e7))) (q (q (w 0x1784710887315f6 0x2412439c9050bea 0x21cc5de4d4196a2 0x26ec4828307184e) (w 0x240448281a91a82 0x350627088ac90e7 0x27d44aec95d0d11 0x116c72949f58cfe)) (q (w 0x27d42f5863d0bc2 0x22b427089010532 0x37a60dc85969acf 0x37f666385eb13e9) (w 0x35c46b382491a82 0x21ce48081a910e6 0x24040d482491bf9 0x2e940f18cc69a83)))))))) (q (q (q (q (q (q (q (w 0x13844808d4106ba 0xd72270c873115a 0x6ca6a0c9011a7e 0x174c3268a630632) (w 0x17ac374897f0f9a 0x16dc35787f70fea 0x35041248cc70cba 0x6a448188ad0fce)) (q (w 0x241443988ff1202 0x122447c431989c2 0x11a41da897511ca 0x188c31d86bf0e9e) (w 0x7d431086250d4a 0x1f042e885d30c36 0x16dc3fb85eb12fe 0x350411d8249198e))) (q (q (w 0x235c43888fb0352 0x19b447f8901115a 0x1f9c33389050cd6 0x16e448188730632) (w 0x138619f87388633 0x22b42b68153109d 0x1cdc480849b11f2 0x126c47c89750f7e)) (q (w 0x23da0a9c4691202 0x114447286a10806 0x1d9c0a9880f0126 0x22540d488e512ce) (w 0x23e2049c4690632 0x25d444784890ab6 0x122447c84690352 0x27d2049c9010126)))) (q (q (q (w 0x1f9c31e41539ae2 0x1192049c0931202 0x17ac0a94871973e 0x240404985f5120a) (w 0x240c2c68ebe82a7 0x23fc45680930bd6 0x24e18c889502a6 0x5e20a9c40315a5)) (q (w 0x339c0d8431981c2 0x6a434f809290e7 0xe141c18cc28127 0x223e20185448353) (w 0x225645788ab095a 0x117a456cce90d59 0x3b0c14449f58862 0x5c11f8a5495a7))) (q (q (w 0x28640d883710096 0x28344ec89670d8a 0x145c28e874e94ab 0x1cdc3ec8afe973f) (w 0x33a64ec8a0c95ff 0x259a6a0c56d12e9 0x359e1dc8b6196c2 0x1b226b8c66714a1)) (q (w 0xe3c1c682a70552 0x11d423b8a009bfb 0x38c619a88b89c43 0xfa740c8ed0b51) (w 0x8ac05e802302aa 0x1a641fc85e708ca 0x8e2fd83c90b62 0xcba01fc5b7145d))))) (q (q (q (q (w 0x1d041c6833706ea 0x1dac48041558d5e 0x1fd429387ab0f9a 0xd3c49c8ae7107a) (w 0x3ad41978351066e 0xfe649b89271b06 0xc8c3fd8e511321 0xfe41248381058a)) (q (w 0x80c34f89370b6e 0x5560aa820d1262 0x25bc1d88c571201 0x1dd21fcc9811afe) (w 0xfe20bfc17b02fe 0x7c40c2890f0ac6 0x5fc42c81631262 0x83449b820b02aa))) (q (q (w 0x1f9c14c476b8d3e 0x1dd402d824915cf 0x1dae10581550ed6 0x1a7c2b183f9126d) (w 0x58c4988187121e 0x24e46c48a4a87f3 0x353419b83510d3e 0x1dd40c2890f0ac6)) (q (w 0x7c43b58eb507f2 0x5fc42c8203041a 0xccc0aac20b02aa 0xfe614f8bf282ff) (w 0x5fc3b5c337052a 0x1daa525c155049e 0x3bd23b5c17f02aa 0x2a7c3fa89310f9a)))) (q (q (q (w 0xb1449389230b72 0x292c171877505b6 0x55456b893902fe 0x3ad4124876a9247) (w 0xb6c0bf892306aa 0xd3c1a98eb482ff 0x5540bf83348ed7 0x5fe08b896c82ab)) (q (w 0x292e0aa8923810a 0xa741948e3b0701 0x206a62bc155022e 0x2ac05088f115a2) (w 0x36a43ba8c571ca3 0x5540e08e7f022e 0x3a0e73c8a1898af 0x55408b89270352))) (q (q (w 0x21642b18a7c9d13 0x3a241368eb50706 0x315c1ba832d0406 0x1a7c3508937121e) (w 0x1ce2744c9391cfe 0x3a4641e8e8d8696 0x24e41968341026a 0x3a240aa8e7f049e)) (q (w 0x1dd40988e909d27 0x93c49c8e930416 0x243a744ce8902aa 0x34e434c4e918766) (w 0xa4124832d1b06 0x55449381c1005e 0x3cba0e0ce891cfe 0x19942db8a2f095a)))))) (q (q (q (q (q (w 0xcb410686951262 0x39fc0aa81c10682 0x70634f89371d12 0x3a4e09d813d0ee9) (w 0x55474981c11201 0xc2e18586948383 0x45c1278e510539 0x7020aac1c102aa)) (q (w 0x3ad2515ca4b1456 0x39fc515826d0616 0x315c0aa82031d12 0x187a0aac1c1049e) (w 0x3a2c28241c186b6 0xcfc469435b828a 0x243c0bb88ce9457 0x2ce659c86ae9497))) (q (q (w 0x320a62bc9db1e29 0xe6430c4e518566 0x2c8c40e4e89872a 0x3a5e673899c9d2b) (w 0x268415082a31c99 0x1c343df87370482 0xdba74ec6af0d8e 0x384c5ba4eab834e)) (q (w 0xb1c7558a191506 0xe3a163c6af0d8e 0x88c1c64b758e6e 0x2f962178be49d57) (w 0x26ca682c1b71a09 0x4d46f949b3811e 0x143619e850c9be7 0x2f60ae80bd02b5)))) (q (q (q (w 0x2732756c09d08a9 0x27b44f849cd811e 0x8cc69849ed8256 0x3ace19483250d32) (w 0x3a9275dc9bb02a9 0x3a9634c860b074a 0x28e44454ed1864a 0x3aec7688295055e)) (q (w 0xca419282db1d66 0xabc4454eb3849e 0xb6c51882951d77 0x3b661bd829c9da3) (w 0x23923c9c793121d 0x239c47988ef1bda 0x3b762db89189db7 0x247447c858f120d))) (q (q (w 0x1f345228eda8b1f 0x16e42f48bf10fea 0x36841948117058a 0xb943508031027a) (w 0x5276fc3251e0e 0x36841948edf1db2 0x16b276fcf07064a 0x38ca773cc670376)) (q (w 0x10d40404e338772 0x3ba665589108103 0x3ba40b58cab10b5 0x215c0b5890c9dd3) (w 0x283450c8a591dd2 0xb1434a86651dd3 0xc9417289bb022e 0x2efc6d24eeb8d42))))) (q (q (q (q (w 0x3bac03886951c52 0x1804445837d1a6e 0x28e416d82e50d32 0x1c61948edf064a) (w 0x163e48e8edd0b1d 0x3b7a5dfcefb1235 0x13ac2694da59d66 0x3ace6d280149c53)) (q (w 0x2fc2126c24d04f1 0x1c475988f1022e 0x3bae71486949d67 0x1272688cd111235) (w 0x16dc49b449d87e6 0x156c4d24eed8ba2 0x1fd43d5891b1dda 0x16e44cf4eed8762))) (q (q (w 0x3bd62d48f289de3 0x122c77685a31235 0x4e42858ef508d2 0x1e7434c85eb09ee) (w 0x3ba2776ceeb12ce 0x19942798161036e 0x3bb40a086951882 0x28e400281170aee)) (q (w 0x3bb6047881a9dd3 0x8e43508ee912da 0xb1475282330c0a 0x1a6476f811705c6) (w 0x3acc1728015064a 0x181649180711b4a 0x23c40e84ad1021 0x25b43bf8bad0a0e)))) (q (q (q (w 0x1f9c1264ea592ce 0x1b4033840f0c52 0xdf469b83b11d4a 0x1a842f4888b06f6) (w 0x248c30285fd1de2 0x3b7c19481170b72 0x1a6451c8eb300e2 0x5416d832505ca)) (q (w 0x256c3fa406d9b4a 0x216404e879280e3 0x156c55e424d91e2 0xd4433a8e1685cb) (w 0x18161ab86988bfb 0x76c314ce6112d9 0x73400a89bb124a 0x47c1798223066e))) (q (q (w 0x28e62ee86988f27 0x201455ec9bb1171 0x293419b829f0f26 0x523c9c11f067a) (w 0x24b440281db0c52 0x73414f8793117a 0x29341798223066e 0x18a619e834b023e)) (q (w 0x544028abd1179 0xd2c19e86290542 0x1412314c337053e 0x2adc19947938242) (w 0x18450b81c6956f 0x330c1018dee838f 0x119c2178464957b 0x315e62b89e6885f))))))) (q (q (q (q (q (w 0x31765ac898b18b9 0x2ab610a8ef31559 0x2eb60478d131759 0x1cb24d9c1691365) (w 0xcca4ccca191332 0x12942804d1380da 0x145609d85149a6f 0x1682265c3cf0996)) (q (w 0x147c4b14da58a3e 0x344e689832c9d4b 0x344a759c6010c79 0x2c8276fc20706aa) (w 0x30b45054b218b96 0x8e24180229417 0x139a1d3c3a719b9 0x1c79644e7869e))) (q (q (w 0x33760de8e22985b 0x2b02581caf91605 0x17346114ac195f2 0x271e1d289c695f3) (w 0x71a611c0f70a1d 0x1450541c780b6 0xf61d2803c9417 0xd6a66ac39719a9)) (q (w 0xe5c3a8435b89ee 0x31062e68c408ea3 0x6ca2bbc5cd0aed 0x19fc04f4e23929e) (w 0xeb61d689c6813f 0x71a077c0ef1845 0x126401e41c7800a 0x126609c8ce0807b)))) (q (q (q (w 0x271e04782a51829 0x305636a804913e1 0x1f72611c09d0029 0x10cc20c4ce184ea) (w 0x38d614f8e349dd3 0x28d232cc6590a15 0x220c4894ef584d6 0x390447b4ef790ba)) (q (w 0x20ca720ce6b08a6 0x350477f4efb823e 0x156c4194eff92ee 0x3c0e4b185a30a42) (w 0x22ba782c33d0e71 0x682787c833023a 0xd2c4694387870e 0x8a43e44f119056))) (q (q (w 0x15ac2f142138426 0x8cc64142298bf2 0x5dc460456b98fa 0x5dc4474c7d91ce) (w 0x296c77781b0911f 0x1c00580b09907 0x3c8e23989749e43 0x229a792c4d91535)) (q (w 0xcfc49c4a2b9456 0x5dc5654f279172 0x3cb619f838c9e57 0x32d40d84f2f9226) (w 0x3cce04e88f0996b 0x239a79ac13301f1 0xacc75d4f378ab6 0x3ce61dc85009d77))))) (q (q (q (q (w 0x1eca68acd150539 0x6dc0134f3b8de6 0x141a013c0d301a2 0x23c2392c3210e4a) (w 0x21422a4ecb9d96 0x3ace1598eb29e83 0x1972725c5eb1c95 0x11bc6fa4f45954e)) (q (w 0xaaa7a3c5a112c6 0x26162378df5130a 0x2ae212fc3e504bd 0x26c61e38a711362) (w 0x307a7a4c593037d 0x281454c4c1f9caa 0x1efc5068f2b0fca 0x28243574a9982ee))) (q (q (w 0x395672186989413 0x57e0af830502b1 0x6ba777cdbf1ddd 0x149c57f45418a82) (w 0x3d4e1208aca9e57 0x22ba720ce6d1c81 0x2a9466c4e999d32 0x148c11b85e69eab)) (q (w 0x3c9c1c642098412 0x321c4f888488a47 0x243c6f689308bcf 0xafa793c901126e) (w 0x278a15fc26f019e 0x16824f1c9891682 0xe3c1c685a304be 0x1b7c36e87370f2e)))) (q (q (q (w 0x14742b3425f8dc2 0x62a2b3c5a312c6 0x190461346dd8d3a 0x107c21286189683) (w 0x89c10e85d2884b 0x342421c8afa9eaf 0xebc5388e0e9eb3 0x3d6e2db88cc9c1f)) (q (w 0x17ca7aec51f12ed 0x1d9c22a45f38f72 0x177e2ef8ab29ebf 0x1d1259cc1f11671) (w 0x12ac6b9804f077a 0x115421283df0966 0x39ac57585b70b3e 0x1fdc3e089c90806))) (w 0x3a2c9670f16 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1425454),(17,1121523315909451977),(19,515043206896254627164032450700),(30,8892249488366194991249),(31,63779392774226),(54,1121499123834839191),(56,377),(58,72845898136035275971076235),(64,111611974221965),(65,40047192331988312521137636160897663115),(73,14362787926),(79,1035928528602734689),(94,6789090952341408063631),(102,4543695556892443121413238981492870),(119,14429872275),(135,74961887300266249642098785),(137,13355960679953819361322),(138,329429556983314167756427346892381201023123),(151,118477903405421912725274630),(155,968367938397724810),(161,117659959230615),(162,12618090910408166268998),(167,11437526324480443850790),(169,59379735453738),(170,131953946189999),(175,815239503753166984),(178,15089733908563463725062),(182,118211594543305),(191,1237006),(193,136904768463029),(196,119857237680263),(197,1094496220117393614),(198,1026944424327389391),(199,347),(203,1121523862779265176),(212,68915745429563624255717533),(213,14362820694),(214,50583642431514),(215,19193348118),(216,19193348110),(217,19193315342),(218,157231907782670),(224,6577274922),(227,7896138809287613046923),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,247607957051781782249547120655),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(243,53332219920413),(245,1121528812594897041),(247,194621209362531),(249,2089335797133173826439968242941962),(254,846853145309220565352855535686),(255,10847144907794660253702),(256,10847144912192706764806),(260,8966158060200966676649),(265,8892371075109162901638),(266,1035923583082487942),(267,1035927981128999046),(268,1035927981531652230),(271,1504253408134668358),(272,891425031574011810672575840326),(276,1085497268072366249),(291,10994520702001000833034),(294,1080983771162050607),(296,102266259734699),(297,95669055742090),(298,102266125508746),(299,12766227882770520727611),(303,710607809274381361273001713690),(305,3691200537),(306,8043717278673002700971),(312,1121528813870252205),(321,1288079526509109295),(322,124836680667683414369230882),(329,792729753094307879),(331,792729752825872427),(342,599232802376341099175820443793),(344,824254950418817166),(351,594274089530533616215502471304),(352,8892357580805170086086),(355,16616688732438838410733783525577801734),(358,1085492869623087313),(362,11289668611578937106450),(363,8929061902373466005673),(364,282270278373146871828672757766),(370,53332421566523),(372,9187564032779745878220),(373,1089973376620331187),(374,1089987120515678387),(375,1089973376486105234),(379,136351656902713),(380,1819518574713471015),(389,136901882740917),(396,85232590958001442349342730),(408,1121528813870080169),(416,98416425255046),(422,614054529363309102598229131288),(429,103371201177185291808202822),(430,8486322025807343861928),(432,136351858475160),(433,8929264587446643253417),(436,517946396499173398),(441,1040455772629557383),(451,66497783078335928956305556),(464,14794739153262386675778),(467,1121528813467541680),(470,1121529913986040021),(473,63228026216527),(477,7018560560291902968519433935601686),(480,12027664488512367419398),(481,12027736546106405347334),(482,12027736550504451858438),(501,113652309244507546731610184),(504,1085487920612253835),(508,1450040),(510,1927641255895326746),(512,1026942225236975816),(514,2028466290842674116885172300431366),(516,190221619183627),(517,12175256455500821782538),(530,199018181959757),(531,1121529914053157045),(534,157236001456153),(535,113813212414094),(543,8120967260),(547,1085495067505270953),(551,1504246261309063238),(552,1504246261309063182),(553,1504246261309030414),(554,1504245711217672206),(555,8523391177432659263695),(572,247617025176164644919093821506),(576,65894168840374084862853258),(578,1121528814205788361),(583,9187564043226314096814),(584,1026944424327389329),(588,9187559539076192723097),(590,8855486617253091852491),(591,1044962122311327951),(592,8855450582408893153424),(593,72543814313632103021019278),(602,1085468127255666827),(603,12470512451469814947858),(604,12470512453668838203410),(613,8966158069548157690003),(622,463901001343385614),(624,991287),(625,123709018054801),(627,100617461899411),(632,8043708259924848369686),(637,8966153565948933161160),(640,1540279456911474758),(641,1540279456911474710),(642,1540279456911376406),(643,1540278906820018198),(646,30239925411854),(648,118211594076231),(650,968389381894627475),(652,122408203798455938494070850),(657,175938505408694),(663,123314123386405014953541657),(665,2434136767347830231678982132613144),(667,13356379571894910009359),(668,53332421566489),(670,247614002861602096447494873094),(671,1558296054712647754),(672,414381199000289302),(673,1558296054712582170),(674,1558295504352788506),(675,414381199000559658),(677,133055739748507),(691,1010265461218782103424949829661),(693,1040455770481967273),(697,436899746691629073),(699,9187568551774012547272),(700,1026942225773822109),(701,132505983885488),(703,136905372393641),(704,123160135155868),(705,932353984919879819),(707,7785422939),(708,436896997912944662),(709,12987052816778924777545),(710,359),(711,4908912644209665160180162277818390),(712,50033081147409),(713,1121514516997619865),(714,1288077327485755417),(715,1085492869622661277),(716,1013431426891784399),(719,1558296054712623130),(720,193520556802136),(721,193520556802128),(722,106394622693045905977901153),(732,1982691),(733,1884387),(734,1121530463741853896),(739,124806650757288),(742,2040037),(748,6368958896100904042717911833706521),(751,8412728729038446862481),(754,596757225156504630374375481510),(755,10552357351062059540494),(759,25502318637),(760,1621353597059530792),(761,1837534625711849512),(766,9187573055923462529205),(770,136904768413849),(771,1117024664621465800),(772,1117024664621465768),(773,1080992019110232232),(774,1117020816129196200),(775,1117024664621220008),(776,1117024664419754081),(788,846820805547273054910897397778),(789,16108069036),(790,15906611372),(796,599232500034115663481835536518),(807,63779392602162),(810,1085463728604979342),(811,134702658117778),(812,1103515514604019910),(813,134704335896755),(814,48),(816,7932820613957418115208),(823,123709823328401),(824,584376614251204040031361687691),(828,136355885498580),(829,134706416484532),(830,8892267494516890919078),(832,1085481322938507406),(839,7785513016),(845,1121530463204581529),(855,432),(856,14351864145614343323654),(857,8486466158039661658246),(858,14499438098204019736582),(859,16616688715104353277841031299877453839),(860,14315123789751604543522),(861,14942159955973048975366),(862,15089733908562725388294),(863,15089887040847405711394),(864,1666430276203339874),(865,3481903),(866,3514655),(867,3547451),(868,117270269065076169429549090),(869,2269453),(870,1080965627274166416),(871,3514641),(872,14020615486986320289900),(873,6789217058629136621718),(874,1825580289944514897476308764278790),(875,3318043),(876,3350811),(878,133605495595214),(879,3383583),(882,360331405596770321),(883,1117015865104793657),(884,3547423),(885,14499591230488700059682),(886,1116992773615460380),(887,14794739135668052885538),(888,14499591248083033849922),(889,3187015),(890,69520134529876093897367686),(891,3186983),(893,14429634631),(895,247605539200129040543652315146),(897,163425616307353245215308726278),(898,26391433527334),(899,175933605888142),(900,8043712773423704948871),(901,303),(902,3547439),(904,247603725700719154157431570448),(905,172627285393455),(906,3186995),(909,3350835),(910,3383607),(911,70428415436174596618125454),(912,3449143),(913,1040432681274695830),(914,26297162157928486757777430),(915,3547447),(916,118211594559689),(917,3383611),(918,3959832602),(919,208923920892012),(920,172629432950834),(921,1117012562409168989),(922,118211393020039),(924,56),(926,26391433494542),(928,3547457),(929,954879131560116373),(930,2332732150294574988236856272109582),(931,3219787),(932,14647165200672710262850),(933,3285329),(934,14942313105852063088706),(935,15052993570294320398402),(936,2332724718724998253256490438705158),(939,3318109),(940,788210208669253766),(941,1035908187906162790),(942,12212194965348715659298),(944,3383631),(945,16644489368),(946,50033148420110),(947,3514703),(949,1080965627676819609),(951,1089951383434608754),(952,3187027),(954,131951194357894),(956,3383639),(957,34760011924705551143452694),(958,3449175),(959,3514711),(961,9187564032779745624237),(962,2842945),(963,1292583126337929242),(964,64985297241889629805297678),(965,3514715),(966,981868289771388985),(967,1044962122311065775),(968,7637789816663504404615),(969,12617969311017995788313),(970,1116972981198831736),(972,1121528813869342812),(973,13208413748962376736809),(974,3514721),(975,1396163716999209010),(978,1040455772629491847),(979,1288077327485820945),(980,104580127140965141401460814),(981,3449191),(982,111611974123661),(983,190221619183645),(984,8486322008206566809616),(989,6973711533059362496566),(990,53199119357155448965939336),(991,413),(992,3481963),(993,30239791300633),(994,157236001693722),(995,409871001766641678),(996,132506654736553),(997,8523413684433464967302),(998,3449203),(999,57491443542417847953778846112267059206),(1001,297140974714950986839901093940),(1002,8120623152),(1003,1089998117309702279),(1005,797203662216323101),(1006,15906472108),(1007,68010231737543660301041803),(1008,64685206127272410331078795),(1009,48384350666807),(1011,177),(1012,3357699279667998572614),(1013,414381198798962702),(1015,8892168412026620747834),(1016,20106885878558996460207921833785753618),(1017,14430027799),(1018,420),(1019,424),(1020,4243215057748501389391),(1021,75264561576132708304052391),(1025,1711431086494081075),(1026,1040432681274704047),(1035,810742502202146832),(1042,684627416971264024),(1043,8117553797862142460053),(1058,15101296721),(1059,995415928132460742),(1071,1630356946144419851),(1072,824241204979908742),(1074,819735405792378934),(1076,837749804301860922),(1077,9150670554527931392200),(1079,927821796849270862),(1080,7674777888649905578151),(1081,213006),(1083,981864992377716826),(1085,8265082711149895884847),(1087,9150670554527931400392),(1089,190221619159069),(1091,1094501717474189519),(1093,1026919683100868776),(1094,13208332681419164295238),(1095,1558295504352829499),(1097,116009685147786),(1098,856720401243530424248489656346),(1099,1121523314097250473),(1100,1044962121035997319),(1101,127008023109779),(1102,118211392749703),(1103,1040455773166362759),(1104,1504252308622983182),(1106,1080961228623446157),(1110,884828),(1121,9150593984536695742522),(1125,842269349062525062),(1142,69521647356570215724466376),(1163,1008905284121591904),(1169,1237135),(1182,133605361377478),(1183,196819561537603),(1184,113813011112078),(1185,1612398074985767010),(1186,32439351459866),(1187,2629919),(1188,1080990366620311591),(1189,9187559539076595622088),(1190,4462635249165255837419295248351370),(1191,2351152),(1192,12987624852550708895836),(1193,157236270161942),(1194,932357836364963985),(1195,29058596912),(1196,30789546983438),(1197,3449209),(1198,66528238960696),(1199,1008908577555570715),(1200,3383599),(1201,193520556769360),(1202,157786428899408),(1203,428),(1204,837748700830187535),(1205,6107389974),(1206,180238),(1207,50583642456090),(1208,1338782651207984607975840436797446),(1209,6510305360),(1210,6510313552),(1211,6510280784),(1212,120410953146515),(1213,72538648572195291275821096),(1214,1378133375638200343),(1215,3481959),(1216,63228831383590),(1217,8486326530506415587462),(1218,4549869300210659268309770478504422784538837008),(1219,74962256293719262832951494),(1220,118211460325511),(1221,119860392173706),(1222,1026937277300465809),(1223,116010826260627),(1224,13651707640309671051314),(1225,11142297321521979711530),(1226,211692274780913678),(1227,1117025762320228430),(1228,101167351160858),(1229,108205613165563492789141574),(1230,157236270161934),(1231,1040455773166624934),(1232,1360119526280519694),(1233,7637848342013284106256),(1234,8043712770668483002454),(1235,1013423728900579470),(1236,73148535509391543813988509),(1237,15975668591229508444182),(1238,64986515114354248252702858),(1239,1085481323408703627),(1240,72846193315469501341966475),(1241,2176931999321182937105),(1242,1288082823433101326),(1243,14429577351),(1244,32439351525418),(1245,136905372786872),(1246,3154296849),(1247,132506252337312),(1248,69823878784447326914224270),(1249,8523220017002955890714),(1250,2892097),(1251,3154329617),(1252,3481935),(1253,132506252288160),(1254,216198623187353617),(1255,7248511024),(1256,2621625),(1257,1040449725315235974),(1258,252231819058135054),(1259,15089733922307694616582),(1260,3416379),(1261,2580767),(1262,63777781989405),(1263,1008886590141939808),(1264,66528171720760),(1265,1040449725382910150),(1266,4237277715955412646778460564567175162835099682),(1267,157234122432534),(1268,1445703312900284454),(1269,69823804979453883109982342),(1270,391858252256043022),(1271,950380),(1272,157236001693710),(1273,463901001410535438),(1274,995409880751382726),(1275,1040432131183337622),(1276,9150593984536427307062),(1277,436897547668373521),(1278,3416445),(1279,1121496924475826326),(1280,14315123807345938333762),(1281,73450656270314461604733078),(1282,3416411),(1283,9187527987488173162550),(1284,2040052),(1285,936862535235518603),(1286,416),(1287,8296332496021207130562548075782162),(1288,68917073739273562312286415),(1289,32438948847642),(1290,1044962120432017583),(1291,1040432130981970062),(1292,213014),(1293,8892344067255361183910),(1294,12322888955985366491143),(1295,846849518089030855946956030024),(1296,3959832618),(1297,125908511481958),(1298,127008023109782),(1299,66196252509633430609363084),(1300,1008926173768187931),(1301,1116994974383554617),(1302,932347939015483531),(1303,63779392733266),(1304,1085468127255675049),(1305,118211795673235),(1306,9150670557827942449320),(1307,1035930179346415643),(1308,1121523314164433063),(1309,1040449725315375251),(1310,123159933321309),(1311,1080987070167130256),(1312,1040445877024571527),(1313,172627285368858),(1314,981898531508961418),(1315,968388282986643591),(1316,3121208),(1317,131956026589211),(1318,188022327369750),(1319,100952906816085069752877070),(1320,7785513052),(1321,136905439903956),(1322,247607957310049706232072323090),(1323,247607957051772772851671777286),(1324,3416435),(1325,1288149350664855566),(1326,1360119526213337102),(1327,199025228611682),(1328,26391433527310),(1329,3288653839),(1330,936862532081139847),(1331,175929980952593),(1332,1666398390298755122),(1333,837765749099577482),(1334,136349642858551),(1335,1116994973847191595),(1336,1085492868750647503),(1337,936862535705018507),(1338,208915330392156),(1339,13208332681418425950255),(1340,175929981067312),(1341,29922832695026112912244742),(1342,8121114716),(1343,3959808017),(1344,199025229127778),(1345,30790016974870),(1346,968389381894381715),(1347,8855486620552029077654),(1348,599232499111764944048062873743),(1349,968388282986668167),(1350,103915594293390),(1351,96218677321870),(1352,1414193508872806426),(1353,3416427),(1354,1103514963975757970),(1355,1085481323139809415),(1356,6174761019),(1357,282280555275775397087943393298),(1358,114363102445583),(1359,127008760782983),(1360,3959832623),(1361,132506252443855),(1362,131951059410991),(1363,131953073455153),(1364,101167351906355),(1365,118211393167510),(1366,8486439136440018600103),(1367,1040449725315760270),(1368,114363102093451),(1369,1026944424931451080),(1370,175925551767569),(1371,62871780481835524919836807),(1372,1085485721589465289),(1373,63228831416362),(1374,68915634731086982579347628),(1375,1080963428250878096),(1376,9150670557827942711496),(1377,932341341543014539),(1378,121510666264714),(1379,74960263838165128617181336),(1380,53332421484570),(1381,3959767066),(1382,113648177718838767941517368),(1383,16711614569),(1384,5301780497),(1385,11142914386688873906190),(1386,6107389999),(1387,1094477526070509718),(1388,15101173920),(1389,1085491220019650705),(1390,16712106153),(1391,819734300642893839),(1392,819750799357165583),(1393,1121529914053157077),(1394,63225878470682),(1395,11745443982),(1396,86446239810705910840016943),(1397,50583642456143),(1398,53332421525578),(1399,1020099166066955370944262324253),(1400,127007620407462),(1401,157783878352922),(1402,1080987619922919581),(1403,131955624083656),(1404,136905439903965),(1405,1121528813870252208),(1406,2028466291749516060052333485178886),(1407,15201202598604197003289),(1408,119857236893710),(1409,132506722214096),(1410,69823878608786598065922194),(1411,6510305368),(1412,1288149352678916118),(1413,1040449725517127830),(1414,1558298803491651610),(1415,10552519497144875737110),(1416,86446682568592477694132326),(1417,1288077326143430681),(1418,4243161012903637884942),(1419,1085494518957400233),(1420,1585333595798102089),(1421,927843788289073174),(1422,10552519508142810587158),(1423,15385107038258634383442),(1424,130304208887976),(1425,3758481425),(1426,100616656593031),(1427,157235464757270),(1428,1121523315976560841),(1429,6107144206),(1430,9187564041576107335884),(1431,6107553821),(1432,1121530463204597913),(1433,114363102478471),(1434,932356186828890247),(1435,1085491219147604103),(1436,91812912316438),(1437,1035946125889749192),(1438,8486466158589753508040),(1439,8486331036855090659496),(1440,136905372541043),(1441,15906644173),(1442,596756620472197869228625821872),(1443,6368958896100904042723409526079528),(1444,96768432914478),(1445,1121523315976364201),(1446,8560329705974331457736),(1447,13872496542762075299913),(1448,136905574195431),(1449,66497856824778177679360139),(1450,792726998207307791),(1451,21475827765),(1452,1080992019110232231),(1453,25503375452),(1454,1558296054712582203),(1455,175937364091055),(1456,48384350666774),(1457,109413756493959),(1458,1085497266327126161),(1459,1049465170840576134),(1460,208914994700379),(1461,16617114724944771795730637837180223498),(1462,8486488679886492393677),(1463,1693481561117065304),(1464,127008023134415),(1465,1121528814205984976),(1466,3375152),(1467,157235464585233),(1468,208928684867637),(1469,118211795427475),(1470,11142297323721472737327),(1471,8043748804420351656137),(1472,981899081869263046),(1473,12507189738243388162054),(1474,132506722107596),(1475,1825612478804273427330400673480719),(1476,123623216985055448723996682),(1477,851277648030400656),(1478,96768164479022),(1479,132506722107595),(1480,2621617),(1481,1711543796436172892),(1482,199018182058061),(1483,1288079527045734425),(1484,931039112868096016611281748041),(1485,69521389070624137638699208),(1486,3547192),(1487,123314123386405015691821122),(1488,1026944424797143240),(1489,569514684466392652439331405958),(1490,8597218666330316988586),(1491,968374537145409671),(1492,5050916748836174194180938469269646),(1493,72846193360508796485894300),(1494,74961296707196870690463759),(1495,792729753094414482),(1496,1666466560019808338),(1497,297137347420983308888509530152),(1498,2068998919981883390543564107759622),(1499,108816532386240517144068136),(1500,8486488680436583743688),(1501,13208386727914704134223),(1502,75264524642109967228846280),(1503,1080987070233772121),(1504,16711614581),(1505,16711065657),(1506,208923920138297),(1507,1000363755031125274863698772038),(1508,1121530463137489065),(1509,1612351895497400390),(1510,157235464552465),(1511,157233317068817),(1512,1089990971021230278),(1513,1085494518957547718),(1514,1085494518957662409),(1515,118210789040281),(1516,1067467474789310662),(1517,1089990971021189321),(1518,916177787583101432530488442964),(1519,132506990485703),(1520,21476286520),(1521,114363102224523),(1522,7564079388915934544008),(1523,12323393359143632035854),(1524,1121529364297343187),(1525,127008761258150),(1526,109409125326886),(1527,127008022642823),(1528,5301985302),(1529,458800),(1530,1121528813870096557),(1531,1085492869623152852),(1532,66496823744058005491163275),(1533,2434178864865468816020628893401122),(1534,1693419988063158328),(1535,136904768422005),(1536,2351160),(1537,50031738945550),(1538,132506990280785),(1539,1040432681274703918),(1540,932341341542989959),(1541,1089990971021205705),(1542,136901480063142),(1543,8929061901822569136274),(1544,132506654998729),(1545,14429085719),(1546,389297983337239243640005395209081923452934),(1547,21476352048),(1548,136905574121529),(1549,1540294300318351379),(1550,1085492868750647441),(1551,517963990832963606),(1552,127008022913159),(1553,11677589519),(1554,9187568552323835527389),(1555,136905439977673),(1556,136905439715529),(1557,32438814482446),(1558,8486470650642897944723),(1559,133055604736058),(1560,842273746773524627),(1561,136905506611381),(1562,133048558108730),(1563,968375087236817043),(1564,6752269527285920612497),(1565,1504246261309030447),(1566,9187564043226314367183),(1567,15101173963),(1568,9187568551774012473544),(1569,1585320401255915597),(1570,886437913989574825051809439842),(1571,136905573720217),(1572,9150670557827942441133),(1573,14315123789751940145186),(1574,9187564044322335940742),(1575,66499000698578623949652111),(1576,136903493353653),(1577,1040445325121503367),(1578,32438814588954),(1579,32438948700182),(1580,1693419988063158360),(1581,8929192506210756149362),(1582,594281647272459256536895905930),(1583,133605092679827),(1584,14942272563556993163270),(1585,1094492920844198035),(1586,1026944424864284879),(1587,1026944424931295389),(1588,1026944424058880157),(1589,21475270681),(1590,14905419600110645796898),(1591,1292624905967648790),(1592,71636972226331059042861204),(1593,1085463729074946190),(1594,1859803),(1595,932356186829086859),(1596,8486322025257252274310),(1597,1049431081818857606),(1598,981897980947316763),(1599,8117409665079062012051),(1600,157234122432526),(1601,1288149352678916110),(1602,544755278406032920444406988938),(1603,157236269916174),(1604,1666466560019849266),(1605,21475221521),(1606,50033080901646),(1607,113808983597131),(1608,1085481323207401670),(1609,123615100178949695544049670),(1610,1103514961828012178),(1611,118210788909194),(1612,8929061901823307538601),(1613,132505044328590),(1614,1121528813870399654),(1615,1026944423991443613),(1616,1049465171377447046),(1617,576949579437753854169768378502),(1618,9187564043223428407462),(1619,1121520016569270456),(1620,136904030462136),(1621,1666395641519857714),(1622,3506273),(1623,113259361722383),(1624,117657945956491),(1625,12322888959833724805134),(1626,436897547735482382),(1627,75264561576132708304060583),(1628,927843788289327131),(1629,131953878859803),(1630,1008892084880891931),(1631,1089970077414260850),(1632,837768498281513018),(1633,8412526042313250930856),(1634,56826413423925238221193362),(1635,132506721845420),(1636,8523328107792261324935),(1637,8523413693231168536710),(1638,102266997956777),(1639,995415378779332754),(1640,8043735295270132564114),(1641,1080977166776803345),(1642,2028471242300489109506482273075206),(1643,8523382168583599734931),(1644,3547184),(1645,15975704609030874193934),(1646,123708950913169),(1647,1504252308690165830),(1648,15906472125),(1649,133605092409491),(1650,1121530463137620135),(1651,287),(1652,315),(1653,96768768565387),(1654,1950106471165780006),(1655,56826413423925238221193367),(1656,1035927977571672118),(1657,995390085313699978),(1658,1089990964242292824),(1659,1013429776415981724),(1660,1292580925569687590),(1661,1040455770549117063),(1662,127558852501670),(1663,96768768532615),(1664,842269349196734603),(1665,6789226075725338370219),(1666,7416298266895443984529),(1667,132506655137993),(1668,1121528814205984944),(1669,96768768688143),(1670,1896078671618916402),(1671,6510313560),(1672,1080987069696835665),(1673,1121499123901980838),(1674,7637758287067730985106),(1675,7637780809464317075622),(1676,73148498570860252624437448),(1677,1121523315976298665),(1678,1013423729169260689),(1679,569519219266552935536223912070),(1680,9150422813659485626426),(1681,1117024664621293736),(1682,9150670554526656102568),(1683,1117015863091470423),(1684,1117015867252736089),(1685,65894095012852750739628170),(1686,1049465171444646094),(1687,8929233021562488823895),(1688,96768768655499),(1689,616567288431679147526644490420),(1690,1085491219280551951),(1691,1540347076943732806),(1692,128104850071694),(1693,1582191371073917348503010435743750),(1694,981898531710288010),(1695,136905372336297),(1696,6510215197),(1697,927841582420713487),(1698,981886983817895994),(1699,73146875099735434166681735),(1700,1612351895497400358),(1701,128106460790951),(1702,6899911046515867697290),(1703,1067455378080784550),(1704,1040455772025577647),(1705,9150670554525783654568),(1706,13208337187767973437478),(1707,132502963716201),(1708,16175112368),(1709,8523413690482456576143),(1710,599232500292500697545736077446),(1711,614091105974070521880817033383),(1712,569518312424582741825109966982),(1713,8043712753078981705863),(1714,9150666051479267508390),(1715,463919145969901590),(1716,936862533691826311),(1717,8412526041763293757582),(1718,1116991675178483832),(1719,1062225701984066208323351543830),(1720,66528171884636),(1721,1630356947285434410),(1722,981870491076845706),(1723,7600851288121161212048),(1724,128103306305670),(1725,9187564043226247192749),(1726,193520556793944),(1727,517964540790104090),(1728,13651113095330339184727),(1729,8412557571359201657000),(1730,1026919682631073959),(1731,134706416476340),(1732,133057014079605),(1733,1116992770998689846),(1734,12618090910408166268953),(1735,15827824379233628250182),(1736,123615100178949695544115210),(1737,1085463728873414798),(1738,6899906541816393212058),(1739,12765664862997775466522),(1740,1094477526137757831),(1741,68915671629080378624761991),(1742,1914093070531223622),(1743,360331405865205774),(1744,101167351849095),(1745,136903225057464),(1746,1585333595798208599),(1747,6899906541816393212043),(1748,6936818046012461760659),(1749,968375087236792467),(1750,1040432681274720431),(1751,11437499272096421175318),(1752,1121521114201645228),(1753,1103514964042612871),(1754,810742502202212376),(1755,1026919682631098536),(1756,927840490828922958),(1757,8486430115490425069607),(1758,828762948898177171),(1759,119857236893723),(1760,9187505471138766872729),(1761,1035947768780972122),(1762,1008926177123631179),(1763,414381198799233046),(1764,117657945169943),(1765,837769589873303595),(1766,74962293182698311858643142),(1767,1035926881885814886),(1768,6862981525173181931655),(1769,96768433111086),(1770,963872585039691799),(1771,117659959230487),(1772,1080966172868272179),(1773,1085495067438088337),(1774,1094502817254269129),(1775,1116992772810080272),(1776,1396163716999208998),(1777,21475287065),(1778,1121498024188764299),(1779,1008919572671488015),(1780,1085492869622636697),(1781,1558308699096408093),(1782,13651108585133172252722),(1783,837766299459616934),(1784,14942313113000029519938),(1785,824242854582894678),(1786,15052993577442286829634),(1787,828762947891437703),(1788,6863017558368784269427),(1789,74962256293718159898493070),(1790,14316114619606535258129),(1791,1040445877024596103),(1792,842269899086766219),(1793,233653469462570),(1794,932341891634380939),(1795,824255500577259655),(1796,932345739992227975),(1797,9187577559522016379086),(1798,74962330121229603585056975),(1799,75264524628591471295561904),(1800,12470512453119216607250),(1801,14351864159359312551942),(1802,157233317101585),(1803,1121530463808970936),(1804,794680),(1805,9187564043776405405867),(1806,1085497267669303441),(1807,91282385720947998554710030),(1808,117269494288329120636485649),(1809,3221405710),(1810,1026944420837302417),(1811,108207789899353300258045999),(1812,1103514964244193426),(1813,837765749099544591),(1814,1121528812259319953),(1815,842269349196734606),(1816,1080961778245091382),(1817,103367400792108542871592982),(1818,96218407903247),(1819,8486515704233438339277),(1820,2028481148842970340620963707944994),(1821,1269782),(1822,14351864157160289263626),(1823,436899197003194390),(1824,8486484176278274039822),(1825,1515568),(1826,1171478),(1827,136903493329049),(1828,8265123215508727529494),(1829,1612416770911297606),(1830,6491148533971281228049498232930344),(1831,1121530463808463001),(1832,1085494515534741673),(1833,8560329705974331482318),(1834,16712007728),(1835,132506251894929),(1836,108816532174561988472799270),(1837,8892357563211104788625),(1838,2028404386283927211470834052063238),(1839,63228495937586),(1840,14942159963120948363279),(1841,1085495068646301872),(1842,1932092074401251350),(1843,123323642009937538569273382),(1844,5838921754),(1845,1504252308690165774),(1846,335),(1847,59485386955573298366970991795922845730),(1848,1116992772810154000),(1849,1441288232415395887),(1850,828762946549137542),(1851,981863890114289680),(1852,131956026343451),(1853,53332421500945),(1854,1085497266461343889),(1855,185),(1856,69521647356566916719821000),(1857,131956026343446),(1858,1085494517749383337),(1859,206716307021912),(1860,24294293571),(1861,981902378725490711),(1862,991257),(1863,72845344589573134576918664),(1864,1080983765054578767),(1865,1080982120351064202),(1866,1089950282311729199),(1867,6107389966),(1868,981886985562406939),(1869,247613398288011824690650169360),(1870,4206308041207732101134),(1871,2028481148842970340624811327447046),(1872,136905372401833),(1873,16949685320931284633034605010952142854),(1874,1585333595798167632),(1875,136905506594969),(1876,13208332681419566997542),(1877,21475237929),(1878,1504245711217672239),(1879,1117005969499996217),(1880,7859141725703172726934),(1881,1121528812326477993),(1882,131953476337832),(1883,539769061058762446553242501160),(1884,132506721951920),(1885,8892357563211104788655),(1886,1026919682966642856),(1887,13208386727914703872047),(1888,11585672273262237646895),(1889,131953877966891),(1890,927843781712404495),(1891,837755302261776400),(1892,981883686357368922),(1893,1080990368231252039),(1894,1085463728873414795),(1895,86445796998759657125896270),(1896,596756014607177867081553363110),(1897,1116978477548707933),(1898,927827291655610446),(1899,131951865110621),(1900,842271548354379918),(1901,916148777569752264777151397938),(1902,1035951067315855456),(1903,1121499123834757255),(1904,1022435325195247754),(1905,8117553796212875042955),(1906,8929151952371149709393),(1907,1026944423521656977),(1908,130306759286922),(1909,9187568539678109270162),(1910,131951059394575),(1911,119859250954267),(1912,1089998117846769830),(1913,1035937327380496551),(1914,74962293182675219765354664),(1915,12766263911571834994767),(1916,1040455771018895529),(1917,981868287690989591),(1918,7896044216647773003834),(1919,963856092365594704),(1920,1026944420635943057),(1921,12987489696179685089360),(1922,450585),(1923,842273747645841542),(1924,74962256293718160435437736),(1925,72846267097939996992471174),(1926,74962293182680717524852908),(1927,981884784526180375),(1928,1116994972370288697),(1929,114855996481561209680584762),(1930,172627285393437),(1931,8892371100401353335003),(1932,74961665921321318558793817),(1933,1117024664017354841),(1934,837765747488931879),(1935,968376736571383955),(1936,113259563843727),(1937,53332488609809),(1938,282280555386464868729455443986),(1939,111834567619475243120902194),(1940,554660008236408864685138469000),(1941,15201202598604196995097),(1942,21475827767),(1943,1441288234830872631),(1944,569508639874179046496250413171),(1945,131955220144143),(1946,64987511238522682488291475),(1947,981897974974750798),(1948,12618036865563303231567),(1949,2957639),(1950,8929174493463661822102),(1951,55616380669045303061651592),(1952,1504280895925338182),(1953,7748470262960195641433),(1954,16107552912),(1955,123323420558933362301591618),(1956,75263565195218960382132368),(1957,968376736504135827),(1958,56825306493165181198278796),(1959,96218408640561),(1960,203417369329699),(1961,3959808026),(1962,238060374720559),(1963,1612345298024603689),(1964,1121528813870227632),(1965,1035930176594927674),(1966,66526963753040),(1967,1932087675817869326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d8624584891549 0x31ea7b1cd830669 0xd5c6fb4c7b8472 0x3d966af829a9bef) (w 0x15124a1c5eb1285 0xa9466c4f6782ee 0x8d416d83649ed3 0xd419a8333006e)) (q (w 0x246c78d89769ed7 0x11840188ab69edb 0x3dbe19b8b6288c3 0x1f5a7b8c6670c99) (w 0xfcc5c047d78d3e 0x182c1f9c3a30796 0x17fc5cd8aa29ee7 0x8dc3508f730912))) (q (q (w 0x262c59b4b9b8fae 0x145cd86090c1a 0x182611b87d70d42 0xe8c1e584191921) (w 0x189c20c43cb800a 0x262e0028b330c76 0x1e7443d8f03101d 0x11a44b38bf31646)) (q (w 0x3dd670480149737 0x241fc898b1736 0xf2c306835706a2 0x8dc19b85c90d42) (w 0x1a847b986090fae 0x344a004c7d7046e 0xf2e0028edf18ba 0xf2e1e583f30c0d)))) (q (q (q (w 0x82c019842f1751 0x16821f9cd131b42 0xb142c78bcf1cee 0xccc1968d29022e) (w 0x360447d458f964a 0x17142df89091252 0x182628f85008c0f 0x259c362879d0b1d)) (q (w 0x8b469c8b45002a 0x1a7c69e860d0466 0x143eb83cb07e6 0x246d086a10012) (w 0xcdc5528bf28013 0xa6c12486cc8467 0x54056820b1812 0x2d8c52242338466))) (q (q (w 0x8cc3508005015a 0xf2e7b4880e8467 0xfce2308029156d 0x35ba119c2331e89) (w 0x2912230c96712ee 0x1a8400280290062 0x25dc7b488128b1f 0x8cc24486af08d2)) (q (w 0xcdc554864e8d9b 0x247c59184ad0d06 0x23ee4098907123a 0x23ec28f8f69103d) (w 0x1224357858f0d9a 0xf2c350869f0466 0xd5c5cd43cb8d5e 0x12241e58699066e))))) (q (q (q (q (w 0xf2e11980090d42 0xf2c5998ee90c69 0x243508005002a 0x3b6419a40098466) (w 0x2b41058a450062 0x2635080050012 0xccc19a82371b05 0x2a9c5f942338b92)) (q (w 0x12342458f6c8797 0x2b322c7c00908d2 0x1b363df87d90696 0x24ec4898d8d1081) (w 0x1b3441e48fb920a 0x1a844b3877f11f6 0x20f429389008d9b 0x1b3634f86cd1272))) (q (q (w 0x365c0dd816b1041 0x2459b83fb0b62 0x2aa641886a11066 0xedc21185571d35) (w 0x20d40a289771a1e 0x1dfc3c58aa91a52 0x20ec416883f12ce 0x11144198831106e)) (q (w 0x2aa63508009016a 0x2aa469487bf15fd 0x2a5c7748ac0956f 0x29c3508005166e) (w 0x14e448f4a978012 0x2a5c55b89051226 0x1a842c786cd1552 0x3dbc39c458f8d3e)))) (q (q (q (w 0x24053848d08ca 0x2a5e2ad8d708d9b 0x35415f8c390579 0xaf60538037026a) (w 0x1420c8b63085d 0xa7c1c8833707e6 0x29c35086af0e82 0x20459942bf8012)) (q (w 0x1ec20c8b328103 0x6dc15f80d10102 0x1b343508005057a 0x163c00480a7006e) (w 0x2042348f6c8103 0x242c786cd19ba 0x34a410484608103 0x11a4246848b1a46))) (q (q (w 0x45c66488990d42 0xf4c05382111ed6 0x20452080090102 0x36d2040c009014e) (w 0xcb447d82db0696 0x38bc6948bf3066e 0x259c3bf829b053e 0x29c040820b0562)) (q (w 0x3d8a104c6a10012 0x122c1328d690756 0x82c14d82b11812 0x82215ec0a71c5e) (w 0x2435082bd0d3e 0x2f9413242098102 0x99624581bd1a3a 0x3af46c1834f0655)))))) (q (q (q (q (q (w 0x242c78c8144857b 0xaf40f688fd1256 0x2b5c01a83b104ca 0x1dfc1048135006e) (w 0xac414d8e2f12ce 0x1a84040820b1812 0x262a040c009014e 0xb6c3fd848d1cb6)) (q (w 0x36646898b3f1b36 0x20476f80090d42 0x1a7c2dc41ed9cfe 0x17343eb81ec8413) (w 0xa7c72141ed8102 0x82c14d8d1304cb 0x24053808103da 0x32c062819c8013))) (q (q (w 0x82c0048a6a8103 0x2cca062c0ad000a 0x3da435741ed8862 0x7b621b81ec8563) (w 0x368c34a84f3075d 0x2ab421785cd02ba 0xac0628357026a 0x9401982070422)) (q (w 0x384c21640259bee 0x233a015cc6b1896 0x220401542078012 0x197441e88df124a) (w 0x81c015c6af0e82 0x1b1401281ab0026 0x24062801512ce 0xaf62fa8898840f)))) (q (q (q (w 0x2fba15fcc7506e5 0xeae1b980051dc2 0x246c41e8539121d 0xeac00481ab004a) (w 0x2e021d5c2bd057e 0xf2a21bc5a903da 0x1a542338337015a 0x63423e86730832)) (q (w 0xf4c1d584370916 0xafc00288990b92 0x2b5448742bd857a 0xdcc15e85b8857f) (w 0xd5c09a832e857b 0x1c1ab86950cae 0xe344a389528757 0x10de0038d468797))) (q (q (w 0x2c3c23ec1bb1c49 0x259c50c86c51dde 0x172600287908b1f 0xac14f83a71689) (w 0x259c3628013071e 0x6ac15e86af0e82 0xae2e480150756 0x17340158dd50b1d)) (q (w 0x1cd42e480150756 0xa7c7038aa68057 0xcdc2a683f28757 0x1cd4004802b0e72) (w 0x2b455343f38b52 0x19741f9848b0756 0x38dc2b882e88757 0xac1d584891546))))) (q (q (q (q (w 0xae15e87350012 0xccc174c02914c9 0x2ccc5c78601155a 0xaf673f80c5057a) (w 0xaf21d5cad51219 0x29fc3fe42bd8e6a 0xfce0d58efd0a42 0xfcc2e6c87b0cb9)) (q (w 0x25dc2e643f3891a 0x314012801507e6 0xaf423487350012 0x1cd4103402b8056) (w 0x1cd4012402b8056 0x3165388dcc804b 0x1f413c843d0345 0x1405586f480fb))) (q (q (w 0x9e67798512840f 0x82c12482af0529 0x1bc5f18066857b 0x1be0518ab1081e) (w 0x35921f9c1e5157d 0x183a11bc5e3046e 0x295211cc3f70472 0x37418a88b31152)) (q (w 0x286415482f30396 0x197439c8acb0e5a 0xfb432c8bd487ef 0x2b8c5a88b85075e) (w 0xfb62fa8d591eb2 0x103e6c285c71939 0x127c4cf863310e1 0xbc44e443d879e)))) (q (q (q (w 0xeba24fc99f13d6 0x115c0c545c7885e 0x115c4438a7088af 0x111c34c45cd8316) (w 0x125427d44478c02 0xe9427d460f859a 0x195e3948b3a89f7 0x12f41e78a230b8d)) (q (w 0x73c6b945c796e2 0xf3c69546598396 0x3bd45d246cd933e 0x1ca619c838c8deb) (w 0x6cc0d7808b1c25 0x72c0e7861a8f23 0x37d458c840a8faf 0x21c63af855b0ad2))) (q (q (w 0x397243dc0910ec9 0x272c559488798d6 0x1f0429b48fb8b5a 0x393229bc7f712da) (w 0x17641c648fd9252 0x90432e82a10546 0x1abc36387411252 0x176641f8c2f1146)) (q (w 0xbba485cf05107d 0x85407783011a26 0xbbe4dd8b3f0d2a 0x24dc24684471cfe) (w 0x14c4481893b0e6a 0x20fc2cd8cf51a5e 0x242e48588bb0bb2 0x25dc2ab846f0e9d))))))) (q (q (q (q (q (q (w 0x1e74621852f1a1e 0xa8432e498b92ce 0x31ac35f49cb9146 0x262c3df8737110a) (w 0x24444e588e11252 0x20fc2ec890b11e6 0xa8c1a38bf28bb3 0x20fc45185d91217)) (q (w 0x14bc21580b88bb3 0x1b3c4ba8977029a 0x159468740b992ce 0x11d423b852f0e9a) (w 0x272c35f81db0172 0x23844428b230686 0x228c40e82a51252 0x3a5205cc5d9107e))) (q (q (w 0x20fc2ec80b9068e 0xd0c39c40b99146 0x216c0b386b11896 0x6c408c811b08fa) (w 0x24ac04e8bf119b2 0x24a47b4881d0dd2 0x2474357888511c2 0x536451883f0172)) (q (w 0xccc68981170b1d 0x18f41d38c4d1742 0x22ec14f893b0056 0x24dc32e83370696) (w 0x1d04495838d1bc6 0x20740a688f30916 0x228c41f86af1ed2 0x207205cc0b9123a)))) (q (q (q (w 0x228c15289371cae 0x5363578cd90172 0x5c450c80df0a89 0x30ba215c9670f16) (w 0x1dcc00180951d3a 0x238444289110972 0x136c2ad88a31252 0x141428081250252)) (q (w 0x11941d8877f0fc6 0x259c3ce891d0b42 0x1ac20c458f829a 0x5342ad891c8bb3) (w 0x1dbc5bd83ae8d9f 0x24441f8840d1317 0x240c1e883c70d9e 0x247449585a10b1e))) (q (q (w 0x119423189670f3a 0x24dc24680b9029a 0xf441e3898a8b1f 0x389a2d0c0b91256) (w 0x24cc1ed85eb004a 0x24ec57d8b8f1936 0x10342d089030a3e 0x118c48e88a307e2)) (q (w 0x2e40a684650762 0x1e42ec4025891a 0x5ac42d81b701a6 0x9448886cf0a86) (w 0xfec32e829f0b1e 0x259c3c580b908c6 0x24dc24687f50f56 0x3f473f80bc804b))))) (q (q (q (q (w 0x1b1405c8c8710b6 0x28c053876f12ce 0x94042896d022e 0x2ec2bc819e829b) (w 0x6dc07e81591a0a 0x216c6408c2e8177 0x24ac0a689110176 0x28c053876f0172)) (q (w 0x6c40b1896d022e 0x259c3628025010a 0x2ee73f815a804b 0xb403b803d197d) (w 0x3a3c06a80d7075e 0xde0db892b006e 0x32fc03e819b00e9 0x17c01d8039075e))) (q (q (w 0x1ac06980d700ba 0x41c60e80370ede 0x6dc49580fd0212 0x24dc05c81b70176) (w 0x336414f8bf1022e 0x2740d881630d5e 0x1b14451802511e6 0x320461a403792ce)) (q (w 0xdc42d816b0073 0x94479809d0362 0x9645189670d8a 0x228c01282b11039) (w 0xfa43428bb2804b 0x1f9c7024037844e 0x380201ec025049e 0x1efc40e87371722)))) (q (q (q (w 0x45c01e88f315a2 0x214383403d804a 0x1d63df896d0e6e 0x179203bc117004a) (w 0x1f62fc82050566 0x207205cc28b198d 0x34bc57e81b70116 0x10d426c8a9b033e)) (q (w 0x10643118aed0862 0x2214231853707f6 0x124042859b1252 0x25cc1f2846912da) (w 0x24440b5885b160e 0x2bf4792408b9432 0x23cc04d8c4315d6 0x2c1c2ad83e50116))) (q (q (w 0x24a4442891112e6 0x25b402487bf0f2e 0x1dc11d86a11432 0x1dbc07380ed01b2) (w 0x24da045c117007a 0x11a46b48ee5056a 0x337a05dc02512ea 0x28040f7846f076a)) (q (w 0x23cc35887a30382 0x156463085570a76 0x22144888a4502e2 0x259c3b3892911c2) (w 0x25b405d80490d42 0xc40148cff1432 0x45c012808b0026 0x22e01e80770476)))))) (q (q (q (q (q (w 0x10641d4843118c9 0x24ac49b848908c6 0x22c48e86a1007a 0x1e8c1da81ee8177) (w 0x23435886bb1402 0x337c40e84d70112 0x11a424d82cd1cd6 0x24ac49488e1110a)) (q (w 0xad45e6881c8113 0x188c49b80890c76 0x23cc6b981530c42 0x36408b80250176) (w 0x1dc11d803d0ede 0x1d9c36286a11222 0x24743fb87c112ce 0xf608b8e450116))) (q (q (w 0xf401287e719fd 0xcfc40288ba807b 0x197439c829f066e 0x45c0d94077804a) (w 0x3c544ed8c808113 0x23629387928117 0x2ee0be81810edd 0xeea06ac0850361)) (q (w 0x114a06bc4af024a 0xbec4fb414d89fa 0x119c0328a448337 0xfa6649852e8777) (w 0x3a7a257c5f51c35 0x17ac2ea83e10036 0x2384442826b0c6e 0x2b2c14d81f11252)))) (q (q (q (w 0x234404282990476 0x156c48880250d42 0x163e1118b468a6f 0xe3432e85a18bde) (w 0x175418883e10fa6 0x37442f582f1042e 0x24cc29b8cc7197e 0xa6c11d81f1095e)) (q (w 0x24a447080850532 0x1efc3f287370f56 0x234433f8a0d13b2 0x137c2b48d3f0d42) (w 0x24dc01287f512ee 0x14de4ba855b1222 0xe3432e86650b41 0x85c18883510d2a))) (q (q (w 0x32fc12a80051a62 0x1f9439b80251252 0x234450689d90f7e 0x13f44b645a18476) (w 0x17541d88c971206 0x17663fa87ab03e2 0x2e8a2f2c4fd1c89 0x12ec4db8c5b14e2)) (q (w 0x179448185130a16 0x304012892b0762 0x29c422c88268183 0xa6c060845311e6) (w 0x68c0d285eb0bb2 0x92c134863b0c6e 0x58c2d0826b04ce 0x2724495823b1596))))) (q (q (q (q (w 0x1a8446885550fee 0x25dc6a0885b1a7e 0x156c4888937004a 0x306499853712ea) (w 0x17bc354861311f9 0x88c34a85d30cca 0xe3432e8337006e 0xa541ae81f10622)) (q (w 0x24a447089330182 0x1efc3f287370f56 0x1a844688a0d13b2 0x25dc26f85691a7e) (w 0x244449b80250fea 0x31c201bc9750ab6 0x2ec75c8cc709e6 0x17d46848b51075e))) (q (q (w 0x309c01b8f5919f6 0x9449b85551256 0x24446a0885b0b72 0x10da01bc9750ab6) (w 0x2ee04f81390d42 0x1dc05d84e11175 0x147c2988903107e 0x156c48880371276)) (q (w 0x2e444ba8977004a 0x1ab201bc7bf0e6e 0xa9c23b81db1be2 0x2c8405482f1103a) (w 0x7c410d82950536 0x1f9449488e1110a 0x18ec3108eb30f7e 0x11a432e829f004a)))) (q (q (q (w 0x2c1c61a40bb806e 0x14f43a785e513ae 0x7c40e84d708ea 0x391406a80a91c1e) (w 0xf7c22f84650866 0x111405d85d50762 0x24ac49488e1110a 0x259c36287f50f56)) (q (w 0x17ac57d89330c76 0xdc23480250c7a 0x25b205dc65d053e 0x112c48180c18fe6) (w 0x2bec49983b10772 0x23cc234865d053e 0x261206ac0370176 0x7435886bd0e1e))) (q (q (w 0x3640d8896d00a2 0xa6c22a80a50ede 0x7c410d8a631a62 0x3b9423980d50baa) (w 0x24cc2f580bb11e6 0x23844428afb0c7a 0x1fd43d5827b1252 0x1fdc4e487bf0fca)) (q (w 0xdc23489670d8a 0x2ee012865d053e 0x3cb445d8077013d 0x1efc39b8025014a) (w 0x343a03bc0bb1276 0x76c6f8874d0a52 0x299c153847708ea 0x3563df873716ae)))))))) (q (q (q (q (q (q (q (w 0x99e105820d013d 0xa6c1338f2d1175 0x1cdc012829f00ee 0x24ec06a881d0f7e) (w 0x24a401b865d0176 0x3cb201bc88511c2 0xdc49b40778e6e 0xa6c6a58464806f)) (q (w 0xe3c3c28b0c8177 0x2ee05d863c84d3 0x2bec2fa845b0bc1 0x14c60428e2288b3) (w 0x144c29bc1171799 0x16867368cde8a7b 0xcfc49d89bb126d 0x1efc39b838d066e))) (q (q (w 0x39fc40245d99176 0x17663f380250bb2 0x189419f833b17f5 0x1aac356873909ae) (w 0x2b642aa83af16f2 0x24ac49488850b5a 0x1f9439b8037123a 0x378c41f45e58f7e)) (q (w 0x1cdc01b891d037a 0x2b4447946858f7e 0xe2367c83f023a 0x37a442d8091190e) (w 0x24dc24488f30d9e 0x1ba42f28685103a 0xdc48e892b0d5e 0x16a42aa8b928073)))) (q (q (q (w 0x17963df87370fca 0x24dc01b891d0072 0xa7c37a8d528073 0x17fc301893b0faa) (w 0x24ac49b82cd170a 0x176401b891d004a 0xe41d283a30622 0x1a845b18d5c804b)) (q (w 0x32ca01ccf1f0a26 0xcdc01c89030122 0x1cdc2ec8933071a 0x22ec4b387670f7e) (w 0x12244798469004a 0xdc48e849b103a 0xec429e4039807a 0x2d5465984531206))) (q (q (w 0x88c1538b470476 0x234432e838d1722 0x126c479881d0072 0x247449484690912) (w 0x1cdc2ec8933006e 0x1abc36386e90f7e 0x179401289670ece 0x9649b8037123a)) (q (w 0x36b440282df1d75 0xe660a81ae806f 0x9201ec69d0049 0xa943fe453d8d3e) (w 0x2fdc25e86568bb3 0x21fa2f2caa30b52 0x1a7656086859686 0x1b3e63189b11049))))) (q (q (q (q (w 0x209434e83a51361 0x1d8c39a883918be 0x29f401246f58912 0x1bd62aa88410dea) (w 0x62c14f8ddd0c7d 0x29f431080250cba 0x1bd44768495115a 0x125642088390aaa)) (q (w 0x942528667007d 0x2a8c2d485e50cae 0x20ec41c8841092a 0x2ddc29d8450892b) (w 0x1ba44e48aeb0122 0x129441986af0fee 0x126c32b84bb0ffa 0x20e42d48bf708d2))) (q (q (w 0x1b74613453b905e 0x125441c853b11da 0xe943678c268a77 0x2fc0df46cf9072) (w 0xebc5d58c3f08c6 0x2a8c2778a088dbb 0x1b3c5d08c670dba 0x2a8c4df84891312)) (q (w 0x125641c84950a76 0x14ee24483cf13c5 0x2f422e6c93d0b99 0x142c27485cd1e2e) (w 0x18846b845cd8b52 0x309442087db0c76 0x20844198457004a 0x17341e68c671566)))) (q (q (q (w 0x125441c85a90aaa 0x17361628dac88af 0x125429d887b105d 0x115c24d87fd08d2) (w 0x126c56887fc8d9f 0x143c29d882f022e 0xb3436788330976 0x115e41c849508ae)) (q (w 0xe3224ac20d1a61 0x1b3e2aa853b978a 0x2f3222bc4571079 0x349a36ec09117ce) (w 0x156450046f5832e 0xb3c51045598aae 0x201c04888aa8e0f 0x207c04888f48edf))) (q (q (w 0x20f409088b88f0b 0x20cc29389128243 0x1e4e2828507095a 0x201c45382411365) (w 0x115a3e9c0151092 0x1ecc72c47db823a 0x2142328cae8fe7 0x196e32d850e903b)) (q (w 0x312412c48908c5 0x31630683a507de 0x3722306c2cb06dd 0x18c63b47db8fb6) (w 0x209e51d83cf0f2a 0x3d2c14e824f0f29 0x260407a85109073 0x3c7a288c24f03a6)))))) (q (q (q (q (q (w 0x31da41fc29f1c86 0x20fc3ca806317da 0x20e40f885110532 0x209c49a869f004a) (w 0x31e45228d3d07b6 0x259c36281b1010a 0x3b4005800702c6 0x22f2288c5cf030a)) (q (w 0x28ec4fb89051cd2 0x3b40798511126a 0x253c3e240f382c6 0x209c0e38905117a) (w 0xa7c0b18c530f2a 0x26040124511975e 0x31dc34f81f10762 0x24d40558063053a))) (q (q (w 0x2b46b18c08904f 0x20fe3f382949073 0xa3c1168cc71271 0x20fe0f18a8f107e) (w 0xd741708ebb1271 0x20fc4978da90702 0x6a242dc0f30b9e 0x321c42e865d053e)) (q (w 0x1a84489892f010a 0xf6a43dc6af0dd2 0x291469e8d6d186e 0x216c43d8a8d18f2) (w 0x2c003883f0b9e 0x4ac03a485b8d42 0xf3c442c90500eb 0x22f443d86a1148a)))) (q (q (q (w 0x2c41f83751b5a 0x2212451c85b126a 0x22f41a080f71616 0x24d44518da90702) (w 0x3cc005800710b6 0xb8c170835e90b7 0x35b443d8a8c86bf 0x216c1af83810606)) (q (w 0x1e52079c0f3107e 0x1444413435f9072 0x144607986a106be 0x247c23284891271) (w 0x81c4c0810f0762 0x209e0558005126a 0x178423286331a45 0x83403a88bc9073))) (q (q (w 0x381441c83cf120a 0x1444413883f0b72 0xd7c055829d03e2 0x1a8434f802501e6) (w 0x3ce3b2891280eb 0x186457586a5145d 0xd7e20187f70f82 0xef43a4888d0b41)) (q (w 0x70412387030e02 0x91e3fa87ab0806 0x3cc2aa8845123d 0x13c025859f161a) (w 0xd7c25984ab048e 0x1f0430c86230c4a 0x259c3fb81c10f16 0x1a842db89130806))))) (q (q (q (q (w 0x238c49a869f004a 0x23d413d8367125a 0x2843ca435f80ea 0x37a43ed4511814a) (w 0x139401f45a1925e 0x12ac6a88aeb126a 0x22f434f80250b72 0x5d43588a010b42)) (q (w 0x2ddc1d8801f10ba 0x24e448f8455190e 0x11cc23689c90d8a 0x259c568842b08e2) (w 0x24b447180f30fee 0x21448984031112 0x9201fc6a111ea 0xf143a2846d99c6))) (q (q (w 0x238c57584ff120a 0x7c08b8889125a 0x100c3fb89c908aa 0x157c50043c591ea) (w 0x1af43aa83c50846 0xf7c00f81750d62 0x272436284550362 0x3cc3fb896712da)) (q (w 0x100c444892d11c6 0x144406c88f51226 0x214350803f103e 0xd4c1a78db6807f) (w 0x22f442082e30656 0x45c497812b023e 0x17ac31f893881e7 0xcae1d8845b0ba2)))) (q (q (q (w 0x24e416084bf1509 0x2104146892f0656 0x1eac7a588bd023a 0x186c31083fb0fea) (w 0x16dc0e087f70f82 0x24144cf8935004a 0x2ac056879501e6 0x1a7c2dc82910492)) (q (w 0x25b401f80750476 0x33cc63f403f810a 0x5ec1c18103033a 0x1f9440140f383d2) (w 0x5ee3df872d12de 0x6761388427081d 0x2dc07d86cb00d1 0x2de42538261008e))) (q (q (w 0x19740ca81930d5a 0x1b6c39b85630f5e 0x283450287bf0fca 0x259c3628b97190e) (w 0x11e0b58a19024a 0x2302034c09d10e5 0x2de03488e715aa 0x28ba07dc4ad13b9)) (q (w 0x65625681938cce 0x2f3206bc17101ad 0x3b8a195c47312ca 0x921a9c4130af2) (w 0xb7c01243c5898e 0x109e33a802485bf 0x19e2253c6630049 0x190433d44c78c82))))))) (q (q (q (q (q (q (w 0x144632085b889ff 0x922d0c65f0049 0x190426945b98ca6 0x12f625e802489a7) (w 0x92260c4c10049 0x190426644c5898a 0x134632084d0899b 0x1a8a26ac64109a9)) (q (w 0x1904175463f8c82 0x194e339802485d7 0x2a52173c2e70049 0x1904529465f8c82) (w 0x19ce3208bd08cc7 0x30a233acae30049 0x190460546798c82 0x1a7e61980248cf7))) (q (q (w 0x303a351c64117b5 0x190462046a58c82 0x1b6e3208a888d97 0x152a380c64115f1) (w 0x190465b454b8c82 0x1d963208d888e8b 0x1fea401c6411b65 0x190469947fb8c82)) (q (w 0x20e63208e0c904f 0x2642368c6410da1 0x190416b483f8c82 0xeb61d6802485af) (w 0x3cf231cc6410c71 0x280c01248458c82 0x21ce3208d5c90b7 0x921b1c64106c5)))) (q (q (q (w 0x19042bb418b8316 0x21ee32089968aef 0x3262442c64117d1 0x190468c488d8c82) (w 0xab632082ac9147 0x325208ac6410229 0x19046c348bb8c82 0x17f62fe802491a3)) (q (w 0x3b6a470c6411dd5 0x190477848ed8c82 0x23f63208e2891e7 0x3c9a265c4cb0049) (w 0x317c01249038c82 0x181e32086069223 0x10da307c60f0049 0x171c01244378c82))) (q (q (w 0xbbe32082ee8b8f 0x92176c64105d9 0x13ec01243ed87da 0x1186320846089f7) (w 0x92320c6411351 0x17940124037806e 0x6760ce80248bcb 0x19ba012cea70049)) (q (w 0x96c1c745df8bbe 0xce418a86b906d6 0xdae36387410676 0x196a48ec1b7144d) (w 0xd5c34a85930272 0x128625084d28b27 0x196e28784a512dd 0x1a220d6c5630359))))) (q (q (q (q (w 0x12fc33149299aae 0x24be17b8bf29257 0x22aa499c06116a5 0x16dc701493782a6) (w 0x24f6477893b8fee 0x1f040a98dc30c35 0x147c489494f8fee 0x18844a74965920e)) (q (w 0x191435449858476 0x1f0430d8f5b1442 0x1a843df87f70fca 0x24f411d8621130a) (w 0x2cea322c6210476 0x303478449859146 0xd8c14d8b210c62 0x174288820d0f1e))) (q (q (w 0x6924c4c26b04a2 0xa2c257498b8206 0x1c1c45e4991993a 0x2e42f1499791a6) (w 0x265c33389ee8173 0x188431589891322 0x94432285110476 0x18c42f1498984d6)) (q (w 0x28f445649979a9e 0x37124d4c5a9115b 0x41c01385a50b52 0x1e7435089a9034a) (w 0x1fdc3e0861d12ce 0x178c2fc86311642 0x188424782130f96 0x1432285110476)))) (q (q (q (w 0xddc02e805700c2 0x1f7421c862d049e 0x84e13589890c56 0x1f7421c862d0b51) (w 0x188445645a584d6 0x16964c485a50d42 0x34414485dd1039 0x1abc14f870d198e)) (q (w 0xcb400a81f10e0a 0x69408383050086 0x84c58b8b210b4a 0x1f7431583a30872) (w 0xddc1bd824f0c5a 0x18402b805d1312 0x1444135823b000a 0x3bdc43d405d8c8a))) (q (q (w 0x1e2c51e8a511ae2 0x1a8431085a912ce 0x74c4c589910872 0x17e4590863119f6) (w 0x191428882530172 0x18b43ee84410c56 0x17412a837f06ee 0x54c426405d84d6)) (q (w 0x292435640618ac6 0x18b4182893300c2 0x9446668b210606 0x17429e826b04aa) (w 0x2b2a030c6210476 0x24cc03088c51b7e 0x33345908303060a 0x95431682510476)))))) (q (q (q (q (q (w 0x17429e803d04d6 0x354c16f8d0280c3 0x172c25a80371642 0x18ac29e825104aa) (w 0xa7c786410784d6 0x144c0d542138716 0x1a3418f8519022e 0x17ac0f88d4b0f46)) (q (w 0x173c05c899703de 0x1f0430d85b50426 0x1fdc39b87d90e4e 0x242445787bf0d5e) (w 0x94411d862111b2 0x9ac3ee841d0c56 0x184083853d007a 0x334425341ef80ba))) (q (q (w 0xc6c18f82c5022e 0x1a243938665126e 0x176c005803d0d5e 0x18c469881f11a96) (w 0x94411d86210bd6 0xea429e82550c56 0x184083826b0fba 0x1863ec81ef00ba)) (q (w 0x1cdc0308be1198d 0x1863df826b0c56 0x18435787410425 0x14f4135862b04a2) (w 0xcfc49b406180ba 0xcdc083823b0c42 0x22ba0f7c05d00c2 0xcdc08381ef067e)))) (q (q (q (w 0x18602e803d00c2 0x18447a81531225 0x17401e823b0c42 0x12bc1328e1680c3) (w 0x9447598b21084e 0x18ac03087dd0872 0x41e02e853d04d6 0xa7c3188c190715)) (q (w 0x85c3578d4f0e82 0x109c12a8005020e 0x9447598b210d3e 0x1843ee84390a7a) (w 0x17602e826b0c56 0xec44d28d9d0fed 0x2f2c643885680c3 0x1abc3fb86e912fe))) (q (q (w 0x3ac073850e820f 0x13dc0308107034a 0x11041d1862d07b6 0x172c1d482c10762) (w 0xdfc59981d3010a 0x9541bb853d0d42 0x118c1468cc70bd6 0x11fc5f182530866)) (q (w 0x186135805d0fba 0x213c08b89f70bcd 0x22c2083cc870366 0x45c28f89f70b52) (w 0x12b4283814513da 0x199c2b186a683df 0x27f43be81ef109e 0x14f408386e10dc6))))) (q (q (q (q (w 0x45c4fb8e8a820f 0x1a9c2d48a3c83df 0x7bc0d986e113fa 0x2c844c581070cce) (w 0x1b344c887c9007e 0xddc1bd851100c2 0x74c1bf86a10a7a 0x94c1d88085051a)) (q (w 0xb042318b3304aa 0x11fc219844117c6 0x172c31687dd0752 0x18602e826b0c42) (w 0x2332083c98110ad 0x18431542139302 0x3afc453406184d6 0xcf41b44251919a))) (q (q (w 0x284a129c83d1172 0x1346cb4265859e 0x156435881750362 0x4a44bb8d0f07be) (w 0x1e2c3628c1f024a 0x12442d5404d92ce 0x16ca084c1090332 0x30e01d8c670186)) (q (w 0x22ba084c10902b1 0x22d423e4199807a 0x10ce6eb8e4484d7 0x10e62d484690db9) (w 0x259c6eb86c50ece 0x2a8c455876f12da 0x2445274441900e 0x10cc4124491888a)))) (q (q (q (w 0x1d9c24888ab1572 0x2dfc20a443392ce 0xfec29f84ad0126 0x18941234415915e) (w 0x2ae421286191156 0x12b4255809319e2 0x10ac2a1853f02ea 0x22dc45488b316ba)) (q (w 0x1fdc3e089670f16 0x124620188aa848f 0x24c042851b1629 0x111455c882508f2) (w 0x10cc123841f0922 0x259c158878b082a 0x201c2cd88a91166 0x169c45783dd1052))) (q (q (w 0x1554633857d0aea 0x9ac45a81b90882 0x22d445c85971172 0x375c3208438848f) (w 0x9ac4038bcd1bd2 0x1b144558247116a 0x105645c89670ece 0x107e20a84891171)) (q (w 0x31a40dc80230ec5 0x107c12388b50b62 0x1d8436e4247882a 0x5dc0cc44158dbe) (w 0x10ce2ba818a883f 0x9ac403841f07ed 0x91c29e88a7048e 0x107e33d898484d7))))))))) (q (q (q (q (q (q (q (q (w 0x24d221ccbdf17a5 0x3812220c8d316fa 0x7dc38244798496 0x78c124835c8923) (w 0x12be373838c83c7 0xfaa28dc33f12b9 0x1394517457d8f6e 0x12b450f44a98952)) (q (w 0x37c46c5857c89cb 0x15f645e88a91166 0x133217ec2fd05d5 0x2bec688459789d2) (w 0x45c66d45a588d2 0x2d44183840e8b4f 0xc1e15982af1376 0x259a2d5c733123d))) (q (q (w 0xea426345b39cca 0x172e5a08bbc898f 0x176e79689c51b49 0x26622f3c29f1ab1) (w 0x179c49345f9866e 0x11a44b945e78cba 0x18c619b8df88c5b 0x1352320c13d086d)) (q (w 0x23ca322c53d0d42 0x1a362de8695064e 0x1a9e08b8e4508cd 0xa5419b829f12b1) (w 0x224c0e980af1cea 0xa560bb878683a7 0x1b364088809161e 0x295c13f83430721)))) (q (q (q (w 0x10ac0e080990e6e 0x16dc4b687bf1216 0x104c40886cd0a7a 0x202c3fe80111032) (w 0x12944de83fb102a 0x23cc57885c68dc7 0xa944e645c78b9e 0x2384746881e8ec7)) (q (w 0xc9c3fe86cd0a7a 0x104c2e381f10ec6 0xfec25286e313a6 0x1cd409c86a708ca) (w 0x254a371c11701e2 0x1945734295852a 0x5407887350eb2 0x74a371c6a70dc6))) (q (q (w 0x45c371808500be 0x74e353873501e2 0x3914232848d1d25 0x246a371c1d3022e) (w 0x13ac2de8763821e 0x263424684870b8e 0xc9c39a84650916 0x18c20981d30146)) (q (w 0x1b8e2f386a70dc6 0x3b74308806d1495 0x1fd450c87cd0ca2 0x45c2e3832d058a) (w 0x1d8a2e3c4bd094a 0x20e23b1cb590d2e 0x1cd42e387630d1a 0x121c25e851109d6))))) (q (q (q (q (w 0x1194245898d091a 0x104c0e980a30dc6 0x74e2f386a700c6 0x25b22e3ceef1431) (w 0x74c73a468d953a 0x74e07887350dc6 0x140c5d6848b1a51 0x544b687f50efa)) (q (w 0x2417481ab0b92 0x129408b81410056 0x2cc20a0c1d301e2 0x121c78c84eb0c16) (w 0x140c245898d091a 0x2143be801108ca 0x12944b687f50562 0x179c0f081df03ba))) (q (q (w 0x121e722875883bb 0x37cc24381dd0029 0x3c408b8141026a 0x122c2d4414183a6) (w 0x1b142818b0f1a52 0x6ac3fa89670efa 0x129466785c9002a 0x17a40eb80090056)) (q (w 0x2bc426083ae83bb 0x17a4174842f0a22 0x4d40ee85e70052 0x45c0a085e903ae) (w 0x4d644981d301e2 0x16602c8063033d 0x5064838295118d 0x5042d681b90b8d)))) (q (q (q (w 0x1c7c1938697021e 0x1f8450b829d1586 0x32c400284a5022e 0x133c27583a5199e) (w 0xfec07881d30c8a 0x4d4031805f00ca 0x151452188c483bb 0x3bbc37089d9140a)) (q (w 0x26f436642e99612 0x541748059036e 0x129408b83fb03ba 0x133c2768ccf1962) (w 0x3c40e981350c8a 0x546738b0e83bb 0x38ec0cf42e998ee 0x171c17481b700d6))) (q (q (w 0x133c276864503ba 0x4d46588117199e 0x1a9a0e9c0f103a6 0x4d609a81d30826) (w 0xec40e9c4a50b65 0x3c408b86450356 0x2fe209ac1350a12 0x23c6ef41dd836e)) (q (w 0x119a174c48b1ec2 0x51c01480310a9e 0x2062243c13501e2 0x39ca260c8071d7e) (w 0x191600a87bf0e6e 0x51c01480310e11 0x121c26783a9026a 0x39dc2d1402981e2)))))) (q (q (q (q (q (w 0x1e4450044879026 0x236443a8909118a 0x39dc362855b0ad2 0x25d44b3897709be) (w 0x45c04281b289bf 0xa428486a68d9b 0xa5445346e38a9e 0xeec7024709915e)) (q (w 0x14444f5843d0156 0x1c7e2708912887b 0x26ac3574295852a 0xa5638482951456) (w 0x31dc1dd8e4f07f6 0x86410b82070156 0x86221ecc97087a 0x379434a421993d6))) (q (q (w 0x8146808839001a 0x179c0178219040e 0x119c03181dd0b8e 0x2e0421e8a3f0146) (w 0x45c64b802f027e 0x3c447e8135094a 0x13a427683a90a22 0x1b8c01485090ce6)) (q (w 0x2ac1dd829c805f 0x2c3c0ee8b0880c7 0x16402a84668433 0x16c2c14059833e) (w 0x544b386c50432 0x45c002813f00c6 0x19cc27484ed01e2 0xa401786e30a12)))) (q (q (q (w 0xb3c6864063826a 0x1d6c43485b70fea 0x18c20c8b3510ca 0x19cc1d480f1094a) (w 0xbc4cf86e30a12 0x18e09a85110052 0x19cc1d484190d4d 0x86637180290a12)) (q (w 0xf941c689e50cb9 0x236443a8909115e 0x28f429f8e491a1e 0x1e2c3df87e50e6e) (w 0xfec50c8a2912ce 0x10f64b6808508ce 0xc7c2f586971ce1 0x2b843d884c102a2))) (q (q (w 0x23c21e81dd00b2 0x1eac50c896d02c6 0x5435787f50e4e 0x8640028207027e) (w 0x13a4017899f00c6 0x23f428884d709da 0x3c425281170ce6 0xa43718509026a)) (q (w 0x1a3202cc53d005f 0xf7426f4063822e 0x10bc1fd83af0282 0x214587801518ee) (w 0x12944b3896d0d8a 0x12f4234898d0bce 0x45c02c80630bce 0xa4284802f0dc6))))) (q (q (q (q (w 0x1660428a44805f 0x1b8c284811712da 0x1192017c029005e 0x248c52280639422) (w 0x179c01780290a12 0x18e2f380628283 0x282c00a82e912d9 0x4d40a08509022e)) (q (w 0x282a10cc029005e 0xba601481410a12 0x13a447081510b59 0xba40c684bb097a) (w 0x4fc01780290432 0x3c409a8141000a 0x81c14a42198bce 0x16b40a886951072))) (q (q (w 0x100425e84eb0a22 0x194241818d0912 0x31dc031846507f6 0x1409f82190156) (w 0xa4284802f0282 0x3c42528117026a 0x134401e40298bce 0xcb2031c4cf005f)) (q (w 0x16ec2534135866e 0x28d43138d52827f 0x5462f383ae8283 0x2c120c6c5e70319) (w 0x179c4c342198bce 0xb362f382cc852b 0x32007c5e7001d 0x179c596400d8bce)))) (q (q (q (w 0xebe2f3857885d3 0x222a217c5e718d1 0x179c5fb443d8bce 0x133e2f38a70894f) (w 0x330a200c5e70801 0x179c6c144d18bce 0x15e62f38d5e89bf 0x19c22c1c5e71b35)) (q (w 0x179c78045bb8bce 0x19c62f38db68b8f 0x216a160c5e70581 0x179c559468d8bce) (w 0x1a9e2f38c668d2f 0x3072371c5e71b81 0x179c6b547098bce 0x6a62f381a88ec7))) (q (q (w 0x3af23c3c5e71bd1 0x179c74047a38bce 0x20762f3898c8fbb 0x2af2427c5e71dcd) (w 0x179c6c2485b8bce 0x222e2f38ed090cb 0x3892449c5e71741 0x179c75d48ad8bce)) (q (w 0x242e2f389c0916b 0x103a23ec5e708f9 0x179c632440f8bce 0x24ce2f38f64924f) (w 0x23ea307c5e70c1d 0x179c2ef48fb8bce 0x17962f385e48bbf 0xda062c5e70189))))))) (q (q (q (q (q (q (w 0x179c0ce40378bce 0xd4e2f38352833b 0x422061c5e70185 0x179c64f41098bce) (w 0xc1e2f38306926f 0x13640718b830971 0x26c1dc8d670b66 0x179e4b68a190092)) (q (w 0x7a41a885831a25 0x257618b8bf28b07 0x261e5b880291449 0x1d9c11d8d0b08a9) (w 0xe541c989670382 0x2dcc47149898732 0x3a2423486210faa 0x28343b38a93089e))) (q (q (w 0xa7c1ca839312ce 0x1d9c75649899312 0x26361ca839312ce 0x23544c489a5802a) (w 0x26a64c388d69313 0xcdc19f89bb11c5 0x29343c08741071a 0x26264c489a90256)) (q (w 0x26ae1d7817d0341 0x26c61cb83951ecd 0x64a4d9c98d11a9 0x16ca0c9c3970732) (w 0x26c24dec3970726 0x2b3c2e8418f831e 0xcfc47187f50f56 0x262446e83990726)))) (q (q (q (w 0x1abc3a08391066e 0x17442f58637053e 0x18841c987f50f56 0xe643fb87c10c32) (w 0x26261ca898911ba 0x18261cb83930c11 0xa6a4c4c98911bd 0x156c21f49b18566)) (q (w 0x14f40c788be9383 0x397a0c7c03d11b2 0x22fe0c783970732 0x1eac4cd48d9858a) (w 0x266e45f87f5058a 0xa7c140829b1121 0x2142eb81f10cba 0xe4c3fa896d0f56))) (q (q (w 0x266c08b88dd0732 0x22a41cc839311ba 0x26f44d4499b9312 0x238a4e2c99b022e) (w 0x266c46f8c3d0326 0x238a4e5c18f0a22 0xb14416860913fe 0x259c45f811f0efe)) (q (w 0x27144e588d7137a 0x26cc4c488a911b6 0xe4471a81b28c13 0x256245fc7410dd2) (w 0x195440549b3810a 0x1154239808511be 0x39b41ca8393089e 0x2624454820d11b6))))) (q (q (q (q (w 0xe564cd86091122 0x182444888d913ed 0x113e4c488a91336 0x45c4de88f311ad) (w 0x8341ca88d5089e 0x22a40c786091122 0x20b21cac99b1312 0x1a0c0a588e3188e)) (q (w 0x1dfc33285010e72 0xe4c4de8967145e 0x22a40c783970732 0x263446a89a91312) (w 0x64e0c9818e8297 0x3a220a5c14b1121 0xe5424486350c42 0x1eac49f85eb11be))) (q (q (w 0x237450687f51526 0x269446a414b8296 0x64c471414b8296 0x144464e88de8327) (w 0x22a40a5820d031e 0x1a420a5c1931312 0x19943d5893f0bd6 0x52c46e8a2f0fea)) (q (w 0x64c0c783970732 0x63e08f89588297 0x64e2c18edf0ce1 0xe4e04b81750361) (w 0xe560a581191b21 0x18ea1cbc2051361 0x30040d743998e12 0x20bc21688e4889f)))) (q (q (q (w 0x18260aa88ce8b07 0x18d615082a30d7d 0x542341c26d0585 0x1d64611480b8976) (w 0x2a2a416c08510de 0x202c287486f891a 0x6be57981ae9017 0x6ba448ccd50a05)) (q (w 0x4ec66b48a982ee 0x1efc39b852291ab 0x1a40278e3c91af 0x6c5da48d98296) (w 0x16cc28e804902e2 0x12b460f896d1432 0x14d433948db8296 0x86c1c548dd874a))) (q (q (w 0xe2e312862312f6 0x384c07081650da9 0xffc0da8a010e9e 0x24ec30c8053089a) (w 0x2204492866b0716 0x52c17a80210b6e 0xa4517865111e2 0x142c28984a5022e)) (q (w 0xcdc6a485d111ba 0x1a541ee85eb07de 0x24c42db85bd0d22 0x1eac5068a591526) (w 0x1abc37487410fea 0x6d62f68b9880a7 0x174217ac8450aa5 0x1e0a1c5c5c10b7e)))))) (q (q (q (q (q (w 0x3aa443e43dd855e 0x1ce21ffc1c9039e 0x14844b1444d8bf2 0x17460b4844c8a43) (w 0x37e22f6c14b16d5 0x14540d545f99b7a 0x39621dfc3b1077e 0x1ad435887b51bfa)) (q (w 0x17e40f885d7077e 0xefe0a580d9131e 0x56a28ace6d1875 0x3f40dc8661046a) (w 0x88c6358a54846b 0x1abc3a0865d071a 0x52c46789251102 0x1b1413f8c808dab))) (q (q (w 0x233c4b3865d1596 0x1adc64048dd90b2 0x1b14165825b0446 0x1cb456587390cba) (w 0x249444089671432 0x1ade0a58859119e 0x6140b180d9007a 0x163c1c648df82fa)) (q (w 0x163e3a086c7071e 0x238e0a587911c41 0x25da479c0791e99 0x2efc225cb610896) (w 0x240441e811f12da 0x32ec396493f9236 0xab43084989919e 0xc8c1ab876b1236)))) (q (q (q (w 0x6dc1c3815b0aea 0x2c1a080e9007a 0xab646f82dd000e 0x32cc0ad81b91a21) (w 0x259c39c8767066e 0x29aa4c6c8f11262 0xd04074898d041a 0x3c8404880070016)) (q (w 0xb144c482ad1036 0x24e2156c90111e2 0x15540ad8a7d06ae 0x3c5442c81b7070e) (w 0x283435789d91eaa 0xb1446f82ad002a 0x1c005834101d2 0xab616e803d119e))) (q (q (w 0x233c42c80910115 0x38e2045c81b11e2 0x162419582a70552 0x246c09580911c46) (w 0x206c0ad808b0372 0x22e447889251102 0x315c42c408b8296 0xb72195c1b705bb)) (q (w 0xcac0ab803b1356 0x2c1a080e9058a 0x22c0958157800e 0x2c1a080e9058a) (w 0xbf445c88cf000e 0xf417582fb05e2 0x94a045c901055a 0x240401e88cf0242))))) (q (q (q (q (w 0x38ac22a41218116 0x185434a85ed0646 0x1ab433589390c46 0x220406c86ab14ea) (w 0x233c122800b124a 0x35442de883e848b 0x154c20b83a307ae 0x144451082450aaa)) (q (w 0x28343f2876714b2 0xb1446f87bf12ce 0x233c07b80070016 0x48448088f1007a) (w 0x259c36285948243 0x22c41e8121002a 0xd0428788f11202 0x48607b80070016))) (q (q (w 0xc8417c81fb0d75 0x9160a5812b0f3e 0x364156ccbb0d6d 0x313a195c03d05f3) (w 0x3c242fd8a6b075e 0xd8c3c7820d1aa2 0x20fa1a0c5110016 0xd045068a591412)) (q (w 0x2a8400a832b007a 0x237c09082c5119e 0x31bc6f743a381ee 0x21405483f313e2) (w 0x20f22f6c1e90256 0xa7c16187c302ae 0x17b4535829903e2 0x7940f482fb04aa)))) (q (q (q (w 0x22e417e82eb0256 0xf455080150746 0x484467800b058a 0x29aa090c0ef1202) (w 0x55e6a8820d08ba 0xec453581f10e49 0xb3c09584670d42 0x1a844fb88cf1172)) (q (w 0x1c042854f0d66 0x3dc252803d0016 0xbf607884c91202 0x20f44ff87651271) (w 0x16dc517896d023e 0x129401e89f71262 0x3c4264890101ee 0xbf44b643a385fa))) (q (q (w 0x24041d188b90256 0x3bb400a42fd8992 0x1c2c4d043a385fa 0x54552801508bb) (w 0xe8c35088cf05fa 0x7c40958e308747 0x2141d88a5d0a0e 0x12942a7846308be)) (q (w 0x29740ec87048a9f 0x7660a587f70d86 0x1fdc3bf86c30a9d 0x240407b80f112ce) (w 0x233c17e80150992 0x130c1d1881d0d42 0x220406c81d881ef 0xf451082cb124a)))))))) (q (q (q (q (q (q (w 0x7c44e8832c85fb 0x233c51082c505fa 0x1efc39b80151d86 0xbf438388b885fb) (w 0x233c01e80151d86 0xc8400c896c85fb 0x1ae470987f50e42 0x2494440833b0672)) (q (w 0xb3c1b4814b119e 0xdbc1b688cf047e 0xf4167811719d2 0x4741b443a3919e) (w 0x48418082ea8a9f 0xcf42a742eb807a 0xe8c07c80fd107a 0xc4417588cf007a))) (q (q (w 0x98a1d1c8df01ee 0xe8c15642639976 0x119a1d1c03d01b2 0xec405482991502) (w 0x7c41df89811036 0xcdc4cc8d1702e6 0x197439c829f0446 0x1cdc2db89251102)) (q (w 0x25fc49888cf0f7e 0xcac1a087f70f82 0x3dc17e83a31172 0x3de350803d11be) (w 0x24fc4c48af509fd 0xc0417589790116 0x3dc47882c50242 0x32aa045c03d0d42)))) (q (q (q (w 0x4864988a0d14b2 0x16d445f87d10c99 0x8346d68ccb066e 0x47c5f880150242) (w 0x48648088f1107a 0x1924175c6bb178d 0x149c4bf81730136 0x28644b685b30a4a)) (q (w 0x24c47658d670fee 0x47c47889251102 0x144466542fd8296 0x190c175432b841a) (w 0x149c4bf81730136 0x25b42d981210a4a 0xbf46b387f71432 0x36400389311d96))) (q (q (w 0x3dc47889251102 0x22c01e86a1119e 0x52c41e8901023e 0x47c5f880150656) (w 0x3dc4788007107a 0x263a090c901007a 0x3e40d083870606 0xab407e81b90aea)) (q (w 0x1a8401e88df01b2 0x422175c1310116 0xbac09040c38186 0x321421d85ae8213) (w 0x6e42ba819f0186 0x1eb2061c00b01fa 0x3c413985530b8e 0x15d406181a1033e))))) (q (q (q (q (w 0x237c16e80fd0372 0x206a061c6a1119e 0x259c3628bcd115a 0x3c645c88f10256) (w 0x6ec40d80910a19 0x22e416788f101e2 0x4ac061883d04c6 0x3dc08488b9059e)) (q (w 0x240401e86a1119e 0x3c649f88f08187 0x11ac1dc821f12e9 0x1af437e8b9f03fe) (w 0x5cc04d844b0d76 0x1d9c5f88a1912da 0xc8410e814b12ce 0x3643fa8a830e42))) (q (q (w 0x246c47889251102 0x233c16780f70186 0x2404095803d0d42 0xa7c3de876a8213) (w 0x33640db803b1e7e 0x1c00a80b31eaa 0x184201dc1310016 0x2472059c9f713fe)) (q (w 0xec0a88f5500f2 0x3e405984c3002a 0x4c435782ad01fa 0x246c07881091172) (w 0x3dc46f80d90186 0xee045803d0d42 0xec04589d11b55 0x94a059c7bf0e6e)))) (q (q (q (w 0x30e45c883d023a 0x30c79a80fd0559 0x233c46f80d90166 0x1324045803d0d42) (w 0x1e741fe403b8076 0x2404099846c8117 0x3cb44a389f08167 0x3c62c8881a8187)) (q (w 0x113207ec93711e1 0x426467803b1496 0x206a090c1b9126d 0x55400a82b108fa) (w 0x6e407e41098212 0x4ac2e3881b15a2 0x16c207ec1091172 0x198411a804107ea))) (q (q (w 0x171c07e89010266 0x321207ec0070372 0x3c1445c4105820a 0x3f608480fd107a) (w 0x196a084c03b1d06 0x240408b890f0ac6 0x3f473c88590256 0x932084c1090076)) (q (w 0x55400a8c2d1136 0x42445c82f90076 0x311c49c41a181fa 0x47c3328765107a) (w 0x2404256854113ba 0x216448785630342 0x42445c803b1cf2 0x39a445c41a181fa)))))) (q (q (q (q (w 0x8d454c8608846b 0x206c2b189c7002a 0x216448780b30cde 0x68401d80fd1cf2) (w 0x1efc1cd8aee846b 0x24944408939008e 0x2cc42c803b121e 0x9360a580fd0342)) (q (w 0x107419b8ca90b09 0x216448780470e72 0x68411a80b3049a 0x1b52023c03b01fa) (w 0x11c41e80d90a7a 0x3f40d0803b1cf2 0xe4c043847a808f 0x15643a48e3d0eda))) (q (q (w 0x143a059c14b0aae 0x52c52b40fd8266 0x6860a585188267 0x1aea001c14b0005) (w 0x52c35e42358296 0x94e0a58b88849b 0xe82131c14b0e91 0x52c3a642738296)) (q (w 0xbae0a58a0085bb 0x1bc217cc14b0e9d 0x52c35842fd8296 0xd060a586b48657) (w 0x31821cdc14b141d 0x52c4eb43a18296 0xefe0a587028747 0x5920f9c14b03e5)))) (q (q (q (w 0x52c6f841658296 0x10ee0a58df487eb 0x38f2236c14b1cc1 0x52c70944c38296) (w 0xb660a582d88a1b 0x14ba28cc14b170d 0x52c14245258296 0x149e0a58a54850b)) (q (w 0x14ca163c14b058d 0x52c5cf452f8296 0x15060a58d3a8a67 0x159a2a7c14b1e8d) (w 0x52c12f45578296 0x159e0a5888684bf 0x25c22c2c14b10e1 0x52c3c845918296))) (w 0xb5f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,963884132261617799),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1425454),(17,1121523315909451977),(18,136901345615986),(19,515043206896254627164032450700),(20,14161666199),(21,136903090692231),(23,986405980367118482),(27,8892371076209278574706),(28,389297983337239243640005395209081587908614),(29,16107921555),(30,1794162),(31,1116995523670302840),(35,16107970707),(38,2332724721747608004249687077437474),(41,9187577558973267239027),(44,981898531508928527),(46,15906488491),(48,1941675),(49,117661972979858),(52,5301985306),(54,1121499123834839191),(55,936862535705043083),(56,377),(58,9150517408498885935224),(59,27649843255),(62,8892371099300633370793),(64,63173310847859545213141137),(65,40047192331988312521137636160897663115),(68,19194372110),(69,1589871283842539546),(70,12618117929805699014681),(73,14362787926),(79,1035928528602734689),(89,3189142692455423422939808329155570991211143183),(91,981897980947062810),(92,72846340961487379489980587),(93,72845455409661261185933454),(94,6789090952341408063631),(96,14430027790),(97,66526292402190),(98,74962293196215708481609896),(102,4543695556892443121413238981492870),(106,299611716231585570411598069777),(107,104584702257691367991533587),(119,14429872275),(120,1080943081513672763),(121,56523960509000858683441290),(123,131956093870227),(125,522480784801194013),(126,118211594100883),(130,4462657536921223530864991035064458),(131,8486204898674880069660),(132,131956496031799),(135,74961887300266249642098785),(137,13355960679953819361322),(138,296761785104262134830914751935056557793395),(144,123708950945945),(151,118477903405421912725274630),(153,30225064163442219831934982),(154,100617260679225),(155,968367938397724810),(159,1099004767009914994),(160,9150670554527729844392),(161,117659959230615),(162,12618090910408166268998),(165,67),(166,100948589850123809736286222),(167,11437526324480443850790),(168,14228750536),(169,59379735453738),(170,131953946189999),(171,571996610096520293058740609162),(175,815239503753166984),(178,1841990941238583302),(182,118211594543305),(189,517964540789874714),(191,1237006),(193,136904768463029),(196,119857237680263),(197,995415378846400626),(198,123709286916303),(199,391843957128241166),(201,9187320822454533054599),(202,544998783407841367),(203,1121523862779265176),(204,100063209275446),(205,8523229028602338467990),(206,9187564043225106022514),(208,14942407690241203429452),(212,6973711529761297465501),(213,14362820694),(214,50033080901658),(215,32438411804694),(216,19193348110),(217,19193315342),(218,113652235457531251960594505),(224,6577274922),(227,7896138809287613046923),(232,91819019944070),(233,116004315774998),(234,98416089710726),(235,124804368777350),(236,247605841431588446700726140946),(237,14905419600110310195234),(238,66496713050082214595928203),(239,95117554827398),(240,99515601338502),(241,8486344547104082747565),(243,53332219920413),(245,1121528812594897041),(246,121509928083591),(247,69823509827029160740732951),(249,255045873156951779398740230154),(254,846853145309220565352855535686),(255,10847144907794660253702),(256,10847144912192706764806),(259,8486434621845811880075),(260,1859771),(265,8486340006663701348390),(266,1035923583082487942),(267,1035927981128999046),(268,8523206506205483950226),(271,1504253408134668358),(272,891425031574011810672575840326),(276,1085497268072366249),(281,8597025012095827361942),(282,1823976541990764550),(283,9150666051479267647654),(284,136355549880457),(290,51509958133631061579194132508990128138),(291,1013409982253522998),(294,1841990940500246534),(296,886434588225968631786351575087),(297,15090724729618878808074),(298,102266125508746),(299,12766227882770520727611),(303,86744117343064128867246106),(305,1787984033285242952),(306,517946396431999002),(307,824254950284402785),(308,436899196600451098),(309,123707273224246),(312,1121528813870252205),(313,1805998431794724936),(316,8486470643495065673878),(321,1288079526509109295),(322,15238852620565615075362),(329,792729753094307879),(330,9150666051479267770566),(331,792729752825872427),(342,1080966175620227090),(344,385041),(350,8892172917275381571719),(351,131956025548847),(352,1085484072322023622),(355,2028387053914156230609478617219078),(358,132506252378321),(362,11289668611578937106450),(363,6863017558368448749683),(364,34456525915544701768908806),(366,1824012830304206920),(367,100617462112370),(370,53332421566523),(371,100617327632498),(372,1121528812595175628),(373,1747451636638908488),(374,950359589014364275),(375,5050916743394753519215210799349875),(378,4462672391598191393412995985096819),(379,136351656902713),(380,1837523629186318408),(382,1769969634775760968),(387,1121528813869998255),(389,136901882740917),(396,85232590958001442349342730),(405,1751918947952836614),(408,1121528813870080169),(416,1769933346462318598),(422,614054529363309102598229131288),(425,8080619774019407945867),(429,103371201177185291808202822),(430,8486322025807343861928),(431,9150620991290315456632),(432,136351858475160),(433,8523413677836462268531),(436,517946396499173398),(437,8783244030076981211564326233784343),(441,1040455772629557383),(451,66497783078335928956305556),(453,196819494412358),(457,157236270325771),(458,1841990940970115082),(459,1085494515534733454),(460,1085497266796888209),(461,1012735900393213761052850970642),(464,1824007879146037254),(465,1842004685469474822),(467,1121528813467541680),(469,1035947767908229167),(470,1121528264047370354),(471,121510733349021),(473,63228026216527),(477,981898531509198990),(479,17531121683048928624328710),(480,12027664488512367419398),(481,12027736546106405347334),(482,120410953375858),(485,50031738945558),(494,9187564032779745616045),(500,16617317561419301641822431885672923142),(501,113652309244507546731610184),(502,9187564043225575850098),(504,1085487920612253835),(505,131953543487632),(506,1824012831176761416),(507,100059517763601),(508,1450040),(510,1927641255895326746),(511,1612415116274950179),(512,121510196502728),(514,2028466290842674116885172300431366),(516,190221619183627),(517,12175256455500821782538),(519,9187564043223227007144),(522,1860104848973357073),(527,69521278376647797054750835),(530,199018181959757),(531,136905640812658),(533,6107512851),(534,157236001456153),(535,123709018407069),(537,8302030246898272804978),(539,6863013050369096867955),(540,1085497268072366281),(541,1837523630058872904),(542,98968060395688),(543,8120967260),(544,747790745615525802459376517167),(547,136905372598441),(549,3579064714900919205903),(550,12281405466),(551,3758309398),(552,1504246261309063182),(553,1504246261309030414),(554,1504245711217672206),(555,123709487775768),(556,75264524642109966758838415),(558,32438814629902),(560,67707889642668919230169110),(566,1823983689890152463),(572,932341891634405515),(574,15100780689),(576,65894168840374084862853258),(578,1121528814205788361),(579,12987516754064487088144),(583,9187564043226314096814),(584,463901001410535466),(586,1040432131049119883),(588,9187559539076192723097),(590,8855486617253091852491),(591,8523413693780991590574),(592,594279228978066643760893263987),(593,72543814313632103021019278),(595,132506252443860),(596,517967839459205205),(599,1441288235234279520),(602,1085468127255666827),(603,12470512451469814947858),(604,12470512453668838203410),(606,118211795902578),(608,886434588078223542410834993168),(609,1751930493898776586),(610,117112149532786),(611,136355885195379),(613,8523364149785433104498),(614,981902380739747955),(615,132505379938511),(616,810744701695393960),(617,981901281160478835),(618,981902380672106611),(622,463901001343385614),(623,842273747646120104),(624,991287),(625,123709018054801),(626,6937391256114866212516770131591240),(627,100617461899411),(632,8043708259924848369686),(637,1035946126091075698),(639,134704402956403),(640,1540279456911474758),(641,1540279456911474710),(642,1540279456911376406),(643,1540278906820018198),(646,1751932692922064902),(648,1859699),(650,43985767284783),(652,222853085496281288740656267279),(653,66528238960695),(656,1585320400987488281),(657,175938505408694),(658,15052993577442018426905),(659,30225322440375600232480786),(663,297135835857889432578000748568),(664,9596960790),(665,15052993577442018517068),(667,157240296857617),(668,53332421566489),(669,208928686153820),(670,1532018),(671,1558296054712647754),(672,193132550029904561722414415878),(673,1558296054712582170),(674,1558295504352788506),(675,414381199000559658),(677,121510196109427),(679,15054128486197920202831),(683,123323420558933362234490909),(684,117269494288334069109948482),(691,6490618679009670944675045608464390),(693,1040455770481967273),(697,436899746691629073),(699,9187559539076595515507),(700,74962293209700666021634215),(701,132505983885488),(702,62478746290117686321509102737349476406),(703,136905372393641),(704,123160135155868),(705,10552501493742019657754),(706,1010265461993558870818063736842),(707,7785422939),(708,436896997912944662),(709,12987052816778924777545),(710,359),(711,130870426281324815894020138),(712,143617366974359995321851920390),(713,1121514517198987417),(714,1288077327485755417),(715,995415378779332723),(716,1013431426891784399),(719,1558296054712623130),(720,15235178610),(721,193520556802128),(722,75264155675692297979297873),(723,15975704552955713871886),(725,1117015867520909405),(727,14352854951277334020113),(729,47834259308566),(732,16443531378),(733,71333560143779537324466315),(734,1121530463741853896),(740,932347389729431687),(741,75264524642109967228846195),(742,1040432681274695731),(744,12281405469),(748,684626311486234648),(749,544988887400505399),(751,123709756219537),(754,8892366595152122929266),(755,282281462117727569248688291862),(759,25502318637),(760,1621353597059530792),(761,1837534625711849512),(764,6863017558367844589683),(766,9187564043223428407410),(770,136904768413849),(771,1666451723256750181),(772,131953677688890),(773,1080992019110232232),(774,1414193508872790042),(775,72846267147483441855578226),(776,1117024664419754081),(788,846820805547273054910897397778),(789,16108069036),(790,14026547291),(792,6863013053118949515321),(794,15089887040847741313058),(796,569516195771272647961903939699),(799,14631256179),(800,7932937721842857205875),(802,136351657083024),(807,63779392602162),(809,136905641074802),(810,1085463728604979342),(811,1035946125889773774),(812,199017712181283),(814,48),(815,1103499570611110003),(817,136904768651379),(824,98967590625448),(825,981902930495455347),(826,1121528813870293106),(828,136903225057395),(829,981902930294153331),(830,8892267494516890919078),(832,1085481322938507406),(833,1080967826297389200),(834,74962293214230107460862152),(838,8302003222002040750194),(839,7785513016),(843,123709890977992),(845,1121530463204581529),(846,9150670554529072283848),(847,136901480063090),(849,981902930159935603),(850,6863013045421294633075),(851,123709890822301),(855,432),(857,8486466158039661658246),(860,14315123789751604543522),(863,15089887040847405711394),(864,1666430276203339874),(865,3481903),(866,3514655),(867,3547451),(868,117270269065076169429549090),(869,9187559539075991535731),(870,19194372239),(871,208928686153949),(872,14020507366508054077548),(873,6789217058629136621718),(875,3318043),(876,3350811),(877,569508639874179046496250486899),(878,12323713188934277783569),(879,3383583),(881,1121498023584948377),(882,360331405596770321),(883,1117015865104793657),(884,3547423),(885,14499591230488700059682),(886,1116992773615460380),(887,14794739135668052885538),(889,3187015),(890,70125962498741015371522135),(891,3186983),(893,14429634631),(895,247605539200129040543652315146),(896,136904768725107),(900,132505379938449),(902,3547439),(904,247603725700719154157431570448),(905,172627285393455),(906,3186995),(909,3350835),(910,3383607),(911,136354072313911),(912,3449143),(913,1040432681274695830),(915,3547447),(916,21475287093),(917,3383611),(918,3959832602),(919,208923920892012),(920,172629432950834),(921,1117012562409168989),(922,118211393020039),(924,56),(926,26391433494542),(928,3547457),(929,954879131560116373),(930,75264487744095128156168307),(931,3219787),(933,3285329),(936,2332724718724998253256490438705158),(939,3318109),(940,788210208669253766),(941,1035908187906162790),(942,12212194965348715659298),(944,3383631),(945,810744151738220686),(947,3514703),(951,927841588460568591),(952,3187027),(954,131951194357894),(956,3383639),(957,34760011924705551143452694),(958,3449175),(959,3514711),(961,9187564032779745624237),(962,1117005966950203407),(963,132506251927705),(964,64985297241889629805297678),(965,3514715),(966,981868289771388985),(967,1044962122311065775),(969,846825948315481241548315213846),(970,1116972981198831736),(972,1121528813869342812),(973,13208413748962376736809),(974,3514721),(975,1396163716999209010),(977,98967926169768),(978,1040455772629491847),(979,1288077327485820945),(980,104580127140965141401460814),(981,3449191),(983,190221619183645),(984,8486322008206566809616),(989,6973711533059362496566),(991,413),(992,3481963),(994,157236001693722),(995,409871001766641678),(996,132506654736553),(997,8523413684433464967302),(998,3449203),(999,57491443542417847953778846112267059206),(1001,56221766010635193634177072),(1002,8120623152),(1003,24294293539),(1005,123705259122711),(1006,8486515702034012422344),(1007,68010231737543660301041803),(1008,64685206127272410331078795),(1009,48384350666807),(1011,177),(1012,3357699279667998572614),(1013,414381198798962702),(1015,8892168412026620747834),(1016,20106885878558996460207921833785753618),(1017,117279012911864392695742502),(1018,420),(1019,424),(1020,4243215057748501389391),(1021,75264487744095128089059443),(1025,1103500118286458995),(1026,1040432681274704047),(1029,986406529585971350),(1035,810742502202146832),(1038,116562259992721),(1042,1085491219147604110),(1043,616566683599636299254683041907),(1046,927821796849270799),(1052,74962256293718162583183475),(1055,13651707639209487392818),(1058,7785363769252576936051),(1059,995415928132460742),(1063,123708481183889),(1069,6863013053119621095596),(1071,1630356946144419851),(1072,824241204979908742),(1074,98967590600871),(1076,837749804301860922),(1077,9150670554527931392200),(1079,1085485721588998279),(1081,569518312461471699435135221875),(1083,981864992377716826),(1085,1117005965138223182),(1087,9150670554527931400392),(1089,190221619159069),(1090,1121528813870276723),(1093,72844680538322124993282214),(1094,6863013051470286495859),(1095,1558295504352829499),(1096,3813563557349565451057300626683036591835922438),(1097,123709756670152),(1098,856720401243530424248489656346),(1099,1121523314097250473),(1100,1044962121035997319),(1102,118211392749703),(1103,1040455773166362759),(1104,1504252308622983182),(1105,69521278363136448215449715),(1106,1080961228623446157),(1108,50031738830870),(1114,1085466478256726191),(1117,1103481976277581939),(1119,1950154857059385366),(1121,9150593984536695742522),(1125,842269349062525062),(1128,134704335847539),(1130,8523382168583600005267),(1131,16644964534),(1132,117570950790810154263920663),(1133,284757040223115861970487885846),(1134,1080966175619670042),(1136,9187460449436949430387),(1137,5801016763971785360787042075852817),(1142,916145150349553544317935140914),(1145,61964384938171274156474513),(1149,132506252435616),(1150,1103501769634365555),(1153,111834493787456354669977650),(1157,8523382166934332252302),(1160,118209782112370),(1163,1008905284121591904),(1169,1237135),(1171,123709823811791),(1172,113647919167146770964578360),(1173,9187523502032567820403),(1175,136351656902704),(1177,74962293209700666021634190),(1181,63229167198250),(1182,8486430078658799058986),(1184,113813011112078),(1185,1612416773058781282),(1186,32439351459866),(1188,1080990366620311591),(1189,9187559539076595622088),(1190,4462635249165255837419295248351370),(1191,8486484121854327513130),(1192,12987624852550708895836),(1193,157236270161942),(1194,932357836364963985),(1195,29058596912),(1196,30789546983438),(1197,3449209),(1198,30239791308823),(1199,1008908577555570715),(1200,3383599),(1201,193520556769360),(1202,9150593986729276547159),(1203,428),(1204,837748700830187535),(1205,6107389974),(1206,180238),(1207,50583642456090),(1209,6510305360),(1210,6510313552),(1211,6510280784),(1212,120410953146515),(1213,72538648572195291275821096),(1214,1378133375638200343),(1215,3481959),(1216,63228831383590),(1217,8486326530506415587462),(1218,69521278376647796853375091),(1219,15503909071),(1221,66497856869814173953056908),(1224,9187564043226314039467),(1225,11142297321521979711530),(1226,211692274780913678),(1227,72846525428928117323718822),(1228,101167351160858),(1230,157236270161934),(1231,1040455773166624934),(1232,1360119526280519694),(1233,7637848342013284106256),(1235,1013423728900579470),(1238,64986515114354248252702858),(1239,1085481323408703627),(1241,78618839875606),(1242,1288082823433101326),(1243,14429577351),(1244,32439351525418),(1245,136905372786872),(1247,132506252337312),(1248,8120967259),(1249,8523220017002955890714),(1251,3154329617),(1252,3481935),(1255,7248511024),(1256,2621625),(1258,252231819058135054),(1260,3416379),(1263,1008886590141939808),(1264,66528171720760),(1267,157234122432534),(1268,1445703312900284454),(1269,69823804979453883109982342),(1272,157236001693710),(1273,463901001410535438),(1274,995409880751382726),(1275,1040432131183337622),(1276,9150593984536427307062),(1277,436897547668373521),(1278,3416445),(1279,1121496924475826326),(1282,3416411),(1283,9187527987488173162550),(1284,2040052),(1285,936862535235518603),(1286,416),(1290,1044962120432017583),(1291,1040432130981970062),(1292,213014),(1293,8892344067255361183910),(1294,12322888955985366491143),(1295,846849518089030855946956030024),(1296,3959832618),(1298,127008023109782),(1301,1116994974383554617),(1302,932347939015483531),(1303,63779392733266),(1304,1085468127255675049),(1305,118211795673235),(1307,1035930179346415643),(1308,1121523314164433063),(1310,123159933321309),(1311,1080987070167130256),(1314,981898531508961418),(1315,968388282986643591),(1317,131956026589211),(1319,100952906816085069752877070),(1320,7785513052),(1324,3416435),(1325,1288149350664855566),(1326,1360119526213337102),(1327,199025228611682),(1328,26391433527310),(1329,3288653839),(1331,175929980952593),(1332,1666398390298755122),(1333,837765749099577482),(1334,136349642858551),(1335,1116994973847191595),(1337,936862535705018507),(1339,13208332681418425950255),(1340,175929981067312),(1341,29922832695026112912244742),(1342,8121114716),(1343,3959808017),(1345,30790016974870),(1347,8855486620552029077654),(1350,103915594293390),(1351,96218677321870),(1352,1414193508872806426),(1353,3416427),(1355,544998784078979163),(1356,6174761019),(1359,127008760782983),(1360,3959832623),(1361,132506252443855),(1362,131951059410991),(1365,118211393167510),(1367,1040449725315760270),(1370,175925551767569),(1372,1085485721589465289),(1373,63228831416362),(1378,121510666264714),(1379,74960263838165128617181336),(1380,53332421484570),(1381,3959767066),(1384,5301780497),(1385,11142914386688873906190),(1386,6107389999),(1389,1085491220019650705),(1390,16712106153),(1391,819734300642893839),(1394,63225878470682),(1396,86446239810705910840016943),(1397,50583642456143),(1398,53332421525578),(1401,157783878352922),(1402,1080987619922919581),(1403,131955624083656),(1405,1121528813870252208),(1408,119857236893710),(1409,132506722214096),(1411,6510305368),(1412,1288149352678916118),(1413,1040449725517127830),(1416,86446682568592477694132326),(1417,1288077326143430681),(1419,1085494518957400233),(1420,1585333595798102089),(1421,927843788289073174),(1422,10552519508142810587158),(1423,15385107038258634383442),(1424,130304208887976),(1427,157235464757270),(1428,1121523315976560841),(1429,6107144206),(1431,6107553821),(1436,91812912316438),(1437,1035946125889749192),(1438,8486466158589753508040),(1440,136905372541043),(1441,15906644173),(1442,596756620472197869228625821872),(1444,96768432914478),(1445,1121523315976364201),(1446,8560329705974331457736),(1447,13872496542762075299913),(1448,136905574195431),(1451,21475827765),(1453,25503375452),(1455,175937364091055),(1456,48384350666774),(1457,109413756493959),(1458,1085497266327126161),(1459,1049465170840576134),(1460,208914994700379),(1462,8486488679886492393677),(1463,1693481561117065304),(1466,3375152),(1467,157235464585233),(1468,208928684867637),(1472,981899081869263046),(1477,851277648030400656),(1478,96768164479022),(1479,132506722107595),(1480,2621617),(1482,199018182058061),(1486,3547192),(1489,569514684466392652439331405958),(1490,8597218666330316988586),(1491,968374537145409671),(1495,792729753094414482),(1496,1666466560019808338),(1499,108816532386240517144068136),(1500,8486488680436583743688),(1501,13208386727914704134223),(1502,75264524642109967228846280),(1503,1080987070233772121),(1504,16711614581),(1505,16711065657),(1508,1121530463137489065),(1510,157235464552465),(1511,157233317068817),(1514,1085494518957662409),(1515,118210789040281),(1516,1067467474789310662),(1518,916177787583101432530488442964),(1520,21476286520),(1521,114363102224523),(1525,127008761258150),(1528,5301985302),(1529,458800),(1530,1121528813870096557),(1534,1693419988063158328),(1535,136904768422005),(1537,50031738945550),(1538,132506990280785),(1539,1040432681274703918),(1542,136901480063142),(1544,132506654998729),(1545,14429085719),(1547,21476352048),(1549,1540294300318351379),(1551,517963990832963606),(1552,127008022913159),(1557,32438814482446),(1558,8486470650642897944723),(1560,842273746773524627),(1563,968375087236817043),(1569,1585320401255915597),(1570,886437913989574825051809439842),(1571,136905573720217),(1572,9150670557827942441133),(1573,14315123789751940145186),(1574,9187564044322335940742),(1576,136903493353653),(1577,1040445325121503367),(1578,32438814588954),(1580,1693419988063158360),(1589,21475270681),(1590,14905419600110645796898),(1593,1085463729074946190),(1595,932356186829086859),(1596,8486322025257252274310),(1597,128102769434758),(1598,981897980947316763),(1600,157234122432526),(1601,1288149352678916110),(1604,1666466560019849266),(1605,21475221521),(1606,50033080901646),(1607,113808983597131),(1608,1085481323207401670),(1611,118210788909194),(1613,132505044328590),(1614,1121528813870399654),(1616,1049465171377447046),(1617,576949579437753854169768378502),(1618,9187564043223428407462),(1619,1121520016569270456),(1621,1666395641519857714),(1622,3506273),(1623,113259361722383),(1624,117657945956491),(1625,12322888959833724805134),(1626,436897547735482382),(1628,927843788289327131),(1629,131953878859803),(1630,1008892084880891931),(1632,837768498281513018),(1634,56826413423925238221193362),(1635,132506721845420),(1637,8523413693231168536710),(1638,102266997956777),(1641,1080977166776803345),(1642,2028471242300489109506482273075206),(1643,8523382168583599734931),(1644,3547184),(1645,15975704609030874193934),(1646,123708950913169),(1647,1504252308690165830),(1648,15906472125),(1650,1121530463137620135),(1653,96768768565387),(1654,1950106471165780006),(1655,56826413423925238221193367),(1656,1035927977571672118),(1659,1013429776415981724),(1660,1292580925569687590),(1662,127558852501670),(1663,96768768532615),(1667,132506655137993),(1668,1121528814205984944),(1671,6510313560),(1673,1121499123901980838),(1674,7637758287067730985106),(1677,1121523315976298665),(1678,1013423729169260689),(1679,569519219266552935536223912070),(1680,9150422813659485626426),(1682,9150670554526656102568),(1686,1049465171444646094),(1688,96768768655499),(1690,1085491219280551951),(1691,1540347076943732806),(1694,981898531710288010),(1695,136905372336297),(1696,6510215197),(1697,927841582420713487),(1698,981886983817895994),(1700,1612351895497400358),(1701,128106460790951),(1702,6899911046515867697290),(1704,1040455772025577647),(1705,9150670554525783654568),(1706,13208337187767973437478),(1707,132502963716201),(1709,8523413690482456576143),(1712,569518312424582741825109966982),(1715,463919145969901590),(1720,66528171884636),(1721,1630356947285434410),(1722,981870491076845706),(1723,7600851288121161212048),(1724,128103306305670),(1725,9187564043226247192749),(1726,193520556793944),(1727,517964540790104090),(1733,1116992770998689846),(1735,15827824379233628250182),(1737,1085463728873414798),(1738,6899906541816393212058),(1743,360331405865205774),(1746,1585333595798208599),(1747,6899906541816393212043),(1749,968375087236792467),(1750,1040432681274720431),(1751,11437499272096421175318),(1752,1121521114201645228),(1756,927840490828922958),(1757,8486430115490425069607),(1759,119857236893723),(1762,1008926177123631179),(1763,414381198799233046),(1765,837769589873303595),(1766,74962293182698311858643142),(1767,1035926881885814886),(1769,96768433111086),(1770,963872585039691799),(1771,117659959230487),(1772,1080966172868272179),(1773,1085495067438088337),(1776,1396163716999208998),(1779,1008919572671488015),(1781,1558308699096408093),(1782,13651108585133172252722),(1783,837766299459616934),(1789,74962256293718159898493070),(1790,14316114619606535258129),(1791,1040445877024596103),(1792,842269899086766219),(1794,932341891634380939),(1796,932345739992227975),(1797,9187577559522016379086),(1800,12470512453119216607250),(1802,157233317101585),(1804,794680),(1806,1085497267669303441),(1807,91282385720947998554710030),(1809,3221405710),(1814,1121528812259319953),(1815,842269349196734606),(1817,103367400792108542871592982),(1823,436899197003194390),(1824,8486484176278274039822),(1825,1515568),(1827,136903493329049),(1829,1612416770911297606),(1832,1085494515534741673),(1833,8560329705974331482318),(1834,16712007728),(1836,108816532174561988472799270),(1841,1085495068646301872),(1843,123323642009937538569273382),(1844,5838921754),(1847,59485386955573298366970991795922845730),(1850,828762946549137542),(1852,131956026343451),(1853,53332421500945),(1854,1085497266461343889),(1855,185),(1858,1085494517749383337),(1859,206716307021912),(1861,981902378725490711),(1864,1080983765054578767),(1865,1080982120351064202),(1867,6107389966),(1868,981886985562406939),(1872,136905372401833),(1873,16949685320931284633034605010952142854),(1874,1585333595798167632),(1877,21475237929),(1878,1504245711217672239),(1879,1117005969499996217),(1880,7859141725703172726934),(1881,1121528812326477993),(1882,131953476337832),(1883,539769061058762446553242501160),(1884,132506721951920),(1887,13208386727914703872047),(1888,11585672273262237646895),(1889,131953877966891),(1890,927843781712404495),(1891,837755302261776400),(1892,981883686357368922),(1893,1080990368231252039),(1894,1085463728873414795),(1895,86445796998759657125896270),(1897,1116978477548707933),(1898,927827291655610446),(1899,131951865110621),(1902,1035951067315855456),(1910,131951059394575),(1911,119859250954267),(1916,1040455771018895529),(1917,981868287690989591),(1918,7896044216647773003834),(1919,963856092365594704),(1921,12987489696179685089360),(1922,450585),(1923,842273747645841542),(1924,74962256293718160435437736),(1925,72846267097939996992471174),(1927,981884784526180375),(1928,1116994972370288697),(1929,114855996481561209680584762),(1930,172627285393437),(1933,1117024664017354841),(1934,837765747488931879),(1935,968376736571383955),(1936,113259563843727),(1937,53332488609809),(1940,554660008236408864685138469000),(1941,15201202598604196995097),(1942,21475827767),(1943,1441288234830872631),(1944,569508639874179046496250413171),(1945,131955220144143),(1946,64987511238522682488291475),(1947,981897974974750798),(1948,12618036865563303231567),(1949,2957639),(1952,1504280895925338182),(1953,7748470262960195641433),(1954,16107552912),(1956,75263565195218960382132368),(1959,96218408640561),(1960,203417369329699),(1961,3959808026),(1962,238060374720559),(1963,1612345298024603689),(1965,1035930176594927674),(1966,66526963753040),(1967,1932087675817869326),(1976,1666398390298886194),(1978,932345739991900206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe206ac14b01a9 0x52c2ac40398296 0xfa60a583e88ab3 0x179a026c14b0099) (w 0x2ac3ba414b8296 0x3ce00580f28b6b 0x13c22e3c4890c1d 0x69c52e44f186ce)) (q (w 0x7c410680151ea6 0x233c3fb86c30d4a 0x540518f548bcf 0x2d841d88c7708ce) (w 0x1abc07b84130bce 0x3d522f6c6a11202 0x8e400a8035014e 0xf4c44c84370056))) (q (q (w 0x3dc2f687750422 0x1a9201ac6a10d5e 0xd5c75840a78422 0x2efc78d82ad036e) (w 0x118c1d8848b1836 0x206c051890b08ce 0x1df401a85e7179e 0x240435786e90fea)) (q (w 0xd607b84130d42 0x25041a98cbb1431 0x104c5e7881b0146 0x45c35786e90d42) (w 0x1ffa01ac0350052 0xf2450542398562 0x179e1588014886f 0x1e3c698863308c5)))) (q (q (q (w 0x20222f6c20d0156 0x14442f683f10bce 0x522f3c413007a 0x144420985ed14fe) (w 0xd4a307c5e7007a 0x8400e81ab03a6 0x8d44cf8beb0ffe 0x297463681f102d2)) (q (w 0x200402280851342 0x1abc38683f1102a 0x31b428e83f48043 0x11a41c7897512ee) (w 0x209423189a31026 0xb2c169802108ce 0x1efc5508f530e6e 0xfc43078801102a))) (q (q (w 0x14442f680150b9e 0x1a842f38413007a 0x2ac4918f308043 0x2c00284f70d66) (w 0x1b6a0e9c03d0826 0x179e36281b3022e 0x2c04280ab12ce 0x231a2f6c021007a)) (q (w 0xbba307ca19197a 0x15fc14f833719d6 0x3b4c2a9865d071a 0x1404f89750aaa) (w 0x45c30786af0e82 0x12ec1a984bb0a1e 0x20942318469099e 0x74c0d58ab9007a))))) (q (q (q (q (w 0x1a842f684130042 0x74e3f38cea8043 0x540b1802111b9 0x30ac42c42ef83a6) (w 0x2ac00a8aa5119e 0x15fe01080850146 0x2d2c12582c31a61 0x17b650b820d1bf6)) (q (w 0x1a62321c88d0585 0x5a4565465b86a2 0x7c408382130cc3 0x8ec12586431a62) (w 0x229470241078762 0x17b40838067151e 0xf4288841318ee 0xbbc2bf80211e8a))) (q (q (w 0x104c557803480cf 0x15fc0108015007a 0x104c00286b2820f 0x252c308860e8427) (w 0x3cc42a985ed822e 0x118c245881d0976 0x1408382131282 0x8401e84130016)) (q (w 0x41e03382ef0afe 0x12ec2a985ed0a1d 0x17b60a884130426 0x17b410687e71a61) (w 0x41c4aa8d1d1282 0x104c177857f00ce 0x184448d40678042 0x84c25d89270d96)))) (q (q (q (w 0xebc0148845041a 0x104c055894106a6 0x41e0338021007a 0x18e20b6c16d06a5) (w 0xf4002816d0052 0x259c04285e682db 0xf4005816d0426 0xbbe0428ad282db)) (q (w 0x5b400a80350079 0x261c0108067020e 0x1a84033810702da 0x331c3a288d68043) (w 0x85c6a5822b03ca 0x31e412587e71a62 0x2abc63b8005007a 0xd601080ab0826))) (q (q (w 0x154a033c12b0b65 0x2c51f84a300c6 0x104c055806388c6 0x331a083c1d3006a) (w 0x27e20b6cd311a96 0x1e0428085070256 0x57417b41e58126 0x22140f28957066e)) (q (w 0xd4c08684a50052 0xa7c31980b90106 0x31dc1d8800d02da 0x133c01e85110042) (w 0x1acc1cb804108c6 0x20940028941006a 0x2ac20981d307e2 0x20c15784788107)))))) (q (q (q (q (q (w 0x375c37a8b608107 0x24c1d7810d03ba 0x574063815a8173 0xcdc0a380cd0216) (w 0x347440e80b90e72 0x352c23183b11282 0x8641028c770042 0xd4359800b1a62)) (q (w 0x1f9c14c8057000a 0x15e055841303a6 0x129405cc0671171 0x15c08386970aa6) (w 0xd404981d30106 0x2ac63b89410762 0x2e201ac0210826 0x12ec04984670762))) (q (q (w 0x842b88553094a 0x118a02bc413104a 0x15e2098057031a 0x15c27b841300c5) (w 0x1f54365844080c7 0x118c51f86a11172 0xf4357870d1282 0x104c0318093155e)) (q (w 0x5455280570042 0x25d43074063806a 0x2d443224083822e 0x13bc041880b0426) (w 0xd40108555075e 0x11fc234894100ae 0x18c23184cf0d42 0x221432240838826)))) (q (q (q (w 0x20c2a984bb0426 0x18c23184cf007a 0x18e01a80210826 0x11a4041c9751235) (w 0x154c2aa869708c6 0x2e603183f10826 0x22c2063ced712e9 0x375c0ee80c70256)) (q (w 0x12ec3bf80930a0e 0x11a440e896709da 0x104c23384630762 0x129403183f10042) (w 0x15c05c85490172 0xd4a02bc4131282 0x10da017c00b005e 0x18e01a86970b32))) (q (q (w 0x1c3405ccaa51c3d 0x116c24487cb0d5e 0xd400a8021000a 0x1a8402b80a3010a) (w 0x31e2d4803d0a22 0xfbc3868b030171 0x5435088470d5e 0x1a5c0518085006a)) (q (w 0x31c03180210b32 0x102c30e406380ae 0x9f400e824d0ebe 0x6c406d8a5d0392) (w 0x259c362825112da 0x283454987f50f56 0x2e6357870d1c3e 0x2e2063c94905dd))))) (q (q (q (q (w 0x54431085eb083a 0x133c55c863b0c7a 0x1c3470f829f018e 0x1a8428889eb0d5e) (w 0x1429a84450976 0xd400a8021008a 0x104c01e8057010a 0x1b14044850e8173)) (q (w 0x21405c80cd92ce 0x116c78540b980ae 0x1c046b88ec0820f 0x1b1c2a983530aaa) (w 0x117c31786211922 0x104c002829f020e 0x1c340428e1f018e 0x1a8405c803d0d5e))) (q (q (w 0x8401a801500ae 0x3d7476e864a821b 0x1a440d28ec10cce 0x129432f854909da) (w 0x2c3178ce1021a 0x1f34363806300aa 0x11a416089af0fea 0xa7c063810708be)) (q (w 0xf4357870d1c3e 0x5404280210126 0x15c05c86a1006a 0x1302083c413000a) (w 0x41c31b85eb054a 0x1eac70f829f018e 0x5435787f50e1a 0x15c0518085006a)))) (q (q (q (w 0x31e010803d0d42 0x259c36289f10fa5 0x13b45c581a4820f 0xd41d78353005e) (w 0x2e402b80550146 0x8a431d829f020e 0x24c35080a3010a 0x1f2c22d83c90172)) (q (w 0x840028035018e 0xbe02b803d0a22 0x259c36289f11171 0x16146b84055810a) (w 0x372c45e82530c3a 0x27c443188b31162 0x2a4c4b3879d0d8a 0x123c0178621141a))) (q (q (w 0xf428880c700aa 0xd400a80450d42 0x24c0318057010a 0x25b2017c0210172) (w 0x260440c40578256 0x259c3628e150f62 0xfc423383b1007a 0x16c0b180210826)) (q (w 0x18e01a8015005e 0x58c6e58371114d 0xbc0c386af0d8e 0x2e601a80150042) (w 0xf405c8265119d 0x18c01a801502c6 0xc82031c02f030e 0x2b2c45340b985a2))))))) (q (q (q (q (q (q (w 0xd473480151b96 0x2abc049818702c6 0xbc02d841300c6 0x9741df40218042) (w 0xbe2018d730c32 0x352201ac20d1949 0xb743db40638b1a 0xf7c2118cd4818f)) (q (w 0x1a2c323831c820f 0x112c4b6410d867e 0x8340548654828f 0x23042ca882a82b7) (w 0x296052865483a7 0x38ca0eec11f0ff9 0x231446088cd1baa 0xee460d851883cb))) (q (q (w 0x32ec46e42059c66 0x85e203885e8427 0x8661b6804f06dd 0x8a639683151431) (w 0x35c2115c32b0d71 0x145c20242518aaa 0x12b406b87e90a3a 0x1dfc36283b90ff2)) (q (w 0x260206bc9670f16 0x3d7c4b3425d83e2 0x376445c42658772 0x66e0cd87228533) (w 0x11ac228842112e9 0x3a12160c9670ece 0x26c3e742b98572 0x31b460342ef8362)))) (q (q (q (w 0x46411a4353853e 0xe5e50a801486df 0xefe04d83bd08a9 0xbba1f8c8a1121d) (w 0x2ce50c81b10166 0x26c097c341025d 0x104e1c9899d12a6 0x1b14235846f0165)) (q (w 0x17a2059c9670f16 0x20d21eac21107aa 0xd043a9441d88ae 0x11065358014886f) (w 0xa6c14e822f0f45 0x34c1188042845f 0x36fc57240cf819e 0x426084877481a7))) (q (q (w 0x12f409fc653027d 0xa6014850a8463 0x1a9c14dcaab078e 0x112e0548014878f) (w 0x52228c6bf05f1 0xad400a445f9d9a 0x13062528aec88cf 0x444068805b0349)) (q (w 0x16e002800b0086 0x146ff83d30901 0x2864609896e8903 0x14141ef896289db) (w 0x13be2b4843b0a66 0x1c9c0428f1d0641 0x17c2280c6af12da 0x286216ec2dd0f6e))))) (q (q (q (q (w 0x6c4c0457182e2 0x1440e0457f8032 0x4ac1904585809e 0x166616783208b1b) (w 0x79e42881e7120d 0xe6e09284fd0735 0xff63c5811707f9 0x522f3c2af0029)) (q (w 0xaf400a42498492 0x17b644b8014857b 0x52e43a814b1219 0x183e48983b311e9) (w 0x1c843be810d0a05 0x1346c7410d92b6 0x16140d8404d995a 0x12421188908c6f))) (q (q (w 0x343c3bf83df0036 0x259c5b08a1912da 0x21d44848461120e 0x21b40834461983e) (w 0x51c687897711d6 0x28644b680490036 0x1264b3877f0a06 0x359c3bf88e90a0a)) (q (w 0x51c48c410792ce 0x1502083c10711de 0x1bcc2ac45038036 0x1dfc0a283df09ca) (w 0x5164b38d0f12ee 0x11bc0fe877105d5 0x1df44e4821f0aca 0x1fd43fb8d0f12ee)))) (q (q (q (w 0x18e6639801489cb 0x992322ceb30029 0x1d4404b81b100a2 0x272410f846f1e72) (w 0x25dc09486e90efa 0x1abc3fa87f71a1e 0x1bf2028c3b91ace 0x7fe0ff8647846a)) (q (w 0x1b4a32fc95f120d 0xcac6fe435986b2 0x1d0437481b30252 0x258c0b781730f42) (w 0x1dbc403847313f6 0x19be45588631166 0x16621b1c3631e11 0xec3ba45998256))) (q (q (w 0x22dc3d388188d17 0x1ad6095896a8d63 0x14cc09281290499 0x5160a288db1592) (w 0x4ac43180511155 0x78a35bc12b1166 0x1adc08341e3855e 0x296414c8902820f)) (q (w 0xcac3d94299941a 0x243c0788608855f 0x182611a8c6c81e3 0x212235bc3b3115d) (w 0x1aee13588af1bd6 0x1af60e581c90511 0x2252369c26b1091 0x8bc39146d58f8a)))))) (q (q (q (q (q (w 0x27e433788bc8db7 0x1f8a337c1ab114e 0x27c43c2851f0092 0x259c362866f0256) (w 0x33e44f840498356 0x1bc6150858e8cdf 0x1bd632e82410d5e 0x1a9a37ecb571895)) (q (w 0x3a1c49647038bfe 0x8340cd86da8e0b 0x25d422485428337 0x21432a87848a87) (w 0x45c042819a8cab 0x259c3628a190362 0x1abc3a08b5e8db7 0x3a6479688d28e0f))) (q (q (w 0x1c2e357874102ee 0x1b140d8855b0a85 0x3cb4458454392ce 0x1c2c2a184ae8e47) (w 0x1abc3a08a0d140a 0x3cb445744af8e0e 0x1c1c25789130e17 0x234a257c6af0e82)) (q (w 0x1a44ce865f1382 0x5404e89670d8a 0x146c10044af895e 0xbe437c85f10cd2) (w 0x7412683410f72 0x17c652e851b8546 0x36942c587f115d5 0x156c6be88c911a6)))) (q (q (q (w 0x197c0bb81711886 0x22bc1fa83528b17 0x10fc58c8b57066e 0x1e743a08e191e5a) (w 0x244c4b386af0cba 0x12bc43a8909120e 0x19a67888738895f 0x27f433487871e25)) (q (w 0x1c1e25788d3141a 0x4ec7118f4f0f29 0x270c32a8117027a 0x2a4445e413d841a) (w 0x9ac3c387da8e4b 0x1adc1a5812e8e8b 0x34c39c81cd05a6 0x25c4b587450e62))) (q (q (w 0x28344ec8e970136 0x276400a819b0e4a 0x28340348117010a 0x1c1c0bb896b1d2e) (w 0x45c4e140d3895e 0x83456380368e0f 0x2a0c04d82d88e8b 0x229c3ed896d1432)) (q (w 0x3c445f9829f0e8a 0x220c5ab884b0f0e 0x1abc3a08a0d140a 0x234c4b386c50726) (w 0x320c23e88088e8b 0x1d1400a809d0562 0x12bc06989670d8a 0x4ac44186d28e8b))))) (q (q (q (q (w 0x136c0018773096e 0x100c447859f0856 0x21404d80150336 0x25ac74b8283022e) (w 0x19641c9874502ee 0x259c5028a930d8a 0x34e25780d3141a 0x1c2e35787410e15)) (q (w 0x3bbc3c3878d0719 0x1d1635787410db6 0x2c04408849b09c5 0x1d1400a809d0562) (w 0x2c22271c70b118a 0x244a3a2ceef0e0e 0x34e25780d309c6 0x1732257cf210d49))) (q (q (w 0x27641e58731066e 0x5dc38389530dc2 0x17364c381aa89c7 0x1b8647a8f2d1155) (w 0x1c1e4698a2b13c1 0x2b54271c4e30029 0x1d264fa8b808e63 0x23043988eaf0e71)) (q (w 0xeec50b474d81a6 0x261c3a6474f8156 0x34c417381d48ea7 0xe4408b829f13ee) (w 0x1d7e1068741117e 0x1d9646388c31af9 0x1f8414f89b314d5 0x3754244876b8cfa)))) (q (q (q (w 0x341c50d8cc1069e 0x33343af87a10eca 0x8342e48037066e 0x1df6795882a869f) (w 0x20243b2848d19ba 0x543df82b10f2e 0x234c3a981ab069e 0x75a1a7c63f0e9a)) (q (w 0x75e2e48d510e9e 0x176a1a7c731069d 0x234c0d588c70ab6 0x12243a48aa28bb7) (w 0x113e777844e8e93 0x20ac79587790119 0x1d241d8844f0f0e 0x28ac09585db0912))) (q (q (w 0x6ac3a688d3114e 0xb9448f408d869e 0x176e17288b0889f 0x176c19f812b0795) (w 0x158c54c43cb889e 0xf2c35a826b1092 0x1d4c046834f0356 0x7c40428a5c811b)) (q (w 0x75a1a7c5e908ca 0x287a0ebc3cf0996 0x1bcc3b881250972 0x11dc2b282eb11c6) (w 0x25947528da508ea 0x244c4848875120e 0x1e1c77d876a85d7 0x6ac17584891a0e)))))))) (q (q (q (q (q (q (q (w 0x1cdc36f874503ae 0x1d7c1c687810f42 0xdc2e48811066e 0x23142e7815b041a) (w 0x520adc8e70c7e 0xc4431f815b0dea 0x23446280d31212 0x23604689130e16)) (q (w 0x1a4069c6db0029 0x259c3c5854282b7 0x1c2c48942eb82ee 0x113e04688ce8797) (w 0x28ac39c44778e62 0x132e4c388c28973 0x150e4b5812b0b99 0x23c4525815b11ad))) (q (q (w 0x66c00a4563811a 0x1ad679688a68b9b 0x2360468477121d 0x149a23bc5431179) (w 0x22cc431896b024a 0x5dc19f83450692 0x16d605685b48a87 0x261c0d585430e71)) (q (w 0x2342b1844f08ee 0x66a046c08d0796 0x168a0cdc20d095e 0x153a227c46b0ad2) (w 0xd0c35f84778a4a 0x31b439e44af889e 0xd1e1a383430402 0x113c1f4c3e90a9d)))) (q (q (q (w 0xd1c1c6873f0f3a 0xe541a082350df2 0x12bc1a643418236 0x15b453e43478596) (w 0x274440245439096 0x1bf432e4563856a 0x264475886d0a1a 0x25e446146f3813a)) (q (w 0x1be626185ae8deb 0x259c37487670db9 0x11cc02486fd8d5e 0x80402782888093) (w 0x386428686c8809f 0x1f6438687050d7a 0x1abc09482a30542 0x51c034845d0f7e))) (q (q (w 0x14ca364c51f013a 0x26c3cb83a3089e 0x25b40a387bf1432 0xfd41ef81fc828f) (w 0x15946258c6d0ee2 0x197421f83450efe 0x147c7ae8e19195a 0xf7e095836883fb)) (q (w 0x63a086c12b0219 0x21343c3882f0696 0x126c40682a51856 0xb4428c418f9a6a) (w 0xf7e37383de8a33 0x150e4698543118d 0x201400a8a7d1d81 0x1ce4363829f066e))))) (q (q (q (q (w 0x1554385c6af0cba 0x5a453e87248e63 0x1abc39c86c70dda 0x1cc639885550a86) (w 0x1cf64698da5118d 0x1d1647a809d14b9 0x1d146d28de714b9 0x1abc3cb870d0e7a)) (q (w 0x1e3c0f880150f7e 0x2f542fb8beb0356 0x230c383473d8a22 0x247c09581468e0f) (w 0x1d164968889117a 0x1b843a28da50e45 0x1c1c3df87370f2e 0x14445ea873d0356))) (q (q (w 0x1d166a880148e7b 0xf3448d8bd712a1 0x246c6d28938879b 0x1efc3cb83cd0356) (w 0x1cc41d7873d11ae 0x146a1e6c555011a 0x297416086bd10aa 0x2c640b4817302de)) (q (w 0x173c76a815b013a 0x1abc38687bf0f2e 0x214c0b48f528e63 0x547608b1b0e62) (w 0x1b1c14f8337100a 0x1abc385865d0e72 0x29f446945438a86 0x11418c8a688e63)))) (q (q (q (w 0x3d0c6108869094a 0x1b643db83eb0dea 0x4e4398843b07ea 0x23240c885350b9e) (w 0x1f640ad8667118e 0x234c3fa87cd0f7e 0x230c5b78b4c8633 0x1f6458c86690632)) (q (w 0x32b433387bf0f3a 0x144446088d3118e 0x19a600e812e8633 0x66a284c5091089) (w 0x1ba42b181b3022e 0xfec22a87690e82 0xec432a85090aa6 0x4f46a8820d02c6))) (q (q (w 0x1e5c257838c827b 0xd0433444558e6e 0x5404e8bf114ba 0x56c0b9816f027a) (w 0x24b444488f5123e 0x1c3418885110b9e 0x29aa09ec4f70d5e 0x2d922b1ca1700ca)) (q (w 0x17c0588417056a 0x14242a989970ac6 0x1b6c6a8826702c6 0x80220bc51107aa) (w 0x1af410d801d0c8e 0x29740b9816f1342 0x173c0ad809d17e2 0x86e357870d0622)))))) (q (q (q (q (q (w 0x764323c01d12d9 0x312c16986f30a1a 0x19745ab8a211596 0x86c475886d0482) (w 0x158a10dc7bf0e6e 0x23a42a983fb1e82 0x105c0b183b10a12 0x5436d8d51041a)) (q (w 0xf34288813d0436 0x4f64b38767011a 0x94c169c5330a9d 0x51c2278173034e) (w 0x222447a891f02b6 0x1b143df8797125a 0x2d8c1eb43cd92ce 0x2ff400a83371aa2))) (q (q (w 0x2d342f583cd0436 0x1efc3ec813d0356 0x2342a183190a22 0x17dc7298c10827b) (w 0x4f6288813d17aa 0x8fc38880b50091 0x2a8451082230672 0x247c167865d071a)) (q (w 0x24b444488d3117a 0x4f43df87370dc2 0x86e23986fc8093 0x22cc43183490e21) (w 0x3cb41c68b570bde 0xe7c5ee43198cce 0x146c3b985c50b7e 0x740b9816f0006)))) (q (q (q (w 0x297403486bd0582 0x86c18c809d17e2 0x1f943cb87371632 0x1c343fa87cd0f7e) (w 0x1c8c32e84f70d5e 0x173c37080490972 0x1efc39b808d0a6a 0x11cc18c439f827a)) (q (w 0x1f9439b86c91eba 0x1c1c391865d0f7e 0xe7c0d586e10092 0x12609e87bf0e6e) (w 0x5cc0b789250be1 0x2c6422e86bd0582 0x173c04e815b17e2 0x1efc3cb86af0e1a))) (q (q (w 0x24e4467891b11e2 0x1242888363002a 0x279a024c04911ae 0x15b44e1825f022e) (w 0x14a42a7413d82d2 0xc662278b1905f2 0xa8416586290699 0x88c40280151542)) (q (w 0x19741c6829f066e 0x1efc4b387370efe 0x1e5406c88d50356 0x84288831106e6) (w 0x1e521cfc8d3011a 0xc843d2811719ae 0x844cf81f1093e 0x8fc1b643cd917a))))) (q (q (q (q (w 0x5cc00c833b058e 0x16643e289f10f3e 0x1c8436383cd0356 0x1fd435782cf0d8a) (w 0x234c1cf88bd12ce 0x1444046892d1112 0xd241f382dc873f 0x199c4f085650d0e)) (q (w 0x132c68789770846 0x1f642e788c9118e 0x23540e842dd8f7e 0xf361b98021133e) (w 0xec40b18d370aa5 0x846a886db02ae 0x7620abc9670efe 0xd241a2865d1d46))) (q (q (w 0x73451043d78482 0x2d84094838d07ae 0xd3c12083b11836 0x11a42aa8157002a) (w 0x147c7ae8da50e0a 0x1abc38687410b9e 0x1dfc3df87d90f2e 0xe7c16e831112ce)) (q (w 0x144402483cd0356 0xe741f54157811a 0x6843da81690ade 0x76c37585270eae) (w 0x17bc35483490852 0x199c1c68b5714fa 0x21e448a89df01b2 0xb741e681ab02ae)))) (q (q (q (w 0x144429a85cf06e6 0x1abc3a0808d0042 0xe7c3df87e50fb2 0x2d3c2be41578092) (w 0x147c08686670343 0x1fd42e78f5d1b4a 0x6ac3df87d90f2e 0xf7c458410d930e)) (q (w 0x1ad44c381ab021a 0xe7c357874102ae 0xdcc34540498092 0x39d2086c08d0042) (w 0xe320abc20d0bf2 0x1efc39b81690452 0x234024803c85bb 0xd3e09381b28093))) (q (q (w 0xdce15082410b1d 0x5411a811b17e1 0xa7c19b880506a6 0x2104635865d071a) (w 0x5cc0b7885d0f0e 0x234c47a815b02d2 0x1efc39b892d1112 0x15542ba870a86a7)) (q (w 0xb321cec08d0092 0x4e42d4850f0976 0x20b424a8014873f 0x143c08b81b31a6a) (w 0x16a44bc84a70976 0x115c1a58bf3053e 0x1b1428883d5073e 0x534568439f92ce))))))) (q (q (q (q (q (q (w 0x1d9c46088090122 0x24cc00a414d92ce 0x521e6c0851a6a 0x13f40cd8453031e) (w 0x5341e6896d022e 0x11a424d862f0c66 0x31644b387670b52 0x2d342f587bf0fb2)) (q (w 0x341c1ce839f0356 0x234024851106a6 0x2c6c23e8cae829b 0x63e4b386c50366) (w 0x28621a9c50d1895 0x1efc39b81b30de6 0x29721cec9670d8a 0x24941c683d7003a))) (q (q (w 0x3ccc0d886bd02de 0x5449c88cf073a 0x1b14386814d06c6 0x1efc4b386af0e6e) (w 0xf428883110b9e 0x1a5c551414d811a 0x1240a683639a0e 0x1444086439d811a)) (q (w 0x23401e839d029a 0x177c16e876e821b 0x28ac17b86ed1902 0x2344b387390d8a) (w 0x23020a6c10d0092 0x25b450c88670a32 0x1f6c0c883691506 0x534123878705ee)))) (q (q (q (w 0x434024808d0a6a 0x23401e810d11ae 0xbcc06e8526829b 0x3c544f388b310c6) (w 0x1bb4111816905ba 0x259c36287390cba 0x2320c8c6af0d8e 0x235c0a6804906c6)) (q (w 0x253c49e4049821a 0x43614b8014811b 0x1ae20a6c2930029 0x91e0bb850d1212) (w 0x5ea149c0970361 0xa5e489873302ee 0x11ea1b1c50d0d71 0x35c44ba862301aa))) (q (q (w 0x1d2c1fa83190cba 0x35638b87190e36 0x39406a8f2d05a9 0x1f345ab81b50c9a) (w 0x1d043ce87d90f56 0x259c51787bf0fea 0x23347ad86af0cce 0x356464886711a6)) (q (w 0x24b42f783470c99 0x189430d43479112 0x19b41a64369847e 0x22244968347095e) (w 0x6ac08f84ee868f 0xb2c6d5834d0d7e 0x24b432686ab058a 0xe7618883371112))))) (q (q (q (q (w 0x149c286811b0b5d 0x19b41a686b90e22 0x38243ca80d9073a 0x1f34444892d04f6) (w 0xc44111829f0fea 0xb2c0f981d8873b 0x3d4c550817302de 0x2224496801514de)) (q (w 0x23d4010839c873f 0x1fd43e68311068e 0xd1e32e87390446 0x5cc35c86f90e21) (w 0xd1c45e87250672 0x88c1b4839f04f6 0x1e743f286c71526 0xa5c39c86c50efe))) (q (q (w 0x16dc3578a0d0cba 0x222449a89670f7e 0xa5e02480d5125a 0xd1e1338c491bdd) (w 0x5cc0b781cd0455 0xd1c00a8f531542 0x1aa431085c304c2 0x1f9414f83450692)) (q (w 0x4c3df865d0e72 0x6d42284347813e 0x33c445b88b310c6 0xcfc1a283490bde) (w 0x1f943d585690aca 0x1fd421f87390fb2 0x199c1a386670f7e 0x35602480d5052e)))) (q (q (q (w 0x24c44bd85b70369 0x1aa42b4856504c2 0x24e43338b57087e 0x1eac32e838d0446) (w 0x1fd439b87d90fca 0x35602480d50f7e 0x88c5ca84db08a1 0x29f45ab81b50bde)) (q (w 0x1f943d58a930e72 0x197451787370fb2 0x199c3df87f5141a 0x21e448a891f1232) (w 0x35602480d51dba 0x8fe11f82610c35 0xa5e42b87871075 0x159c11a80870361))) (q (q (w 0x1c442d7811b0232 0x24ea1a3c1db0d72 0x17ac310806304fa 0x9f614f8e631cfa) (w 0xd1a1cec6210d1d 0xd321a3c2230686 0x217418881690c1a 0xd1c42087870322)) (q (w 0x2a4c11f839f04f6 0x88c36287370d8e 0x16dc3578a0d0e72 0x234c32e89670f7e) (w 0x1244968889126a 0x1894377434d81aa 0xd2416a87170d52 0x1ce443388c9067e)))))) (q (q (q (q (q (w 0x1f345ab864d01ca 0x1fd451787370fca 0xd263338f5b0f7e 0x6ac0da84a905f1) (w 0x20ec22b85b70d7e 0x1eac3df87d91046 0x2874097439f8fea 0x21343ff81731966)) (q (w 0x6c406d82971086 0x6441e6896d1902 0x259c3b386c50092 0x1e1c24d848908d2) (w 0x10a4130839f0b52 0x155435486210b86 0x88c19f83450696 0x1ce453e87e5053e))) (q (q (w 0xd2433387bf0cba 0x35602480d5069a 0x28bc0da84db12f5 0x10a413089310b6e) (w 0x1eac11183450d52 0x1ce453e87d90fca 0x199c3df87f50cba 0x35602480d51272)) (q (w 0x149a130c11b06dd 0x286439680dd0596 0x43614f810c852f 0x27a14ec29d0029) (w 0x99c19943498e6a 0x12dc1268776869b 0xe7e2e4801486df 0x9321e6c0d50079)))) (q (q (q (w 0xf5604f83190026 0xf5e3c384890ef9 0xa7c04f81fd1ee9 0x1e1c52541fd8cba) (w 0x7f41f3c65f07bf 0x5d40fd82d883fb 0x28ac3e28de10f3e 0x12446688c5114e)) (q (w 0x179452541fb81aa 0x11142c5818b05b3 0xfae46287bf0f2e 0xd2432f83c705b1) (w 0x234c77783eb18fa 0x15142af836e85b3 0x25c201859f0856 0x1b140d880170f16))) (q (q (w 0x20921b7ca1912ce 0x1a3446783c790d6 0x23041a488c71556 0x6c408b808506de) (w 0x259c36282d91432 0x12443388d3118a 0x3bba16cc4f701aa 0x182400a434987be)) (q (w 0x197c04f834d0026 0xd2c41981390692 0x197439c8337068a 0x5bc48988751212) (w 0xb64226817702e6 0x1e1c46742d98092 0x69c6b38d210693 0x292a1a6c40304ca))))) (q (q (q (q (w 0x3bbc1a68c7d07ae 0xd363df88d3118a 0x20ac0d683491095 0x326c1e34349885a) (w 0x2304467836f8912 0xd340d880850692 0x6ac46688c50eca 0x259c36287bf0f2e)) (q (w 0x1e5c1ea83e68693 0x21d40b781731dde 0xe341a588331212 0xd360bb87bf0e6e) (w 0x20cc1a681fd18f9 0x244c43a89090696 0x1cdc1c68eef02ee 0x6ac1a4844d0f7e))) (q (q (w 0x35606a804905b2 0x12e20fec55b09d9 0x5dc79742d981aa 0x104c45743499d32) (w 0x37402580170a82 0x6c47a98229039a 0xfdc50c872d1596 0xe3417b81490692)) (q (w 0x259c36284f705b2 0x5e06a87bf0e6e 0x5264698b5703f5 0x1f14457826b0bb5) (w 0x6ac0a481910692 0x1cdc3628721002e 0x3543df89670fea 0x11b4636865c802f)))) (q (q (q (w 0x3563df873716ae 0x1aa200bc3cd002d 0x39f20a4c5c50b86 0x97c0d84191856a) (w 0x97e2aa8b5a83f7 0x67600b84470339 0x1e7457486dd090d 0x1cdc39f86df0ec2)) (q (w 0xa7c1838391002a 0xb664dd833707da 0x2d4416c85b91ca5 0x18fc0ce84690bea) (w 0x390c349419d802e 0xae414f840f084e 0x18fc2fa827115f6 0x1c2215cc19d002e))) (q (q (w 0x18fc0ce82b90cea 0x2b9445c419d802e 0x23c215cca4b119e 0xb6648788cf05d6) (w 0xb62175c09b069d 0x6760ce891b033a 0x112416cc4c11675 0x25cc719896d0356)) (q (w 0x10121a4c9670efe 0x228c1ec84d70026 0xd3659d85130f12 0xd340d5812901ad) (w 0x5c41a48117034e 0x1e2c23782ef1682 0x156c4b389730d8a 0x232443388cd1182))))))))) (q (q (q (q (q (q (q (q (w 0xbbe1a88c3681af 0x35c0bb855b02f5 0x7ac268417b802e 0x18ea1a4c2b51d66) (w 0x202434f86210fde 0x3c8c3f284690d5a 0x23042ad87bf12e6 0x3acc1ee8816869b)) (q (w 0x1faa1a4c69f0692 0x15cc1a48015013a 0x36e21a7c55b02ee 0x22a21e3ceb307ba) (w 0x5412085471826 0x1a7c2ad834f078e 0x45c045434f8356 0xd3c2348e3f0b46))) (q (q (w 0xb942ad81ab09f6 0x6740bd834d02ee 0x5bc0f9408b802e 0x11cc1a4417b82e6) (w 0x1c241a4434d88d2 0x105439b43499022 0xe1c777434f871e 0x31ac75b438782c6)) (q (w 0xed429584210e6e 0x32d46cf85730dbe 0x4441c381b10dca 0x7141a782a70552) (w 0xd341a480b50122 0x5c34f85931066 0x3a8413c83328223 0xcdc25788330272)))) (q (q (q (w 0xfa2153c90910ea 0x5cc0fc812f0746 0x2c740d88a5d01ba 0x26e439b86df12c2) (w 0x1e8422782a7071a 0x298415182a10b1e 0x44400a809d0482 0x13dc0c584fb1222)) (q (w 0x242443a890d0622 0x67431f88c511ce 0xe6a088c08b002e 0x113c29d82f90b3a) (w 0x1f943b3851d0a2e 0x259c27287370f2e 0x6ac0a583b90f7e 0x2424473863f0222))) (q (q (w 0x674045890d10ea 0x5dc0fe408b802e 0x371a097c8cf0223 0x156c0bb825707fa) (w 0x6aa0a5c8f1119e 0x22c0a5425785ca 0x231a045c08b121e 0x22e045865f089a)) (q (w 0x23120a5c0610c75 0x6aa06bc01701ae 0x1b140bb86d503fa 0x35c153c9670f16) (w 0xd262528e0a8553 0xd240d584b10489 0x8fc65586510cca 0x197416785b7042e))))) (q (q (q (q (w 0x243443a88e7115e 0x1f3439080d70552 0x5c5068a930fea 0x233c153890e81af) (w 0x35e045819d01ae 0x13dc5838e1115d9 0x4ac2998504842f 0x1dcc10b81ab0772)) (q (w 0xe4c1758003049a 0x1b143bf842b1886 0x1efc4b384030f2e 0x219c46688c1114e) (w 0x95c08882179192 0x9647644111842e 0xce40128ea1048e 0x20cc19b82290676))) (q (q (w 0x1cdc43a8f05071a 0x259c36282eb0f7e 0x44446288af11ce 0x233c12b812f004b) (w 0x35c012890f004a 0x96045819d002e 0x25c261836b0719 0x1abc4b58e970e6e)) (q (w 0x241c32f88b10f7e 0x231c43c891511d2 0x143a012c08b004a 0xc9c045cb5111a2) (w 0x144464e865b0d32 0x35e28885cb0bea 0x94467803d002e 0xe3419b89ba8223)))) (q (q (q (w 0x5c097c7bf0e6e 0x85e0fd8858833b 0x2142b1423f9976 0x6041d78e230aa6) (w 0x34c408b8859053e 0x24943ba86a5027a 0x8342fd803b1102 0x8343208d510a12)) (q (w 0x8fa09ec0170a22 0x24944408555075e 0x32ec76b8216847f 0x29a10bc9251102) (w 0x29e01d868b1d26 0x18ac13a81e900b5 0x154c25d8af70886 0x1ac0c080d100be))) (q (q (w 0x17a202dc0050086 0x4641a0405f8a12 0x17c0f88995048b 0x20f402d849d0aa6) (w 0x29c02281810b26 0xa7c552823f042e 0x22044928ec314c2 0x14445a585cf0622)) (q (w 0x5404e80170bf6 0x94088819d027a 0x2c9c36f845480b7 0x298412282a30542) (w 0x3b0c053883d008a 0x173c1888881124a 0x1e3c00a8605013a 0x9400b805b0a22)))))) (q (q (q (q (q (w 0xe8c169405b833a 0x24940a3844f0252 0x56c3df87971102 0x674088805b0356) (w 0x9401e819d11e2 0x17e2f5806280b7 0x34c412581f1198e 0x190415a88691d9a)) (q (w 0x7c41ca8e66814f 0x16142c986a51056 0x336408b82a31eb6 0x29c00a806917e2) (w 0x19fc4bc821b1012 0x1fd43d586af10ce 0x16dc11040a7919a 0x145c28e82fd0f6a))) (q (q (w 0x29c0d580510772 0x1fd43cb87ab089e 0x232443388cd0f7e 0x7ea053c0170cfe) (w 0x248443e8857146e 0xad403083988223 0x4f640c875b1d9a 0x56e2a48b411675)) (q (w 0x68c0cf83090e85 0x10440c080730aa6 0x4442b6885680e7 0x2d40e280728223) (w 0x1d6c5dc813d02a2 0x4f4048811080e7 0x3ca2039cbb900e6 0x12ba05ac709056a)))) (q (q (q (w 0x19741c683690446 0x205440087fd0b6e 0x20b425a8043016a 0x86c54980c1010a) (w 0x1efc39b8797141a 0x164c0ad83d900e6 0x2ee44bc80a70c82 0x5c012805b1682)) (q (w 0x1ce57981b08087 0x45c35281f114b9 0x2743578bf10e1a 0x29c4bc8043002a) (w 0x14ea021c02500b6 0x1efc05ac7e50e6e 0x44649082d28183 0x26041fd81f105e9))) (q (q (w 0x155408883b904ca 0x4a40b183a30182 0xb044b681b1022e 0x259c36287bf0f2e) (w 0x4463fa87ab07fe 0x24840a381a70899 0x4f63fa87ab07fe 0xe2c0adc53300a1)) (q (w 0xee410f8c1b049a 0x26c04b80c1027a 0x259c3bf87670222 0x6ac3fa87ab07fe) (w 0x5c01280a70086 0xd5416b404380b6 0x7c437d8980814f 0x25e44b681170d4a))))) (q (q (q (q (w 0xaac286870e8183 0xe341b4844d0446 0x1cdc44085b70cba 0x30404d821b0f7e) (w 0x24c45068a9304f6 0x9402d8043119e 0x20f408d85668183 0x117415182a1124a)) (q (w 0x2740348bf10d7a 0x1c3406080150932 0x5c3df86af0e6e 0x30602d8043119e) (w 0x4a41d1892502b5 0x1b14160896d0362 0x5240ad411192ce 0x26c04b824d089e))) (q (q (w 0x1e5c1dc8c1b0222 0x259c3bf87bf0fca 0x1fd43d583ff1262 0x10c46780c10356) (w 0xda41a3404380b6 0x30632e838d0b6e 0x23ac13d8593105e 0x23043df873710da)) (q (w 0x5ea088c9670d8a 0x2a8409eca5d0596 0x230422e81b10542 0x1abc38689670d8a) (w 0x28345498111002a 0x56e00b88eb11de 0x288456582cb06a5 0x56c04c865d04fe)))) (q (q (q (w 0x23ac4778111002a 0x2834549886d1182 0x2edc1994111802e 0x25b412981170f72) (w 0x1fd43d589670d8a 0x298c28687f282b7 0x3d5c0b9815b0afe 0xe342db844d066e)) (q (w 0x1efc39b886d0cba 0x6ac0bdc7f50f56 0x23bc00b867f0222 0xf402d80431182) (w 0x4bc48d4043804a 0x20d202dc043002e 0x231c13d83470b26 0x1c4a0c0c91510f2))) (q (q (w 0x60400a8de7027a 0x88c76e829706d2 0x245443c865d071a 0x1b1446387bf0e6e) (w 0x1abc363870d12ce 0x16c5068a931232 0x56a09ec0170086 0x3b740b9898114c6)) (q (w 0x246443c867f089a 0x19741c683370446 0xee446387bf0e6e 0x4f448c88e90356) (w 0xf4021801700b6 0xe746844043804a 0x2d4418383370cca 0x1ec452e405b9376))))))) (q (q (q (q (q (q (w 0x1d442358556827b 0x16cc04b8205049a 0x1f14175851d1836 0x41c1dc812b13e2) (w 0x219c46688c1114e 0x1b143df87971192 0x197204bc9670efe 0x101c0fa86ff04b6)) (q (w 0xbc449d861900c6 0x18f466086210bd6 0xad4759839903d6 0x60638488c904f6) (w 0x2fc415188d90fe5 0x3b140fb84dd0cba 0x20247ad8181002a 0x233446088a70436))) (q (q (w 0x1fd43d5867f10ce 0xbc438841819772 0xda47ab81eb140e 0x201c67886630cba) (w 0x22dc45988630e72 0x67e13d87f50f56 0x88c0d1c3390e21 0x19741c685b706d2)) (q (w 0x1cdc40c88151002 0x96c0d141f58f7e 0xe3451081490446 0xe6431087d70cba) (w 0x67c16781f5056a 0x9ec3df87e50e6e 0x2d9c0168026833f 0x198c28980790c02)))) (q (q (q (w 0xb3c55040279092 0x4f4384802700f3 0x27414f8169022e 0x5432e806917e2) (w 0x1abc386821b033e 0x2d045dc81510302 0xe345e1864c804f 0x23bc45585b7059e)) (q (w 0x1cdc5a08181004e 0x9e3fa87cd0f7e 0x1f940958149028d 0xa4c126413d8f7e) (w 0x14cc60d81290746 0x41c1dc844f028e 0xffc09e88b71166 0x1dfc36287bf0f2e))) (q (q (w 0x41e3fa87ab12ce 0x2140f88dbb0219 0x27c42cc865d1442 0x25c08388ab059e) (w 0x1c8454980270356 0x259c3fa8a0d0d8a 0x10c0128017033a 0x16f42528bb0804f)) (q (w 0x322402940979676 0x9c45c40539262 0x9c46741078086 0x96c0b7822a821b) (w 0x2b9410c833b0672 0x249432e838d1442 0x1b1c3df87371102 0x259c36282eb0d5e))))) (q (q (q (q (w 0x41c086813d859e 0x41e01388f1004e 0x23c445c813d119d 0x9601e8024821b) (w 0xc8410e81c903fd 0x4f61678daf02de 0x1a520a3c4350349 0x2f645c0416f8ca6)) (q (w 0x24320c0c48d1cfa 0x2a405d419f83fa 0xb2c55040a9891a 0x48c21b83c08177) (w 0x3b1a0d1c12b024e 0x1b1450c8cb9179a 0x132407e41c992ce 0x7d60b18d7e81fb))) (q (q (w 0x224c2d485ff1605 0x80c00a41fb8912 0x80e105801483ff 0x52056c0ad0029) (w 0x9ec057420b841e 0x83e1598014815f 0x5210bc27b0575 0x83400a4219849e)) (q (w 0x8761488014841b 0x5210fc28f0029 0xa3400a40ab8156 0x2860508014847f) (w 0x52122c28b0029 0x28b400a42478496 0x85613d82148497 0x52127c7e10029)))) (q (q (q (w 0x31e400a4257951a 0xa2e13d898284cb 0x1f2a146c7590029 0x2ebc00a428f84f6) (w 0xa4e5d380148523 0x52153c4d10029 0x9ec62642a98af2 0xace6c980148557)) (q (w 0x5215accff0029 0x328c00a42bb942e 0xb5e717801485a7 0x30b217acf090029) (w 0x28c400a42fd84f6 0xd1e25a80148683 0x521a4c27b091d 0x346c00a434d8cfa))) (q (q (w 0xd4e44f8014869f 0x521b5c9ad0029 0x2e8c00a4387974a 0xe666a680148717) (w 0x521cdc7630029 0x27dc00a41a98352 0x5560aa8014873b 0x521aec35d0029)) (q (w 0x314c00a43a39ca2 0x71e0e38014876b 0x521e3ce050029 0x36b400a43cd90b6) (w 0xf5e445801487ab 0x521eece010029 0x22d400a43df9a2a 0xfa62b5801487cf)))))) (q (q (q (q (q (w 0x521f5c27b093d 0x9ec13c407d80fa 0x81e103801484f3 0x521afc35f0029) (w 0x1d400a403f807e 0xde01b801480eb 0x52133c2670029 0x7bc00a43ed9196)) (q (w 0xc1e183801483df 0x521fec7a50029 0x11e400a41e383c6 0x10464c88014880b) (w 0x52209c8bf0029 0x5b400a44158c86 0xd601a801482db 0x5213dc27b1e89))) (q (q (w 0x3c400a422f845e 0x105e280801481e3 0x52052c0a50029 0x66c00a40a98152) (w 0x10862da80148337 0x52053c0a70029 0x55c00a44239aee 0x75e0eb801482af)) (q (w 0x52213c6410029 0x64400a405b80b6 0x6462ff8150802b 0x1932216c1f10539) (w 0x2ffa21fc5c50b7e 0x12942ea864f0bd6 0x45c289850f0762 0x1eac35787270642)))) (q (q (q (w 0x19e42bb44478fea 0x1b2a228c5b10b5a 0x114e28785bd09d6 0x115619e811d0825) (w 0x1a6205ac72b0169 0x2a20c8c16f0322 0x1c0c0cb40a988ce 0x9c4634457837e)) (q (w 0x2d045dc8150804f 0x126c36e880888d7 0x23045a087dd08d2 0x20cc7238ec888f3) (w 0x12561d885b2891f 0xa224ec55b0f31 0x1dd2014c89d07a2 0xa6010802901ee))) (q (q (w 0x4f416385b706d1 0x4ac4f887c502e6 0x2a4c35787270dd2 0x1f34167843f141a) (w 0x220432e8eab0fea 0x105a07bc7bf0e6e 0x233c16780f7025a 0xc4401080290126)) (q (w 0x3de188810c8053 0xa601481071235 0xa601483110571 0x215a086c5b71261) (w 0xcf416e883b0242 0xd8c572412d8e72 0xda433682230026 0x220432e8109071a))))) (q (q (q (q (w 0x1cdc09685b70c9a 0xa45068a930f7e 0x1fd43e682cf087e 0xa607b88cf0042) (w 0xb3c14c80530a45 0x1cdc1888029119e 0xa63fa87cd0f7e 0xa4029c079119d)) (q (w 0x5cc00c813c8053 0x4ac4f887c50033 0x286207bc0930b32 0xb3c190896d0032) (w 0x143c08b86af0e4e 0x1a54332864f094a 0x3dc39c8337059e 0x173c18888cf0092))) (q (q (w 0x1abc39386e90052 0x252c2d6401980a6 0x8a401e8a4a8053 0x1cdc4678019071a) (w 0xf240a840198f7e 0x14e39b8be08093 0x3de11e82a11325 0x1abc37480870c6d)) (q (w 0x1f345e0864c810f 0x15fc15741098fea 0xc5418981b31cb2 0x1ce419b810905a2) (w 0x2a44048ab5010e 0x1efc39b8311004e 0x1fd43d586af0dd2 0x219c00c80170cfe)))) (q (q (q (w 0xd72013c8cd1eb6 0x288414f823b1a7e 0x9c167812d8cba 0x9e00b80190622) (w 0xce409ec33b1cdd 0x23340fb80f70e72 0x1c3443388c91eb6 0x1e43fa87ab0d5e)) (q (w 0x9e00b867f004e 0x2d147778d4509d9 0xe9c0fd88c50453 0x20ac3c3865d053e) (w 0x9c00b8739067a 0xc5408442998032 0x220c46285df0392 0x1e1c42582991182))) (q (q (w 0x1ce419b833d1056 0x1e2c00c8027002e 0x5a013cf5b12ce 0xb3c00c8311025a) (w 0x1e4013412d804e 0x179c3c14027825a 0x19140a5835c80f3 0x5bc12f84a6825b)) (q (w 0x5c39c83370d2a 0x643df87e5004e 0x18ec310872e82df 0x1efc3f2819108fe) (w 0x9c00c8025066e 0x1cdc1c6865d053e 0x9e0b780170f7e 0x5be2678b6d05d1)))))))) (q (q (q (q (q (q (w 0x9c00b812f0031 0x9e20684628033 0x6460428e97121d 0x22e212fcf57052d) (w 0x7a441342978032 0xa7c19b8b4904aa 0x1efc39b865d071a 0x5c14b863f0042)) (q (w 0x3a5c345890e84ab 0xac12a80850156 0x95600b8297119e 0x273a14cc4050799) (w 0x156c1348c550c2a 0x233c48d890f1496 0x24441468299053e 0x954015803d0d3e))) (q (q (w 0x243a134c297002e 0x233c48d81ab05ca 0x9a612a803d04d2 0x9a401e8191119d) (w 0x32c0b0426984aa 0x20741ab810b0192 0x2f8c65887a3082a 0xaec2208b8d048e)) (q (w 0x14444cf80a70b9a 0x39fc0ab40c9841a 0xa5c01580c90156 0xd3a065c01704d2) (w 0xf5416f843d0b42 0x11041238cb106ae 0xf40eb85cd0576 0x32c1348297041a)))) (q (q (q (w 0x104c357410b802e 0xf541ce8337022e 0x32c085842105ce 0x32e1348297041a) (w 0x42e14f82d31ca9 0x5863518a330d95 0x6340a88be30fbd 0xeb414d828d124e)) (q (w 0xa5c12a839f1222 0x29120ebc0cb002e 0x19408542479ac2 0x75c35982470532) (w 0x5c01e869f073e 0x300a032c29704aa 0x21a40ea81d1026a 0xf41cf891110ee))) (q (q (w 0x3752085c0ab010a 0x1ba44b68c830242 0x21408581910d5e 0xa5c12a803d00ca) (w 0x267477d40658196 0x6fc2d8410b8366 0x116c0ab8357085e 0x3243a2844b0156)) (q (w 0x8c14b839f0a22 0x8e03280cb002e 0xf446784e3121d 0x8e14b80650046) (w 0x188c20582cb0eb9 0xda449d861f06da 0x19411d835c80cb 0x88c14f81771a7e))))) (q (q (q (q (w 0x1b1c549838f07ee 0x283404387370e72 0x229c67887bf0d5e 0x6445b88b310c6) (w 0xf474c4065802e 0x2a4403806507ee 0x644538023088a 0x8c02d801680cb)) (q (w 0x12740cc405b80ca 0x2d04628815080cb 0x2d045198150810f 0x31ec080815c8193) (w 0x139c098869909fe 0x25da065c357188e 0x214a080c8c71dfa 0x4040828eff0ba2))) (q (q (w 0x11a424680cb038a 0xf6c2a6855108ca 0x326c17480c90d66 0x5c31f8021051a) (w 0x40602d839f0046 0x18fc080847f004d 0x5fc35240278046 0x18fc010839f03a2)) (q (w 0x412080c08500b6 0x4161d2817d075e 0x208209acdd512d9 0x1b1408f81579902) (w 0x41409a896712da 0x32c06481c50356 0x3a082c02105d2 0x11fc0b7807905de)))) (q (q (q (w 0x112c08081050752 0x29c1cf8027010a 0x16c01180170c7e 0x8c00b863f03f6) (w 0x342f38298804f 0xa32080c023068e 0x4fa082c2471222 0x1914007413f898a)) (q (w 0xb9c09f84cf00f2 0x3a5c43b413f8d3e 0x414042813f10d2 0xac01e869f0202) (w 0x16c0118027002e 0x5c2888c9c804f 0x16c013820d0046 0x8bc22d82708203))) (q (q (w 0xd464e8db1072e 0x40401b80170bea 0x8c02d8027041a 0xa5424184648047) (w 0x197414f8e7c804f 0x24ec31082b1100e 0x2d41b84035916e 0xf44578e990ab6)) (q (w 0x372c00b88a7006a 0xd2201ac0190046 0xd403280378a22 0xd600b80190046) (w 0x25408c83430455 0x251415082a30132 0x372c62a8073035e 0x271c4038cdd1052)))))) (q (q (w 0x22c4135884902d2 0x218c4598297006a 0xd60118019114e 0xd400b802b0d15) (w 0xafc467405b8042 0x236a02dc05b0046 0x1a2a032c145034e 0x1bc02440738042)) (q (w 0x2cf2024c81d08ca 0x25e42ff862114be 0x336414f8ddb1cfa 0x21a41588809091a) (w 0x16c01a802b1eb6 0x283454986af0042 0x37c023002e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(4,963884132261617799),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1085497266461089838),(11,2031802),(12,1523767),(16,14698537099),(17,13893058606),(18,123159128260722),(19,614090803558139193378997846158),(20,75264487744117670359400608),(21,136903090692231),(23,7342474940275581871033313390575622),(26,13893058742),(27,9187564043223360757807),(28,47521726481594169395984823503139520518),(29,16107921555),(30,1794162),(31,1116995521522630702),(33,123159128260791),(35,16107970707),(36,8523350638984000815243),(38,34760307099634528223420450),(39,50184320121860138040179832348880232454),(40,284757342565278252218163257378),(41,27650302008),(42,131953610317911),(43,5838921742),(44,981898531508928527),(45,16107823290),(46,15906488491),(47,128100822999078),(48,1941675),(49,63228898762790),(50,19109721492805065809276456314427531274),(51,47834259308599),(52,5301985306),(54,1121499123834839191),(55,8486488676036724547642),(56,377),(57,131956093870214),(58,9150517408498549981230),(59,27649843255),(60,9187564032779745599534),(62,8892371099300633321518),(64,63173310847859545213141137),(65,131956428472400),(67,9187564028380088541299),(68,19194372110),(69,75264524642103917632733299),(70,8486484171882576576554),(73,14362787926),(75,7505108120034717823776222620835938),(79,1035928528602734689),(80,79724190720046),(82,1085458779393286190),(83,9187316318854703898670),(84,1085481321864765486),(85,113809051181102),(86,113809051148334),(87,648596970684858415),(89,2332724721747607972720090565328922),(91,981897980947062810),(92,11437499269896189689875),(93,63225878454319),(94,6789090952341408063631),(96,60154057888477074672464042014753964057),(97,66526292402190),(98,74962293196215708481609896),(99,1625854446699905096),(100,75264524570040276482154611),(101,75262384468473210578452595),(102,14430126094),(103,515043508537341656271311437958),(105,127005874307098),(106,4464562451641253642255),(107,9187564043224971927667),(119,14429872275),(120,8855419040714329808942),(121,6899897523071393882256),(123,1360143716006092845),(125,522480784801194013),(126,120410952900755),(131,1008919578711842913),(132,1121497470003331122),(133,10552519478449352957966),(134,131956831314019),(135,74961887300266249642098785),(136,69521167655636662754369614),(137,13355960679953819361322),(138,296761785104262134830914751935056557793395),(144,123708950945945),(150,75264524637596469849096238),(151,16712081639),(153,30225064163442219831934982),(154,963872585039691790),(155,968367938397724810),(158,487304289940056460222410881779130421264418),(160,9150670554527729844392),(161,117659959230615),(162,19109721492805065809276456314427621386),(163,66498484158208914511577236),(164,3113061),(165,132505111232683),(166,792727002435403815),(167,11437526324480443850790),(168,14228750536),(169,59379735453738),(170,131953946189870),(171,10552240255270576652302),(173,30575955881147276216775161017639485450),(175,815239503753166984),(176,5050914272049401294739863680213107),(178,1841990941238583302),(182,72845123255674644926128174),(189,510086608969560590821309923387),(191,1237006),(192,8892312542059513118865),(193,136904768463029),(196,119857237680263),(197,995415378846400626),(198,123709286916303),(199,1013423178338656278),(201,9187320822454533054599),(202,544998783407841367),(203,1121523862779265176),(205,571990564692568877030691463214),(206,16175128762),(207,8486484176829506396186),(208,4192877687674134084470198158646208215143555126),(209,23576710133417695477161994),(212,6973711529760827613230),(213,14362820694),(214,50033080901658),(216,19193348110),(217,19193315342),(218,113652235457531251960594505),(224,6577274922),(227,7896138809286270738478),(228,927843788289867798),(232,91819019944070),(233,86445796998757453740326959),(236,247605841431588446700726140946),(237,14905419600110310195234),(238,684626314036174864),(239,95117554827398),(240,99515601338502),(241,8892366574258851520558),(242,56829162313820535711506753681273577530),(243,8265123215508593377328),(245,1121528812594897041),(246,121509928083591),(247,69823509827029155036119063),(249,255045873156951779398740230154),(250,698121170335785047),(253,1121528813467689167),(254,118204010291226),(255,100616656707630),(256,10847144912192706764806),(257,100616522227758),(258,465525387689586840804952077866808587239439),(259,8486434621845811585070),(260,1859771),(261,127004801294382),(262,127005875298350),(263,132503030800430),(265,131953878859823),(266,1035920284480225327),(267,797231703320035375),(268,102815813951534),(269,118204010192913),(270,94019452526638),(271,97317987409966),(272,891425031574011810672575840326),(276,328070421580745460358084077658036968841274),(279,833264898251276334),(280,9187514494833447551090),(281,8597025012095827361942),(282,1823976541990764550),(283,9150666051479267647654),(284,85771571027996),(287,97318255845422),(290,97318256042030),(291,69521278372141444151459974),(292,102815948431406),(293,932347939015188526),(294,1841990940500246534),(295,64685206127272410330783790),(296,121504155983980),(297,15090724729618878808074),(299,103915459821614),(302,91816939282502),(303,7261387395449863294512988818784282),(304,1823976542460633098),(305,1787984033285242952),(306,8486322022506594091054),(307,824250549150687278),(309,123707273224246),(312,1121528813870252205),(313,1805998431794724936),(316,8486470640196463542319),(317,16107307055),(318,596755108650511747083009400879),(321,1288079526509109295),(322,15238852620565615075362),(325,8486326530504804843567),(327,8523413684433464639535),(328,792727003308638254),(329,968374537145081902),(331,16107651254),(334,93469629595694),(339,810744701494034478),(340,74962293209700666021568558),(341,9187564044321865908271),(342,1080966175620227090),(344,385041),(345,1085460978416599086),(346,96767157788718),(349,1040432130646196270),(350,8892172917275247042606),(352,53331616178190),(358,132506252378321),(361,576949579437753851419110195246),(362,11289668611578937106450),(363,842268247806033966),(364,69521167655644353564205130),(373,157235464822791),(374,950359589014364275),(375,1121514516997644435),(378,74962256293718160435380270),(379,136351656902713),(380,1837523629186318408),(382,8486470650642897723439),(387,1121528813869998126),(389,136901882740917),(396,15054128497742993694799),(405,1751918947952836614),(408,1121528813870080169),(416,1085468126920122414),(420,9187564043226314096687),(422,8892267494516890845230),(423,1121523315976249390),(425,1040455773166034990),(428,9187293788211378331798),(429,103371201177185291808202822),(431,9150620991289979502638),(432,136351858475160),(437,64986515114352048893673518),(439,9150670554529072275598),(441,130870426281324815894061103),(451,8597218666330316947502),(453,569514684466392648589430013998),(457,157236270325771),(458,1841990940970115082),(460,6899911046514189877294),(461,810742502202130478),(462,1040432131183132718),(464,1824007879146037254),(465,1085494515199189038),(467,1121528813467541680),(469,1035947767908229167),(473,63228026216527),(474,1040445324785672238),(477,981898531509198990),(479,1504258905692782599),(480,12027664488512367419398),(481,12027736546106405347334),(482,120410953375858),(483,932341891298582574),(485,136354073067610),(490,1040432681274720302),(491,72844680538322124657705006),(494,842269897073451054),(495,7637758284318683316270),(499,1085466478256726062),(500,1040455770146414638),(501,8523413693780991590447),(502,842267148361449518),(504,12323506025000618999822),(505,131953543487632),(506,1824012831176761416),(508,1450040),(510,1040455772629164078),(511,1612415116274950179),(512,121510196502728),(516,190221619183627),(517,12175256455500821782538),(519,9187564043223227007144),(520,9187564043226314006574),(521,1950149901875003414),(526,118207701319704),(527,69521278376647797054750835),(529,7600851283172352196654),(530,199018181959757),(531,7932937721840172687406),(533,6107512851),(534,93468018196519),(535,123709018407069),(537,8302030246898272804978),(539,1472695771055865862),(540,1085497268072366281),(541,1837523630058872904),(542,98968060395688),(543,203417369485362),(547,616559126115843452928707149862),(549,113809185431598),(550,12281405466),(551,193520556695629),(552,9187559539076863623283),(553,75264487744112171928436851),(554,1950149901807894553),(555,5050916746418433122806339611066512),(556,75264524642109966758838415),(558,32438814629902),(559,1085460978416574510),(560,67707889642668919230226454),(563,132503030603822),(565,616566985831239838743653875827),(566,1823983689890152463),(571,123323420558933361697587225),(572,454664767158139845859262906548143210258490),(574,15100780689),(576,8523377660581765038215),(578,1121528814205788361),(579,12987516754064487088144),(583,75263676010788093394894872),(584,463901001410535466),(586,109407246106646),(588,9187559539076192723097),(592,594279228978066643760893263987),(593,72543814313632103021019278),(595,132506252443860),(599,7139655797812611033232186573864985),(606,118211795902578),(609,1751930493898776586),(611,136355885195379),(614,981902380739747955),(615,132505379938511),(617,981901281160478835),(618,981902380672106611),(622,463901001343385614),(623,842273747646120104),(624,991287),(632,981897978128588822),(641,193140106259071069617402273802),(643,1540278906820018198),(646,1751932692922064902),(648,1859699),(650,43985767284783),(656,1585320400987488281),(658,15052993577442018426905),(663,297135835857889432578000748568),(664,9596960790),(665,15052993577442018517068),(667,157240296857617),(668,53332421566489),(669,208928686153820),(670,1532018),(671,1558296054712647754),(677,121510196109427),(679,15054128486197920202831),(684,14315123814493904920648),(696,6107086867),(699,9187559539076595515507),(701,132505983885488),(703,63228830932999),(704,123160135155868),(705,10552501493742019657754),(706,6576889867),(707,7785422939),(708,436896997912944662),(710,1396163716932059174),(712,143617366974359995321851920390),(713,1121514517198987417),(714,1288077327485755417),(715,995415378779332723),(722,75264155675692297979297873),(723,15975704552955713871886),(725,1117015867520909405),(729,47834259308566),(732,16443531378),(733,71333560143779537324466315),(734,1121530463741853896),(739,8892366595151787335794),(748,684626311486234648),(751,123709756219537),(754,8892366595152122929266),(755,132503030833198),(758,1121523314097201198),(761,1837534625711849512),(766,9187564043223428407410),(770,136904768413849),(771,1666451723256750181),(773,1080992019110232232),(775,9150566958536456036439),(776,1117024664419754081),(790,14026547291),(792,6863013053118949515321),(794,15089887040847741313058),(796,1085462629361762350),(802,1121528812326428718),(803,2617360391),(807,63779392602162),(809,136905641074802),(811,1035946125889773774),(812,199017712181283),(814,48),(816,3959767069),(817,136904768651379),(823,391843957598109710),(824,98967590625448),(825,981902930495455347),(828,136903225057395),(829,981902930294153331),(832,1085481322938507406),(833,1080967826297389200),(834,74962293214230107460862152),(843,123709890977992),(845,1121530463204581529),(846,9150670554529072283848),(847,136901480063090),(849,981902930159935603),(850,6863013045421294633075),(851,123709890822301),(855,432),(856,86446682424454196249681999),(857,8486466158039661658246),(859,8043600134497303650358),(861,104580385413383374953439286),(862,166029410197518),(863,15089887040847405711394),(864,1666430276203339874),(865,3481903),(866,3514655),(869,9187559539075991535731),(870,19194372239),(871,208928686153949),(872,14020507366508054077548),(873,123707272380444),(874,856740953425293853940064641050),(875,3318043),(878,12323713188934277783569),(881,1121498023584948377),(883,1117015865104793657),(884,3547423),(885,14499591230488700059682),(888,1072090532096612891804148555818),(891,3186983),(895,247605539200129040543652315146),(896,136904768725107),(902,3547439),(904,247603725700719154157431570448),(906,3186995),(910,3383607),(911,136354072313911),(912,3449143),(915,3547447),(916,21475287093),(918,3959832602),(921,1117012562409168989),(922,118211393020039),(924,56),(928,3547457),(930,1040455772025577518),(931,3219787),(936,2332724718724998253256490438705158),(941,1035908187906162790),(947,3514703),(951,927841588460568591),(954,131951194357894),(956,3383639),(957,34760011924705551143452694),(959,3514711),(963,132506251927705),(964,64985297241889629805297678),(965,3514715),(969,846825948315481241548315213846),(970,1116972981198831736),(973,13208413748962376736809),(974,3514721),(980,104580127140965141401460814),(981,3449191),(983,190221619183645),(989,6973711533059362496566),(991,413),(992,3481963),(994,157236001693722),(995,409871001766641678),(996,132506654736553),(998,3449203),(1002,8120623152),(1005,123705259122711),(1006,8486515702034012422344),(1011,177),(1015,8892168412026620747834),(1018,420),(1019,424),(1021,75264487744095128089059443),(1025,1103500118286458995),(1042,1085491219147604110),(1052,74962256293718162583183475),(1055,13651707639209487392818),(1063,123708481183889),(1072,824241204979908742),(1074,98967590600871),(1079,1085485721588998279),(1081,569518312461471699435135221875),(1083,981864992377716826),(1085,1117005965138223182),(1087,9150670554527931400392),(1089,190221619159069),(1097,123709756670152),(1104,1504252308622983182),(1117,1103481976277581939),(1128,134704335847539),(1131,16644964534),(1133,284757040223115861970487885846),(1136,9187460449436949430387),(1142,916145150349553544317935140914),(1145,61964384938171274156474513),(1149,132506252435616),(1150,1103501769634365555),(1163,1008905284121591904),(1171,123709823811791),(1172,113647919167146770964578360),(1173,9187523502032567820403),(1175,136351656902704),(1181,63229167198250),(1185,1612416773058781282),(1188,1080990366620311591),(1190,4462635249165255837419295248351370),(1196,30789546983438),(1197,3449209),(1198,30239791308823),(1202,9150593986729276547159),(1203,428),(1204,837748700830187535),(1206,180238),(1209,6510305360),(1210,6510313552),(1214,1378133375638200343),(1215,3481959),(1216,63228831383590),(1218,69521278376647796853375091),(1219,15503909071),(1221,66497856869814173953056908),(1228,101167351160858),(1231,1040455773166624934),(1235,1013423728900579470),(1242,1288082823433101326),(1243,14429577351),(1245,136905372786872),(1247,132506252337312),(1248,8120967259),(1252,3481935),(1258,252231819058135054),(1263,1008886590141939808),(1268,1445703312900284454),(1272,157236001693710),(1273,463901001410535438),(1276,9150593984536427307062),(1278,3416445),(1279,1121496924475826326),(1282,3416411),(1283,9187527987488173162550),(1284,2040052),(1286,416),(1292,213014),(1298,127008023109782),(1303,63779392733266),(1305,118211795673235),(1307,1035930179346415643),(1308,1121523314164433063),(1310,123159933321309),(1314,981898531508961418),(1315,968388282986643591),(1317,131956026589211),(1319,100952906816085069752877070),(1320,7785513052),(1325,1288149350664855566),(1328,26391433527310),(1329,3288653839),(1331,175929980952593),(1332,1666398390298755122),(1334,136349642858551),(1337,936862535705018507),(1339,13208332681418425950255),(1340,175929981067312),(1341,29922832695026112912244742),(1342,8121114716),(1345,30790016974870),(1347,8855486620552029077654),(1353,3416427),(1355,544998784078979163),(1359,127008760782983),(1361,132506252443855),(1362,131951059410991),(1370,175925551767569),(1373,63228831416362),(1378,121510666264714),(1384,5301780497),(1386,6107389999),(1389,1085491220019650705),(1390,16712106153),(1391,819734300642893839),(1397,50583642456143),(1402,1080987619922919581),(1405,1121528813870252208),(1409,132506722214096),(1411,6510305368),(1412,1288149352678916118),(1413,1040449725517127830),(1416,86446682568592477694132326),(1417,1288077326143430681),(1419,1085494518957400233),(1420,1585333595798102089),(1423,15385107038258634383442),(1424,130304208887976),(1428,1121523315976560841),(1429,6107144206),(1431,6107553821),(1436,91812912316438),(1437,1035946125889749192),(1438,8486466158589753508040),(1440,136905372541043),(1441,15906644173),(1444,96768432914478),(1446,8560329705974331457736),(1451,21475827765),(1460,208914994700379),(1466,3375152),(1467,157235464585233),(1468,208928684867637),(1478,96768164479022),(1479,132506722107595),(1480,2621617),(1486,3547192),(1501,13208386727914704134223),(1502,75264524642109967228846280),(1508,1121530463137489065),(1510,157235464552465),(1525,127008761258150),(1528,5301985302),(1529,458800),(1530,1121528813870096557),(1534,1693419988063158328),(1538,132506990280785),(1539,1040432681274703918),(1542,136901480063142),(1547,21476352048),(1549,1540294300318351379),(1560,842273746773524627),(1569,1585320401255915597),(1570,886437913989574825051809439842),(1571,136905573720217),(1573,14315123789751940145186),(1590,14905419600110645796898),(1598,981897980947316763),(1600,157234122432526),(1601,1288149352678916110),(1605,21475221521),(1606,50033080901646),(1607,113808983597131),(1611,118210788909194),(1613,132505044328590),(1614,1121528813870399654),(1616,1049465171377447046),(1619,1121520016569270456),(1623,113259361722383),(1625,12322888959833724805134),(1628,927843788289327131),(1629,131953878859803),(1632,837768498281513018),(1634,56826413423925238221193362),(1635,132506721845420),(1637,8523413693231168536710),(1641,1080977166776803345),(1642,2028471242300489109506482273075206),(1644,3547184),(1645,15975704609030874193934),(1646,123708950913169),(1647,1504252308690165830),(1650,1121530463137620135),(1654,1950106471165780006),(1655,56826413423925238221193367),(1656,1035927977571672118),(1659,1013429776415981724),(1662,127558852501670),(1667,132506655137993),(1673,1121499123901980838),(1679,569519219266552935536223912070),(1682,9150670554526656102568),(1686,1049465171444646094),(1690,1085491219280551951),(1694,981898531710288010),(1695,136905372336297),(1696,6510215197),(1697,927841582420713487),(1700,1612351895497400358),(1705,9150670554525783654568),(1706,13208337187767973437478),(1707,132502963716201),(1709,8523413690482456576143),(1720,66528171884636),(1722,981870491076845706),(1724,128103306305670),(1725,9187564043226247192749),(1727,517964540790104090),(1733,1116992770998689846),(1738,6899906541816393212058),(1746,1585333595798208599),(1747,6899906541816393212043),(1759,119857236893723),(1762,1008926177123631179),(1766,74962293182698311858643142),(1767,1035926881885814886),(1769,96768433111086),(1770,963872585039691799),(1771,117659959230487),(1773,1085495067438088337),(1776,1396163716999208998),(1782,13651108585133172252722),(1791,1040445877024596103),(1802,157233317101585),(1806,1085497267669303441),(1814,1121528812259319953),(1817,103367400792108542871592982),(1824,8486484176278274039822),(1827,136903493329049),(1829,1612416770911297606),(1834,16712007728),(1836,108816532174561988472799270),(1843,123323642009937538569273382),(1852,131956026343451),(1853,53332421500945),(1854,1085497266461343889),(1855,185),(1861,981902378725490711),(1864,1080983765054578767),(1868,981886985562406939),(1872,136905372401833),(1878,1504245711217672239),(1879,1117005969499996217),(1882,131953476337832),(1884,132506721951920),(1887,13208386727914703872047),(1890,927843781712404495),(1892,981883686357368922),(1893,1080990368231252039),(1895,86445796998759657125896270),(1902,1035951067315855456),(1910,131951059394575),(1911,119859250954267),(1916,1040455771018895529),(1921,12987489696179685089360),(1923,842273747645841542),(1927,981884784526180375),(1935,968376736571383955),(1936,113259563843727),(1945,131955220144143),(1946,64987511238522682488291475),(1947,981897974974750798),(1949,2957639),(1956,75263565195218960382132368),(1960,203417369329699),(1961,3959808026),(1962,238060374720559),(1963,1612345298024603689),(1965,1035930176594927674),(1966,66526963753040),(1976,1666398390298886194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fc05780c90d65 0x42057c02b091a 0x322c40c40119916 0x4405783fb1576) (w 0x2be120802b091a 0xa7c05ac6211cf9 0x1d6c008865d1276 0x4612087bf0e6e)) (q (w 0x21431d829f08b9 0x16dc49d8c450c42 0x40612087f50f56 0x3d4c23686470a19) (w 0x197463681d91896 0x40443e89210176 0x904057801101b2 0xac3df873700de))) (q (q (w 0x8c00b805b006a 0x19ac58f40118042 0x11ec3b6826309b2 0x2c1c2ad83e5084a) (w 0x3d6c46282b112e6 0x8c22288c9118e 0x2d4408406f9526 0x2b54645893b053e)) (q (w 0x1bc12083ab0cba 0x16c50687bf0e6e 0x3362008c0230022 0xac44048ddb053e) (w 0x42037c0230d5e 0x143a008c05b033a 0x1a5411884bd064a 0x7ac0c086531942)))) (q (q (q (w 0x18044048cc10fde 0x1a7c015806f0562 0xd402d8023007a 0x1bc2057c011002e) (w 0x27f4120865d0292 0x4400c8a0d0d5e 0x16c09780af0046 0x2e3c2314011802e)) (q (w 0x12245a08892815f 0x2ee05f8216816b 0x197205fc6cf0b51 0x2334158880904fa) (w 0x366011805b0022 0x1974645827d1021 0x1efc39b83ab15aa 0x5c02d8011016a))) (q (q (w 0x16b206cc0d90046 0x144477c88250176 0x35ec57d8b8f1606 0x8c01a80d90bea) (w 0x16c0088489002e 0x213c3f782288177 0x1bc15885ff1012 0x7ec46280350d3e)) (q (w 0x8c05d8011002e 0x24241b9406f80b6 0x643578ad50cba 0x5c0fd806f0046) (w 0x8e05d805b0022 0x103c58b85b91791 0x2ec0118d7b0bfa 0x16c0088017006a))))) (q (q (q (q (w 0xfec2428b3c8023 0x8e49d8abb0c42 0x4400c81071161 0xd40088042806b) (w 0xd40088024806b 0x25fc2db825e804b 0x1fdc39b8169071a 0x9ac45b87bf1092)) (q (w 0x6445388631166 0x2a1c25d8662806b 0x125c05f40438a1e 0x1abc3a085b7012e) (w 0x1fd43e687bf0fca 0x25c33c85a880b7 0x722037c7f50f9a 0x16c2db806f0aea))) (q (q (w 0xd40538043022e 0x16e00b80250022 0x2b4451b847d1031 0x9400888ef1432) (w 0x29c021811700b6 0x10e0128017006a 0x143c543892b10e5 0x5c01a8427014e)) (q (w 0x16e02180250022 0x2bd42508d2d0cc5 0x440128b0908fa 0x1ba402d81170276) (w 0x9400b80350d5e 0x177c58840358086 0x36fc226404388fa 0x1be012847d00b7)))) (q (q (q (w 0x11f435285371035 0x306c4c082ad03e2 0x11c01a81ab1d96 0x22e449888f1004a) (w 0x1dfc35786e90032 0xd601e801112ce 0x22bc74c81ad1091 0x9400c826b1156)) (q (w 0x1ba04bc0350022 0x23c40788097006a 0x25c01a8011119e 0x32bc22e88ce806b) (w 0xd4012847d154a 0xd601a82130022 0xa7c1f9863117e5 0x834008819b0846))) (q (q (w 0xf423e8035052e 0xd40698a4b1976 0x3d5201ac297004a 0xd4357821308fa) (w 0x2740ab4035804a 0x99c052406f8b2a 0x2961fa8c6c812f 0x1c4204bc097013d)) (q (w 0x96c11182f316ee 0x1ce432e872d0dd2 0x29e0b486af0cc2 0x212205dc18b0bc9) (w 0x218c45988ab014e 0x29e0088019114e 0x7c4531817f0665 0x23046aa88cc817f)))))) (q (q (q (q (q (w 0x355451b40d38022 0x2fc06989991972 0x443fb865d12fe 0x18142c985eb0356) (w 0xd43c380a706ae 0xcca05fc017004a 0x34e1ab8ea104f2 0x3b1440485df1905)) (q (w 0x36601a87870022 0x32e440685df016d 0x2de01a87870022 0x320452d85df0471) (w 0xa9406c80b7013a 0x1e1c357865d0dd2 0x2de01a80bf004a 0x9400c826b014d))) (q (q (w 0x155408885e4814f 0x1cdc01a80110a76 0x1c0205fc7bf0fca 0x1f7421980d98bfe) (w 0x3c601a80110b52 0x2024278811710e5 0x1b7425d8a33084e 0x11a416685c70cae)) (q (w 0xd4008847d01e2 0x1fdc4e486af0dd2 0xd400884788203 0x3872082c025002e) (w 0x6fc23584671686 0x5c01a801111f6 0x1abc374810500b6 0x2fc08087f71392)))) (q (q (q (w 0x5c01280a7016e 0x16c01e80ba80b7 0x16e01280350022 0x9ac4248b131051) (w 0x23ba053c019114e 0x6ac00888c102f6 0x4064b481348177 0x1ff440c88150181)) (q (w 0x1abc37487bf0e6e 0x16dc23882208183 0x20dc65983b90f72 0x5cc08f883b04a6) (w 0x3040488b77179a 0x2a4c35786e90202 0x25fc1ff89c9141a 0xd32060c1ab0fee))) (q (q (w 0x126c31e83b91c96 0x25fc06084670086 0x1ba405380bb0fee 0x19fc01a81ab0d5e) (w 0x6ac00881e48087 0x4160ee84f08183 0xacc233805d1c39 0x42c0428091020a)) (q (w 0x4405d80430182 0x29c4b3877f0cfe 0xd40d586af0dd2 0x4463e85828087) (w 0x40423e8b088177 0x3bba060c0b71baa 0x244226810508fa 0xf405d80c10216))))) (q (q (q (q (w 0x1abc37480a70086 0x9405b80170022 0x1f7201ec05b0356 0x12ec16684a701b2) (w 0x3c3a021c0350022 0x6445388ab0506 0x11a407840198022 0x2fc04e85151906)) (q (w 0x259c36280b70032 0x63c08b85130762 0x5c012803d0022 0x6402183c48033) (w 0x5c0c781170a1e 0x5e0128011007a 0x165422e847d0bb1 0x259c362809d00de))) (q (q (w 0xac423e880c8033 0x1b140e980191d9e 0x5c0d5801112ce 0x67405b803d004a) (w 0x27c4ef4011806a 0x662398f5c802f 0x20bc4198e331075 0xd61b38010804b)) (q (w 0x4201ec6a10021 0xb84008404385b6 0x1be1c1801080b7 0x42053c37d0021) (w 0x61400840b7830e 0x2fe1bc80108177 0x42060c37f0021 0xd416a40d98702)))) (q (q (q (w 0x40601a817881e3 0x42082c53d0021 0x924008410786ee 0x44610c80108217) (w 0x4208cc37b0021 0xdd4008412f85c6 0x4fe1c28010826b 0x420abc24b0021)) (q (w 0x33bc00841699862 0x5ce662801082df 0x420bbc03512f9 0x137c008417999fa) (w 0x5f66ca801082f7 0x420c0c0350dfd 0x369c00841858412 0x62e16b8010830f))) (q (q (w 0x420c7c2fd0021 0xe6400841919e3e 0x66e19880108333 0x420cec1a90021) (w 0x55400841a98f76 0x6ae689801082ab 0x42036c06d0021 0xf7400841ad87ae)) (q (w 0x7161198010835f 0x16420e4c2070021 0x2400841d3806a 0x75615e80108013) (w 0xe2079c0f30021 0xd7c0084039806a 0xfe01f801083af 0x4203ac0750021))))))) (q (q (q (q (q (q (w 0x78c00841d987da 0x78e783801083bb 0xba008c1930021 0xd4102402f806a) (w 0x37c6788650806b 0x5320c9c12301ba 0x4ac4f88321010a 0x220a6c7270dd2)) (q (w 0x7fc0d541e58e6a 0x1b9c39c41fb86aa 0x33c46c5864a840b 0x8262db8934840f) (w 0x325a00bc0170f29 0x84e4db8b8d0066 0x22dc45781131155 0x243c08988f0842f))) (q (q (w 0x12b448742199262 0x29141d882238b66 0x1ba409589f1010a 0x1ecc11042298d5e) (w 0x8c626181a30457 0x291419583b10455 0x8c44b680850afe 0x4344b98b0707ca)) (q (w 0x220449289311172 0x111433f817102ea 0x243c3fb897f0392 0x22e2115c90f03fa) (w 0x72411580930452 0x8a608288d7007a 0xba115c42b005d 0x5d408688f105d6)))) (q (q (q (w 0x1abc37481fd02e2 0x140a118c7f70f82 0x5d429f85070892 0x12b409589f102e2) (w 0x72c11880930daa 0x25cc2ad8cd30432 0x1dfc3c587c1121e 0x259c3fb88b90dd2)) (q (w 0xf411481050d5e 0x58c0fe41759236 0x331c2f58bfc8453 0xcfc3ea829f0463) (w 0x60631281808467 0x7743df87d90465 0x25cc64781c08467 0xfc03a82090476))) (q (q (w 0x331a11cc71f0466 0x5d2120c1dd070e 0x1afa11cc03d0472 0xbe43a08b5714ce) (w 0x1abc312852d0a52 0x2a5c583897308ea 0x22cc45e88af100e 0x5d4054823910c6)) (q (w 0x16211cc105007a 0xc544c0896d0762 0x1ce419b81090626 0x1660e4890d0b6e) (w 0x9262e285c314a1 0x25cc23487e70259 0x8e401e80590497 0x92c457405982ea))))) (q (q (q (q (w 0x5d411c803d00b2 0x8c40824059820a 0x247c37387d5053e 0x1efc3ec88b103ba) (w 0x1edc00d83a08463 0x39642eb8a1912da 0xcdc0848313062a 0x19fc0828edd0e72)) (q (w 0x1d044bf8ab50462 0x241c40986af0fee 0x164458891910f2 0x6e0ba80a9007a) (w 0xbac1c984b3005d 0x1ccc47a820915d6 0x1f0435786e90466 0x161a02cc3cb0fee))) (q (q (w 0x5d41e580591b16 0x814082801b007a 0x4260b287b880b3 0x16dc2c480350442) (w 0x3a2c4f882eb0772 0x22bc4738875121a 0x181c3fb897f0efe 0x24c36a87f50f9a)) (q (w 0x259c3c586af0dd2 0x261433b8ec8806b 0xcdc5a08ea10d2a 0x41433f80350e72) (w 0x135c4c2403583ba 0x19fc049852f1682 0x9320b2c8eb020a 0x14cc2c281710afe)))) (q (q (q (w 0xcf40b286d513e2 0x25cc39c83e5084a 0x21b447585b7160e 0x1e2c35786e911de) (w 0xd43fb87c112ce 0x12ac5754165820a 0x5c412682f9040b 0x25cc124846f0166)) (q (w 0xe4c62182eb0ab6 0x1abc37481650cb2 0x1fdc3e087bf0f2e 0x6020b2c035020a) (w 0x156c7ab861916f2 0x85c39c84030726 0x22cc45b8cf11156 0x1ba43a0803502ca))) (q (q (w 0x25fc3df87e50d5e 0xd608287f70f82 0xe4c1758dc50455 0x22c448388e91dba) (w 0x1fdc37487c1006a 0xf402c81050d5e 0x1d200dc01b02ea 0x97201ac1e5013e)) (q (w 0x2914123836b0762 0x44401f8935017e 0x79401a809f021e 0x15843118d70806b) (w 0x12cc078871704e6 0x28bc32681b50956 0x1d04188866716ae 0x25fc3df87d90d5e)))))) (q (q (q (q (q (w 0x24643fa87cd0fee 0x247c76e8907122a 0xd600d803d006a 0x239c408801911ed) (w 0x13628f804c8033 0x81202cc86d11ca 0x93419582f90ab2 0x310c1c98b190856)) (q (w 0x6402c84030cb2 0x1e5c35786e90c0e 0x1f343fb87c10f7e 0x83c0bd40198fea) (w 0x75400282930426 0x25c0098019000b 0x8ec0eb4013813e 0x24d448988f50226))) (q (q (w 0x184400987f70f82 0x4e01a801b007a 0xbc04d83bd0f8d 0x3714474842b0726) (w 0x4c48c89071dba 0x1abc3fb86e90f82 0x4e082803d006a 0x71c06c82d30305)) (q (w 0xe6c123817b0222 0xac0fd844b0316 0xd6225818a8033 0x112c00a80611691) (w 0x1e4007401588ce 0x1660fd82ef1466 0x1e61d4847f00f1 0xd44043847f14e5)))) (q (q (q (w 0x7ec14e863910ca 0x25e0ec80878156 0x42c10e8c0d0ce1 0x250c232409b83f6) (w 0x25c43b40bf815e 0x1e476441138056 0x7ec08982ef0192 0x45c02c88608227)) (q (w 0xac055808512da 0x2fe2db80be82cb 0x1640ec80870eb5 0x25fc3168165017e) (w 0x554089802b0fee 0x179c1e388768227 0x3c0c24780cb0216 0x7ec23484cf0a42))) (q (q (w 0x20ca065c0150056 0x78c08b811f13fe 0x2fc04280ab12da 0x1e5c01588f70196) (w 0x32e3fb897f0f7e 0x7c410f805f1d71 0x45c0b1833501b2 0x1abc374896d0362)) (q (w 0x2ac0f1805f810a 0x11a401180bf0476 0x55401580cb12e6 0x8e08987f712fe) (w 0x14cc20481a704a5 0x11d425688db1afe 0x23fc2ad8b0712e6 0x8c43e890d1032))))) (q (q (q (q (w 0x1ba43c587cd0c0e 0x111435789670fea 0x4c0898155002a 0x277a011c03d0036) (w 0x245a04bc02b012e 0x25c17780c900f2 0x179c48b407983f6 0x277c0ec8157030e)) (q (w 0x91c04d805e812f 0x1ebc42980970016 0x23e46f684ad058a 0x1e2c3e6815500f2) (w 0x246448389670fea 0xf40fd802b0046 0x762011c01b0026 0x6a008c10b0022))) (q (q (w 0x15ec221407982aa 0x3c249862700f6 0x106c43b82ef0192 0x86c4088467035e) (w 0x1ee00281fb11ce 0x5f402f8327045d 0x2cec008806d11c2 0x5ac42680590a26)) (q (w 0x25cc0fe846902c6 0x145a083d911de 0xefc017405980f6 0xb62017c4030b6e) (w 0x2d0403d80590806 0x1474063822080b3 0x113c1dc80510a2e 0x21d448688f70b6e)))) (q (q (q (w 0x25fc3df879711ce 0x1fd43e686070fee 0x28bc3328c4680a3 0x16dc29c84ad105e) (w 0x23fa02fc8ef11ca 0x100c215802f0766 0x164028805f0726 0x1fdc37487670f82)) (q (w 0x1e433f86af12ce 0x8c00d8013007a 0x1f041c9802e8027 0x10ac3fb86c50ece) (w 0x241c6e288e912ce 0xf401180131232 0x15746bf4013820a 0x6cc5958f0e8037))) (q (q (w 0x118a011c9670d8a 0x12fc0c689270802 0xdbc11f814a805f 0x14600988d70912) (w 0x4a02cc7db1091 0x2e32036c1d9008e 0x1e66638d53045a 0x3c8424d86851c39)) (q (w 0x331c6a980790c06 0x76403687e70026 0x862036c0510216 0x1ee3fb87c10476) (w 0x1b140d9802300b1 0x4ac527402392ce 0x18ec0498e8b08d2 0xb40d9805d0a26)))))))) (q (q (q (q (q (q (q (w 0xa7c03c82b5010a 0x1d9c036807b0cba 0x42c02889670d8a 0x2c0c551402d807a) (w 0x122402cc0c500a3 0x21243b78b2a80bb 0x1743ea88af04d6 0x90414f8467041e)) (q (w 0x4c01681d711ae 0x1f6c541402d807a 0x5ac369405d85ee 0x25b40d889f11d16) (w 0x1b64b386c50126 0x9ac42488831155 0xb4082407b915e 0x25e0568a46805b))) (q (q (w 0xa72056c0f511f9 0x7241328a450066 0x9ac0c482468067 0x58c0d887c5010a) (w 0x1ea062c0930392 0x259c3c586c50f8a 0xec452240c78126 0x1b409580850a0e)) (q (w 0x1dfc48788b9095a 0x32604981c912ce 0x3cd4245894d037d 0xea427585a903b2) (w 0x15dc33b84f31006 0x1a8c22885bd0d96 0x42c08c81070192 0x4c016803d0392)))) (q (q (q (w 0x1a8c08b84528193 0xcc042806d12da 0xf401680130192 0x107c27585bc8193) (w 0x19ca065c67b0cae 0x16a41d2870107de 0x23c2065c0cb0fba 0x2d2207ac90f0766)) (q (w 0x3d404941139722 0x4c01680c90196 0x116c28540c9807a 0x30405685a90066) (w 0x31435185bd0aee 0x31a056c9670d8a 0x3240b180ad0196 0x2b601e802d0026))) (q (q (w 0x46407f802f1e69 0x31611f867103b2 0x3ac06c830302b9 0x13a426980ef001e) (w 0xcc042817f0a1e 0x143a019c013018a 0x4b4019854b1aea 0x25c22b842f0082)) (q (w 0xf435185a90b62 0x191405481c903ba 0x2b401680130912 0x2cf40f684188067) (w 0x12245a08aa31a3e 0xb40e48097807a 0xce01980ad0026 0xe1c1c581110425))))) (q (q (q (q (w 0x13ac3488add0c66 0x1f7459d89850936 0x1a6c01240c59682 0x9141cd84550cee) (w 0x65a064c20f0c66 0x83c31988651c8e 0x32e0ee8241053a 0x7c4012833d1bc1)) (q (w 0x34fc1538b8d1c8e 0x4c16680cb0192 0x1c9c4b3877f03ba 0x2eec35840258d5e) (w 0x1c0423387a90bd6 0x942d4812d085e 0x25fc4b386c51682 0x2834502807b0fee))) (q (q (w 0x1b406381a7010a 0xf405680c50126 0x4140198013005a 0x7fc0f1832c804b) (w 0xcdc14f82a702ae 0x1bc09f87390cba 0x40c07c402d83ca 0x7fc10e8365005e)) (q (w 0xdac0c8813b0d46 0x4440098121020a 0xce01281e503b2 0x8740d9811702d1) (w 0x7640198247010a 0x1b1401e81110232 0xce01281e512ce 0x20c44198ded1075)))) (q (q (q (w 0xa7c1c8834b083a 0x36416281e302ae 0xb4090803300ea 0xf40f280130b36) (w 0x1fd43e686af0e82 0x19c2016c025020a 0xbc0ff80f9060a 0x34f408b836b0322)) (q (w 0x5ac0428a19048e 0x4640ec890f1656 0x794009810b0222 0x940168859007a) (w 0xcbc3668b48805b 0x1ce432e8337053e 0x55a017c9670d8a 0xb401781e30fce))) (q (q (w 0x91a016c02503ca 0x4440ec809b02c2 0xce012810503ca 0x142c193845b045d) (w 0x16a434c86770a1e 0x15dc30586cb11fa 0x4140b086a30b7a 0x4fc16140ad83f6)) (q (w 0xa408a40c5833a 0x6fc0e8835119ee 0x45c4ff83350332 0x79412380850366) (w 0x31408289670d8a 0x2b400c803301b2 0xb40fd803d0026 0x1a0c0ab4029804a)))))) (q (q (q (q (q (w 0xcc0fd80d90052 0xf400980ad0032 0x1fea00cc025005a 0x6409783df0646) (w 0x94082802d0066 0x8741b74019807a 0x4440f1801306d6 0x18f2014c02503ca)) (q (w 0xa41238ca1047e 0x373401281e50222 0x162014c0130912 0x9401e80290682) (w 0x91a014c0130912 0x76404d867105de 0x7ec0f2810b0222 0x78c7a4402d804a))) (q (q (w 0x1a8c04385b1085e 0xb400a848903ca 0x940828013016a 0x41404b8012802b) (w 0x2ac64d824e805b 0x12240148015005a 0x5601280130032 0xcd419b81170825)) (q (w 0x5540124019865a 0x7fc1228d528053 0x64357402d8216 0x18ec310808c8033) (w 0x2144768e4108d2 0xf9c0f18079000a 0xb400c82c50086 0x8ec0858111007a)))) (q (q (q (w 0xa408287f50f9a 0x3492002c015004a 0x129a00cc65d053e 0x11a443f83a504a2) (w 0x188404288ed1c82 0xaa40a08b4910e6 0x6b41f382030652 0x3641628043025e)) (q (w 0x75c1a0803d0032 0x543fa87cd000a 0x940098029020a 0xc3c33b82cc800b) (w 0xcbc12280e70c76 0x46408383510356 0x42c008867100c2 0x4601281fb0026))) (q (q (w 0x14008802f0049 0x329c0a840158052 0x77c2dd86270c5e 0xc8c1d38b490d32) (w 0xf9c0bd81350406 0x54021812f035a 0xa400281fb0022 0x305a002c0250026)) (q (w 0x3040024011853e 0xcbc0088b488027 0x28640d88117010a 0x1b14009800502c6) (w 0x94357874112ce 0x2ec05b875a8023 0x1405380108027 0x27e42568066800b))))) (q (q (q (q (w 0x1dfc049835b12ca 0x1bc432401192ce 0x27a41c64015827e 0x267c10e83ba8033) (w 0x17741dd4025879e 0x8746ad4029971a 0x42c663863b0052 0xbe4b281e6805b)) (q (w 0x1dec08b815f1bad 0x24c0e18a3d005e 0xea4218898b094e 0x118c1fd8419086a) (w 0xeec0bc83b10c66 0xb414f823f048a 0x41c21c80250082 0x2a4088803d00c2))) (q (q (w 0x764085807d0ce2 0x1446b851107fa 0xce10787c8805f 0x1fa021c6b71155) (w 0xd844c5830f098e 0x40c23e87870d4e 0x22bc4e088b080b3 0x1f64494406789c2)) (q (w 0x199c08587bf0fce 0x25ca03cc8d7067e 0x22c403ec7e7180a 0x1f4489407f915e) (w 0x16403f8079123e 0x42c01986710222 0x18421c8107007a 0x141a981d911ae)))) (q (q (q (w 0x2cbc42440338a22 0x217202cc8ab115e 0x1f647a8913165e 0xbc019805900f2) (w 0x1c45fe4033807a 0x183c0498043067e 0xcc0498b4d0bd6 0x1401e80610872)) (q (w 0x464017851111ae 0xce4c38004805f 0x11f400680b10539 0x3609f801500de) (w 0x19c00684e100b1 0x36288800506a6 0xfc033c7e71691 0x141d18033001a))) (q (q (w 0xa7c298829c801b 0x6a40ce80150256 0x64042842c802b 0x3ea00cc33f0186) (w 0x6445788491b16 0x1d43074019807a 0x3404980150032 0x235c1d180d9007a)) (q (w 0x143a006c02f000a 0x275201fc2ed02de 0x5b40428513022e 0x1be19f83f91692) (w 0x22bc4588e7b100d 0x1be22f806f1156 0x1763c3805d04d5 0x23d440f8e7b123d))))))) (q (q (q (q (q (q (w 0x117c02e806f1226 0xfc0f4805b03c2 0xcc1a98135058a 0x34002802f007a) (w 0x374a02ec8d70a22 0x1c9c14f831b03e2 0x1f419f86af0faa 0xb14019805d00b2)) (q (w 0x166017800d007a 0x22c202ec33f0cdd 0x22cc457804d809a 0x176049805d10c6) (w 0x1e1c13582f70cdd 0x374c04281f100ba 0xe8c21e83e70c72 0x17603a8093000a))) (q (q (w 0xc8438e873714f1 0x134049406f8256 0x22bc13588b310c6 0x55c0f8829f00de) (w 0x17402d81e107be 0x141da8093058a 0x14c5a4404d80ea 0x275418e80850e3a)) (q (w 0x62029c12b067e 0x660498075009a 0x6430780530085 0xb1401e80590126) (w 0x41401788d7001a 0x22c200cc0c1001b 0x4ac0f788490036 0x19a00dc0931432)))) (q (q (q (w 0x340b181b1010a 0x364b386c50032 0xbd411b8ef9180d 0x140068185041a) (w 0x1e4c5fe89048033 0x1cdc39d877912b6 0x184016829f0722 0x332c0988337007a)) (q (w 0x7841ea836b022e 0x17ac0e283b10062 0x178c3a2867102f6 0x42c0888511162e) (w 0x140068019041a 0x45c19b8958805b 0x21414f839d07aa 0xb415d8dd3035a))) (q (q (w 0x140068019041a 0x1b8c0cb400d820a 0x42c1a780290d32 0x1444002800d007a) (w 0x3e433b84cc8033 0x3fc014c05b061e 0x25b408b8dd70dc6 0xf40128019010a)) (q (w 0x14441a78671020e 0x66006810b000a 0x144c014830d0d29 0x42c288834f0ce2) (w 0x140068107007a 0x96002800d1472 0x25d424380911e6d 0x3cc0dc891b0b4a))))) (q (q (q (q (w 0x39e44b3879d11e6 0x19cc0a18a1912da 0xf42f085fb02a2 0x39c08b8019020e) (w 0x14441a786710cee 0x28e4006810b000a 0x16c01280e7061e 0x14441a78671020e)) (q (w 0x96006810b000a 0xb63578ced0085 0x24c64b85dd032d 0x9419b86e3005a) (w 0xd3c01e811103e2 0x3408580050a22 0x228441740258032 0x1d9c45c89b51e1e))) (q (q (w 0x259c48d896d0d8a 0xb2017c47d005b 0x2f4011c02f0046 0xd3c3388695061a) (w 0x3401e810b0a22 0x8a016c085000a 0xf4088802d026e 0x1b8c011402d810a)) (q (w 0xec404280b1005a 0x942f48b8d1996 0x764088803d0032 0x42c002800d0a22) (w 0x54447983f28033 0xa418781430cee 0x1062011c10300b6 0x3e42318597028e)))) (q (q (q (w 0x1b8c1f981430102 0xf402d81030046 0x39e400d4023820e 0x4440118047007a) (w 0xd3c33881d900b6 0x14441228beb0216 0x6411f800d130e 0xcec18e401b800a)) (q (w 0x2bac32481db034e 0xfc4059855b0742 0x54c66f862505d6 0x23c448784030382) (w 0x1c9c45c8881124a 0x1abc48d86c50ece 0xf4023823b12ce 0x9142f483b10036))) (q (q (w 0x19c417881d90032 0x140068511069e 0x4ac11140198216 0xf404983b10086) (w 0x82c1fe83530bd2 0x30400c8511000a 0x95c05581de8033 0x6141f481731d6a)) (q (w 0x1a5200dc0050032 0x36445d802385f6 0x960c283e9002a 0x13d2014c30909e9) (w 0x160401480d905fe 0x33944d340298cee 0xb0c02486770052 0x55c055829d004a)))))) (q (q (q (q (q (w 0x135400d81e903c2 0x6141f489870126 0xf400c8005001a 0x5bc1768b0a8037) (w 0x17b4007813f01b2 0x53445c4025879e 0x15425140298d5e 0xa413781a5158a)) (q (w 0x5406c82c5006a 0xa6049851107d2 0x6941378b391ba5 0x48413586a71bae) (w 0x36416280e90052 0xfa4594800f002a 0x3401280930a22 0x2c01e8019000a))) (q (q (w 0x1545a440158036 0x29142ee8e54804b 0x5646eb4029853a 0x3a4014808512da) (w 0x9b40e180d902de 0xd40058025053e 0xfa400780330126 0x1400680190a22)) (q (w 0xb6042806c804b 0xb4014402f9692 0xcc012802f053e 0x2ca400780350082) (w 0x3400a851107d2 0x2c01e8019000a 0xc0c18540158036 0x5402d80d9004b)))) (q (q (q (w 0x5600c800d0036 0x6e0b987e70339 0x1c9c014c58d0085 0x24c66581f10d5e) (w 0x5bc16282ed0a1e 0x6c007813f01b2 0x64002851107d2 0x20a00dc015007a)) (q (w 0x9b412b80a10b4a 0x3451e838903be 0x39e40d8402d800a 0xb40078257010a) (w 0x362016c9670d8a 0x6c0168031807e 0x64002851107d2 0x332019c03d002a))) (q (q (w 0x95c05080850942 0x28e201ac38903be 0x374c1c68c97066e 0xd4005800f04da) (w 0x1d04002851107d2 0xcc018800d0d5e 0x6c00a803d0032 0xb4136802e801f)) (q (w 0x3c665886501b2 0xfa400a803d0036 0x6e00c80050a22 0x7c400d82c50051) (w 0x3c39380931996 0xf400285110d5e 0xc04011400f802a 0x34007802501b2))))) (q (q (q (q (w 0x214089400f8032 0x1d044b386c50362 0x6400781630d5e 0xa740c28a9e801f) (w 0x1400c800f0416 0x3b4148400f820a 0x11645de808b02de 0x2fd42f386390cf2)) (q (w 0x10440cd840f04e2 0x5600281050a22 0x540f48307198d 0x14006800f0bea) (w 0x103a00ac155001f 0x26c6e980150bce 0x7ec0d58351045e 0x14006800f041a))) (q (q (w 0xb2419c831a800b 0x3dc09e8738801b 0x1c84006800f821a 0x1fdc3fa86c312fe) (w 0x249445c89311292 0x235c33f80051102 0x312c261831e802b 0x23ac436800d0faa)) (q (w 0x2743fa87211d5e 0x17040ed400d812a 0x16dc75f82350f36 0x64c0938243047a) (w 0x1b0c4b686bd09ba 0x53c3e687f712fe 0x663fa872103ee 0x894121824d1ccd)))) (q (q (q (w 0x27cc26e8193024e 0x174c3fa87cd12da 0x6e3fb897f03ee 0xcfc06a85c10d11) (w 0x1f343df87d90326 0x73400c86670fea 0x1c8419f831f0636 0x23d200cc1f70fea)) (q (w 0xec4042809d0d02 0xac453b801b103e 0x25fc00c88890412 0x1dc49a40198fee) (w 0x8e00287bf0032 0x3352012ceb901b1 0xa653e86a90852 0xa40fc801f1301))) (q (q (w 0x1b144b681b10b0a 0x25fc0da87e512ce 0xa63df87d90fee 0x934458843b14f9) (w 0x26404a8d4306de 0x6d40728029010a 0x33c445e8d8b0c9a 0x218c45988b7040e)) (q (w 0x1f644bf87cd0046 0x143df87f70fea 0x111c049402d802a 0xc6c19083370256) (w 0x143fa872103ee 0xf041138de0805f 0x29dc2e98e5907c6 0x1234243403183ee))))))))) (q (q (q (q (q (q (q (w 0x2062019c4691a6a 0x27404788ef1c5a 0x1af42db801a806b 0xc200dc7f70d86) (w 0x1edc3aa80318b6e 0x734168846d049a 0x1fdc4bf867f005e 0x27404c87f50e42)) (q (w 0x19fc00d8005012a 0x2344504402f800a 0x27c408b80930a1e 0xfe4b386c512da) (w 0x35e41ed80fd0831 0x5cc06880070016 0xea413a8b2104ee 0x118c23280af0c76))) (q (q (w 0x326c24682b703d6 0xd447788191b9e 0xfc042809d011e 0x540168005005e) (w 0x19340bb838c800f 0x22cc12c81f30cda 0x1fd43e687bf0e6e 0x218c0fc80030e2e)) (q (w 0x89412685f28007 0x18c143801f07c6 0x39fc34c400b9302 0x16140058003140e) (w 0x19fc4b681b10326 0x1b0c4b386c510c6 0x22dc3fa87cd0fee 0x123405f400399e2)))) (q (q (q (w 0x2146a18adf006b 0x1fdc4bf8003007f 0x140168007116e 0xf8c0d14003802a) (w 0x2204492800e800f 0xbc40fb88d70cfe 0x24c43fb897f0d86 0x3e00180051172)) (q (w 0xd6200ac1230171 0x20ec0b38857036e 0x6c408b811d0986 0x21f44b386c512da) (w 0xa0400a846c805b 0x31b46258819005a 0xbc4011865d0562 0x1fd4390800f0006))) (q (q (w 0xb6490887d000a 0x9343aa87b90061 0x7dc00a8099013a 0x27cc02581cb0cfe) (w 0x1c843fb897f0922 0x8c002802d0fea 0x355c2e94031801e 0x25415182a114f6)) (q (w 0x7a400a801b0132 0x1c843fb897f05e2 0xc414f81f70fea 0x3c00180230cfe) (w 0x7ca00dc005005a 0x25b4121823d0326 0x1fdc3618a61050e 0xfa011c7f50f9a))))) (q (q (q (q (w 0x7ca016c7f712fe 0xbc433f800b0542 0xa2018c8b310c6 0xc445e82071b16) (w 0x6c401181930b0a 0x1b14178802d12da 0x1f343fb86c312ce 0x22dc45988630fea)) (q (w 0x14007801b19e2 0x35440f40038006 0x3e0478801102a 0x43453b80070ba5) (w 0x7dc3fb897f1102 0x4c0cf8918800f 0x206441d886f19ba 0x385403488ef1262))) (q (q (w 0x4744b386c5000a 0x62009c1631432 0x1f140498013005e 0x140b189670d8a) (w 0x24c00980070006 0x28640d887c5012a 0x1b14001816300d2 0x22e2003c00512ce)) (q (w 0x22dc3fa87ab006a 0x6c440388ab010a 0x1ba40038e1500d2 0x1400181630d5e) (w 0x24c51288f08007 0x27450c87c5022e 0x1f52003c6af0dd2 0x27447a800d0502)))) (q (q (q (w 0x4e140831e801b 0x24a00cc95d050d 0x1c9c009401b80ae 0x4e53686af125e) (w 0x101c26187291895 0x249428983b11d5a 0x1d9c08b86bd0032 0x1b144f880930e82)) (q (w 0x1abc386896d12ce 0x1479988f1000a 0xb609982888047 0x24b439c8339062e) (w 0x6415181270246 0x14357870d12da 0x1e2200cc7bf00ee 0xbe48985ab0806))) (q (q (w 0x144400283490031 0xc0118349001a 0x6a006c0050a22 0x5401c4019930e) (w 0x11a40f8891b1a82 0xf4c6ff85e9134e 0x14d4010803b0eea 0x1abc39389670d8a)) (q (w 0xa3c2568494802b 0x3bb400a8481121e 0x1c04981a71102 0x21404c8511130e) (w 0xc00680050032 0xf0c7a88436800f 0x25941f084f90ae2 0x1fd43e684610022)))))) (q (q (q (q (q (w 0x24c09584450126 0x3a008c099012a 0x4c0de88110ae2 0x23c01e8011137e) (w 0x1c1a485cf12da 0x14441f580930256 0x1e0028003001a 0x1d0432e8b570c69)) (q (w 0x22cc43183190d5e 0xd244b3879d117a 0x1ea006c8ab0a22 0x1e2c00688b1007a) (w 0xc00288b912ce 0x1c45c400d800e 0x3d740d08da4801f 0x22f404988b113f2))) (q (q (w 0x1a5c35d40119b16 0x1e2c0088d071546 0x1efc4b387970fb2 0x261c049800f006e) (w 0xc2e78007001a 0x169c5f84003800a 0xc62003c09d0d5e 0x6aa006cb570c6a)) (q (w 0x144c1ab86050bba 0x24942a78525107a 0x4e441e400f9236 0x24942a78525001e) (w 0x243a007c91b089e 0x1afc01e866d16d2 0x24943d087ed001e 0xa8c150891b1102)))) (q (q (q (w 0x464788b9d000a 0x181409c85dd0a25 0x1ba413081b28027 0xd0c2578c6d0f42) (w 0x1dd40228013107a 0xcdc0d581910422 0x1415082a30022 0x246c4788881124a)) (q (w 0x3c1428b748023 0x140088cd90f42 0x3a42007c8f11102 0x464788901007a) (w 0x1e742c2839508ed 0xb044b68069107a 0x3c086849912ce 0x23c44408925000a))) (q (q (w 0x1e74006400f9236 0x1abc4b3865d0e82 0x246c008800f1272 0x24944408f3311e2) (w 0x336a006c0050006 0x39e2007c6e90112 0x1a4008c47d007a 0xa4517401384f6)) (q (w 0x3400988f0802b 0x35c001400d800a 0x12bc39c4013801a 0x243200cc9670f3a) (w 0x23fc1d9801b807a 0x246400c883b01a6 0xa845f881171242 0x1c3435e80070546))))) (q (q (q (q (w 0x2a00cc09d0d5e 0xcdc2c281ab03e2 0x19fc010c7390b6e 0x1af40348bf101b6) (w 0x6404e86af0e1a 0x1bdc100802c8033 0xf02011c2a31896 0x352472c83e31e76)) (q (w 0x16dc04c82811302 0xcd433686c08053 0x161400581f103e6 0x25b40d8811701b6) (w 0x16dc15082a30052 0x1abc38689670d8a 0xa63fa87cd0f56 0x1614417835702b5))) (q (q (w 0x19fc4b681b1023e 0xb64b386c510da 0x188c20587470f69 0xa0449d81c11cb2) (w 0x17c016809504fe 0x1974151802909ee 0x23a43fa85b70f56 0x6447788eb10da)) (q (w 0x323400d40198cfe 0x27440c847d10ae 0x39fc0d5401b800a 0x6a01ac1f10063) (w 0x36c15286bd0042 0x2fc403480070e1a 0x1404e867f0d5e 0x396408485828037)))) (q (q (q (w 0x1ea404c82810bbe 0xa442684f7005a 0x203432e847d0546 0x16dc362878b0f56) (w 0x21b44b387f50562 0x6400d88ef11d6 0xc002867f0026 0x1bdc0274013801a)) (q (w 0xa8c6368c4b046a 0xf401740198d7a 0x29f40a480a48037 0x1f944b3879d1632) (w 0x1abc3a08b570f7e 0xa2430b864c8043 0x7c00e80f11d5a 0x7e62580230e2a))) (q (q (w 0x2d5c3338021122a 0x1d9c2e783110036 0x1fd43e6874112ce 0x2fc403480db022e) (w 0x274357870d0d7a 0x183a00dc005000e 0x8a016c905007a 0x8448a88f90252)) (q (w 0x1c00d802d16ae 0x1d0438680db0d7a 0xc443578bf100d2 0x27400185cf0026) (w 0x15b4080401b800a 0x11f442e40218ab6 0x4c489881f1656 0x259c3b3801e805b))))))) (q (q (q (q (q (q (w 0x1c3435e87f50f9a 0x52400fc09d0d5e 0xa940168b570cce 0x1c3a087e501b6) (w 0x1abc3df8bf100d2 0x1404e85cf0622 0x1e001801b007a 0x35407180e114d1)) (q (w 0x1fd43e68a1912da 0xa243098d708037 0x400e864d0042 0x69c06d802301e2) (w 0x31b436b87f50f9a 0x193a000cc4b0e2a 0x6c200ec0dd01be 0x74636800108da))) (q (q (w 0x2d5c000c65d0036 0x1abc3a0870d0dd2 0x23ac2e78311000a 0x4c47a866710da) (w 0x1b42010c003000e 0x38742d886210376 0x20343f287e70936 0x23a401e82b10f7e)) (q (w 0x1400388f50042 0x1ce2003c013001a 0x19b438c864d02ee 0x2c0fc81f3046a) (w 0x82466c85850542 0x1fd43e6892d126a 0x1abc386809d0d7a 0x2e5f8806901b6)))) (q (q (q (w 0x1abc490801f19b1 0x365f8806901b6 0x1c3435e85b70029 0x74a00ac6670d5e) (w 0x10fc6a4858503f2 0x3400a85c10b7e 0x36c005866716ae 0x2745f880690d7a)) (q (w 0x1eac357870d0e82 0x352005c7f50f9a 0x54006c01b003a 0x23ac43688f510f6) (w 0x4c003800b11de 0x1e0018311000a 0x1bac3da80351cb1 0x1fd43d5867f0cda))) (q (q (w 0x2e32e82a30542 0x4e48d8065121d 0x8c4c381291201 0x1c343a0855b16f2) (w 0x24942e787e50d5e 0x1b140d880db0f7e 0x243a00fc96d12ce 0x4448d801f00e6)) (q (w 0xc440d8800f1eaa 0x22044b386c50056 0x2162008c0050d5e 0x4c256847d0f5e) (w 0xf440d8901121e 0xac40088095130e 0x11140028881124a 0x462e789670f16))))) (q (q (q (q (w 0x8ec4dd83230049 0x3c1448163053e 0x7c42fa870d0362 0x2ba00fc511193a) (w 0x7c042808f0066 0x1400885f5007a 0x259c3ce86c50d5e 0x1b02008c003000e)) (q (w 0x24c4086828b0016 0x1fd43e6896d022e 0x1d4200fc9251102 0x260449d83b70c46) (w 0xa0413f8029145e 0x24c4086865d0016 0x249400f80950132 0x19fc22280051102))) (q (q (w 0x854018400b8056 0x14007829f1a7e 0x188430e400f8d5e 0x2fcc14f827f0c76) (w 0xaac1fd81ab066e 0x23c01980af08c6 0x2c01e800f010a 0x28343ce8a930022)) (q (w 0x1c015800512ce 0xd1439c400b8006 0xa8c09483a103b6 0x24e4480890f0542) (w 0x6c401e86070cba 0x1f344b386c512da 0x3e00288810fea 0x3648286670019)))) (q (q (q (w 0x3404a84450025 0x1fd43e6803d0c0e 0x20e444085cf001e 0x24e2008c0050a22) (w 0x9c1d88c1b01aa 0xf4303800d0022 0x1f34440800f010a 0x20e44b387f50efe)) (q (w 0x2c00380050a22 0x1ac66e80ce801f 0x20fa008c48b0376 0x286408b828b058a) (w 0x1dd405180111cf2 0xac448d86a31036 0x143fa87cd031e 0x652008c03d0c22))) (q (q (w 0x24e4480890f021a 0x2c007803d0022 0x1c0f28003000e 0x6432e400f8006) (w 0x49409480d50362 0x1c344b386c50036 0x46357874116ae 0x4a40d380230cb9)) (q (w 0x236c0a28b79024a 0x1c343a0891f0b56 0x22243df87e50d5e 0x259c3c584ad0812) (w 0x1a9c56d40139226 0x1ebc42e80131a0e 0x244c15884ad103e 0x1e2c2e78005120a)))))) (q (q (q (q (w 0x1fd43e6860712ce 0x4400088f88027 0x2d5c38689670d8a 0x633386af0e82) (w 0x660e681cf1ee1 0x1f3400c86070001 0x46c41840018fea 0x7432e8cdd0046)) (q (w 0x4400d800d101e 0xac40008b570cce 0xf430380130032 0x1d0438687cd130e) (w 0xc4400286af0fea 0x2c00185cf088a 0x43a000c007001e 0x3648f89130452))) (q (q (w 0x26400e81d30c99 0x545ab86670036 0x21e476e8919122a 0x5c022800d013e) (w 0x1f3435787410622 0x1a72006c18f0fea 0x1cd400684890d46 0x40078005007a)) (q (w 0x1600180070016 0x16ac48981f5021d 0x23e2006c905123e 0x27c76e8907032a) (w 0x142006c009001a 0x342448dcd1942 0x40028009007a 0x2c0038003001e)))) (w 0x20a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h15 h16 h30 h31 h32 h53 h55 h56 h59 h61 h62 h79 h95 h96 h97 h108 h117 h123 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3898,(R u1 Z8 1),(R u1 Z8 1)⟩,Z941,(R u53 Z1860 53),Z2691⟩,⟨⟨(R Z298 u66 66),(R Z4009 u56 56),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1135,Z2041,Z3085⟩,⟨⟨Z489,(R Z4120 u56 56),Z489,Z489⟩,(R u82 Z1323 82),(R Z2191 u59 59),Z3521⟩,⟨Z653,(R Z1494 u95 95),(R Z2378 u126 126),Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3918,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),(R u34 Z1910 34),Z2753⟩,⟨⟨Z329,(R Z4030 u56 56),Z329,Z329⟩,(R u32 Z1184 32),Z2060,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z522,Z4141,Z522,Z522⟩,(R (R Z1367 u31 31) u59 59),Z2230,Z3575⟩,⟨Z720,(R u34 (R Z1729 u2 2) 34),(R (R Z2458 u16 16) u64 64),Z3764⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3938,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u53 Z1038 53),(R u98 Z1950 98),Z2912⟩,⟨⟨Z388,Z4053,Z388,Z388⟩,(R Z1233 u96 96),Z2096,Z3333⟩,⟨(R Z560 u79 79),Z1404,(R Z2299 u61 61),Z3619⟩,⟨(R (R Z826 u79 79) u96 96),Z1768,(R u34 (R u18 Z2557 18) 34),Z3806⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3982,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1089 18),(R Z2006 u111 111),(R u125 Z2957 125)⟩,⟨⟨(R u1 Z423 1),Z4097,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1267,(R u34 Z2131 34),Z3462⟩,⟨(R Z617 u108 108),(R Z1443 u96 96),(R u62 Z2337 62),Z3680⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),(R (R Z2641 u119 119) u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,(R u53 Z1872 53),Z2695⟩,⟨⟨Z304,Z4013,Z304,Z304⟩,(R (R Z1155 u31 31) u55 55),Z2045,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z498,Z4125,Z498,Z498⟩,(R u82 Z1331 82),Z2211,Z3539⟩,⟨(R Z666 u79 79),(R (R Z1552 u96 96) u126 126),(R u63 Z2388 63),Z3738⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3923,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R u34 Z1922 34),(R (R Z2800 u117 117) u126 126)⟩,⟨⟨Z336,Z4036,Z336,Z336⟩,(R u32 Z1199 32),Z2067,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u15 Z530 15),Z4147,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1381,Z2235,Z3582⟩,⟨(R u15 Z737 15),(R u98 Z1739 98),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3786⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3944,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1051,Z1962,Z2932⟩,⟨⟨Z398,Z4057,Z398,Z398⟩,Z1239,Z2103,Z3341⟩,⟨Z565,(R u32 Z1412 32),(R u125 Z2308 125),Z3635⟩,⟨(R u18 (R u1 Z833 1) 18),Z1778,(R u98 (R u82 Z2583 82) 98),Z3833⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3986,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1108 82),Z2011,Z2968⟩,⟨⟨(R u65 Z440 65),Z4105,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,(R u98 Z2148 98),Z3467⟩,⟨(R u15 Z621 15),Z1464,(R u62 Z2343 62),Z3688⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R (R Z2646 u119 119) u123 123),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3908,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z963,Z1887,(R u53 Z2706 53)⟩,⟨⟨(R u15 Z309 15),Z4020,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1167,Z2052,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4130,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1341,(R (R Z2220 u108 108) u123 123),Z3546⟩,⟨Z671,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R u63 Z2396 63),Z3747⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3929,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R u98 Z1936 98),Z2898⟩,⟨⟨(R Z348 u79 79),Z4041,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1214,Z2080,Z3317⟩,⟨⟨Z541,(R Z4154 u56 56),Z541,Z541⟩,(R Z1391 u123 123),Z2242,Z3595⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1746,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3792⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3951,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1071 u117 117),(R Z1982 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z402,Z4062,Z402,Z402⟩,Z1251,(R Z2114 u97 97),Z3415⟩,⟨Z597,Z1424,(R u125 Z2322 125),Z3642⟩,⟨(R u82 (R u65 Z859 65) 82),Z1790,(R (R Z2615 u55 55) u59 59),Z3841⟩⟩,⟨⟨⟨Z281,Z3995,Z281,Z281⟩,(R u82 Z1115 82),Z2018,Z2989⟩,⟨⟨(R u65 Z447 65),(R Z4110 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R u98 Z2161 98),Z3493⟩,⟨(R u15 Z631 15),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2356,Z3697⟩,⟨Z917,(R u98 Z1829 98),(R Z2670 u56 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3912,(R u1 Z100 1),(R u1 Z100 1)⟩,Z969,(R (R Z1903 u97 97) u117 117),(R (R (R u53 Z2721 53) u55 55) u61 61)⟩,⟨⟨(R u15 Z317 15),Z4025,(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1179 u95 95) u119 119),Z2056,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u15 Z513 15),Z4135,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1355,Z2226,Z3560⟩,⟨Z715,(R u34 (R u1 Z1669 1) 34),(R u63 (R u15 Z2402 15) 63),Z3759⟩⟩,⟨⟨⟨Z184,Z3933,Z184,Z184⟩,(R u82 Z1012 82),(R u98 Z1943 98),(R Z2908 u119 119)⟩,⟨⟨(R Z379 u16 16),(R Z4046 u56 56),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1227,Z2089,Z3323⟩,⟨⟨Z548,(R Z4163 u56 56),Z548,Z548⟩,(R u32 Z1395 32),Z2283,Z3615⟩,⟨Z816,Z1763,Z2512,Z3800⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3957 u56 56),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,Z1988,Z2946⟩,⟨⟨Z406,Z4083,Z406,Z406⟩,Z1260,(R u34 Z2119 34),Z3449⟩,⟨(R Z613 u108 108),Z1436,Z2331,Z3661⟩,⟨(R u18 Z891 18),(R Z1795 u97 97),Z2623,Z3858⟩⟩,⟨⟨⟨Z288,Z3999,Z288,Z288⟩,Z1126,(R Z2032 u56 56),(R Z3012 u126 126)⟩,⟨⟨Z455,Z4115,Z455,Z455⟩,(R u18 Z1303 18),Z2172,Z3500⟩,⟨Z643,Z1490,Z2364,Z3716⟩,⟨Z936,(R Z1850 u108 108),Z2680,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3899,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z948,(R u53 Z1866 53),Z2692⟩,⟨⟨(R Z299 u66 66),(R Z4010 u56 56),(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2042,Z3087⟩,⟨⟨Z491,Z4121,Z491,Z491⟩,(R u82 Z1325 82),(R Z2193 u59 59),Z3524⟩,⟨Z654,Z1532,(R Z2379 u126 126),Z3726⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3920,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),(R u34 Z1916 34),(R u62 (R u53 Z2761 53) 62)⟩,⟨⟨Z330,Z4031,Z330,Z330⟩,(R u32 Z1187 32),Z2063,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨⟨(R u15 Z524 15),Z4142,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1369,Z2231,Z3577⟩,⟨Z721,(R u98 Z1735 98),(R (R Z2459 u16 16) u64 64),Z3773⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3941,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u53 Z1039 53),Z1955,Z2920⟩,⟨⟨Z392,Z4054,Z392,Z392⟩,(R Z1234 u96 96),Z2097,Z3335⟩,⟨(R Z561 u79 79),(R u32 Z1406 32),(R Z2300 u61 61),Z3620⟩,⟨(R (R Z827 u79 79) u96 96),Z1769,(R u34 (R u18 Z2560 18) 34),Z3809⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3983,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1095 18),(R (R Z2008 u111 111) u119 119),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z424 1),Z4099,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1273,(R u34 Z2132 34),Z3463⟩,⟨Z618,(R Z1445 u96 96),(R u62 Z2339 62),Z3682⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R (R Z2642 u119 119) u123 123),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3904,(R u65 Z28 65),(R u65 Z28 65)⟩,Z960,Z1874,Z2696⟩,⟨⟨(R u15 Z305 15),Z4014,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1156,Z2046,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z501,Z4126,Z501,Z501⟩,(R u82 Z1332 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3540⟩,⟨(R Z667 u79 79),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R u63 Z2390 63),Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3924,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),(R u34 Z1923 34),(R (R Z2801 u117 117) u126 126)⟩,⟨⟨Z342,Z4038,Z342,Z342⟩,(R Z1205 u56 56),Z2070,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u15 Z531 15),Z4148,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1388 u95 95),Z2236,Z3589⟩,⟨(R u15 Z739 15),(R u98 Z1740 98),(R (R Z2483 u108 108) u111 111),Z3787⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3945,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1052,Z1965,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z399,Z4058,Z399,Z399⟩,Z1242,Z2106,Z3375⟩,⟨Z575,(R u32 Z1413 32),Z2309,Z3637⟩,⟨(R u18 (R u1 Z836 1) 18),Z1779,(R u98 (R u82 Z2586 82) 98),Z3835⟩⟩,⟨⟨⟨Z275,Z3991,Z275,Z275⟩,(R u82 Z1109 82),Z2013,(R u62 Z2971 62)⟩,⟨⟨(R u65 Z441 65),Z4106,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1283,(R u98 Z2151 98),Z3488⟩,⟨(R u15 Z622 15),(R (R Z1468 u30 30) u31 31),Z2344,Z3690⟩,⟨(R u82 Z912 82),Z1824,Z2647,Z3876⟩⟩⟩,⟨⟨⟨⟨Z88,Z3909,Z88,Z88⟩,Z964,Z1893,(R u53 Z2707 53)⟩,⟨⟨Z310,Z4022,Z310,Z310⟩,(R Z1176 u95 95),Z2053,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4131,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1343,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3547⟩,⟨(R (R Z694 u16 16) u30 30),(R u34 (R u1 Z1663 1) 34),(R u63 (R u15 Z2398 15) 63),Z3749⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3930,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),(R u98 Z1937 98),Z2904⟩,⟨⟨(R Z352 u79 79),Z4042,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1215,Z2083,Z3318⟩,⟨⟨Z542,Z4155,Z542,Z542⟩,(R (R Z1392 u95 95) u123 123),Z2247,Z3596⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z1751,(R (R Z2487 u108 108) u128 128),Z3793⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3952,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1072 u117 117),(R Z1983 u55 55),(R u125 Z2943 125)⟩,⟨⟨Z403,Z4063,Z403,Z403⟩,Z1254,(R Z2115 u97 97),Z3424⟩,⟨Z599,Z1428,(R Z2324 u111 111),Z3644⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,(R (R Z2616 u55 55) u59 59),Z3848⟩⟩,⟨⟨⟨Z282,Z3996,Z282,Z282⟩,(R u82 Z1119 82),Z2020,Z2994⟩,⟨⟨(R u65 Z449 65),Z4111,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1290 18),(R u98 Z2163 98),Z3495⟩,⟨(R u15 Z632 15),(R (R Z1473 u31 31) u61 61),Z2357,Z3703⟩,⟨Z924,(R u98 Z1837 98),(R Z2673 u56 56),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3914 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z971 18),(R (R Z1904 u97 97) u117 117),(R (R (R u53 Z2722 53) u55 55) u61 61)⟩,⟨⟨(R u15 Z318 15),Z4026,(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R Z1180 u95 95) u119 119),Z2057,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u15 Z517 15),(R Z4137 u56 56),(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1363 u31 31) u59 59),Z2227,Z3561⟩,⟨Z716,(R u34 Z1719 34),Z2435,Z3760⟩⟩,⟨⟨⟨Z185,Z3934,Z185,Z185⟩,Z1023,(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z380,Z4047,Z380,Z380⟩,(R Z1229 u96 96),Z2091,Z3325⟩,⟨⟨Z554,Z4165,Z554,Z554⟩,(R u32 Z1399 32),Z2285,Z3616⟩,⟨Z818,Z1764,(R (R Z2537 u97 97) u117 117),Z3801⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3958,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1077 18),Z1991,Z2948⟩,⟨⟨(R u1 Z417 1),Z4085,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1262,(R u34 Z2122 34),Z3451⟩,⟨(R Z614 u108 108),Z1440,(R u62 Z2332 62),Z3663⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1796 u97 97),Z2624,Z3859⟩⟩,⟨⟨⟨Z289,Z4000,Z289,Z289⟩,Z1129,(R Z2034 u56 56),(R Z3016 u126 126)⟩,⟨⟨(R Z483 u2 2),Z4116,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1316 82),Z2174,Z3503⟩,⟨Z650,(R u125 Z1491 125),Z2368,Z3718⟩,⟨Z937,Z1852,Z2681,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3900,(R u65 Z24 65),(R u65 Z24 65)⟩,Z950,Z1867,Z2693⟩,⟨⟨Z300,Z4011,Z300,Z300⟩,(R (R Z1153 u31 31) u55 55),Z2043,Z3091⟩,⟨⟨Z492,Z4122,Z492,Z492⟩,(R u82 Z1328 82),(R Z2195 u59 59),Z3536⟩,⟨Z663,Z1534,(R Z2380 u126 126),Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3921,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),(R u34 Z1917 34),(R u62 (R u53 Z2762 53) 62)⟩,⟨⟨Z332,Z4032,Z332,Z332⟩,(R u32 Z1190 32),Z2064,(R u62 Z3194 62)⟩,⟨⟨(R u15 Z525 15),(R Z4145 u56 56),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1370,Z2232,Z3578⟩,⟨Z722,(R u98 Z1736 98),(R (R Z2460 u16 16) u64 64),Z3774⟩⟩,⟨⟨⟨Z194,Z3942,Z194,Z194⟩,(R u53 Z1043 53),Z1958,Z2921⟩,⟨⟨Z395,Z4055,Z395,Z395⟩,Z1235,Z2100,Z3337⟩,⟨(R Z563 u79 79),(R u32 Z1407 32),(R Z2302 u61 61),Z3632⟩,⟨(R (R Z828 u79 79) u96 96),Z1770,(R u34 (R u18 Z2561 18) 34),Z3823⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),Z2965⟩,⟨⟨(R u1 Z426 1),Z4103,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,(R u34 Z2134 34),Z3464⟩,⟨(R u15 Z619 15),(R Z1446 u96 96),(R u62 Z2341 62),Z3684⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R Z2643 u119 119),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3906,(R u65 Z29 65),(R u65 Z29 65)⟩,Z961,Z1880,Z2697⟩,⟨⟨Z307,Z4017,Z307,Z307⟩,Z1158,Z2047,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z504,Z4127,Z504,Z504⟩,(R u82 Z1334 82),(R (R Z2218 u108 108) u111 111),Z3543⟩,⟨(R Z668 u79 79),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R u63 (R u15 Z2392 15) 63),Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3926,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u34 Z1924 34),(R (R Z2804 u117 117) u126 126)⟩,⟨⟨Z345,Z4039,Z345,Z345⟩,Z1211,Z2076,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z532,Z4149,Z532,Z532⟩,(R (R Z1389 u95 95) u123 123),Z2240,Z3591⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1742 98),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3789⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3949,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1057,Z1971,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z400,Z4059,Z400,Z400⟩,Z1247,(R Z2111 u97 97),Z3385⟩,⟨Z585,Z1418,(R u125 Z2310 125),Z3639⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,(R u98 (R u82 Z2587 82) 98),Z3837⟩⟩,⟨⟨⟨Z276,Z3993,Z276,Z276⟩,(R u82 Z1113 82),Z2015,(R u62 Z2972 62)⟩,⟨⟨(R u65 Z443 65),Z4107,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1285,(R u98 Z2152 98),Z3489⟩,⟨Z628,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u62 Z2345 62),Z3691⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),Z2655,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3910,(R u1 Z89 1),(R u1 Z89 1)⟩,Z966,(R (R Z1899 u97 97) u117 117),(R u53 Z2710 53)⟩,⟨⟨(R u15 Z314 15),Z4023,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1177 u95 95) u119 119),Z2054,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z511 u66 66),Z4133,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1344,(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 (R u1 Z1666 1) 34),(R u63 Z2399 63),Z3756⟩⟩,⟨⟨⟨Z139,Z3931,Z139,Z139⟩,(R u82 Z1010 82),(R u98 Z1938 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z353,Z4043,Z353,Z353⟩,Z1218,Z2086,Z3319⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,(R (R Z1393 u95 95) u123 123),Z2276,Z3613⟩,⟨(R (R u15 Z750 15) u31 31),Z1752,Z2488,Z3794⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3953,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1074 u117 117),(R Z1984 u55 55),(R u125 Z2944 125)⟩,⟨⟨Z404,Z4079,Z404,Z404⟩,Z1256,(R Z2116 u97 97),Z3445⟩,⟨Z608,Z1429,Z2329,Z3651⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,(R (R Z2619 u55 55) u59 59),Z3849⟩⟩,⟨⟨⟨Z283,Z3997,Z283,Z283⟩,(R u82 Z1120 82),Z2026,Z2995⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),(R Z2166 u108 108),Z3496⟩,⟨(R u15 Z633 15),(R u125 Z1480 125),Z2359,Z3704⟩,⟨Z926,(R u98 Z1838 98),Z2678,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3915,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),Z1905,(R (R (R u53 Z2724 53) u55 55) u61 61)⟩,⟨⟨(R u15 Z320 15),Z4027,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1181 u95 95) u119 119),Z2058,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u15 Z518 15),Z4138,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1364 u31 31) u59 59),Z2228,Z3572⟩,⟨Z718,(R u34 Z1720 34),Z2446,Z3762⟩⟩,⟨⟨⟨Z186,(R Z3936 u56 56),Z186,Z186⟩,(R u53 Z1027 53),(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z384,Z4048,Z384,Z384⟩,(R Z1230 u96 96),Z2093,Z3327⟩,⟨Z558,(R u32 Z1400 32),Z2294,Z3617⟩,⟨Z821,Z1765,(R (R Z2539 u97 97) u117 117),Z3803⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3959,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1083 18),Z1997,(R u125 Z2955 125)⟩,⟨⟨(R u1 Z420 1),Z4091,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1264,(R u34 Z2125 34),Z3452⟩,⟨(R Z615 u108 108),(R Z1441 u96 96),Z2333,Z3665⟩,⟨(R u82 Z901 82),Z1799,Z2630,Z3860⟩⟩,⟨⟨⟨Z293,Z4005,Z293,Z293⟩,Z1130,Z2039,(R Z3017 u126 126)⟩,⟨⟨Z486,Z4117,Z486,Z486⟩,(R u82 Z1319 82),Z2179,Z3505⟩,⟨Z651,(R u125 Z1492 125),Z2370,Z3719⟩,⟨Z938,Z1854,Z2682,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,(R u53 Z1868 53),Z2694⟩,⟨⟨(R u15 Z302 15),Z4012,(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z1154 u31 31) u55 55),Z2044,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z497,Z4124,Z497,Z497⟩,(R u82 Z1329 82),(R Z2196 u59 59),Z3538⟩,⟨Z664,(R (R Z1548 u96 96) u126 126),(R u63 Z2385 63),Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3922,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),(R u34 Z1918 34),Z2795⟩,⟨⟨Z333,Z4034,Z333,Z333⟩,(R u32 Z1196 32),Z2065,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u15 Z529 15),(R Z4146 u56 56),(R u15 Z529 15),(R u15 Z529 15)⟩,Z1375,Z2233,Z3579⟩,⟨(R u15 Z735 15),(R u98 Z1737 98),Z2476,Z3784⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3943,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1044,Z1959,Z2922⟩,⟨⟨Z397,Z4056,Z397,Z397⟩,Z1236,Z2102,Z3339⟩,⟨(R Z564 u79 79),(R u32 Z1411 32),Z2307,Z3633⟩,⟨Z830,Z1777,(R u98 (R u82 Z2577 82) 98),Z3830⟩⟩,⟨⟨⟨Z244,Z3985,Z244,Z244⟩,(R u82 Z1107 82),(R (R Z2010 u111 111) u119 119),(R u62 Z2966 62)⟩,⟨⟨(R u65 Z434 65),Z4104,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1277,(R u34 Z2137 34),Z3465⟩,⟨(R u15 Z620 15),Z1447,Z2342,Z3686⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),(R (R Z2645 u119 119) u123 123),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,Z1882,Z2699⟩,⟨⟨(R u15 Z308 15),Z4018,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1161,Z2051,Z3112⟩,⟨⟨(R Z506 u66 66),(R Z4129 u56 56),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1337,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3545⟩,⟨(R Z670 u79 79),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R u63 Z2394 63),Z3745⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3928,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u98 Z1932 98),Z2897⟩,⟨⟨(R Z347 u79 79),Z4040,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1212,Z2077,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z536,Z4150,Z536,Z536⟩,(R (R Z1390 u95 95) u123 123),Z2241,Z3594⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2485 u111 111) u128 128),Z3791⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3950,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,(R Z1979 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z401,(R Z4061 u56 56),Z401,Z401⟩,Z1248,(R Z2112 u97 97),Z3397⟩,⟨Z594,Z1423,(R u125 Z2319 125),Z3641⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,Z2594,Z3840⟩⟩,⟨⟨⟨Z277,Z3994,Z277,Z277⟩,(R u82 Z1114 82),Z2016,(R u62 Z2978 62)⟩,⟨⟨(R u65 Z446 65),Z4108,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1286,(R u98 Z2160 98),Z3491⟩,⟨(R u15 Z630 15),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2351,Z3692⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2656,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3911,(R u1 Z99 1),(R u1 Z99 1)⟩,Z967,(R (R Z1901 u97 97) u117 117),(R u53 Z2719 53)⟩,⟨⟨(R u15 Z315 15),Z4024,(R u15 Z315 15),(R u15 Z315 15)⟩,(R Z1178 u119 119),Z2055,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,Z1349,Z2224,Z3559⟩,⟨Z702,(R u34 (R u1 Z1668 1) 34),(R u63 (R u15 Z2401 15) 63),Z3758⟩⟩,⟨⟨⟨Z172,Z3932,Z172,Z172⟩,(R u82 Z1011 82),(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z356,Z4044,Z356,Z356⟩,Z1224,Z2088,Z3321⟩,⟨⟨Z547,(R Z4162 u56 56),Z547,Z547⟩,Z1394,Z2277,Z3614⟩,⟨Z814,Z1754,(R u53 Z2499 53),Z3799⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3955,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1075 u117 117),Z1985,(R u125 Z2945 125)⟩,⟨⟨Z405,Z4081,Z405,Z405⟩,Z1259,Z2117,Z3447⟩,⟨Z612,Z1430,Z2330,Z3654⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1794 u97 97),(R (R Z2620 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨Z287,Z3998,Z287,Z287⟩,(R u82 Z1121 82),Z2029,Z3007⟩,⟨⟨(R u65 Z452 65),Z4114,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1302 18),Z2170,Z3498⟩,⟨(R u15 Z634 15),(R u125 Z1482 125),Z2362,Z3706⟩,⟨Z935,(R u98 Z1841 98),Z2679,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z973 18),(R u34 Z1906 34),(R (R (R u53 Z2726 53) u55 55) u61 61)⟩,⟨⟨Z323,Z4028,Z323,Z323⟩,Z1182,Z2059,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u15 Z519 15),Z4139,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1366 u31 31) u59 59),Z2229,Z3574⟩,⟨Z719,(R u34 Z1726 34),(R Z2456 u64 64),Z3763⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3937,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u53 Z1032 53),(R u98 Z1949 98),(R Z2911 u128 128)⟩,⟨⟨Z387,Z4051,Z387,Z387⟩,(R Z1232 u96 96),Z2094,Z3328⟩,⟨(R Z559 u79 79),(R u32 Z1401 32),(R Z2297 u61 61),Z3618⟩,⟨(R (R Z824 u79 79) u96 96),Z1766,(R u34 (R u18 Z2551 18) 34),Z3805⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3981,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1088 18),(R (R Z2005 u111 111) u119 119),(R u125 Z2956 125)⟩,⟨⟨(R u1 Z421 1),(R Z4095 u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1265,(R u34 Z2128 34),Z3460⟩,⟨(R Z616 u108 108),(R Z1442 u96 96),(R u62 Z2335 62),Z3670⟩,⟨(R u82 Z902 82),(R u34 Z1800 34),Z2636,Z3861⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4006,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1132,Z2040,Z3071⟩,⟨⟨Z488,Z4118,Z488,Z488⟩,(R u82 Z1322 82),Z2185,Z3517⟩,⟨Z652,(R u125 Z1493 125),(R Z2376 u126 126),Z3722⟩,⟨Z940,(R u53 Z1855 53),Z2690,Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
