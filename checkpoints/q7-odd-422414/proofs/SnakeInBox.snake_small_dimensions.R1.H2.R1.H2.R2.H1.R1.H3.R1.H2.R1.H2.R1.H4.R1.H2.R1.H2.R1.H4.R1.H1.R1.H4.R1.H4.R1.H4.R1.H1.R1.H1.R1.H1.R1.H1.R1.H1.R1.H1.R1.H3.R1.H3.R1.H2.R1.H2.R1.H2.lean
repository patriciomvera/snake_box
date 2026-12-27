import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2576581 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136354877866086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 133602945163411) (lf 121510733439179) (lf 3547567)) (node (lf 114908697043081) (lf 172627285393434) (lf 1612345848116068390) (lf 3342709)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 1990771) (lf 123155772080156)) (node (lf 129205167038635) (lf 6107603027) (lf 3187075) (lf 12482797626))) (node (node (lf 11208302727) (lf 1499191) (lf 6510321741) (lf 3277139)) (node (lf 14161240211) (lf 102266662387868) (lf 136905372803273) (lf 3441023)) (node (lf 1008894837687255184) (lf 1679437) (lf 8121131123) (lf 1597475)) (node (lf 1433647) (lf 6241853525) (lf 3359007) (lf 126456722931776))) (node (node (lf 5033517067) (lf 31339772813337) (lf 1585337444088905816) (lf 3375457)) (node (lf 7969822190145161576596) (lf 811075) (lf 7584194667) (lf 126453501706256)) (node (lf 1368103) (lf 5436432399) (lf 66527500640313) (lf 16241279011)) (node (lf 35737416622097) (lf 5973385241) (lf 3326251) (lf 16107724912))) (node (node (lf 1140973575) (lf 94300641436780481642561560) (lf 133606435250403) (lf 3342697)) (node (lf 102814874558611) (lf 6912811079) (lf 1892527) (lf 10201374744)) (node (lf 3825541159) (lf 7583965201) (lf 208915800162412) (lf 133052584837166)) (node (lf 1466419) (lf 136903762026649) (lf 3522871) (lf 131956428636256)))) (node (node (node (node (lf 1597575) (lf 133057014022256) (lf 1597575) (lf 1597575)) (lf 8929043885775664726162) (lf 120960977617050) (lf 3293509)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 1908841) (lf 3424633)) (node (lf 2342926) (lf 6107537483) (lf 1666395641519816754) (lf 128653330300956)) (node (lf 6862972516324592599178) (lf 6107586579) (lf 3326211) (lf 12483076154))) (node (node (lf 7305658333200028598407) (lf 170428060852262) (lf 105180088500219139439820828) (lf 3424599)) (node (lf 46731190542357) (lf 175930450911288) (lf 59930565173291) (lf 83572547584016)) (node (lf 417827) (lf 6241787981) (lf 8121131093) (lf 14631067738)) (node (lf 1360113478899384334) (lf 16443416787) (lf 3490079) (lf 136352327729216))) (node (node (lf 15944059559947) (lf 66524816023607) (lf 123709890961569) (lf 3514795)) (node (lf 1946378251) (lf 11953940565911115726914) (lf 7584194637) (lf 136349106503696)) (node (lf 30239724199943) (lf 183623811153934) (lf 13872528070709319761976) (lf 100067235512366)) (node (lf 62126769446953) (lf 8120901705) (lf 3457327) (lf 123159932829786))) (node (node (lf 3154239499) (lf 106115288719513) (lf 827491) (lf 3309933)) (node (lf 120409073885339) (lf 6912794631) (lf 62129722499121) (lf 131951596797976)) (node (lf 7046897705) (lf 53331750363153) (lf 3129472) (lf 12214362166)) (node (lf 32439284424723) (lf 136903761928345) (lf 3391803) (lf 15436914790)))) (node (node (node (lf 1335443) (lf 7852204085) (lf 1810525) (lf 3342667)) (node (lf 3422773267) (lf 12953542837) (lf 66527500755017) (lf 3375485)) (node (lf 123705863938201) (lf 7181262859) (lf 134706483716275) (lf 11677319203)) (node (lf 3288703019) (lf 133605361361107) (lf 3514795) (lf 131953878499386))) (node (node (lf 109960827576454) (lf 100617327796375) (lf 121510733455517) (lf 3359067)) (node (lf 100615582834835) (lf 12953526433) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 1466531) (lf 14832738507) (lf 136905641320629) (lf 1335397)) (node (lf 792729753094504590) (lf 5973368903) (lf 3227941) (lf 15033983072))) (node (node (lf 112710479126669) (lf 35737953542169) (lf 123709823778976) (lf 3342691)) (node (lf 3959644179) (lf 1745097) (lf 132507057873069) (lf 95667712540696)) (node (lf 88858040197222780681601030) (lf 6510223437) (lf 136905574121688) (lf 13087653934)) (node (lf 97318524526737) (lf 53332287332377) (lf 3162419) (lf 128657491050586))) (node (node (lf 385039) (lf 136902151184565) (lf 1876195) (lf 3441009)) (node (lf 1286173) (lf 5973286983) (lf 13577380161132188794928) (lf 10940022812)) (node (lf 58827831877675) (lf 123709085556881) (lf 1056833) (lf 12214640694)) (node (lf 92487031301390908245950482) (lf 51133398278219) (lf 3522875) (lf 16108003440)))) (node (node (node (lf 2617368583) (lf 1515701) (lf 6241869909) (lf 3457359)) (node (lf 10403111059) (lf 12550774941) (lf 108807751456828358694338600) (lf 3539325)) (node (lf 106113677861009) (lf 120410282221707) (lf 134156727763122) (lf 12482723875)) (node (lf 1450157) (lf 1089987672217763986) (lf 3391755) (lf 119859653066816))) (node (node (lf 2885804043) (lf 101167352037526) (lf 995415378645057692) (lf 3490139)) (node (lf 1261038683667202056) (lf 1597507) (lf 15772442827) (lf 119856431841296)) (node (lf 1482925) (lf 14027432077) (lf 2039929) (lf 15704342563)) (node (lf 62125695688749) (lf 22951903302) (lf 3309863) (lf 15435874371))) (node (node (lf 1171471) (lf 66524816023577) (lf 63229100089443) (lf 3506535)) (node (lf 6107389979) (lf 1876181) (lf 1974503) (lf 10201096216)) (node (lf 819750800901554310) (lf 7583965257) (lf 1121530463204868280) (lf 15369355310)) (node (lf 132504104607917) (lf 66526963769369) (lf 3408183) (lf 15033213024))) (node (node (lf 95667109314694) (lf 1116994424628740248) (lf 1892455) (lf 3539313)) (node (lf 1279072873654419468) (lf 15638012103) (lf 16175145137) (lf 105563585773596)) (node (lf 90067113590792198824411146) (lf 132506252353681) (lf 8657969249) (lf 131953610063926)) (node (lf 133602945179827) (lf 1558296054712647754) (lf 3440961) (lf 16644874360))))) (node (node (node (node (node (lf 1138823) (lf 131957099724906) (lf 1138823) (lf 1138823)) (lf 133603213598867) (lf 121510733439131) (lf 3178821)) (node (lf 6493974569610265067656) (lf 172627285327898) (lf 1612345298024710182) (lf 3252619)) (node (lf 19193348110) (lf 14564270217) (lf 64329148555347) (lf 10469810204)) (node (lf 102816082649227) (lf 7718215763) (lf 3227907) (lf 13087752250))) (node (node (lf 10134610055) (lf 31339772796967) (lf 6510321693) (lf 3342675)) (node (lf 14161436819) (lf 105565197271196) (lf 1080992019110461640) (lf 3473791)) (node (lf 1335331) (lf 5436448843) (lf 66528306159669) (lf 1335363)) (node (lf 26941189349391) (lf 7852499029) (lf 3408159) (lf 128655746220096))) (node (node (lf 80396297311661228071944203) (lf 66524279136309) (lf 1585337444088905808) (lf 3408225)) (node (lf 7969822190145161560200) (lf 1663171) (lf 62129722712109) (lf 128652524994576)) (node (lf 30239724216359) (lf 5436399631) (lf 13872528070710125199448) (lf 16241680498)) (node (lf 62126769446959) (lf 6510288969) (lf 3359023) (lf 16241279043))) (node (node (lf 3154255887) (lf 106115288719541) (lf 8634112179769926238370) (lf 3391851)) (node (lf 120407060603027) (lf 6912811079) (lf 131957100691630) (lf 15369175064)) (node (lf 7046766631) (lf 62128917192781) (lf 208915800162396) (lf 136351119769646)) (node (lf 32439284441139) (lf 136904298930377) (lf 3211577) (lf 133055940280416)))) (node (node (node (node (lf 1204363) (lf 136355548954736) (lf 1204363) (lf 1204363)) (lf 8929061900174174208146) (lf 120960977551514) (lf 3342661)) (node (lf 7674638256168252850312) (lf 12550758555) (lf 66528037642343) (lf 3449251)) (node (lf 19193348110) (lf 7181279307) (lf 1666395641519685682) (lf 131951865233436)) (node (lf 8633859947400709554314) (lf 7718199315) (lf 3350935) (lf 15369453626))) (node (node (lf 13745036271623) (lf 170427993702438) (lf 123709890978005) (lf 3473751)) (node (lf 86321931657363) (lf 175930450911280) (lf 58830516477995) (lf 85771570872336)) (node (lf 811043) (lf 7315529805) (lf 8121131061) (lf 15033172003)) (node (lf 1360112928808026126) (lf 14832836821) (lf 3522847) (lf 14630469699))) (node (node (lf 86321394720907) (lf 31339772715033) (lf 123709823844560) (lf 3539297)) (node (lf 3959660571) (lf 1646787) (lf 7584194605) (lf 85772107743256)) (node (lf 56628540203047) (lf 183623811121166) (lf 136905641238745) (lf 102266258800686)) (node (lf 62126769446929) (lf 5973286937) (lf 3506479) (lf 14630559834))) (node (node (lf 122891) (lf 136902151184567) (lf 860261) (lf 3285391)) (node (lf 120409073868947) (lf 6912794631) (lf 13577380161132188991568) (lf 133051108442136)) (node (lf 1400875) (lf 62127843385361) (lf 1056889) (lf 13087719478)) (node (lf 63225878470707) (lf 1008925627771322520) (lf 3440955) (lf 15704342629)))) (node (node (node (lf 1597587) (lf 12416622771) (lf 53332555817045) (lf 3359055)) (node (lf 5570256915) (lf 12953542829) (lf 66527500754985) (lf 3391869)) (node (lf 106113677893777) (lf 58829979607051) (lf 134706483585203) (lf 11678277678)) (node (lf 7315234859) (lf 120410819158163) (lf 3547567) (lf 133053390143546))) (node (node (lf 109961364447366) (lf 828762948696850582) (lf 121510733389981) (lf 3391835)) (node (lf 100615582834823) (lf 12953460897) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 1859747) (lf 15906480331) (lf 134706483601589) (lf 1876131)) (node (lf 1450033) (lf 188022394601542) (lf 3260709) (lf 1876035))) (node (node (lf 112711552966797) (lf 66524816023605) (lf 123709555343520) (lf 3359079)) (node (lf 6107127827) (lf 1876169) (lf 130307900154029) (lf 100065759117336)) (node (lf 88859811084653856798556166) (lf 7583965261) (lf 136905574121656) (lf 119858445107246)) (node (lf 106114751783057) (lf 66526426865689) (lf 3277107) (lf 131956025983066))) (node (node (lf 96216999387275) (lf 136901614280857) (lf 1908965) (lf 3457393)) (node (lf 1279038238836817932) (lf 7047028807) (lf 13577380161131920359472) (lf 95667980976156)) (node (lf 58827831894059) (lf 132505178579089) (lf 8658034801) (lf 15369420854)) (node (lf 92487031319405306755432466) (lf 51133398278171) (lf 3350935) (lf 16241279077)))) (node (node (node (lf 4764852231) (lf 16443187381) (lf 6241869901) (lf 3490127)) (node (lf 12013723795) (lf 12953493661) (lf 108807751488355205353373736) (lf 3359103)) (node (lf 123705863905425) (lf 129207314768011) (lf 1099011914909499570) (lf 12483584058)) (node (lf 11879686285) (lf 1744981) (lf 3424537) (lf 123158187999296))) (node (node (lf 5033287691) (lf 100617260679318) (lf 1843297) (lf 3244381)) (node (lf 1261056275853246472) (lf 581699) (lf 129207851638955) (lf 123154966773776)) (node (lf 1876141) (lf 15906611405) (lf 66528306077785) (lf 15704809578)) (node (lf 35737416622121) (lf 1777753) (lf 3162411) (lf 15436636262))) (node (node (lf 1140973579) (lf 66524279021593) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 50031738707987) (lf 1026937276964864194) (lf 1974447) (lf 13087473688)) (node (lf 1035927981531652258) (lf 5436416017) (lf 8658002029) (lf 126455514972206)) (node (lf 132503030833297) (lf 66526426767385) (lf 3424567) (lf 15369764960))) (node (node (lf 1187857) (lf 1531963) (lf 56631493189671) (lf 3391859)) (node (lf 10805813403) (lf 14564335817) (lf 132507057856721) (lf 10469531676)) (node (lf 90068884478223274941366282) (lf 1008921229187940496) (lf 8657969217) (lf 133053121708086)) (node (lf 133603213615283) (lf 1558296054712647706) (lf 3473729) (lf 128658296356966))))) (node (node (node (node (node (lf 1204359) (lf 133056611369066) (lf 1204359) (lf 1204359)) (lf 6863008549520194945170) (lf 120960977617098) (lf 3195205)) (node (lf 7674566190327676371080) (lf 1414162721943142426) (lf 15638257831) (lf 3375481)) (node (lf 2342938) (lf 15638012041) (lf 63228563054643) (lf 15369207836)) (node (lf 129205167055019) (lf 63228026200147) (lf 3260675) (lf 119859250413626))) (node (node (lf 11208351879) (lf 1396146674501828646) (lf 6241820701) (lf 3359063)) (node (lf 7748434236364146507923) (lf 1581121) (lf 1117020816129425608) (lf 3506559)) (node (lf 319523) (lf 6241755211) (lf 7852679253) (lf 1597603)) (node (lf 1360113478899417126) (lf 14564368595) (lf 3440927) (lf 131954281152576))) (node (node (lf 13624270987) (lf 35737953558569) (lf 1585337444088873040) (lf 3440993)) (node (lf 1269787) (lf 1728707) (lf 7315742797) (lf 131951059927056)) (node (lf 56628003282983) (lf 5033746447) (lf 13872528070710125199416) (lf 16643981347)) (node (lf 62125695688721) (lf 8120967257) (lf 3408175) (lf 16241942642))) (node (node (lf 139279) (lf 101717107974297) (lf 8929260084949279064226) (lf 3457387)) (node (lf 102814874558603) (lf 843847) (lf 1974385) (lf 126454038577176)) (node (lf 3825606697) (lf 53331750395921) (lf 208915800096860) (lf 102266795671606)) (node (lf 63225610018867) (lf 123709622395033) (lf 3309881) (lf 136354475212896)))) (node (node (node (node (lf 1335435) (lf 136355683172466) (lf 1335435) (lf 1335435)) (lf 1482805) (lf 990912328639266970) (lf 3162443)) (node (lf 7674638256168252833928) (lf 102816351084699) (lf 62129454243913) (lf 3187075)) (node (lf 88521223381137) (lf 7181393995) (lf 1666395090623021106) (lf 133051376877596)) (node (lf 8633913990596238000266) (lf 63228026183699) (lf 3449251) (lf 126456320278586))) (node (node (lf 110510650499207) (lf 101717107957927) (lf 123709890977997) (lf 3490135)) (node (lf 99516339658901) (lf 1441222253865271344) (lf 1630362445917470794) (lf 10939924496)) (node (lf 1368227) (lf 7315628109) (lf 112434528969722038816768052) (lf 15033720928)) (node (lf 11879702695) (lf 16443449557) (lf 3178789) (lf 14631329882))) (node (node (lf 95117487743115) (lf 66524279136297) (lf 1013430876934635680) (lf 3162467)) (node (lf 6107144219) (lf 1745091) (lf 110016382146554406048989228) (lf 10200834072)) (node (lf 56628003266567) (lf 183623408467982) (lf 136905641107641) (lf 105564793733166)) (node (lf 91882494582086001678942224) (lf 8120901657) (lf 3522863) (lf 15369715802))) (node (node (lf 3154239495) (lf 136901614297241) (lf 893029) (lf 3375473)) (node (lf 120409073868939) (lf 1646665) (lf 13577380161132188991536) (lf 136349643374616)) (node (lf 32438747504683) (lf 62128917192721) (lf 1056881) (lf 119858981978166)) (node (lf 63225610002451) (lf 1117012018828214424) (lf 3473723) (lf 15705350250)))) (node (node (node (lf 873787397950750854) (lf 1482931) (lf 53332555817037) (lf 3408207)) (node (lf 5570453523) (lf 12953542813) (lf 66528037642313) (lf 3416479)) (node (lf 123705863938193) (lf 99740291233316286277107722) (lf 134156727894226) (lf 12214255651)) (node (lf 7315267629) (lf 133605361344659) (lf 3383707) (lf 136351925076026))) (node (node (lf 1138699) (lf 101167352135846) (lf 123709890928797) (lf 3440987)) (node (lf 83573018345606) (lf 106115288670369) (lf 15906726115) (lf 105562780467216)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 1103514964915290292) (lf 15435874339)) (node (lf 35737416622125) (lf 22951952466) (lf 3309861) (lf 1597541))) (node (node (lf 918828891648401546) (lf 66524279119897) (lf 1013430876934635680) (lf 3424615)) (node (lf 3959644171) (lf 1745101) (lf 132507057627309) (lf 102264782405656)) (node (lf 100617059360903) (lf 5436448785) (lf 136905573990584) (lf 123156980039726)) (node (lf 132504104607919) (lf 66526963769417) (lf 3309875) (lf 133055537627226))) (node (node (lf 96216999387271) (lf 136902151184537) (lf 1941733) (lf 3482023)) (node (lf 1279072873654468628) (lf 5973352521) (lf 16175177961) (lf 100066027552796)) (node (lf 58827026554891) (lf 132506252353737) (lf 8658034785) (lf 126456051843126)) (node (lf 102816619602099) (lf 51133398212635) (lf 3375425) (lf 16242221170)))) (node (node (node (lf 9666409167489381498887) (lf 1482901) (lf 6241869853) (lf 3539279)) (node (lf 14161207443) (lf 12953428125) (lf 136905372803303) (lf 3383707)) (node (lf 123708011454617) (lf 981896882577490058) (lf 133605831098546) (lf 12885426211)) (node (lf 1417357) (lf 5973385299) (lf 3244315) (lf 12885729344))) (node (node (lf 2885902347) (lf 1515577) (lf 53332555800657) (lf 3342685)) (node (lf 6789122479188201341064) (lf 614467) (lf 1062978719843958954) (lf 9664503824)) (node (lf 1876149) (lf 8707854109071898132620) (lf 66528306077753) (lf 16107044899)) (node (lf 26941189333009) (lf 6510288981) (lf 3244331) (lf 15705071722))) (node (node (lf 1140973575) (lf 94298575369917379513745432) (lf 106994141352965631956762658) (lf 3211625)) (node (lf 50031738707979) (lf 1630279) (lf 1925351) (lf 119856968712216)) (node (lf 1035923583015338118) (lf 7584096337) (lf 8657936477) (lf 128654538260526)) (node (lf 132504104607889) (lf 136904298930389) (lf 3473719) (lf 126458870415456))) (node (node (lf 44533509398543) (lf 32439015923739) (lf 1612345848116297798) (lf 3424627)) (node (lf 14832378013) (lf 15638077641) (lf 132506789224625) (lf 13087506460)) (node (lf 90068884532266470469812234) (lf 1080978823225868432) (lf 8657838145) (lf 136351656640566)) (node (lf 102816619585683) (lf 1558296054712582170) (lf 3506497) (lf 131956831289446))))) (node (node (node (node (node (lf 1335431) (lf 136355146301546) (lf 1335431) (lf 1335431)) (lf 8929061901273753084066) (lf 990912328639266970) (lf 3227973)) (node (lf 7674638247921714299016) (lf 12550824107) (lf 1044962122311188646) (lf 3408249)) (node (lf 19193348110) (lf 1663051) (lf 1666395641519816786) (lf 126454307012636)) (node (lf 129205167022219) (lf 7718264915) (lf 3293443) (lf 123157785346106))) (node (node (lf 11208417415) (lf 170428060852274) (lf 6241755165) (lf 3408215)) (node (lf 15944596496403) (lf 1441222253865271344) (lf 1925227) (lf 3539327)) (node (lf 352291) (lf 7315497035) (lf 7852679221) (lf 14630469667)) (node (lf 1360113478899417102) (lf 14832804051) (lf 3473695) (lf 133053792796736))) (node (node (lf 13624369291) (lf 35737953558553) (lf 123709890961617) (lf 3490145)) (node (lf 1946378259) (lf 1859779) (lf 7315742765) (lf 133050571571216)) (node (lf 56628540153895) (lf 183623811153990) (lf 13872528070710125068344) (lf 16644333688)) (node (lf 62126769446957) (lf 6510288921) (lf 3440943) (lf 16644595832))) (node (node (lf 3154255887) (lf 136901614297269) (lf 1876069) (lf 3244397)) (node (lf 120407060603019) (lf 581639) (lf 62129722695729) (lf 128653061865496)) (node (lf 7046832169) (lf 62128917192777) (lf 208914994790492) (lf 105565330604086)) (node (lf 63225878454323) (lf 136904298930329) (lf 3359035) (lf 15435874405)))) (node (node (node (lf 1597579) (lf 3825639475) (lf 120410617757850) (lf 3244363)) (node (lf 1204243) (lf 102816283967642) (lf 62129454243881) (lf 3219847)) (node (lf 106113677893785) (lf 6107521035) (lf 134706483716307) (lf 136349911810076)) (node (lf 1417261) (lf 102158438020455122562727954) (lf 3482023) (lf 128655343566906))) (node (node (lf 110511187435657) (lf 101717107957911) (lf 123709890977949) (lf 3539287)) (node (lf 117108525703317) (lf 12953526449) (lf 1630362445917470762) (lf 95667175669776)) (node (lf 1400995) (lf 14027432139) (lf 136905641320661) (lf 1876003)) (node (lf 11745452199) (lf 16443482325) (lf 3195173) (lf 15033172035))) (node (node (lf 95118293082253) (lf 66524279136281) (lf 123709823844512) (lf 3309923)) (node (lf 50031738724379) (lf 1679561) (lf 132507057873101) (lf 10939990040)) (node (lf 56628540137479) (lf 1712209) (lf 136904835801273) (lf 11677491246)) (node (lf 106114751783085) (lf 66526963769429) (lf 3211569) (lf 126458467762266))) (node (node (lf 122887) (lf 106115288703129) (lf 958565) (lf 3408241)) (node (lf 837755303000948874) (lf 5436416071) (lf 13577312604388730732592) (lf 10469269532)) (node (lf 58827026571307) (lf 132506252353741) (lf 1056865) (lf 123157516910646)) (node (lf 92484965266054652776169490) (lf 1794139) (lf 3506491) (lf 16107044965)))) (node (node (node (lf 1105927) (lf 16443154611) (lf 6510321755) (lf 3440975)) (node (lf 12013707411) (lf 12550840477) (lf 66528037642281) (lf 3441021)) (node (lf 123708011454621) (lf 129207314784459) (lf 134156727894194) (lf 12215148598)) (node (lf 1417387) (lf 981901281160872082) (lf 3522823) (lf 13087801408))) (node (node (lf 1812062219) (lf 101167352135830) (lf 123709890863261) (lf 3473755)) (node (lf 1253401) (lf 106115221553312) (lf 15906726091) (lf 13087408144)) (node (lf 1417379) (lf 15906513101) (lf 1117027413064843444) (lf 15436374118)) (node (lf 26941189365777) (lf 22951952454) (lf 3326245) (lf 1876163))) (node (node (lf 918828892453707914) (lf 66524816023593) (lf 1859683) (lf 3457383)) (node (lf 6107127819) (lf 1876173) (lf 1974507) (lf 105563317338136)) (node (lf 127005875364007) (lf 6510223433) (lf 136904768684216) (lf 11677769774)) (node (lf 106114751766673) (lf 53332287234073) (lf 3326259) (lf 136354072559706))) (node (node (lf 79174434898054) (lf 864792845495992472) (lf 2007269) (lf 3506545)) (node (lf 1279072873654468620) (lf 7047159881) (lf 16175145169) (lf 102265050841116)) (node (lf 58827831861259) (lf 123709085524113) (lf 8658034753) (lf 128655075131446)) (node (lf 100617462112403) (lf 50033349713947) (lf 3408193) (lf 16643981413)))) (node (node (node (lf 9597689991) (lf 2007221) (lf 6510321749) (lf 3162451)) (node (lf 12013756563) (lf 105565599989932) (lf 136904835915977) (lf 3408255)) (node (lf 123708011454609) (lf 1053954476615417994) (lf 2007157) (lf 12886237248)) (node (lf 1941677) (lf 6241820755) (lf 3391773) (lf 15369502784))) (node (node (lf 5033385995) (lf 35737953558581) (lf 12987084341976316444752) (lf 3318163)) (node (lf 7969714099905612644488) (lf 680003) (lf 1941613) (lf 15369109520)) (node (lf 125356406571170) (lf 5436432455) (lf 66528305946681) (lf 16107462768)) (node (lf 62125695688745) (lf 8120901717) (lf 3309867) (lf 16107044931))) (node (node (lf 25839664226311) (lf 94300641405253634983526424) (lf 106994141370980030466244642) (lf 3309929)) (node (lf 85232590957988797898440714) (lf 598087) (lf 1925295) (lf 123155503644696)) (node (lf 1035927981061849222) (lf 6510223377) (lf 1711438234930479196) (lf 131953073193006)) (node (lf 1080961229026328720) (lf 123709622493337) (lf 3506487) (lf 128657893703776))) (node (node (lf 44531361882121) (lf 172627285393450) (lf 1612345848116297766) (lf 3506547)) (node (lf 121506572181645) (lf 14027399305) (lf 1085497268139327664) (lf 119857237147676)) (node (lf 102816082665643) (lf 1728595) (lf 3162371) (lf 105565599039546)) (node (lf 133603213631667) (lf 1558295504352788506) (lf 3522881) (lf 133056342933606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203e0e281cb0e99 0x203c35781c30d69 0x20461ae8346901f 0x204e15d82c108f9) (w 0x2056092812b08fd 0x13ca40bc2fb05b5 0x1a742d04819901e 0x171a40dc5f50b43)) (q (w 0x1f9240ec6550d16 0x1b9240fc7dd0916 0x208e245882187b2 0x1ba2412c69d0be9) (w 0x209e40587e107b2 0x1e54414c0d90209 0x164c2ff482b8fae 0x195434585a48bff))) (q (q (w 0x200441087dc905b 0xab42c885fc9043 0x1a2c34445fd8b52 0x19c22fcc5f9105f) (w 0x3643c346718d16 0x1a2434586449063 0x1a2624585428c8b 0x20ce3e780d90f19)) (q (w 0x16562ca869b0ad1 0x1a6a41ac69d0d09 0x15a432088378d3a 0x179a41dc4451073) (w 0xdb436045e78d3a 0x163c32b483d8ffa 0x1a12420c483107f 0x210e2b48837906e)))) (q (q (q (w 0x8da2e1c8250b85 0xcbc40b4845847a 0x212634e866c908f 0x212e2b484f30d36) (w 0x692426c5930b55 0x1a942b4484f8296 0x214e2d4859110a3 0x21562b485930d4d)) (q (w 0x215e2e486750b4d 0x206242cc0d9020d 0x5cc0d348198916 0x4c4101801490b7) (w 0x16b434685d090bb 0x14da0f8c13503e2 0x14ac2b045d18436 0x2124329485f8ad6))) (q (q (w 0x21262fa82a88ca7 0x1e6a430c2130409 0x211a431c10f0222 0x10242278451074a) (w 0x1a0c30348658816 0x18ee21482c90c76 0x206e155881b0211 0x219e34986950c85)) (q (w 0x1862434c6490c8d 0xd2c351886b8cea 0xf9c2ac486d8ad2 0x11cc23b87f904ea) (w 0x21be1ba84528ab3 0x172c30dc6490c35 0x16362c685da90e3 0xaac34986950bed))))) (q (q (q (q (w 0x17de2c885ee8bb7 0x168c439c6950bd1 0x17de2fb863890eb 0x1ca63d687290029) (w 0x1c7e3cb871f0029 0x1cb639687b10029 0x1c6e3c1871b0029 0x21de15b81990541)) (q (w 0x16dc164858b0c15 0x21ee350856890f3 0x172242ac8550bc1 0x4c077487d8b1e) (w 0x1ccc00a487f801e 0xb0c16284048e67 0x17e62fc85469103 0x177a441c1e10501))) (q (q (w 0x16a411488858b22 0x22263458628910f 0x22361db888b8b4a 0x1a14447c69d0c49) (w 0x16342d24891876e 0x22562c9862e9127 0x1c5e3b587170029 0x15a42e486750d45)) (q (w 0x173244cc1a9112f 0x18bc0d485cd8b26 0x227644486169137 0x1df244fc1570475) (w 0x1902450c76f078a 0x1a5434948a3911e 0x16462c885a8914b 0x1f92453c8250c49)))) (q (q (q (w 0x22a63b7879b0492 0x4d42f1868f0b5d 0x22b60e7813e9157 0xb22457c88d0205) (w 0x162c2db48b18c06 0x18941db458b826a 0x22ce04e84088b6f 0x145a45ac531027d)) (q (w 0x22e623888b788ee 0x176245dc889076d 0x22f6115828110e6 0x1ea245fc6950c65) (w 0x169a460c5710ad6 0x23161a588c390d6 0x231e2b7856b0fc9 0x22562f08895076d))) (q (q (w 0x2326240883f0c55 0x6642aa821f027d 0x4b409882349197 0xf9c2ac88cb119b) (w 0x9a408e82b70a72 0x232e46281088ab3 0x17242c785a70211 0x6b410a82348b93)) (q (w 0x422456c8cd115a 0x209434d48cd911a 0x1202412c5690556 0x17f408448cf8916) (w 0x1fdc455825e8bfb 0x1c4c3a8801484bf 0x234622c87de9157 0x1f22469c4330201)))))) (q (q (q (q (q (w 0x145246ac701019a 0x6a246bc47108ee 0x4b40ae48d98b92 0x1e34065870682bb) (w 0x237632486a491b7 0x214c08445a98b52 0x11cc23b855291bf 0x238e2c7867291c3)) (q (w 0x1f22472c3c50ec5 0xa0a473c701083a 0x4e413c48e982e6 0x19f6345867c91d7) (w 0x52c3e748ed8bd6 0x86415048ef8eda 0x1a1e452868691e3 0x16b4479c68d0afd))) (q (q (w 0x5d447ac1350002 0x1a5433d416f82de 0x23e60b981aa91ef 0x1e8a47dc3030061) (w 0xaaa47ec8070492 0x22e1c1a70b86 0x19ba2bfc5810afe 0x147c2b04581914a)) (q (w 0x23fe290850a8cdf 0x17a4480c6950b89 0x91c12486ec9207 0x56e096815a920b) (w 0x241e3ca81730ec5 0x120a2c9c5930be1 0x11c423245f18296 0x179c34844658266)))) (q (q (q (w 0x2426211855e8bcf 0x17ea485c48b0a91 0x19ea2c7c6730b1e 0x3ac20445fb9202) (w 0x199633a86648cf7 0x12c2480c1eb0501 0x1a54331490d82e6 0x243e2c9827e8cc7)) (q (w 0x103a488c14b0449 0x187a489c2c3058a 0x11f230fc6030d1a 0x1a3430649158912) (w 0x1d7c0e086c48c1b 0x24660d081c3122f 0x159248bc80f122d 0x223c336491b8982))) (q (q (w 0x247e12787a8923b 0xb6a490c68b0ca9 0xeac16d4923885a 0x20d641a8612924b) (w 0x1dfa493c3e305b5 0x86c29a492982e6 0x248a495c5510aae 0xf342a3492d8856)) (q (w 0x1e8422c87a2925f 0x24ce28f85509263 0x12c249ac4a30aa1 0x1b3c00a49378cca) (w 0x86415b46cf8db6 0x447986028db7 0x85410248f38592 0x138426f84629273))))) (q (q (q (q (w 0x78c0f488f49277 0x24fe10f8536927b 0x24aa4a0c37505b5 0x8ea4a1c55108ee) (w 0xcd4227494583fe 0x12242a9494788a6 0x1144423844e9293 0x25360ff828e9297)) (q (w 0xada43cc8790269 0xbec227494f8332 0x11c4231495188a2 0x254e1b6844488c7) (w 0x145233bc6490ced 0xcc42044955875e 0xa240774331881e 0x7fc28e4957813e))) (q (q (w 0x256e34a85a292b3 0xa044aec875020d 0x47c1b8845092bf 0x15a441b854692c3) (w 0x11024b1c521106f 0x22fc34f49659072 0x23ca4b3c56907f2 0xa0a4b4c309061e)) (q (w 0x32c43ac10510ea 0x1014023831e92d7 0x224c08440478812 0x15c41544893844e) (w 0x15dc2fc82a892db 0x113c08a837c8bf3 0x25be16a82d10896 0x12b225dc4bb051d)))) (q (q (q (w 0x228c22249718982 0x256e4ad86329147 0x25ce1c4838111e5 0x120c23e848f02a1) (w 0x25d6351856882a3 0x195e32b89778cea 0xb6a4bcc9730771 0x249a4bdc3e507be)) (q (w 0xdbc4a0492787ba 0xc3406683fc9283 0x25fe065810492fb 0x234044801f0065) (w 0x260620b83fc803f 0x16a62b485a9020d 0x192433f498380e2 0x191a4c2c6390a0e))) (q (q (w 0x7fc28b46478cee 0x12341b384ea8cef 0x26261ae8442930f 0x145428e82170a6d) (w 0x215642a82269317 0x221611388850c59 0x4124c6c9770c31 0x230c084498f90a6)) (q (w 0x264e03288de9323 0x134409f49958d5e 0x155449a821309a3 0x266611e8226932f) (w 0x266e1da888b0211 0x4124cec35d09d5 0x61c4a6488d911a 0x267e1ab8444830f))))))) (q (q (q (q (q (q (w 0x4124d0c41712c9 0x36435386010b56 0x15bc3aa49a38ad2 0x269e34f8568934b) (w 0x26ae34989a98d2a 0x26be2b589ad8ac2 0x23762b488dd0c59 0x26ce17289b1876e)) (q (w 0x26de3ad89b58776 0x25924dcc6430881 0x239445d49bb8846 0x22ee17285690d42) (w 0x1a7a2dbc69d0b6d 0x157a4dec6930d2a 0x182c16449bf9356 0x1a4c34a89b88c17))) (q (q (w 0x147c20b855f0d27 0x270620b84409373 0x1a1434484d10ebd 0x14cc2b4869b0d3a) (w 0x1d8c3ac87130a3e 0x11f2299c5150a5e 0x270e24586578cae 0x134449a49c58ebe)) (q (w 0x15524e3c1fb09a3 0x13ec2a849c990c2 0x272e25a851489f7 0x265e3aa83dd132d) (w 0x11f24e6c52f1395 0x18b2329c4eb0ca6 0x26f42b249cf8c92 0x26e44e549bd8ad2)))) (q (q (q (w 0x1d6a4dcc8e5097e 0x46c1be49d19366 0x135c225844f13a7 0x275e16a83af13ab) (w 0x272a4ecc11b08a5 0xeec1e686d113ae 0x26e43aa876313a2 0x1a9a4dcc753139a)) (q (w 0xa162b482850b26 0x1d2c14085e70ac9 0x78404f801501da 0x14643898751018a) (w 0x103c2028411075e 0x12de25b84bf1372 0x21522f0c6010bc1 0x144429945e7849e))) (q (q (w 0x12d428e45338eb6 0x2722299c9cb0a66 0x14bc3ac8713138e 0x26e413685549373) (w 0xf1c29786d10a32 0xeec25b800511ca 0xf344eb86d0896f 0x272c1dd852f0ec6)) (q (w 0x12de29984b70eaa 0x14ce2758647087d 0x412323c23d056d 0x26e6314868b0b4a) (w 0x1d5225bc4dd096d 0x1d7c49a8579124e 0x265a4e3c7510eb2 0x145428c84610ade))))) (q (q (q (q (w 0x12dc2b587630a5e 0x4fa25bc7590e26 0x14cc24485530426 0x1d6438989350776) (w 0x25dc33945338ebe 0x1a224cbc4eb12ef 0x9c0ae49c99086 0xee24e5c235046e)) (q (w 0x18a42af810507e6 0x180434586910b56 0x1a6c35386a10d3a 0x14544e6c51f0ad2) (w 0x24d41dd89b093a3 0x270c3b149d78eb2 0x274422b851113ae 0x14463ad875f0ada))) (q (q (w 0xb9428889cd0a31 0x1d6c3af856d097e 0x1d4425b82db099e 0x10143a945118eb2) (w 0xb6c19d83330a22 0x14463ac8751096e 0x145428e8217027d 0xb6c269851108c2)) (q (w 0x1d443ac8713096e 0x15e42898532896f 0x1c4c45a45118ebe 0x144428b45338eb2) (w 0x12fc1ae8533096a 0x134c20b875f096e 0x14461d48934896b 0x1d6425a82db074a)))) (q (q (q (w 0x265a25ac4b70ea2 0x122c25f857906ba 0x1d7c3aa84b50ec6 0x24741d944b58eb6) (w 0x15e41ae82e509d6 0x1b441e389a08a67 0x1c4c2aa84d104e6 0x2702268c56f0eb2)) (q (w 0xecc312869d0c82 0xea426888e505ca 0x133c16d856f074a 0xdfc3a88759096a) (w 0x12d63aa875b096e 0x1d8c472848b0a65 0x14ce17283b289a3 0x18961ae88a30765))) (q (q (w 0x18941dd88b51269 0xdfc3ac871305ca 0x134c3af875b096e 0xe4416d84cf0ade) (w 0x12d43a987590ea2 0x1d7c2688755096e 0x1d4c1c882db099e 0x1d443ac8755096a)) (q (w 0x1d6c25b837f097e 0x1a942b68568896b 0xecc316864909a3 0xcec19b844b0776) (w 0x249c288462586fe 0xb94312451185b6 0x12dc25a875f0a22 0x18963ad87590ea2)))))) (q (q (q (q (q (w 0xea41d384fb0895 0x189426782db124e 0x12d425b87510eb2 0x13ee4218548899f) (w 0x18a41b0867109dd 0x46c1d986af101e 0xeec1f682e5023a 0xdfc25f84510896)) (q (w 0xb543b1848b096e 0x1b4219bc3370676 0x1a3430144ef8236 0x12d2301c2c90c9a) (w 0x1d6c267875f066e 0x3344dc83b2866f 0x1b4437982e5079a 0x1d4416d89d512de))) (q (q (w 0xe9c22546258eb2 0x1d643a882db074a 0x12d625b84b5066e 0xc2422f83c90c05) (w 0xb941a386530766 0x19d434e862b0c26 0xd3c27586730cda 0xe6c1c88753096a)) (q (w 0x1d7c245833705b6 0x1d643ab87110e9e 0x12fc25385010ea2 0x1d8c2b584b706fe) (w 0xcde26b875b099e 0x1aba25ac48b08f9 0x22241da44b78236 0x180e46e83b2899f)))) (q (q (q (w 0x1a8434586290771 0x27411b46138ad2 0x14c40fc85168c5b 0x181e30382c88ca7) (w 0x17a614189a90bd1 0x154219bc4dd066d 0x9ac11c46718752 0x1a9641c843e8ce7)) (q (w 0x1a6c34e86410885 0x20e620b87138ad2 0x117c241814f12f1 0xb24304863f0c9e) (w 0x20441e183bd061e 0x18a432a8619087e 0x1a7434586750c82 0xb9434d86a10d46))) (q (q (w 0x1c443a7856906ba 0xb6c19084a70eae 0x1d6c3af87590ea2 0x1c4a421c4170e92) (w 0xc5c202841106ba 0x1d4416d88430ea6 0x158a421c75f0eb2 0xeec49a88a38a3e)) (q (w 0x1d6c17287591362 0x22d634d869d0d22 0x107419e80510de5 0xd8435788b50822) (w 0x41246ec75f069e 0xb941a383b907ee 0x18a435386010b56 0x19d430c86a10d16))))) (q (q (q (q (w 0xfde3ad85690d46 0x10744a581150de5 0x22d446e86af0822 0xb6c2b483f706c2) (w 0xfde3af87590ea2 0x15b428088430eaa 0x10122d5c3370ebe 0x1d4c46ec317085a)) (q (w 0x210c3aa85ab123b 0x1d643a882db0a02 0x120a2d5c75f0ada 0x16e422f81510032) (w 0xb24304863f0c9e 0x10fc1a583c3077a 0x19d432086550c32 0x1a84351869d0d16))) (q (q (w 0x1d5c388874f0d36 0x19020a8c35d05ca 0xb942dbc43f0b6e 0x128c2ab484386ba) (w 0x5460a885689297 0x15b419084a70a02 0x105c110875b0ebe 0x1014208815092f3)) (q (w 0x14044bc8753062e 0x1d4416d8321094e 0x1d6c3af856d0eb2 0x15a20a8c5ab0442) (w 0x16ae3af856d116a 0x114445ac1150d5d 0x1aba4bcc34f06c2 0x112c1b889a180ca)))) (q (q (q (w 0xd1c1f883b30776 0x107437989790696 0x18a430c85ab0822 0x1a84351868b0cea) (w 0xb943af856d0ad2 0x5443aa82db0eb6 0x1d5448e87590ea2 0x1d643a882db02a2)) (q (w 0xd8445a845482a3 0x182416443f1869e 0x18a612c86d08b57 0x11f428f84570a29) (w 0x1a2c34286550d12 0x15cc34d86a10d3a 0x19562b985690916 0x150a350c2590551))) (q (q (w 0x117c32b46458c8a 0xb24304863f0c9e 0xb9432a83c9077e 0x14043ab87110e9e) (w 0x122c2b98321094e 0x5443ad875f0ec6 0x5463ac875105b6 0x11f424181630935)) (q (w 0x18262b7896482c7 0x135c0a84655882e 0x19d42d3810682a3 0x1941a586198c32) (w 0xe3c30f82c88caf 0x19d620b88428c3f 0x1d7c4e389350776 0xb543ad875909ae)))))))) (q (q (q (q (q (q (q (w 0x192431c46a38a5e 0x192635187548c73 0x192449384d71269 0x14bc16a87510eb2) (w 0xeac202464982a2 0x12e626b84b9126a 0x1d4a351c0ed081d 0x14543ac86490972)) (q (w 0x1d7a25cc1510a5e 0x135c3af46499392 0x12e447286751087 0x19243ad46758eb6) (w 0x204441a86888c93 0xc1c47282e51086 0x1d8c33a8753080a 0xebc28f875b0972))) (q (q (w 0x22442a1467582a2 0x1b44172848b079a 0x20d626b89d50ebe 0x1a7408e866d1031) (w 0x15a41e6869b0da2 0x1a6e3af875b0c92 0x1d341e682590bf1 0xdf408d811f0da2)) (q (w 0x17e6227844b05aa 0xb5433a88350ea9 0x147c3ad84b90ec6 0x5460a883af075a) (w 0x19d63ad82e51389 0x135c28a84570ec6 0x11320a8c1510972 0x11361a78361096e)))) (q (q (q (w 0x54225bc06510d9 0x54625c87630ad6 0x12e622883ab08a5 0x204240cc2e5068d) (w 0x13740a8481185ca 0x15b422b867482a3 0xfea41ac4d70ebe 0x1a7c34a8633019a)) (q (w 0xb9430146338ad2 0x1d8c49a869f8776 0x1d64287856d106a 0x1d7c3ad815106fe) (w 0x18943b1450f89ae 0xb541d283a70a22 0x5441bf87510eb2 0x24fa312c75b09ae))) (q (q (w 0x189426b833707ee 0x28c28785170eb2 0x5443a88625072e 0x1a442b143378ea6) (w 0xfde1fd86310d3a 0x12da287c065020d 0x1abc1a7875b05ca 0x12de216844b06e2)) (q (w 0xb9425b83bb0c05 0x1d6419b839105b6 0x1d6c0a8837f0ea2 0x54626b875f0ada) (w 0x119219bc26b0aa9 0x4cc2314465858e 0x82e098820a88c7 0xe5a0acc12d02b1))))) (q (q (q (q (w 0x11dc29a4397858a 0x8260988208896f 0x6320c4c12f0311 0x4bc0c5418d825e) (w 0xc76161831c8317 0x57a1ccc2c50731 0x4c4103415f825a 0x8160988204840f)) (q (w 0x14da29ac4770ba1 0xb0c18f453788ee 0x17461618846863f 0x1292301c4730945) (w 0x4c443044a588e6 0x18c615289168c4b 0x5ea34ec1331275 0x15cc344417b824e))) (q (q (w 0xc5615e83148d13 0x12620bec12702f9 0x11ac24d449988d6 0x14b6237852c8937) (w 0x7ba0f9c12903e5 0x11b426641ef8252 0xe3e15f838e899b 0x54a0bcc12702f1)) (q (w 0x4ac22e4153824a 0x116e095845a88bb 0x24e222fc12b08bd 0x15e44a948358262) (w 0x7c609481f0908f 0x25ba12fc74504bd 0x49c0b74861886a 0x224615e896882df)))) (q (q (q (w 0x209245ac2bf12e5 0x161c00049178ae2 0x16262c480008b0f 0x22c1c5830001) (w 0x165c00e40018b0a 0x10e2cc8042803b 0x4d22c2c5ad0269 0x16c409a45978b5e)) (q (w 0x16b62d981348b33 0xb2209ac5b50269 0x1a9c2b442c98c0a 0x167e34a859e8ad3) (w 0x166a021c6950085 0x180400e459b8d16 0x16be346864c803b 0x165a2d8c68d0b75))) (q (q (w 0x1a3c16445978d1e 0x160e34185828593 0x181a2ccc6830b31 0x19ac00045b38d06) (w 0x16b633585ac8003 0x16aa2c3c63f0b0d 0x17cc2e045ab8c7e 0x16ee2f985d68b6b)) (q (w 0x522c4c5f30b11 0x4cc00a412d825a 0x48e09180148267 0x52097c12f0029) (w 0x4dc00a41318262 0x17063918014826f 0x522ebc7310029 0x1d0c00a45f38e6e)))))) (q (q (q (q (q (w 0x181639f80148c03 0x52303c6f10029 0x1cec00a463f8e8e 0x5635680148c9b) (w 0x4fa003c007027d 0x4409f400d801a 0x4fe392813e8023 0x116a22ec2c108b9)) (q (w 0xb0422f445b8582 0x1176234845c88bf 0x117a22dc46908b5 0x1edc399445f88d2) (w 0x1a0e16384628cd7 0x4ca345c4710d39 0x1c840914133858e 0xae615c85c08247))) (q (q (w 0x4fa2e0c7b50bad 0x1eec2f9413f8f6e 0x17ce3e286008baf 0x181a300c7c10c09) (w 0x1f1c31f46058dfa 0x18fe3de864c8c0f 0xa9a00ac6b70029 0xabc45642a78ae2)) (q (w 0x1a362b788388c9b 0x1a3e1e483bf0b55 0x54234ac0a3072d 0xc3440c415189ba) (w 0x1a9e4ba886b0d3b 0x1d6c1a7875d0ea6 0xebc22587630ad6 0x118c28a83ad0a5e)))) (q (q (q (w 0x1d72356c1510ea2 0x1ade3ad81510d4e 0x1444378c4f70aa1 0xd3c35b856b0ec6) (w 0xe9c1d283a90896 0x1d443ac82db0d5a 0x22fc30a46ad8ea6 0x1c8e1a7869c8d6f)) (q (w 0x5443a884630a29 0xe4421580468e4b 0x1d443ac82db0d5a 0x1c09846ad82a2) (w 0xc341ff4731801a 0x1a5428b473381b2 0x5443a884630d2b 0x1c9639286ad05aa))) (q (q (w 0x1cca39bc25912d9 0x259a39dc8510c72 0x1d644c5473f861a 0x1ab43a8846305aa) (w 0xdbc271474382a2 0x124424988788e8f 0x20e64d585629033 0x1c9428f88ad8822)) (q (w 0x112c1a786a6923b 0x1d743a9875b123a 0x131c256491d82a2 0x16ac45a81350626) (w 0x9040a7847b05c6 0x8ac1db838102c2 0x7fc3a483b510aa 0x1d2c33189cf0bc2))))) (q (q (q (q (w 0x268c4d388510ad2 0x24741dd83e70da2 0x1d3c3ab851d03c2 0x1d6c3a884630e22) (w 0x1d743a986ad0642 0x158a171c74302a2 0x65c0c5447b8822 0x62e00580a1051e)) (q (w 0x112a3a1c5950be9 0x17fc15547478e8e 0x24764bb84f08e93 0xe5a2c7c58f09e1) (w 0xb8c28982d50316 0x1c9635681510e4a 0x1c943a5837f0e75 0xb8c0a8875d0ea6))) (q (q (w 0x25f44ad810485c7 0x10dc3798411019a 0xeec03288cc8e4b 0x1c944b0844b0d5e) (w 0x5443ad875d05ca 0x1d7c3a686ad06de 0x41a392c56d0ae2 0x161c2ea473b92b6)) (q (w 0x1d4c39282e28bab 0xa2407d80ee85c7 0x412077c51d013e 0x3bc22840fb8b22) (w 0xcc42028319065e 0x3be216875108c6 0xdfc34f842d0e8d 0xb8c0a8875b01de)))) (q (q (q (w 0x4741f640ef8d5a 0x1d7c1b784510896 0x1d8c2bb85730e9a 0x1ab4171842d05aa) (w 0x15b43af469f81de 0x764003472586de 0x15c43af874d09fe 0xc6419981310ada)) (q (w 0x101404f85310a96 0x1d4419885150a3a 0x19408447478eb2 0x1d344b086af1273) (w 0x14cc317884d0ae2 0x112c1dd874706fe 0x1d6c077869f0e4a 0x10b40a8875108c6))) (q (q (w 0x1d72077c6ad05c6 0x22741a642e38e46 0x1ab606681048d3f 0x1472391c3a712a9) (w 0x1b42392c5170752 0x18641a647378e6e 0x1d1e26c875e8c33 0xc344ba866512e2)) (q (w 0x1d7444ec75308ae 0x5e249dc42b0e46 0x13642fc493f81b6 0xeb4297876301de) (w 0x11c44e45f98a3e 0x1d6416d893b0eba 0x22760a880ef0ea2 0x1d7c4b8866512e9))))))) (q (q (q (q (q (q (w 0x24ec2fc49538eba 0xb6c077889d0a2a 0x17e60a887510eb2 0x22c42df893f0afd) (w 0xb7c0c9832d0b56 0xfe41ff803905ce 0xd241a384ad0966 0x214443586650c72)) (q (w 0x1c443a7875712ea 0x34c2c34039861a 0x193c1738037113b 0x11741a4834707fe) (w 0x214401c886b0c72 0xc34388874f12ea 0xe6c23c875d0a02 0x1d4c49d844b069e))) (q (q (w 0x17e41bf8391074a 0x3bc3a8875905b6 0x203c155403982a2 0xb9c16f88f28bf3) (w 0xde44d083489277 0x10744be493f869e 0x259e06c828092ab 0x26521f8c3f10de5)) (q (w 0x16243284969822a 0x454228496f88ba 0xaaa4b9c43706e2 0x16042b0458f8b1e) (w 0x25e63a182ac8b03 0x1ac03783591169 0x41444e864e9353 0x164422e806b00de)))) (q (q (q (w 0x1d3c428895311be 0x14043ae830d0e22 0x22760a880ef08f2 0x188a4aec95d0505) (w 0x1c45546238b12 0x4224dcc00d0022 0x87c29b49c3909a 0x3bc26c889c938b)) (q (w 0x271e1278836913b 0x273608b86ad0de5 0x1d7c4e8c4c11379 0xf3426749d58eba) (w 0x130448e44cf8b4a 0x275e1dd83b4923b 0x26524edc0c5131d 0x163a4eec42d12c2))) (q (q (w 0xdbc3af86310982 0x163e3ae834f06e2 0xed4062837f0811 0x21442c889cf020a) (w 0x10b422583bb13bf 0x1d4c4ee874d0b1e 0xe601c8151113a 0xe4077856d0e8d)) (q (w 0x54629088ac8073 0x163e283867d0c2d 0xfec1fe838d1121 0x1d6c26b82e28e8f) (w 0x22462ff82a885c7 0x263a319c3870c65 0x1044319489d819a 0x10ac3a984350de6))))) (q (q (q (q (w 0x1d843a8875905b6 0x18e432c46338072 0xc34172847d07f2 0x1d0e3a1896c8cb3) (w 0x27763ac82711371 0xfda323c1b30c8d 0x148441c43f7819e 0xed445382ac93c3)) (q (w 0x1d3436883cd04b2 0x45408b8111101e 0x229e4458102855b 0x21224f1c89d0de5) (w 0x1d34368859504b2 0x10742ed856293cb 0x17fc39b45db8a42 0x158c40786990236))) (q (q (w 0x14843a6841d0bb6 0x1a66319844e8bb7 0x1b441c384cf1399 0x9644b144cf823a) (w 0x279e4e783b48e6f 0xe1c1dd89e990a2 0x27b601c876113d7 0x266a4f7c5ab0cbd)) (q (w 0x23dc283499b879a 0x27b64f6869893e3 0x1b444f9c11113c5 0x224431749f5879a) (w 0x1b4412c8891876a 0x133c3a689f513e6 0x19a24fac38713e7 0x1d6a334c4cd0b56)))) (q (q (q (w 0x27d43b049f789b2 0x199431549f98072 0xb9422c83b3095a 0x27b24fdc387061a) (w 0x22ba4f6c76313f2 0x1b42457c2e500ca 0x22424e9c3cd13a6 0x263c062840906fe)) (q (w 0x46c3a686d104b2 0x112c4e9837d023e 0x1d4c3b18633089e 0x214c287489193da) (w 0x266a4fcc0c513a7 0x4744cdc6d100ca 0x214430d893e93fb 0x1abc4fc840b060e))) (q (q (w 0x2244319844b06f2 0x1922448c9ed0ea6 0x11c324c52109ba 0x27e61dd893f8ea2) (w 0x27fe3a884d7008d 0x1d4c44883a513f2 0x1d443ac82db13da 0xe43b087630c66)) (q (w 0x176e2ed86f29123 0x1bcc4f6c0cb0a1d 0x280608f81170d5e 0x18f40e689ed0851) (w 0x13142cb858b0b9e 0x5940ca82530982 0xaac15485630ac2 0x1a444268a010e9a)))))) (q (q (q (q (q (w 0x1d5c2ca85690bea 0x27b6290843b0e22 0x21e21fbc41d07ed 0x13ca501c4cb0992) (w 0x8f429e82b70366 0x150c33686850a92 0xb94436453d8d0a 0x281626084ea90db)) (q (w 0xb6c44883dd0d31 0xdf234cc7510eb2 0x27c2503c44b09ae 0x147c1718615070e) (w 0x13dc3ad855108b2 0x1d84225837d09b2 0x1d6416d83dd0072 0x13dc33842e38ea2))) (q (q (w 0x112c503837d008e 0x4544f1461587ba 0xf743198699140e 0x22443a8875905b6) (w 0x8f44b649e38ea6 0x1bca4f8c51f0aaa 0x214408a863912aa 0x1a64448863305c6)) (q (w 0xb8e3a989e30eba 0x10224f1c0c50209 0x14444268105018a 0xb8c26b84dd0ad2) (w 0x1d443ac86331122 0x47c4b6874c8a23 0x155411e86330c2a 0x1d6416d889107ba)))) (q (q (q (w 0xea42ca85f50ea2 0xb8c34c8511008e 0x1d443ac82db0c66 0x144628f855485c7) (w 0x1856066841d07f5 0x25f2319c94705c5 0x266c3574699917e 0x1d8a4cdc1150222)) (q (w 0x18cc01c876113ea 0x26141fc46338ea6 0x27d62608560930b 0x22943248a078eba) (w 0x11441b7875f134e 0xb8c0a885210776 0x18cc3b180390ec2 0x19263ac89b88c67))) (q (q (w 0x1a924dcc06f11e5 0xaa43a646a586ba 0x282e0ed86489413 0x125c27981650a89) (w 0x283e260855e941b 0x1332508c5210ac5 0xb9c1db44cd8cce 0xd1a509c8b50ccf)) (q (w 0x27da50ac329064a 0xb7c1db48bb9176 0x28661ae883a942f 0x22ee47288bb0ebe) (w 0xc52472c1dd056d 0xee1a583470076 0x12b250dc341020d 0x158a50ec32d064a))))) (q (q (q (q (w 0x65c0c44a1f8d26 0x3b418d840a8313 0x288e03588f29443 0x289614782150411) (w 0x289e20580a10731 0xb54216831711ba 0x1d8c4ff893e9453 0x1a3c2648560927f)) (q (w 0xec4283845b0c9e 0x1b44226834705ca 0x1d3c3ab83bb079a 0x186c49f844d8a42) (w 0x269c428867d114a 0xc1c4ff875f10f6 0x1d542538763080a 0x5443b1493f9176))) (q (q (w 0x47c4fe86ae82a3 0xf9436887370e9a 0x2504432844b0776 0x1d543b187590ea2) (w 0xed239bc2d11176 0x19f4452861b089a 0x21ec4d388511112 0x102c18387370ebe)) (q (w 0x24fc1bf83990142 0x28a444882d102a2 0x1d8c3b088bb0eaa 0xab43194151894e) (w 0x22ec3aa84d70ebe 0xab63a983870ec6 0xab2226c94108a1 0x1d4c1c3899b12a2)))) (q (q (q (w 0xab63b188bb0eaa 0x1bca49fc2e50771 0xe1c29083f7055a 0x54445687630ea6) (w 0x5463b187610a42 0x27b41dd83830769 0xb541b7844d0896 0x22243b187590ea2)) (q (w 0x22ec3aa83ef10f6 0xe640508736855b 0x11c16883f786fe 0x1d843a882ad1122) (w 0xab645d87550eba 0x148415689f50ebd 0x269c45287630ec2 0x1d84290847b0eba))) (q (q (w 0xab64d388a50ec6 0x1d4c399c3870e65 0x1d744d388bf055a 0x5463a5876102a2) (w 0xaac12c84ef0c61 0x1d8c500874d0552 0x220a156c8bb0eaa 0x1cde2048519018a)) (q (w 0xaa2156c2ad12a1 0x18a63a683e50c52 0x11344a08a010896 0x1d543b187590ea2) (w 0x213415682d11176 0x1d5401c85690bfe 0x12a413f42ad9176 0x124c28b847d03c2))))))))) (q (q (q (q (q (q (q (q (w 0x13643ad846305ca 0x14ac294860b0b16 0x158c26384c50a3e 0x164c49088a50aca) (w 0x1d742b4887b134e 0x1d3c3ab875109ae 0xe417687630e22 0x1d540a882ad0822)) (q (w 0x19d2249c74b1176 0x16ac327845f09ba 0x15942b184c90a52 0x275425389a7114a) (w 0xab420884930ebe 0x1d2c3b1874f0eae 0x54401c82ed0a02 0x13fa0a8c8bb0eaa))) (q (q (w 0x245c0d98561097e 0x150c08e84890e9a 0x113422583bb07da 0x1d8c29087590ea2) (w 0x20bc171836f05aa 0xab64d388a510f6 0x10b43a983870e7d 0x135c3ae82ad0822)) (q (w 0x1d8445d875505c6 0x1d841fb89fe855b 0x27921fbc2d1059e 0x113422584cf07ca) (w 0xb443b187590ea2 0x124e45d875506ea 0x1d84290847b07ed 0x269c45282ad0ec6)))) (q (q (q (w 0x1cfc208849287ef 0x1d741fb8753070e 0xab63b082ad09ae 0x22ec3aa89f30ec5) (w 0x222429943f7870e 0x13641bf887b0eb6 0x112c1dd84d7008e 0xe41ba82cf0ea2)) (q (w 0x262c1bf83b28927 0x13643ad846305ca 0xb443ac87510776 0x220e29f85628953) (w 0x1b4408e874d12da 0x262c1bf83b3079a 0x13643ad846305ca 0x222445284a908a6))) (q (q (w 0x15a443d89a70bfe 0x1d44249841109ae 0xdd416887630eb2 0x22ec3aa82ad0072) (w 0x112c4e686288927 0x1d8c3ac8751089a 0x1d5401c837505a2 0x25a422946299176)) (q (w 0x222431484390952 0x15a443d85ff109a 0xb3c249875309ae 0xab401c837505a2) (w 0x281a156c8bb0eaa 0x1d8c3b085211452 0xfdc319449385c6 0x22ec3aa84930ea6))))) (q (q (q (q (w 0xab43af89a7114a 0xdfc4fc43f78ec2 0x222422583bb076a 0x229423d82cf10f6) (w 0x62a249c521134e 0x11c1cc818b8146 0x1d444a8869b09ba 0xb4416787610a42)) (q (w 0x124c1a7837708f6 0x1d8429089a7114a 0x133c4cd85da8927 0xe1c45d87550ec6) (w 0x12a423d89508953 0x1d541fb84930ea6 0x269c45281511176 0x1d8429082ad0ebe))) (q (q (w 0x1a843a641518ec6 0xfde2b485ff0ec6 0xfdc23dc11f1329 0x22ec3aa83e50da2) (w 0x124e2fc874c87ef 0x12a622583771329 0x54401c895107ee 0xeda1fbc8bb0eaa)) (q (w 0x13743ad84cf85ca 0x222422983bb13aa 0xfdc20882ad10f6 0x1a3a2edc8bb0eaa) (w 0x13ac29e864f064e 0xb94245845f068e 0x129c26e875b0cea 0xd3c1bb849313aa)))) (q (q (q (w 0x1d8c3a787570bb6 0x186c2b485ff0b2a 0x1d7c4ba88e310a2 0x54401c8501055a) (w 0x22ec3aa83f70822 0x124c35084ee82a3 0x1d8c0a8847b0e9a 0x15a42ff88bb0eaa)) (q (w 0x1d6a0a8c2ad0ebe 0x132427542ad89ba 0xb8a1fbc353064f 0x11ee225837506de) (w 0x124e2d188bf0c29 0x102a202ca270809 0x2c05084ef863e 0x8d22edc0470732))) (q (q (w 0x230c1a445f983fe 0x18ce2c586808c53 0x10c6219843105b5 0x5ee2cc85bd02f5) (w 0x183601d860d1161 0x20441e182e5064a 0x1262192c3a106ba 0x107c210849993de)) (q (w 0x110c222816705ee 0x238c43484eb09e2 0x159233ac97510a2 0x1a6e211844310ce) (w 0x288a350c38b0771 0xd341c1835706a2 0x199c35083b3068e 0xef421f466785ca)))))) (q (q (q (q (q (w 0xf8416d443f883e 0x9d415b43e187d2 0xef403589b890cf 0xb943508667069a) (w 0x422333c35106ae 0x1d5c33388918682 0x110a456c7110e9e 0x160c307803b0842)) (q (w 0x22b41a5806b00de 0x1a8425387110e9e 0x21ac2c8886905ca 0x21ec4ba88511112) (w 0x1d543b084dd0eb6 0x22ee1d7892a915b 0x205e1d58335102d 0x230e16884a11255))) (q (q (w 0x19d24b4c49f1255 0x11e429c874f0eae 0x12660b384988ceb 0x19d24cac0e30811) (w 0x13643af835d0982 0x142233ac75d02a2 0x162c0bc852703ce 0x266e38887570b6a)) (q (w 0x182c20f85250abd 0x13c40c8848f1336 0xc2c4c384af09d6 0x254c1ae84c10622) (w 0x11643a787570ebe 0x19f42ca86910cda 0x1d744d3866310f6 0x186c33383469337)))) (q (q (q (w 0x2822333c2e5139e 0x273c26749b984ea 0x197e32f8162939b 0xf0c1de89d58b56) (w 0xb9433389cd0616 0x1164388874f0eae 0x214443d84e51242 0x14e433a875b1336)) (q (w 0x199e3ae876102a2 0x1d7a33ac755115a 0x22b624484a109d6 0x24aa232c4dd08c9) (w 0x10124cdc2d105fa 0xb8c1a382d1060e 0x214430d8a2905ca 0x112c1a784dd0eb6))) (q (q (w 0x143a4e6c6750ea6 0x3142758679109a 0x24ac357840b0912 0xb8c16a8371065e) (w 0x112c1a787591336 0x27343ae84c102a2 0x19d43a9847b0ebe 0x245c274856488f7)) (q (w 0xd84357811f0e9a 0x184233cc5950d22 0xec035806f0b12 0x273617286a10696) (w 0x12243af83f70cf2 0x266c49588c308a6 0x19b420887110e9e 0x21444e7861b0b2a))))) (q (q (q (q (w 0xb8c4b4875b0ec2 0x1d4c23d842b085a 0x129c3ac81510cea 0x16142d8817892d3) (w 0x19e426088ac93cb 0x24ac46184530ebe 0x19b4208875d1336 0x10ac21682e30b2a)) (q (w 0x54433a875308f6 0x141a23dc9690eb2 0xcc233cc87b0cfa 0x4141da80c506fe) (w 0x21444e785910776 0x1d4c3a88759124e 0x11ee33a815108f6 0x12da33ac1fd0475))) (q (q (w 0x26243af48ad843e 0xb4416a82e292d3 0x137449f875a85c7 0x1d841c38851139e) (w 0x199c3aa493f88f6 0x10741f84667927e 0x140c2af43f18822 0x1a4427583f10e7e)) (q (w 0x1d842ca89530cda 0x1304333847b061a 0x127449f875d0ebe 0x5443ac892b0912) (w 0x250a1f8c66705c6 0x2484172847d0912 0xfc43ad845910f6 0x54449f875d0ec2)))) (q (q (q (w 0x14ca1f8c66705c6 0x199e42889cf070e 0x11ec3b089eb07e1 0x11ee33e887a87e3) (w 0x13fa495c3950a39 0x28120edc4d503b6 0x13744db493f86ba 0x108450b849892a7)) (q (w 0x26cc352843f09e2 0x19041ae84c1127e 0x21444e785950cda 0x13c626789f68933) (w 0x21444e784990ebe 0x1d3c3ab89530eba 0xeec3aa81510a72 0x24fc26e875c8933))) (q (q (w 0x12742ca875f0cda 0x254e3aa81510912 0xd7c27f8a0b0d5d 0x6447949b7869e) (w 0xe241ab8351006e 0x1a744c0834d0702 0x186c20b830d0e7e 0x260617288510c72)) (q (w 0x26043ae84d712d1 0x190449082e50902 0x254c2ca887b0eb6 0x1c443a787570912) (w 0x542240c755082e 0x120445184990aa2 0x1d5420b85950d22 0xab617282ac8903))))))) (q (q (q (q (q (q (w 0xf0c2d9860f0076 0xd7435283f7087e 0x1d5c25384d70ebe 0x190424087550e9e) (w 0x214430d85950cda 0x26e436849538912 0xdfc1d986d1878e 0x5442aa8515047a)) (q (w 0xb941f884990eaa 0x1d6c23188a312d3 0x1d7449f875f093a 0x5443a8848912a6) (w 0x1a4433685f50eaa 0x228e42889cf0b2a 0x147c2af84c90c19 0x1a9421f83c30aa2))) (q (q (w 0x5443a7875706ba 0x190424084990eaa 0x214430d85950d22 0x210c45182ad094e) (w 0x1304499855e9087 0x1654348849902a2 0x210e421875d1146 0x157c25f89b70885)) (q (w 0x1d7c2a8851f0a62 0x190434888a31086 0x1d540a883f10b2a 0xc944d948438932) (w 0x24fc3ae84dd0eb6 0x19b43aa874f0eae 0x210c428861b0b2a 0x2682192c4890902)))) (q (q (q (w 0xd2c183833d06e6 0x108c3798053068e 0x14c432484d50eaa 0xb944b4852f05b6) (w 0x12743ad84d708c6 0x186c4e788430822 0xfc42ca85f510a2 0x544192875f0942)) (q (w 0xeda029c7510eb2 0x1d6c1728053087a 0x273c192875f093a 0x544421875510a2) (w 0x183c1e185b280a7 0x129c156803b076e 0x154201dc74f0eae 0xec3ae84c10cde))) (q (q (w 0x186c2ca869106ba 0x108420f8851139e 0x12040a888430eaa 0x111201dc0530932) (w 0x165432085f50da2 0x12640298557047a 0x27da029c75502a2 0x10f427842ad85ca)) (q (w 0x273c01d875f00a6 0xee3aa88511086 0x20a029c35d0b6d 0x1a5428a404f809e) (w 0x12f40c0874a864b 0x115c50089dd0eba 0x1d3425f84c1060e 0x25b4275834708fa))))) (q (q (q (q (w 0x19b42c8861b1242 0x1654428887b0bea 0xbf4244845305ca 0x155411e849f0eb6) (w 0xfc401d803907c6 0x1d0c3a6446382a2 0xd843578453023e 0xf8c2aa823d08c6)) (q (w 0xfc401d803905fa 0x147c41c446382a2 0x272a231c4630903 0x12042a8449983fe) (w 0xfc401c83e308c6 0x13fa231c1510076 0x1d3425f8481856a 0x17d4348896d0abe))) (q (q (w 0x147c11e886f0b2a 0x250425085510aae 0x1d643a884630ebe 0xfc401c83e305c6) (w 0x12a2171c1510076 0xe41f182e30822 0xee0a8803b07e2 0x173a0a8c45908f9)) (q (w 0xed20e6c1cd0b2e 0xbf42a842e3878e 0x118e218840a87e3 0x12a60e381c90b15) (w 0x562278c20f03e1 0x18cc296455f804a 0x173e29785148b6f 0x2652101c203051d)))) (q (q (q (w 0x19142224633872a 0x19be4e7867e8c8b 0xed233fc45d0965 0x17dc1414695870e) (w 0x7bc2dd860a8bef 0xb8445f87468da3 0x143c32b85a305d2 0x45c379841d019a)) (q (w 0x15c43a687110eae 0x15744c246578076 0xe1c4fd84590ab6 0xeec1f180390ec2) (w 0x1576186856b0ec6 0x334388c73b12a9 0x1abc379874780ca 0x1574229811f022e))) (q (q (w 0x136426b875b0eba 0x15b42b8875f0e9a 0x1cec4be455d8076 0x15743a946f3819a) (w 0x113a2aec03b134a 0x15443b083af0cae 0xe6c1ee86af0072 0xde41ba84f70eb6)) (q (w 0x1d7c3b184d91282 0x1d643a8856d0ad6 0x26942ae834f0076 0xea2aec7530076) (w 0xab446646578ade 0x10b44b086af00ca 0x1d7c3b1874d124e 0x1d442b6856b0ae2)))))) (q (q (q (q (q (w 0x195c3aa83bb0eb2 0x159a156c55d0076 0x12fc08485a3114a 0x155c28f82b509fe) (w 0x47c35780650aa2 0x1d7c3b1874d0942 0xb6c2b6856b0ae2 0x114c208842b085a)) (q (w 0x1d442b787550896 0xab42ae803b0eb2 0x159e17288ca8abb 0xde4357806513ee) (w 0x15bc2b687550ebe 0xee2ae834f0076 0x22b22aec0650acd 0x159e2aa83af875e))) (q (q (w 0x154c32bc3ad096d 0x1cee18388108d5f 0x287a3a5c21f0aa5 0xd74279474f8846) (w 0x14ac2948a028ea3 0x9c04e812c8ea7 0x1d5e0b581a68eab 0xa3a3adc2590ef9)) (q (w 0xc341fe475d830a 0x125424b8a029073 0x34406a85889087 0x22b612982a89147) (w 0x24ce15482110ac5 0x254e21b843505b5 0x25a60da81bb0269 0x1c5a4bec215051d)))) (q (q (q (w 0x1c3b98011001a 0xeb41d285148e2f 0x248e1d589229303 0x1c5a4c2c30d0965) (w 0xa7414d87178ee6 0x234182801e932b 0x26864178688803f 0x26960fd85310a2d)) (q (w 0x26de14982910e2d 0x156080819d00a9 0x102245dc8bb0aa1 0xa8a1d5c2db0756) (w 0xa3a4dcc199042a 0x26c09849dd8462 0x145410b820493d7 0x131c2b049ed8a3a))) (q (q (w 0x27ce0c18a2493df 0x9fa1d5c3310755 0x51447a49039206 0x7143594145829a) (w 0x27de0f5850a829b 0x6924fcc8e10ff1 0x7ac11249fb8b9a 0x240e48181aa93fb)) (q (w 0xe62343c6870ac1 0x78c13f49ff874e 0x281605380f49403 0x6aa503c4590a11) (w 0xb941a545c98b92 0x1d462b787509413 0x6aa505c36109e5 0xc043014897912e))))) (q (q (q (q (w 0x287e03888de942f 0x206a511c3610d75 0x1f843cd856d0386 0x289e4dd870a9037) (w 0x102a515c2e51199 0x8aa516c317085a 0x1fa40a582e5112a 0x134c00348958ee6)) (q (w 0x28841468131097a 0x249c4918317145a 0xf8c26f80ef112a 0x84c1dd82c503c2) (w 0x28c50b85530c4a 0x12f2077c5150a2e 0xc5c39884d30302 0x232a146c21305ae))) (q (q (w 0xec172835d00e2 0x1fc43f487db09be 0x28c312828d05b6 0x2214171428d858a) (w 0xb8e3ee87750dca 0x1832156c9110559 0xd74029843f0842 0x1dc43bc876f0af2)) (q (w 0x21ac32082ad0ed2 0x18bc315888f0bc2 0xb8c1dd82e50766 0xa3417683e909be) (w 0x78425383ef01de 0x154c11e898106fe 0x14e28b8515142e 0x3be10982930e61)))) (q (q (q (w 0x14e4c080530649 0xa363c880cb0e15 0x14e26b84dd00a5 0x1e943cd880f0ea1) (w 0x18c42b885fc855b 0x4242d388e3055a 0x13aa156c08700e2 0x8c15642e38ada)) (q (w 0xc5e1ae8348855b 0xd321f4c9c30c3a 0x134e3fe843f85ca 0x206c4e1861d07d2) (w 0xec156802900b2 0x3bc22581310332 0x8f418384010636 0x11cc10987310912))) (q (q (w 0x56c0518625058a 0x3be2bc899c8053 0x674014819f0979 0xbe418282fd064a) (w 0x137c26e893505a2 0x11cc398818109ae 0x15542a886250426 0x145405182c500a6)) (q (w 0x243c2b440298a2e 0x1e1c2ac879480a7 0x56e36a87650efe 0x6060bc85870b7d) (w 0x1fd400680070be5 0xbe60e78006855b 0x6321f4c1cf0e61 0x1c38d418d832e)))))))) (q (q (q (q (q (q (q (w 0x57a200c78b001a 0xd220afc1b109c2 0x4420045bf8d6e 0x34008871e8803) (w 0x8ea2fec79f000e 0x14d211dc1550166 0xa3a29ac5170e4a 0xb943d0460d832e)) (q (w 0x103c198831e8c63 0x1d4634585168d6f 0xd2240dc30d068d 0x9c40034895861a) (w 0x105c21186fe921f 0x260629086c69223 0x267626b84d90d05 0x15a4e1c4590ee9))) (q (q (w 0x15e041808b0672 0xc2618783091169 0x10e2187c33908a1 0x239a19cc2cf05a2) (w 0xce44a844399222 0x10441dd844e91cf 0x288603a81b09223 0xdc61b8837705b5)) (q (w 0x154c2aa83010945 0xeb4168894a8947 0x15821d6c4a3096e 0x122c276494b8ada) (w 0x13fc26c84a4945b 0x28c62be8964945f 0x1022519c9410895 0x13044cb4a3581d2)))) (q (q (q (w 0x5cc25749978ada 0x21c643881a8946f 0x1e6a505c66d1415 0x8d251cc56f0ae2) (w 0x21044ba4a3b84d6 0xf3436a484188b2 0xf343694a3d8f2a 0xf343034a3f8efa)) (q (w 0x9ac2ab4a418d9e 0x1f6c1e289f89487 0xf141e686de948b 0x1bb41e387e4948f) (w 0x136c3014a49948e 0xb541be4a4b85fa 0x85c11a4a4d85a2 0x1f7c1e386e6949f))) (q (q (w 0x8d404d820a94a3 0xd3c2254a538472 0xc617f803094ab 0x295e167897b10dd) (w 0xe1c34a866f0a19 0x29660ec87168cdf 0x30a52dc42f10c9 0x1c408440ad815a)) (q (w 0xf8413980ac94bb 0xf86163868a815b 0xaaa345c2c50ea9 0xdcc0ed47558ae2) (w 0xdce008873083b7 0x246a398c56b1421 0xb4c4614a118ada 0x22b62b588ac9187))))) (q (q (q (q (w 0xaa24c4c5791311 0x22040234a5f8afa 0x262e46b898a94c3 0x60249fc579127d) (w 0x23842514181824e 0x27262b989c88947 0x258a056c13d0159 0x15e435249638ad6)) (q (w 0x28362b98a0c8d4b 0x210a501c46d1405 0x15c4499484388d6 0x1d3e2b7874e9267) (w 0x5123a9c46d0ea5 0x11ac40c4145824a 0x19162ba86449033 0xeaa2edc8810bb5))) (q (q (w 0x15cc29e43ab9226 0xdce09f83728a7b 0xfda4c3c579130d 0x2c4f943f78ada) (w 0x1a6e2b7869a93e7 0x1002531c57100a5 0x14dc28b44018f16 0x6340d845378e4a)) (q (w 0x299e138874a94cb 0x11fa534c4110811 0x98c3244a6b88b2 0x82c002815c94db) (w 0x29be01182388417 0x190e32188a51421 0x1472538c1570945 0x178c12e4a738142)))) (q (q (q (w 0xb94467425d8b2e 0x1ffc245880c8b2f 0x1fec24588068bc7 0x3400885d694eb) (w 0x181a53bc1cf05f2 0x1fe4003800d0022 0x40c186862894f3 0x18a618280328207)) (q (w 0x14d253dc25b10f1 0xdbc27f4a7d83fe 0xdae1b58a0294ff 0x2a063fc85210fe9) (w 0x4430385210559 0x2a0e5408007001a 0x1c00680110265 0x7d41b94a8588e2))) (q (q (w 0xea61d484b6950f 0x2022544c3610d8d 0x10743eb4a8b8a42 0xcbc18f4a8d8e1e) (w 0x2a3e290877c863f 0x1622548c48b0a89 0x102a549c0c9018e 0x12407b4a9581d2)) (q (w 0x273c1dc4a97807e 0xa3c14c8a869533 0x119623284bc8533 0x8da54dc3bb1485) (w 0x2a760ff85f9004e 0x2a7e0138a87046d 0x155a537c02514dd 0x2d2550c2fd05f6)))))) (q (q (q (q (q (w 0x7d425b4aa387ce 0xe1c32c4aa583fe 0x2a9e183840e8cb3 0x2722534c37f14d1) (w 0x15ac4f04aa9879a 0x1abe3578a4293c3 0x155a555c2e50905 0x150a556c5530cae)) (q (w 0x15ac50188430792 0x2ac60f58226955f 0x1b8c00680110d9d 0x142a367c6e3000e) (w 0x1c31f450b88f6 0x2ace3f68011001a 0x4ba429c85310b1 0x1bfa55ac011000e))) (q (q (w 0x41c42c8ab78196 0x14242fd81a49573 0x5cc06587088bf7 0x168c439827f0502) (w 0x11643e74abb9572 0x2afe18687c8957b 0xea55bc0d9156d 0x5cc3bb4ac189b6)) (q (w 0x1c3964ac38eca 0x20ea562c00d0022 0x33437b4ac78aea 0x5600680149593) (w 0x185a562c7db1589 0x1c2eb46178b1a 0x2b2e3f4800d0022 0x2362156c0110559)))) (q (q (q (w 0x27ec2b44acd8296 0x2b3e2b6897493f7 0xb94568c0710699 0x2b560e182aa95a7) (w 0x4d256bc2470551 0x2b6623781610422 0x161a42cc07110b1 0xe1c4fb4adb80d2)) (q (w 0x11dc239855093ef 0x246440787a495bb 0x24662608a36901f 0x262a56fc24912f1) (w 0xb3616382c5059a 0x16aa2fbc5f707f9 0x96452f498b883e 0xc9e1b1832694bf))) (q (q (w 0x182a340c4a90d01 0x14b2570c421083e 0x267a296c2110d02 0x10844c5468187aa) (w 0x267e2808a529317 0x93612682430b15 0x147233dc3950cf5 0x12ba571c2010c5a)) (q (w 0xf545014ae58cca 0x220c4b24ae7879e 0x165442485950d22 0x220e06a857e9093) (w 0x1d0a574c1b3122d 0x16642664aeb8ae2 0x13045728ace899b 0x113c21a837095db))))) (q (q (q (q (w 0x25cc4bd8aef88a6 0x1474392839695e3 0x2bd61af871295e7 0x6c257bc98b0269) (w 0x8ac02c8af98282 0x2bf6211871295f7 0x2bfe29882710aa9 0x17ba580c37108a5)) (q (w 0x2c0e14080fb81f6 0x8f43a14b058196 0x15de2bb8ade960f 0x30405e802111f5) (w 0x209256fc219043a 0x15f43a14b098afa 0x2c3652488369617 0x1152587c2470e85))) (q (q (w 0xf742274b1186e2 0xf7c1b84b13889a 0x2a4258ac44f08a2 0x32c4e94a918ae6) (w 0x2c664398900962f 0x126a58dc1c3122d 0x11fe23f848305e6 0x14da00fc01f09fd)) (q (w 0x344441449b843e 0x2c7620b85629107 0x21ba029c17300a5 0x249c2294b1f924e) (w 0x114c21b89269643 0x148c284443788a2 0x116e327813508b6 0x812291c06d15b5)))) (q (q (q (w 0x148c3274adb8146 0x11ec2844b2388ba 0x2c9642b81a688f7 0x13c2593c17304fd) (w 0x13c6141827f0122 0xc541708357068d 0x2c1a170c6110c16 0x116457646118afa)) (q (w 0x2cae20b89889653 0x2cb625182170759 0x212a584c1c31611 0x198c259484b8916) (w 0x198423f4b2f934e 0x85410c82349663 0x278448889c89667 0x2cd606c89829223))) (q (q (w 0x216259bc52312d1 0xc344864b398b22 0x2cee493844e921b 0x10da58ac11b1629) (w 0x8ca21ac4351282 0x272a119c21515be 0x2b7e135849d03aa 0x1bd259ec5210e19)) (q (w 0x17540f94b3f8492 0x175620b87d683e7 0xa8a5a0c1cb1049 0x237a5a1c28f032e) (w 0x26244054b4580b2 0x2d264268a5c968f 0x37e2c1859d01bd 0x7ce094809103e5))))))) (q (q (q (q (q (q (w 0x17c22c1ca1f0075 0x17c6490859d85ca 0x37a5a5c23f0b09 0x25925a6c06b00de) (w 0xd743624b4f878a 0xa4c543435f86be 0xa445624b5191c2 0x2d56038803a96a7)) (q (w 0x69a5abc56d0fc1 0x1d6c36941a780e2 0x247c36b475b920a 0x164452e4905920a) (w 0x4fc0068ab4923f 0x2d6646b87f4956b 0x8d2156c7f50559 0x1c0068b5b825a))) (q (q (w 0x2d7e1ae87a496bb 0xd2a5b0c0670d69 0x3343e94b6380e2 0x21c45044b658e16) (w 0x23b44fb48718296 0x19c46f48ed9202 0xeda5b4c6b316cf 0x5cc2f44b6b85de)) (q (w 0x11bc235854296db 0x257e065895e96df 0xff25b8c0d311e5 0x269c38988bf0646) (w 0x4400a4b73882a 0x85c1b94015800e 0x2dde06c876496eb 0x2d6a5aec37316b9)))) (q (q (q (w 0x241c4034b5b8262 0xaec15e8618920f 0x2a965528554857b 0x15525bcc2e50969) (w 0x175a139c2730a62 0x155a5bdc00f0026 0x2cfc3874915922a 0x1c5c1248a78967f)) (q (w 0x1c008860496fb 0xb943c64b7f801a 0x1c00886009703 0x1efc43c4b83801a) (w 0x1f4243cc73d0fde 0x6740804b85882e 0x1044206429f853e 0x14c42a94b87860e))) (q (q (w 0x10361bf840c9713 0x2b1a5c5c38311e5 0x1e943cd835d078a 0x2e3e24d8676971b) (w 0xc4e06b831307fd 0x8aa535c14b14d5 0x16341144b9183d6 0x32c0834b9390f6)) (q (w 0xdcc0088af2972b 0x2e661e28836972f 0x23a24aec0cb12b9 0xdfc4f44b9b8196) (w 0x1e440b9880293d3 0x1c42b788de973b 0x2e862118a10973f 0x2d724aec07112b9))))) (q (q (q (q (w 0x23925aec13f0022 0x5cc4814ba38232 0x5360a687909207 0x263a58ccb190b45) (w 0x215c0854ba5851a 0x32c35548578352 0x1c3944ba78d66 0x2e0a5d4c011001a)) (q (w 0xb943fe4b838fe2 0x1f5c06c87949757 0x2ea63e68ba8975b 0x259200ac6bf0029) (w 0x108c38744398872 0x2ec6211870a975f 0xab25d9c9f906e5 0x2aca5dac29d0536))) (q (q (w 0xa6c5d44bb7853a 0x10444ef4bb9853a 0x25125ddc3c712ca 0x1c451549458046) (w 0x2ef60ce80869457 0x2ec25dfc35d1011 0x20225e0c44506ba 0x2f042204bc392c6)) (q (w 0x2cf434487069783 0x2f1650c8b82967b 0x1a225e1cbc31015 0x1b2441e86c51302) (w 0x108c3218440978f 0x240a321c8050e1a 0x122c27d4bc980e2 0xa6c14e8b829797)))) (q (q (q (w 0x2ede14d8bb6979b 0x4b6008812d1475 0x1e125e7cba30d85 0x25925e8c6f7019a) (w 0x12745214bd3975e 0xeb647083ac893b 0x294a5eac97f0d95 0x281a105c9cb0416)) (q (w 0x281e40488031516 0x1ffc3fd852113e9 0x21ac50449f58ffa 0x25fc41486fe94a7) (w 0x16543208bc097af 0x2f6626089be9783 0x26225edcbaf1421 0x1c145bf4bdd975e))) (q (q (w 0x2f1c1b68bb096ff 0x165434289651076 0x1d3a5e3c539078a 0x1ba23a7c521078a) (w 0xdb43854bdf878e 0x2f8641d89bb0d56 0x27225f1c3c70d95 0xbfc0194be58a42)) (q (w 0x1802041c0830112 0xbfe2eb86071796 0x2b62407c1a1101d 0x1fa453b4ad9824a) (w 0xb2e1658a5694ef 0x2422193c56d064d 0x15cc51649098ade 0x266e169899a945b)))))) (q (q (q (q (q (w 0x19a24f2c12713c9 0x11b4266466988da 0x8ce10c8232899b 0x118a52bc10d15e1) (w 0x4a449e44639226 0x1abe13586ae927b 0xb2a578c8e11659 0x15d434042cb85a6)) (q (w 0x2c762b78b1c8d03 0x24724cdc2fb1335 0x1304484491d8ada 0x2acc5c18a8316fe) (w 0x202c50387fc9213 0xe9c16a84ee940f 0x1b0a1d3c6b70732 0x13cc276836d0982))) (q (q (w 0x273c26786c086db 0x13043ef44ef90a2 0x14a412d836a965b 0x152427684f30a56) (w 0x2d9c355425b8a86 0xdac0658b6886d7 0xdae4288591020a 0x1452279c41114a9)) (q (w 0xc742324b67858a 0x1e1420e86f6863b 0x29e41e6883688cb 0xbfa41bc6cf1506) (w 0x8f441b42ff9482 0xa6c14e8a78906f 0x2da614d8ac49483 0x2f9e149829114f1)))) (q (q (q (w 0xab25f4c37f1469 0x10125f5c2930522 0x29e22e8c4510ba2 0x25ec2294bed8536) (w 0x2fc62c8897e97df 0xf7e22783df0899 0x2ecc003800d0259 0x238429c8291027e)) (q (w 0x154a096c19904d6 0x9ac10a821f15be 0x1a5417287ce95bf 0xd3c5044bf3876e) (w 0x2fde2608a2c97eb 0x1afa5fcc3611411 0x109c2b24bfb80c6 0x291c40f84fa97fb))) (q (q (w 0x4d421385aa903f 0x2ffe1e686e6948f 0x1c006801105fd 0x3006270803a85ff) (w 0x4c2343c6870d11 0xf143c34c0383fa 0x2fde5fb8a76980b 0x13ee27d89630bc5)) (q (w 0x412603c3cd0dc9 0x32c4c74c09851a 0x1e54606c70f1817 0x1e341e68be4981f) (w 0x1e5436a87930f22 0x165450589809823 0x1b024c0c48b1392 0x26064c088db13a6))))) (q (q (q (q (w 0x1ff4362828d115d 0x1cc437548af9302 0x137c01d4981879a 0x148432187e29417) (w 0x289c3f046439392 0x1a444fa8a490c86 0x13044a546438b2a 0x1f8c3f087df0a42)) (q (w 0x1a443218119178e 0x2f1456246438b2a 0x43c14d829d1492 0x2ebc4de46438c86) (w 0x201c2608a410fca 0x202a321c6431016 0x27d62ca864117ba 0xec27084df0c85))) (q (q (w 0x1a245654643943e 0xf342b08697105e 0x2a0c5c186cf0982 0x289e14882931566) (w 0x130451e85210d0d 0x1e3c3c987910f1a 0x1a144bf8b3c8d0f 0x290642885910b2a)) (q (w 0x164452083cd17a9 0x25fc3854b3d90a2 0x1a1c4288591167a 0x302c3ca4687944e) (w 0x1a1e343870f17ce 0xa4414984df0c91 0x1aa458b86ca8c93 0x2e946088a41079a)))) (q (q (q (w 0x1a1c3248c11181a 0x47408f8c010c93 0x190e50f8643022e 0x2b02343cbd30fc9) (w 0x190e3218a41943e 0x2c5e26f8a2717cd 0x29dc34b83c51341 0x2b144848a791506)) (q (w 0xa4c14884df1706 0xec58b8269056e 0xec32184e1052a 0x27d43f24697943e) (w 0x1c045f887869213 0x13844848bc710a2 0x2ebc48d490983a6 0x1a4427d87e5100e))) (q (q (w 0x292426f85951786 0xadc11e826909c2 0xf144e449099212 0x29e45418a771237) (w 0x138414d8bcd158a 0x20da4d0c909039e 0xadc14e883784d2 0x1a5c48489a10db6)) (q (w 0x1a5e3218a1f0076 0x2acc26085811459 0x2e0c0d98a7709be 0x2a0c27081990522) (w 0x664148858317ce 0x138426f8a268b03 0xa4c1348a6d14f2 0x287c2c086db056e)))))))))) (q (q (q (w 0x74c32445818c86 0x192650f803b09c2 0x2e0c53c8a831551 0x192414d8a770d9e) (w 0x287c01d84e1039e 0x114c01880c28c93 0xc41dd88ae8063 0xa8410e82330166)) (q (w 0x9a40e781d30366 0x2a0c48882ac8063 0xc414d8bcd14ee 0xec27081cf0d2e) (w 0x190c3248a1f0b02 0x29e414d8c0c8063 0x192405b803102b6 0x10ec1528221039e))) (w 0x287c2c0803b0d2e 0x2ce27d8bc28063 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,98967590404112),(14,15975195640698048151559),(15,596758433233548811791408177292),(20,9187577560622870315190),(24,74962330121208709978136704),(28,1094498417932353582),(29,1425454),(33,126033247002113479417102347),(35,8634067138824709439682),(39,53199119357155448965939336),(41,576519580135342127),(42,544755278406032920444406988938),(43,435806883542358030672054009992),(65,53198639705774138227523718),(86,616555801939071663091001532552),(89,614091408353108355086780399672),(111,1825580289944514897476308764278790),(119,1657386792527921249),(125,2580506),(129,481935193276629006),(145,80273610948643),(150,1121502422638190769),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(154,14905419600110310195234),(155,873793445264703622),(159,13087703212),(162,2089335797133173826439968242941962),(166,8855274904080005603375),(168,13208386729564038815814),(169,10847144907794660253702),(172,100067236438150),(174,126455515504774),(175,6715407572583371096198),(177,7302553858654636807934968194465862),(183,2170465435547780508135207559380998),(188,10994520702001000833034),(189,2150183021712667094620374800023562),(190,10994736881380184383498),(192,163425616307353245215308726278),(195,8966176068551893532811),(196,102266259726474),(197,1053958323832209555),(198,128655344099466),(211,166029477404714),(230,2271877479334687806636249575604240),(237,1085495067303846033),(247,11289668611578937106450),(248,282280554095039643588122443794),(249,282270278373146871828672757766),(257,1094477525197996179),(258,837769598330101906),(259,1089973376620331187),(260,1089971177462849682),(261,73148498426729669506531502),(285,824256600088977543),(294,123617129618052973334986786),(301,4193041014237967155953513137992385532415647761),(302,2028399433919380983149711151349784),(303,614054529363309102598229131288),(313,1121529912375025817),(322,576493191252230170),(326,1080966175620202523),(332,8412557571358597554330),(335,544751652587908354480348020884),(339,175926222979120),(342,133052987965554),(348,80273610948675),(350,4496506894),(356,14499591248083033849922),(357,1085491218744606873),(358,16644989123),(368,555396320233986056471815510634630354583562),(369,1657386792527921232),(380,8412584591307564245127),(383,5030631862446118401552160127975480),(388,30226503171627150095958022),(391,1013430876196044941),(393,1558304301049856011),(394,12175328519691929477130),(395,1504264404458881038),(398,73148720008353628869181578),(399,128656887865482),(402,1099011914909565140),(403,1657386792259428429),(408,120410617782426),(411,1121530462130938039),(412,121510666248348),(431,131951059804241),(437,837755302262603823),(438,911194596387726154242517114928),(440,8412728724089973784721),(441,125356406628524),(455,12470512453668838203410),(459,119860996235410),(460,133055135768722),(467,8929278094395086880906),(468,134706416476340),(469,8412701705241055789210),(470,9187568551774012244148),(471,16443654365),(495,72846193360509894789431449),(496,1859759),(500,564559297937638673671957897362),(504,1121530462131069129),(507,202317723664461),(512,102266662387770),(514,1089992070801293514),(518,990912328102002771),(536,8412710713539151020189),(538,616566985757479887344309108893),(539,75264044999732556069077149),(540,8265123215511143587928),(543,183625354657806),(550,72846193360509895997669536),(557,549957784193497929607120731413282958934050),(558,194621209362531),(559,194621209395299),(561,8412701696994047139994),(562,981886983817895994),(573,576524531696156722),(575,891425031574052344718489354278),(576,72846488539933674397180065),(585,157786026164253),(588,8966153550553824026798),(589,1117027414071591090),(590,9187564043225643098295),(593,1121530463741853880),(594,136355080093896),(596,123616834470152191827386402),(602,13208413754460270772294),(603,134706416484532),(604,123709354016928),(605,8670992143371883397274),(614,277331515939561726010775109666),(615,22952075352),(616,3506289),(617,12323506031599903391758),(631,1035907087723069456),(632,6368958896100904042723409526079528),(633,123709554401361),(645,576524531696025650),(647,19193348113),(648,136903694680181),(657,14942159963120948363279),(662,19940793260981850140194676532354359330),(665,188023401283666),(666,1117026313418776754),(667,1117026313418735794),(670,1020120928945452853645913292880),(684,1121520015226888345),(686,6912868369),(687,100067236438159),(691,1121529362955043000),(692,3539072),(699,66524816007216),(703,14351864145614343323654),(704,74962330121208710246621312),(705,1425536),(706,14315123789751604543522),(707,14942159955973048975366),(708,15089733908562725388294),(709,15089887040847405711394),(710,3449143),(711,1508769654561849426),(712,3514655),(713,3547451),(714,3383424),(715,1612355194636263462),(716,14647165183078376472610),(717,3449113),(718,1612345298024587311),(719,3416349),(720,3383583),(724,8590147598),(725,14942313105852063088706),(726,14794739135668052885538),(727,3187043),(728,3186987),(729,14647165200672710262850),(730,3350827),(731,2434178864865468816020628893401122),(733,3350835),(735,190770636734478),(736,80273610948709),(737,4722659243236857823246),(740,25841342136334),(742,3547439),(743,1121529913046376658),(744,599231896087867832412541714592),(746,1117012562409168989),(747,1035908187906162790),(749,8929278094949205311692),(752,3547447),(753,9150675058121249792105),(755,576527276448301081),(756,70372703944730),(760,1896072074548928559),(761,1089951383434608754),(763,3394610777814538207258),(764,1094477526137757862),(765,287236849347309189185243791398),(766,105565197271104),(767,3547457),(768,1080944184179867760),(769,131957033582792),(770,702641815480746012),(771,1116972981198831736),(772,6510313560),(773,15052993570294320398402),(774,102816283992218),(776,12415934529),(777,8590606406),(778,190221619183645),(779,2744631),(780,40686628061198),(781,3514703),(783,2312442310028077872559061452996626),(785,12507189738243388162054),(786,837771247731761298),(788,128103306305670),(790,950360688727310483),(792,126456722677824),(793,1094495670428213395),(796,3514715),(797,2028478672963555933725056765018140),(799,1053922586415644778),(801,1117025761448173696),(802,4464634540575601393744),(803,106113609965617),(806,1026926830194925743),(809,1121529913046130869),(810,6510305368),(811,134706416525492),(812,34760565385583355289632859),(815,8194979881215310306588647251050566),(817,3416427),(818,3481963),(819,576523981134979160),(820,277331515939597768003812868140),(821,125903880405126),(823,517967839324995634),(824,1121523865061335251),(825,1121502422369616022),(826,842273746773524627),(827,1099011914909311159),(828,576524531696156754),(829,1094495670428459155),(830,3449203),(831,109420847483397314911485994),(832,193522167455817),(833,15705358563),(835,9150593952646966476888),(836,13872496542763753201752),(837,116009685147786),(838,6510305360),(839,14942407690241203339330),(841,1715941833282650200),(842,188024206614616),(843,74962330121225753079505024),(844,1878059874660343837),(845,59380138115101),(846,1504261106326790224),(847,188571210792974),(848,188024206442515),(849,986403780672577675),(850,62128917282904),(851,576519583088468048),(854,19193880605),(855,9187568547373482696884),(859,1053962723422060682),(872,16617053857906804222975521130776256530),(877,106115020226720),(888,1121530463808848081),(889,481935743770664974),(904,481935189854076942),(905,70375254491216),(907,100067639132214),(909,837749804301860922),(911,864771402066083904),(913,133605831188693),(914,133605831123122),(916,981864992377716826),(918,1008886590141939808),(920,208915330392156),(921,1558308700170182715),(923,94909679945352030904270907),(925,1504313883556110433),(927,576519582350270546),(929,8590467128),(931,58829979230225),(932,238052857880624),(933,136904768422069),(935,66528171794461),(936,1099011912761753775),(937,299616854756740847033538379810),(938,21475369008),(939,1360181098931675150),(941,1116992773347090489),(942,1058448728716075162),(1031,1080969473349263407),(1032,1504264404861722698),(1033,196819561537603),(1034,196819561537571),(1035,1026942225639678146),(1036,2454431560583041301546289728946210),(1037,1504261105521393734),(1038,2941231),(1039,5030607101829139825210293744304184),(1040,9150621011629736509529),(1041,69518842983037269615321177),(1042,8590467120),(1043,9150666047626010296409),(1044,19193880635),(1045,1288165847501062264),(1046,2941215),(1047,3449209),(1048,1008908577555570715),(1049,1035947773545725979),(1050,102266796662930),(1051,614091406618911780415380750464),(1052,1558304301117038618),(1053,70375254458448),(1054,8855473062466563088465),(1055,3481959),(1056,4722884455657577693222),(1057,299615645683329272013247643682),(1058,100617260548153),(1059,1585329197751664657),(1060,576527279267217473),(1061,4722911480553876881456),(1062,3547423),(1063,11142297321521979711530),(1064,3506304),(1065,70374851567630),(1066,70372502724658),(1067,216198623187386382),(1068,157236270161967),(1069,11142315338119512449038),(1070,8965991420966902775942),(1071,208915330334773),(1072,1080987620124303517),(1073,725165861937872960),(1074,68917073743779359821660314),(1075,1121502421899804825),(1076,3514721),(1077,3481935),(1078,70375657046030),(1079,1085491219751575712),(1080,3800389597394148646926),(1081,3416379),(1082,3959767066),(1083,7121280983149728497820),(1084,594245071879327059109264850984),(1085,3440768),(1086,3481903),(1087,107214867234971),(1088,14765744323),(1089,14351864159359312551942),(1090,188570002710578),(1091,157783677132838),(1092,3449175),(1093,2810143),(1094,5906153498),(1095,3383639),(1096,19193798731),(1097,30790016974862),(1098,1504261105521393678),(1099,576486593645559822),(1100,576487143736918030),(1101,1544761063621574670),(1102,8590680093),(1103,1040432131183337622),(1104,1117015865104736310),(1105,15089733922307694616582),(1106,3416445),(1107,23018553358),(1108,9150593972441799458873),(1109,783706608773414958),(1110,175929981149237),(1112,14315123807345938333762),(1113,990912324880752787),(1114,247615513981974117185715519494),(1115,133606032556210),(1116,16309330098),(1117,9187568547375831818456),(1118,265742617940377626),(1119,3416411),(1120,16644571265),(1121,1121529364297220297),(1122,157785287868430),(1123,16644833409),(1124,1544791853705510950),(1125,5369282574),(1126,5906153486),(1127,13208413754460270542886),(1128,8634085096041432768608),(1129,66196252509633430609363084),(1130,1008926173768187931),(1131,16309330130),(1132,26391433494542),(1133,1035930179346415643),(1134,1058469622188753101),(1135,1048590),(1136,16711983288),(1137,3481969),(1138,1085473625417711761),(1139,1013429776415981724),(1140,1414189110826229786),(1141,1116994424628682904),(1142,4280162589089502519322),(1143,8486484158686758821927),(1144,102266997932188),(1145,2028448957264014187361744988487686),(1146,2028404384168011861222355525255174),(1147,3416435),(1148,11142315338119445266446),(1149,119306676412550),(1150,9150639008432972570679),(1151,1666398390298755122),(1152,1414193508872806426),(1153,3947868971642804027406),(1154,1116998270905163831),(1155,9150639005139001606187),(1157,113643749955255696299327544),(1158,13355929156955450859567),(1159,9187505475537685807239),(1161,14698438810),(1162,108208048306936699987705926),(1163,532528),(1164,13355951674954057474095),(1165,544999334170386529),(1166,62129588273200),(1167,3514415),(1168,3449191),(1169,68917073748282960992862402),(1170,8412710712439907877058),(1171,9187505493132019597506),(1172,7084387452663326171179),(1173,1094498968963268755),(1174,8412728729038447247554),(1175,13872528070710124806169),(1176,8634112159971199967296),(1177,1711543786435780661),(1178,75264635363109006095352008),(1179,1914089222441615402),(1180,2342929),(1181,247613398103512853256054390794),(1182,2028404386284037923462673126735878),(1183,1657386792460812385),(1184,8892357587952331268290),(1185,1121529363693240532),(1186,8965959893569615552647),(1187,123709555318944),(1188,136905573728361),(1189,208914994831468),(1190,1094477526070542490),(1191,106115221528736),(1192,123709823721632),(1193,8412728729037172129949),(1194,190222692999197),(1195,98416760938634),(1196,1094498968359362743),(1197,2842911),(1198,32438747480093),(1199,32438948700174),(1200,1013430876196315281),(1201,66528171720760),(1202,70375254491224),(1203,172629432950834),(1204,122105197422654854925770786),(1205,3959767069),(1206,21475369016),(1207,282281160218219458583758716934),(1208,1630365194696540234),(1209,123708816728209),(1210,3473536),(1211,3022976),(1212,70373106712624),(1213,8412728726838417309849),(1214,102816485294234),(1215,19193618461),(1216,14020615450700087525465),(1217,8590319642),(1218,1630361895557619754),(1219,13577312604388663763017),(1220,193521630584924),(1221,14942313113000029519938),(1222,2744448),(1223,1048602),(1224,2744334),(1225,1048593),(1226,106115087179830),(1227,62129588469840),(1228,170436717895730),(1229,136905439715529),(1230,1974499),(1231,6863017558368784269427),(1233,8590680123),(1234,1121529913046163637),(1235,3408000),(1236,279804675381667572576101351439),(1237,3121280),(1238,8590884972),(1239,8121122924),(1240,8590655558),(1241,8590778456),(1242,14563672167),(1243,106115422928950),(1244,105565130203292),(1245,70375254458397),(1246,8590819420),(1247,70376529690716),(1248,1585337444088897624),(1249,8486321992267675230262),(1250,16645005524),(1251,4722911482202137485337),(1252,544999334170386520),(1253,1035929081647349934),(1254,56831271429371022594851248245039448098),(1255,3514711),(1256,70376328355932),(1257,8590147601),(1258,487304290122605574901487301315249060757570),(1259,22953009234),(1260,1013428677374058641),(1261,1269888),(1262,6899906535768877908119),(1263,120960976945240),(1264,8121114716),(1265,2343067),(1266,247605539200129040543652315146),(1267,28790423634),(1268,14161018968),(1269,873796744135131270),(1270,8966135548799832473746),(1271,1711438234930470957),(1272,1441288784452689985),(1273,8929066404873044705419),(1275,13651113095329869160503),(1276,15369437304),(1277,576487143736950822),(1278,11437499272096421175334),(1279,133055739748498),(1280,1414162722278776874),(1281,279807395206457740615961870370),(1282,10478164980977407041555),(1283,916150591401302634678472015922),(1284,183625354706958),(1285,1925166),(1286,113652604392412726822567977),(1287,14020102020550821240924),(1288,208914793455708),(1289,6936831699963037758075281716035594),(1290,183624683593798),(1291,131957033582809),(1292,70376328274008),(1293,157235599204378),(1294,1630361895557636173),(1295,1048623),(1296,6494042137350181625991),(1297,1008885488952279121),(1298,8929066404872709161106),(1300,1090000317541212365),(1301,6912933935),(1302,13577348635934797389872),(1303,9150670557826466250928),(1304,53332488683585),(1305,72846193360509896266252482),(1306,990912328639144093),(1307,13355929156955920621615),(1308,15033958529),(1309,1121502422369714342),(1310,1116994972370542650),(1311,1116992773347287094),(1312,1974400),(1313,1121523865061171383),(1314,125909115273305),(1315,16617236419400277716548393958296010781),(1316,136354475475033),(1317,128108541386927),(1318,131955691233424),(1319,1103483076057931942),(1320,1053965468308422745),(1321,233653133770766),(1322,123709823844433),(1323,8412728714190879137937),(1324,8892199938323725557814),(1325,68917073739262014017216666),(1326,2342959),(1327,1441218407722131481),(1328,1053963273782313164),(1329,35738087735338),(1330,70729023428980979499384970),(1331,136904768495797),(1332,120406858768467),(1333,108203104088588605979025455),(1335,101167351849095),(1336,75264635363083714307678375),(1337,1094498966211616915),(1338,9150639029324163661929),(1339,8486371567602402451558),(1340,136351522848888),(1341,164713282643592123120496281013406914592793),(1342,9150679559526753444023),(1343,8892393620598513311920),(1344,136355684065397),(1346,15235186860),(1347,1026923531660058796),(1348,1089950282312196177),(1349,1090003059340124272),(1350,1117012564825276509),(1351,1116992770998689846),(1352,13872496542763753201720),(1353,15089733908563463725062),(1354,990912328102273181),(1355,10478165006266375741451),(1356,28790374470),(1357,1121523863517585497),(1358,1094477526137757831),(1359,68915671629080378624761991),(1360,136903225057464),(1361,9187491977930661314694),(1362,75263602219316446341030067),(1363,120410617364555),(1365,196819494387750),(1366,1121529363692978356),(1367,62476170260689333168981113226119151650),(1368,1396179110363332663),(1369,128654941454442),(1370,125356406571179),(1371,119857236893723),(1372,1288149350664855566),(1373,70730203930465924903460878),(1374,8486484121854260568154),(1375,1008926170479853643),(1376,1974318),(1377,8633913996085943459883),(1378,123157383315552),(1379,66526963761232),(1380,837755298705260571),(1381,126455918198886),(1382,463901001410535438),(1383,3473521),(1384,183623408468015),(1385,183625354657839),(1386,1441222257086570543),(1387,1441222253865263129),(1388,1819518574713471015),(1389,950361788171845811),(1390,16711983320),(1391,9187564022332707479729),(1392,15052993577442286829634),(1393,1094498966614499475),(1394,1914089222441812010),(1395,2454451369437538270945343481118754),(1396,1450049),(1397,532536),(1398,62129588420650),(1399,68917073725751215135105169),(1400,9187568551774012244147),(1401,1094498968896159890),(1402,70375254491153),(1403,2028481148842970340620963707944994),(1404,792729753094307879),(1405,93698245062271103771492367),(1406,70375254392861),(1407,1121529912375124149),(1408,68917073725761113021481105),(1409,3959832602),(1410,3959832605),(1411,12416188481),(1412,62128917061679),(1413,6510092344),(1414,74961665642069550936522808),(1415,70373106704409),(1416,564568668109027014758045581457),(1417,75264524628598618993475744),(1418,8412728728487013326993),(1420,1292596318933803034),(1421,7583834159),(1422,208914994700379),(1423,616566985757479877998930313376),(1424,75264044999732556740444320),(1425,282281160218219465731658104847),(1426,1292559484488859662),(1427,1414189110826254383),(1428,517976086736068650),(1429,193521630584923),(1430,1053965465691201632),(1431,576519582752784426),(1432,1010267275345448851108805279782),(1433,12282405030),(1434,70374851567663),(1435,2028404388097315963414624241598479),(1436,235851351547951),(1437,75264044999739153810210976),(1439,9150404801458388541468),(1440,70376328011793),(1441,7084391996402779259034),(1442,1171584),(1443,12987624852548561412188),(1444,3547183),(1445,960671696029278924051612762146),(1446,222849156487367541195838472207),(1447,70376865144924),(1448,9187347846252125937843),(1449,1008912431953838176),(1450,1425423),(1451,131956428775520),(1452,15369650290),(1453,7158165463545855164550),(1454,1026921882392625324),(1455,1080969470195408960),(1456,864770297587687439),(1457,183623811121199),(1458,1080983767806246939),(1459,134156727894211),(1460,1008912430947082336),(1461,188022394593353),(1462,576519580135317530),(1463,1693423836756484184),(1464,16617195854582279560451134473835200518),(1465,576514084724908058),(1466,134705476690092),(1467,837769592356388891),(1468,1612355194636263522),(1469,126456924520550),(1470,9150404814659708788793),(1471,98967590502428),(1472,126456320024634),(1473,131953476337776),(1474,1053962166686457949),(1475,986403777450582091),(1476,1121529913448792245),(1477,19109680885889549608608827686720192518),(1478,1080987068757123136),(1479,9150679559526753427634),(1480,1396179110363324454),(1481,70372502724646),(1482,157234122432526),(1483,8966144564797327704236),(1484,576527280542326840),(1485,1414189110826229789),(1486,8855491099955487432747),(1487,794671),(1488,1711429987989200925),(1489,1085473625417654417),(1491,837755302261776400),(1492,119858848432218),(1493,131956831289415),(1494,1117012566838542363),(1495,1116978477548707933),(1496,1080949679992873053),(1497,828761299496566904),(1498,133053860257906),(1499,128655813746794),(1500,119859720724570),(1501,120405113970713),(1502,7674638263315078430856),(1503,1090003058870198353),(1504,1080949681066614872),(1508,481917599077490726),(1509,4722911480553876947000),(1511,72846414577303797266989072),(1512,981886983817609243),(1515,157244793782331),(1516,576524531562012764),(1517,114857103151077851686330465),(1519,1080947480969617497),(1520,8855139796095882502232),(1521,702645111263797276),(1522,544998784414572632),(1523,136352395387000),(1524,990912327095394387),(1525,133053860503666),(1526,1116998822003974264),(1527,68917073689727917956006041),(1529,1540357531028578392),(1530,183632468434958),(1531,61149153238214233394747675620624130096),(1532,1504264404861067278),(1533,125903745441807),(1534,1711438234393354269),(1535,1053925883809448025),(1536,1892398),(1537,7158178974346951868550),(1538,1008908579233275962),(1539,1035911485299933273),(1540,1288161447306821744),(1541,8590417949),(1543,1116994972639297656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576581,get4 s2576581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113c20889ab1301 0xa7460780b30776 0x1b6c2c08697106e 0xc415b8269047a) (w 0x287c01d84e10c86 0x14da018ca1f1582 0x7fc01d83e10522 0x74c5f08ac48187)) (q (w 0x8d20adc03b039e 0x56c0d6c1f9035a 0x287c0188a490076 0x10046058b7e82b7) (w 0x44c38341ad835a 0x87641d89bb107a 0x211c5d781130d91 0x13cc508423392ca))) (q (q (w 0x13ce5ff83bb132e 0x1c1a27dcbcb0916 0x1c3a2c0c78d12fe 0x1bda321c79512fe) (w 0x1c02324c7871376 0x1a5e3248c0b1782 0x1654320884709dd 0x1b3e03e899689df)) (q (w 0x1b7c3ef825b11be 0x1a5c08984ef0d76 0x19b42458813102a 0x1654342887b1242) (w 0x2eec3e944ef9492 0x1a5e37487e10caa 0x1f9210ec21d0fb9 0x1a5c10e84ef0466)))) (q (q (q (w 0x8ce2ca86411492 0x265c12d807d0211 0x13be36a878f0d66 0x1aac38486cf04b5) (w 0x1a14336897f11be 0x96e42885910b2a 0x41c03ec07d1459 0x1b9c06584c1132e)) (q (w 0x13bc12d86a90d96 0x16442ca86850cda 0x122c40a881310a2 0x122c279887b1242) (w 0x47c2c08c090c86 0x1a442c88233022e 0xec26f859510a2 0x8ce0188a1f0186))) (q (q (w 0x265c46f84c100f9 0x122c03ec6bb0fbe 0x1654336821d17c2 0x4641e2807c843b) (w 0x122c2ca866d023a 0x1f41e287dc80fb 0x4740878119043a 0x1f841e28be080fb)) (q (w 0x474087811900fa 0x202c5ed880680fb 0x1654348807d0fca 0x137c119810f023a) (w 0xec2708a1f0076 0x56c15b407d943e 0x26ec383415b80fa 0x56c11e8bcb103e))))) (q (q (q (q (w 0x56e52486871492 0x2b1453b848b06d9 0x6cc0e981cf0536 0x63c09a421d856e) (w 0x1fa44b2898b05fe 0x125c24a87350f72 0x15245e5881f0a56 0x87411e8263161a)) (q (w 0x1654342866d16de 0x28643f2421d9492 0xec26f815b043a 0x1a5c524807d143e) (w 0xa7417f415b9492 0x6b2119c7e9043b 0xec03e82b7039e 0x6b60188a1f0186))) (q (q (w 0xbfc2b2818f148d 0x1ee43f487070ea6 0x125429585290e6a 0x15242a38bcb092e) (w 0x2dbc0d6823d04c6 0x96e2ca86910d0a 0x254439b83a507d9 0x1044546851f089e)) (q (w 0x201c26085650ac2 0x13ec603436d8f2a 0xdb40d6825b047a 0x1654348807d09be) (w 0x30c01d89a710e6 0x96e0ad8031143e 0x73c14d8bf71565 0x8ca1b6c2b70366)))) (q (q (q (w 0x265a119c263047a 0xeec5ff8453069e 0x8f4119848b1796 0x19b450f803b06da) (w 0x73c5f642338b2a 0x98c10e4497856e 0x1fe424b821d847a 0xec26f825b0466)) (q (w 0x56e0ad807d143e 0x63c40c84c517f9 0xbfc2a4852b0a52 0x6b411e8263125e) (w 0x165434886850e16 0x1ff43f887bf0e7a 0x287c01d84df1006 0x56c40586e9079a))) (q (q (w 0x73c14d8b82835b 0x1fc40d6821d056e 0x1f450f803b02b6 0xadc09e864c82b7) (w 0x238c1b641ad84d2 0x2e0c53c82a1159e 0x9a415b81cf035a 0x137c03e84e102b6)) (q (w 0xc450f80c30076 0x33408140319482 0x30e5a281b080fb 0x252a081c9930d89) (w 0x32c140415b9406 0x1e4c5cd8804835b 0x107434c421d8e1a 0x11645bc42338b46)))))) (q (q (q (q (q (w 0x29e41e28ac484b7 0x9a62c88c0884c7 0xa8640583c50fc1 0x1b2217fcc050f29) (w 0x297401d436d80ca 0x1e945f287a6892f 0x126c3a844ef8f42 0x126e16681ff07c2)) (q (w 0x7fc0c38683171d 0x13ce18d84e2830f 0x28643d28a5f0dd1 0x13ee01885950bea) (w 0x182c48b88ad0951 0x165447185f5064e 0x1b3436c86d7159e 0xf5441388230dc2))) (q (q (w 0xc427d83d9079e 0x57433a43278876 0x13cc205415d8162 0x1c2c3e9841101ca) (w 0x18044dd865512ca 0xf66193815d1432 0x25944c589691049 0x1f4c5f4867889e7)) (q (w 0x195422c84110e16 0x1ff440189651376 0x2864545880909be 0x2d6a1ecc3c507b2) (w 0x13ee166813314fa 0x10ec07280ed0871 0x5741e284fb030e 0xf6619383d90936)))) (q (q (q (w 0x245c29084e90ac1 0x12a441244398ffe 0x20544e483a30c16 0x2dbc21c848b1026) (w 0x2484129836306ce 0x2b1c4b286850d22 0x13bc2ca887b0166 0x65441243678062)) (q (w 0x107c2a185611032 0x1a1434882530842 0x1cf42ca80b313c2 0x202454587fd0f7e) (w 0x2c72059c03109de 0x2ca21cc4170d26 0x118a059c3c506ce 0xbb45ce831b01ce))) (q (q (w 0x18cc27984f10c02 0x1c2c3e981bb036a 0x245c45682a90822 0x14044b289bb0caa) (w 0x1fc43f787bf0e7a 0x15a42c985950bea 0x6ee110803b0f22 0x434039804b0111)) (q (w 0x6cc319860106be 0x10441a7870b0fa6 0x2b1c4dd8655122e 0x28643d281bb12ca) (w 0x2cc1ec83270062 0x2c6c01d404b878a 0x6ee12c8b0a8167 0xc6e055810d0179))))) (q (q (q (q (w 0x2f2193c30715a5 0x1d8a1b3c0c111f6 0xc43d4880b1612 0xa645d743d98096) (w 0x1fe42ca86411312 0xf640c1804b1016 0x1904595880a88c7 0x834008449b8b2a)) (q (w 0x71c0e48bbb04be 0xa3c0bf88250552 0x16542fa849b0fae 0x1ea440587f90442) (w 0x118c30381fd0062 0x20aa1ecc3d90096 0x12c1ec88510b22 0x104439d840a87b3))) (q (q (w 0x190430d83d91312 0x202c400859510a2 0x804495404b8096 0x12e4ed804a8403) (w 0x1b421ecc3c50ca9 0x14242838491012a 0x22b420f85210a86 0x1a1433e8663143a)) (q (w 0x21ec4d389650bea 0x8843e8859508b2 0x1f3c3e587ab04f6 0x1e643ea84d7078a) (w 0x12c018818707b2 0x5740dd86dc830f 0xf643cc872909b6 0x5760258031030e)))) (q (q (q (w 0x49c09482850e31 0xbbc1f98a13030f 0x2b420ddc3b7076a 0xbfc32a4285861a) (w 0x2cd401d43d98876 0x12a0aec15d07b2 0x20620aec15d09b6 0x22b42a18561032a)) (q (w 0x17d420f8521122e 0xca42ca86910d0a 0x1e641ecc83b12ca 0x1f3c39387ab0062) (w 0x13ca231c3c50faa 0xf1441d88ad16d6 0x21444e785950bea 0x1c9c3e587ab0937))) (q (q (w 0x12c277c7991582 0x18b20aec15d0062 0x10445a744f18146 0xf144f4840889e7) (w 0x118a0aec4f302ba 0x17ca231c3c50caa 0x3ac07686050e9e 0x26ec38444f381d2)) (q (w 0x10ec32485e902e6 0x31407384fb9582 0x175c09183d881cf 0x48e2f9871f0572) (w 0x39c09180e309f5 0x118c1e284f3018a 0x135c0ae804b0062 0x2db438d40e38096))))))) (q (q (q (q (q (q (w 0x2841cb41238c7e 0x5740ff89590e4a 0x6ea1cbc68301c6 0x3145b98123006a) (w 0x13bc4b2883b1112 0xec43d882f16de 0x21145cc4123878a 0x264050851b0a3e)) (q (w 0x136c3418123013e 0x38c0ae804b0062 0x27c5394123872e 0x100c1e289de813f) (w 0x48c341815d12b2 0xae424d41bb81c6 0x39c0c3871f0b82 0x57409183c5018a))) (q (q (w 0x6ec01d80310096 0x5740718683013e 0x12a04fc04b09b6 0x261204fc09f09ae) (w 0xe2c5c540e388b2 0x48e26b880681cf 0xa3a0aeca7d1539 0xeec52a41878306)) (q (w 0xc64076840a8377 0xb541c88a608573 0x4f413b88e08717 0x1ddc4748764872f) (w 0xadc47588f087b3 0xe2e496838a8807 0xb1c162801313d9 0x126e482876688c7)))) (q (q (q (w 0x13be2b5856d1015 0x13ce46f80650d71 0x3641fd44fb9346 0x33c2fb43fb92b6) (w 0x15b44e8451b861a 0x151e0a588968a57 0x265a1fdc3fb10b1 0xd743528bd90a76)) (q (w 0x17061bb84528a93 0x1e922fbcadd1269 0x245a303c56d0ae2 0x2cb43f0462d8396) (w 0x190e260890c8c67 0x25c2324c35d0fa5 0xddc4ec464d861a 0x19d644381048cab))) (q (q (w 0x1a1e2bc857d0f49 0x1702349c1d909fd 0x1a1c22045c1823e 0x1a5e4f885628d0f) (w 0x1ad418680670699 0x15c43cc46998f46 0x200c5b287108d53 0x26fa368c0650d9f)) (q (w 0x4ba36cc4c10ada 0x104429546e18306 0x1ff40a587788e23 0x1ca62b78b568e37) (w 0x1e8a39bc1c3034d 0x8da39dc6f90de6 0x18445a474f8432 0x1a741a6835500b6))))) (q (q (q (q (w 0x19d202dc2e5061a 0xeec4464061819a 0x1d4e2b887a68d3b 0x6ac2e288730439) (w 0x1dec3c9814b02e6 0xadc156826b0526 0x135c40286db176a 0x1d8403884d90ffe)) (q (w 0x164428741ab89b6 0x1e4c10e80cb0bde 0x774363421d8e1a 0x135c5da81ab043a) (w 0x6ae5f584db0ec2 0x47c08b821d0d8d 0x1d8426b8beb0356 0xebc2a941ab89b6))) (q (q (w 0x6ae0d58752843b 0x2332156c2c716cd 0xb1e03885710c62 0x18ba1d7c99d0a29) (w 0x185c1a547539692 0x1dcc03382e5044e 0xde44a086bf0fd2 0x12041cb4617869e)) (q (w 0x135427f439788ea 0x4c413b82b5121e 0x11441cb89270572 0x153c10986250c2e) (w 0x9de0f083e7047a 0xed215ac5710ecd 0xa4c10242b9910a 0x1e82102c2151766)))) (q (q (q (w 0x23241d943978ae2 0x12042b886308903 0x81415a83970296 0x14e413b85530912) (w 0x1d4c1d942058776 0xeca13bc5710c62 0xb942c043b38d3e 0x18bc1da4481909a)) (q (w 0xcf418383b30902 0x45c1b98071033a 0x2504493844d09ea 0x9dc13588e10aa6) (w 0xe4102867703f2 0xc9405184d909b6 0xebc1bf899d0a2e 0x7e61f183bb055a))) (q (q (w 0x1e5a102c5710f3d 0x226c1db42778ae2 0x28ac5bd433d8296 0x1a4a1d7c3bb0012) (w 0x28ac56543b389aa 0x136c01c83b30a62 0xebc4a08927058e 0xeec26c84db0072)) (q (w 0x7e42a5847707c6 0xc942988b968073 0x1c403e860483f3 0x1ef43d68117069e) (w 0xec004800f0026 0x28cc440844f0896 0xe456e84d709b6 0x2b7413b894080fb)))))) (q (q (q (q (q (w 0xe4225807d0072 0xe41ee844a8073 0x14bc1ee855109ee 0x1a6201cc1ab0072) (w 0x2c9c3bf407d8ae2 0x15c439d42c78f46 0x135c26d803b00e2 0x8144a986a90822)) (q (w 0x1f21d7c03904ee 0xb9452e85a710d6 0x136426d83970076 0xebc19c811509ae) (w 0x1f6354803908a6 0xb1a0edc1db172d 0x164c4e5849903c2 0x1a6419e861d056a))) (q (q (w 0x6cc2b881db16c2 0x14c42a5854d09fe 0x136c192803b05ca 0x1aa410284d7133a) (w 0xf7426c83970776 0x1f4493833b0356 0x1f601c820504ee 0x111c4a0852f0de1)) (q (w 0x9dc01c81ab00fa 0x222c1dc407d840a 0xad60cf84fe83b7 0x14c42b885fd0332) (w 0xf8c1ba84a10aa2 0x9dc102807d125a 0x21ba03ec0390356 0x1f425085570562)))) (q (q (q (w 0x4fc149887e858f 0x2b74217892d1226 0x1bcc37b433b95fe 0x1f421d7c7850f1e) (w 0xdfc14183fb02e6 0x7842d1851d10e6 0xebc55d8ab71572 0x7e414e829300e2)) (q (w 0x136c391803b0676 0x2b7416384d7133a 0x6ac01c807d0822 0x15344a78b9683f3) (w 0x267419284770a62 0x11241ee81ab00fa 0xdca163c03903f2 0x1474298854d129e))) (q (q (w 0xf8c49182c5055a 0xae452c42ad8892 0x8f4135837f03c2 0x238446b851709fe) (w 0x4f423b847308ea 0x111c163899d055a 0xe403e81f90776 0x2fec19e40398356)) (q (w 0xb943b981b303ba 0x11d43f486af09fe 0xad20d5c13d08e6 0x7e60ec894f0a9e) (w 0x9c436d84f90439 0x6ac49181f9027e 0xeec1f18449088e 0xec01c850109b2))))) (q (q (q (q (w 0x20b452e41ab89b6 0x2dec172845908fa 0x24b424480090f7a 0x6ac56e88bb1186) (w 0xe428084d909ae 0x29820d5c4db0076 0x112c16a84f70ce2 0x220426b8add1466)) (q (w 0x87615984fe83f3 0xab61ec89011701 0xa4c14882e51595 0x3144ab89cb055a) (w 0x22241da837f0662 0x4242d185a510e6 0x1a7c1db42ad8076 0x1c410e854f055a))) (q (q (w 0xb5c1b785d1022e 0x176c18383330632 0x7e41dd83dd080a 0x136426d803b0356) (w 0x6ae01c850109ae 0x87617280670679 0x82a156c92d0895 0x127419b89cb042e)) (q (w 0x76c08442b584d6 0xb1e45383b883b7 0xe428084db0569 0xeec26c8bf2856b) (w 0x2224480876d056a 0x25fc2d185a510e6 0x45c01c8ab70dfe 0x20a456442b58356)))) (q (q (q (w 0x18543834319820a 0x22241dc838705ca 0xc642d185a5117e 0x45c01c838709b2) (w 0x6ac15a87848667 0xe1c24942b58666 0xa445d48b7f0d5a 0xa4c01c81ab022e)) (q (w 0x15b45c142b5856a 0x157219bc2710667 0x1b1c40487ff1512 0xcf60328bf88677) (w 0xd6c1e0892113a9 0x232c46685a506aa 0x19422c82e50212 0x200c37486c50ffa))) (q (q (w 0xcec2b687bf0fde 0x47c29c84e109be 0x103a1b7c11d056a 0x14743e986a312ae) (w 0x134c1bf805b060e 0xd6c444886b0772 0x42446585a50b4e 0x1b143fe806505ca)) (q (w 0x15b439e87ef1006 0x45c1f084e109be 0x16e1b782b5023e 0x1c2c36286d10fa5) (w 0xf5c305436f8ada 0x2b5460043b387a2 0x99c527855487a3 0xd4420a844287af)))))))) (q (q (q (q (q (q (q (w 0x3b44ee81b087b3 0x104450843fb8306 0x111e0748298880b 0x18c240cb250211) (w 0xe7c04988f28927 0x12760b081a48933 0x1152019c3030065 0x26e40af44a192f6)) (q (w 0x1356569803a82bf 0x2360cc819d0119 0x1d3227ac0650d89 0x18c4466807109b6) (w 0x181c1dd857109b2 0x152e2b887a289f3 0xd3c1c3858f1035 0x7e4225851f0d52))) (q (q (w 0x140410288bb0aa2 0xe5c22c82e509f2 0x1f426b854b09b2 0x7e651c88c10c0e) (w 0x104449686590d51 0x7e424484f70896 0x230c1cb854b08b2 0x81413b84d909ae)) (q (w 0x2304303807d0a02 0x24e203ec4f91472 0x2ad20fcc065118a 0x7ac2fd42058432) (w 0x1d6c24d42778296 0xae60f582b8872f 0x21ac1da83090691 0x169c17382df1112)))) (q (q (q (w 0x19408481f90b4a 0xc261c383b883f3 0xc665eb83190f09 0xed224dc1e1044d) (w 0xf8c30144f7879a 0xffc1898b7089f3 0xb7c45f841b0832 0x184c4d3873f05ce)) (q (w 0x11a433c42df861a 0x4ac259431388de 0xaec16f441b824e 0x106c1c386130626) (w 0xb7e18689a70cc6 0x1aaa189c1eb12cd 0xee220dc11f1272 0x152e1ff810b068a))) (q (q (w 0x25d22a6c07d1049 0x254c1ef454f926e 0x1f4428458f8596 0x17ee10c874a8ba3) (w 0x26b2303c2711711 0x147c30bc4c10ada 0x19661ae891c8c4b 0x1952104c0a30411)) (q (w 0x4442c743e587ca 0x153e186854e8b1f 0x11a32ac07d0e85 0x11e16d892d074a) (w 0x19c61de83c30c15 0x1df42b9890b0ee9 0xd641a9860a8d27 0x1a7e2b78afc8d33))))) (q (q (q (q (w 0x24b2351c9850ed9 0xda4458437586ea 0x47c27a436986ca 0x2240ce8b8289eb) (w 0x1b143af81d30db6 0x13d402c806500e2 0x2612044c34f00fa 0x16bc2bf845d02ea)) (q (w 0x1aa61f184ee89eb 0xe041c484f51161 0x199444483b50d2a 0x18dc31a88030ebe) (w 0x1ff41fe84dd09c2 0xb9c17782e5067e 0x13d63f7873d0f7e 0x1fc43e0843709dd))) (q (q (w 0x1f04354892c8c6b 0xc8427a46378fe2 0x1f04354869d05b6 0x1f4c1dd84110fe2) (w 0x12e431a863716ca 0x1f841a7845308a2 0x13d64a7807c8973 0x1d7a079c07f01e5)) (q (w 0x200c269817509c2 0x3dc20e87d311ba 0xeec49383b506fe 0xd3c3f887c10896) (w 0x1242d180430b3e 0x169c43585a51112 0x3da021c0c9020e 0x167c27780430822)))) (q (q (q (w 0x1b1402481070b46 0x1c2c0648089023e 0x1f8403e84b9022e 0xbd417788cc8087) (w 0x112c1dd80ba8093 0x3de1e080ba8193 0x3d621280a901e9 0x47437481170e16)) (q (w 0x22408385a30b3e 0x24b4064417580fa 0x18542ab87d3093e 0x2e41dd83b1047a) (w 0x3cc3f887c10176 0xb9c269857f014e 0x1cf43df88b10c32 0x47c362834f0fde))) (q (q (w 0x47437481170e16 0x168c45f859f0086 0x169c43585a50b36 0x5d403e8089020e) (w 0xd543f084b909de 0x47c36280890092 0x10e03e87e10972 0x29e14982911705)) (q (w 0x2e608f83550d89 0x2a407b807f01f1 0xb9c549860b084a 0x167c2cd886b069a) (w 0x4242d185a50b4e 0x1fbc39e87bf0092 0x474374811f0d8a 0x10c04480b90e16)))))) (q (q (q (q (q (w 0x1f43f084b9022e 0x45c053828c8087 0x12603e87e10972 0x223416383c10c3d) (w 0x1fbc3df83ef067e 0x140417683230dd2 0x2a608b833880ff 0x1c2c0548a0500fd)) (q (w 0x167c08e86e9022e 0x1f404481070b46 0xf8c1a7844b0822 0x127c0a887fc80ff) (w 0xc544a1833f0912 0xf8c168832307de 0x45c03f83391012 0x41c2d289210086))) (q (q (w 0x1f425c80890092 0x13bc1f1834f0896 0xab41b7407f8fc2 0x193c0b1845f094e) (w 0xf0416485ab0cba 0x1fbc3df888d0776 0x14043f087f10f82 0x58a054c7fd0a72)) (q (w 0xb2418a865d08b2 0x223416383c1070e 0xd6c19f80a91012 0x45c1a787ef0f7e) (w 0x474374811f0d8a 0x10c19184ef0a72 0x12408385a51242 0x1f8403e84b90112)))) (q (q (q (w 0x1b3a054c7fd00fe 0x2e638583ef09ba 0xeec05c82ad0fa5 0x1f843f887c1111a) (w 0xd3c03f80a9067e 0x2240248043022e 0x1fe3f0807d0972 0x1efc1ad80f50b65)) (q (w 0x168c2cf870b0fde 0x1b143078089020e 0x4743748117023e 0x12e402480430646) (w 0x2a5a054c7e100fa 0x22341dd844b0822 0xcfc08385a30b3e 0x10c0448049069e))) (q (q (w 0x45c38580a900fe 0x1f425c811f0d8a 0x1d3c5c140438fc2 0x8da024c7f1150e) (w 0x1e9403e8289160e 0x281a03fc0490526 0x8f411b81e115e2 0x15a433e85ff0552)) (q (w 0x1fc4a684df10f6 0xa4c0cb807d0f4a 0x13ba024c1570092 0x8e203fc07d04d6) (w 0x1f415440898092 0x9ac01840a98f4a 0x8f42ca85f50152 0x13bc018407f80fe))))) (q (q (q (q (w 0x12602486730153 0x8f402486550f49 0x9945c140498112 0x29c03e898e8113) (w 0x281a05cc28f018a 0x1f426f887b0cfa 0x7fc0f084e10152 0xa1c11a40b98172)) (q (w 0x2e603f80b9035e 0x26cc49083bb1229 0x2ee172845910f6 0x7fc2fc868b0a39) (w 0xf843fe80bb1012 0x2e403f804909c2 0x32626f807d1006 0x3ce538821f1705))) (q (q (w 0x1243e089eb046a 0x3d603f80b90526 0x7d41f482870361 0x140138023046a) (w 0x1243f887c101ea 0x269a011c0c900fe 0x1f406140c980fa 0x1fc454382930332)) (q (w 0x1fc11a80230306 0x8c03981028187 0x8cc08240f580fa 0x3943e9870b01ef) (w 0xa3c1fd8803018a 0x8c4011818309be 0x8e07a80c30092 0x1fc011819901e5)))) (q (q (q (w 0x3ca011c0c30172 0x2e406180230526 0x1074384402380fe 0x1f4c06c87908093) (w 0x2e619684cc80ff 0xada061c83f0b39 0x2c12072c26b025a 0x220c5a540f383d6)) (q (w 0x1f449e898f10aa 0x65405c40f5854a 0x202401c880c8173 0x1ada07cc56d0ad6) (w 0x40e00580eb0316 0x2492096c2471125 0x2f605e80c10606 0x3063148a4b010d))) (q (q (w 0x2d420a8c29306e5 0xc045524163845e 0x7fc556860305a2 0x116423d417583ea) (w 0x2d62ac80b48317 0x8ce05a8b9f0e59 0x8cc132c07d143d 0x2ea119c1fd1156)) (q (w 0x13842eb815100fa 0x7d411984df0c7e 0x19ac0ff85f3045e 0x1f42c140bb83fa) (w 0x8ce40781a682a3 0x1f72156c729143d 0xe942aa42c991a2 0xed2168c3a90732))))))) (q (q (q (q (q (q (w 0x21ec444896514d2 0x25cc08a8b3a85db 0x66400342f592a6 0x7d411780bb11c2) (w 0x130441287a28607 0x1f44bb431580fa 0x1f418a84ec8673 0x20141c387d0862b)) (q (w 0xd041a184b10772 0x160c0d886b702d6 0x198c4c788df018a 0x1f443d88890192) (w 0xc2219fc07d09d6 0x1fec3e8830985ca 0x31427086b706ab 0x1e8c0e181050076))) (q (q (w 0x222419f84c1100a 0xc542b4887b109a 0x1d7a18ac33900fa 0x58c03e8023143e) (w 0x58c5378231062a 0x12240fe80bb05a2 0x7d411781ff155a 0x137c0a840bb8606)) (q (w 0x54205dc1630176 0x2ec0a8c16309b6 0x58e5ef87e08177 0x54411784e102e9) (w 0xaac3d241758076 0x8be132817483eb 0x5460a882ad02e9 0x2ec00180b5045d)))) (q (q (q (w 0x1f8205ac15103fa 0x2d7205dc35f1446 0x54629c826b13f2 0xd2a0bacadd1601) (w 0x194358422f86c2 0x99618389708463 0xab608f81d3056d 0xb4617782f309d5)) (q (w 0xc0e51d81e11609 0xc5657f8a170c0d 0x272a19cc56b14f1 0x231c018433f89b2) (w 0x2d605a82388697 0x2f9a1adc26b1476 0x944a243618ad6 0x81454288b6804b))) (q (q (w 0x8640ff894d032e 0x4cc1628958840b 0x81411b436f825e 0x62c3d3420583fe) (w 0x62e03e87a30f42 0x8d21d4c3c50881 0xad403e40b5816a 0xcde19b807c856b)) (q (w 0x27020d5c1ab00f9 0x15d404f43b18ade 0xf062b78438813f 0x1f21fdc41d0a35) (w 0x49c0bd405b80b6 0xd861b0807c82f7 0x212a212c56f1375 0x15ec1e844398ae6))))) (q (q (q (q (w 0x11ee15f849887a3 0x7d2073c2bf01cd 0x15f442441f580fa 0x127e2ba85488933) (w 0x27a19bc33709dd 0x15cc5e5409f8a72 0x134e2b889bc8973 0x76a275c5791431)) (q (w 0x1940ed451b85ca 0x3b40c341db85ca 0x15262b58030830f 0x241c4ae455997ce) (w 0x152438785590f2a 0x136c1a5842f0076 0x13bc26b803109de 0x6ec46645498062))) (q (q (w 0x200403282e50aba 0xc4277854909b2 0x6ee1a5811f0d92 0x254422784d7008d) (w 0x13bc0dd844d05aa 0x1f1c3fc85490062 0x11e018856b0696 0x1aaa0ddc1170835)) (q (w 0x3340dd42d5913a 0xb542b489d3109a 0x47c08b804709e6 0x1d1c3eb41bb8696) (w 0xb5638786c9100e 0x1f5a20dc56b120d 0x15ac364444d8ad6 0x15ac26b82d489e7)))) (q (q (q (w 0x6ec02384ef022e 0x13ba0ddc34b023e 0x1c416ac03b09b6 0x156603280148a93) (w 0x7a2a4c5490061 0x28ba00fc19d033e 0x7640cf829d11ce 0x15d62b587948ae3)) (q (w 0x1c3a1fec5bf07f9 0x15e622680cf0ad6 0xa0c0b984d70091 0xd241fe861d0b26) (w 0x11342b8834f0a92 0x15e426d803b0696 0xa7401882930aea 0x48a024c0470376))) (q (q (w 0x1134024830d0ad6 0x215a024c0470062 0x6cc2a48b330282 0xce456081bb0db6) (w 0x1241b085750af2 0x17a2018c0470062 0xa6c56081730672 0x2acc06c80490062)) (q (w 0xa6c5d4840109ae 0xa5402480470062 0x128a018c0a90062 0x5440184047843e) (w 0x87c5388b548093 0x28243fe40a99666 0x54649c86c48247 0x101c3e941bb823e)))))) (q (q (q (q (q (w 0x2a8c04c84f103f2 0xc413583bb0892 0x47c362873d0fde 0x10c0ab81228133) (w 0x12144e541238ade 0x9c04c85570246 0xc0c0d681e1046e 0xd2418380a70f22)) (q (w 0x168c2d3887310d6 0x10c36280650376 0x9ac394856f023e 0x172a013c56d0062) (w 0xec03881a904d2 0x2ccc10f814114e2 0x39415b81b310ee 0x9ac078856d004e))) (q (q (w 0x15b438540278062 0x13d4024829b0133 0x396013803104d6 0x15b438581170e51) (w 0x122013c02701ca 0x9ac15b81990152 0x29c401d88990062 0x1245998141043e)) (q (w 0x9ac15b81b30332 0x264a054c0270062 0x302c35940e5804e 0x47c01380e50d56) (w 0x122054c0a9022e 0x2a4072c2910526 0x48e01385828153 0x285c2a9415789be)))) (q (q (q (w 0x9ac1d6821707ae 0xc451d812309c2 0x55c17c8a648377 0x9ac29c89f914de) (w 0x13840dd831506b6 0x29920abc0310246 0x4fa0fcc03106b6 0x44c302413f839e)) (q (w 0xadc0fc869b00ee 0x18fc1ae84c1027e 0x137c5ad872d0c02 0x26c0dd831502ae) (w 0xc41358a3b0472 0x1de09180a909c2 0x26e018826b15c5 0xd7409fc4c10d35))) (q (q (w 0x1cb4300863f0c0a 0xc54024829d0136 0x1a0c03b81550062 0x1de09180a909c2) (w 0x138403b80470759 0x137c018826b0246 0x1a7c5f140778246 0x26345fc409b9076)) (q (w 0x1aec3ee806502af 0x6ee05480270fc2 0xc4135829b0759 0x7e418a804883f3) (w 0xc409f8707053a 0x9c0dd835f02ae 0x55c3fd413f80ca 0x137c0328027027e))))) (q (q (q (q (w 0x4fe0138a1f0076 0x19409f886d0ff9 0x4fe01381bb06be 0x265c41d84891535) (w 0x6ec1af86c30062 0xec26f86c5004e 0x4fe09f8027143e 0xcc04382fb07d5)) (q (w 0x14bc02680c11486 0x128c10f83ad0092 0x1dc03980030152 0x9ac0e982b70232) (w 0x9c2c1813f0062 0x9c2708122804f 0x9c135833e804f 0x135c01340338062))) (q (q (w 0x1f7c5e48786809b 0x2e7c0d0803303c2 0xce02680e50282 0x2c9c026c91f0bdd) (w 0x1e1c51d81e100ef 0x2e7c019803101ca 0xcc26b87de8067 0x9c5608027173e)) (q (w 0x21e26d80268067 0x122054c11f11c9 0x9ac15b819915be 0xea024c0270062) (w 0x9ac054808706d6 0xcc0248117056a 0x2d42019c031004e 0xce019803104d6)))) (q (q (q (w 0xcc26c80871395 0x9e018826b004e 0x7ca018c0cd0de9 0x9244b64033841e) (w 0x1f445487428093 0x102c4ff840e810f 0xf6c12a8a7a8183 0xd743c840e587a6)) (q (w 0x14c432980288247 0x1f44d987a08053 0x11141ab8ae0827f 0x6542c241578882) (w 0xaa40b285651266 0x6440bd41bb8556 0x7e6140827f007a 0x18ea11cc0e914b5))) (q (q (w 0xddc17a4255865a 0x13f43014269886e 0x1304171426b85fa 0xb8e55b8bd08553) (w 0x1f5a085c5910215 0x115217cc7cf16f2 0x1bc45a4303869e 0xcfe5bb876c862b)) (q (w 0x1e9403e880f0e91 0xbe455e87d08697 0x1c408585d085f3 0xd5e15a80988217) (w 0x96437a80270df1 0x53c241435b849e 0xd6c365435f85d6 0xc8c19584ac86b7))))))))) (q (q (q (q (q (q (q (q (w 0x17d411182a68647 0x5cc2ca805313f6 0xeb62b789be86d7 0xf4e3c784590f19) (w 0x213a1ebc9c30eed 0x12ac2f843db82e6 0x26341a6854710f6 0x26441a643eb85ca)) (q (w 0x10de1f2892c87fb 0x261401e82e911e5 0xc8c177838d070a 0x1cfc22c8839069a) (w 0x1994435830d112a 0xc8e428863912ea 0x1f843ef82c912e1 0xe3603f8104870b))) (q (q (w 0x2bcc050809d0409 0xea04ec1ff12b2 0x13a4269407580ea 0x1a92050c9170e26) (w 0x56a102c41f079e 0x116a0adc25304ae 0x13042658843041e 0x5a424a898b0ac2)) (q (w 0x1bbc38189c90a86 0x1a1420f85210df6 0x21ec33e85950d22 0x93437a41698ae6) (w 0x158437c84cb004e 0x5a41ea8ae102b6 0x1bbc38185950d22 0x107c29085730df6)))) (q (q (q (w 0xf144b1870e82b7 0x56e380870f02b6 0x56c0b4c9e10e1d 0x1aac5a086f882b7) (w 0x9362b9811b023a 0x94c37f84191085 0x25ec4b185431452 0x1584384844f0776)) (q (w 0x1bbc37e87050c2e 0x1a1420885010df6 0x9342b985950d22 0x1c3c290815b02d2) (w 0x106451486fe8893 0x1bbc26088430e12 0x150c12185610df6 0x113c1dd897b12c6))) (q (q (w 0x104428086fd0e0a 0x15cc2ca86910d0a 0x9c37a8521049a 0x5a40ad84490df2) (w 0xf34365415b8e1e 0x1c3c0ad835b12c6 0x216c4278b2282b7 0x151c22e416982e6)) (q (w 0x161409a85af0a46 0x24640b481b9037e 0xe1c15c416982e6 0x1b0c0e587a2849b) (w 0xa6c14e80108573 0x4ac4c2873886b7 0x1744414449824e 0x191222dc109020a))))) (q (q (q (q (w 0x120e27384e915ce 0x1cfa242c0630b91 0x249a1c0c4190702 0x1f8a20cc44f12c2) (w 0x1d82251c56f01f2 0x24b41ef44ab973e 0x3e450f42cb8596 0xf7e3b084ab0fc6)) (q (w 0x2c4c2168b1f1259 0x17fc15587a68957 0x1baa155c07d0ad2 0x34c4c744d3961e) (w 0x13f626f83de89d3 0x8da298c35d0d3d 0xe242a5423784da 0x185c10887428713))) (q (q (w 0x18942a842118952 0x265c41d84890776 0x185a2a4c56f100a 0x265c2a4880d0a76) (w 0x13f42b7883b100a 0x152626d83de8a77 0x14ee29d854b9012 0x2efa2b8c4e107bd)) (q (w 0x14ee29d83df09b6 0x1b1c2b8855d0ffd 0xd3c29d87e3023e 0x15c44da87fe8abb) (w 0x136c40445738946 0x15cc22784111422 0x157425185950d22 0x201429d87e307be)))) (q (q (q (w 0x92412285b68abb 0x15943a1839b098e 0x104416d89330ac6 0x1fcc3a0844f128e) (w 0x14ec3f187c50fea 0x1a442fa87a7100a 0x133a2b2c07d0b2a 0x15c43ff85650776)) (q (w 0x157403e8851139e 0x46c56b86ea899f 0x17d429d87e30acb 0x264c36345798b2a) (w 0x1e9c26785790af7 0x1baa267c55d00fa 0x15dc123880d07ce 0x1f429d87e312f2))) (q (q (w 0x128c4e8455d854a 0x1f8c22584a38822 0x202426788050a76 0x128c40245778a92) (w 0xcea251c5491012 0x11442a48571023e 0x14ec3f184cf0946 0x72c2b286c68677)) (q (w 0x1e9c2ca855d0bea 0x128c228833b00fa 0x133c29d87e30aee 0x134a19dc5491012) (w 0xcec29d87e307ca 0xf945a086c687cb 0x17042bd43e58a96 0x93c25c83bb0947)))))) (q (q (q (q (q (w 0x15c43ff853b0fc6 0x133e1f287a70676 0x1e9a269c11d17dd 0x1f8c19d83e50946) (w 0x133c40644a38a76 0x1bac1ef84db1012 0xb3c1f287a709a6 0x1f1429d87e30676)) (q (w 0x249c25143e58fea 0x1f8c19d82cf07ca 0xf963fa87c50a76 0xd3c4cb899b0bc5) (w 0xf7c26d880907ca 0x3e419d88050ae2 0x3e627e853b0fc6 0xaaa19dc24f0971))) (q (q (w 0xaae07c877b004e 0x113a1f2c4050895 0xf943f144a3885e 0x165434885730a76) (w 0x9c2a4880900fa 0x137c40280f90ef6 0x109c50843e587be 0x2184246870d0c16)) (q (w 0xd3c1b889970736 0x1b1c402821107ca 0x1a4415581cb09be 0x15cc2a488090b2a) (w 0x1dec013807d0f4e 0x1f8c2b887ff01f2 0x1fd43e283df0a76 0x3e63a087c30fe6)))) (q (q (q (w 0x25c418384050815 0xe6e1dd89c68557 0x10241efc4110e61 0x41427b80c506fe) (w 0x2144348884d139e 0xe6c3b685950ad2 0x148430b439b804e 0x10164c6881a87cb)) (q (w 0x1b5c03e83970e85 0x12e622c864c884f 0x104e20984151161 0x7ac0f181e902d1) (w 0x25d402985cd0cca 0x1c416340538ad2 0x1fec1c382e501b2 0xad425587d109b2))) (q (q (w 0x1f7c3f687bd0072 0x106c0b4c8030ade 0x2aca163c1a10f1e 0x1f416382930522) (w 0x15bc3c342c78ada 0x106e1638173082b 0xce2267c56b0f8d 0xa4403e44d3827a)) (q (w 0x1f4149833889fb 0x30e06185dc8a77 0x2b2c0a584590452 0xa4c38b84d90a93) (w 0x152e03e80270072 0x152c2aec2930665 0x13f4163823d0a76 0x874565453b80fa))))) (q (q (q (q (w 0x2a452c801509b2 0x9c27e83bb0666 0x14ec15b81b309ea 0x152438b421d80fa) (w 0x1f4013823d04e2 0x159c18188708a77 0x26dc00a8acb00ce 0xadc05481b30522)) (q (w 0x1f414980270a76 0xd8426c80390a02 0x157210ec21d058e 0x1b12181c07d09fa) (w 0x15b43bc44fd8ada 0xc0a2a4c07d004e 0x7432d421d843a 0x17c015835f05d6))) (q (q (w 0x7b4054816f0d66 0x8ac11e82410496 0x1e2403e80c30452 0x760a581730f02) (w 0x1154033834f10e1 0x2e8c0d985670d66 0x1b54433827507ce 0xe4280807d003a)) (q (w 0xf4c0b9878d0aea 0x15b43c8803909b2 0x9c10e8ac30aea 0x76163817300fa) (w 0xae148856f1589 0x106c02fc07d0526 0x1f0200ec01d0153 0x15b43f740c38ada)))) (q (q (q (w 0xc0c2b68b9c843b 0x106c15a85748483 0x90400e82c702e6 0x48415a83608497) (w 0x1f41258241052a 0x1ee05b801d00f6 0xaa090c56f0fb9 0x904149801d056a)) (q (w 0x15ac376402b80fa 0xac03e88c7023a 0xae125801d00f6 0x2a408f82b509e5) (w 0x90400e807d0056 0xae2b5877c803b 0x1f7a03dc56f0edd 0x207453540a98ade))) (q (q (w 0x9c03d4241909e 0x2524120407b80fa 0xb1e23b8b748497 0xbae15a849309e5) (w 0x536240895f0299 0x1f408b811f06ae 0x15b43fe435f89de 0x26446b835a86c3)) (q (w 0x9c41a814d0146 0x20a0a6c1e100fa 0x14005886700f2 0x67441a835f029a) (w 0x1f401383330526 0x13bc10a81e10342 0x1574103408380e2 0x85403e80270106))))))) (q (q (q (q (q (q (w 0x6641994083803a 0x182041c2150106 0x2b2c5d4823d0296 0xadc0d589b716fe) (w 0x81c26c82950526 0x9c15a80390a02 0x186041821500fa 0xa4c2ba804d04fd)) (q (w 0x78400e807d0672 0xaa026c061042a 0x2b2a015c07d004e 0xb1c01c84d90496) (w 0x66452c83391566 0x9c02681b3055e 0x20c10a801d00fa 0x52c26c8120809b))) (q (q (w 0x17a030c07b1206 0x18420a405f809a 0x2a40f0807100be 0x1360268729009a) (w 0x1634427864713f9 0x9fc2f685eb10fa 0x17e0a5807d03d6 0x1860a580710b91)) (q (w 0x7403d84d90242 0x17c29a80f880f7 0x1a0c026801d0056 0xfec3b6408388f2) (w 0x1dac4ca84ab0dea 0xe40b4805f0ee6 0x139400e80270106 0x17e03e82b100f6)))) (q (q (q (w 0xa742328067075d 0x1e2c35984ab0802 0x86402f85750f06 0x17e03d807d0562) (w 0x13cc041c14b0909 0xada054c2b50056 0x1ec054807d00be 0x20c00a405f803a)) (q (w 0xa441498027136e 0x17e03e801d00be 0x2b2a041c56b1001 0x1f4149829109b2) (w 0xad436d807c8153 0x1c1c14e8aca8243 0x12ac3e7812107f6 0x1fa43c687bb0ff6))) (q (q (w 0x7403e82b509b2 0x48603d805f0152 0x48402f84d90105 0x136429d82b680bf) (w 0x47c19c8ab30072 0x1b6a090c07b00fa 0x12920a6c07d023e 0x13fc18284d910ce)) (q (w 0x4840cf801f011a 0x5341bc807d023e 0x1c1a00fc07b00be 0x1fec3c6829b07f6) (w 0x7400f81d91596 0xa4402fc07d09b2 0x1eec3f484ab11de 0x6cc17581d91596))))) (q (q (q (q (w 0x9c03d84d9003a 0x23603e801f03ba 0xa6c3b283fb0de9 0x296425588ef0522) (w 0x52c3b9876b0eee 0x7740d982eb011a 0x1ec26c801d003e 0x1a8a046c07d004e)) (q (w 0x1dac3bb83d70956 0xe403e80270ee6 0x5a4148878e8243 0x2ea20a6c07d1566) (w 0x1f40d58291130a 0x676533807c82d3 0x674200855b04ed 0x904257848902d2))) (q (q (w 0x1714331803908b2 0x2a402f4039834a 0x1eec3f484ab0f9e 0x198c090814d0072) (w 0x136404681a50b8a 0x6cc17581d909ca 0x1f400f81dd00f6 0x15ac4034039803a)) (q (w 0x236186843e80bf 0x3e2054cbf508a1 0xdfc22c81218a3a 0x114c1dd85330b3a) (w 0x23422680a906ea 0x2224490861b00ce 0x20c42785c70b96 0x6cc175804d0d06)))) (q (q (q (w 0xac267801d00f6 0x77427981d909a6 0xe402f807d003e 0x2c64082401f89b2) (w 0xe61c580f88057 0x1722026c56d1005 0x29c03e405f803a 0x7ac0f4896e80f7)) (q (w 0x524092807b0f22 0xc443df85490296 0x9fc05387908107 0x1f425884af0106) (w 0x198c439804d003a 0x7c03d4083803e 0x16bc01f867e80f7 0x9fc2c2893d03d6))) (q (q (w 0x1ec3c88a010506 0x743df8083098e 0x50c092804d043a 0x7c2a4814b0292) (w 0x762b6866310e6 0x7600e85a314b9 0x48200fc56d0fa5 0x1ee1bf84570a0a)) (q (w 0x76038801d00bd 0x23a202fc06309f9 0xa6c199406381f6 0xcca041c07d03ae) (w 0x1e42046c13d0276 0x135c06140a78ada 0x161c56c40a9803a 0x52406e80db02da)))))) (q (q (q (q (q (w 0x8ac140827f13ee 0xb042f0859311ee 0x19bc31786270256 0x30e0f5824d0d2a) (w 0x33c04c808303bd 0x20e03e82b709ea 0x684041851111d9 0x20e2a480c30776)) (q (w 0x89c2ec88730625 0x15240f58083047a 0x167403d83b88107 0x177c0f0883f139e) (w 0xb9411488bd0bba 0x36426e83610296 0x7400f8549047a 0xf8c230860280f7))) (q (q (w 0x1f43038aff0052 0x3e403d84f50666 0x7e00f801d0106 0x7e00f8303014d) (w 0xedc0338a530c55 0xeec1a782e509fa 0x1f422784510832 0xb9403388ca8053)) (q (w 0x170459084fd069e 0xa4496842d07c6 0x7c26e808d06c2 0x135c054801d00fa) (w 0x137400e401f803a 0x5f402083488053 0x198423f845f03d6 0x16642c585bd0ca2)))) (q (q (q (w 0x21ac1158229041e 0x6f40db858d1242 0x16942d3873d0086 0x4242b688d90b92) (w 0x13f402f83610296 0xa400e84a7043a 0x14e403e811f056a 0xa02014c01f0876)) (q (w 0xa42a4404383ce 0x13ba00fc01f056a 0x7e00f801d09ae 0x7c39484d70039) (w 0x5dc18884b2803b 0xa629b80f8803f 0x3e202fc51701f1 0x7416a407b8e4a))) (q (q (w 0x2a600e8ac08107 0x53c0bb82bd11e9 0x1641b0804d028e 0x78c0f484e109be) (w 0x49414182810362 0x168c33a88730282 0x264053897f0196 0xcdc0c7829d0526)) (q (w 0x7401d82b7047a 0x2a410e854900fa 0x14741bf81da809b 0x2c6414080f903c2) (w 0x20c08b83570196 0x168c43983e106c2 0x152400e803b1272 0x1ca4026811f09fa))))) (q (q (q (q (w 0x29a061c0a900fa 0x13404180c300b6 0x7401d80a90e52 0x13600e803b09c2) (w 0x73c19985fb0105 0xec03e804d0152 0x7460040c3803a 0x181c27c8afe819f)) (q (w 0x73c19987290106 0xec03e804d0152 0xcca06dc0cf003a 0xf8c30181cf0bf6) (w 0x1f402680830e52 0x2a4067801d0076 0xacc2b3845481bb 0x36c06e80c304d6))) (q (q (w 0x1340e78337019e 0x7401d80a90e52 0x29a026c08300fa 0x16c04cc09912d6) (w 0x7401d82b7022e 0x1ca403e804d02d6 0x65c19b405b8106 0xa4404c405b80b6)) (q (w 0x1f4026816b0536 0x2a402d4083956a 0x20c026405b809a 0x16c0ea808d039e) (w 0x7603e801d0076 0xd4c18a404d9366 0x2bec46f405b86b2 0x6cc00e85690bc2)))) (q (q (q (w 0x7843be801d104a 0x2f9c3d4894d051e 0x20e26d880a80fb 0x744ba86650972) (w 0x23426f8806811b 0x1f440080f90fae 0x28445c38970811b 0x1994286837f0106)) (q (w 0x16544ba867d0d22 0x137c403845910f6 0x3e440081e1011a 0x1f6147801d00fa) (w 0x16a2041c01d13a5 0x745a2408d803a 0x29e00e89928133 0x237a054c20301f1))) (q (q (w 0xf943d240c3803a 0x20943d240cf8f46 0xd3c50640db803a 0x3ee00e898e81bb) (w 0x219a0a1c01d1305 0x1cc01d414783a6 0x526550860280e7 0x287a0a6c01d1725)) (q (w 0x5b601d8169803a 0x1e620bbc01d10a1 0x13320c7c77f10b2 0x7427d4197832a) (w 0x1ae441486b2833b 0x56c385419f814e 0x6ae53a8802834b 0x741c385210cf1)))))))) (q (q (q (q (q (q (w 0x6f60698388836f 0x75e3c884b50f19 0x5940f5823f03f1 0x76e00e8af483b3) (w 0x3e20efc1fb01f1 0x146407c41e38a2a 0x80e28084b683f7 0x111210ec85d01f1)) (q (w 0x742204241803a 0x93600e85428497 0x3e2135c01d0a89 0x14041cc42778722) (w 0xa6e1ca80f88507 0x13b2157c51301f1 0x742b042b1803a 0xad600e84428567))) (q (q (w 0x3e215ec01d0ac5 0x140410341ff83fe 0xb0629780f8840f 0x3e2163c5011285) (w 0x7442a42d592b2 0xc0e00e85e685d7 0x184a182c01d1361 0x742ca4313803a)) (q (w 0xcce00e8568862b 0x269a19bc01d10f5 0x744ba4339803a 0xd6e00e873e86af) (w 0x176a1afc72301f1 0xc9407c43618a02 0xdd62808a28864b 0x170a1c4c01d0ccd)))) (q (q (q (w 0x7441d438b803a 0xe564d280f88723 0x21021ccc50113e5 0x7433c43af803a) (w 0x10063a880f887f7 0x2a0220ac01d0e25 0x19dc07c441b8a02 0xb3616680f8887f)) (q (w 0x3e2220c5010cad 0x2bcc07c44438ca6 0x11362808af0888b 0x27ea230c67b01f1) (w 0x744d14465803a 0x82e280820a88ff 0x12a18ec5010639 0x80407c404b803a))) (q (q (w 0x5760ae80f88403 0x3e2240c01d0a8d 0x741ec446388c6 0x121600e874887b3) (w 0xe9a249c94d01f1 0x744bc43a78a02 0xb7e00e82de894b 0x2cba25bc60701f1)) (q (w 0x742a744cf803a 0x13b600e86a689a7 0xbb21d4c01d0751 0x14040c542ed803a) (w 0xb4600e82d08317 0x3e204dc01d0135 0x1404512436f86de 0x13ce00e850a89df))))) (q (q (q (q (w 0x3e2012c02501f1 0x744f744f59172 0x13ee2e780f889f3 0x283a060c5010181) (w 0x7442944fd803a 0x55e00e81568a17 0xc8a0ddc01d0375 0x740504323803a)) (q (w 0xfae00e83ea8143 0xdaa104c5010411 0x27407c436b803a 0xe0600e8380813b) (w 0x842274c01d09d1 0x741cd4211803a 0x101600e84048737 0x14a280c01d0d2d))) (q (q (w 0x9cc07c401d803a 0x3e621b8b1480a7 0x1e62139c10d11a5 0x9aa21bc7a101c6) (w 0x91c575426b8a42 0x144e28f82bc8a23 0x14561ab845915c9 0x19942698abd095d)) (q (w 0x273c0bb451786ae 0x1e3453587648a33 0x7ac0c5451d8f1e 0x29ac3b3452f8ece) (w 0x1dba29ac7a10f46 0x109229bc77909d6 0x3ea29dc6f50776 0xdfc2048543818a)))) (q (q (q (w 0x1dac493842d076a 0x273c34a876d0ee6 0x1dba216c3bb02ee 0x1bd41dd842d084a) (w 0x12fc53f8778884b 0x245c15981b309ce 0xf943bc442d8912 0x1db41ba82cb0eee)) (q (w 0x1dac3b98731083a 0x25ec2168767023a 0x1b4c1cd839686eb 0x10943be8963151e) (w 0xeec0bb89cf0d2a 0x93429d876f06ea 0x1a44212877d151e 0x1dcc37a83150d0a))) (q (q (w 0x27821bac3bb0ed6 0x1a541da83830c76 0x25ec19083b705e6 0x1dac3b987690ee2) (w 0x273c21d837501e2 0xc54342824d02ee 0xaca179c3bb0a42 0x956290873104aa)) (q (w 0x258c1798995072d 0xbce1ba83bb0a72 0x164417a89390d61 0xbcc3be83e302ee) (w 0xbce1ba876b0ee6 0x1a5217ac2310185 0x3fc58843218a32 0x20425040af815e)))))) (q (q (q (q (q (w 0x206017895300a2 0x1444bd80af017d 0x2fe1bf81e2815f 0xa543b3839712d9) (w 0x2dc07fc8290eca 0xdd62fa896c83c7 0x2bba1cdc23d0949 0x16440f14425822a)) (q (w 0x1db418a81770bea 0x295c40b86d3146a 0xdc41d2811504d2 0x78e3b9876b084a) (w 0x1a4c245853d072d 0xc54342877d0eea 0x10b63218c00874b 0x1ddc21680390ed9))) (q (q (w 0x2b3c33283a509ba 0x1de4179876b0ee6 0xde41b881e30eca 0x295c51f834f05f6) (w 0x1dac212811504d2 0x17d407f40398ee6 0x1db40bb8591062a 0x9a401c8451085e)) (q (w 0x4543b9876b14ae 0x71c0f8403985ea 0x22a4575879a81ff 0x7c6575877e83c7) (w 0xbce1c183a307f5 0x105210ac215040d 0xeec19042f586ba 0xc862ea87e485f7)))) (q (q (q (w 0x52067c0cf0f51 0x6cc0e084ff06f2 0x11d4239813b027a 0x1e2a0e0c1c30fe2) (w 0x223c4148695087e 0xdd423b84710b42 0x2b7447083bb047a 0x4f409d87cd0bfa)) (q (w 0x1fb422c81b686eb 0x11c423b843f09be 0x11dc1c4843e836f 0x4f409d8acb08e2) (w 0x1a43ab831c86f3 0xd623a82d7006a 0xd40d3819302f9 0x10e4195860b0b6a))) (q (q (w 0x1fb426b87f1145a 0x10fc13d87b308ce 0xa9a01ac47108ee 0xd422c83fb0a7e) (w 0x7041bc83bf0792 0x21f42fa81b70076 0xe1c1ab831511c6 0x17f423b8471087e)) (q (w 0x2b2c1ba87f90f9a 0x1e2a01ac13d0276 0xd63e6803508fe 0x4f42fe81c11581) (w 0xa143f6417d8276 0x50424384dd05ba 0x11cc23880710352 0x7041ab887d10d6))))) (q (q (q (q (w 0x17f401a84e10076 0xd63e6813b027a 0x4f411e88e116f9 0x17f40d3caeb0276) (w 0xd601a813b027a 0x69a0dbc1e109e9 0x4ec09e85fd0442 0x4ec57585fc834f)) (q (w 0x13c41414285827a 0x50c505428385b2 0x10240628361063b 0x10fc14182d905ae) (w 0x245a141c47108ee 0x4ec2fe83758382 0x5f43f84379827a 0x137c3f6852b122e))) (q (q (w 0xa0c20883790076 0xd42fe8285047a 0x69c3b9813d0276 0x5042cb89f88507) (w 0x24840be899f0fe2 0x2bac19b8917047a 0x69c3b984e11596 0xa0c09e813b0bfa)) (q (w 0x69c1ba803a834f 0x69e09d813d0bfa 0x4f409d854d0bf9 0xca42948428850b) (w 0xaa429586170c7a 0x122c3f681ad0952 0x238c4fc84df04a6 0xce41ab823d10e6)))) (q (q (q (w 0x1fc42708acb15d6 0xa140e0817d0076 0x1e2c0d384f503c2 0x17f439784670506) (w 0xfbc21d813b027a 0xeec1264035806a 0x163424d84f482fb 0x29120d3c773066e)) (q (w 0x52c2998225047a 0xec565858d1112 0x1dcc26d84d9066e 0x2d6421f81e106fe) (w 0x11dc238813d09ea 0x12020e0c0350276 0x13bc0b584b3068a 0x52c1d782a301d2))) (w 0xec09d813d0442 0xce433187ed08b2 0x507 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,98967590404112),(14,279806791333816718214226632738),(15,1630361895557357579),(17,1080966727188471920),(18,842273745229897842),(19,1581239),(20,1117016964482875506),(21,63225878470682),(24,819740900195745819),(25,282270278373169389826809610246),(26,15369773248),(28,123707273224246),(29,1425454),(33,1414193508872790042),(35,1121528264047132853),(36,175929981149239),(37,9150666050926625734753),(38,843864),(39,53199119357155448965939336),(41,1121515066619011186),(42,544755278406032920444406988938),(43,435806883542358030672054009992),(45,279804675381667572573282623498),(47,134155586650226),(48,56628540203050),(49,58827831894042),(57,79724190720046),(58,79724190687278),(59,58827831918639),(61,124259109585010),(62,74961887160650264221007992),(63,1080983769819512859),(64,4624946521289065194346043797512329),(65,213009),(67,9150593972441799458881),(68,8855270421928506237040),(70,213006),(76,143),(77,85772108308560),(78,1017933375104016498),(79,1035928528602734689),(80,62128917282881),(83,17),(84,842266599142613106),(86,616555801939071663091001532552),(87,37887561902400022072082793538268536968),(89,11677868097),(90,1121499123901980838),(92,277331515939638287204775952418),(93,131956428898385),(94,4624936620792319960538468557439124),(95,134155586125907),(96,986399379404505203),(97,14),(100,3408064),(103,9150666053126252814400),(109,131954281152560),(110,113652604788732243011837993),(111,1825580289944514897476308764278790),(113,13355960682153648021546),(114,2454419176951112886146214660423705),(115,284756435243629658348332335110),(119,1657386792527921249),(121,63225878470685),(122,16616688747295328213824348773471567878),(123,58829979230234),(124,8412728727937257513105),(125,26),(127,18943791099827918721764524534394060818),(129,1053962721878720659),(133,12885286938),(144,124258908258418),(145,1080966171660525626),(150,292764215704494094),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(154,14905419600110310195234),(155,873793445264703622),(159,126456722817088),(161,385050),(162,2089335797133173826439968242941962),(163,9187347839653445312657),(164,9187559540726467010744),(166,3758546982),(168,157246270079088),(169,10847144907794660253702),(171,15054128486197920202818),(172,100067236438150),(173,1116978477213294620),(174,9150602976892342558834),(175,475423987815101092980480655494),(177,1080987066072694873),(180,47),(182,174),(183,2170465435547780508135207559380998),(186,75263934278737916188688529),(187,428),(188,10994520702001000833034),(189,262473513392659557448776220682),(190,1693472765024043112),(192,163425616307353245215308726278),(195,986391134678147211),(196,102266259726474),(197,70730646814484620961644594),(198,128655344099466),(199,10552519500446229332015),(203,277331515939561726011110653986),(206,14630912059),(207,157244794028176),(210,1117024659453141020),(211,125906296127544),(213,9150666053128802877545),(214,172627285393437),(219,15368863795),(221,117279825469321911720222754),(222,1558433506752421907),(224,1085493417164103794),(230,2271877479334687806636249575604240),(235,886437612163849164542370693178),(236,52174531574135881825906638357912756270),(237,6510313489),(239,102816485367922),(241,1117015865776586848),(247,11289668611578937106450),(248,105565598990392),(249,282270278373146871828672757766),(250,1441283835039711280),(252,6368939089060275454118814315561000),(253,134154512908402),(255,102816619585650),(256,1017933924591100018),(257,134704402956403),(258,66528037576789),(259,837769598330101875),(260,950359589014364275),(261,69520097645399546329940083),(264,123616834501696631544881186),(266,102266796662899),(270,7158178972145177116786),(279,1504264402646474766),(280,100065222246415),(281,11142914389993918423082),(283,1121496924475826326),(284,68917073739262015829180573),(285,824256600088977543),(288,193520556769360),(293,193520556802136),(294,1693419988130267224),(298,63140784256101981538360194239906201628),(301,13208413755560453562471),(302,2028399433919380983149711151349784),(303,614054529363309102598229131288),(305,1117015864971198553),(306,1630414673122517090),(308,75264044999724857205956753),(309,1693419988063158328),(313,542279700448223087761007190156),(315,120410819158130),(321,38884564090783798061167493214548844599),(322,15369502768),(326,1080966175620202523),(332,8412557571358597554330),(333,120410684416114),(335,544751652587908354480348020884),(336,1117024664016519257),(339,175926222979120),(341,114861309292472125686112354),(342,1013416031379906705),(343,134704335839346),(344,1657386792527921200),(345,25502318700),(346,193520556802128),(348,8633940996796946661425),(350,25502318684),(352,136905641074802),(355,1121523865061326963),(356,8634112177563386011744),(357,72846193360509345033617561),(358,16644595826),(360,1657386792527667271),(362,1017928977057505394),(367,7718395995),(368,555396320233986056471815510634630354583562),(369,119859250954267),(373,3758546994),(374,120406858801240),(377,63228496027733),(378,7584096348),(380,886440030163260558101455970394),(381,14563565659),(383,1117015865373171770),(385,66524144877593),(386,720966),(388,188024206712923),(391,1013430876196044941),(393,671814),(394,413),(395,1504264404458881038),(396,157244794028188),(397,55616380669045303061651592),(398,1925146),(399,128656887865482),(400,1117015867520909405),(401,2332742054721878788405403396096014),(402,1099002568523808882),(403,183632065781807),(408,120410617782426),(409,432),(411,420),(412,416),(413,4464621029226359218201),(414,183626025984017),(415,981886985562406939),(421,15975961337305821478959),(426,12618626915188605870186),(427,424),(429,58830046847058),(431,124259646742642),(432,8634067138824843657331),(435,55616491349509745386061958),(436,117269494288329120636485649),(437,3947895998188907528239),(438,136349106503695),(439,56524034345510701504708722),(440,8412728724089973784721),(441,125356406628524),(448,7181394005),(450,896341132625904374340834295882),(453,292760367212609550),(454,1288161449454551152),(455,12470512453668838203410),(456,6510280784),(458,1121520564580032626),(459,1116998272919207993),(460,6899902034917157068915),(461,12415672368),(467,8634062599486658658419),(468,193522167455836),(469,8412701705241055789210),(470,63778922963036),(471,517972787932479526),(472,193520556793944),(473,123314123386405014953541657),(480,63778184716376),(488,175937363517505),(489,8634112156672665083962),(491,8634112154473641828406),(492,193520556793933),(493,91277847448039477437923375),(495,208922041327731),(496,1859759),(498,66528171925611),(500,564559297937638673671957897362),(501,481941788668846094),(504,1121530462131069129),(507,202317723664461),(509,63779392733266),(510,4966629390),(512,1098984973653106802),(513,614076597019353569527541760152),(514,58829979648070),(518,990912328102002771),(521,117269494288334069109948482),(522,6510313552),(524,616563056637863142515623067793),(525,136354810732659),(530,8412728726287990104209),(531,1116998272919207960),(536,8412710713539151020189),(538,616566985757479887344309108893),(539,896338109720888330699430953002),(544,134704738500723),(545,1121520564311597170),(546,1017933374499733618),(547,8412701688746569187485),(548,199027308847139),(550,9187559539074112315507),(557,14352854955127302537233),(558,194621209362531),(559,194621209395299),(560,990912327095312498),(561,107214867447922),(562,26391433527334),(573,2028471242300489109506482273075206),(575,745531),(576,463901001343385614),(577,20106926475568271857485316905752657954),(578,29058670640),(585,842273747041992818),(587,2343086),(588,66526963793985),(590,11142090152090762821673),(591,544997684500242524),(593,1013430327178428573),(597,75264524628598618926366880),(602,13208413754460270772294),(603,1121523863517569138),(604,13355960685452451438683),(605,8670992143371883397274),(614,277331515939561726010775109666),(615,58830449360938),(616,3506289),(617,59380809293866),(618,183630119624778),(628,745491),(629,7584096344),(630,58830785044560),(631,6899902032168378056819),(632,116010826260627),(633,63779392602162),(634,15369388146),(635,188024609194009),(636,208914994782253),(637,1121520566325100658),(638,1711431637659377756),(640,14020966784803711713345),(645,6107389966),(647,19193348113),(648,4362526745),(649,25503375452),(650,517973337956999210),(651,8486484121854327742506),(652,343),(653,6912884750),(654,7261682063565781206096727329161263),(657,14942159963120948363279),(661,7584178268),(662,19940793260981850140194676532354359330),(663,579425458704555253046377447483),(664,7584096285),(665,188023401283666),(666,7261682063566002567025611843829807),(667,1080987068085764150),(673,155),(684,98967590404111),(687,100067236438159),(703,14351864145614343323654),(704,1288155949748682854),(706,14315123789751604543522),(707,14942159955973048975366),(708,15089733908562725388294),(709,15089887040847405711394),(710,3449143),(711,8892357587951122882713),(712,3514655),(713,3547451),(726,14794739135668052885538),(728,3186987),(733,3350835),(736,1013428676904624273),(742,3547439),(744,3506368),(747,1035908187906162790),(752,3547447),(763,9187577558973267247304),(766,105565197271104),(767,3547457),(768,1080944184179867760),(772,6510313560),(773,15052993570294320398402),(774,102816283992218),(776,12415934529),(779,7785554027),(781,3514703),(785,12507189738243388162054),(790,7583834129),(792,126456722677824),(793,1080992568462647392),(796,3514715),(797,2028478672963555933725056765018140),(799,1053922586415644778),(804,1080983763846643793),(812,62129588412464),(815,8194979881215310306588647251050566),(817,3416427),(818,3481963),(820,277331515939597768003812868140),(824,15052993577442018426946),(830,3449203),(832,193522167455817),(833,15705358563),(835,12987588797361719836760),(836,13872496542763753201752),(838,6510305360),(839,14942407690241203339330),(844,15053052125886106181698),(847,6510215197),(848,188024206442515),(854,19193880605),(859,1053962723422060682),(876,63779258589276),(880,7158178969948368552070),(904,14831984747),(909,8855473083357954695207),(911,864771402066083904),(918,1008886590141939808),(921,1558308700170182715),(923,1360149214235320362),(938,21475369008),(942,1058448728716075162),(1031,1080969473349263407),(1032,1504264404861722698),(1034,196819561537571),(1036,2454431560583041301546289728946210),(1040,9150621011629736509529),(1044,19193880635),(1047,3449209),(1048,1008908577555570715),(1049,1035947773545725979),(1055,3481959),(1062,3547423),(1071,208915330334773),(1072,1080987620124303517),(1073,725165861937872960),(1074,68917073743779359821660314),(1075,1121502421899804825),(1076,3514721),(1077,3481935),(1081,3416379),(1082,3959767066),(1084,594245071879327059109264850984),(1086,3481903),(1088,14765744323),(1092,3449175),(1096,19193798731),(1098,1504261105521393678),(1103,1040432131183337622),(1104,1117015865104736310),(1105,15089733922307694616582),(1106,3416445),(1110,175929981149237),(1112,14315123807345938333762),(1113,990912324880752787),(1114,247615513981974117185715519494),(1119,3416411),(1127,13208413754460270542886),(1130,1008926173768187931),(1133,1035930179346415643),(1136,16711983288),(1137,3481969),(1148,11142315338119445266446),(1150,9150639008432972570679),(1151,1666398390298755122),(1155,9150639005139001606187),(1161,14698438810),(1163,532528),(1165,544999334170386529),(1168,3449191),(1171,9187505493132019597506),(1172,7084387452663326171179),(1174,8412728729038447247554),(1176,8634112159971199967296),(1177,1711543786435780661),(1180,2342929),(1181,247613398103512853256054390794),(1182,2028404386284037923462673126735878),(1183,1657386792460812385),(1194,190222692999197),(1201,66528171720760),(1204,122105197422654854925770786),(1205,3959767069),(1206,21475369016),(1208,1630365194696540234),(1214,102816485294234),(1215,19193618461),(1218,1630361895557619754),(1219,13577312604388663763017),(1220,193521630584924),(1227,62129588469840),(1228,170436717895730),(1236,279804675381667572576101351439),(1239,8121122924),(1244,105565130203292),(1250,16645005524),(1252,544999334170386520),(1253,1035929081647349934),(1254,56831271429371022594851248245039448098),(1255,3514711),(1259,22953009234),(1264,8121114716),(1265,2343067),(1266,247605539200129040543652315146),(1267,28790423634),(1269,873796744135131270),(1276,15369437304),(1280,1414162722278776874),(1281,279807395206457740615961870370),(1284,183625354706958),(1285,1925166),(1286,113652604392412726822567977),(1288,208914793455708),(1290,183624683593798),(1293,157235599204378),(1294,1630361895557636173),(1296,6494042137350181625991),(1302,13577348635934797389872),(1304,53332488683585),(1307,13355929156955920621615),(1310,1116994972370542650),(1316,136354475475033),(1318,131955691233424),(1320,1053965468308422745),(1323,8412728714190879137937),(1325,68917073739262014017216666),(1326,2342959),(1328,1053963273782313164),(1329,35738087735338),(1339,8486371567602402451558),(1347,1026923531660058796),(1351,1116992770998689846),(1352,13872496542763753201720),(1354,990912328102273181),(1356,28790374470),(1359,68915671629080378624761991),(1360,136903225057464),(1363,120410617364555),(1365,196819494387750),(1367,62476170260689333168981113226119151650),(1368,1396179110363332663),(1370,125356406571179),(1371,119857236893723),(1375,1008926170479853643),(1376,1974318),(1378,123157383315552),(1381,126455918198886),(1382,463901001410535438),(1383,3473521),(1388,1819518574713471015),(1389,950361788171845811),(1390,16711983320),(1392,15052993577442286829634),(1396,1450049),(1397,532536),(1398,62129588420650),(1403,2028481148842970340620963707944994),(1404,792729753094307879),(1409,3959832602),(1410,3959832605),(1417,75264524628598618993475744),(1421,7583834159),(1427,1414189110826254383),(1428,517976086736068650),(1432,1010267275345448851108805279782),(1435,2028404388097315963414624241598479),(1436,235851351547951),(1439,9150404801458388541468),(1441,7084391996402779259034),(1443,12987624852548561412188),(1446,222849156487367541195838472207),(1449,1008912431953838176),(1452,15369650290),(1453,7158165463545855164550),(1455,1080969470195408960),(1457,183623811121199),(1458,1080983767806246939),(1460,1008912430947082336),(1473,131953476337776),(1474,1053962166686457949),(1478,1080987068757123136),(1480,1396179110363324454),(1482,157234122432526),(1487,794671),(1488,1711429987989200925),(1489,1085473625417654417),(1491,837755302261776400),(1493,131956831289415),(1494,1117012566838542363),(1496,1080949679992873053),(1499,128655813746794),(1500,119859720724570),(1502,7674638263315078430856),(1511,72846414577303797266989072),(1519,1080947480969617497),(1532,1504264404861067278),(1536,1892398),(1537,7158178974346951868550),(1538,1008908579233275962),(1540,1288161447306821744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272c154c23d15d5 0xdd609d813d0bfa 0xb1c20883bb1461 0x14241bf841b14c2) (w 0x1dcc1ba81e10a1a 0x116419b867d0506 0x13643f68acb0206 0xb6416b84d709b6)) (q (w 0xd43ed85fd08e6 0x40e09e813b0382 0xc8a0e0c26312c5 0x1ecc397846700e2) (w 0x1f6c08187cd082e 0x98e26d803b006a 0x98e13184d70fd9 0xc9413184d90fd1))) (q (q (w 0xb6423b84710206 0x13d456d8b588207 0xe6c1054263827a 0x82e09e813b0bfa) (w 0xa0e27a81e114c5 0x17f41b587730416 0x1e2c0b9813b027a 0xa0c2fe420b8076)) (q (w 0x1e2c0b9813b027a 0x161c03788f88507 0x79c01f8969028a 0x18c26785cd0122) (w 0xa0c22c833300ee 0x2b2c0b9820b036a 0xec26b84d90fda 0x119c081878b09b6)))) (q (q (q (w 0x4f42fe87b30e5e 0x70c14240918276 0x261c57041038076 0x1cbc23384c10422) (w 0x17f401a87db0f66 0x2443f8813b027a 0x6d426f87ec836b 0x28458d87550076)) (q (w 0x1fc401a87db0bfa 0x19b409e813b0122 0x4ec56583150bea 0x1fc408184e1027a) (w 0x4ec09e85fd0122 0x24626f80b2806b 0x2382059c4b50ff1 0x1c12081c03504ea))) (q (q (w 0xd417a8423052a 0x13e457b41b58fe2 0x106c24f885f092a 0x1ecc39784670ff2) (w 0x3bc32c81670d22 0x6d413183150cda 0x1fc42608035004e 0x238411e8ab082cf)) (q (w 0x1dcc19985e102ce 0x9c0da82630f16 0x13ac3f84167806a 0xa0e56e83bb0417) (w 0x90c2a08a0301dd 0x8143b987b30e5e 0xc543368685141a 0x9c0da82630836))))) (q (q (q (q (w 0xf543f8835d006a 0x81614187f90416 0x81454884dd0fd1 0x1fe420d83150d0a) (w 0x98c0b387ed0506 0xd401387f1036a 0x4ec21d81c082cf 0x8920dac539027a)) (q (w 0xccc2f081b5036e 0x4ec26c8acb0296 0xd40138773027a 0x6d60b384db0076) (w 0x19c27f81b31599 0xb5c16986bf06f6 0x9c3b9847508e6 0x1364565843b006a))) (q (q (w 0x136c3ac813d0276 0x8f40da406782ce 0x59c0818ba30ff2 0x8a2033c067006a) (w 0xccc2f0814b047a 0x4f409d84d91596 0x1dcc0b384db0eb2 0x6d2081c035004e)) (q (w 0x1b8c08189f9049e 0xd4013877300ce 0x11c419384bc80cf 0x5ac1ab886b08ea) (w 0x1c426e8acb0902 0x1dcc01d813d0276 0x1dca081c035004e 0x9c01d807107d6)))) (q (q (q (w 0x59e08187ed006a 0x5408f829500ad 0xc0d981c50f16 0x157c01081a911f2) (w 0x4ec038814102b2 0xec19985cd027a 0x40c3f680670fb6 0x59c3f484d90fe2)) (q (w 0xc12010c035004e 0x5408f84530776 0x2d8c117834f002b 0x1fc4010848705ba) (w 0x21ac0b387e909b2 0x1c4239847106ae 0x1f6c01d813d0276 0x136c010c03500ce))) (q (q (w 0x40e08f855880af 0x520a0c4e10041 0xb9402b87f117f2 0x5045658a09069e) (w 0xd5c435813d0276 0x5601a80670fb6 0x1f6c156823d034d 0xd4010802700ce)) (q (w 0x5409d813d0ab2 0x4ec09e810282b3 0x5403387db006a 0x4f409d85588207) (w 0x5d40594015802a 0x89c1dc83bb0a0a 0x54156823d060a 0x15c3f8810302b2)))))) (q (q (q (q (q (w 0x24840a08acb05ca 0xccc19b85e11112 0x1dcc03387db0042 0xb643db8035004e) (w 0x128a00ac13d0276 0x14641da4021822a 0x15e11e8234806b 0x2192033c01505b5)) (q (w 0x5449340b3802a 0x4600a80108207 0x1a006c0150019 0x542184007802a) (w 0x4f600a83728277 0xfa20a0c0150755 0x541b84159802a 0x5d600a8a8682cf))) (q (q (w 0x2a7a0d3c0150531 0x5452b41a9802a 0x6de00a8ab4836b 0x111a0e0c0151259) (w 0x542c741c5802a 0x2f600a80bc840b 0x8e2105c01514b5 0x541344225802a)) (q (w 0x8d600a82ca845f 0x106211cc0150955 0x545894243802a 0x3e600a80f8849f) (w 0x202131c0150869 0x540574081802a 0x5600a8424815f 0x19b2134c29d16d1)))) (q (q (q (w 0x32c07d4283862a 0x1c041498787050b 0x9c61388ac5053a 0xa4425b80f30f0d) (w 0x1c041588ac50912 0xadc13481b3039e 0x1dbc319828304e2 0x2082079c7e1004e)) (q (w 0x14844b18a9109c2 0x84c19b882f0802 0x1f843d8826f0436 0x86e11e80f30fca) (w 0x1c040f081ad0f0d 0xf8414e80290526 0x86c56283330b26 0x1f7c3f083e501e6))) (q (q (w 0x1c0210dc0f30fca 0x87c014426984d2 0x9f4082402980be 0x16440148457095e) (w 0x18cc19c866302ee 0xa63ef80f30f0e 0xa402fc1ad04d1 0xa63c383330b26)) (q (w 0x1e1c01481e100bd 0x2d4a014c3330b26 0x86c01482b7039e 0x1f8407987e507ca) (w 0xaaa014c4db0fbe 0x198c18a86910592 0x136c3f084e10672 0x1884356838f0fbe))))) (q (q (q (q (w 0x44c000870111aa 0x1aec035806f018a 0x3ec1ce80930b22 0xc4c26880a70186) (w 0x13843ee82e5009a 0x1cac01484db0fc2 0x188c1c740018f5e 0x134189839d0126)) (q (w 0x3ec01b806f05ca 0xe8c29640298186 0x185c2958aeb122e 0x99c0d480b480bf) (w 0x7643aa40938272 0xaec18940b592da 0x35c08340f3857e 0x744510411380d6))) (q (q (w 0x6a628786c08273 0xca0e7c0230f21 0x4241158229006e 0x3cc42685e1020a) (w 0x11f4178824c8067 0x24c00341d18922 0x1c7401487a08127 0x2aac39a41d981e6)) (q (w 0x90210dc1250256 0xa14355421f878e 0x51a134c0a70d66 0xbc420241198232) (w 0x51e079843d0826 0x2e52137c0f31275 0x36c43a85910346 0x36e385879102ee)))) (q (q (q (w 0x68e2a18bdf05d9 0x9c6079845b06d1 0x214056819b1705 0x1b14086802f0116) (w 0x164146813b04e2 0x3ec2c8834f077a 0x5dc20a86090186 0x1e4420887ef0e7a)) (q (w 0xcc420487e10026 0x1f840d1829b0a86 0x229428981fa810b 0x25fc58285a303c2) (w 0x1044042842f0e16 0x1e4414d85430812 0x22e2a182ec810b 0x3ea056c2a10fc2))) (q (q (w 0x2b4217813b851a 0x21414d85430812 0x87425d8120810b 0x103c0428013000a) (w 0x1adc00585430536 0x21614d85430016 0x2b618283430721 0x66e3f080c302c6)) (q (w 0x68e3c8828d1605 0x9b43f084e10095 0xa7c21980bd085e 0x4c4f58097021a) (w 0x7dc01380050016 0x44405d41fb8a86 0x186c11e8a0906ce 0x13843fe817715d6))))))) (q (q (q (q (q (q (w 0x2c00989eb012e 0x19401387a5000a 0x7840d181fb0d8a 0x2784136880a83f7) (w 0xa7c2088433017a 0xd2c0d6870b021a 0xec19c833310e6 0x25c0f0854303f6)) (q (w 0x14005801313d6 0x9c0fb80850f22 0x2f6582870a812f 0x25e04b82150109) (w 0x154c2aa83010281 0x7842a183031016 0x25c3bc86e90146 0x50604282070426))) (q (q (w 0x58e3f081630d0d 0x10440b1842f1811 0x58e2c880270812 0x150c18a81770c82) (w 0x5060a080970146 0x8ac56c814f0b0d 0x5b20fbc0f3044e 0x2c35b81fb89be)) (q (w 0x1192051c5430146 0xd5c43e88f9166e 0x1d7435b420781e6 0x150c00581690076) (w 0x150c3ae816c8427 0x131c0c884b0842b 0x24e40b281cd068a 0x7d40d0896d0186)))) (q (q (q (w 0x834148816d0f4a 0x1fbc39e860d1706 0x19942c883150bea 0x8541dc880306ae) (w 0x5dc4e7821306fe 0x2182051c0a30a86 0x66c0d182030882 0x7840a08217012e)) (q (w 0x200a04bc0850146 0xdfc0b1414188b2 0xc5427981770c82 0x68e2c3865e82c7) (w 0x20fc06a806f0a0a 0x30c18983cb079a 0x2eac026835701f6 0x3cc3f7873d0ffa))) (q (q (w 0x1bc28181a28407 0xf2c1e6883f01aa 0x3ec061831302c6 0x2eac101804d06ae) (w 0x1fbc39e808f0ffa 0x21405187910a86 0xec27080f30dd2 0x864278416382d2)) (q (w 0x44421780a5053e 0x28c2a1813b0156 0x68e0588027012e 0x58a040c081015d) (w 0xc3c02a40af8346 0x44421781010102 0x22cc00580130156 0x1e442a180bd085e))))) (q (q (q (q (w 0x8bc36240558146 0xc0c2c8880b1272 0x2063bc81eb02ee 0x1e9436280650259) (w 0x7ac0408117022a 0x154374813b0ef2 0x4c057877903d6 0x15604280a30f22)) (q (w 0xd441728a150829 0x16242dc867102a6 0x35403780ad0b0e 0x186c0b480fb0186) (w 0x8ac0b080f302ee 0x23c19b82eb0b1a 0x1543f087ef0e7a 0x214051879103d6))) (q (q (w 0x6cc02780888103 0x1214086802f0636 0x1401d80790696 0x9c3d280b10016) (w 0x227c11b804a805f 0xd2c0288272809f 0xe4c01d802f00ce 0x4ec05580a5009e)) (q (w 0x1de401380b10666 0x1543f0819b0102 0x28c2a18013000a 0x194285402f812e) (w 0x21341c6404f8d8a 0x18345c140518666 0x144070821d052e 0xbc0058013000a)))) (q (q (q (w 0x14605386c48017 0xbc3e982fb0015 0x2e0288013002a 0xbc0058b6501f5) (w 0x146079816e8017 0x161a02ac0f30d1d 0x3cc2c4406781e6 0x20607988b080f3)) (q (w 0x15fa042c0f30c15 0x3cc4e6408981e6 0x25e079863a811f 0x602051c0f31145) (w 0x3cc0a240a581e6 0x2ae0798818814f 0x2aba057c0f30cd1 0x3cc57040b181e6))) (q (q (w 0x38607982e0817b 0x24f2080c0f30a45 0x3cc06f410d81e6 0x4b607981f281bf) (w 0xeca0a2c0f31699 0x3cc07a416381e6 0x5be079867081eb 0x3920c0c0f30d31)) (q (w 0x3cc0ab40e581e6 0x66e079848282af 0x720d1c0f308b5 0x3cc209401d81e6) (w 0x80e079825483e7 0x532014c0f30051 0x3ce3bc803b0e36 0x100a0a6c263049d)))))) (q (q (q (q (q (w 0x27844034213804e 0x64e0c980a4842b 0x85e1868985095a 0x11ea11bc0c50285) (w 0xdc00d82ef0652 0x424082821f0c12 0xed42c883150c82 0x30a10fc177139e)) (q (w 0xcf435a40ad815a 0x1f5a127c7a10f4a 0x2ce40bb425588fe 0xc542fa83d084c7) (w 0xb94350814484db 0xa3406d41458612 0x14cc28f80be81b7 0xf414040bf8d12))) (q (q (w 0x24a43d1427184fe 0x9f6044858484e7 0x125a11bc2371225 0x9fe0bb859109c2) (w 0x4cc16282870241 0x5ac0304133825e 0x18601d827f0bae 0x1c7c26b87370c01)) (q (w 0x8dc3d64281804e 0x18fc22c84b3061a 0xd5c332887d0502 0xec030876b0bae) (w 0x5ac097827f0266 0x18fc594860080c3 0x4cc03084df09b6 0x18613f85d702d6)))) (q (q (q (w 0x62403084df0319 0xb9454c406180c2 0xff2097c38702ee 0xba41a6413385ca) (w 0x3643bf418980de 0x2240f9418d8f32 0xd1c1a4801b05e2 0x7ce08980d307ea)) (q (w 0x14e44f0841d02b5 0x6c60d8803a82b7 0x21211bc5210565 0xbd440142818b16) (w 0x5a401d8b8509b6 0x1b0c08c803a8507 0x28c0d1806d0233 0x1ce41e1816f0102))) (q (q (w 0xf1440381050fd6 0xd945e78802851b 0x17408c429786c6 0x2edc384405d80da) (w 0xcac14641198846 0x30c20a83ad0b22 0xef408c878f02ee 0x201c13a85550a3e)) (q (w 0x5ba146c3bb078a 0x174063829700f2 0x30c07d8415006e 0x9d408c87eb0e72) (w 0xa5438483c5100e 0x314176405d851a 0xa0c325884d020a 0x17602e81190496))))) (q (q (q (q (w 0xc1208cc06f0145 0x1fac39c8a51043e 0x17602e86e70876 0x87e00c801b075d) (w 0xf601e803f099d 0xea13ac1650939 0xf3412a417f82fe 0xa3601487ce8507)) (q (w 0xa440042978e4e 0x1db401880fa8533 0x9dc27d40318072 0x13405687dc853b) (w 0x17602e87de853f 0x54e0a980670b71 0x1aca156c8310f91 0xf1414f42b19272))) (q (q (w 0x1e54602804c8577 0x285404742bf8f1a 0xb2e4c4835d05ca 0xa861e282a11002) (w 0x273c30d821b09d6 0xb4e19b892102ee 0xb4c150804d0ff9 0x5dc4e7861b0436)) (q (w 0x1b02150c3371242 0x104420642d39272 0x224235808085af 0x282422c806f08fa) (w 0xb2c50a86a10622 0x2624172881106ba 0x13c0e742d98436 0x17d405a404f8fa6)))) (q (q (q (w 0x2d619c8873062a 0x3ea0e7c8a10a6d 0x185c15c42db85c6 0x1ddc02f877885bb) (w 0xb863b387710e2a 0xbbe39580290fb9 0xf14178c7450531 0x164415842f5853e)) (q (w 0x193a0cec19d02ee 0x115c22f80bf00aa 0x1e432840bf87ee 0x35c45a42b188be) (w 0x1e1c17f83b085f7 0x1364136879085ff 0xc0e0c680fa8603 0xad61a884210569))) (q (q (w 0x9442c5816302ad 0x79c12f8163856a 0x28c15a816e860b 0xc5407d806f0c82) (w 0x3d2051c0c3015a 0x71c0e4806b00de 0x2e52056c9170186 0x2d1a0bdc17b00d6)) (q (w 0x2c6c3f0430f8752 0xc8e02487788637 0x3be235846d01dd 0x2be20f8195015d) (w 0x1a0404283cf02ad 0x46407d4157856a 0x1c456041198186 0xca658d8790864f)))))))) (q (q (q (q (q (q (q (w 0x2baa195c4db02d9 0x25fc59f4343967e 0xd160bb859115d6 0xd263bf897f0df1) (w 0x1944205845d04c9 0x10bc07d8119018a 0xd4657c803a84cb 0x202c40087450595)) (q (w 0x273c30d83150c82 0x1904150436382ee 0xafa150c27f062a 0x1fdc05142bf84fe) (w 0x65c15943658e8a 0xaf405782b2832f 0x1a0429082b5122e 0x1a4432084e5094e))) (q (q (w 0x2be15f8365062a 0xaf415982570171 0x14844b68917115a 0x1a44057872b0fca) (w 0x139425383150bea 0x28420b8362815f 0x27243e940a19016 0x14841e283c10f9e)) (q (w 0xa82050c27f0142 0x129c05780a107de 0xe8412980b08143 0x278457586850392) (w 0x27244d78315122e 0x1f943ee87e10a42 0x9fc05780a10e56 0x2be2dd81568143)))) (q (q (q (w 0x254057804903dd 0x21a433e88ad0a12 0x5dc1fd83370bfe 0x1e541e983330a42) (w 0xc1428440af8f12 0x2e63a287f709f2 0x55e0b884c7095d 0x2e40b1852704bd)) (q (w 0x81a05cc7450fee 0x35406881e7014e 0xec483806300ee 0x58e40387450fee) (w 0xcdc33e82210171 0x2e648b8aeb02ca 0x68e2c281a30399 0x68405c877d047e))) (q (q (w 0x198c0b2815702c6 0x2bac2c888690d22 0xc5422c80c9122e 0x1d14400880702ee) (w 0x28405784e50fee 0x95c0cb40b984fe 0x2bac348842104a6 0x1ce418a89170932)) (q (w 0x344094827c832f 0xec031807701aa 0x11b40ca819709b6 0x1a4412982570566) (w 0x5c18a891715d6 0xa0204fc4e5013e 0x1dd43b8871503a2 0x94c12b84f907ae))))) (q (q (q (q (w 0x2484210841f0492 0x2bac0cb86850d22 0x148418a83370932 0x139405c8521013e) (w 0x27e13f80a1015e 0x84426089870179 0x2004403880b1422 0x1a4433687f70e8a)) (q (w 0x1ce40cd40af862a 0x11640e840b99006 0x2e41f287fd10f2 0xacc210841f032a) (w 0x2bc29088ad0932 0x248448b896d02ca 0xcdc2fa86850d22 0x28413f809f062a))) (q (q (w 0x28741cf8280813f 0x22b40e884f902ca 0x24843318aeb13c2 0xfec2fa86850d22) (w 0xc5419b80c9122e 0x1f643f287dd0a42 0x27c16487df0e56 0x12ba04fc27f0142)) (q (w 0x1b92050c171032a 0x1eec057c707040a 0x16440bd896a8173 0x9440d1417b82ee) (w 0x10c12f419782ca 0xd1438782210196 0x6840cb86ed040a 0x164c33180a102c6)))) (q (q (q (w 0x32457581650b22 0x245c0bb84590666 0x1f1c4008795100e 0x27c13f87f70e8a) (w 0x16b2021c4d709ca 0x7bc2e982b3098e 0x1c643c4824904ae 0x22b4284809515d6)) (q (w 0xfec2fa86910cfa 0x1e3c1e98315066e 0x12240be40958a42 0x2e2050c4ff0896) (w 0x9fc1938b951412 0xd3c0bb861b0b22 0x104415984bf0142 0x1a1434881b304b2))) (q (q (w 0xc5448b8aeb13c2 0x135c02180950a42 0x202a021c27f013e 0xb4423e40958122) (w 0x28742928085091a 0x116429586170422 0x199404a88070982 0x2b3c48b88e3107e)) (q (w 0x1fdc3a288011016 0x4d402a824c812b 0x11b43fe873509ce 0x1cf42664055832a) (w 0x20541d080b0813f 0x15404f848b0d12 0x59419b89210d0a 0x27841968aeb04a6)))))) (q (q (q (q (q (w 0xc5434882b3032a 0x15648b80950a42 0xfec0e8839f10f1 0x15426087fd08b2) (w 0x94c159832d032a 0x1a14348892102ca 0xcdc48b8aeb13c2 0x10c04a8521062a)) (q (w 0x1a4411b404384fe 0x246c3d24055862a 0x1ea4290827f0f42 0x37422a40958086) (w 0x7ac0f3886304ba 0xdfc07288ff0dae 0x8dc20484c90996 0x63406583df0df2))) (q (q (w 0x1dfc3ce871d018a 0x1a44342866d0a42 0xeec19b867d062a 0x2a4404a80fb0f36) (w 0x1e8426b87a51392 0xc5434287a90a42 0x2aa04ac27f0086 0xf14125824d083e)) (q (w 0x1e8438e8055098a 0x148427c86850c82 0x1dfc0f383150d22 0x27841cf820280ab) (w 0x41a04fc0d90196 0x1e8c02a809f064e 0xcdc490868503a2 0x62c49883fb0f42)))) (q (q (q (w 0xc543488521012a 0x16443ce877f0f52 0x33c13f804302ee 0x2622021c043012a) (w 0x1f7202ac35d03e6 0x9543ca4095815e 0x2861948a0a813f 0x1fc0eb848b017d)) (q (w 0x1e243c682e50656 0x273c18a86850cda 0x2ae19b892102ee 0x86c05580d90519) (w 0xcdc4908043094e 0x27e18e809f04fe 0x28f40c082050f21 0x4cc037804d00f2))) (q (q (w 0x1e0c276830d0702 0x34c06b87190f12 0xbfc07d878505c6 0x19043c687850f1e) (w 0x36414b40ab862a 0x10c13f80ab01f6 0x10440dd409f813e 0x2be1f780288157)) (q (w 0x1e3438c8043013e 0xfbc17840b184fe 0xa417a87dc8173 0xfbc19b89210436) (w 0x7e407f87fc817f 0xa452e87e7012a 0x5dc2c88aeb02ca 0x248410d83330b26))))) (q (q (q (q (w 0x11b41594095866e 0x88404a40d388de 0x236c13287fc812b 0x248410d83ef0052) (w 0xec26d8095066e 0x34406583ef02d2 0x94c0648663122e 0x2fc21d8aeb04b2)) (q (w 0x10c166827f0172 0x25607d80b1013e 0x10c04f827f0171 0x21c45082ec8173) (w 0xd0c05c80490072 0xc542fa80c50196 0x3ec04f80950162 0x2561f781d8810f))) (q (q (w 0x9fc0218087013e 0x4cc4d483468087 0xc6a043c2e507fe 0xaa42ab409f973e) (w 0x2e60e482a68163 0x27e26c809f1801 0x42205cc2450171 0x4bc3c640bf80de)) (q (w 0x136c18684d481bb 0x5dc30d84d70f1e 0x39604f847f0f1a 0x23c1dd843d0a01) (w 0x17d439384a7009a 0x5dc4e7861b0d22 0x1f3c18a8641056a 0x23e40f380a6811f)))) (q (q (q (w 0x7c0688071164e 0x11640ab80fb0076 0x198c04787d109b6 0xccc06485cd0b26) (w 0x27c3e787850086 0x39414b80e50f96 0x98c505401f813e 0x44c044408f8142)) (q (w 0x16440a382e909d2 0x5dc1c88405082a 0x1c643c681230f1e 0x23c23f80a18f12) (w 0xb62047c01f013e 0x186c4e789210786 0x5dc19b86410742 0x29e18a8391082a))) (q (q (w 0x23c3e786490fa6 0x1f4a072c01f013e 0x17c3e840918122 0x1c9c3e587d30122) (w 0x14e400f80e5011e 0xab418e401f8086 0x42c560408f803e 0xd4c45a4091855a)) (q (w 0x1ac02d40e586b2 0xb9409984ed0626 0x1f7c55f80910fc2 0x1cac3ec87c9011e) (w 0x7e04f801f0fba 0x28a02dc0dd0f09 0xf44047c73d0fde 0xc542fa84d90602))))))) (q (q (q (q (q (q (w 0x86c3f380a28123 0x13204fc3371242 0x48c05340dd82de 0x29e1f7878d0f22) (w 0x1e415a80d301b9 0x1a84061806f00d6 0xc54348864105ca 0x86c04f8177139e)) (q (w 0xcac05383371242 0x1e3203cc091003e 0xcdc490821b0052 0x86c01487fc814f) (w 0x27a06ec3371242 0x248410d80a70052 0x1e404883ef066e 0x5cc1c54079803e))) (q (q (w 0x1c40e184dd0fbe 0x1e1c3f084e10076 0x27e03c809189b2 0xc2c179848d012d) (w 0xb241c28a1108fa 0x3ec06584df0fbe 0xcac3f08b1b0076 0x324490866305ca)) (q (w 0x1f7418a8691066e 0x1e1c00f83ef013e 0x2ba04bc0790fb2 0x24404fc7dd0e56) (w 0x7e03c801f012e 0x9f203cc7eb0169 0x91411f819101a2 0x25b4531802b04e2)))) (q (q (q (w 0x17d439e87ef122e 0x2fc1998593062a 0xae0f581770b22 0x49c0958aed0e71) (w 0x1d9438a80a28123 0x4940a940978ee2 0x17040e040a382c2 0x45c10540ff889e)) (q (w 0x3fe08f80fe8217 0x48e12083b10c91 0x49e4148bb90631 0x22a097c0010075) (w 0x28c115408b878a 0x28e0f58ab101a2 0x70208ec11d0469 0x4ce07f824307c6))) (q (q (w 0x18a09ac1eb00ed 0x1dba0a9c027067e 0x720b0c027012e 0x34c086401d8fce) (w 0x52c0df81b90456 0x354048801d07b6 0x17941e38260803b 0xbb404582751402)) (q (w 0x1cf43f080f30202 0x5cc01382a5003a 0x163418a869100ba 0xccc2c985cd066e) (w 0x1b408280d1018a 0xec0bb85910212 0x6fc0dc810c803b 0x9fc00e816081e7))))) (q (q (q (q (w 0xec0a9805c803b 0x1b40794101803a 0x52c24087cb0456 0x36406a807f07b6) (w 0xcdc2c681731066 0x40403183330b9a 0x7401d805d04fe 0x7404b8000803b)) (q (w 0x5c428a4063804e 0x11642848ad90986 0x8ac00c80670146 0x68404880c31562) (w 0x35419b867d0b1a 0x1422033c1eb01a2 0x1cf422c815703ee 0x16340f580670ffa))) (q (q (w 0xce433183370cfa 0x19e06880d504fe 0x43c0298a7710cd 0x9fc46d86e51002) (w 0x364048802880a7 0xeec1e38053011e 0x174033808b05da 0x314031801d0002)) (q (w 0x4140bb8591024e 0x626f81770b22 0x53c061801b119d 0x5b200ec3371242) (w 0x4ac15840018002 0x5b426d800080a7 0x12b40f681928003 0xdfc183850d099e)))) (q (q (q (w 0x1e1420884090816 0x1e1c3b280a11312 0xcdc33e83150c82 0xf4c3c883390cc6) (w 0x1e3c01380c3043e 0xf413f80010f1a 0x413f878f07a6 0x29a01ec0c50342)) (q (w 0x1c643c484eb00aa 0x186c2c883150c82 0xf402ac79102ee 0x414000827f0f0e) (w 0x14201ec1770b22 0x8ac03681ed03ca 0x2ca419b858d0186 0x1e3c3c4851d091e))) (q (q (w 0x1d940a583371242 0x14613f878d004e 0x1b4034820f0259 0x3ec061822b0452) (w 0xf401d814b00a2 0xcdc2c687650f1a 0x43c8827f004e 0x15407d40018656)) (q (w 0x41c01f8316807b 0x7ec000403f80d6 0x1b74141833a8003 0x11fc03f8833175a) (w 0x314085405181f6 0x84a02ac00101f6 0x47c07c813303a6 0x3ec0618065174e)))))) (q (q (q (q (q (w 0x9fc0fd84e30002 0x754109406380aa 0x18c08e823902da 0x9a2031c0550002) (w 0x1540008063023e 0x1b5419d879480ab 0xeec028878d0f22 0x1540da822f002a)) (q (w 0x40138039022e 0x164402a819f04fe 0x5602a82db02ee 0x77415b821904f1) (w 0x45c0a68205004e 0x5402a8001033a 0x101a00ac05505b6 0x32c3d686fd085e))) (q (q (w 0xb0c16280c501b2 0x543c180fb00a3 0xf1409140018002 0x133a00ac30f0642) (w 0x19f4286837f154e 0x61401d4055866e 0x1960aa803a80c7 0xea033c1830075)) (q (w 0xf8401d4069835e 0x1fe1cc803a80db 0xea047c1590075 0x100401d40978476) (w 0x29e0af803a8143 0xea011c0230075 0x1f401d40d1830e 0x366370803a80fb)))) (q (q (q (w 0xea079c1390075 0x4021403b809e 0x11bc2348508809f 0x4194877e8203) (w 0x400f877e820f 0x107c08c80e08217 0xad44c4803f0d1a 0x1e6c3d280e196be)) (q (w 0x129c000871d0f42 0xccc42683150c82 0x19f408081770c36 0x2d408581eb066e) (w 0x129c19b867d0202 0x42e0b4810b03d6 0x93c086c115045d 0x1e5c08581ad0df2))) (q (q (w 0x134430d877f03d6 0x419985930f4a 0x46c359410f809e 0x144448b86d50396) (w 0x22405580b2822f 0xdc0a280c5018e 0x45c084810500b6 0x273c2fa8691017e)) (q (w 0x1e4426883150b22 0x1c643c487830f1a 0x2d2055c10f0216 0x7ac19b867d0202) (w 0x2ae08784a70156 0x2aa059c22f0d65 0xf43c340ab82d2 0x186c070403d8156))))) (q (q (q (q (w 0xccc0bb8641109a 0x1e843cd87a5062a 0x129c000871d0f3a 0x1a4406980ac816b) (w 0x14c59840ad862a 0x2b43fe80bf0232 0x248442680fb01aa 0x7a41118129066e)) (q (w 0xccc2c9823f03f2 0x17d44b6891702ca 0x14e18a869101a6 0x2ac0278539094e) (w 0xf60b4803d016a 0x1e3438c80ab015d 0xc6449c80b2815b 0x1dfc3c880ad022e))) (q (q (w 0x2ac11084630002 0x13c199884d007a 0x14c0008094807b 0x2ac0278539094e) (w 0x20a43cc4095807a 0x14e425380530002 0x13c199884d0156 0x135c0b48095007a)) (q (w 0x2e343d4403d89ba 0x3d422c815680a7 0x213408280d50146 0xce433183330bc2) (w 0xcdc33e81eb0202 0x143418382d6812b 0x1e8c49889711312 0xc54320879b0f4a)))) (q (q (q (w 0xce433183370cfa 0x8fc0e389e48147 0x25c402081f1122e 0x1dfc3c880b91652) (w 0x1e243c683d30f1e 0x198c18a85f50002 0x1ff2020c03d0672 0x12344cb40ab8282)) (q (w 0xc2c08c80850302 0x24c429789710a4a 0x1c743d087a50f46 0x40419c86630442) (w 0x2b619b867d03d6 0x4245c880190129 0xc542fa80910172 0x1e419985e1109a))) (q (q (w 0x4056802b015a 0x1e8a00cc041007a 0x1e843d287990972 0x10608380188057) (w 0x14d41ed84e7146d 0x1e843d287a31262 0x2c6c40140798442 0x198c00c804100f2)) (q (w 0x173419b89210672 0x1dc000803d0666 0x300400c804103d6 0x1dfc09a87a28033) (w 0x10601e80190002 0x200a03cc0190652 0x1e40f58b1b00ee 0x66020803d0032))))))))) (q (q (q (q (q (q (q (w 0x64027853900bd 0xf438c87890f1e 0x1063c880010efe 0x21203bc001003d) (w 0xad408c841f05ee 0x1042758989127e 0x1e8c3d2879d0e3a 0xc5433686410f36)) (q (w 0x1de03b8001007a 0x4199884d0691 0x82c08a824e80f3 0x11fc07d8799018a) (w 0x1e5c03b804100f2 0x21600081770c36 0x1e423f82650f31 0x1e8c3d2871d0082))) (q (q (w 0xce433180770032 0x21423c8001007a 0x113c208850080f3 0x17a042c3e70222) (w 0x1c2438587030dde 0x10400c8285010a 0x13c29c807900ee 0xf418a86910bea)) (q (w 0x1ba4366805e8083 0x10428880d30dce 0x13c29c83150d22 0x2b0401e801900f2) (w 0xae448b401982d2 0x724107817a807b 0x245c5818aeb0322 0x9ca020c0cb12d6)))) (q (q (q (w 0x46405e40778002 0x13ac20a899705ee 0x1e943ce871d0efe 0x7c3cd8b5f0f46) (w 0x1c2200fc00103f6 0x8203cc7eb0082 0x25fc02686f90776 0x86000877f049e)) (q (w 0x39c0448a150375 0xc4c01b806f0796 0x1b5407d80c3009a 0xb9435986a101f2) (w 0x1c643c487830c5a 0xccc2ff835710d6 0x5dc4e783150d22 0x1460288104810b))) (q (q (w 0x2c204ac115045e 0x11f4244804d0776 0x25403c845905ca 0xccc4268357107e) (w 0x218416340799416 0x122400f804d0776 0xcf4361845908fa 0xb941ab883f10d6)) (q (w 0x84042807904d2 0xccc426835710d6 0x13600f804f1416 0x1e63c680950b01) (w 0x1e8403c862d0d81 0x213400f8001009a 0x3ea026c04f0666 0x7c028810d156e))))) (q (q (q (q (w 0x13c028c333109a 0x1ccc3614079809a 0x21ac505833d0d72 0x1e40bb863906ae) (w 0x6a202dc04d00b6 0x16c3c6883300a2 0x13c199884d009a 0x4ec04a8150809b)) (q (w 0xccc426801f0f22 0xa2026c04f009a 0xd5c41f83ef0436 0x17c3d04029809a) (w 0x10c29c87e70e6a 0xa450587fb0002 0x1341f780dd009a 0x1bd407b80408053))) (q (q (w 0x1de401c876d067e 0x43b387650ee2 0x66014801f0032 0x21a020c0010605) (w 0xc3427682e306a6 0x1e0c3c2878f021a 0xd5c43587190f12 0x14202dc1770c72)) (q (w 0x282c02d80518052 0x16e00f8029009e 0x24431686bd00bd 0x4020805b007a) (w 0x13c50585390052 0x14401d403d809a 0xa4027803d0f22 0x17c3fd40198032)))) (q (q (q (w 0x1f9c02185391416 0x643fe87a10e6a 0x1be200cc04d0002 0x43bf8071172a) (w 0x401087a08053 0x203c48b4021803e 0x7c000810d0077 0x2c6c06d403d8032)) (q (w 0x21ac2c88021007a 0x4027835702ee 0x40c740218032 0x64000803a807b) (w 0x43455b81428077 0xf4194801f0076 0x8402781770b22 0x2c6c3e040218032))) (q (q (w 0x6400080210f2e 0x1da010cc010033 0xa4086823309ba 0x17442c88019003e) (w 0x13c1ab887d0002 0xa60108b1b0042 0x406d810d0695 0x8402780290666)) (q (w 0x9b43e0401f803e 0x400c801f0f2e 0x9ec000c1691582 0x7e14a80008033) (w 0x9aa010cb291001 0x1ddc40381ab11fa 0x133a014c3150d0a 0x202a01dc69f1122)))))) (q (q (q (q (q (w 0x18cc28a40218042 0x14c4383403d8fba 0x10e0b580419652 0x10c055803b0e15) (w 0xccc426816b003e 0xee505812f00ba 0xa3c03f82090d6d 0x150c021c00112fa)) (q (w 0xee505803b009b 0x201ec03d0fbd 0xa44000404f83be 0x16e031800080a3) (w 0x202ec21d0001 0x3ac000406381da 0x1de074800080e3 0x203cc2890001))) (q (q (w 0x640bc4085851e 0x2460ff8000810f 0x204ac17f0001 0xa4c000406780ce) (w 0x2be0fe8000815b 0x2058c2870001 0xb5400040b38516 0x2a60548000816b)) (q (w 0x205cc3950001 0x64052407f80fe 0x2f60ba8000814b 0x2063c1a70001) (w 0x6406f40cb88c2 0x3560ae800081a7 0x206dcb430001 0x124c00040dd952a)))) (q (q (q (w 0x3860e2800081bf 0x2011c0230001 0xdbc00040d181a2 0x3a6277800081cf) (w 0x2012c0250001 0x27400040eb844a 0x1f603e8000813b 0x2076c97d0001)) (q (w 0x300c00040d981b2 0x6049800081eb 0x85a019c0190065 0xb2c3fd40198032) (w 0xfbc3ef88030e72 0xd5c43583150c82 0x24e5058177139e 0x2624183841101b9))) (q (q (w 0x190402084c10962 0x1061ab8665062a 0x7b420a80d31435 0x1dc06e80550822) (w 0x213405f83ef01e2 0x133c18883070666 0x76c12281cc80ab 0x2ec40fa896d1266)) (q (w 0x2ac28a84c700aa 0x1cf43f787a50ffa 0x1a442fa80410ef2 0x282c049803d062a) (w 0x1ac201dc16b0076 0xf63b387790c5a 0x132020c5310e11 0x48201dca0b0076))))) (q (q (q (q (w 0x13606c805d0536 0xa6202ac36d0a35 0xfbc019808b024a 0x32c03080170666) (w 0xc54320830f0822 0xec03381cf013e 0x25405c81b6802f 0xec50580170d06)) (q (w 0xce02c8350802f 0x12402982bb025d 0x278c18a85f500fa 0x14e19981cf109a) (w 0x213408480330455 0x14c437a40338bc2 0x7c04780330ef2 0x19643d2405983c2))) (q (q (w 0x1860d987550f46 0x164030803305c1 0x14e404280a903c2 0x213418a85f513c6) (w 0x2e41f782ef0666 0x282c341801700a6 0x19c1d340178076 0xee059804b000a)) (q (w 0xd7404b8a490721 0x12c01d809100a7 0x96c3ee403b8046 0xd5c41f80598fbe) (w 0xdfc27b86de80c3 0x80405a80e7012e 0x5dc4e780610122 0x282c341803b0fca)))) (q (q (q (w 0xee03380170046 0x1dc0d28ba10081 0xc543488023010a 0x10403c83a68083) (w 0x1060258003000a 0x20fc02080590fc9 0x12a020c02306ae 0x2922025c02300a6)) (q (w 0x1f743968533012e 0xdfc0bb89cf0096 0x24410080b501a2 0x5c341803b0082) (w 0x99c023403b9416 0xec020c095036e 0x18445ad4047802e 0x26a025c0270e3e))) (q (q (w 0x19404b80f30176 0x344038804b0002 0xec02380e1010a 0x8f4226404b802e) (w 0x9c051805395d6 0x12c505807903c2 0x3ca025c0170076 0x1aec000805980ca)) (q (w 0x31403880830e5a 0x1aea000c08501a2 0x18c04180f500b2 0x405e82ab018a) (w 0xc541ab86910cca 0x8c02587df0592 0x5c01d80471416 0x19401281b08003))))))) (q (q (q (q (q (q (w 0x34415181370332 0x404882010886 0x1a0c01d804701c2 0x600b80271416) (w 0x141a00bc12f03c5 0x2012c3d7151e 0xf9419140019582 0x7e00f81a48077)) (q (w 0x11e05889c50141 0x418a86410029 0x545058016802b 0x1ff407187d2802b) (w 0x12e17c87d2802f 0x13ac4c4844903e5 0x1904199884d06ba 0x19940bb861b062a))) (q (q (w 0xc5433680ef06ae 0x2042d8808680b3 0x196420f89870322 0x262401f8b290982) (w 0x1f4c3e787d1056a 0x1904199884d0f96 0x5dc30d83150cda 0x4241a083f8807f)) (q (w 0xfc3468417070e 0xccc0bb884d0c72 0x22d41ad40619416 0x200c05f83d9082e) (w 0xa5c02c873d0fde 0x42414f80370786 0xc544268641020a 0x40308a0b0666)))) (q (q (q (w 0x64164805e806f 0x199408980bf09d2 0xccc1ab879b109a 0x14e450587df025e) (w 0x1cac3ec87e1002a 0x2b0400080370f92 0x5dc4e78354802b 0x112400d8088806f)) (q (w 0x262444a814709d2 0xd7427584050226 0x19b430d866501de 0xdc01f884d0c82) (w 0xccc18a817706ae 0x5450580010046 0x11640c480188037 0x2b0400d4019861a))) (q (q (w 0x199408980188037 0x13a41ab85910c36 0x1f743e487df02ee 0x660008a0b0036) (w 0x450586830139 0x1b0a000c0150032 0xb4c19e836d04b6 0x186c2c880ff0212)) (q (w 0x561ab883f02ee 0x33c01480490041 0x94560802f002a 0x273c33e83b50776) (w 0x5dc19b837f0bea 0x16c06c86b7062a 0x56000807f02d6 0x5600a8a0b0085))))) (q (q (q (q (w 0x1a00cc03b019d 0x16c1d3400780a2 0x1fc00a800501d2 0x10ac13b8408802b) (w 0x86033804c8037 0x4c407680ad0019 0x1a0c01080850152 0xbaa006c0151416)) (q (w 0xe40758111072e 0x2140f0800d014e 0x5450586830042 0x279a006c0990002) (w 0x112a012c1770776 0x18c2017c40b063e 0x8c411383130492 0xde19985e10186))) (q (q (w 0xde01b80551001 0x54000801b008d 0x3b4056813c802b 0xf34213401b810a) (w 0xdc4e780f9076a 0x2140f0801b02ee 0x1adc1bf801500fa 0x4505800d0006)) (q (w 0x5621b87a2801b 0xde3e78b290fa1 0xee04a8051036d 0x164408280cd003d) (w 0x364005803702ee 0x340008a0b02d6 0xa42608516803f 0x282c0b5800b003e)))) (q (q (q (w 0x2b0406c800d0002 0xde01b87d2803f 0x5a003c095000d 0x1c01485170982) (w 0x282c1ab866502d6 0x1e006801f1582 0x2b407480ed0021 0x640144011800e)) (q (w 0x282c18a85f50022 0x1e560800700fa 0x19c02e807b008d 0x111402781b68023) (w 0x1402d8683012a 0x3434180070022 0x255437a401180b6 0x64405240178eee))) (q (q (w 0x13042698a2d09d2 0x1e843d18113003a 0x19b42fa80490f32 0x660bb8591062a) (w 0x5e3b68039002d 0x18e400b80330665 0x7604281e102ee 0x7404780190f49)) (q (w 0x2a400080170092 0x18e418a85f501da 0x34505808502ee 0x2b04003801100fa) (w 0xec00d40078a86 0x28443fd400d8a86 0xe9c1dc800b05ca 0x104400680c9114a)))))) (q (q (q (q (q (w 0x1adc1bf89d7005e 0x282c03f8177139e 0x462a18ac10002 0xdc18482df0ff5) (w 0x78457480328033 0x640b58333010a 0x5dc4e788bf002e 0x32400086630056)) (q (w 0x150c008800d1416 0xabc1f840119582 0xbc19780d106fa 0x282c56084090816) (w 0x19c02280a6802f 0xabc20786b70006 0x70406d82fd0aa2 0x282c0b38017085e))) (q (q (w 0xe036829d0172 0x2ef200bc095036d 0x29c15189b9005a 0x17200cc0db002e) (w 0x36c00c807300ea 0xccc019803c8033 0x6400b89b903c2 0x112c21781c101b6)) (q (w 0x2e4560800d0006 0x4003801100da 0xcc41bf80248007 0x400380030206) (w 0xb042fb40038a86 0x245a00bc16706ee 0x2c189863105ba 0x2e090844506fe)))) (q (q (q (w 0x89c11e81490aad 0xc9428f800b03c2 0x17842258017149a 0xc50580310666) (w 0x340088ac100da 0x2a8200cc001000e 0x2c1be81e11332 0xccc2f08017066a)) (q (w 0x2e1af83250a3e 0x3f45b284fd0e11 0xc9428f800b08a6 0x1ab400c841106be) (w 0x22942c88031052e 0x3407d80c902ee 0xc505806d1582 0x2e00080070022))) (q (q (w 0x89c36c82470dcd 0xc414b81e107e6 0xdfc5d5812101f6 0x273c2f089d7076e) (w 0x5dc199851f027e 0xeec1ee83e7064a 0x282c03680030016 0x1c00680111582)) (q (w 0x8b422640038002 0x97c1f286c2800f 0xba005c0b701f2 0x852006c1c107da) (w 0xb3c1b084111422 0x6dc106800b001a 0x245c0b281c70396 0x8c110800115d6))))) (q (q (q (q (w 0xe4c04a83150d22 0x33c03386b701b2 0x1a0c0108003004e 0xe9c06a400d9416) (w 0xc033800d000a 0x1b9a002ca0b0d06 0x71c0e5800b07ca 0x245c12b825904a6)) (q (w 0x37c03e80cf15d6 0x9c1108001000a 0x600180231416 0x54034805715d5) (w 0x9c0b583570cca 0x40018683013a 0xc04a80bd1416 0x37c063815a800b))) (q (q (w 0x1f41ab883f0096 0x282c000800501be 0xa000c0030046 0x1c0d840058082) (w 0x66406083a7008a 0x37c04280af017a 0xac0298084800f 0x37c00383570cca)) (q (w 0xc0138001000a 0x30042a18ac11416 0xe004800182d2 0x2002c00f0001) (w 0x1c8400040078026 0x2e3da80008013 0xbec1ad83a10069 0xd641a982e704de)))) (q (q (w 0x23444a834d01ae 0x16440de861b061a 0x240bb8639139e 0x1c44440400d8016) (w 0x3e0008a0b0f7a 0xb9427680e50625 0x1ef4006806b00de 0x2c00787ad1416)) (w 0x18040b480010012 0x1c000827f0f76 0x5a45608003000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h11 h15 h16 h31 h39 h43 h55 h59 h61 h62 h79 h84 h94 h95 h107 h119 h123 h125 h126 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2576581 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4156,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1277,Z2307,Z3620⟩,⟨Z392,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z719,(R u98 Z1839 98),Z2912,Z3952⟩,⟨Z1058,(R u43 Z2065 43),Z3318,Z4051⟩⟩,⟨⟨(R u65 Z117 65),Z1341,(R u62 Z2343 62),Z3703⟩,⟨(R u65 Z450 65),(R (R u94 Z1551 94) u126 126),Z2690,Z3883⟩,⟨(R Z825 u79 79),Z1905,(R u62 Z2966 62),Z3990⟩,⟨Z1129,(R u34 Z2128 34),Z3460,Z4073⟩⟩,⟨⟨(R u1 Z213 1),Z1397,(R (R Z2458 u16 16) u47 47),Z3758⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),(R u62 Z2755 62),Z3912⟩,⟨Z917,(R u39 Z1962 39),Z3091,Z4011⟩,⟨Z1190,(R u43 Z2227 43),Z3525,Z4096⟩⟩,⟨⟨(R u39 Z307 39),Z1420,Z2525,Z3800⟩,⟨Z650,(R u39 Z1752 39),(R u127 (R u119 Z2850 119) 127),Z3932⟩,⟨(R u18 Z972 18),(R u39 Z2021 39),(R u62 (R (R Z3199 u30 30) u61 61) 62),Z4031⟩,⟨Z1235,Z2265,Z3579,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4162,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1285,(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z403,(R u94 Z1479 94),Z2647,Z3860⟩,⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R u39 Z1854 39),(R (R Z2934 u59 59) u61 61),Z3956⟩,⟨Z1070,(R u43 Z2077 43),Z3327,Z4057⟩⟩,⟨⟨Z139,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2351,Z3719⟩,⟨Z472,(R (R (R Z1629 u16 16) u30 30) u31 31),Z2707,Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),(R u62 Z2977 62),Z3998⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3465,Z4077⟩⟩,⟨⟨Z249,Z1401,Z2474,Z3763⟩,⟨(R u15 Z620 15),(R u34 (R Z1729 u2 2) 34),(R u62 Z2767 62),Z3916⟩,⟨Z934,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3096 u59 59),Z4017⟩,⟨Z1200,(R u43 Z2231 43),Z3540,Z4124⟩⟩,⟨⟨(R u15 Z314 15),Z1426,(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨Z654,(R u39 Z1765 39),Z2875,Z3936⟩,⟨(R u18 Z985 18),Z2029,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4036⟩,⟨Z1247,Z2269,Z3591,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1303 18),Z2329,Z3670⟩,⟨(R u1 Z423 1),(R u94 Z1527 94),Z2655,Z3873⟩,⟨Z816,(R u39 Z1868 39),Z2947,Z3981⟩,⟨(R u18 Z1077 18),Z2096,Z3337,Z4061⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1381,Z2362,Z3733⟩,⟨Z541,(R u94 Z1644 94),(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),Z2995,Z4003⟩,⟨(R Z1176 u95 95),(R u43 Z2172 43),Z3491,Z4086⟩⟩,⟨⟨Z288,Z1406,(R (R Z2485 u111 111) u128 128),Z3774⟩,⟨(R u15 Z630 15),(R u98 Z1736 98),Z2783,Z3922⟩,⟨Z938,(R u39 Z2013 39),(R (R Z3118 u123 123) u128 128),Z4021⟩,⟨Z1211,Z2236,Z3553,Z4128⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1433,(R u98 (R u82 Z2577 82) 98),Z3828⟩,⟨Z671,(R u34 Z1801 34),(R Z2883 u55 55),Z3942⟩,⟨Z1032,Z2052,(R u63 (R u62 Z3268 62) 63),Z4042⟩,⟨Z1259,Z2281,Z3596,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u94 (R u82 Z1325 82) 94),(R u62 Z2335 62),Z3684⟩,⟨(R u65 Z443 65),(R u94 Z1534 94),Z2671,Z3879⟩,⟨Z820,Z1887,(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2114 u107 107),Z3363,Z4069⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1392 u95 95) u123 123),(R Z2380 u126 126),Z3739⟩,⟨(R (R Z586 u11 11) u16 16),Z1659,(R u119 Z2738 119),Z3908⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),Z3071,Z4007⟩,⟨Z1186,(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),Z3505,Z4091⟩⟩,⟨⟨Z300,Z1413,Z2499,Z3791⟩,⟨(R u15 Z634 15),(R u98 Z1742 98),(R u127 (R u119 Z2837 119) 127),Z3926⟩,⟨(R Z964 u84 84),(R u39 Z2017 39),(R Z3123 u128 128),Z4027⟩,⟨Z1223,Z2242,Z3574,Z4133⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z1444 u84 84),Z2594,Z3832⟩,⟨(R (R Z697 u16 16) u30 30),(R u98 Z1828 98),(R u119 Z2892 119),Z3946⟩,⟨Z1044,Z2057,(R u63 Z3272 63),Z4046⟩,⟨Z1265,(R (R Z2297 u47 47) u61 61),Z3616,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4158,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1280,Z2309,Z3632⟩,⟨Z400,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R u98 Z1840 98),Z2920,Z3953⟩,⟨Z1063,(R u43 Z2067 43),Z3321,Z4052⟩⟩,⟨⟨(R u65 Z125 65),Z1343,(R u62 Z2345 62),Z3706⟩,⟨(R u65 Z452 65),(R (R u94 Z1552 94) u126 126),(R Z2696 u84 84),Z3884⟩,⟨Z830,(R u34 Z1906 34),Z2969,Z3991⟩,⟨Z1132,(R u34 Z2134 34),Z3462,Z4074⟩⟩,⟨⟨Z218,Z1398,(R (R Z2459 u16 16) u47 47),Z3759⟩,⟨Z617,(R u98 (R u65 Z1692 65) 98),Z2757,Z3913⟩,⟨Z922,(R u39 Z1965 39),(R Z3092 u59 59),Z4012⟩,⟨Z1191,(R u43 Z2228 43),Z3536,Z4097⟩⟩,⟨⟨(R u15 Z308 15),Z1421,Z2537,Z3803⟩,⟨Z651,(R u43 Z1754 43),(R u119 (R Z2855 u103 103) 119),Z3933⟩,⟨(R u18 Z974 18),Z2025,(R u62 (R (R Z3200 u30 30) u61 61) 62),Z4032⟩,⟨Z1236,Z2266,Z3582,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4163,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1286,(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨Z404,(R u94 Z1481 94),Z2652,Z3861⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R u39 Z1855 39),(R (R Z2935 u59 59) u61 61),Z3957⟩,⟨Z1072,(R u43 Z2080 43),Z3328,Z4058⟩⟩,⟨⟨Z146,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2356,Z3721⟩,⟨Z486,(R (R (R Z1630 u16 16) u30 30) u31 31),Z2719,Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1917 34),(R u62 Z2978 62),Z3999⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),Z3467,Z4083⟩⟩,⟨⟨Z275,Z1402,(R (R Z2482 u111 111) u128 128),Z3764⟩,⟨(R u15 Z621 15),(R u98 Z1730 98),(R u62 Z2768 62),Z3918⟩,⟨Z935,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3111,Z4018⟩,⟨Z1202,(R u43 Z2232 43),Z3542,Z4125⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1427,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨Z663,(R u43 Z1766 43),(R Z2880 u55 55),Z3937⟩,⟨Z1023,Z2030,(R u63 (R u62 Z3265 62) 63),Z4037⟩,⟨Z1248,(R Z2271 u107 107),Z3593,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1316 82),Z2330,Z3680⟩,⟨(R u1 Z424 1),(R u94 Z1528 94),Z2656,Z3874⟩,⟨Z817,Z1872,Z2948,Z3982⟩,⟨(R u18 Z1083 18),Z2097,Z3339,Z4062⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1388 u95 95),Z2364,Z3735⟩,⟨Z546,(R u94 Z1646 94),(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),Z3001,Z4004⟩,⟨Z1182,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3493,Z4088⟩⟩,⟨⟨Z293,Z1407,(R (R Z2486 u111 111) u128 128),Z3784⟩,⟨(R u15 Z631 15),(R u98 Z1737 98),Z2789,Z3923⟩,⟨Z940,(R u39 Z2014 39),(R (R Z3119 u123 123) u128 128),Z4024⟩,⟨Z1216,Z2239,Z3559,Z4129⟩⟩,⟨⟨Z329,Z1436,(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨(R (R Z692 u16 16) u30 30),(R u34 Z1802 34),(R Z2884 u55 55),Z3943⟩,⟨Z1038,Z2053,(R u63 Z3269 63),Z4043⟩,⟨Z1260,Z2283,Z3613,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1329 82),(R u62 Z2337 62),Z3686⟩,⟨(R u65 Z446 65),(R u94 Z1538 94),Z2673,Z3880⟩,⟨Z821,Z1898,(R Z2962 u123 123),Z3986⟩,⟨(R u82 Z1114 82),Z2117,Z3434,Z4070⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1393 u95 95) u123 123),Z2435,Z3745⟩,⟨(R (R Z587 u11 11) u16 16),(R u34 (R u1 Z1663 1) 34),Z2745,Z3909⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),Z3085,Z4008⟩,⟨Z1187,Z2223,Z3517,Z4092⟩⟩,⟨⟨(R u39 Z304 39),Z1414,Z2511,Z3792⟩,⟨Z637,(R u98 (R Z1745 u66 66) 98),(R u127 (R u119 Z2841 119) 127),Z3927⟩,⟨(R Z965 u84 84),(R u39 Z2018 39),(R u62 Z3188 62),Z4028⟩,⟨Z1224,Z2243,Z3575,Z4134⟩⟩,⟨⟨Z353,Z1447,Z2610,Z3835⟩,⟨(R u94 Z700 94),(R u98 Z1836 98),Z2897,Z3947⟩,⟨Z1046,(R Z2059 u103 103),(R u63 Z3273 63),Z4047⟩,⟨Z1268,(R (R Z2299 u47 47) u61 61),Z3617,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4159,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1282,(R (R Z2323 u111 111) u125 125),Z3633⟩,⟨Z401,(R (R Z1473 u31 31) u61 61),(R u119 Z2627 119),Z3858⟩,⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R u98 Z1841 98),Z2932,Z3954⟩,⟨Z1064,Z2070,Z3323,Z4055⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1363 u31 31) u59 59),(R u62 Z2348 62),Z3716⟩,⟨Z455,Z1606,(R Z2697 u84 84),Z3885⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),(R u62 Z2971 62),Z3992⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3463,Z4075⟩⟩,⟨⟨(R u65 Z233 65),Z1399,(R (R Z2460 u16 16) u47 47),Z3760⟩,⟨Z618,(R u98 (R u65 Z1694 65) 98),(R u62 Z2761 62),Z3914⟩,⟨Z924,(R u39 Z1971 39),(R Z3093 u59 59),Z4013⟩,⟨Z1192,(R u43 Z2229 43),Z3538,Z4098⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1423,Z2538,Z3806⟩,⟨Z652,(R u43 (R u39 Z1763 39) 43),Z2859,Z3934⟩,⟨(R u18 Z981 18),Z2026,(R u62 (R (R Z3201 u30 30) u61 61) 62),Z4034⟩,⟨Z1239,Z2267,Z3586,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4165,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1288,(R Z2327 u125 125),Z3661⟩,⟨Z405,Z1490,Z2653,Z3866⟩,⟨Z814,(R u39 Z1866 39),(R (R Z2938 u59 59) u61 61),Z3958⟩,⟨Z1074,Z2083,Z3333,Z4059⟩⟩,⟨⟨Z174,Z1369,Z2357,Z3722⟩,⟨Z497,(R (R Z1631 u16 16) u31 31),(R (R Z2721 u55 55) u61 61),Z3899⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),Z2989,Z4000⟩,⟨(R u119 Z1162 119),(R u98 Z2157 98),Z3488,Z4084⟩⟩,⟨⟨Z276,Z1403,(R Z2483 u111 111),Z3765⟩,⟨(R u15 Z622 15),(R u98 Z1732 98),Z2776,Z3920⟩,⟨Z936,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3113,Z4019⟩,⟨Z1205,(R u43 Z2233 43),Z3543,Z4126⟩⟩,⟨⟨(R u15 Z317 15),Z1430,(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨Z664,Z1799,(R Z2881 u55 55),Z3938⟩,⟨Z1025,Z2031,(R u63 (R u62 Z3266 62) 63),Z4040⟩,⟨Z1251,(R Z2273 u107 107),Z3594,Z4144⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u94 (R u82 Z1319 82) 94),Z2331,Z3682⟩,⟨(R u1 Z426 1),(R u94 Z1529 94),Z2664,Z3875⟩,⟨Z818,Z1877,(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨(R u18 Z1089 18),Z2109,Z3341,Z4063⟩⟩,⟨⟨Z194,(R (R Z1389 u95 95) u123 123),Z2368,Z3737⟩,⟨(R (R Z560 u79 79) u107 107),Z1649,(R u119 Z2727 119),Z3903⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),(R Z3016 u126 126),Z4005⟩,⟨Z1184,(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),Z3495,Z4089⟩⟩,⟨⟨(R Z296 u66 66),Z1410,(R Z2487 u128 128),Z3787⟩,⟨(R u15 Z632 15),(R u98 Z1739 98),Z2795,Z3924⟩,⟨Z960,(R u39 Z2015 39),(R (R Z3120 u123 123) u128 128),Z4025⟩,⟨Z1217,Z2240,Z3560,Z4130⟩⟩,⟨⟨Z332,Z1439,(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨(R (R Z694 u16 16) u30 30),(R u34 Z1810 34),(R u119 Z2886 119),Z3944⟩,⟨Z1039,Z2054,(R u63 Z3270 63),Z4044⟩,⟨Z1262,Z2285,Z3614,Z4148⟩⟩⟩,⟨⟨⟨(R Z113 u11 11),(R u94 (R u82 Z1331 82) 94),(R u62 Z2339 62),Z3688⟩,⟨(R u65 Z447 65),(R u94 Z1540 94),Z2678,Z3881⟩,⟨Z822,(R Z1900 u103 103),(R (R Z2964 u123 123) u125 125),Z3987⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u34 Z2119 34),Z3445,Z4071⟩⟩,⟨⟨(R u1 Z211 1),Z1394,Z2446,Z3749⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),(R Z2751 u125 125),Z3910⟩,⟨(R u82 Z914 82),Z1955,Z3086,Z4009⟩,⟨Z1188,(R u43 Z2224 43),Z3521,Z4094⟩⟩,⟨⟨(R u15 Z305 15),Z1415,Z2512,Z3794⟩,⟨Z638,Z1746,(R u127 (R u119 Z2843 119) 127),Z3930⟩,⟨(R Z966 u84 84),(R u39 Z2019 39),(R u62 Z3191 62),Z4029⟩,⟨Z1228,Z2261,Z3577,Z4135⟩⟩,⟨⟨Z363,Z1464,(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R u94 Z713 94),(R u98 Z1837 98),Z2904,Z3948⟩,⟨Z1048,(R Z2060 u103 103),(R u63 Z3274 63),Z4048⟩,⟨Z1273,(R (R Z2300 u47 47) u61 61),Z3618,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4160,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1283,(R Z2324 u111 111),Z3635⟩,⟨Z402,(R u94 Z1478 94),(R Z2644 u123 123),Z3859⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1852,(R (R Z2933 u59 59) u61 61),Z3955⟩,⟨Z1069,(R u43 Z2076 43),Z3325,Z4056⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1364 u11 11) u31 31) u59 59),(R u62 Z2349 62),Z3718⟩,⟨Z460,(R (R Z1628 u30 30) u31 31),Z2700,Z3886⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),(R u62 Z2972 62),Z3997⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3464,Z4076⟩⟩,⟨⟨(R u65 Z238 65),Z1400,Z2472,Z3762⟩,⟨(R u15 Z619 15),(R u98 (R u65 Z1695 65) 98),(R u62 Z2762 62),Z3915⟩,⟨Z926,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3094 u59 59),Z4014⟩,⟨Z1197,(R u43 Z2230 43),Z3539,Z4100⟩⟩,⟨⟨(R u39 Z310 39),Z1424,Z2541,Z3813⟩,⟨Z653,(R u43 (R u39 Z1764 39) 43),Z2872,Z3935⟩,⟨(R u18 Z983 18),Z2028,(R u62 (R (R Z3202 u30 30) u61 61) 62),Z4035⟩,⟨Z1242,Z2268,Z3589,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3665⟩,⟨Z406,(R (R Z1499 u95 95) u125 125),Z2654,Z3868⟩,⟨Z815,(R u39 Z1867 39),Z2946,Z3959⟩,⟨Z1076,Z2089,Z3335,Z4060⟩⟩,⟨⟨Z185,Z1370,Z2359,Z3724⟩,⟨Z498,(R u94 Z1643 94),(R (R Z2722 u55 55) u61 61),Z3900⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),Z2994,Z4002⟩,⟨(R u119 Z1168 119),(R u98 Z2160 98),Z3489,Z4085⟩⟩,⟨⟨Z287,Z1404,(R (R Z2484 u111 111) u128 128),Z3773⟩,⟨Z628,(R u98 Z1735 98),Z2782,Z3921⟩,⟨Z937,Z2011,Z3117,Z4020⟩,⟨Z1210,Z2235,Z3546,Z4127⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1432,(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R Z665 u79 79),(R u34 Z1800 34),(R Z2882 u55 55),Z3941⟩,⟨Z1027,Z2051,(R u63 (R u62 Z3267 62) 63),Z4041⟩,⟨Z1256,Z2276,Z3595,Z4145⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1323 82),(R u62 Z2332 62),Z3683⟩,⟨(R u65 Z440 65),(R u94 Z1532 94),Z2665,Z3876⟩,⟨Z819,Z1886,(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2112 u107 107),Z3349,Z4066⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1390 u95 95) u123 123),Z2370,Z3738⟩,⟨Z565,(R (R Z1657 u95 95) u128 128),(R u119 Z2729 119),Z3905⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),(R Z3017 u126 126),Z4006⟩,⟨Z1185,(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),Z3496,Z4090⟩⟩,⟨⟨(R Z298 u66 66),Z1412,Z2488,Z3789⟩,⟨(R u15 Z633 15),(R u98 Z1740 98),(R u127 (R u119 Z2834 119) 127),Z3925⟩,⟨Z961,(R u39 Z2016 39),(R (R Z3122 u123 123) u128 128),Z4026⟩,⟨Z1222,Z2241,Z3561,Z4131⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z1441 u84 84),(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 Z1813 34),(R u119 Z2891 119),Z3945⟩,⟨Z1043,Z2055,(R u63 Z3271 63),Z4045⟩,⟨Z1264,Z2294,Z3615,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u94 (R u82 Z1332 82) 94),(R u62 Z2341 62),Z3697⟩,⟨(R u65 Z449 65),(R (R u94 Z1548 94) u126 126),Z2681,Z3882⟩,⟨Z823,(R Z1901 u103 103),Z2965,Z3988⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u34 Z2122 34),Z3452,Z4072⟩⟩,⟨⟨(R u1 Z212 1),Z1395,(R Z2456 u47 47),Z3756⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),Z2753,Z3911⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u39 Z1959 39),Z3087,Z4010⟩,⟨Z1189,(R u43 Z2226 43),Z3524,Z4095⟩⟩,⟨⟨Z306,Z1418,Z2513,Z3799⟩,⟨Z643,(R u43 (R u39 Z1751 39) 43),(R u127 (R u119 Z2847 119) 127),Z3931⟩,⟨(R Z967 u84 84),(R u39 Z2020 39),(R u62 (R Z3198 u61 61) 62),Z4030⟩,⟨(R Z1231 u84 84),Z2262,Z3578,Z4136⟩⟩,⟨⟨Z366,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3840⟩,⟨Z715,(R u98 Z1838 98),(R Z2911 u128 128),Z3951⟩,⟨Z1051,Z2064,Z3317,Z4050⟩,⟨Z1274,(R (R Z2302 u47 47) u61 61),Z3619,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
