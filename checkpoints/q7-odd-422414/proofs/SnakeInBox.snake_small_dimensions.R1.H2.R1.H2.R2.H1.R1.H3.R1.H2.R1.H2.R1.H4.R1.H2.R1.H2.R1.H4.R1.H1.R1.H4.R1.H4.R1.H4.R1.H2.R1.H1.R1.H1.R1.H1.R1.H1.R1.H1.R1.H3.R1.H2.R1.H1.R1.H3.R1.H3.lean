import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s1640415 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101167352135830) (lf 134706483716275) (lf 9518817198302440800262)) (node (lf 99516339658901) (lf 1745101) (lf 3227941) (lf 99516339658901)) (node (lf 1466531) (lf 1540279456911376406) (lf 105562780467216) (lf 1466531)) (node (lf 15906250925) (lf 958565) (lf 119859250413626) (lf 15906250925))) (node (node (lf 13355835527) (lf 101717107875993) (lf 136905641074869) (lf 13355835527)) (node (lf 118209782145159) (lf 15638143177) (lf 3522875) (lf 118209782145159)) (node (lf 100617059377319) (lf 136903762043093) (lf 128653061865496) (lf 100617059377319)) (node (lf 97318524526737) (lf 127558852591782) (lf 136352327729216) (lf 97318524526737))) (node (node (lf 15944059559947) (lf 1414163272302936090) (lf 136904768684216) (lf 15944059559947)) (node (lf 6107144219) (lf 13758980237) (lf 3318163) (lf 6107144219)) (node (lf 11879653543) (lf 121510733439131) (lf 12885426211) (lf 11879653543)) (node (lf 32439284441139) (lf 1630362445917274154) (lf 15369683030) (lf 32439284441139))) (node (node (lf 95667176464522) (lf 12953518240) (lf 3293443) (lf 95667176464522)) (node (lf 19193348118) (lf 8043744303020015894674) (lf 3482023) (lf 19193348118)) (node (lf 96218878664843) (lf 1135028616763703452) (lf 11677728814) (lf 96218878664843)) (node (lf 3825639475) (lf 16980484301) (lf 15705350250) (lf 3825639475)))) (node (node (node (lf 1597575) (lf 35737953558581) (lf 134156727763122) (lf 1597575)) (node (lf 1237015) (lf 1630279) (lf 3440943) (lf 1237015)) (node (lf 1417379) (lf 14564384967) (lf 128652524994576) (lf 1417379)) (node (lf 1360113478899384334) (lf 2007269) (lf 136351925076026) (lf 1360113478899384334))) (node (node (lf 84122371432583) (lf 136902151184565) (lf 9150688575524852891828) (lf 84122371432583)) (node (lf 119307280507029) (lf 58829979623499) (lf 3293509) (lf 119307280507029)) (node (lf 127004935774343) (lf 136903762043033) (lf 100066027552796) (lf 127004935774343)) (node (lf 106114751783057) (lf 16712016103) (lf 786499) (lf 106114751783057))) (node (node (lf 918828891648401546) (lf 12550815898) (lf 139104664527069) (lf 918828891648401546)) (node (lf 102814874558603) (lf 183623408467982) (lf 3424615) (lf 102814874558603)) (node (lf 12416589993) (lf 1810525) (lf 14362632278) (lf 12416589993)) (node (lf 63225610002451) (lf 129758144512202) (lf 14630518874) (lf 63225610002451))) (node (node (lf 792721505079378060) (lf 680003) (lf 3514795) (lf 792721505079378060)) (node (lf 88521223381137) (lf 7852433491) (lf 3342709) (lf 88521223381137)) (node (lf 102816082649227) (lf 794717) (lf 105565330604086) (lf 102816082649227)) (node (lf 16443187381) (lf 9298226494919463764140) (lf 16912449637) (lf 16443187381)))) (node (node (node (lf 1335443) (lf 31339772715033) (lf 112434676557187076642734132) (lf 1335443)) (node (lf 3691175955) (lf 118210990497927) (lf 3244337) (lf 3691175955)) (node (lf 1482925) (lf 14430036119) (lf 10939990040) (lf 1482925)) (node (lf 96768768688270) (lf 1612345848116068390) (lf 117660629778496) (lf 96768768688270))) (node (node (lf 900812294652502150) (lf 136902151184537) (lf 13872496542763149099064) (lf 900812294652502150)) (node (lf 119309428072601) (lf 129207314784459) (lf 3473751) (lf 119309428072601)) (node (lf 127005875298439) (lf 1117012018828214424) (lf 119857237147676) (lf 127005875298439)) (node (lf 12953460909) (lf 136904835915945) (lf 15436636262) (lf 12953460909))) (node (node (lf 139279) (lf 35738222026781) (lf 16980476124) (lf 139279)) (node (lf 837755303000948874) (lf 1728595) (lf 3211625) (lf 837755303000948874)) (node (lf 15637749897) (lf 68725987057693) (lf 1335397) (lf 15637749897)) (node (lf 102816619585683) (lf 1941613) (lf 138553095848026) (lf 102816619585683))) (node (node (lf 12013707411) (lf 1728707) (lf 3359007) (lf 12013707411)) (node (lf 88521156264080) (lf 14832836821) (lf 3187075) (lf 88521156264080)) (node (lf 8633859947400709554314) (lf 106993846205060452603936802) (lf 12214599734) (lf 8633859947400709554314)) (node (lf 1396146674501828646) (lf 1933488) (lf 136355146301546) (lf 1396146674501828646)))) (node (node (node (lf 9597689991) (lf 136901614297269) (lf 139104664576213) (lf 9597689991)) (node (lf 118207768879251) (lf 7047028807) (lf 3506487) (lf 118207768879251)) (node (lf 1368103) (lf 53332287348761) (lf 117657945423896) (lf 1368103)) (node (lf 26941189333009) (lf 128108608413863) (lf 15369502784) (lf 26941189333009))) (node (node (lf 11476787339) (lf 9150418326558640242840) (lf 136904835801273) (lf 11476787339)) (node (lf 7969822190145161576584) (lf 1679437) (lf 3391835) (lf 7969822190145161576584)) (node (lf 1384489) (lf 1558295504352788506) (lf 138548935098396) (lf 1384489)) (node (lf 11879653521) (lf 136904835670185) (lf 16644595832) (lf 11879653521))) (node (node (lf 385039) (lf 4362575929) (lf 991329) (lf 385039)) (node (lf 990879889489084564) (lf 133605092925651) (lf 3457387) (lf 990879889489084564)) (node (lf 32438747488267) (lf 139103053717661) (lf 16644333688) (lf 32438747488267)) (node (lf 6863008549520194945170) (lf 15906726061) (lf 15704342624) (lf 6863008549520194945170))) (node (node (lf 12013756563) (lf 1745091) (lf 3490079) (lf 12013756563)) (node (lf 352291) (lf 16443416725) (lf 83572547584016) (lf 352291)) (node (lf 4094042157) (lf 8929278099347788546210) (lf 136351656640566) (lf 4094042157)) (node (lf 101717107957927) (lf 1666395641519816754) (lf 138555109113976) (lf 101717107957927))))) (node (node (node (node (lf 1138823) (lf 101167352037526) (lf 134706483585203) (lf 1138823)) (node (lf 117108525703317) (lf 1876173) (lf 3309861) (lf 117108525703317)) (node (lf 1859747) (lf 1540278906820018198) (lf 117657408552976) (lf 1859747)) (node (lf 1433647) (lf 1876195) (lf 12483035194) (lf 1433647))) (node (node (lf 11208417415) (lf 136901614297257) (lf 139104664330421) (lf 11208417415)) (node (lf 819738705199775878) (lf 15638012041) (lf 3375425) (lf 819738705199775878)) (node (lf 127005338443943) (lf 119311441764505) (lf 136349643374616) (lf 127005338443943)) (node (lf 11879702701) (lf 127008761233574) (lf 138551351017536) (lf 11879702701))) (node (node (lf 24740957921293) (lf 1414162721943142426) (lf 1121530463204868280) (lf 24740957921293)) (node (lf 6107389979) (lf 15906611405) (lf 3514795) (lf 6107389979)) (node (lf 12416524455) (lf 121510733373595) (lf 12886237248) (lf 12416524455)) (node (lf 63225610018867) (lf 1630361895557480490) (lf 126458199326806) (lf 63225610018867))) (node (node (lf 95667176464518) (lf 12953452704) (lf 3350935) (lf 95667176464518)) (node (lf 19193348110) (lf 8929188018558074372242) (lf 3391859) (lf 19193348110)) (node (lf 129204361732267) (lf 1135028616763637916) (lf 15369355310) (lf 129204361732267)) (node (lf 12416622771) (lf 16980484269) (lf 16242221170) (lf 12416622771)))) (node (node (node (lf 1204363) (lf 31339772813337) (lf 1099011914909499570) (lf 1204363)) (node (lf 3691192343) (lf 6912925767) (lf 3457327) (lf 3691192343)) (node (lf 1482915) (lf 14564384919) (lf 136349106503696) (lf 1482915)) (node (lf 1360112928808026126) (lf 1892455) (lf 138550948364346) (lf 1360112928808026126))) (node (node (lf 110512261111943) (lf 136901614280857) (lf 9298262528114529304756) (lf 110512261111943)) (node (lf 101715631349911) (lf 7181393995) (lf 3457359) (lf 101715631349911)) (node (lf 100617059360903) (lf 136903762026649) (lf 102265050841116) (lf 100617059360903)) (node (lf 12953460911) (lf 15638257865) (lf 1597536) (lf 12953460911))) (node (node (lf 918828892453707914) (lf 12550750362) (lf 139104597410012) (lf 918828892453707914)) (node (lf 120407060603019) (lf 630801) (lf 3457383) (lf 120407060603019)) (node (lf 15637815465) (lf 68725987057755) (lf 14631067738) (lf 15637815465)) (node (lf 102816619602099) (lf 129758144512170) (lf 15369715802) (lf 102816619602099))) (node (node (lf 792721505079361672) (lf 811075) (lf 3547567) (lf 792721505079361672)) (node (lf 106113677893785) (lf 14564368595) (lf 3252619) (lf 106113677893785)) (node (lf 129205167055019) (lf 794713) (lf 13087719478) (lf 129205167055019)) (node (lf 1098979476296319124) (lf 15906709681) (lf 16913309820) (lf 1098979476296319124)))) (node (node (node (lf 1597587) (lf 66524279136281) (lf 139104933028083) (lf 1597587)) (node (lf 3691175943) (lf 127008023044231) (lf 3408183) (lf 3691175943)) (node (lf 1876141) (lf 972895731106496662) (lf 100065759117336) (lf 1876141)) (node (lf 96768768655502) (lf 1612345298024710182) (lf 119859653066816) (lf 96768768655502))) (node (node (lf 80396297311661228071944203) (lf 136901614182553) (lf 136905641238745) (lf 80396297311661228071944203)) (node (lf 6789122479188201341064) (lf 120410282221707) (lf 3490135) (lf 6789122479188201341064)) (node (lf 6715398561535624495238) (lf 1794139) (lf 10469769244) (lf 6715398561535624495238)) (node (lf 11879686289) (lf 16712016073) (lf 15705071722) (lf 11879686289))) (node (node (lf 3154255887) (lf 33539064504349) (lf 1024121) (lf 3154255887)) (node (lf 981870491076804746) (lf 50033618231379) (lf 3309929) (lf 981870491076804746)) (node (lf 1400875) (lf 139103053766869) (lf 15436374118) (lf 1400875)) (node (lf 133603213631667) (lf 13429788191944442740780) (lf 827488) (lf 133603213631667))) (node (node (lf 10403111059) (lf 1859779) (lf 3408159) (lf 10403111059)) (node (lf 105563922071696) (lf 16443449557) (lf 3219847) (lf 105563922071696)) (node (lf 8633913990596238000266) (lf 133606435250403) (lf 15369420854) (lf 8633913990596238000266)) (node (lf 1396146674501828630) (lf 1900720) (lf 138554169589866) (lf 1396146674501828630)))) (node (node (node (lf 11208302727) (lf 106115288719529) (lf 139104664576181) (lf 11208302727)) (node (lf 100615582834823) (lf 598025) (lf 3522871) (lf 100615582834823)) (node (lf 30239724216359) (lf 66526426882073) (lf 119856968712216) (lf 30239724216359)) (node (lf 35737416622097) (lf 127008828350631) (lf 126456722931776) (lf 35737416622097))) (node (node (lf 11476885643) (lf 9150449853405299277976) (lf 136905574121688) (lf 11476885643)) (node (lf 7969822190145161560200) (lf 7315497035) (lf 3473755) (lf 7969822190145161560200)) (node (lf 3825606697) (lf 14832853203) (lf 11678277678) (lf 3825606697)) (node (lf 12953460881) (lf 9150634525732254580904) (lf 16912449603) (lf 12953460881))) (node (node (lf 96216999387275) (lf 1441187618913452080) (lf 991297) (lf 96216999387275)) (node (lf 990878240020267148) (lf 133605361361107) (lf 3506539) (lf 990878240020267148)) (node (lf 58827831894059) (lf 139103053652125) (lf 16912769148) (lf 58827831894059)) (node (lf 8929043885775664726162) (lf 139104127639757) (lf 16241279072) (lf 8929043885775664726162))) (node (node (lf 14161240211) (lf 1679561) (lf 3522847) (lf 14161240211)) (node (lf 811043) (lf 1761367) (lf 85771570872336) (lf 811043)) (node (lf 11879686315) (lf 827491) (lf 138550679928886) (lf 11879686315)) (node (lf 101717107957911) (lf 1666395641519685682) (lf 101717107957911) (lf 101717107957911))))) (node (node (node (node (lf 1204359) (lf 100617260679318) (lf 134156727894226) (lf 1204359)) (node (lf 954862087250813074) (lf 1876181) (lf 3326245) (lf 954862087250813074)) (node (lf 10773348927599370633250) (lf 14564384979) (lf 119856431841296) (lf 10773348927599370633250)) (node (lf 1360113478899417126) (lf 1908965) (lf 15369453626) (lf 1360113478899417126))) (node (node (lf 13356032135) (lf 136901614297241) (lf 9298276040563618513108) (lf 13356032135)) (node (lf 1253401) (lf 1044953874296258696) (lf 3178821) (lf 1253401)) (node (lf 100616656707719) (lf 136903762043081) (lf 138548666662936) (lf 100616656707719)) (node (lf 106114751783081) (lf 1908841) (lf 14362894422) (lf 106114751783081))) (node (node (lf 112710479093899) (lf 102816351084699) (lf 2072701) (lf 112710479093899)) (node (lf 102814874558611) (lf 14832738445) (lf 3162467) (lf 102814874558611)) (node (lf 11342766217) (lf 14698504347) (lf 1335363) (lf 11342766217)) (node (lf 32439284424723) (lf 130307900334251) (lf 136353804124246) (lf 32439284424723))) (node (node (lf 1187857) (lf 106115221553312) (lf 3449251) (lf 1187857)) (node (lf 19193315342) (lf 8929206032956583854226) (lf 3424627) (lf 19193315342)) (node (lf 102815948431499) (lf 1794263) (lf 136351119769646) (lf 102815948431499)) (node (lf 12148170901) (lf 15906480301) (lf 16643981413) (lf 12148170901)))) (node (node (node (lf 1335435) (lf 35737953558569) (lf 133605831098546) (lf 1335435)) (node (lf 5838675991) (lf 5839052807) (lf 3506479) (lf 5838675991)) (node (lf 1417385) (lf 14430134471) (lf 138548129792016) (lf 1417385)) (node (lf 97318524510375) (lf 57731273252903) (lf 12885450816) (lf 97318524510375))) (node (node (lf 92919001391241) (lf 106115288604825) (lf 9298276040562678857908) (lf 92919001391241)) (node (lf 119307817394327) (lf 7181262859) (lf 3490127) (lf 119307817394327)) (node (lf 127005875364007) (lf 136903761928345) (lf 105563585773596) (lf 127005875364007)) (node (lf 11879702673) (lf 15638257833) (lf 1597541) (lf 11879702673))) (node (node (lf 1171471) (lf 102816283967642) (lf 16980541676) (lf 1171471)) (node (lf 120409073885339) (lf 598033) (lf 3506535) (lf 120409073885339)) (node (lf 12416524425) (lf 53332555816989) (lf 786467) (lf 12416524425)) (node (lf 133602945179827) (lf 129758144315562) (lf 128657491050586) (lf 133602945179827))) (node (node (lf 1204243) (lf 1630403) (lf 3457291) (lf 1204243)) (node (lf 106113677893777) (lf 14832804051) (lf 3424633) (lf 106113677893777)) (node (lf 129205167022219) (lf 1859683) (lf 117659958689846) (lf 129205167022219)) (node (lf 1499191) (lf 1933544) (lf 136354877866086) (lf 1499191)))) (node (node (node (lf 873787397950750854) (lf 106115288719541) (lf 136905641320661) (lf 873787397950750854)) (node (lf 5838921751) (lf 963880284776317062) (lf 3424567) (lf 5838921751)) (node (lf 1876149) (lf 1777753) (lf 105563317338136) (lf 1876149)) (node (lf 96218677297294) (lf 128108608643271) (lf 12885688384) (lf 96218677297294))) (node (node (lf 10403029131) (lf 7084382990303170461848) (lf 136905641238713) (lf 10403029131)) (node (lf 7969822190145161576596) (lf 981896882577490058) (lf 3539287) (lf 7969822190145161576596)) (node (lf 8486285992611741450374) (lf 1558296054712647706) (lf 15369207836) (lf 8486285992611741450374)) (node (lf 106114751733905) (lf 16712016041) (lf 16241942642) (lf 106114751733905))) (node (node (lf 3154239499) (lf 68723570860061) (lf 1024097) (lf 3154239499)) (node (lf 121506840682651) (lf 63228026216531) (lf 3391851) (lf 121506840682651)) (node (lf 32438747504683) (lf 139103053766861) (lf 15704809578) (lf 32438747504683)) (node (lf 133602945163411) (lf 16980484331) (lf 1876064) (lf 133602945163411))) (node (node (lf 12013723795) (lf 11953940565911115726914) (lf 3440927) (lf 12013723795)) (node (lf 105563922038928) (lf 14564368533) (lf 3416479) (lf 105563922038928)) (node (lf 1417261) (lf 8634112179769926238370) (lf 126456051843126) (lf 1417261)) (node (lf 1396146674501730326) (lf 15839592624) (lf 136355683172466) (lf 1396146674501730326)))) (node (node (node (lf 10134610055) (lf 106115288719513) (lf 139104933028053) (lf 10134610055)) (node (lf 118209782161559) (lf 14564270279) (lf 3391803) (lf 118209782161559)) (node (lf 30239724199943) (lf 66526963769369) (lf 10201333784) (lf 30239724199943)) (node (lf 11215908654132547092496) (lf 127558852821190) (lf 128655746220096) (lf 11215908654132547092496))) (node (node (lf 13624369291) (lf 1531963) (lf 136905574121656) (lf 13624369291)) (node (lf 1269787) (lf 14832738507) (lf 3490139) (lf 1269787)) (node (lf 7046832169) (lf 14832853195) (lf 12215148598) (lf 7046832169)) (node (lf 7084346957107568115856) (lf 1630362445917470794) (lf 16913031292) (lf 7084346957107568115856))) (node (node (lf 96216999387271) (lf 106115288670369) (lf 794689) (lf 96216999387271)) (node (lf 990879889489035404) (lf 133605361377491) (lf 3539307) (lf 990879889489035404)) (node (lf 58827026554891) (lf 1135028616763703500) (lf 105564793733166) (lf 58827026554891)) (node (lf 8929061900174174208146) (lf 139104127639725) (lf 16643981408) (lf 8929061900174174208146))) (node (node (lf 14161436819) (lf 1745097) (lf 3178789) (lf 14161436819)) (node (lf 1368227) (lf 1540279456911474758) (lf 100065222246416) (lf 1368227)) (node (lf 11611234445) (lf 860261) (lf 105565599039546) (lf 11611234445)) (node (lf 100617327796375) (lf 1666395090623021106) (lf 100617327796375) (lf 100617327796375))))) (node (node (node (node (lf 1335431) (lf 1515577) (lf 134156727894194) (lf 1335431)) (node (lf 954862087519248530) (lf 1026937276964864194) (lf 3408175) (lf 954862087519248530)) (node (lf 1384611) (lf 119311441748119) (lf 9664462864) (lf 1384611)) (node (lf 1360113478899417102) (lf 1941733) (lf 128655343566906) (lf 1360113478899417102))) (node (node (lf 7305658333200028598407) (lf 106115288703129) (lf 9298276040563618513076) (lf 7305658333200028598407)) (node (lf 10330573028832560988168) (lf 1663051) (lf 3195205) (lf 10330573028832560988168)) (node (lf 127005875314855) (lf 119311441666201) (lf 10940022812) (lf 127005875314855)) (node (lf 11879702697) (lf 13282196222757233557544) (lf 14631329882) (lf 11879702697))) (node (node (lf 95118293082253) (lf 12550815914) (lf 8389566573) (lf 95118293082253)) (node (lf 120407060603027) (lf 15906480269) (lf 3408231) (lf 120407060603027)) (node (lf 15637749927) (lf 990912328639266970) (lf 1597603) (lf 15637749927)) (node (lf 63225878470707) (lf 130307900137643) (lf 138552827412566) (lf 63225878470707))) (node (node (lf 792713258540826760) (lf 1597507) (lf 3482023) (lf 792713258540826760)) (node (lf 157231907782670) (lf 5973385299) (lf 3506547) (lf 157231907782670)) (node (lf 129205167038635) (lf 1786070) (lf 138550143057966) (lf 129205167038635)) (node (lf 16443154611) (lf 139104127393965) (lf 16644874360) (lf 16443154611)))) (node (node (node (lf 1597579) (lf 35737953558553) (lf 2007157) (lf 1597579)) (node (lf 47832447000599) (lf 127008023060679) (lf 3522863) (lf 47832447000599)) (node (lf 1482921) (lf 14430134423) (lf 85772107743256) (lf 1482921)) (node (lf 96768768688294) (lf 1612345848116297766) (lf 13087801408) (lf 96768768688294))) (node (node (lf 110511187435657) (lf 136902151184553) (lf 2039929) (lf 110511187435657)) (node (lf 119307817394325) (lf 58829979607051) (lf 3424599) (lf 119307817394325)) (node (lf 127005338427527) (lf 977398781112287384) (lf 13087506460) (lf 127005338427527)) (node (lf 106114751766673) (lf 136904835915977) (lf 1876163) (lf 106114751766673))) (node (node (lf 3154255887) (lf 35738222026805) (lf 16980541660) (lf 3154255887)) (node (lf 120409073868939) (lf 794641) (lf 3539303) (lf 120409073868939)) (node (lf 15637881001) (lf 68725718605853) (lf 1335392) (lf 15637881001)) (node (lf 133603213615283) (lf 129207784521898) (lf 136354072559706) (lf 133603213615283))) (node (node (lf 10403094675) (lf 1663171) (lf 3424537) (lf 10403094675)) (node (lf 106113677861009) (lf 16443416787) (lf 3449251) (lf 106113677861009)) (node (lf 6862972516324592599178) (lf 63229100089443) (lf 119858981978166) (lf 6862972516324592599178)) (node (lf 11437233557518980268054) (lf 15839592624) (lf 138553901154406) (lf 11437233557518980268054)))) (node (node (node (lf 4765048839) (lf 101717107974297) (lf 136905641320629) (lf 4765048839)) (node (lf 100615582834835) (lf 1035937878814244998) (lf 3473719) (lf 100615582834835)) (node (lf 1026919682631073954) (lf 66526963769431) (lf 13087473688) (lf 1026919682631073954)) (node (lf 1450033) (lf 128108608643239) (lf 12885729344) (lf 1450033))) (node (node (lf 10403045515) (lf 9150449853405433594024) (lf 136905641107641) (lf 10403045515)) (node (lf 7969822186296669536392) (lf 1053954476615417994) (lf 3211609) (lf 7969822186296669536392)) (node (lf 8486322021408760414342) (lf 1558296054712582170) (lf 136349911810076) (lf 8486322021408760414342)) (node (lf 12953460905) (lf 15638012073) (lf 16643981379) (lf 12953460905))) (node (node (lf 3154239495) (lf 1581121) (lf 1024065) (lf 3154239495)) (node (lf 8117288054694580748428) (lf 50033618214931) (lf 3441003) (lf 8117288054694580748428)) (node (lf 58827026571307) (lf 139103053766813) (lf 16241680498) (lf 58827026571307)) (node (lf 133603213598867) (lf 15906726093) (lf 15435874400) (lf 133603213598867))) (node (node (lf 14161207443) (lf 1679555) (lf 3473695) (lf 14161207443)) (node (lf 864779649611399312) (lf 16443482325) (lf 3383707) (lf 864779649611399312)) (node (lf 3288703019) (lf 8929260084949279064226) (lf 128655075131446) (lf 3288703019)) (node (lf 1396146124410372118) (lf 1990771) (lf 138554706460786) (lf 1396146124410372118)))) (node (node (node (lf 11208351879) (lf 136902151184567) (lf 139104933028021) (lf 11208351879)) (node (lf 118209782145171) (lf 15638012103) (lf 3473723) (lf 118209782145171)) (node (lf 56628540203047) (lf 103972048137830297449857048) (lf 126454038577176) (lf 56628540203047)) (node (lf 106114751783085) (lf 127558852821158) (lf 133053792796736) (lf 106114751783085))) (node (node (lf 13624500363) (lf 1414163272303001626) (lf 136905573990584) (lf 13624500363)) (node (lf 3959660571) (lf 15906480331) (lf 3539291) (lf 3959660571)) (node (lf 7046897705) (lf 14832853147) (lf 12483584058) (lf 7046897705)) (node (lf 1466419) (lf 1630362445917470762) (lf 14362083414) (lf 1466419))) (node (node (lf 79174434898054) (lf 12953518256) (lf 3162371) (lf 79174434898054)) (node (lf 157231907782670) (lf 133605092909203) (lf 3342701) (lf 157231907782670)) (node (lf 102816082665643) (lf 995415378645057692) (lf 13087653934) (lf 102816082665643)) (node (lf 1482805) (lf 130307900154029) (lf 16912449632) (lf 1482805))) (node (node (lf 86321931657363) (lf 1876169) (lf 3195173) (lf 86321931657363)) (node (lf 1400995) (lf 1540279456911474710) (lf 102264245534736) (lf 1400995)) (node (lf 15906218155) (lf 893029) (lf 13087752250) (lf 15906218155)) (node (lf 101167352135846) (lf 134706483716307) (lf 101167352135846) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1222238c4f708e1 0x17ee26484f789de 0x13b22fec0c301c1 0xc9c14344ed89de) (w 0x132e23384ca864f 0x61223dc46b08f5 0x74c12345ff823e 0x122c27084768c03)) (q (w 0x181604482008c07 0x61a303c0c301c5 0x75c00a460982b6 0x68c1f7460b8202) (w 0x183e30180e28c1b 0xfb2308c1e303b1 0xca4220461387aa 0x185e20984088c2b))) (q (q (w 0x45a30cc3d50791 0xecc21d461b844e 0x12ae27084aa8c3b 0x12b230fc1b704c9) (w 0x119424a44ad8986 0x188627a849c88cb 0x11742c1462388e6 0x115c2ef46258afa)) (q (w 0x169c2a580148c4f 0x163c2a180148a97 0x153c2d580148a87 0x15fc29f80148a9f) (w 0x11440c082628a7f 0x169e116861a8aff 0x122a191c323064d 0xe24226432788ce)))) (q (q (q (w 0x129a314c3870c37 0x129e13a84b709e6 0x7d425bc4690931 0xe24225462b88f2) (w 0x13bc257462d870e 0xc04317c475095f 0x18ce23284748c63 0x18d623c84b703ed)) (q (w 0x5231bc46b0969 0x123a29ec56b0a7a 0x67c131448f88d6 0x18ee1aa82868c73) (w 0x10fa234c46908f1 0x152408b44798652 0x40412345498b82 0x18a42d3463d81fe))) (q (q (w 0x156c08b45a78c7a 0x8b42d3855b8bd6 0x118c242463d844e 0xdc0ca4463820a) (w 0x18fe209843e890b 0x190612f817b048d 0x190e124803b048d 0x97a322c16b0799)) (q (w 0x104c20346478356 0x192e27a84b88c93 0x159a326c3a90bdd 0x114c2ee464f8356) (w 0xf841f8445388aa 0x165422c85a08ca3 0x117422d85dc8b43 0xeb41d045a18b42))))) (q (q (q (q (w 0x18dc18046538246 0x11642bc449b8936 0x13dc24a46378ae2 0x13de0d88262892b) (w 0x122c233847701c9 0x122e31880e488cf 0x195613682730745 0x12160b484850495)) (q (w 0x14ee29d855f0029 0x17220f2c1e5010d 0x17b232bc5330182 0x10122f6c5d708b2) (w 0x62232cc3830712 0x3f409a465b88ce 0x19760e58246826b 0x197e1c283890879))) (q (q (w 0x198604b81d10401 0x1722331c2a107e5 0x199629985df069e 0x8e2333c3a507e5) (w 0xfca334c10d0222 0x5240de466b829e 0x19b60df8246837b 0x922337c38707d1)) (q (w 0x12540c5467183c6 0x117e278845e8ce7 0x19d6082800108fa 0x138a0aec15702ba) (w 0x5ec0b9467789ea 0x19ee27a84868cf3 0x56c2b2449d893a 0x11ac250467d8b12)))) (q (q (q (w 0x128608f839288d7 0xdde081838306ed 0x6fc0e3824d0b05 0x1a061ea83ca8cff) (w 0x113a31dc3530c75 0x19ec271468383ce 0x1a1627084d889c7 0x1352343c1c7047d)) (q (w 0x1a2e249868989ea 0x97a346c2ef05c5 0x13bc26b468f8436 0xeac1f644d789ca) (w 0x135633d84d489cb 0x132233dc2f708a1 0x127412144c989de 0x1a461788286893b))) (q (q (w 0x1a4e2cd836f0725 0xfb41f8814b0775 0x125624a81848777 0x8ea34ac29d050d) (w 0x7a42154697821a 0x15f234cc43b0882 0x50c09a469b8492 0x1a7e102869d8402)) (q (w 0x144628b85110029 0x9d4000845f0949 0x7040e2867488bf 0x41e08380148383) (w 0x98c13081490471 0x1a860e98204894b 0x112a351c3a50879 0x12540fb46a585e6)))))) (q (q (q (q (q (w 0xdd61c18374892b 0x11542d1c45d0b45 0xd8414083628d4f 0xd8e0e9824886c3) (w 0x10fa354c2f70809 0x382355c43b029e 0x13d423946ad811a 0x8fc31180e289eb)) (q (w 0x7cc31980e48d5f 0x79c20184288d63 0xfa616183e88d67 0xfca35ac1b707dd) (w 0x3ac13046b78752 0x12e627a84b88d73 0x13d606183370bfa 0xb4e16b82d308bd))) (q (q (w 0xb5e15580c1066d 0xfcc1f6818107d1 0x136427084ba88bf 0xfbc1f282868977) (w 0x79c12344d98cc6 0x1af605f80e08d77 0x1ab404683190c61 0x1a400c80308d7f)) (q (w 0x74c203401980d6 0x7cc25b84b280d3 0x18ce31981f2896f 0xbfc360c62f01c9) (w 0x25431880e08d87 0x49411082028c63 0x1b1e1b683ce8d8b 0x97a259c4c30965)))) (q (q (q (w 0x6dc12f46c98cd6 0x1b3618a84408d97 0x7fc10080230269 0x1b4604a80e08d9f) (w 0xec41cf81430881 0x105c0e684068da7 0xe7c01282948dab 0xea421d46d7873a)) (q (w 0x1b6e209844a8db3 0x80a36ec0c30485 0x30c19b46df844a 0x9d625482748dc3) (w 0x101420681e70859 0x1b8e209844c8953 0xad225ec4c30979 0x130e1e583c9007e))) (q (q (w 0x38a372c3a907d9 0x8c0ff46e780a2 0x87c21f46e98402 0xdde13983768dd7) (w 0xdd2038c07103c9 0x4040ee41e58206 0x4ce07e813283bb 0xb821bac3890849)) (q (w 0xe2421442e184e2 0x10a61c4842a884b 0xa521bcc10306f1 0x4040ed429584da) (w 0xb9613882e483b7 0x5ca0b7c0ff02dd 0x3fc0b8417381fe 0xad613782b482e3))))) (q (q (q (q (w 0x4da171c27105c5 0x9b414b413781fa 0x109e1c48426852f 0x10b20ecc10103b1) (w 0x9bc15b442b8712 0x10b60808610856f 0x19e2308c2710d19 0xe24359467981fe)) (q (w 0xdf61be83a68d1b 0xf4a1c0c3810821 0x3ec1b843a786fe 0xdc604d86c481f7) (w 0xb4a0aec0f902b9 0x1184000426984d2 0xce23680328003 0x412169c47d0209))) (q (q (w 0x120408243d388fe 0x41624181048823 0xca230c4ef08dd 0x13c4262403389c2) (w 0xf4e27983d288db 0x2208c4eb0821 0x130413a40018982 0x3f607e801484eb)) (q (w 0x52085c10b0029 0x3fc00a41038206 0x406080801481ff 0x52084c1090029) (w 0x154400a446f8a8a 0x11fe2a9801488fb 0x52240c5570029 0x156400a44838a4e)))) (q (q (q (w 0x562aa80148983 0x45a003c007022d 0x4408b400d801a 0x45e2a381168023) (w 0x3ee1bd826b01f5 0xde20f2c27303c9 0xbbc346426b8706 0x40e139810286f3)) (q (w 0x11f2133c26708dd 0x16bc08b437b8b5a 0x11be2d8847e822f 0x120a23ec5b50901) (w 0x16e4260447f8a5e 0x562d980148903 0x10b2241c621047d 0x1c08041fb83f6))) (q (q (w 0xaac19c44c1801a 0xb0c1f843398186 0xb8403e8406898b 0x13ae01d817089c3) (w 0xbf2277c4b901c5 0x120c23942fd8516 0x13c606086d08907 0x1aa2279c3e10775)) (q (w 0xbbc206452785da 0x604337452f880e 0x1b622a2c3ed07e6 0xd3c16b4547882a) (w 0x1de03b82e08aa3 0x3400880070a75 0x155602680e28aa7 0x97a2abc3a908bd))))))) (q (q (q (q (q (q (w 0x8bc2a94559840e 0xfc22d6c5630452 0x7c07e45af87b2 0x9d613a84d28b67) (w 0xfba269c0bf0dcd 0xf8422845b587b2 0x154e2b185528cdf 0x1a361e482bd08a1)) (q (w 0x1aa61ac835b050d 0x1a9226fc46309bd 0xeac1ce46a585e2 0x6ec13146b3851e) (w 0x1bb6147839c8d8b 0xfca377c29f07d9 0xdcc1e446f18376 0x106416c84048de7))) (q (q (w 0x1bde20d84068deb 0x98a37cc2bf056d 0xac41e446fb81da 0xa7c1cf42b187ae) (w 0xaf4261429f8746 0x184a261c3730de6 0x32412546f38542 0x92a37fc16d0dfb)) (q (w 0x74c0ff470182ce 0x1c161ea86e48e07 0x4ca383c21f04bd 0x1c261cf839d004a) (w 0xa1a385c3d707d9 0xc84143470d8766 0xebc376470f864a 0xe7414e86d68ddb)))) (q (q (q (w 0xcb41958286853b 0x1c4611882648daf 0x1a6613e83b30d31 0x113a389c2310881) (w 0x1e40ed4715883e 0x1c6612387178496 0x81238dc14907e5 0xe64189471d83a2)) (q (w 0x110421f820305de 0x10fa177c225013a 0x524220471f8432 0x1c861ea83b507de) (w 0xe72391c41f0aa5 0x105c38f47258612 0x1c9e0b382468e3f 0x1b4c384472983a6))) (q (q (w 0x1cb631d86da8e57 0x1022397c08b01c1 0x1132398c417039e 0xf54226473387c6) (w 0xa1c1f086da8e6b 0x101216dc2db0c76 0x2f407144e189c2 0x1ce60bf816e8e6f)) (q (w 0x4d239dc421087d 0xa1a39ec3b50752 0xf74226473f883a 0x1d0e0d983f08e83) (w 0x894395474587b2 0x9f41af472b8882 0x1d2604a80e48e8f 0x1012348c2bd0d21))))) (q (q (q (q (w 0xa1a3a5c2d9082a 0x1a961ea86f30d4a 0x39a35ac3ad0d69 0xea439546f38972) (w 0x1d3616a82fe8e57 0x1b0a3a7c60b0491 0x7fa361c08d05aa 0x10cc2274751837e)) (q (w 0x6dc38a85528ea7 0x1d4c1f683f307c6 0xa1c161844c8ea7 0x158c2af82a10866) (w 0x16b421e455f85e2 0x157c1f6844907c6 0x159422e855d0ea6 0x157e22a856708b2))) (q (q (w 0x16b42a9841f0885 0xfb41f983e3036e 0x11340d887228ac7 0x16b412f472387e2) (w 0xed439183e307d6 0x15742af85638ac6 0x159c22c856508ba 0x22c27a455f88aa)) (q (w 0x157e2af85608acb 0x16b42a9841f0879 0x1ac22b3c1b1036e 0x112421d45ad8116) (w 0x1d4e20d844e8e47 0x15423aac41b0899 0xb5a2a8c0c109de 0x1102277c0c109de)))) (q (q (q (w 0x65c12f4757845e 0x1d6e17984288eb3 0x61a3aec1690495 0xb3c2b8475f82a6) (w 0x44006853c8ec3 0x334125453d8ae6 0x14f6003853c8ec7 0x1d9617982eb0809)) (q (w 0x64202ec05d0325 0x19e40ca47678346 0x23424546798326 0x1da6091839e8917) (w 0x91a03bc2eb00ed 0xafc15a42eb839e 0x14f23b5c3cf0796 0x8b4132453d8ae6))) (q (q (w 0x89c1304573836a 0x1dbe0d782628edb 0x623b8c1d70491 0x6603581510546) (w 0x4da035c18108a1 0x105c2034151828e 0x1e41234773839e 0xb0c1dd40798496)) (q (w 0x89c116853c8eeb 0x30606080e28eef 0xe3a3bcc1ab07e1 0xf441df477b8992) (w 0x1dfe0d183f08efb 0x7623c0c0750201 0x1e0e206840503ce 0x65216ec2dd0819)))))) (q (q (q (q (q (w 0xfba3c2c0ff01fa 0x6ac07b478782fe 0xe8c0a3813281ef 0x1ce41e44789873a) (w 0xb0c1af4739879e 0x179a3c5c44f089a 0x19dc1fd478d8cbe 0x1e3e0d8825e87f7)) (q (w 0xe8a3c8c689098d 0x19d23c9c01f0042 0x1d423cac15502b2 0x47c2eb47518232) (w 0x1e661d4839e8f2f 0x4d23cdc3e708a1 0x10c33a479d8732 0x104c03440418082))) (q (q (w 0x1a61d983ec8087 0x113a33ac3db0899 0x9c438784e10676 0x1d9420984050cea) (w 0x19d41c386e28ceb 0xe143a084c08ceb 0x10fc355843b03c6 0x1014138807d0cea)) (q (w 0xf3a33ac413080e 0x62a15fc3cb057e 0x1e5c2b843cf88ce 0x1d96145848a88cf) (w 0x1ac23cfc1490879 0x1c23e47a1812a 0x1a3d1c5e3001a 0x14fa3d2c1a5033e)))) (q (q (q (w 0x1e9e2c2800d000e 0x1c07f80fd031d 0x16ca3d4c117001a 0x16ce0c8818f006e) (w 0x1e9a3d5c2cf09fd 0x1e42d947a78022 0x1ea600887a88b67 0x57c2d9c5b30495)) (q (w 0xd0417682e48f5b 0x113417b84248f5f 0x442a147b188a2 0x1ece2cc8007001a) (w 0x1ed628082cf0b29 0x14023dbc17f07e1 0x7e411b47b9859e 0xa5211bc14303c6))) (q (q (w 0xa2c2c847bb853e 0x50c0c747bd8b36 0xa241d147bf8292 0xb8617682e08f83) (w 0x160a212c67b0849 0x19e233dc4ff059e 0x1dfa0cac19502c6 0xf741e5467987c6)) (q (w 0x1f0e0af824a8eff 0x109a3e2c1e3048d 0xd3429c4425884a 0xd3429544278696) (w 0xf541f747c78b06 0x4ae09582048f93 0x1f2e114822f000d 0x14223e6c43507e9))))) (q (q (q (q (w 0xb3c28247cf859e 0x1f46167850a8a0b 0x109c29883510ba1 0x109e167850286a3) (w 0x9921a8c3510cc9 0x1ec2044503845e 0xd0417046658ee2 0x74011819285c3)) (q (w 0x80c0ff8781003b 0x1aec01d82488683 0xe40b9477183ce 0x50c08687bf0326) (w 0xea41f747818292 0x1f5620f844c8fa7 0xcda3ebc3b507e5 0x56c1df47d98556))) (q (q (w 0x1f761d8839e8fb7 0x12fa3efc3ab050d 0x11642fc47e1891e 0x16523f1c4530bbe) (w 0x7fa353c6a70c4e 0xc6c28947e5843e 0xc6c24047e78af2 0x87c22045118a22)) (q (w 0xc5c18d851c8fd3 0x148c18c85dc862f 0xc7428c4317862e 0x1f40ee431b8b7e) (w 0x171218ec1e70806 0x97a18bc3170636 0xe40c7431b833e 0x7fc03a81dc8073)))) (q (q (q (w 0xe40c947eb8406 0xd416380488073 0x36606c80dd08a2 0x1f2c00680110029) (w 0xb1e11782290bc2 0x14f23e5c23104c1 0xa1a3f6c1b70362 0x20405d44218842)) (q (w 0x9aa05dc6d70456 0xc1c03b426b84e6 0xc1e03d87ae80ef 0x1dda1f4c38707d1) (w 0x3ac3b64777843a 0x15ce07785728f5f 0x1f2a348c26f0d21 0x4426047ef81d6))) (q (q (w 0x4ae050812a8983 0x12a213fc27f0d31 0x9c416d44a98cb2 0x2ee08a80ba85b7) (w 0xbba26cc11309b1 0xc03142ef8642 0xfc15a406180c2 0x1302031c3c90796)) (q (w 0x75c33244c1822e 0x159e0d585668ccb 0x101a34cc5850f4d 0x3423d3c52f0856) (w 0xfba068c003000a 0xdbc1c747f18872 0x1fd610a825e8fe7 0x13ea3fbc2cf0a19)))))))) (q (q (q (q (q (q (q (w 0x5fc0b944fb859e 0xe423fcc18f0072 0xe1c03147fb8516 0xe0c3ffc2830ffb) (w 0x77400281349003 0xe141c383ee9007 0x201e14585ee900b 0x5ba404c7f907e1)) (q (w 0x5be1e583c9007e 0x202e21e81e70401 0x1e9400680110f09 0x1e160cf81a5022e) (w 0x1c00680110901 0x1eec1d147a58bce 0x17243a685be8f77 0xaac1e1480d8bb6))) (q (q (w 0x20463358238901f 0x34a409c3e307e1 0xfa41f8481580e6 0x205e06a80f087d3) (w 0x92240cc1b10e0d 0x13ac124407380e6 0x2076088865d1037 0x802347c1b70d1d)) (q (w 0x12ec1e1481f813a 0x20861f184508977 0x1cca1dbc3b707e5 0x91a411c3e3084a) (w 0x44081482582fe 0x209e1c18007001a 0x3f2414c1cb0981 0x69412f482b8022)))) (q (q (q (w 0x92c01e80d2905b 0x20a440e403d80f2 0x20be077826080f3 0x802259c4b30605) (w 0x1c0e0e987030046 0xe82418c3eb0899 0x10a2419c1e50526 0x1ec2214c1d30396)) (q (w 0x27c10048358302 0x20e609681fe906f 0x80410181271051 0x6dc1d683f29077) (w 0x10f43ad8440907b 0x21060e381f2907f 0x210e10c8223104d 0x10fa14ac3650529))) (q (q (w 0x1c00a4845846a 0x562f08011001a 0x1786008800701fd 0x1f6a423c8270f4d) (w 0x1e4608f838f0f22 0x212622683eb0879 0x181c298c0bf0a61 0x212412f484b81c6)) (q (w 0x1f6c26b83f89093 0x7fc3f644d786de 0x135e0e384d68fdb 0x612426c3a90e11) (w 0xdbc08f83f909c6 0x7b40e3884d08de 0x3f441381970fda 0x6c42a9815b022e))))) (q (q (q (q (w 0x1a0400a82470a7e 0x3400387a301fe 0x209c26081170022 0x103c1c48413083e) (w 0x6c436586471092 0xe1c1f641ed84be 0x104c21e44e3870a 0x1fb615585c88a7f)) (q (w 0x1a62298c0c30a61 0x1ea412385630f22 0x14f408b80ff07a2 0x10e41f583a5043e) (w 0x11f41d4846f06de 0x19240068011000e 0x5441383870982 0x8bc11483d507c6))) (q (q (w 0x1a2c0f8443983da 0x13d22b1c11f0fb6 0x159c0c7468b8556 0x1c07f80fd0aa6) (w 0xf8c0088117001a 0x7b41178229070e 0xdbc2b145678872 0x91c34c4563838e)) (q (w 0x60c384846f0ac6 0x11f407f84390ace 0x4400380150c92 0x209c08b800d0982) (w 0xf441ea83e30a7a 0x87c1148207070e 0x9d221cc1ed045e 0x4f41be82bb05d2)))) (q (q (q (w 0xf0c1fe83f90532 0x158c0c2838f0726 0x132c193836f02b6 0x124c33b84970d0a) (w 0x4f608f81c703e2 0x1a6409e8681058d 0x11bc32487a3048e 0x40407f837b04ce)) (q (w 0x87c29e8207085e 0x8a41178117104e 0x186c003418583da 0x7b41178229030a) (w 0x186c00641858872 0x8a41178439030a 0x186c008418583da 0x8bc1148439030a))) (q (q (w 0x87c0c1884d03da 0x7b4114822f104e 0x6ac40287a8830b 0x8bc11481850aa6) (w 0x22c28c418583da 0x1f3422641f1812a 0x10e40c281b103da 0x7b622c8582830b)) (q (w 0x3400880070a9d 0x7c0b9819084cf 0x15b213ac1370006 0xaee0f88513011a) (w 0xb1e08f808b0a3d 0x61c1bdc6030c0d 0x99e2ea82668873 0x56c237c04f0871)))))) (q (q (q (q (q (w 0xa2c02c82c88927 0x154e04a81f48a33 0x1dfa2b1c1cf0ded 0x11ec3a4456782ce) (w 0x1a9c20f85a08adb 0x1dc403980fc8c37 0x7a40ff82010046 0x16432d477f83ce)) (q (w 0x97c3d1c1970f23 0x7fc08c85610c36 0x7a40f382010112 0x1f6e02c80e48f9b) (w 0xdb40a986810bb1 0xc9c1fc81870c12 0x39423984770cee 0x71c30d825f032e))) (q (q (w 0x7a4207841b0bb6 0x21263e685710ac2 0xfe42eb836d1099 0x176c3c881c7023e) (w 0x1f8c12f8417032e 0x7a4207810f0d4e 0x11cc33b87cd0ae2 0x158402c88490fb6)) (q (w 0x1aec193875e9093 0x2124072858308ee 0x97c0cb856100b2 0x1b34406484983d2) (w 0x160a427c3a90d9b 0x46c0a982470f2a 0x11dc1938189030e 0xd9429985c90182)))) (q (q (q (w 0x24c28e85bf0d72 0x21240458091012a 0x15342e985a9009e 0x15c42b081e703be) (w 0x6ec28381970f9a 0x2048c1e904be 0x24430d400180aa 0xd9404a85be80ab)) (q (w 0x77e30983748127 0xdd61c483850875 0x9cc13882790951 0x1f360e984088f2b) (w 0x80a34bc1110d2d 0xe3a424c1310136 0xea421e4851823e 0x1f7609187dc90a7))) (q (q (w 0x21561f883d90a91 0xfca42bc4550b7d 0x63c0c8801f02a2 0x2166075826282a3) (w 0x904311c62301cd 0x105c114843e90b7 0x217e1d583f290bb 0x1bea213c4270b7d)) (q (w 0x78c32341a98352 0x1f261d687c88df7 0x21862df845d0b21 0xe02431c33b0811) (w 0x1b5c22042e985d2 0xe0611983e1076a 0xfc2432c413089d 0x1c8e1d986630e46))))) (q (q (q (q (w 0x16fa433c1e9089d 0x21840c285c508b2 0xdf22e2c8570b8e 0xa661c783930532) (w 0xfc433182c3050d 0x188e311824286fb 0x70242bc8570b8d 0x5540ac811d0236)) (q (w 0x21ae0d885ae90d3 0xfc2436c22904c1 0xf6c396486f87aa 0xff2438c32d0dae) (w 0x13a407d83f905d2 0x3ee169846308da 0x622169c3730ce9 0x65c0c442e98eb2))) (q (q (w 0x602b800087fb 0x62a02bc07d03b1 0xbc41be446380b2 0x11b6301818686fb) (w 0x13a60bd81810799 0xfc41f983e50e19 0x21ce0f4844c8e1b 0x1aa21a0c0390681)) (q (w 0x18fc29f88650542 0xe9e26f83a690eb 0x110226fc3d50dc5 0x21de11283af065a) (w 0x181a43cc0590c11 0x13c304487b80b2 0x21fe00d80b690fb 0x1bf2440c2fb06cd)))) (q (q (q (w 0xa241d046fd82d2 0x3407e82049107 0x20a408b8011000e 0x92c0be80da840b) (w 0x221e02c8748910b 0x92a444c153079d 0x13c32d488b82fe 0x223e0c9855e911b)) (q (w 0x1102171c2e3068d 0x18cc3684891876a 0xf7c1e64633812a 0x128614584a087bf) (w 0x1f0e02c87c30abd 0x175a449c16707bd 0x10041cf48958dca 0x11543fb489790a6))) (q (q (w 0x226e0db87d69133 0x227635380ef1131 0x1d6a44bc3a9112d 0xea442987130122) (w 0x158408f85d7112e 0x11940fb81190c8e 0x141c028874908ea 0x1f8c0df8571012a)) (q (w 0x99c05e87c28ac3 0x8b411386330f42 0x15c40df8561040e 0xa9c0a986c68ac3) (w 0xa2c28c818b0726 0x129c18f4393823e 0xb2c180830305ce 0x7aa165c28b059a))))))) (q (q (q (q (q (q (w 0x244057c43f015e 0x114c44d82670c8e 0x22742b085df0c82 0x1f8a0f5c6a701de) (w 0x7ae35381eb0462 0x175440c889b1051 0xb541fd8472859b 0x50412f42e78182)) (q (w 0xb3616687e2863f 0x80404d86430a9d 0x7ac166821d0cc2 0x9220f5c6a7113a) (w 0xcfc12442cd81aa 0xbc4150832e87f7 0x642253c43f087a 0x118a0d0c15f0342))) (q (q (w 0x118e0fb8497064e 0x19aa289c7a10a25 0x5ec3db45198292 0x45c00685e08ac3) (w 0x107c115843e8bc3 0x36c1ed80488d8f 0x5fc005807f02e2 0x126432845103b6)) (q (w 0x76c0388075016d 0x8cc355863f083a 0x1b1c26086c7005a 0x417347b786ea) (w 0x103c2ed806d020a 0x10fc31f81db02ea 0x174c0df86c70f6e 0x629985a90a9a)))) (q (q (q (w 0xb60168233016d 0x34a036c6ab104d 0x1d32082c011001a 0x6cc40941db8c5e) (w 0x18be337828685cf 0x47c40688970bad 0x40fb83150232 0x8341048465095e)) (q (w 0x13c43198475040e 0x14cc0df8571012a 0x85c10240018cae 0x1dfc22642058442) (w 0x81610282008413 0x922106c75f048d 0xd5c06687150092 0x1c5a024c0f30ec6))) (q (q (w 0x91a10bc11102fe 0xfec22842219036 0x104c43186da87f7 0xed40dc83ee8db7) (w 0x209c2f083ca8e2f 0x5ec20e870c8797 0x1ee23afc24b0e66 0xed41f6477f88ba)) (q (w 0x1c5e1c087168f73 0x1f0e3af833f1041 0x1c54363832d0c75 0x1c5c3e187b30e2b) (w 0x203622e85990b1e 0x1c5c3e1871504cd 0x12440685d50b56 0x5c2024c1eb1102))))) (q (q (q (q (w 0x222c1a3803f078e 0x113c124845106f2 0xde63b18357019a 0x206e0df80bd0c65) (w 0x1be2024c0490b41 0x18441a3803f078e 0x334227886508a2 0x7fa01fc76306ae)) (q (w 0x1c00680cd81fa 0x20a420f80ae878f 0x16ac38b87c304ce 0xd9c01f80f3101a) (w 0x198432f81eb05f6 0x18b2024c049044a 0x2be141828506be 0x1c2024c0490b41))) (q (q (w 0x178412642f985f2 0x1784123424d8982 0xc4a3b1c4c10df3 0x26403d8297852e) (w 0x93203dc0d3000a 0xf8c1334105820a 0x9362d585d50702 0x1d7c1f881bd0881)) (q (w 0x114406a86a90766 0x175419486c7049a 0x1dfc2df80f30b56 0x16840dec6a70092) (w 0x1c5c3e185488eff 0xd9c2e085a50e2a 0x264037802c8b4b 0x91c12480d30bc2)))) (q (q (q (w 0x1b1c1b287b70c86 0xd34277402d8652 0x2bc173802c80df 0xb607485a506ca) (w 0x26638b82e704cd 0xb42d045a58d8e 0xb602486a70efe 0xbbc041887f0269)) (q (w 0x27410181470652 0x2182041c2250c2a 0xb9418940498092 0xa409a82ef0732) (w 0x80c0a382f9016e 0x27430a81d3087e 0x1241b2881f0652 0x89433081bd01d2))) (q (q (w 0x1762014c5a1005a 0x175c30483a90c26 0x196c23b811f064e 0x141c04987490336) (w 0x16433d845d0ae2 0x157c35385c506ce 0x6fc36d402d8052 0x1a1c11f83d50bb6)) (q (w 0x11cc0ad86210bb2 0x94405f86bd10b6 0x15c4299809300b2 0xd9c353862508ba) (w 0xa42af802d01d2 0x5640e0402d8b42 0x1b5c36387b28093 0x113439982c30702)))))) (q (q (q (q (q (w 0x2de2c78599089e 0x1220acc02d0f69 0x7dc0c581770276 0xe8408c87910aa6) (w 0xa2414687bd0752 0x168402c836b0c62 0x11d423b8465064e 0x14b405f80950da2)) (q (w 0x15a42be815901d2 0x165c2a0858d0b2a 0xa42e2855f005a 0xcac13984e0805b) (w 0x197c31f841310ea 0x9343a182668093 0x114430d824c8277 0x5662d086a7089e))) (q (q (w 0x5620bbc14107dd 0x11020dec6a706ae 0x7fc37480ad0e7a 0x1aba056c2250402) (w 0x6f42998251017e 0x18942af836700b2 0x117405681bf0052 0x18fa0dec02d0b42)) (q (w 0x7341bb428d90e2 0x1b940d987b302de 0x1ed2172c3d510de 0xb942ce42f9837a) (w 0x11cc310824302b6 0x1c5c29680bf01c6 0x157c02c82f901d2 0xa42be858f0b32)))) (q (q (q (w 0x6f405681bf0d4e 0x176a016c02d0b42 0x8fc169824f01f6 0x47c08d88690bae) (w 0x16a42a685d30ae2 0x10bc2ef81550bb2 0x3ec04e86de81f7 0x62422b85a10232)) (q (w 0x10e43108677064e 0x66c23984770926 0x172428380c310f6 0x157c02c845d0b06) (w 0x3ee01683650052 0xca436387210275 0x56c2ec86a70b42 0x94423986210482))) (q (q (w 0x1724299865710f6 0x3ec074845d0b06 0xb41b280290abe 0x1ecc0d9886e81f7) (w 0x168438b83290d8e 0xd3416b859d0d4e 0x192c3da80e90a5a 0x1642c9860708e6)) (q (w 0x16642ca858f0afa 0x157c016836501f6 0xea422040298052 0x91c41285e0805b) (w 0x3a410b84c081d3 0x9b41ce40e98c52 0x73c11040fb84e6 0x5960b2824a82ab))))) (q (q (q (q (w 0x34a0dec8290d9d 0x1c210bc003000a 0x93e05c80b305ea 0x93a169c1e70981) (w 0x26c37482030036 0xbc210843e849f 0x113a017c0bb0dae 0x8ac20f802f06b6)) (q (w 0xa1c1d98440805f 0x71c23e40bb8dae 0xee426086ce85cb 0xbd6112865f10ee) (w 0x2e217cc0810165 0x21dc15186cf03fa 0x110421f841d050e 0xa8e112865f0dae))) (q (q (w 0x1cfa1dcc35b0f35 0x1b1c220843f05ea 0xbd6112865f0dae 0x110431f81470fd5) (w 0x20604080d88843 0x1fac006800701f9 0x36632f863f0842 0x14fa07ec4c1078d)) (q (w 0x80410181dd028e 0x41c02280d70152 0x197c06c80fd06e2 0x2ca022c35b044a) (w 0x25c0088203028a 0x1faa022c04500fe 0x4341dc82a310ea 0x1fe112865f0222)))) (q (q (q (w 0x80c003801b05f1 0x33204bc09b06e2 0x26e06580c70202 0x116112865f0089) (w 0x26c022802f0101 0x197c03f82f5012e 0x19ba022c357044a 0x1fe40982f506aa)) (q (w 0x812040c67d0be1 0x1e74189409783a6 0x2e418e81470036 0x185440f843f0406) (w 0x26e04e8329044a 0xfea054c8130981 0x1c543d0824d037e 0x16ac2ea86a704b2))) (q (q (w 0xd5417a40b380b2 0x15c435381590f86 0x16ac2ea855f0166 0xbc04c40b388ba) (w 0x832017c5ab0baa 0x1ac423b81bf064e 0x88204cc0950e92 0xd9a063c7d507aa)) (q (w 0x11742df85dd0166 0x12442785d68167 0x11d4103811f095e 0x13c3a480990cb6) (w 0x25401785070336 0x14fc366402f8b7e 0x81c08f85d70752 0x66c027825b0cb6))))))))) (q (q (q (q (q (q (q (q (w 0x4ea024c5bf012a 0x1c5c1738001018e 0x12bc25180490a0e 0x14cc278847508e2) (w 0xa42e486a7005e 0x17742d585d50abe 0x11742df85710166 0xc0444185d68003)) (q (w 0x141c18a81410596 0xed438b844107de 0x9343e182670466 0x1a9c23a8715095e) (w 0x25400080590e92 0x174c2af80a50ae2 0x16fc2d585d50b52 0xb8a000c45d0bba))) (q (q (w 0xa041aa82b30e5a 0x153c17a80cf04f6 0xfc12787c3049a 0x19841b386a70e2a) (w 0x17540148001044a 0x116c22e85dd0b56 0xbe33981f68003 0x96a024c0550849)) (q (w 0x1c8c1288207032e 0xd4c31d85330176 0x16ac2ea835706aa 0x168423884a302b2) (w 0x15c402c87490d4e 0x8fc3a881888167 0x1fc3108327032e 0x2fc071847308ee)))) (q (q (q (w 0x114112853304a2 0x1642d586a70b42 0x42c183670166 0xa42af845d0b7e) (w 0xb241b687c08003 0x2ea059c7ed0786 0x99c1ac835b0466 0x14cc05e875f08a2)) (q (w 0x16ac2ea80c101c6 0x225205dc24d0b06 0xc9c0c480c7823e 0x1b1c12680bb08ee) (w 0xd942e485a10652 0x169205dc57100b2 0xc8c2d085ab0baa 0x65c0cd85070ca2))) (q (q (w 0x175435380bb0197 0x11742af80010b56 0x10fc214881e8177 0x20e19482250106) (w 0x2e4101801b0e79 0xca411280b98c2a 0x2ec066c09d0b42 0x1cf205dc0290002)) (q (w 0x18540418203049e 0xf32041c09d044a 0xee40b383dd056a 0x50c1cf40d786ca) (w 0x117431340d9829e 0x31c1bd81888203 0x168419486c7049a 0x15c402c83650b92))))) (q (q (q (q (w 0x41e2618450818f 0x157c01480cd018d 0x40422e80010176 0x31e23d887a8177) (w 0x2ec2ea85ab0195 0x157c22e80010202 0x2ee14e872a8003 0xf6c36b86c700d9)) (q (w 0x104c371867507ba 0x25e39480968197 0x47c14586670721 0x4061198890819b) (w 0x1fea09dc417087d 0x65c0664145823e 0x1c008847e819b 0x56c4074159801a))) (q (q (w 0x17cc1a585cc8337 0x101c03e842c83bb 0x15c203407d880a 0x9bc39c4057880a) (w 0x18a102c273001e 0xea405d420d8d1a 0x126024844c8177 0x2da083c5ab020e)) (q (w 0x12cc24c40b78826 0x6fc20281f705a2 0xe4a119c6490826 0x123c25584cb00b2) (w 0x1402126c4b50962 0xf8c16783f10366 0xca436381010f66 0x133a0d9c59506ce)))) (q (q (q (w 0x167c1b784a10ada 0x16443de80950466 0x47c02c81b306ca 0x16742d086a70b36) (w 0xdda119c56903ca 0x1664199820d0196 0xc02065c3d50b1e 0x1ef404a824d06d6)) (q (w 0x32c2c983650b22 0x168435385690b36 0x42ae82330b2a 0x8ce194872a8197) (w 0x2ea126c33306ce 0x936126859306ca 0x10f2128c1bf03ed 0x9441234259882e))) (q (q (w 0x96e2b387b284a3 0x1f4a05dc2330175 0x21341cf83810282 0x1c1413542338752) (w 0x1a9c2d080b70466 0x42c785990196 0xf2419e8450816f 0x11dc19386088197)) (q (w 0x2fc03f80e3032e 0x157411e80450a5a 0x33c17140458b1e 0x150c14083550566) (w 0xfc3e1824f05ea 0xd9c022857d0cc2 0x163c2cc802900b2 0x168411286a70aba)))))) (q (q (q (q (q (w 0x138201fc001016e 0xcb4195840505b6 0x166401f863f0826 0x2dc2d082250d4e) (w 0xfe0f280010b3a 0x1a9c01f83650365 0x32a01fc0010b42 0xf54112828d06ee)) (q (w 0xca404e80b8808b 0x1141b3407f844a 0x1a9c2c78599007e 0x2dc2d0800100fe) (w 0x56c36e403f8052 0x19841dc8086808b 0xa1c36380b51076 0xbbc194809d0136))) (q (q (w 0xa41b38877044a 0xfc000858f0b32 0x9ac126407f816e 0x20c04d40878b1e) (w 0x2dc014807f06ce 0x1fe04487a28053 0x49c3d9820109b2 0x105420b84010232)) (q (w 0x214c05d84410742 0xfc2c7855d0752 0x21c00080b7044a 0x212443b8029052a) (w 0x405b803f044a 0xa61a6852c8003 0xfc00087050d4d 0xd3416b40018b42)))) (q (q (q (w 0x56c25d86e0807f 0x21e065820c8107 0x5400882e50089 0x14f434c8007001a) (w 0x2de0bd85e08137 0x1cdc12540b98296 0x33e08f87f28197 0xf0c26e846b0089)) (q (w 0x71c0ad836f0556 0x83604a84628367 0x61412f81bb0fa1 0x118a112c00108b2) (w 0xb5a119c5c90126 0x113c32585c90692 0x196c04884870126 0x14cc02c82670312))) (q (q (w 0x1ae40cb81b1036e 0x15c42eb811f04be 0x157c00082250bb2 0x3a607487b0844b) (w 0x17c42fa813d0b11 0x99a126c5b70bca 0x17b412684591046 0x8b411380e90c6e)) (q (w 0x411282070462 0x79c11040e98abe 0x1c4c21e875b0222 0x15ec0d9858a844b) (w 0xd941068856849b 0x56c0e3824d0ba2 0x8362bd811f0b16 0x17441b288870b8d))))) (q (q (q (q (w 0x133423d84bd007e 0x14e41d2838f099e 0xdbc10687ef044a 0x17bc2fb85f3023e) (w 0x1f8c11884550af6 0x71c0d98232841b 0xfe20d9c11f02b6 0x54c22380bd0cfe)) (q (w 0xd3c1e183bd0fb2 0xff413242338556 0xd942df81eb00b2 0x1a2433b82330b92) (w 0x1334263848f097a 0x14cc1d2838f099e 0x6cc2c187ef044a 0x175c2ef811f06de))) (q (q (w 0x8342ec85710bb6 0x407487e30462 0x20d404d40e98abe 0x8c41168709070a) (w 0x1ebc07586b904c6 0x2fc071409b84d6 0x89c411863c8367 0x83622282610462)) (q (w 0x8962f981850be1 0x8c40cb88790b11 0x127c1308263064e 0x115411280eb0136) (w 0x11ac121409b88b2 0x30c01f81c7097e 0x15e42c485370cfa 0x8942af809b030a)))) (q (q (q (w 0x3a4000845908aa 0x193411886148137 0xccc1b3809b0fc6 0x422a80e90716) (w 0x1ebc41180068137 0xd1c308844e8467 0x19bc15b823301a2 0xeb431d8003000a)) (q (w 0x4641cf829f0f76 0xd942e28095005e 0x179c33e8059038e 0x15e42c485cf0b72) (w 0x1154112855f030a 0x9ac074809b08b2 0x2ec3f1409b8002 0x34622a85bd0177))) (q (q (w 0x34404d81850be9 0x3a4135800108b2 0x93605f86228137 0x1a140c581190165) (w 0x11424f83270956 0x2ce0ad833300b2 0xeb4119824d0a65 0xbc08c839f0f76)) (q (w 0x17241b2809300b2 0x56c2ea81850166 0x160c05d85db038e 0x26c2d585d90ae2) (w 0x3a4135855f0002 0x3bc0c287d0805f 0xbc22c80d1041a 0x24e000826b01d2))))))) (q (q (q (q (q (q (w 0x97c0db83eb0e11 0x61402483e30b4e 0x24c2d580bb04d6 0x413580e9005e) (w 0x160402c884a805f 0x24e0d887a48093 0x3ac35c8263045a 0x6cc29b409b8f5e)) (q (w 0x62c24684690136 0x16242f8867d00b2 0x17b422c8637023e 0x26e2af8001030a) (w 0x209a059c1b1104d 0x984116822709ee 0x52c0a0839e8177 0x24a068c22d04ca))) (q (q (w 0x6141308263044e 0x1f42068c0bb01a2 0x3bc0c280e988b2 0x404d845901a2) (w 0x6c426082208137 0x6c40aa80d1836e 0x97c409863c8367 0xbc31484450366)) (q (w 0x26e000809b005f 0x2d618783050169 0x1fda106c2610001 0x11543f187cb01de) (w 0x162a04dc09b0002 0xe142a242338c0e 0x4540d9424d8506 0x130442341b384c6)))) (q (q (q (w 0x4141b28548849f 0x6c43b6826684df 0xca146c263036e 0x47402081c1055a) (w 0x5e412981c50332 0x90412181870316 0x11cc23b8621064e 0x141c02c80bf01c6)) (q (w 0x174c07580ef0a66 0xa340ad85a90a9a 0x17642af80010b06 0x2019c09b0ae2) (w 0xca020c09b051a 0x1722017c001005e 0x7ac2df83650aa2 0x14cc02c802f0bbe))) (q (q (w 0x1764019804101d6 0xbe2af80010136 0x3f2019c21d04c1 0x97a020c1170022) (w 0xbc000809b843a 0x182405f860e81fb 0x65c22c85890a6e 0x1ae40c287cf01fa)) (q (w 0xcc0778059043a 0xce000855f005e 0x182405f81bf0939 0x162c29c80ad02b6) (w 0x116422a87e3044a 0x1043d7826100b2 0x65c0d881b7049a 0xbc10e855f01fa))))) (q (q (q (q (w 0x882019c0330002 0x18a40d880d10396 0x207402040ad84be 0x26c0d881b71052) (w 0xbc10e80ad049a 0x1822019c0330002 0x2b623b83270eb2 0x34607584d30a65)) (q (w 0x141c02980ad04c2 0x99a07ec21d105e 0x26c0d881b700f2 0x42af80fd0b06) (w 0xcc01785d90baa 0xf5405d8086805f 0x106c27283768067 0x113403cc8270c76))) (q (q (w 0x21bc0db81b108a2 0xf540438383040a 0x16406084fa8137 0x12624684690092) (w 0xaf41e68153030e 0x1134413842306be 0x65c0db81b108a2 0xf54043809b10de)) (q (w 0xbc44c855f00b2 0x410680ef01d6 0x62408387968177 0xf5404d886f032e) (w 0xba204dc571030a 0x954120823f10d2 0x15342e9809b0bbe 0x14cc2c185710b52)))) (q (q (q (w 0x11cc23b8621064e 0x14cc28380d1017e 0x3bc02c80bb0b06 0x157c017820d01d6) (w 0x974437409b8002 0x3bc36240338066 0x8c401987e28177 0xce000802f0136)) (q (w 0x26e40285af0209 0xd9413181eb10a9 0x97c11682270136 0x92204dc85910de) (w 0x1dc41d483b300f6 0x11e430a832903ce 0x197c35c8367020a 0x9840f5842680f7))) (q (q (w 0x6c40c2807b06ca 0x1ee05d809b036e 0x18a41e580e90121 0x6dc0d883d5089a) (w 0xcc03d80bb0136 0x412048c001005e 0x1f8a05dc8270ffe 0xbc019807b0122)) (q (w 0x1ffc2f0407b8002 0x1522048c8270ed6 0x24404cc3650132 0x26405d40d18dfe) (w 0x81c113877701a2 0x6dc0d8805900f6 0x157c017809b032e 0x39a019c0330002)))))) (q (q (q (q (q (w 0xb4c226407b8c06 0x62204cc3d5015e 0x212a024c0590092 0x177c29982550906) (w 0x16402485830cae 0x1240d880988093 0x207c10181bf0232 0xbc2af8367013a)) (q (w 0x65c13080ef0d72 0x4019821d04be 0x11341c180788093 0x8141ea808708a2) (w 0x196a03cc25f0362 0x8040ff80890232 0x157c02c825f032e 0x21e0008033043a))) (q (q (w 0x1bac36b83770561 0x79c0e6821d10a6 0x1f8c10e865f0982 0x8140d88079010e) (w 0xbc019821d04be 0x13a2024c0490002 0x72c05d8167007a 0x14ea03cc367103e)) (q (w 0x190c04481190f22 0x21e10081ff0dd2 0x20a42a4862903d5 0xd1427440898396) (w 0xd9404380890e02 0x98412f819700f2 0xbc02486610d72 0xbe0008033043a)))) (q (q (q (w 0xcc017821d0d95 0x190c06940018002 0x1c94369402f8492 0x34003854a8067) (w 0x6ec07840118022 0x1dba024c26104be 0x172c008407981da 0x18a441486f88023)) (q (w 0x2261a587f6810f 0x1b540e683730d9d 0x149418c85c68133 0x27610d861e8137) (w 0x2ee07184b90fb1 0x208a068c04f0d85 0xf540b740e78222 0x3be11985d081d3))) (q (q (w 0x3f62c580c30ba1 0x41e04f80a10205 0x59e2c5815b0be5 0x87c32f88190379) (w 0x6660e5881c82f3 0x6f61f181b107e9 0x70626080070d3d 0x20aa0e2c46f0a15)) (q (w 0x1e0068117000e 0x45e0ff831f0d9d 0xd601b803500cd 0x20a201bc7c70b01) (w 0x97c10082030282 0x86c0e041eb8c52 0x8361d487e88383 0x8ce36788030fd5))))) (q (q (q (q (w 0x5920acc53502b1 0xec401940c98192 0x39e0c280e68067 0x1ca0b2c2191015) (w 0x32406b407380ea 0x8fe089875e81af 0x1c32120c37f074d 0x20141be41138226)) (q (w 0x93610a82608487 0x70631481c103d5 0x122a0f5c68f04cd 0x9c4202425380b2) (w 0x98c0bd808684ab 0x2022043c24d0c02 0x21f42af412d825a 0x1160df8044851b))) (q (q (w 0x209c1c384c1080d 0x99214ac741089a 0x86c4164265834a 0x7460e88836853b) (w 0x20a40ff818d048d 0xa7e0ea8836831b 0xa8e0e9869d0d41 0x1022156c2f70811)) (q (w 0xa42c942b385b2 0xad627982868053 0xd7215bc03b0c01 0x106415942cb8a4e) (w 0x75416f840c8567 0xb66247818a83ab 0xf2216dc1b10bc1 0x1f5a171c2bd0586)))) (q (q (q (w 0x21341d4839f0282 0x9c4009878285cb 0xf5403142e784e6 0x17cc3ec85d085d3) (w 0xbd6061833485df 0xfa217cc5fd0972 0x159218ec4f70376 0x15c42ec851d0fda)) (q (w 0xc8e045868a863f 0x1ff218ec0ed0639 0x9f41ae432b8706 0x6dc281427d84f6) (w 0xcce373850a865b 0x130c1b982c30595 0x1b9c18e85068597 0x17643ec84bf08f6))) (q (q (w 0x141a18ec0c30692 0x65c0dd81ab051a 0xd8422a831c851b 0x13a4262431d8d4e) (w 0xd74133833d857a 0x1c7c3f482f7076a 0x4ec41343458dd6 0xf240db81b104ba)) (q (w 0x16b209dc2c3098a 0x10241038347837e 0x4ec1ae82f7087e 0x13d417c82a705a2) (w 0x141c28e80510116 0xd841a480ed01d6 0x99a17cc3450ae2 0xd1619684f710da)))))))) (q (q (q (q (q (q (q (w 0xc7422a845305f2 0x1d414b42f98d4e 0x1c4400c431d800a 0xb0c0dd80ed07ea) (w 0x11542e44019858a 0xc7421642c585f2 0xd2e00c87f685f3 0x794293834d86ba)) (q (w 0x17ac2ef83610aae 0x1bac17c843e869f 0xd3417682f70812 0x1a9c3f1834f0596) (w 0xd8413e82c50bbe 0xb7c0ec42c5847a 0x7ee03a81fa8597 0xbe621d83950809))) (q (q (w 0xdb42358045080d 0xaac3ec8083097e 0x8a416540458186 0x1bac21f8405080e) (w 0x209c11682648107 0x1a9c07587af0c72 0xd8419884a90002 0xb14178827d060a)) (q (w 0x794219840484cb 0xc1432c855707da 0xb14178835d0586 0x21ec2e4426584ca) (w 0x123423484550597 0x6ac2af8059030e 0x54c3538243032e 0x1a441618265079a)))) (q (q (q (w 0xc1432c827d06ba 0x177a132c2c505e2 0x1f8a1a6c2650b46 0x177c1ae834d0696) (w 0xb14178826506c2 0x17643f686e084cb 0x6b60d68192858b 0xe721a5c62b01c1)) (q (w 0xe0c1c28659061a 0xb0c37a835e869b 0x1d1a1a7c4c306e6 0xf541dd427b84f6) (w 0xd5620d882686a7 0x1e2a1acc2ed0f15 0x1aa21b5c1e50dea 0x7ec30b43718766))) (q (q (w 0xbe418941fb861e 0x18fc0fd841306b2 0xbe6209836b047a 0xd662ec80450b91) (w 0x10ec1ba837105f1 0x137c13285a10826 0x89217cc2650b42 0x11642e78459008a)) (q (w 0x11643d2404586b2 0x6dc0d8835984ce 0x54037826686d7 0x6c402c81590022) (w 0x1762008c6b5098a 0x157c0ad808108b2 0x11642e44015847a 0x30c379406f8b9e))))) (q (q (q (q (w 0x1fe41f7415985ea 0x1d418983950736 0x149c15986fb03b2 0xdc60d584c506be) (w 0x112420d801106bd 0x157c02280118832 0x11141a4837106f7 0xc742064371847a)) (q (w 0x8f41b881e50f06 0x6ac1bd431d84f6 0xbb41af84c5056a 0xbe42228349063a) (w 0xc7613d8265015e 0xc741a9c34f06a5 0xc7613d8265015e 0x1d435a84490811))) (q (q (w 0xe8401180a30266 0x41d5828f0626 0x1d437783128047 0x10143c1840d0892) (w 0x1964354802303ca 0x148c045834a8047 0xc7c3fc84590232 0x98c10380eb07e2)) (q (w 0x8f41a481ab0c8e 0xb621b8c0c30c6e 0x1aa435984bf058e 0xe241ff82f502b2) (w 0x54022805905a2 0xdc42af80010046 0x99422283490c6e 0x1bc11e831d05f2)))) (q (q (q (w 0x6dc0d883548047 0xf544378063089a 0xc741ad802302b3 0x792011c2f904ca) (w 0x13141af8527025a 0x441dd412d8356 0x157c022827b0892 0x111411e8349025a)) (q (w 0x2bc1a98265015e 0x8c17c827b04ca 0x201440987a88023 0x4b634781ab0fea) (w 0x11241f881970871 0xd2400a804500b2 0x8c096855f088a 0x562011c26505f2))) (q (q (w 0x8c037412d86b6 0x4417c8265025a 0xbb40fd83128023 0xb0c1d78395050e) (w 0x209c3a086e303ca 0x10ec35580830452 0x44209863f06ea 0x46132823d05f2)) (q (w 0x8e13d834f0ee9 0x2041c32b0d49 0xd7c19884c50356 0x168400882f104f6) (w 0xb143f0828c825b 0x17542ec82870cc6 0xbc41a4812d06b6 0x4b613285a10022)))))) (q (q (q (q (q (w 0x1754352835b0045 0x8e1328011025a 0xfc420d81b70125 0x9942d084590f16) (w 0x44178835f0586 0x1142af40238046 0x198c1f681ab0892 0x1aa415084450692)) (q (w 0x8c13285a10c52 0xd6c04140458022 0x4413280450046 0xbc43c5402380de) (w 0x4401182650826 0x11431486a8808b 0x44011832504ca 0x9dc13c835c8023))) (q (q (w 0x1163bc855e8047 0x20e2dc84590b55 0x9c420280230826 0x46008802384e6) (w 0x13ba049c08b0cb5 0xa0c2ab412d80b2 0x9f4178833106ba 0x73c0af84c082b3)) (q (w 0x354166824b03f7 0x138c22f83ad0cf6 0x99637e874e847b 0xab213bc3750aad) (w 0x92213cc28705da 0x1720fdc24b03f6 0x284350405d825e 0x31407f41318262)))) (q (q (q (w 0xee30083630076 0xca40ac427d8262 0x8f431c415984ee 0x1bec41e824f00f2) (w 0xbc420481e50a8e 0xd7417682f70a4e 0x440d58805098a 0xd7400c87aa847b)) (q (w 0x222412542778b06 0x147406a811f0116 0x1fbc1a285d70ae2 0x642af80591132) (w 0x794293827706ba 0x1f8c008823d02b2 0x5e200cc6a706c2 0x149c13b80190d1e))) (q (q (w 0x8f43f1815903ca 0x6635383610022 0x566149812f0745 0x182c06280ff048d) (w 0x32062c6fd04ca 0x22c3ed40c98192 0x5e60f6858881ff 0xaf4322423d8022)) (q (w 0xa141ae42658586 0xbdc3e642778506 0x1aac422428385da 0xa1617682f70e62) (w 0xa362c584550b05 0x21b441342a18022 0xf24449813b036e 0x4ee16182bd098a))))) (q (q (q (q (w 0xab638080d509ed 0xbdc293873100d9 0x1b609d835d05da 0xb0c39881b70795) (w 0x1b438783050486 0x1a9c1508277055a 0x6600c87e306c2 0x62036c0110c49)) (q (w 0x4ee036823d030a 0x9de354870f0c39 0x1672150c62b0fb5 0x182a156c52d09de) (w 0xd3c00c40398072 0xa8604582a0858b 0x4bc0ac83ab1065 0x100c01740c5818a))) (q (q (w 0xeb4378412f85be 0xd7c15981cf0982 0x18a4078825d098a 0x55212ec0490cd2) (w 0x97413184a50356 0x4ec2d080490cd2 0x1bd415a40498032 0x64314804903ca)) (q (w 0x1eb42d3404984f6 0x9ba0aac6470356 0x212ec19f034a 0x4ec2d0804902aa) (w 0xedc3d440498032 0x6ac0f286790ac6 0x18a402486a9018a 0x31600c813b0b42)))) (q (q (q (w 0xb6a0aac1b30949 0xedc11c41b3836e 0x92c0e781b304be 0x3140aa80d5059a) (w 0x168431480490d52 0x169a062c0190276 0x3ac35c80010c72 0x168409d8049018a)) (q (w 0x73c12e40498032 0x18a40b582470b66 0xb7c0398296818b 0x9240178331042e) (w 0x6bc08241558566 0xd406941af836a 0xf1422640358496 0xb8c1af40d38802))) (q (q (w 0x53401a41b38dea 0x3c414a81af04be 0x75c252840101a6 0x9ec3148155039e) (w 0xb1406280010366 0x6409d85a105f6 0x69426040358092 0x5ac12385b3039e)) (q (w 0xf1443940c58c52 0x984252814d8ac6 0x9a0aac247059a 0xc1418782a5028e) (w 0x34c0318449080a 0x354076824b00c2 0x130425282910056 0xd6c0aa81cf0c16))))))) (q (q (q (q (q (q (w 0x31437f86290d52 0x1684024803501ae 0x31400080190276 0x64024803501ae) (w 0xa12013c5a10276 0xae209878b05e2 0x57c37181810b65 0x1b1c00086ab020a)) (q (w 0x4ec057802b0652 0x61400c80270826 0x9da015c019004e 0x104c015835b0c52) (w 0x1622013c019004e 0xae008857d08b6 0x9ba01ac2b706c5 0x1260d1883910e6))) (q (q (w 0x190c11d829f0211 0x124000820904de 0xad41f68131075a 0xa0c0e982fb098a) (w 0x2bc13d835f0586 0x9c01582830032 0x5c400086968093 0x180401a812b0e06)) (q (w 0xac0e980490076 0x494151402b804e 0x5b413781070d42 0xaf413283cd0412) (w 0x6cc1a7835f0586 0x1ca414182fb015e 0x8ea024c019004e 0x1a8404b8125029a)))) (q (q (q (w 0xec30080a10e06 0x8f4024835b0656 0xae01380190056 0x7941cd83310625) (w 0x27c0ea871d043a 0x9ec017812f03a2 0xbe14181d30f16 0xbc166809d010d)) (q (w 0x8f40e980190056 0x2840e0402f804e 0xb3413e803b049a 0xbc394816b0092) (w 0xac11e81d3048e 0x40a015c0270032 0xb7c0218131006a 0x802017c4130f9a))) (q (q (w 0x1ca4421863f00ee 0x74c3e6802f03ca 0x1b8a017c4130086 0x1b4375870f0586) (w 0xac209802f0b0a 0x8c0088019004e 0x11540c285f68023 0x8e1da87568033)) (q (w 0x952013c2290e75 0x12dc17f402b84e6 0xd64038252805f 0x15d201dc1b10225) (w 0x14aa021c5c30f42 0x1262c0858709de 0x8ca00fc01f026d 0x83437586cf03ce))))) (q (q (q (q (w 0x8a43d44061843e 0x7a411a4063845e 0x1de23680e480db 0x60435b4087809e) (w 0x642fa40978dca 0x16c0d0401988b2 0xfbc1b7877c80b7 0x5c43ee81a70b36)) (q (w 0x54c2cf859d04d6 0x68c119409d876a 0xfb41da84350f66 0x27e20f83f10dca) (w 0x145410582110481 0x1134371809e8143 0x96a04fc5a10d4e 0x1b8c37287b906ee))) (q (q (w 0x1f62057c44d083e 0x6fc1fc84e7097a 0x5ec11f8247017a 0x18ec1b787b30b26) (w 0xfb4034859b076a 0x163c2cc83f10dca 0x107c20786e30b3e 0x16742288349089a)) (q (w 0x1684353809f015e 0x4f405084d6813f 0x157c000859d0afa 0x5ec0d1833d0e32) (w 0xa1c3d982b902ea 0xfb4034859b076a 0x27c2b483f10dca 0x167c207841f083a)))) (q (q (q (w 0x10bc371844d08a2 0x166435384450b42 0x16342a085970b1e 0x28622686a6813f) (w 0xd2431d812d0b91 0x11442af85330bb2 0x5ec0d183b9057e 0x104c133828706ee)) (q (w 0xed4050841f083a 0xfc437283ed00d2 0x16ac2ea86a70b42 0x223a034c09f08ba) (w 0x27e245804d00b2 0x2861da879f07e5 0x1b5c08086c704cd 0x12e439740af8b56))) (q (q (w 0x1724299865705ae 0x15c431d86a90692 0x10ec10c83b3089e 0x18ca062c5ab087e) (w 0x176c05fc1c7017e 0x14cc12484090c4a 0x15c41ab833f0676 0x81c0f18219089e)) (q (w 0x34e30d85a10d4e 0x34c06bc4a7089d 0x31438785bf06ce 0xf542ec85ab0c36) (w 0xf8c1f080af0a3a 0x16843538069070e 0xc543b285be818b 0x141c19285d700a6)))))) (q (q (q (q (w 0x9ac1cf855f0882 0x69c0a481b9050e 0xfcc20e84130282 0x31413383b50142) (w 0x2bc28e83d50b56 0x1a41c383e307c2 0x9a2050c5a10d4e 0x29c15482af0536)) (q (w 0x192c2308337066a 0x1afc2398475002e 0xc6404586ad0696 0x2f4061869a802f) (w 0x16742a08597002e 0x1174353806907aa 0x2fc2cf40178142 0x14b412484090afa))) (q (q (w 0x164c1ab833f0676 0xd24050845d002e 0xa5a00bc6a7089e 0x190c1768217102a) (w 0x15f414386a90492 0x1b6421d868b0766 0x16441b2870f0b26 0xf841c3808b002e)) (q (w 0x1a41ea859d0b1e 0x8ac28a81e3040e 0x11742d082190ad2 0x1a9c22783490142) (w 0x1b5c06b40178c36 0x186c00b843f0e1e 0x163c1f083870b42 0x28422e86a700d2)))) (q (q (w 0xa241ce87bc802f 0x1f7408c8692814f 0x16742d0855f0ff2 0xf8c00b87b307aa) (w 0x28422e80690d4e 0x6443ae809c815f 0x1a140dc80af0aba 0x16425885010996)) (q (w 0xc0405e804d00a2 0x9ac05386bf0916 0x1ecc1da83d50b3e 0x1a435383e3002e) (w 0x164404683190b42 0x4ec0a108ba 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425561),(3,1026919682631073959),(6,1026919682631073931),(8,133605495619799),(10,1117021362125758507),(11,1573045),(12,133053859905633),(14,96768768532615),(15,1035927981128999055),(17,136903694753961),(19,1121515068766822581),(20,8043645193034236928064),(21,16376553667),(22,136904701575352),(23,26599578134316626766872598),(25,1121523315976626345),(26,76170812696490282544652313),(27,981886983817895994),(28,601697498894834647785387901062),(29,1121512868468498605),(30,981896331747737756),(31,1558304301452582941),(32,8412544060560386654376),(33,69521130654015936266649614),(34,15839273006),(36,70730204065627242857185294),(42,134702322532448),(43,9003105606937009897652),(45,842269349196734603),(46,1040428282691068039),(48,616567287546068798802306121896),(49,75264044855604722401665196),(52,1933504),(53,139102986313901),(54,9039769388963176186008),(55,16644784218),(56,116560246309013),(57,12550594707),(59,216198623455789070),(60,106114483200145),(61,166577756618766),(62,9003105606937009922230),(63,97316912881702),(64,9150639005139001606187),(65,2031811),(67,216198623455789073),(68,1134986277444886619),(72,8670951598329846628490),(73,2029358046731238055950),(75,16711999661),(76,616567590478459443214514765992),(77,9298122867041077305433),(78,133055269830681),(79,6494001559868256337945),(80,1572960),(84,9335079420980134019240),(86,86747548829283254440157198),(89,1022423230366228648),(90,7933050312382290796692),(91,1026919682966642856),(92,1049464069583937707),(93,481935743770640398),(96,157236269916174),(99,238050374803503),(100,8412557569709195894923),(101,157242713522190),(102,13208332675370105315375),(103,108203104088588605979025455),(104,34759975017706603029930001),(108,127008761127081),(115,139104462839981),(116,9335110971466762797228),(119,10552672637127211581454),(123,6530935620549127372944),(125,15571148995),(126,1135026965348057115),(127,157233854144537),(128,136903694557337),(133,873797843311214726),(139,8486371569801828384942),(153,819750800968704134),(154,1035923583082487942),(155,1035927981128999046),(162,13208337187767973240879),(168,1035927981665935530),(172,1040455773166362759),(174,2170465435547780508135207559380998),(178,1121523862846480534),(179,9298212957725321977899),(183,8707921672960638042284),(185,1053944578930204810),(187,129757942718631),(188,16644522042),(194,16980582593),(198,564557181985426464443366473896),(202,6862977020473640075402),(204,1053945129424298158),(205,13355924648408021164079),(208,842269349196734606),(212,106114617417873),(214,96218408689806),(222,139103791751341),(226,614061785242683180695452770346),(236,837769598330101906),(237,10588949062300115591190),(238,9298212975316300472413),(239,9150688575525322817748),(242,15705358563),(245,869295345477451872),(246,12483239994),(248,117657945169943),(253,8966144543353965183130),(258,129205704016046),(272,1053945129088696492),(274,1053948423999258730),(283,1116998273120755879),(289,121510599082160),(294,106115154485408),(295,76171477315282263801692328),(296,11437823592292419944470),(300,1121529913448792245),(307,98967590600800),(309,16242262243),(314,4746653355894328173782950527434919),(316,73450656252294015177212082),(319,1135044011537137865),(326,16912957498),(332,108816532174561988472799270),(334,106115154436265),(336,252231818856939545),(342,70729244699792236700237838),(344,129207784661197),(349,117659959230487),(351,129207784546474),(357,1288149346638323759),(361,1103507265045233832),(366,1094498968963571890),(368,995413179554291858),(370,1121523315976356014),(371,133603750527158),(372,1139539913509388492),(373,133603213615274),(375,104581381609640741120475162),(382,1540287703315832914),(387,133055739748507),(395,136353804386393),(397,106115221545133),(399,579421831558026408699181621307),(401,3948017612971301068825),(403,3481903),(406,136902151053472),(409,1288165842534465562),(412,1558304301049856059),(416,7158165463547868733606),(419,806175123316088846),(421,252231818252861462),(422,133606166798551),(424,138553096110173),(428,136351522848936),(437,136352395329713),(443,16242229475),(444,9335169514413695025309),(487,211692274780913678),(489,14499591230488700059682),(495,1058458625931321514),(520,14647165183078376472610),(533,1135043461982617780),(562,3449143),(563,1035927976296177703),(572,1121530462063755417),(573,3547423),(576,1116972981198831736),(578,102816082608267),(581,396364600662237198),(583,3547439),(585,3948013091778749390865),(586,16624574910307145563291670),(589,1400667868462891030),(594,9150454355355659141272),(596,9298276039463033012434),(598,3514703),(599,3449175),(608,1026919683100868776),(612,3449191),(613,3481959),(618,2973999),(620,8560266647881624453293),(625,229),(626,15839584457),(629,1053937981860438171),(630,3449209),(635,12953428128),(642,119856431898714),(648,74959009283906837427200087),(649,55011732994507992415272974),(652,1515689),(663,133605831123122),(664,119857236893723),(671,1139547611231748280),(679,80273610948704),(682,19194306586),(684,12953452601),(685,1135006073687965820),(687,1425454),(688,1417387),(697,106114214731921),(703,1139531664957218976),(720,2031808),(726,252231819058159630),(729,873801143859667114),(730,129208186962093),(738,1753174),(752,1026919682631098536),(758,16644882534),(765,2941231),(766,157236270161942),(767,11142297321521979711530),(770,101167352135703),(773,8965991420966902775942),(774,129757942767789),(780,139103993348298),(788,2072805),(790,16980418780),(791,9335079442972581363906),(792,396364600662482970),(794,1292563332980850710),(795,16644489270),(796,106114617548960),(797,9335079443522806939842),(798,7121285487298574753916),(800,869297544769192109),(801,12550815883),(803,12953518255),(805,3416411),(806,1135044010932404326),(807,1135013220848730158),(808,16980222128),(809,127006881996969),(810,15503745190),(813,216198623187353614),(814,102816619602090),(818,134156727574675),(821,12416581801),(822,12550750259),(824,102816753819802),(832,139103993348266),(833,139102986346675),(836,3416427),(837,481935743770910742),(839,12953510057),(842,8412692695292619317442),(849,136905573728361),(851,2064576),(852,9335079443521531822237),(854,157236001456153),(857,127008761372873),(859,16711999664),(861,134702725243050),(864,23018520590),(868,12953452713),(869,12953518249),(875,9187505488733100589209),(876,136905574113496),(884,101167352135815),(885,1121530462130938039),(886,1121523315976626377),(888,15570837649),(890,1139544311555875029),(891,1139544311555596466),(893,106115020251311),(899,136902151168176),(900,8560329705972183711912),(901,15772483789),(903,9187505488733838868674),(908,1089973926376145066),(909,15570772137),(915,129205167079597),(919,157233853972505),(920,1121529911972421813),(922,16980541675),(923,19194404878),(930,15772000401),(933,1121529913046393045),(934,12618090910408166268950),(937,139104530170037),(938,139104530301109),(944,12214255633),(945,1026923531458674856),(946,463919145969459214),(947,96218878656654),(948,1044962122311000233),(949,1058470171877130378),(953,1121529913046163637),(957,1896072624640639014),(960,1053944579802652841),(961,8966135548799832473746),(962,8412584591307564245134),(963,127555161399467),(964,8523413684433464967302),(966,15369437304),(967,12953518253),(968,26391433494550),(969,127008760782983),(970,138555110088899),(972,136904701657254),(973,139102986543277),(978,1116991675178483832),(979,9298276039463032750258),(980,8412526042313250930856),(982,873801143859667117),(985,864790096045736000),(990,1035945574924869696),(991,101716571013289),(992,127008760971335),(994,102816753819818),(996,1139539913844588713),(1001,136905037242544),(1005,19193520150),(1007,8597223195221127954626),(1009,2064632),(1010,1121502422369714342),(1011,9150404799260976144438),(1016,1121526064151470256),(1017,13208386729564038815782),(1018,106115154485424),(1020,8744810635517526139046),(1024,15772459226),(1026,1876144),(1031,1630361895557619754),(1032,9150418326558640308376),(1033,16979984557),(1035,995384038738034832),(1036,136902151168173),(1037,806229551289401399),(1040,16980345005),(1042,130304678707373),(1043,124806650757288),(1047,106115221364881),(1048,139104597385393),(1054,15503728809),(1055,9298280542513306992820),(1056,11437499272096421175318),(1061,1288149350664855566),(1064,13208337187768711438383),(1065,136905574113464),(1070,1121529912375124149),(1071,15503794352),(1074,139104933011676),(1075,139102986379445),(1077,15772164269),(1078,136902151151776),(1079,16980467888),(1081,139104060121269),(1085,157236270161967),(1090,8117409660680814149780),(1094,216198623187353617),(1101,16711688361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640415,get4 s1640415 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640415 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x27c14483a10f79 0x27429f81490286 0xf8c00b87b3076a 0xc642d080690d4e) (w 0x276050845d0b22 0x6fc144849b03e5 0x1b5c080409f8742 0x1c3c38d8440814f)) (q (w 0xed40538515013a 0xf842c780170f66 0xe1c050845d07c6 0x5e2d086a700d2) (w 0x1a604681db0d59 0x2360d187870ecd 0x27628384930bb1 0x1472050c7c50e31))) (q (q (w 0xea407d40a781a2 0xbe0e3802e815f 0x64a05fc1a30f59 0x63412f40c58f0a) (w 0x34e08a831b053a 0x16ca01bc0370091 0x96206bc15f033e 0x419740ed8452)) (q (w 0x10ec03684408203 0x64400f818e80db 0x40e35d8852803f 0x41606a800101e1) (w 0x13aa083c1110e31 0x21cc3e2867107aa 0x102433282e08213 0x106c089c249089e)))) (q (q (q (w 0x191a095c1cf024b 0x6142bd412d844e 0x4c61b9876a825f 0x1472069c21501a5) (w 0x4ee2eb85bf0eca 0x149209ec33f06cd 0x177c04d85c7006a 0x26e18883a2806b)) (q (w 0x130411183b5107d 0x39a0a0c1cb03a6 0x87c3f140e783a6 0x1302073c0e70f1e) (w 0x39c0e586290d1e 0x5020aac7e3029b 0x554217821f0f1a 0x102073c0e7029a))) (q (q (w 0x42a069c0d30242 0x6640b68073015e 0x34c02081350cba 0x42e10f842f0f1a) (w 0x1ba40858127022d 0x1e3432080d30402 0x87c07387e5085e 0x153c22c848081a7)) (q (w 0x804069864300e6 0xd62039c0e70dd2 0x91a085c21b042a 0x39c069810b0ac2) (w 0xd94008407380e6 0x48410d834081a7 0x85432340e7834a 0x4860cf8812822f))))) (q (q (q (q (w 0x116414e81170f49 0x4862af87e30242 0x1f8a09ac19f0e0d 0x4d40cf81419026) (w 0x39c08b8266826b 0x102073c1350b56 0x10bc10f878d053a 0x39c09a81830242)) (q (w 0x6dc38340e7822e 0x87c217878d0082 0x6c40a041179032 0x4d608b81eb0243) (w 0x484085868f0081 0x45c09a84590bce 0x173c04081c48083 0x42e2af84590b12))) (q (q (w 0x42c2c1809d0b91 0x1fd40c281970376 0x2b4077409d8abe 0x1154112858b00b2) (w 0x39c039855f08b2 0x21ea085c041042a 0x17242ec8059015a 0x1cc2af810b0b06)) (q (w 0x274020821501ce 0x27602080e700e6 0xddc0ff839703bd 0x1cd420d81e70846) (w 0x854088818501d2 0x2b603980e70082 0xf5c1d4837702dd 0x184185870f02ca)))) (q (q (q (w 0x81408a8111021e 0x266087809881d3 0x3a418a80690b8d 0x3f404c80610bee) (w 0x11543f185250ba2 0x10410a810f0002 0x1cc073809d015a 0x5bc1f587f480c3)) (q (w 0x264429843d06ee 0x1543f182150222 0x1cc073804100c2 0x1fa030c09d015a) (w 0x7fc10087f50232 0x854073855f03ce 0x93402040698082 0xc5422a813a80ff))) (q (q (w 0x1f8c42986eb006a 0xd9410a855f00d2 0x39c000804100c2 0x20400a81ec806b) (w 0x1a0c3028076802b 0x6ec0788357002a 0x1fd40c280ad032e 0x8542af8059006a)) (q (w 0x4020806100e6 0x13f201ac07f01ce 0x164028855f0342 0x19c42f04041809a) (w 0x116428540518286 0x6400b40618a0e 0x1a601a80168033 0x2fa039c4130809)))))) (q (q (q (q (q (w 0x4440844077815e 0x20618f85c880ff 0x2661e084d50315 0xe1c2f180110895) (w 0x18a43b140118712 0x244400800c813b 0x165401482ac801b 0x115417740298b26)) (q (w 0xd423980810c96 0x14c41a880291096 0x1302024c0490053 0x2e41f640918d06) (w 0x2b615f83d707e2 0x2e63a586f50fc5 0x12612b83650091 0x93a073c0eb0c71))) (q (q (w 0xe8c3c48123017e 0x2e43ca84a9061a 0x1302074c1d3069a 0x195401c40eb9042) (w 0xe609187690296 0x5dc1cf40eb81d6 0x20841f084c1075a 0x1e24136828f050e)) (q (w 0xd3405c80d301d6 0xc4a074c0e903a6 0x3ec01580eb8866 0x101207dc27104da) (w 0x100c21f40eb81d6 0x35c11a80eb060a 0xcc260839d0f12 0x74c05180fb069a)))) (q (q (q (w 0x35c03640fd83ae 0x3f418483a90e12 0x3a401984c101f6 0x75c0e9834d0146) (w 0xcc03b84c080db 0x1de0368001069a 0x12a422881810f59 0x1c40798237016a)) (q (w 0x324242805b01ae 0x405c80d3001e 0x20843ca405b8982 0x34c260805b0c16) (w 0xe403b806d069a 0x147201cc06d0002 0x97c2ca405b81fe 0x624103820f032e))) (q (q (w 0x11dc232832703de 0x164045805b08ea 0x1f6a02dc5710a3a 0x46404581bf0c6a) (w 0x11c033406d8746 0xfc27e8529008f 0x54c0988577059e 0xc9c0c4818b032e)) (q (w 0x15bc23984770c96 0x14a405e888480e3 0x10403880c101c6 0x34c1b2806d0ade) (w 0x1061d1811903a6 0x36a036c17d0195 0x143a036c06d0e6e 0x13e2036c06d0182))))) (q (q (q (q (w 0xfc167850f008e 0x65c0a981310a42 0x192c19381890316 0x164036847308ee) (w 0xc06980410a36 0x75c05c80850f26 0x4a4260805b0036 0xa4c1d18119069a)) (q (w 0xe40ac80010abe 0xe1b281bf03a6 0x10aa00dc82508a1 0x51c003801b0752) (w 0x101c186839d0746 0x2e40698003081a 0xea41ce4003869a 0x1f7a01cc40d061a))) (q (q (w 0x51c003839d0f36 0x9c418683a3073a 0x34c20680390f4e 0x762003c34d0172) (w 0xc00382df00d2 0xfe06988208073 0xe8c21a83110405 0xe642204041873e)) (q (w 0x3ac1ce40478612 0x7f40fc804700b7 0x80a020c4050082 0x130406c81270136) (w 0x2e4020842b007e 0xe42028007069a 0x34c359862e807f 0xfc173834d0172)))) (q (q (q (w 0xf9430640418006 0x16c3cc81330732 0xcc37684c1050e 0x1403a80410952) (w 0xe401f82e70f06 0x2e41a68003000e 0x340b1801e8007 0x16ac22a85bc800f)) (q (w 0xce22a855a801b 0xe600082310635 0x16002800b00bd 0xec1f984350055) (w 0x5c3f181b10f1e 0x226c3f1402b8172 0x11542bd403f802e 0xac01f80328083))) (q (q (w 0x11c01f8266808f 0x15cc199402b8056 0xfc3978522807f 0x30c19c84bf08f6) (w 0x5c22c86370b12 0x22c1b4868a807f 0x15cc0028190808f 0x162402385230002)) (q (w 0x5c22c8637036e 0xb443c1800b02e6 0x11642f84005807e 0x11642e74005800a) (w 0x5a002c365000a 0x62a005c7810c8e 0x56c02c808b00f6 0x42af851d08ce))))))) (q (q (q (q (q (q (w 0x15c42c180c30016 0xd6400285c90bb2 0xac02b841306ca 0xac06988210006) (w 0x2b4174400580d2 0xac1fb8011000a 0x34c432400586ca 0x16b201fc02b0017)) (q (w 0x1b2c00b404780b2 0x2dc12340578a32 0x16c03584c080b7 0x8e412f801680b7) (w 0x6c1ac405f83a6 0x16e000805b00be 0x74c2288181003d 0x16c3b1801b02be))) (q (q (w 0x44002803f00ae 0xd941fb80030056 0x3d406e400381a6 0x113c3f14005810a) (w 0x4606980030802 0xc4138273017d 0xf43a280048057 0x1c3c19083df0582)) (q (w 0x21ac1b28235087e 0x75c413838304e6 0xac000801103a6 0x1606980030802) (w 0xc8411a81b109b1 0x79436c88530752 0x440158001000a 0x10040e9882704e6)))) (q (q (q (w 0x2dc1f840058006 0x209c1c1800502fe 0x209c39380058006 0x25c41340118006) (w 0x1f8c001801103ca 0x34c41380050036 0xe5c04640058006 0xe0c024804d018a)) (q (w 0xc0f28827000a 0x1f8a008c36506a2 0xc413801b8072 0xc8c27f40118022) (w 0xb3c27e84f90a12 0x141401cc0890057 0xd9400881a901ce 0xc4138035000a))) (q (q (w 0x1e1b980068023 0x39c18d80970471 0x6c040403d806a 0x442c1803d06a2) (w 0x209c0cf800703ca 0x141b280350006 0x11cc344880e800f 0x160c2ec82cb02b6)) (q (w 0x31c26e40118b92 0x1e401c401b8336 0xde01a8059006e 0x16401580790051) (w 0x95c01b801b03ba 0x174200dc011006a 0x4400d802988aa 0xa42e4401186da))))) (q (q (q (q (w 0xa63bd84748037 0x17bc2bd80ef023e 0x119c01482ca8057 0xac22a85d70b06) (w 0xf640d883ef074a 0xdcc1b2803500b2 0x1c000855f0022 0xc413836d06ca)) (q (w 0x2ac1894005800a 0xa1c11c80b1051e 0xffc20c81e504be 0x21941ee83e70302) (w 0x142bf8451089e 0xe0c13980d3006a 0xe00b8003104e 0x5c00181b70d91))) (q (q (w 0x34c3a987e28007 0x217400b40058006 0xc20b8409060a 0x119c2af4007800a) (w 0x11940fb86fb0752 0x22c00b85fd08ea 0x15c423c843d0a3a 0x73c0e681e30b06)) (q (w 0x1420b8007037e 0x1600183650b92 0x97c1b688510c9d 0xc141d2864d080a) (w 0x2c42e80ed0af6 0x1e00284550006 0x1a008c44f0bf1 0x17f423d8229099e)))) (q (q (q (w 0x15ec292858b0116 0xc06980110016 0x1e002845908aa 0xa620b841b0bf1) (w 0xca439880070ba1 0x44005885d060a 0xd9422a84590052 0x5c002800301a6)) (q (w 0x1564420400380d2 0x2ca002c47508ca 0x1f421f4007907a 0x176c05385be8017) (w 0x892008c5070b92 0xa600b845908aa 0x17f2015c2d5005d 0x22c043402f8116))) (q (q (w 0x6600c85da806f 0x3da01cc08b1119 0xaea01ec193035a 0x614291403f806a) (w 0x12622a852508b2 0xc08981e91021 0x18a406b8063006a 0x15e2d9824504be)) (q (w 0x194c245828b0085 0x18a403185ad0fce 0xc2e281bf0a26 0x8401a825f040e) (w 0x15c12481fb0c16 0x35c2d98169009a 0x49404e40218c52 0x18a40288143048a)))))) (q (q (q (q (q (w 0x10c01081928087 0x97c06b85b30006 0x97c22280d70c7a 0xe3427684308043) (w 0x37c318834b08ea 0x44c02685b1081e 0x10c12281930746 0x14442dc826d040e)) (q (w 0x9c40398009001e 0x145c047801304e6 0x171412f84450c7a 0x2f401a80210ad6) (w 0x1efc17584c08013 0x1341a3400f848e 0x10c00481930492 0x111431e8517001e))) (q (q (w 0x15ac12f82070c52 0x91a004c021006a 0x4340af81fb1036 0x2401a856b040e) (w 0x18a42e2825f0042 0x4f443340098356 0x19ac3d4400f8ce2 0x18a40d5825f001e)) (q (w 0x3c0af8106801f 0x1472004c0350012 0x24000400f8092 0x4440c282388027) (w 0xd4009878f021a 0x54c23282508027 0x47c07283cf08ea 0x11ec07f402180b2)))) (q (q (q (w 0x17b41458301096a 0x17140c283170abe 0x147a021c03f0012 0x242af80430042) (w 0x61431b403f807e 0x1d8201fc035007e 0x10e01a84fd006a 0x1fc024c83d0139)) (q (w 0x2402181bb04be 0x882021c03f0026 0x50c0a787c9013e 0x1460da825f040e) (w 0x2740dd807f04bd 0x171418b82bb00a2 0xd40c280130012 0x173a021c043007e))) (q (q (w 0x1b02028c50b01a2 0x146c27c874d009e 0x15c22c805080af 0x3c42af83790022) (w 0xc5c02180090b8a 0x1240958019030a 0xd415d803f0026 0x1294004807e8023)) (q (w 0x441308185006a 0x52008c0090002 0x6142854013830a 0x4c043850708b2) (w 0xa42ec40158abe 0x160c22a81668053 0x56c0c180170026 0x70c0ae40138052))))) (q (q (q (q (w 0x7cc08d811d0392 0xcc133403f83ea 0x614196886d0067 0x272021c01709ee) (w 0x98413187c50292 0x5c27b80430fc6 0x16b2021c1530026 0x13c00981530cda)) (q (w 0x6dc40b80908093 0x1f8c123824b04be 0x19402181530bce 0x81c3c78213014a) (w 0x14602480170026 0x15e2eb84550bdd 0x196c019811f0206 0x61412f8197036e))) (q (q (w 0x124103878f00a2 0x13c00b801302a6 0x16ec22a85a88093 0x174a028c017030a) (w 0xf4a02dc5e908aa 0x147202fc4d103c2 0x1960c180638002 0x7dc09f805f0531)) (q (w 0x17bc08f80cf06de 0x64135803f05ca 0x55c07c8183006a 0x61402d842f0052) (w 0xb3c032403f802e 0x6ec03040498092 0x11940f9820704be 0x6fc05e80e108ea)))) (q (q (q (w 0x5c123824b030a 0x214c35d803280bf 0x54c08f8057107a 0x19600b878f0fc6) (w 0xcc13583ff0e61 0xd441e885305ca 0x1a600b878f0fc6 0x6ec035c4550a0d)) (q (w 0x5c3b9825f007e 0xfe264846500a2 0x1044248819d0f21 0x79401f80330272) (w 0x7d40fb81e100d2 0x5c12b878f00ca 0xa40ab80f90306 0x12402f805b0fc6))) (q (q (w 0xfe23281530026 0xfc103866d03e5 0xfe0a9801308ca 0x1f6a024c06b0a19) (w 0x4ba01fc03f08ea 0xd42b8863708aa 0x42924051802e 0x16c22a806280b7)) (q (w 0x6ec082809080b7 0x91c3c7825f036e 0x17e00b86290496 0x16c02f80030141) (w 0xfc04a85c50116 0x60c0a9804300a2 0x4e0098017006a 0x33a007c00f002d)))))))) (q (q (q (q (q (q (w 0x15c201fc5ff0bf6 0x10600b80350082 0x10201fc6a3007d 0xc2e24043812a) (w 0x7dc01f80190086 0x17fc08f848908ca 0x79c42980570082 0x6fc3f180330452)) (q (w 0x5c0d881b7032e 0x146000800e807f 0x61431b81830116 0xa401f8017006a) (w 0x25431b405f8026 0x52031c017006a 0x65c00880170306 0x4c014803f0376))) (q (q (w 0x1c2200ac05f002e 0xd4001826b1062 0x6c40c2835903ce 0x17b400a8017036e) (w 0x18dc02f8495023e 0xd4014803f030a 0x65c0df80130306 0xe241694015802e)) (q (w 0x18a433580a8807f 0x5400b825f03c6 0x3c023804080bf 0x97c10387e30462) (w 0x6fc02f8017002a 0xb94076826a802b 0xfca023c0350752 0xa840074007800e)))) (q (q (q (w 0x97c103823100bf 0x5c3f18041023e 0x196c045805a80cb 0x12402780410306) (w 0x16e049800e809f 0x1940cb81bb009d 0x13e0208017023e 0xea41728047000d)) (q (w 0x15a003c017006a 0x60c3f18007009e 0x11e0018018800f 0xd641438423089d) (w 0x5c0c283e307c2 0x196228804f8c5a 0x1a600b80030021 0x97c103822d00bd))) (q (q (w 0x61431b811f036e 0x17e00b8035000e 0x61402f883d0bd9 0xefa02fc007002e) (w 0x47c1b7818b09aa 0xb44031830280d7 0x6f41ac841b0816 0x17141458145074a)) (q (w 0x12bc264806f05ba 0x26400c84890556 0x17b408f806b0316 0xa400a801303ca) (w 0x61402f80350c6e 0x1c22031c007002e 0x121c34483bf06da 0xeac1f98197030e))))) (q (q (q (q (w 0xd401480130306 0x1ae031801700be 0x46425687c10591 0xaac1e0809909b6) (w 0x1bc31d806480db 0x4c1fb826b00da 0x1c0c280830052 0x138c035805f002e)) (q (w 0x6c4328406380c6 0x14bc37b828706b2 0x19600b81850106 0xfc43288279009d) (w 0x13742478187032e 0x64032836d077e 0x4c03584e300c6 0x17c0418029002a))) (q (q (w 0x4e0038017030a 0x18416780550899 0x6140d883590376 0x4c1e88183002e) (w 0xfc4003805f00b2 0x1e02c801307a2 0x5c0458005005d 0x132c0668188800b)) (q (w 0x47c25a84b1091e 0x5614583010027 0x2174013827f050d 0x21ac0194027830a) (w 0x16400a402f804e 0xb434a83a0802b 0x46408f8057015e 0x13e00b81850082)))) (q (q (q (w 0x1c3878023005d 0xe2400b8185001a 0x9c3c780328047 0x6140068435076a) (w 0x16d2013c0170712 0xca017c0170362 0xce00b822f0452 0x65c0dd888d0091)) (q (w 0x8c2e2825f0086 0xcc0168057023e 0x1040038027005e 0x2232013c017030a) (w 0x6ec0478049009e 0x1b5c1f9800f032e 0x9c21b82f30866 0x3402080230b8a))) (q (q (w 0x8e1c48017030a 0x60c000805900b5 0xea402b811f0082 0xfb400b81850082) (w 0x614019825f032e 0x1c01183d7002e 0xa0401d80168003 0x61400680230002)) (q (w 0xe40244001802e 0x3c1f986f1032e 0x1c2c1f683870dae 0x47c00680070886) (w 0x4019885300ae 0x8e00b81850082 0x214c02b80150081 0x5c0c280010066)))))) (q (q (q (q (q (w 0x840b74015862a 0xddc02080070306 0xcc429805707ee 0xf5c0008017030a) (w 0x17143878047000e 0x5c0c2800d002a 0x40200ac023070a 0x14c00940218006)) (q (w 0xb5441782fd0092 0x15c02085c5065e 0xac400d8019062a 0xecc140802106ee) (w 0xcc42981830046 0x5c0c280070002 0x11e4045800e8027 0x401980410026))) (q (q (w 0x4e00a8017030a 0x4c38786d703e1 0x6140068041002a 0x10fc0118385002e) (w 0x400b81850066 0x6003801710d6 0x18dc0c1803700a1 0x6ec0308197006a)) (q (w 0xaf41e6815310de 0x18a439a82f7050e 0xf5400b84510106 0x139400380010fc6) (w 0x400387e307aa 0xd0c19b806e801b 0x121c124864b017a 0x6dc2ff803f02de)))) (q (q (q (w 0x1cd41a481970362 0x18dc0c1845110de 0x17b41ea8017006a 0xa9c3408153001a) (w 0x1c00087e30c32 0x21bc3aa836a8027 0xf54006801306ee 0x5c00380010fc6)) (q (w 0x1e00b80450003 0x23c0bc802b0031 0x171400883170812 0x3c00b80350c6e) (w 0x19c02680ba801b 0x5c000855f0356 0x190c05e804b0052 0x1740bc80310492))) (q (q (w 0xc0788019000a 0x1aa4176806f001a 0xd431b82870c76 0x81c402886f0106) (w 0x1bec1f081ab04c6 0x4b4007864703d2 0x157c00b83e306b2 0x217c00383490002)) (q (w 0x42af80170356 0xd6432381e9089e 0x157c00b800707c6 0x9d43fc40038002) (w 0x5c000855f006a 0x740128312800b 0x5c0d58035026e 0xf2006c0010abe))))) (q (q (q (q (w 0x137423d800d0aaa 0x354121836f077e 0x113c00c80bd060e 0x1400480690492) (w 0xc2f6801f02a6 0xd6437d812d03d2 0x98c3238083006a 0x5c0d5886f0052)) (q (w 0xf8c1e880010abe 0x6ac323866b000e 0x61400b80010abe 0x163f18003802e) (w 0x157c0d5803502a1 0x1435b80170002 0x5c000855f0356 0x57c01a800a800f))) (q (q (w 0x79432383ef086a 0x5c0d5817f0fa6 0x42af8163000a 0x4640ca4009800e) (w 0x16b4265804d0fe6 0x58442081c7092e 0x58c014815f051a 0x15c1f783a5040e)) (q (w 0x22c0d5817f0fa6 0x1c3238231001e 0x10400b80010abe 0x62005c003000a) (w 0x97a004c00b0012 0x14001800b8066 0x5c000855f0356 0x1fc432340098012)))) (q (w 0x42af801702fe 0x2c0048007000a 0xe0028003002e 0x5c00081ab0abd) (w 0x6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h40 h55 h59 h61 h64 h79 h94 h95 h103 h112 h119 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1640415 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1390 u95 95) u123 123),Z2947,(R (R u1 Z18 1) u2 2)⟩,⟨Z497,(R u98 Z1739 98),Z3491,Z497⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2195 u47 47) u59 59),Z3903,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2561 18) 34),Z4055,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1428,Z3007,(R u65 Z127 65)⟩,⟨Z558,(R u98 Z1839 98),Z3596,Z558⟩,⟨Z948,Z2252,Z3935,Z948⟩,⟨Z1211,(R (R Z2645 u119 119) u123 123),Z4077,Z1211⟩⟩,⟨⟨Z249,(R (R Z1471 u31 31) u61 61),(R (R Z3122 u123 123) u128 128),Z249⟩,⟨(R u15 Z622 15),(R u98 Z1938 98),Z3756,(R u15 Z622 15)⟩,⟨(R u82 Z997 82),Z2309,Z3987,(R u82 Z997 82)⟩,⟨Z1236,(R (R Z2724 u55 55) u61 61),Z4117,Z1236⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3325,(R (R Z350 u79 79) u103 103)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2112,Z3830,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1052,(R Z2378 u112 112),(R Z4025 u112 112),Z1052⟩,⟨(R u18 Z1290 18),(R u120 Z2793 120),Z4144,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1395,(R (R Z2961 u123 123) u125 125),(R u65 Z27 65)⟩,⟨Z512,Z1746,Z3539,Z512⟩,⟨(R u82 Z902 82),(R u111 Z2201 111),Z3913,(R u82 Z902 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 (R u82 Z2587 82) 98),Z4063,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z172,Z1433,Z3015,Z172⟩,⟨Z595,Z1860,Z3639,Z595⟩,⟨Z953,Z2259,Z3944,Z953⟩,⟨Z1216,(R u120 Z2678 120),(R Z4085 u112 112),Z1216⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3220,(R Z296 u66 66)⟩,⟨Z652,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3787,Z652⟩,⟨(R u82 Z1007 82),Z2329,Z3996,(R u82 Z1007 82)⟩,⟨Z1251,(R (R Z2747 u119 119) u125 125),(R Z4124 u112 112),Z1251⟩⟩,⟨⟨(R Z403 u104 104),(R u34 (R u1 Z1668 1) 34),Z3337,(R Z403 u104 104)⟩,⟨Z814,(R u34 Z2125 34),Z3849,Z814⟩,⟨Z1063,(R u64 (R u40 Z2449 40) 64),Z4035,Z1063⟩,⟨(R u82 Z1329 82),Z2804,Z4151,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1402,Z2991,(R u65 Z31 65)⟩,⟨(R u15 Z524 15),Z1781,Z3547,(R u15 Z524 15)⟩,⟨(R u82 Z910 82),(R u111 Z2214 111),Z3921,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2619 u55 55) u59 59),Z4068,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z191 u66 66),Z1439,(R Z3095 u59 59),(R Z191 u66 66)⟩,⟨Z610,Z1886,Z3721,Z610⟩,⟨Z963,(R Z2275 u112 112),Z3951,Z963⟩,⟨(R u120 Z1223 120),Z2682,Z4092,(R u120 Z1223 120)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1503,(R (R (R Z3227 u94 94) u125 125) u128 128),(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z665 u79 79),Z2064,Z3794,(R Z665 u79 79)⟩,⟨(R u82 Z1012 82),Z2345,Z4003,(R u82 Z1012 82)⟩,⟨Z1273,Z2753,Z4132,Z1273⟩⟩,⟨⟨(R u65 Z440 65),(R u98 (R u65 Z1694 65) 98),Z3460,(R u65 Z440 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2154 98),Z3866,(R (R Z825 u79 79) u112 112)⟩,⟨Z1072,Z2511,(R Z4041 u112 112),Z1072⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R u120 (R (R Z2909 u104 104) u119 119) 120) u128 128),Z4160,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1424,Z2997,(R u65 Z115 65)⟩,⟨Z542,(R u34 Z1802 34),Z3578,Z542⟩,⟨Z917,Z2230,Z3929,Z917⟩,⟨Z1188,Z2630,Z4072,Z1188⟩⟩,⟨⟨(R u65 Z232 65),Z1444,Z3117,(R u65 Z232 65)⟩,⟨Z616,Z1905,Z3735,Z616⟩,⟨Z970,(R (R Z2302 u47 47) u61 61),Z3960,Z970⟩,⟨(R u120 Z1227 120),Z2693,Z4100,(R u120 Z1227 120)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u64 Z1619 64),(R u64 (R u63 Z3270 63) 64),(R u39 (R u15 Z320 15) 39)⟩,⟨(R Z720 u94 94),Z2093,Z3806,(R Z720 u94 94)⟩,⟨Z1037,Z2374,Z4014,Z1037⟩,⟨Z1282,(R u120 Z2783 120),(R Z4136 u112 112),Z1282⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1732 98),Z3465,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2163 98),Z3895,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1087 18),Z2539,Z4048,(R u18 Z1087 18)⟩,⟨Z1369,(R (R Z2934 u59 59) u61 61),Z4167,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1392 u95 95) u123 123),Z2948,(R u65 Z24 65)⟩,⟨Z498,(R u98 Z1740 98),Z3495,Z498⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2196 u47 47) u59 59),Z3907,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1129,(R u98 (R u82 Z2577 82) 98),(R Z4056 u112 112),Z1129⟩⟩,⟨⟨(R u65 Z128 65),Z1429,Z3010,(R u65 Z128 65)⟩,⟨(R Z559 u79 79),(R u98 Z1841 98),Z3614,(R Z559 u79 79)⟩,⟨Z950,Z2253,Z3938,Z950⟩,⟨(R u120 Z1212 120),(R (R Z2646 u119 119) u123 123),Z4078,(R u120 Z1212 120)⟩⟩,⟨⟨Z261,(R (R Z1473 u31 31) u61 61),(R Z3123 u128 128),Z261⟩,⟨(R u15 Z634 15),(R u98 Z1948 98),Z3763,(R u15 Z634 15)⟩,⟨(R u82 Z998 82),Z2311,Z3988,(R u82 Z998 82)⟩,⟨Z1239,(R (R Z2726 u55 55) u61 61),Z4118,Z1239⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3328,(R (R Z351 u79 79) u103 103)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2114,Z3835,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1053,(R Z2379 u112 112),Z4027,Z1053⟩,⟨(R u82 Z1316 82),(R u120 Z2794 120),Z4148,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1397,(R Z2963 u125 125),(R u65 Z28 65)⟩,⟨(R u15 Z518 15),(R u39 Z1763 39),Z3540,(R u15 Z518 15)⟩,⟨(R u82 Z903 82),(R u111 Z2203 111),Z3916,(R u82 Z903 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2594,Z4064,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z177,Z1436,Z3016,Z177⟩,⟨Z597,(R u39 Z1866 39),Z3684,Z597⟩,⟨Z960,Z2265,Z3945,Z960⟩,⟨(R u120 Z1217 120),(R u120 Z2679 120),(R Z4086 u112 112),(R u120 Z1217 120)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R Z298 u66 66)⟩,⟨Z653,(R u40 (R u39 Z2015 39) 40),Z3789,Z653⟩,⟨(R u82 Z1009 82),Z2332,Z3998,(R u82 Z1009 82)⟩,⟨Z1262,(R (R Z2748 u119 119) u125 125),Z4126,Z1262⟩⟩,⟨⟨(R Z405 u104 104),(R u34 (R u1 Z1669 1) 34),Z3339,(R Z405 u104 104)⟩,⟨Z815,(R u98 Z2145 98),Z3854,Z815⟩,⟨Z1064,(R u64 (R u40 Z2452 40) 64),Z4037,Z1064⟩,⟨(R Z1337 u94 94),(R u120 Z2898 120),Z4152,(R Z1337 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1404,Z2992,(R u65 Z32 65)⟩,⟨(R u15 Z529 15),Z1792,Z3574,(R u15 Z529 15)⟩,⟨(R u82 Z912 82),(R Z2220 u123 123),Z3923,(R u82 Z912 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2620 u55 55) u59 59),Z4069,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z218,Z1440,Z3111,Z218⟩,⟨Z612,Z1887,Z3722,Z612⟩,⟨Z964,Z2276,(R Z3952 u112 112),Z964⟩,⟨(R u120 Z1224 120),(R u120 Z2690 120),Z4094,(R u120 Z1224 120)⟩⟩,⟨⟨(R u39 Z310 39),Z1506,(R u64 (R u63 Z3265 63) 64),(R u39 Z310 39)⟩,⟨(R Z666 u79 79),Z2065,Z3799,(R Z666 u79 79)⟩,⟨Z1023,Z2361,Z4006,Z1023⟩,⟨Z1274,(R Z2779 u56 56),(R Z4133 u112 112),Z1274⟩⟩,⟨⟨(R u65 Z443 65),(R u98 (R u65 Z1695 65) 98),Z3462,(R u65 Z443 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z2157 98),Z3868,(R (R Z827 u79 79) u112 112)⟩,⟨Z1074,Z2525,Z4043,Z1074⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R u120 (R (R Z2910 u104 104) u119 119) 120) u128 128),Z4161,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1425,Z2998,(R u65 Z117 65)⟩,⟨Z546,(R u40 (R u34 Z1812 34) 40),Z3579,Z546⟩,⟨Z922,Z2233,Z3930,Z922⟩,⟨Z1190,Z2636,Z4073,Z1190⟩⟩,⟨⟨(R u65 Z237 65),Z1446,(R (R Z3118 u123 123) u128 128),(R u65 Z237 65)⟩,⟨Z617,(R u34 Z1911 34),Z3738,Z617⟩,⟨(R u18 Z981 18),(R u111 Z2303 111),Z3982,(R u18 Z981 18)⟩,⟨(R u120 Z1228 120),Z2697,Z4101,(R u120 Z1228 120)⟩⟩,⟨⟨Z329,(R (R Z1627 u16 16) u31 31),(R u64 (R u63 Z3271 63) 64),Z329⟩,⟨(R Z722 u94 94),Z2096,Z3808,(R Z722 u94 94)⟩,⟨Z1038,Z2375,Z4016,Z1038⟩,⟨Z1285,Z2787,(R Z4138 u112 112),Z1285⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1735 98),Z3467,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2170,Z3896,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2551 18) 34),Z4049,(R u82 Z1103 82)⟩,⟨Z1370,(R (R Z2935 u59 59) u61 61),Z1370,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1393 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R u65 Z25 65)⟩,⟨(R Z509 u66 66),(R u98 Z1742 98),Z3496,(R Z509 u66 66)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u111 Z2197 111),Z3908,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 (R u82 Z2583 82) 98),Z4058,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1430,Z3012,(R u65 Z130 65)⟩,⟨Z565,(R Z1850 u104 104),Z3632,Z565⟩,⟨Z951,Z2257,Z3939,Z951⟩,⟨Z1213,Z2647,Z4082,Z1213⟩⟩,⟨⟨Z282,Z1490,Z3177,Z282⟩,⟨Z650,(R u98 Z1949 98),Z3765,Z650⟩,⟨(R u82 Z999 82),(R u111 Z2317 111),Z3991,(R u82 Z999 82)⟩,⟨Z1247,Z2733,Z4122,Z1247⟩⟩,⟨⟨Z353,(R (R Z1657 u95 95) u128 128),Z3333,Z353⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z2115,Z3837,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1057,(R u127 (R u111 Z2420 111) 127),Z4032,Z1057⟩,⟨(R u82 Z1322 82),(R u120 Z2795 120),Z4149,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1399,(R (R Z2964 u123 123) u125 125),(R u65 Z29 65)⟩,⟨(R u15 Z519 15),(R u39 Z1764 39),Z3542,(R u15 Z519 15)⟩,⟨(R u82 Z906 82),(R u111 Z2207 111),Z3917,(R u82 Z906 82)⟩,⟨Z1156,Z2604,Z4065,Z1156⟩⟩,⟨⟨Z184,Z1437,Z3017,Z184⟩,⟨Z598,(R u39 Z1868 39),Z3686,Z598⟩,⟨Z961,Z2269,Z3946,Z961⟩,⟨(R u120 Z1218 120),(R u120 Z2680 120),Z4089,(R u120 Z1218 120)⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),(R (R (R Z3225 u94 94) u125 125) u128 128),Z300⟩,⟨Z654,(R u40 (R u39 Z2018 39) 40),Z3791,Z654⟩,⟨(R u82 Z1010 82),Z2333,(R Z3999 u112 112),(R u82 Z1010 82)⟩,⟨Z1265,(R (R Z2750 u119 119) u125 125),Z4128,Z1265⟩⟩,⟨⟨Z406,(R u98 (R u65 Z1689 65) 98),Z3366,Z406⟩,⟨Z817,(R u98 Z2148 98),Z3860,Z817⟩,⟨Z1069,Z2488,Z4039,Z1069⟩,⟨Z1341,(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128),Z4156,Z1341⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1421,Z2994,(R (R u65 Z34 65) u66 66)⟩,⟨(R u15 Z531 15),(R Z1794 u103 103),Z3575,(R u15 Z531 15)⟩,⟨(R u82 Z914 82),Z2223,Z3925,(R u82 Z914 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2623,(R Z4070 u112 112),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),Z1441,Z3112,(R u65 Z225 65)⟩,⟨Z614,(R Z1900 u103 103),Z3724,Z614⟩,⟨Z966,(R (R Z2299 u47 47) u61 61),Z3954,Z966⟩,⟨Z1225,(R u120 Z2691 120),Z4098,Z1225⟩⟩,⟨⟨(R u15 Z314 15),Z1510,(R u64 (R u63 Z3267 63) 64),(R u15 Z314 15)⟩,⟨Z701,Z2076,Z3803,Z701⟩,⟨Z1025,Z2363,Z4008,Z1025⟩,⟨Z1277,(R u120 Z2781 120),(R Z4134 u112 112),Z1277⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),Z3463,(R u65 Z446 65)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z2158 98),Z3875,(R (R Z828 u79 79) u112 112)⟩,⟨Z1076,Z2537,Z4044,Z1076⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R u120 (R Z2911 u104 104) 120) u128 128),Z4165,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1426,Z3003,(R u65 Z125 65)⟩,⟨Z548,(R u98 Z1827 98),Z3591,Z548⟩,⟨Z934,Z2242,(R Z3931 u112 112),Z934⟩,⟨(R Z1208 u56 56),(R (R Z2641 u119 119) u123 123),Z4074,(R Z1208 u56 56)⟩⟩,⟨⟨(R u65 Z238 65),Z1447,(R (R Z3119 u123 123) u128 128),(R u65 Z238 65)⟩,⟨Z618,(R u98 Z1936 98),Z3739,Z618⟩,⟨(R u18 Z983 18),(R u111 Z2304 111),Z3984,(R u18 Z983 18)⟩,⟨Z1229,(R (R Z2721 u55 55) u61 61),Z4102,Z1229⟩⟩,⟨⟨Z332,Z1649,(R u64 (R u63 Z3274 63) 64),Z332⟩,⟨(R Z723 u94 94),Z2102,Z3809,(R Z723 u94 94)⟩,⟨Z1039,(R Z2376 u112 112),Z4019,Z1039⟩,⟨Z1286,Z2788,(R Z4139 u112 112),Z1286⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1736 98),Z3488,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2191 u47 47) u59 59),Z3901,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1108 82),(R u34 (R u18 Z2557 18) 34),Z4050,(R u82 Z1108 82)⟩,⟨Z1381,(R (R Z2938 u59 59) u61 61),Z1381,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1394,(R (R Z2960 u123 123) u125 125),(R u65 Z26 65)⟩,⟨(R Z510 u66 66),(R u98 (R Z1745 u66 66) 98),Z3538,(R Z510 u66 66)⟩,⟨(R u82 Z901 82),Z2200,(R Z3909 u112 112),(R u82 Z901 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 (R u82 Z2586 82) 98),Z4060,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z139,Z1432,Z3013,Z139⟩,⟨(R Z590 u16 16),Z1852,Z3633,(R Z590 u16 16)⟩,⟨Z952,Z2258,Z3942,Z952⟩,⟨(R u120 Z1215 120),(R Z2673 u56 56),Z4084,(R u120 Z1215 120)⟩⟩,⟨⟨Z287,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u64 Z3188 64),Z287⟩,⟨Z651,(R u98 Z1950 98),Z3786,Z651⟩,⟨(R u82 Z1000 82),(R Z2327 u125 125),Z3992,(R u82 Z1000 82)⟩,⟨Z1248,Z2736,Z4123,Z1248⟩⟩,⟨⟨(R Z402 u104 104),Z1659,Z3335,(R Z402 u104 104)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z2119 34),Z3840,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1058,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z4033,Z1058⟩,⟨(R u82 Z1323 82),Z2799,Z4150,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1400,Z2965,(R u65 Z30 65)⟩,⟨Z522,Z1780,Z3543,Z522⟩,⟨(R u82 Z907 82),(R u111 Z2209 111),Z3918,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),Z4066,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z185,Z1438,Z3071,Z185⟩,⟨Z604,Z1872,Z3719,Z604⟩,⟨Z962,(R Z2271 u112 112),Z3948,Z962⟩,⟨Z1222,Z2681,Z4090,Z1222⟩⟩,⟨⟨(R u15 Z308 15),Z1501,(R (R (R Z3226 u94 94) u125 125) u128 128),(R u15 Z308 15)⟩,⟨Z664,(R u40 (R u39 Z2020 39) 40),Z3792,Z664⟩,⟨(R u82 Z1011 82),Z2339,(R Z4000 u112 112),(R u82 Z1011 82)⟩,⟨Z1268,(R (R Z2752 u119 119) u125 125),Z4131,Z1268⟩⟩,⟨⟨(R u65 Z437 65),(R u98 (R u65 Z1692 65) 98),Z3434,(R u65 Z437 65)⟩,⟨Z820,(R u98 Z2151 98),Z3861,Z820⟩,⟨Z1070,Z2499,Z4040,Z1070⟩,⟨(R Z1362 u31 31),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4157,(R Z1362 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1423,Z2995,(R u1 Z104 1)⟩,⟨Z541,(R Z1795 u103 103),Z3577,Z541⟩,⟨(R u82 (R Z916 u66 66) 82),Z2229,Z3927,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1182,Z2624,Z4071,Z1182⟩⟩,⟨⟨(R u65 Z231 65),Z1442,Z3113,(R u65 Z231 65)⟩,⟨Z615,(R Z1901 u103 103),Z3726,Z615⟩,⟨Z967,(R (R Z2300 u47 47) u61 61),Z3959,Z967⟩,⟨(R u120 Z1226 120),(R u120 Z2692 120),Z4099,(R u120 Z1226 120)⟩⟩,⟨⟨(R u15 Z317 15),Z1606,(R u64 (R u63 Z3268 63) 64),(R u15 Z317 15)⟩,⟨Z719,Z2077,Z3805,Z719⟩,⟨Z1027,Z2365,Z4012,Z1027⟩,⟨Z1280,(R u120 Z2782 120),(R Z4135 u112 112),Z1280⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1731 98),Z3464,(R u65 Z447 65)⟩,⟨(R Z829 u112 112),(R u98 Z2160 98),Z3881,(R Z829 u112 112)⟩,⟨(R u18 Z1077 18),Z2538,Z4045,(R u18 Z1077 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2912,Z4166,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1427,Z3004,(R u65 Z126 65)⟩,⟨Z554,(R u98 Z1828 98),Z3594,Z554⟩,⟨Z935,Z2249,Z3934,Z935⟩,⟨Z1210,(R (R Z2642 u119 119) u123 123),Z4076,Z1210⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1470 u31 31) u61 61),(R (R Z3120 u123 123) u128 128),(R u65 Z239 65)⟩,⟨(R u15 Z621 15),(R u98 Z1937 98),Z3741,(R u15 Z621 15)⟩,⟨(R u18 Z985 18),(R u111 Z2306 111),Z3986,(R u18 Z985 18)⟩,⟨Z1235,(R (R Z2722 u55 55) u61 61),(R Z4115 u112 112),Z1235⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1654 u94 94) u95 95) u128 128),Z3317,(R (R Z348 u79 79) u103 103)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z2106,Z3817,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1051,(R Z2377 u112 112),Z4021,Z1051⟩,⟨Z1288,Z2789,(R Z4140 u112 112),Z1288⟩⟩,⟨⟨Z486,(R u98 Z1737 98),Z3489,Z486⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2193 u47 47) u59 59),Z3902,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1109 82),(R u34 (R u18 Z2560 18) 34),Z4052,(R u82 Z1109 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2946,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
