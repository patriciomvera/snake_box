import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3959808043) (lf 123709085573325) (lf 3473729)) (node (lf 81605370723237347941498886) (lf 102816619602099) (lf 53332555817037) (lf 3375481)) (node (lf 101715631349911) (lf 1116994424628740264) (lf 1908841) (lf 11678277678)) (node (lf 123705863938201) (lf 15503777927) (lf 1990875) (lf 136354072559706))) (node (node (lf 10134560903) (lf 12685025453) (lf 14295916691) (lf 3490127)) (node (lf 7674566190327676371080) (lf 12416622771) (lf 123709890863261) (lf 3473791)) (node (lf 6107127819) (lf 4094124085) (lf 24294211626) (lf 16241680498)) (node (lf 1417379) (lf 5302231115) (lf 3293443) (lf 1417379))) (node (node (lf 1138699) (lf 96218744414351) (lf 14832803989) (lf 3490145)) (node (lf 14161207443) (lf 1396146674501828630) (lf 15101296848) (lf 126453501706256)) (node (lf 121506572181645) (lf 4094107681) (lf 1666395090623021106) (lf 113261912113206)) (node (lf 100617059377319) (lf 14832738507) (lf 3522847) (lf 100617059377319))) (node (node (lf 7453250302387237781643) (lf 401425) (lf 12691792317210304249880) (lf 3457387)) (node (lf 3691175955) (lf 8120639543) (lf 1941733) (lf 133051108442136)) (node (lf 1318945) (lf 1745101) (lf 136905641074869) (lf 14630469699)) (node (lf 7046832169) (lf 936862535504150670) (lf 3277107) (lf 7046832169)))) (node (node (node (lf 1204363) (lf 102816082665643) (lf 123709085573265) (lf 3178821)) (node (lf 113809185431687) (lf 102816619585683) (lf 6241869901) (lf 3187075)) (node (lf 720660063086346376) (lf 33539064422427) (lf 66527500755017) (lf 12483584058)) (node (lf 123156108083344) (lf 5973286983) (lf 25502318684) (lf 133055940280416))) (node (node (lf 13355835527) (lf 15906349229) (lf 1089990970819895442) (lf 3211609)) (node (lf 7674638256168252833928) (lf 12685090997) (lf 794719) (lf 85771570872336)) (node (lf 120407060603027) (lf 4094124085) (lf 15906668716) (lf 102266258800686)) (node (lf 1876137) (lf 6107521035) (lf 3482023) (lf 1876137))) (node (node (lf 5033385995) (lf 96768768688270) (lf 1720518) (lf 3309923)) (node (lf 86321931657363) (lf 101717107957911) (lf 123709823778976) (lf 10200834072)) (node (lf 8117414157133615939732) (lf 175925887434784) (lf 1099011914909499570) (lf 15369420854)) (node (lf 127005875364007) (lf 14832738445) (lf 3260709) (lf 127005875364007))) (node (node (lf 112710479126669) (lf 97318323159184) (lf 51133398212635) (lf 3408241)) (node (lf 10268893331) (lf 8120639541) (lf 1612345848116297798) (lf 100066027552796)) (node (lf 6509830173) (lf 56630151028807) (lf 66528305946681) (lf 119860592590926)) (node (lf 11342766217) (lf 1712209) (lf 3424567) (lf 11342766217)))) (node (node (node (lf 1105927) (lf 837764100167843978) (lf 1008921229187940496) (lf 3342661)) (node (lf 783705509597364358) (lf 8929061900174174208146) (lf 6510321693) (lf 3416479)) (node (lf 828750302635262088) (lf 1414162721943142426) (lf 108807751456828358694338600) (lf 14631067738)) (node (lf 417827) (lf 7047159881) (lf 3129438) (lf 16241279077))) (node (node (lf 84122371432583) (lf 26941189349391) (lf 7852433491) (lf 3473755)) (node (lf 5570224147) (lf 16443220149) (lf 1843297) (lf 100065222246416)) (node (lf 120409073868947) (lf 4094009373) (lf 24696717360) (lf 123156980039726)) (node (lf 1026919682631073954) (lf 120410282221707) (lf 3244303) (lf 1026919682631073954))) (node (node (lf 11476770955) (lf 3288719405) (lf 14094483606) (lf 3424615)) (node (lf 117108525703317) (lf 101167352135846) (lf 126459139874978) (lf 102264782405656)) (node (lf 2214813719) (lf 614467) (lf 7852679253) (lf 113262180548666)) (node (lf 8486285992611741450374) (lf 43435743043599) (lf 3309863) (lf 8486285992611741450374))) (node (node (lf 1140973575) (lf 63225878454323) (lf 12765570287405265141786) (lf 3506545)) (node (lf 12282159251) (lf 94300641405253634983526424) (lf 128108608643271) (lf 119857237147676)) (node (lf 270353) (lf 13893181639) (lf 1693419988130136120) (lf 126457662455886)) (node (lf 15637815465) (lf 5436465225) (lf 3359035) (lf 15637815465)))) (node (node (node (lf 2617434119) (lf 4094009387) (lf 12470404363979179180050) (lf 3162443)) (node (lf 97316510998665) (lf 7852171315) (lf 123709890977949) (lf 3359103)) (node (lf 50031738724379) (lf 12550824107) (lf 1049465172316979368) (lf 1876131)) (node (lf 1466531) (lf 15638077641) (lf 3219847) (lf 133056342933606))) (node (node (lf 110511187435657) (lf 1360113478899417102) (lf 14832804051) (lf 3318163)) (node (lf 10134659219) (lf 31339772796967) (lf 12986944728738600517664) (lf 119856431841296)) (node (lf 981886983818403986) (lf 103916399599773) (lf 64329148424243) (lf 133052584837166)) (node (lf 30239724199943) (lf 5436448843) (lf 3408159) (lf 30239724199943))) (node (node (lf 13624270987) (lf 3288719377) (lf 66526963769417) (lf 3342697)) (node (lf 1237015) (lf 1515577) (lf 860261) (lf 123155503644696)) (node (lf 1288081172622163990) (lf 11953940565911115726914) (lf 112434528969722038816768052) (lf 15369453626)) (node (lf 3288670247) (lf 12322848423038629232654) (lf 3359023) (lf 3288670247))) (node (node (lf 5301723147) (lf 63225878437907) (lf 14698569883) (lf 3424627)) (node (lf 48932092846103) (lf 136901614297241) (lf 127558852821158) (lf 126454307012636)) (node (lf 2214830097) (lf 13490512007) (lf 136905574121656) (lf 14630559834)) (node (lf 32438747504683) (lf 5436448785) (lf 3522875) (lf 32438747504683))))) (node (node (node (node (lf 1138823) (lf 3154468875) (lf 114912858316945) (lf 3506497)) (node (lf 96216999387275) (lf 100617462112403) (lf 6510321755) (lf 3408249)) (node (lf 101715094462601) (lf 1116994424494424216) (lf 8121032807) (lf 12214255651)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 1990843) (lf 15033213024))) (node (node (lf 13355786375) (lf 11879686285) (lf 16309248211) (lf 3162451)) (node (lf 7674638247921714299016) (lf 12685058227) (lf 995415378645057692) (lf 3506559)) (node (lf 6107389979) (lf 4094124077) (lf 24294015018) (lf 16643981347)) (node (lf 1482915) (lf 6107537483) (lf 3326211) (lf 1482915))) (node (node (lf 1812062219) (lf 792729753094504590) (lf 16443416725) (lf 3514795)) (node (lf 14161240211) (lf 1396146674501730326) (lf 123709823778976) (lf 133050571571216)) (node (lf 121508719730837) (lf 4094042145) (lf 16443662547) (lf 119858981978166)) (node (lf 127005338443943) (lf 14832771277) (lf 3178789) (lf 127005338443943))) (node (node (lf 86321394720907) (lf 97318524526737) (lf 12691900403601361141784) (lf 3539307)) (node (lf 3691175943) (lf 66524279136297) (lf 2007269) (lf 136349643374616)) (node (lf 2214830105) (lf 1876181) (lf 1103514964915290292) (lf 1876035)) (node (lf 7046897705) (lf 114363102478478) (lf 3309875) (lf 7046897705)))) (node (node (node (lf 1335435) (lf 96218878664843) (lf 123709085556881) (lf 3195205)) (node (lf 113811198713999) (lf 133603213631667) (lf 6241869853) (lf 3219847)) (node (lf 828750302635278484) (lf 1414163272303001642) (lf 66527500754985) (lf 13825064995)) (node (lf 1335331) (lf 7047028807) (lf 25502318652) (lf 136354475212896))) (node (node (lf 11208417415) (lf 15906218125) (lf 1744981) (lf 3342681)) (node (lf 1204243) (lf 12416622741) (lf 6376087631) (lf 9663963152)) (node (lf 102814874558603) (lf 4094124061) (lf 7047094321) (lf 11677491246)) (node (lf 1482925) (lf 99739700883462732043010058) (lf 3514795) (lf 1482925))) (node (node (lf 5033517067) (lf 96768768655502) (lf 14094483606) (lf 3342691)) (node (lf 117108257235091) (lf 101717107859607) (lf 1859683) (lf 10939990040)) (node (lf 8117414157133615939724) (lf 175925887369248) (lf 2007157) (lf 126456051843126)) (node (lf 127005338427527) (lf 8707854109071898132620) (lf 3309861) (lf 127005338427527))) (node (node (lf 918828891648401546) (lf 1466419) (lf 12765570287955625001034) (lf 3441009)) (node (lf 100615582834823) (lf 3825541145) (lf 1612345848116297766) (lf 102265050841116)) (node (lf 2214797329) (lf 56630151012359) (lf 66527500640313) (lf 123159127523406)) (node (lf 15637749927) (lf 53331750412365) (lf 3473719) (lf 15637749927)))) (node (node (node (lf 1543626759) (lf 837765199679471754) (lf 1728595) (lf 3162439)) (node (lf 927820697673220230) (lf 1482805) (lf 105180088500219139439820828) (lf 3441021)) (node (lf 1269787) (lf 12685107379) (lf 136904835915977) (lf 15033172003)) (node (lf 811043) (lf 14027399367) (lf 3162371) (lf 16242221170))) (node (node (lf 110510650499207) (lf 26941189316623) (lf 6241853525) (lf 3490139)) (node (lf 3422773267) (lf 16443154581) (lf 53332555800657) (lf 102264245534736)) (node (lf 120409073868939) (lf 499757) (lf 202317119488048) (lf 11677769774)) (node (lf 1368103) (lf 120410416439435) (lf 3211543) (lf 1368103))) (node (node (lf 13624254603) (lf 3288719401) (lf 66526963769429) (lf 3457383)) (node (lf 810733705035423890) (lf 101167352135830) (lf 133056209641634) (lf 10201096216)) (node (lf 2214813711) (lf 680003) (lf 7852679221) (lf 119859250413626)) (node (lf 8486322021408760414342) (lf 12322848423588720623686) (lf 3162411) (lf 8486322021408760414342))) (node (node (lf 3154255887) (lf 32439284424723) (lf 121510733439179) (lf 3539313)) (node (lf 12282159239) (lf 136901614297269) (lf 128108608413863) (lf 123155772080156)) (node (lf 6509830161) (lf 127007486189767) (lf 1693419987324829752) (lf 133054732320846)) (node (lf 12416524425) (lf 6510223439) (lf 3391803) (lf 12416524425)))) (node (node (node (lf 4764917767) (lf 4094042157) (lf 12470512450370236071954) (lf 3359055)) (node (lf 114910844559497) (lf 4094107701) (lf 121510733455517) (lf 3383707)) (node (lf 3959644179) (lf 12550758555) (lf 1117020815994978472) (lf 15435874339)) (node (lf 1859747) (lf 14027399305) (lf 3227907) (lf 136354877866086))) (node (node (lf 756688309946753158) (lf 1360113478899384334) (lf 16443416787) (lf 3375457)) (node (lf 10403094675) (lf 31339772796951) (lf 12986944728738600452128) (lf 123154966773776)) (node (lf 981886983818403978) (lf 103916332548268) (lf 1666395641519816786) (lf 136351119769646)) (node (lf 56628540203047) (lf 6241755211) (lf 3440927) (lf 56628540203047))) (node (node (lf 11476885643) (lf 401453) (lf 53332287234073) (lf 3359083)) (node (lf 1677910035) (lf 3825655861) (lf 958565) (lf 10201374744)) (node (lf 1288081172622163982) (lf 1679561) (lf 136905641320661) (lf 126456320278586)) (node (lf 3825541159) (lf 114912858300615) (lf 3457327) (lf 3825541159))) (node (node (lf 3154239495) (lf 92484965266054652776169490) (lf 990912328639266970) (lf 3309941)) (node (lf 88520954929301) (lf 136901614280857) (lf 1044962122311188646) (lf 133051376877596)) (node (lf 6509830173) (lf 15503843527) (lf 16712106168) (lf 15369715802)) (node (lf 3154485291) (lf 6510223433) (lf 3350935) (lf 3154485291))))) (node (node (node (node (lf 1204359) (lf 3959775243) (lf 123709085573321) (lf 3522881)) (node (lf 113809185431691) (lf 133602945179827) (lf 53332555816989) (lf 3424633)) (node (lf 101715094446217) (lf 1531963) (lf 7047274569) (lf 12215148598)) (node (lf 123705863905425) (lf 1646665) (lf 1794235) (lf 15369764960))) (node (node (lf 10134610055) (lf 15906250925) (lf 14698569875) (lf 3277139)) (node (lf 7674638256168252850316) (lf 12148170901) (lf 6510338139) (lf 3539327)) (node (lf 85232590957988797898440714) (lf 4094124061) (lf 199018181902378) (lf 16644333688)) (node (lf 1417385) (lf 6107553867) (lf 3350935) (lf 1417385))) (node (node (lf 2885804043) (lf 96768768688294) (lf 1098999269653364884) (lf 3539297)) (node (lf 14161436819) (lf 1396146124410372118) (lf 15101296800) (lf 136349106503696)) (node (lf 6936696433977169445004) (lf 3825606689) (lf 16309313747) (lf 123157516910646)) (node (lf 127005875314855) (lf 15906513101) (lf 3195173) (lf 127005875314855))) (node (node (lf 95118293049483) (lf 97318524493969) (lf 1794139) (lf 3285391)) (node (lf 10256632912558071889926) (lf 66524279136281) (lf 1892455) (lf 10469269532)) (node (lf 2214830097) (lf 125358554317000) (lf 2039929) (lf 16241279043)) (node (lf 11879653543) (lf 114363102445710) (lf 3359031) (lf 11879653543)))) (node (node (node (lf 1335443) (lf 102815948431499) (lf 123709085524113) (lf 3260741)) (node (lf 113811198697611) (lf 6863008549520194945170) (lf 6510321749) (lf 3375485)) (node (lf 828746454143238280) (lf 1414163272303001626) (lf 8121032777) (lf 13825761358)) (node (lf 319523) (lf 5973352521) (lf 208914994659388) (lf 15435874405))) (node (node (lf 13355901063) (lf 1433647) (lf 5973385299) (lf 3359067)) (node (lf 1812127763) (lf 16443187381) (lf 778331) (lf 10939924496)) (node (lf 120407060603019) (lf 4094074909) (lf 24696914000) (lf 113261375242286)) (node (lf 1876141) (lf 120410416455883) (lf 3547567) (lf 1876141))) (node (node (lf 9597722763) (lf 96218677297294) (lf 1720470) (lf 3359079)) (node (lf 99516339626131) (lf 100617327796375) (lf 7718363235) (lf 95667712540696)) (node (lf 8117414155484147122316) (lf 175925618933792) (lf 8121131123) (lf 133053121708086)) (node (lf 127005875298439) (lf 1695823) (lf 3326245) (lf 127005875298439))) (node (node (lf 1171471) (lf 32439284441139) (lf 12765570287955625000986) (lf 3457393)) (node (lf 10268893319) (lf 8120639529) (lf 1612345848116068390) (lf 10469531676)) (node (lf 270361) (lf 12027628456416746422278) (lf 1693419988130267224) (lf 13825253454)) (node (lf 12416589993) (lf 5436465229) (lf 3522871) (lf 12416589993)))) (node (node (node (lf 2617368583) (lf 1417261) (lf 63228026200147) (lf 3211591)) (node (lf 1187857) (lf 3825639475) (lf 123709890978005) (lf 3473789)) (node (lf 3959660571) (lf 12685107371) (lf 136904835915945) (lf 15033720928)) (node (lf 1368227) (lf 15638012103) (lf 3187075) (lf 16643981413))) (node (node (lf 110511187370119) (lf 25841409253391) (lf 7852466261) (lf 3539291)) (node (lf 5570256915) (lf 9002857885867424759956) (lf 53332555800609) (lf 9664225296)) (node (lf 837755303000948874) (lf 499741) (lf 1990771) (lf 15369355310)) (node (lf 30239724216359) (lf 113263389532298) (lf 3244315) (lf 30239724216359))) (node (node (lf 10403045515) (lf 3288719377) (lf 53332287332377) (lf 3211625)) (node (lf 954862087250813074) (lf 101167352037526) (lf 1876069) (lf 113259898847256)) (node (lf 1812127759) (lf 811075) (lf 8121131093) (lf 123157785346106)) (node (lf 8486322024707295297670) (lf 12322848423588720623630) (lf 3309867) (lf 8486322024707295297670))) (node (node (lf 5301739535) (lf 63225878470707) (lf 14832853203) (lf 3359091)) (node (lf 819738705199775878) (lf 101717107875993) (lf 127008828350631) (lf 10469810204)) (node (lf 794657) (lf 113812943986823) (lf 136905641238713) (lf 136353267253326)) (node (lf 15637881001) (lf 5436465169) (lf 3473723) (lf 15637881001)))) (node (node (node (lf 4765048839) (lf 11879686315) (lf 14698586323) (lf 3408207)) (node (lf 114910844690577) (lf 7852204085) (lf 121510733389981) (lf 3408255)) (node (lf 6107127827) (lf 846779546229620890) (lf 6644391979) (lf 15436374118)) (node (lf 10773348927599370633250) (lf 1044949476249747592) (lf 3260675) (lf 136355683172466))) (node (node (lf 900812294115631238) (lf 1360112928808026126) (lf 14295916693) (lf 3408225)) (node (lf 10403111059) (lf 31339772698647) (lf 12986944728738332016672) (lf 9664503824)) (node (lf 981886983751221386) (lf 103915929829532) (lf 1666395641519816754) (lf 102266795671606)) (node (lf 56628540137479) (lf 6241787981) (lf 3473695) (lf 56628540137479))) (node (node (lf 13624369291) (lf 3288670225) (lf 66526963769369) (lf 3391851)) (node (lf 1677910023) (lf 3825655849) (lf 1876195) (lf 15369175064)) (node (lf 1288081172622131214) (lf 1745097) (lf 136905641320629) (lf 133053390143546)) (node (lf 7046766631) (lf 114912858267791) (lf 3522863) (lf 7046766631))) (node (node (lf 5301723143) (lf 92487031301390908245950482) (lf 1810525) (lf 3342709)) (node (lf 84122774184073) (lf 136901614182553) (lf 127558852591782) (lf 136349911810076)) (node (lf 6509830169) (lf 13893165191) (lf 136905574121656) (lf 126458467762266)) (node (lf 3959791659) (lf 5436416017) (lf 3375425) (lf 3959791659))))) (node (node (node (node (lf 1335431) (lf 90067113590792198824411146) (lf 114912858284177) (lf 3547567)) (node (lf 96216999387271) (lf 102816485367955) (lf 6241869909) (lf 3449251)) (node (lf 101715631349897) (lf 33539064487963) (lf 7047274537) (lf 12482723875)) (node (lf 88521156264080) (lf 5436416071) (lf 16242131130) (lf 126458870415456))) (node (node (lf 11208351879) (lf 12684992653) (lf 16309182611) (lf 3342675)) (node (lf 7674638256168252850312) (lf 16443154611) (lf 6510338127) (lf 83572547584016)) (node (lf 102814874558611) (lf 499771) (lf 15906668748) (lf 100067235512366)) (node (lf 1482921) (lf 5302214667) (lf 3449251) (lf 1482921))) (node (node (lf 2885902347) (lf 792729753094504590) (lf 14161600663) (lf 3162467)) (node (lf 7748434236364146507923) (lf 101717107957927) (lf 15101198496) (lf 85772107743256)) (node (lf 8117288054694580748428) (lf 175925887434800) (lf 16309182643) (lf 12214640694)) (node (lf 100617059360903) (lf 14027432077) (lf 3227941) (lf 100617059360903))) (node (node (lf 95118293082253) (lf 97318457409704) (lf 51133398278219) (lf 3375473)) (node (lf 100615582834835) (lf 3825639449) (lf 57731273482311) (lf 95667980976156)) (node (lf 270365) (lf 1630279) (lf 66528306077785) (lf 16643981379)) (node (lf 12416524455) (lf 113813011087502) (lf 3408183) (lf 12416524455)))) (node (node (node (lf 89070240874630) (lf 102816082649227) (lf 941365585509941392) (lf 3293509)) (node (lf 113811198697607) (lf 8929043885775664726162) (lf 6510321741) (lf 3391869)) (node (lf 828750302635278472) (lf 1414163272302936090) (lf 8121032745) (lf 14630469667)) (node (lf 352291) (lf 7047094345) (lf 25502122044) (lf 15436914790))) (node (node (lf 13356032135) (lf 26941189349415) (lf 6241820755) (lf 3391835)) (node (lf 3422740499) (lf 12685058197) (lf 778319) (lf 95667175669776)) (node (lf 120409073885339) (lf 499765) (lf 24696913968) (lf 119858445107246)) (node (lf 1876149) (lf 113813212455051) (lf 3383707) (lf 1876149))) (node (node (lf 10403029131) (lf 1450033) (lf 1622166) (lf 3408231)) (node (lf 99516339658901) (lf 828762948696850582) (lf 106994141352965631956762658) (lf 100065759117336)) (node (lf 8117414157133615890572) (lf 581699) (lf 66528306159701) (lf 136351656640566)) (node (lf 6715398561535624495238) (lf 44535523139599) (lf 3162407) (lf 6715398561535624495238))) (node (node (lf 1140973579) (lf 63225610018867) (lf 12765570287955624935450) (lf 3482023)) (node (lf 12282175639) (lf 8120639513) (lf 1612345298024710182) (lf 113260167282716)) (node (lf 6509830169) (lf 12027736542807803314182) (lf 1693419988130267192) (lf 15369617486)) (node (lf 11879653513) (lf 53331750412361) (lf 3211577) (lf 11879653513)))) (node (node (node (lf 4764852231) (lf 3288703019) (lf 63228026183699) (lf 3342663)) (node (lf 88520417992841) (lf 4094074931) (lf 123709890977997) (lf 3539325)) (node (lf 6107144219) (lf 102816351084699) (lf 136904835670185) (lf 1876003)) (node (lf 1400995) (lf 13490512009) (lf 3195139) (lf 16644874360))) (node (node (lf 92919001391241) (lf 1360113478899417126) (lf 7852499029) (lf 3342685)) (node (lf 5570453523) (lf 1499191) (lf 53332287299617) (lf 113259361976336)) (node (lf 981870491076804746) (lf 103916399665309) (lf 64329148555315) (lf 126455514972206)) (node (lf 56628540153895) (lf 119860459298954) (lf 3359007) (lf 56628540153895))) (node (node (lf 11476787339) (lf 401455) (lf 66526426865689) (lf 3309929)) (node (lf 954862087519248530) (lf 100617260679318) (lf 827491) (lf 119856968712216)) (node (lf 1288047087359016974) (lf 630857) (lf 8121131061) (lf 12483076154)) (node (lf 1384489) (lf 12322848423588720590862) (lf 3326251) (lf 1384489))) (node (node (lf 3154239499) (lf 63225610002451) (lf 14698569931) (lf 3391859)) (node (lf 1253401) (lf 136901614297257) (lf 127558852821190) (lf 15369207836)) (node (lf 2214830105) (lf 15503794375) (lf 16712106216) (lf 123159932829786)) (node (lf 1400875) (lf 6510223437) (lf 3506491) (lf 1400875)))) (node (node (node (lf 9597689991) (lf 12684992683) (lf 16309199059) (lf 3457359)) (node (lf 6493974569610265067656) (lf 7852236853) (lf 123709890928797) (lf 3441023)) (node (lf 3959644171) (lf 1548349) (lf 24294211658) (lf 16241279011)) (node (lf 1384611) (lf 1663051) (lf 3285391) (lf 1384611))) (node (node (lf 900812294652502150) (lf 97318524510375) (lf 16443482325) (lf 3473761)) (node (lf 12013723795) (lf 1396146674501828646) (lf 123709890896033) (lf 15369109520)) (node (lf 1286173) (lf 4094107697) (lf 1666395641519685682) (lf 12214362166)) (node (lf 88859811084653856798556166) (lf 14027432139) (lf 3490079) (lf 88859811084653856798556166))) (node (node (lf 13624500363) (lf 401449) (lf 66526426767385) (lf 3441003)) (node (lf 3691192343) (lf 3825655833) (lf 1908965) (lf 126454038577176)) (node (lf 1288081172219478030) (lf 1876169) (lf 134706483601589) (lf 136351925076026)) (node (lf 3825606697) (lf 114363102478534) (lf 3162419) (lf 3825606697))) (node (node (lf 5301985295) (lf 92487031319405306755432466) (lf 53332555817045) (lf 3252619)) (node (lf 101715094462613) (lf 833265998702641304) (lf 127008761233574) (lf 11677319203)) (node (lf 88521223381137) (lf 127007486173319) (lf 16712007864) (lf 133055537627226)) (node (lf 32438747488267) (lf 6510223377) (lf 3408193) (lf 32438747488267))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cc23cfc4230891 0x1aba3d0c6bb04b2 0x13a23d1c26104ae 0x13aa3d2c34f06aa) (w 0xf8a3d3c18d0326 0x14ca3d4c3e70726 0x1cc11c47ab8f46 0x1ebe34d864c8f5b)) (q (w 0x17f42dbc69b0b6d 0x1e1c281878a8f63 0x1ed622e86de8f67 0x1a6c2fe47b78a06) (w 0x1eee3d8834a8f73 0x5d43dec12302b1 0x1efe3c0875f094a 0x1f06045840307c5))) (q (q (w 0x1e1a302c5ad0c09 0x180a3dac79b0f6a 0x1f0e2df834d0b56 0x1d52342c6870d09) (w 0x1a6c2ec47c58246 0x1f2625484bc8f8f 0x140c2b647cb82ea 0x1df4091875a8f9b)) (q (w 0x1f462db863a8f9f 0x1f4e2d786990b21 0x18ec3eac69b0d31 0x12f43ecc5910faf) (w 0x17c634d85f08fb7 0x172a3eec3ff0d81 0xd640ce860f0c72 0x1f862d486528fbf)))) (q (q (q (w 0x79c16947e389de 0x1f563ea86808fcb 0x1ee42ec47e78b22 0x1fa616c82d28bb3) (w 0xf923f5c1eb0a35 0x1a6c33347ed804a 0x100c20383648fdf 0x17062d685c08fe3)) (q (w 0x199a3f9c1bb046d 0x95c1a647f58f8e 0x1a8e35185908fef 0x1fee2df87f98b56) (w 0x1ff62ed866f0b79 0x1ffe1a483250de1 0x113a400c0d905a5 0x48c0ad480381da))) (q (q (w 0x1eae28187aa900b 0x201e25484ad0eed 0x1aea404c2010471 0x14ca405c17502e2) (w 0xd3425e880d8ad6 0x203e2fe863b0cce 0x9f42e186890bbd 0xb8415f427d833a)) (q (w 0x204619383468bbf 0x204e2ab83290b15 0x193240ac393089d 0x13b4296864d8fde) (w 0x37c0ae48178a06 0xa84146481982de 0x206e2f885fc851b 0x57240ec1c909f1))))) (q (q (q (q (w 0x18f240fc34b0f62 0x118a410c68f0d22 0x1a32231c5990c52 0x190c32045998b5e) (w 0x208e25d86030c53 0x1a84412c66f0c3d 0x18863218620904f 0x12ea414c5a70bd1)) (q (w 0x1a442ff482b8fa2 0x4b4007482d8d1e 0x1a6c316482f8252 0x20ce2d585f69063) (w 0x16e42f9c6910be5 0x20ce4198632906b 0x20be384882f0ea5 0x4ac388c711001d))) (q (q (w 0x4be417812f024e 0x3a417c8310d19 0x1c2400748378e2a 0x20e620283648e13) (w 0x20e241dc37b07bd 0x1a7c2c84839892e 0x176a2d3c5a70d3f 0xb64161483d8b52)) (q (w 0x4ec0048138907f 0x4ee20083648273 0x179238cc719001d 0x179616185fd0d36) (w 0x3a2ddc8290b75 0x19bc35047058e0a 0x176e11d85910bb6 0xb5a2eec5ad0bb9)))) (q (q (q (w 0x1a4434748418392 0x16ae2d585be9087 0x16fe3a282e10f15 0x6742f7868b0b89) (w 0x9fc2cf85e08b8b 0x18241ac459f8b92 0x6742d285cc8b93 0x1736212844c8b4b)) (q (w 0x17be0ca819905ad 0x18ba422c69b0c35 0x20942de48478d22 0x15ea425c3d71093) (w 0x118c305484d85b2 0x50c06b446386b2 0x5720a1c2af0882 0x242157c72d1096))) (q (q (w 0x212e1f283df00b2 0xf0424b813900c1 0x2146257872c909f 0x1a62429c1c90499) (w 0x1ee62c8834b0f72 0xcd43734855866a 0x2166256878090af 0x1dd242dc50309d9)) (q (w 0x1f0c0ae485d895e 0x1e542e282f090bf 0x1716380800e85e3 0x3a2f7c5ef001d) (w 0x12a43c347018e1a 0x12a426687888e1b 0x218e254878490c3 0x1dda38ac4a90e29)))))) (q (q (q (q (q (w 0x922432c6f3022e 0x21a60468867841e 0x1ff611d87fd02b9 0x742435c4210899) (w 0x45437c41d1832a 0x1fec0ae486d8eb6 0x137c271857890df 0x39c14482d290e3)) (q (w 0x21d62d4866c90e7 0x21de379848b0eed 0x10461ae83610821 0xc3a32dc69b0cb5) (w 0x14ba43cc32b0402 0x1a1c33c487b8fea 0x14402b809e8cf3 0x21fe34d867490fb))) (q (q (w 0x22062c6882d0691 0x179a441c87f0ccd 0x19d22f3c6770d22 0x7d41ce45998b32) (w 0x162442186828ceb 0x17f41a446838ade 0x221e40d830c910b 0x1a242c948898692)) (q (w 0x67400085c31117 0x223e0fd8203111b 0xb02448c6910ced 0x193a2f3c53d0bce) (w 0xb3a33bc6770d22 0x2167c1b304d6 0x19a22c9c5950b26 0xb41f245959086)))) (q (q (q (w 0x22562a6853e9127 0x1b8a44bc21d0421 0xc3a44cc2df05c2 0x80439d489b9036) (w 0xb84393489d8ebe 0x22860dd823c913f 0x13ba2d6c5ad0bf1 0x17c434645f98376)) (q (w 0x22962d485ea9147 0x180230dc7ef0c35 0x12bc3b545a98b52 0x7dc12647ef8952) (w 0x16a62d4866c914f 0x12a436c48a9869a 0x22b625487449157 0x1cc43d0887b0471))) (q (q (w 0x1c5638a800e90f7 0x67431186890b85 0x22c62548730915f 0x17d4330c66f0cc1) (w 0x87c11082488beb 0x7960f28248843f 0xc32329c8a50ca5 0x1a4432e48a584ea)) (q (w 0xc3c2fa85208cbb 0x22ce2d6830a8beb 0x188a3fac7f50471 0x22d630486238d12) (w 0xeac30486890c31 0x125441c43ab86b2 0x20e626284c70c33 0x113a45bc371089d))))) (q (q (q (q (w 0xd9421c84c107b6 0x194245cc8b7089a 0x1f940e846518d0e 0x1f961bd83e68d0f) (w 0x113a45dc49706c9 0x22fe01588bd805e 0xb5a460c1ab04d1 0x10e41b248c384d6)) (q (w 0x15fc1568562918b 0x125445d48c78aee 0x14042a585769177 0x232e280857e9193) (w 0x15dc2bd81f50a31 0x233e0f8857e919b 0x4ea468c6610a45 0x79c0e8413b880a))) (q (q (w 0x1a1e34382d691a7 0x163a365c6cb001d 0x18222d7c5af0d1a 0x18261ac80011116) (w 0x9ce13682731119 0x222e22684390989 0x231a0cfc19f001d 0x17d246ac57709c6)) (q (w 0xf0c26245f58402 0xb6416848d7898e 0x236e245858e91b3 0x12f2268c4dd09a1) (w 0x1741f348dd87fe 0x19c6321867091bf 0xd2a470c4230899 0x7d42bd4887910e)))) (q (q (q (w 0x1cc35848e38aee 0x167c0ce47278e4e 0x239634885b88b3f 0x15342c887d50ae1) (w 0x1f563ec84b88ae3 0x11ac473c8470d39 0x129424188e98b22 0xe641c984fc91d7)) (q (w 0x23be19a834891db 0x13042628183081d 0x18b2478c36106ba 0x111c22245af8b5e) (w 0x2396472862e8c5b 0x23ce091846f0f7a 0x23d61d2811708dd 0x1b1a47bc11502b1))) (q (q (w 0x114247cc6a702ca 0x79412648fb86f6 0x17402a83e283cb 0x23fe3d1834c91fb) (w 0x14ba320c6710c81 0x172c0ce850704be 0xccc1ac860f0c72 0x16242c78435053e)) (q (w 0x14b2338c6670d1a 0x17a2480c50507f6 0x5622d3c2c10b4e 0xfcc29645e98ff6) (w 0x241603180609207 0x1b32483c3ef0979 0x1a742c8490982de 0x243624887d49217))))))) (q (q (q (q (q (q (w 0x1a72487c4830fa9 0x1644347c68f0d22 0xd62489c5891223 0x1a342c546118c22) (w 0x245e07786cc922b 0x572416c82d0b1d 0xfa425d491980da 0x247619387289237)) (q (w 0x247e296864d09d1 0x1a3e2c8868f0b1d 0xc44490c5ad0d49 0xe0c22449238b22) (w 0x17b630385ec924b 0x181e224802d0899 0xb12493c02507cd 0x181c49249298bda))) (q (q (w 0x24ae17b857e924b 0x1f32496c3f30a61 0x1a842c8492f8fce 0x19b6336866f1263) (w 0x1f9c2b949338a5a 0x24d60c286cc8fcf 0x13e249bc50309d1 0xdfc27f4939838a)) (q (w 0x13dc3f584fe86ff 0x24ee31d84ba8fd7 0x12ea188c1230621 0x1a6c31d893d82ea) (w 0x28234cc5910d32 0x7ac28c469b8062 0x2506091846e927f 0x1642307c60f06b1)))) (q (q (q (w 0x5dc1a44943895a 0x22d41ac417785de 0x190e3218632916b 0x13a2490c9210b21) (w 0x1ac0a649458a02 0x2486490830c80d7 0x227e44f82ef122d 0x120c4a187d70975)) (q (w 0x1f663ec84ba8faf 0x239e2c888e708d9 0x18ca48bc37b0891 0x1d443746338ff2) (w 0x209e41385908ff3 0x45c236494387a6 0x164434e86910c5e 0x18be25086e708fa))) (q (q (w 0xf5a348c07502b5 0x19bc227861f06ce 0x164443786a101b2 0x1d4357461f80ea) (w 0xfa420487aa8cdf 0x13460cd84d08d3b 0x73a148c1990521 0x6540ea41cf832a)) (q (w 0x158e271856283ab 0xa3a269c19b09a5 0x65c108428f8332 0x74e0ca81d28423) (w 0x1462109c1970425 0x137c28d451989be 0x149e27085268a37 0xa32270c4e10a51))))) (q (q (q (q (w 0x65c44b428d8332 0xdbe1a7836e8a53 0x1562288c4d90a21 0x64413f455989b6) (w 0x9ee0c8827a84ff 0x106a20cc3530831 0x63c103441b86a6 0x6fe0c681be840f)) (q (w 0x133a1b6c34f06d9 0x12a440c44cf8326 0x1eae074886a8d43 0x9f23dec4ad0f79) (w 0x1c8c178427d8322 0x206624f88f085e3 0x223a427c4a1109d 0x1294487488f831e))) (q (q (w 0x1f5e25487d6912f 0x1ef2157c851055d 0x168400048f182d6 0x168e2d180008b43) (w 0x22cbc5970001 0x1674000459b8b36 0x16762e1819c8003 0x6722e1c5c70339)) (q (w 0x182c1ac419d8b96 0xd6630683588b8f 0x191a2c8c6a50b21 0x1a2430945cb8d12) (w 0x173e34485ce8c17 0x165a2e9c6890ba5 0x1a2c2e345978d16 0x166e33f859a8b8f)))) (q (q (q (w 0x22e1c67f0b85 0x19941ac40018cca 0x168631c85a086b3 0x175a306c6390c1d) (w 0x17ec2d145d78bf6 0x6560ca800e8b47 0x3a0d1c1a3001d 0x62c007419b8336)) (q (w 0x65e0cb800e8317 0x3a0ccc199001d 0x1c7400741a18342 0x183e390800e8bf7) (w 0x3a309c725001d 0x1c0d8400f8d5a 0x2e00581b0800f 0x133a006c00d0361))) (q (q (w 0x134a0d8c4d706aa 0x12b447944cf89ba 0xf261e4884e89a7 0x14b231cc3c10981) (w 0x211c30e46478a06 0x17c434688da8c3b 0x1b9c08c832b061a 0x17044784665893e)) (q (w 0x1abc36686470ce6 0x11141f4840901f6 0x1cec33284c1098a 0x3ee06c826b0e6e) (w 0x15ec332c2c90519 0x113449280bf01f6 0x1524397873506ca 0x3ee26885830e52)))))) (q (q (q (q (q (w 0x199c33fc4ad0fa5 0x13041f485030a5a 0x3ec2ad843f0e76 0x1cbc39a83650e6e) (w 0x1a2619f856e81f7 0x210c340852f0b16 0x24c448587d310ea 0xd9420f80fa8d17)) (q (w 0x66207dc5810e6a 0x191a352c00b000e 0x12b4437464787d2 0x5841d783e300da) (w 0x36405f85c50802 0x1134303892511ae 0x1cbc07d84d10a92 0x191c31784c08d5b))) (q (q (w 0x104c256893110ea 0x191e19283488c5f 0x1cdc397862f01f5 0x23a2317c73b0d5a) (w 0x1cd446646ad874a 0xe343ef462f8c5e 0x130420089248e3b 0x1c96177834c8e43)) (q (w 0x213e284850b0fbd 0x19fe397867f0d19 0x1b9c33f83350b19 0x18bc2a5847d0942) (w 0x3ee07d872101f6 0x19fe00280c10d0d 0xf82390c7d30bf9 0x19b429848db86ce)))) (q (q (q (w 0x23c6184852291d3 0x3ea479c5a90a61 0x113207dc62f0a86 0x16842f1462f81b2) (w 0x3ee2c080fa8bc7 0x56a487c5ed0581 0x251e1ec88499092 0xf7c4a4c059076d)) (q (w 0x245c396494b87ca 0x147c3308930929b 0x25461308530929f 0x254e22483671285) (w 0x14c24aac41f122d 0xfa420489578f46 0x256e19985a492b3 0x25763d188570695))) (q (q (w 0xfa4263816109a5 0x11341b380d907a6 0x11bc31888250892 0x127c21c86e70232) (w 0x18c61d2872908fa 0x4642c7882f08dd 0x254a417c32b0916 0x18c426083e9083e)) (q (w 0x1cd41b2872d074a 0x18c62c0872f0b06 0x254e19385a90695 0x257e20487a312b2) (w 0xd9407d89550c61 0x12ac4a646318e6a 0x16043978631083e 0x18c639a836501f6))))) (q (q (q (q (w 0x163a4a6c48b11e9 0x258e3468961866a 0x1b9c23e88f51062 0x16bc47a49658942) (w 0x259e37388570916 0xd2a413c82707a9 0x160c48e496991e6 0x25ae390834c923b)) (q (w 0xe7c1d2883b0e59 0xfd442483d492db 0x7f43ef484980ea 0x48c0b5884892df) (w 0x25ce46b863092e3 0x25cc0c089710d99 0x1cb41d2882f0dce 0x1ca420584010d5e))) (q (q (w 0x1fa24b8c6310b06 0x20bc37347e984d6 0x25c44b684c10942 0x18c407d85830e52) (w 0x18c62c0872e81f7 0x12b439740fb81f6 0x3ee07d8581105f 0xd224b6c8430c9d)) (q (w 0x24442c649718e42 0x1cec2a6891292e7 0x11f407d89758e72 0xd9424a872f095a) (w 0x211c4a649778e6a 0x186c1e949799216 0x259c396497b8a5a 0x10e439a88cd122e)))) (q (q (q (w 0x25dc24a872f093e 0x12b439a8365087e 0x1cd41b284950e5e 0x25f60c187a292ef) (w 0x1b9a4bfc0d9089d 0x9c0ca4981822e 0x200613588009307 0x195a4c2c54b0a75)) (q (w 0x1642e246578c1a 0x262620e8924930f 0x1b9c0c1866f055d 0x1cb40b085e9022e) (w 0x19be1d28942855f 0x11341b380d9055d 0x19b434e42af8892 0x131415789170e6e))) (q (q (w 0x11c2157c4c107d2 0x1a8c32188191302 0xabc209872d074a 0x1cd41b289770e76) (w 0x1f4c3338958855f 0x25dc15784c10d3b 0x1a34193858a855f 0x1614394854d0fa6)) (q (w 0x1cec15789438e5e 0x20bc157c0fb0e72 0x2606266891e92b3 0x214448b87370a06) (w 0xfa420e844906ce 0x1cec15789590982 0x1cd41b280fb0e72 0x20644b342af92ee)))))))) (q (q (q (q (q (q (q (w 0x256639a83650e5a 0x15ea4b3c4130899 0x263616c898b8a96 0xc9c3dc498f8b1a) (w 0xd342d485329323 0x130434e89589327 0x1074226469d92ee 0x1b9c08a85e901b2)) (q (w 0x161439481611032 0x25dc39a8365098a 0x1ca44af869d0e5e 0x58434e872f0b0a) (w 0x1a764bb84c50982 0x5842c2895f0e51 0x214441784c1098a 0x19fa34ec9770d3a))) (q (q (w 0x1c94366467f818a 0x60c0b081810f46 0xd9c20984488e4b 0x106a4afc46b12b3) (w 0x5c1b748b5916a 0xf540a984ba92ef 0x211c310862908de 0x26561d2890b0d46)) (q (w 0x120c4cbc54d0b11 0x266639d890b1086 0x113c22480c10851 0x14f24cec3771337) (w 0x3bc0e7499f8996 0xddc27b49a18056 0x106e312841a9347 0xfac2378359023a)))) (q (q (q (w 0x1ab44858995108e 0x114c3958733074a 0x189639d899908b2 0xf4a4cac24f0699) (w 0x1f524bbc3d512ee 0x120c312899982ea 0x2696077844e8c4b 0x10624cfc26b133d)) (q (w 0x269e29e853b016e 0x113a2e2c4250b89 0xeec28f49a986ce 0x1cec31289429357) (w 0x189439785810e72 0x19662d286588c4b 0x250e27f839509f1 0x5624d6c381089d))) (q (q (w 0x17f41a6482b9056 0x26c61b384f6935f 0x5da478c8f108dd 0x25720bbc6e710ae) (w 0x5e635786e702f2 0x5de0bc81771269 0x3ec1f4840d12ad 0x5de392817682f3)) (q (w 0x13121f6c3ed0a59 0x1cc42c8860502ee 0x25ca392c73b0c4a 0x1c9423e849910ae) (w 0x1ce42a686250e62 0xe4c4cd49358e76 0xd744ce495786ba 0xabc4ab84c692bb))))) (q (q (q (q (w 0x5dc2c688570942 0x164448586051086 0x153449a872508fa 0x1894398873b0e72) (w 0x131c336817882ef 0x5e6312873102ee 0x1b9c44f872111dd 0x1cec2118499089a)) (q (w 0x1c940bc816102ee 0xd22157c6250e62 0xbbc2c88605123a 0x215e06c89668e43) (w 0x128c0c087210d99 0xd741ad873b055e 0x5e40b0817701f6 0x5de31287310e4a))) (q (q (w 0xd920bcc4130a7d 0x15e2157c49d0936 0x189616c85798a96 0x14fa390c3f30fb1) (w 0x195c288427984f2 0x7841c8848d091e 0x14b429884bb097a 0x24c435188750c52)) (q (w 0x12ec410858e8caf 0xa42392c4910656 0x208616b82d50542 0xd3244fc8bd05ad) (w 0x144c4d148bd85b2 0x24d607989ac923b 0x231a4b9c43f118d 0x5d432b499d8a26)))) (q (q (q (w 0x13942b2872b0e66 0x17162e284488caf 0xb524d1c3270691 0x15fc4d9c44f09e6) (w 0x195a4dac2f901de 0xd2a32bc17707e6 0x9c429e49b7864e 0x175c2d282070aa6)) (q (w 0x16222ebc6ff0e66 0x175c308848d0aa2 0x14b429882170a0e 0xe9c1d089010a42) (w 0x1cac399894f07e6 0x1f4c3468667099a 0x242c32e869f0cf2 0x1cc439c86570e6e))) (q (q (w 0x175e280852c874f 0x195e1ae8399118d 0x195c357840b0d39 0x13140b087350c3e) (w 0xe9c0bb84c107d2 0x258e3e989628c3f 0x26e62ce85d3040d 0x1264373847d12c5)) (q (w 0xe9c397861f12c7 0x1a7c33c853a8c3f 0x26f603a885e9377 0xb5a4dfc50109ed) (w 0x270e07889c18512 0x21d42c488c90a59 0x18f631e88430c7e 0x158a464c2f30af5)))))) (q (q (q (q (q (w 0x145449549c58562 0x272601b810e938f 0x272e1ae83610d39 0x158a4a9c9530a65) (w 0x27364668519034e 0x273e2bb854b0b11 0x5dc4e8c7d30d1a 0xfa44bd49d38906)) (q (w 0x25944cd84c106ce 0x2674463869d0a02 0x187c1d284650e6a 0x25961d389cb02ee) (w 0x23524bdc3671335 0x19444bd84e90a02 0x259439b84cd0d3e 0x5dc30f873908ca))) (q (q (w 0x225a1d3c3a71396 0x1574464461f82fa 0x259606f81589193 0x14043e986671205) (w 0x274c398497b8e62 0x18c61d3863112f6 0x1304263897d0945 0x11943e986670a66)) (q (w 0xe64280835b1396 0x25ee1d3863101f6 0x25ec3cfc79f0e5d 0xe9c31880fb072a) (w 0x131c0c184a292f7 0xd6c4e584650982 0xe9c31880fb0732 0x1e7c4bd83f50d5e)))) (q (q (q (w 0xe9c31880fb072a 0x19b633685328d5f 0x1abe0bb86af13a1 0x13023cfc16111fd) (w 0x18c41d380fb0732 0x1314206879e91ff 0xb643e985fd0982 0x1abc23e88ff0afe)) (q (w 0x5dc1d3863101f6 0xe9e1bd84f682ef 0x13a21d5c04b0755 0x18c61b38737099a) (w 0x1122357c3df1076 0x23ac20989170c62 0x5dc39686af073e 0x1ce434f86510a02))) (q (q (w 0xdf43f6844e8c63 0x18c631889d08f3f 0x13fa3f6c52b0699 0xe9c28a844f1342) (w 0xfa434c48eb86f6 0x1aba318c7310c62 0x19440b783ad1236 0x1b341b285010c76)) (q (w 0x24741d387d30d3e 0x245c20e84cf11d6 0x5dc39687390e6a 0x1a66318872f0e62) (w 0x13a41d983670b89 0x17163cf84cd0d5e 0x1ce42e28501139d 0x1a34328893d07d2))))) (q (q (q (q (w 0x1cb43e9869f0c76 0x1a6439b872f02ee 0xf922e2c7310c62 0xdec41d879f130e) (w 0x18c4060844e8c63 0x266a318c91706f6 0xf8a34cc35d06e2 0x32c06348ff80ae)) (q (w 0x246e2a6858c8197 0x185249ec41308a1 0x17144ba497b8b8e 0x96c12f85a48b8b) (w 0xae615c856e92eb 0xf8a4bec29504f9 0x19ec2ac4987873e 0x2664398467b8c1a))) (q (q (w 0x18f41f486309333 0x12ea31ec1770e5a 0x15141f488eb1212 0x1cb431e89170c62) (w 0x19ea31ec73b02ee 0x162447884350746 0x1a34321865d1202 0x1a8c48583290cce)) (q (w 0x1ca4397868f0fa6 0x1cac39985830b02 0x18f631e87370a6a 0x1a3e14f84350cf5) (w 0x1ca621380f10899 0x1a3e2c7868f0b11 0x1cc42e2863d1331 0x199c2b3852c8b8b)))) (q (q (q (w 0xfa448887d30b12 0x18f60bb872d0c62 0x199c29683f70ce1 0x1bfc39587330fa6) (w 0x18f439b850308b2 0x17162e287311332 0xa3231ec4270899 0x15ec2a48583017e)) (q (w 0x25241f2428d889a 0x2312338c37b1076 0x178413d46ff8782 0x14b432084bc918b) (w 0xe9c280863107d2 0x148448083aa8c63 0x24c44a7865d10ea 0x1cac39984cd1216))) (q (q (w 0x170448c43ab82ee 0x11dc06c867307ce 0x12cc224844f0a5a 0xdec1d386310a02) (w 0x5dc39685c50e62 0x123c24683ab0e6e 0x1cc42e284830e5e 0x1cbc2c08739099e)) (q (w 0xeae39885c50906 0x245a1bfc1cd06fd 0x17161bd844f0182 0x18c606180bd11f5) (w 0x15ca395c2cb0af5 0x1a142fe84bd0fda 0x1a8c34f87d30c52 0x1cc40ba83aa897b))))))) (q (q (q (q (q (q (w 0x15ce09d84c68757 0x1cd40bb872d1396 0x1122398c3ab0306 0x422399c371084e) (w 0x4ec260473781d2 0x1cb41d589cb0fdb 0x212a475c73502ee 0x128434e83710f3e)) (q (w 0xeac4e5813b11d6 0x1cc439a81770e5a 0x1cec28088c68d3b 0x194442189970d5e) (w 0x1cbc245869f1216 0x128c1e085350dce 0x272c09d84c10d3a 0x5dc39683ab0e6a))) (q (q (w 0x1cbe419830e8d5f 0xf7c239c4730891 0xeaa419c3710e63 0x4ec26088eb92c6) (w 0x5dc39687351396 0x1302357c3ab0d5e 0x1cb44e5813b0946 0xd6c34e873502ee)) (q (w 0xeac357873901f6 0x272c09d84c111d6 0xeac0bb872d0e6a 0x5de1b8844881f7) (w 0xc3a1d5c4391249 0x1604463469d8b5a 0x1cb608c846c8d5f 0x15ba39ac5010a65)))) (q (q (q (w 0x3040ca48eb8b7e 0xdf422748f18056 0x2466177874e9213 0x208e2418823136d) (w 0xf8a4a4c32b0b1d 0x47c2d1494f811a 0xcbc1a449638236 0xa742c6499985d2)) (q (w 0x26da4cec32f0692 0x168244dc3271136 0xd924d0c11d0242 0x13044e7c4a1093e) (w 0xc84173834893a3 0x944129819c93a7 0x34005870493ab 0x26fa4ebc0070e92))) (q (q (w 0x2341f349bf8996 0x7940e9824c93b3 0x2de05b827c93b7 0x93213ec02f0499) (w 0x13e24eec24b0a52 0xefc1db49df8386 0x275e3a489d693c3 0x2ee0a580bb029d)) (q (w 0x9124f1c1eb03a5 0x93c29849e58386 0x45c256815a93cf 0x27ae46188ac93d3) (w 0x22b24f6c31f0695 0xcac2fa49ef85ae 0x228e451858e8beb 0xf924f8c32b10f2))))) (q (q (q (q (w 0x1c52044c37d0112 0x13aa4f9c0f101e6 0x25cc2bb49f58ca2 0x27364e688c692e7) (w 0x27ba441c8830a59 0x15040d9826b04ea 0x199c3d7887f09d6 0xdc44e649ef8a5a)) (q (w 0x1124478844e93ef 0x27ee48b87ee93f3 0x13ba4fec581100d 0x179a329c2c30ca6) (w 0x2512172c54d05ca 0x152c2f585770fc2 0x14f22f3c5e70582 0x14042a584e90cee))) (q (q (w 0x179c16c857f0af6 0x22b413a82e50f16 0x1d5422680d913e6 0x1c543d588ab0b0a) (w 0x11241be8367100e 0x218425487890fde 0xb964fd870d13fa 0x126c2c6832b0de5)) (q (w 0x24fc16845e788fa 0x14f41358275115a 0x218c3f783710f12 0x13a432788910952) (w 0xd9c4fe88610a02 0x262c4fd870d0892 0x126c37945eb8afe 0x19de089811508f6)))) (q (q (q (w 0x22ae2a588631199 0x22c443a89e70491 0xcac2c585f50d2a 0x4b447e86f307d2) (w 0x17d623d805500b6 0x21842bb89730a96 0x19dc4fd870d13fa 0x201c25487ef0766)) (q (w 0x34a456c2e510c6 0x111409682ab01fe 0x193c42185e708f6 0x14042ba88ab09d2) (w 0x21841b385eb115a 0x244fd870d13fa 0x11241b882e50766 0x113425488070fde))) (q (q (w 0x9c428588ae81a7 0xc3427489a703fa 0x16b43d7887f061e 0x1bcc34b868d0656) (w 0x201c232849b0bce 0x10ac25487130f06 0x1e2c2a685f50a9a 0x16143aa867701a6)) (q (w 0x201c43082e50766 0x11241b389fb0e1a 0x12a44fe87890fde 0x4b4094871481a7) (w 0xeb41be82af08f6 0x11241b880d306ca 0x3fe40387ef10c6 0x1534274896d0b15)))))) (q (q (q (q (q (w 0xd9c4e6878b0f66 0x1c344fe88610f12 0x3fc379832b13f6 0xdc406985850eaa) (w 0x218c40387ef0892 0x8043fa40d38952 0x1e842c287550a62 0x9438a808d1162)) (q (w 0x109422783e700da 0x100c1f4880701a6 0x27ba07fc4a90fde 0x16144e687550f66) (w 0x1e2420e841310c6 0x12a440380d30846 0x111c38688610e1a 0x1fbc1f480ff06f6))) (q (q (w 0x34c20e83650846 0x27aa07fc863100e 0x8f445085410366 0x198c32f85dd0cf2) (w 0x16143aa82010a42 0x1b404688b110c2 0xf8c38a84470e1a 0x3fc3cf83df1076)) (q (w 0x1e2421284130fde 0x12a440380d30846 0x1ecc100887a81ff 0x161435783a70eaa) (w 0x1c5404688b1099e 0x1b40128399080e 0xdc422783e707be 0x12a43f7886301fe)))) (q (q (q (w 0x34c20e8423084a 0x11dc06940ff900e 0xd32069c0ff100e 0x2fc0cc40ff8bca) (w 0x74c0d2821085cb 0x276c02d89dd13b6 0x100e4f083e4875b 0x2232222c0c30899)) (q (w 0x23cc4db450b8432 0xed423d457584c2 0x179e0e482d48bcb 0x17ae0cb81950499) (w 0xf8c1bd805f13b5 0x7ac0e745f587ca 0x13fa0e7c4f709fe 0xdec0e7464f86f6))) (q (q (w 0x79c14882d2839f 0x197e41081d1034e 0x1132331c257046d 0x133429d4677883e) (w 0x1c3612c86b28d5f 0xdb238ac39f07c1 0x14fa1a7c34f12f6 0x9d415f47a19122)) (q (w 0x137c1d3878e8fdf 0xdec22747f589ba 0x8de2ec8236900f 0x17661aa84d71119) (w 0x113a430c37b09f9 0xe0c2274863872a 0x9c01484fe90f7 0x22862a6856e804f))))) (q (q (q (q (w 0x182455c0c50899 0xfa44c348ad83ee 0x9b4194830a915f 0x131c24f813a8653) (w 0x23ce26280d29163 0x14f2461c1b31185 0x1cc35b496d899a 0x214407d497b80fe)) (q (w 0x269e03f886e9317 0x1bba2edc1bb0bb5 0x1bca4f0c751022a 0xfcc1ea49e7822a) (w 0x27be12b852e93d7 0x22ce19388b30b21 0x175610385a10ba9 0x1e4c00580070c1d))) (q (q (w 0x65c0ca824493e7 0x260a4fdc00b000e 0x260e124824500aa 0x27f618e8583051d) (w 0xf524fdc00d13f5 0xc024ffc5310c36 0xb1e0f382a1058e 0x28060f681e70489)) (q (w 0x422501c36709fd 0x120c3784a05806a 0x117436b4a078922 0x120c25d4a098f02) (w 0x1d5424286ea9417 0x283e1d283d2941b 0xb5a508c3a507a9 0x15343b94a13838e)))) (q (q (q (w 0x285e2a686c2942b 0x235e26288d70945 0x286618e80bf13f9 0x93250dc4cd0e95) (w 0xd742514a1d8636 0x281c43b4a1f86b6 0x113430380f490ef 0x288623e84c4940f)) (q (w 0x288e2c184cf09f1 0x102e205840d06c9 0x2896012802b0495 0x158c1ae893f0afd) (w 0xef438e4a278af6 0x14b410d81df0536 0x86e297858b0b12 0x84238ec3f30975))) (q (q (w 0x694500824b00ae 0x14ba0d2c1ed03ce 0x28a612b8a018a06 0x1122515c0390211) (w 0xe9441344f189e2 0x19e42a048278956 0x28be1d2846e945b 0xe0a518c0f1018d)) (q (w 0x28ce214899b000a 0x4f228ac51509f1 0x22c1f14a3580ba 0x1f8c4984a378812) (w 0xe6428d47e3899a 0x28ee06282909473 0x13041ae8361081d 0x28fe15382d0947b))))))))) (q (q (q (q (q (q (q (q (w 0x290622483951249 0xa42521c0570489 0xa4616a82d1017e 0x92a2fac08d0be9) (w 0x7ac1254a439486 0xedc3d44a4583e2 0x58c4b2435b86b6 0x11241ca857e92cb)) (q (w 0x29261f98740948f 0x442525c4990989 0x1fc3a04a4d819e 0x294621f89c4949f) (w 0x250249fc4df127d 0x343524941895a 0x284e0798a128d4b 0x1a4247ac4ab11e9))) (q (q (w 0x12ac4a64691895e 0x20162568804929b 0x1762529c4a90d45 0xd4c45a45d98326) (w 0x19ee26d867a916b 0x17522fac0030be9 0x12bc42445d5831e 0x208e25288229093)) (q (w 0x27aa427c4d9109d 0x129c38e49eb894e 0x1ab625586ac8e3b 0x20252ac3250f71) (w 0x208252bc59b0b62 0x102c2614a59838e 0x296e05e84448987 0x13aa52ec0d911c1)))) (q (q (q (w 0x17c2944a5f899a 0x14a61f1824b049a 0x278e01784f313c5 0x146a4c1c05b1305) (w 0x65a28dc4f91286 0x103c260494381e2 0x29861ae83610872 0x1daa32cc6590a21)) (q (w 0x224a531c6bb07ea 0x140c3ce4893811e 0x342f54a658f32 0x2c006861294cf) (w 0x1492534c797000e 0x157c2a44a6b874a 0x29b62a585488abf 0x1e4a537c0ef05a5))) (q (q (w 0x27ca538c7970a9a 0x2c00686130a9a 0x1a924f9ca71000e 0x340ca46a58502) (w 0x290421d856294e7 0x122c3bf4a758af6 0x8644dc4a778df6 0x29ee21f89cc94f3)) (q (w 0x27e253ec5030add 0x108c3034a7f93c6 0x37606e85a29503 0xc722cac5950a61) (w 0xb4a541c3370502 0x25d43084a8581e2 0xa2c1408562950f 0x2a0e0958a829513))))) (q (q (q (q (w 0x2a1253aca750afd 0x2f41694a8b8512 0xb42546c289063a 0x244448d4a8f8392) (w 0x246e13a82c09223 0x2a462b1843b0c0d 0x1b5a549c085030d 0x1c0cb4a95895a)) (q (w 0x4543784a97801a 0x2a6e0ad88051533 0x1dda54ec4cd0ef9 0x2a6254fc76b074a) (w 0xe942694a998246 0x34003883689a7 0x45c3754aa18016 0x284650887409547))) (q (q (w 0x2a960b5816f0d75 0x2a82553c00b001d 0x1c2fd4aa18f0a 0x2aa63c7800b001a) (w 0x25924a3c4af128d 0x22a45144aab822a 0x95c1a548a984ae 0xb7c0b68348955b)) (q (w 0x3a40768196955f 0xbec17980f49563 0x1daa559c0090006 0x137c2bb4ab580fe) (w 0x20b44084ab789c6 0x2840f782669573 0xb844b54abb814a 0x2af61fa88e892d7)))) (q (q (q (w 0x292397c72f08dd 0x52a115c22b044a 0x12d42c64abf88fa 0x256e197895a9583) (w 0x19f2561c3f70a59 0x12343084ac592ea 0x2b142ac4ac7891e 0x256c2c54ac5853a)) (q (w 0x241e22c89069593 0x7360e680eb05a9 0x6fa565c5350521 0x291428d4acd8032) (w 0x1b44c34a4589f2 0x219e0418866930f 0x922567c6610a41 0xecc4784ad1811a))) (q (q (w 0x2b5608f859295a7 0x24c228ac1c30a29 0x1a742c84acf959e 0x12a40ba89708d3b) (w 0x2b6620484c695af 0x131c262849f0815 0x282e1ff8a0a95b7 0x20aa56ec0e30b25)) (q (w 0x12a625481230906 0x1cb2415c3f7150d 0x173c2ce472d890a 0x5e62a581788b9f) (w 0x1a4256fc3ff0a61 0x12143ec47fb8ff6 0x2b5608d8ad495c3 0x38456e4ae38b3a)))))) (q (q (q (q (q (w 0x2b96241858c95bb 0x2b9e03d80770b41 0x163a574c2010615 0x20b41a54aeb9086) (w 0x2cc4be4aed864e 0xb92185c30f0616 0x179c1688a43144a 0x2004186497d8392)) (q (w 0x17f42db85f10f7a 0x912400c1230696 0x24e2108ca430422 0x5fc0a5493983ea) (w 0x2bbe12b8990944b 0x2da578c07f1009 0x1a2450040b7852a 0x70414846898a06))) (q (q (w 0x261e4c3852295e7 0x131257ac0d905a9 0x153437d4af7830a 0x2bee17086e895f3) (w 0x1e0213fc5e304fd 0x16d409245e38906 0x92c07d41258b36 0x93c03681b30466)) (q (w 0x644059827e8467 0xb7412e834c84ff 0x2bf604681e48b6b 0x167257fc3350ddd) (w 0x1f40924b0185b6 0x23c1264b0380f2 0xffc1f986b6960b 0x2c2621f8a88960f)))) (q (q (q (w 0x2c2e10482630491 0x246644c89190d9d 0x572092c70f0249 0x7041254b0d80fe) (w 0x95c3dc4b0f84ca 0x2a5e0058a969623 0x2c4e006800b026d 0x2c5636282e10d61)) (q (w 0xb4258bc2571259 0x19044814b19832a 0x120c35c4b1b8e3a 0x2c7e09185e8963b) (w 0x2012148c1c50521 0x264434e85ab0462 0x2c8609183270d46 0x2c8e26d84d90ad9))) (q (q (w 0x2c960d982d905a9 0xd32593c3090471 0x27a2592c23b164a 0xee42374b298b56) (w 0x120448587d9108e 0xc00281369657 0x2cb61f480a8826f 0x2a9a597c95b158d)) (q (w 0x1cf2553c007001a 0x1a40a34b318246 0xf2c05d8a349667 0x126c0688146966b) (w 0x2c660cc8b188937 0x272259bc963158d 0x16cc07242f585ea 0x16ce1c7867a81cb))))) (q (q (q (q (w 0x28233dc25712d5 0x2a242bd49c980c6 0x2cd659a814a9673 0x23a259dc2751241) (w 0x5ec42a4b3d87e6 0xbec2ae857a967f 0x2bee57d86fc9683 0x2d0e3a082e10ee9)) (q (w 0x275e4eb82e114d1 0x1f7a0bdc17b14a9 0x2d163bc870f0ec2 0x89e19d8227028d) (w 0x2a5a188c2010621 0x6ec52f421d843a 0xe9408b8848968f 0x26c04c83ca9093))) (q (q (w 0x2d2603f87508133 0x2d2e35981150d51 0x1d7a5a6c3f30fb5 0x1afc5534b4f88ba) (w 0x2d3e5a786d0954f 0x1a9a5a8c4910df9 0x3520b7c17302de 0x3560a2814b0882)) (q (w 0x1106165844709fd 0x1cc35c81230d65 0x66a5a9c15d02b2 0x11ea5aac0f101e6) (w 0x31447d4b57825a 0x2be43e686f896b3 0x2574569883a95f3 0xe9c3f58a39122e)))) (q (q (q (w 0x146c272837b0fea 0x2084017865e95a7 0xa425adc44f0cfe 0xd9c49e4291834e) (w 0x27cc3e6878e927b 0x2d761408a690d4a 0x1b143ee8a170f99 0x245c21d899a8fbb)) (q (w 0x1c5394b5f86f6 0x140c3f34a738016 0x2836506875296c3 0x2d8e37581170ea5) (w 0x19b217ac0ef05e9 0x140c499466d8a06 0x2d9e2a6858a96cb 0x1ef43784b698f32))) (q (q (w 0x18c55f48f791ee 0x7140f884f896d7 0x2db656f86c4838b 0x138429383c50455) (w 0xf162a6892e8457 0x1cb2270c4ab141d 0x129c4834527894a 0x12962528a0a894f)) (q (w 0x196232bc35f0cad 0x63c4dc465989b2 0x241e0c78a788e5b 0x4924dcc17f15b5) (w 0x59442441258ec2 0x9ce0c882729093 0x289a4d3c4af134d 0x12bc3fd4a0b90e2))))))) (q (q (q (q (q (q (w 0x12ae2558a2e8ff7 0x1f32507c3271571 0x1f723e6c771142a 0x28ec22647dd87fe) (w 0x5ac36b4a2785a6 0x5ac3544a2f8d72 0x27a60b289e882d7 0x58e47c816302d5)) (q (w 0x146a0b5c2890331 0x446248f98392 0x1f9c2b88a64918b 0x29e61958b689477) (w 0x18322aac5550c21 0x741a74ab987fa 0x964360401d89d6 0x14c432684ee869f))) (q (q (w 0xf8c1f383e906ce 0x2da61b3897e8c9b 0x29e63ad8a790df1 0x1f7a5b7c61706d9) (w 0x1cb23efc5070a0a 0xfe455c4b718096 0x69c57943f9833a 0x201c0f58ad29573)) (q (w 0xc320f5c3a70c9e 0x102a569c32b022a 0x9ac188488b9116 0x150446184ee8623) (w 0x1134227841306ce 0x230e1b3893689df 0xb52579c209152d 0x1f6a5b9c2d105ca)))) (q (q (q (w 0x1f7634f86850fba 0x9225bac4cd09dd 0x20125bbc3e300be 0x1d723e8c4a50fa2) (w 0x22825bcc75b078a 0x1ed434086e10a06 0x228651d87d308ba 0x1b822e6c0f10b99)) (q (w 0x2dee17786df078a 0x22825bec5810ea5 0x1a1a5bdc4b116f6 0x86a5bfc28901e2) (w 0x1ed43d287a70db6 0x15ac2b4845d08a6 0x2dec333868d0ca2 0x12c43e9869f1142))) (q (q (w 0x2d82450c5830f6b 0x120c3be86d705de 0x1ed40ba87d50b02 0x26444cc89748f6b) (w 0x2b0c2c78611096a 0x1f4c43a85fd0d1a 0x1b243698931064e 0x11645a787b70db6)) (q (w 0x22843da845d08a6 0x183c1e285fa8f6b 0x21cc46989c0878b 0x4bc0318a248f6f) (w 0x1a04486889715f2 0xc7c3ea847d0fa6 0x3ec1828b110fba 0x39e07387b69143))))) (q (q (q (q (w 0x39c1e281751141 0xc7c18e40e78f6a 0x2c2c1278b5d0f72 0x1f3443488fd15fa) (w 0x2d3434083e90106 0x83c3e987db0fba 0x21cc16c8a3a8f6f 0x39c3da87b7078a)) (q (w 0x2a1c50040e782ea 0x2b0c38f87650f32 0x114c26d85670a9a 0x299434543c588b2) (w 0x25d456389968acf 0x9ac53782d9069a 0x14fc0c9835509ae 0x113420985670a76))) (q (q (w 0x11644cc83c501de 0x1f4c34686670bfa 0xf1229dc90b1122 0x1f4c33389130aae) (w 0x1ed4073853b096a 0xc9c5b340e78b06 0xc8c3dc43c58f32 0x1834308819d12ea)) (q (w 0x1e943d3892f086e 0xfec59183c50a06 0x194417682e907ee 0x1f6c3ea86810d1a) (w 0x5d43e9869f1476 0x1d721e2c0e716f2 0x31441044b5864e 0x1534560453f85ae)))) (q (q (q (w 0x1d6c3cc853b064e 0x1a7c346865110b6 0x6cc22783670fa6 0x1ed4077844d0a7e) (w 0x2df21e2c0e7078a 0x16045a2453b912e 0xfec12f825b1332 0x26442fe848f091a)) (q (w 0x1f4c3ea87db112e 0x39c1e281750a76 0xb544ba88bc8a77 0x2b0c26b81b30c22) (w 0x1e943d384e910b6 0x163a2abc9990a06 0x1e9619385678906 0x24ca3d3c75b0efa))) (q (q (w 0x1e9c2818557096e 0x17f4333868d0ca2 0x116422987d30d3e 0x108c077844f06ce) (w 0xf1429d80ef089a 0xd2a073c7b501ce 0x14d432f4237846e 0x12de01c80a0878b)) (q (w 0x1484042839f1159 0x2cf426687750a3e 0x197437e8b6d00c6 0x1f4c4858b3f0cce) (w 0x95c3cd85830f3a 0x2dfc309453b8e76 0x2bbc39d453b8a76 0x14ee073853b0ebe)))))) (q (q (q (q (q (w 0x1dd4434824f167d 0x39c24287d907e6 0x2c2c53445578a76 0x1294362808303ca) (w 0x2a0c3e9863b041e 0x83c07385570dfa 0x16143c045578a76 0x155e07385570e77)) (q (w 0x1f4c346848512c1 0x11ac2098a308f4f 0xf8c534839f019a 0x1dd40458b0b161e) (w 0x1f6438e86c507d2 0x1e9c37e8483094a 0x1f4c31d86130512 0x155c39d86a30c86))) (q (q (w 0x2a1a2abc53b01ce 0x24841fd842d052a 0x149c1a487d51656 0x12140bd811915c2) (w 0x190c3e985fd064a 0x1a343d241198d46 0x141c178417b8fa6 0xffc46e853301f2)) (q (w 0x11c207cc6670c76 0x1842cd839f0162 0x1b1404080630b62 0x9ac49181f701f2) (w 0x201406c801305a6 0xf3404687bf0246 0x10429d822d056e 0x1bf435186430b56)))) (q (q (q (w 0x1d9c3ca87810232 0x1ee419083230e46 0x1f4c2fe834d05b2 0x39c2ab875f0f36) (w 0x120423f87de81f3 0x1dd41f9871d0a66 0x1ee4191832101f2 0x18ec3ca87670e46)) (q (w 0x1d7c3cd87d30cce 0x3e607387810aae 0x82c2e1829314d1 0x20458782490b62) (w 0x8b43ca8723079a 0x20636280830082 0xe0c40a83970145 0x3640098081089e))) (q (q (w 0x20c03187bf100a 0x98412d825f0d8a 0x46437e80f9049e 0x1e543b387230f02) (w 0x1d7c35185ab0a76 0x11ea040c0e70aae 0x133423e84ef088e 0x16041f4879d0fb2)) (q (w 0x2341d983e307ce 0x194448588910a76 0x204073879b0d3e 0x1f422d8b368147) (w 0x3bc43785e90dc6 0x1e543b3872301b2 0xa8c152814c81f3 0x3e447082d3144e))))) (q (q (q (q (w 0x17f4193834905b2 0x11f43ba875f0fa6 0x264413086c500c6 0x1dd45a6871d16a2) (w 0x1f4c31d80810146 0x20607385570ebe 0x1a8c321896708d9 0x1ca45ba879c8147)) (q (w 0x242c34f88910ca2 0x1e6c040861301e2 0x364051408181ce 0x1e0424280a38bd2) (w 0x4ac09980f98dfa 0x466040811301ce 0x1e0404081130145 0x187427042f181ce))) (q (q (w 0x1e0424182f0890b 0x3643f442f181ce 0xc942f48ad71242 0x4b4277c75f0dfa) (w 0x44c073811905e2 0x4c407c41198102 0x4643098113024e 0x13ba07cc08101ce)) (q (w 0x184c07c82f10252 0x20408980e70232 0xd7443d408182ea 0x23fa073c44d0852) (w 0x19fc32f40f980be 0xd243f4830c8233 0x34a098c6030bee 0x12bc3b442f19072)))) (q (q (q (w 0x113c1be84ef895a 0x3cc484452781e6 0x71c04789dc8a77 0x166e257876e8aaf) (w 0x181a2d8c4af0ee1 0x1452c80f316b6 0x2bca2e1ca8101e6 0x17de125824d03da)) (q (w 0x1baa2e1c5850b85 0x170a30ec327066a 0xc9c44345c3926a 0x1cee256877c8cbf) (w 0x1dea293c5c30a4d 0xc9c57445c3895a 0x1e9e25787008f4b 0xc323dac3271101))) (q (q (w 0x12b438847b7864e 0x1f3609d83de8f7f 0x197a3eec05907c9 0x95c25687531532) (w 0x107c22387cc8fbf 0xbbc4c947cd81a6 0x1f743e647e98a06 0x34c20f813b088e)) (q (w 0x1f7654984ee8f9b 0xb3412687df105d 0x128c21f854904d6 0x5844e887dd0792) (w 0x112426084c706e2 0x160c07780d301f2 0x3c43df85c30f9a 0x157a3eec4ef0a4e)))))))) (q (q (q (q (q (q (q (w 0x156c4664285850a 0x7041058a968abf 0x93c3d18a430492 0x1f7e2e181610fd2) (w 0x1fa41278a430f45 0x10fc0b18549059a 0x21643ef84c5093e 0x11241ee82850abe)) (q (w 0xfa420484050276 0x2a5426887cd0fba 0x1cec27787bf0b86 0x149c06980f101de) (w 0x19dc09d41638b02 0x1a1c1d7894e850b 0x113420f854706ca 0x170c14287290f7e))) (q (q (w 0x34c0b188b70a4e 0x58e2c084ef0b02 0x68c07783031631 0x1aba33bc527033e) (w 0x1ebc43f893712b2 0x1f364cb84cd0d1a 0x1f763c98a710f2e 0x1dca3efc78f156e)) (q (w 0x104c35747e9895e 0x221e4c489cc9073 0x1aba3e6c54d0f99 0x11222ccc5890b32) (w 0x10f408448399072 0x22b6256877e9143 0x272a45ec2491395 0x1d7437d85ad10f2)))) (q (q (q (w 0x6cc2668673049a 0x34c40b891f0a5a 0x96445e48178a06 0x205a45ec0d3049e) (w 0x19dc096805b0b0a 0xf6c1ee847b0226 0x1074226844906ce 0x13041f485cd02c6)) (q (w 0x15d435f467781a6 0x4ea40bc1610eb2 0xfa420488170cee 0x161406984c50982) (w 0xdc43ee83648cef 0x125c24a84750892 0x1b12469c0d308fa 0x58446ec75f0aea))) (q (q (w 0x131433b83e90812 0x58c06988d30982 0x22f42ca46778b0a 0xf74096805b14f2) (w 0x1b0420e844908f6 0x13041f484090276 0xecc3c7858501a6 0x11d40bb83648b2b)) (q (w 0x17ec2ca8497092a 0x173433b879b0f1e 0x19de0b1852701a6 0x20e245ec32b0ddd) (w 0x247c333836710fe 0x11f426083e90a5a 0x140c266854d0f9a 0x19dc2d887e910ba))))) (q (q (q (q (w 0x3a33bc16301a6 0x61c096812f0aea 0x112407783db08f6 0x4ec0b0841d089a) (w 0x2adc17883e90812 0x149c06984c10b9a 0x27da178c67708ca 0x125423a8449156e)) (q (w 0x19dc0b180d305e2 0x20e623a8a4085e3 0xd7432b88c70982 0x19dc178859b110e) (w 0x1e8a178c16301a6 0x1aba33bc24f0492 0x1cec28184131106 0x153406984c107d2))) (q (q (w 0x1abe0b182f1115a 0x220e17881630b0d 0x1abc22483671301 0x22b406984c107d2) (w 0xbc439d850302c6 0x221e23e87cc8d5f 0x58c456873b0d5e 0x4ac03046af85e2)) (q (w 0x2c0c3820d00ca 0x133448f85011256 0xf6c1ee87bf1106 0x102407880ef06ce) (w 0x23cc226844907d2 0x10fc21d85610982 0x1abc42c88cd139a 0x13bc2e188ad0d32)))) (q (q (q (w 0x149c06982f10e76 0x195c207406582c6 0xbc633f844c82c7 0x13b628189a909d9) (w 0xe0a33fc4c101a5 0x95c11d46af872a 0x27e40cd864e9107 0x164469c37b0b8a)) (q (w 0x20ec1bd88e187ca 0x1d42479c0650a4e 0x11d422448fd895e 0x12541b2837711ff) (w 0x166c33f890d892e 0x13bc479806501a6 0x12bc35b48f391e6 0x23f41f485751257))) (q (q (w 0x13bc47981610b0a 0x95c1008236925f 0x1940d981c910a2 0x8de277858511fa) (w 0x1404428825712a5 0xc9c11b84f91486 0x23f41f48065013a 0x17343d381610b0a)) (q (w 0x24bc29384ef11e6 0x160406984c5099e 0x166c277890d09de 0x4ea04ec06501a6) (w 0x34c48b8237883a 0x19427287f511e6 0x11042bd4527813a 0x113c267891703d6)))))) (q (q (q (q (q (w 0x1941bd852716be 0x255409d4441813a 0x27403284e50fea 0x19622080d311e6) (w 0x1d0204ec9390521 0x1792148c065095e 0x11ea220c009017a 0x281c05e8441077e)) (q (w 0x2bdc20e8065089a 0x5842ba892b0816 0x19fc1f4859b01a6 0x34c262858511fa) (w 0x14040d984fa895f 0x149e1f4857489f7 0x55a2f2c2e10521 0x9d42fe87270b6e))) (q (q (w 0x194193865f0696 0xb840dd80fe82af 0x1cf4281895281ff 0x95c09a859501fe) (w 0xeb450389cb0302 0xf741ed847b017a 0x181c226844901b2 0xfa42c28065083a)) (q (w 0x13140b084af0982 0x205c09d40ff81a6 0xfa4262858501fe 0x133c0f584c10812) (w 0x161446e80d3095e 0x12bc260840907d2 0x3fe06984c502c2 0x4d60ab85750d85)))) (q (q (q (w 0x1d6c0dd84cd0c99 0x95c09a873d0eba 0x11ec08983ad1396 0x112406c83dd07b6) (w 0x10743038917089a 0x19407f8ab70276 0x130420483e90b0a 0x34c2628161095e)) (q (w 0x194256874281ff 0x13ac15c896c826b 0x19ac3d7887f0d0a 0x140c266852d0cce) (w 0x19fc1f481eb0e76 0x153409a84ef099e 0x55e07f88ad10b2 0x4d215cc24f0489))) (q (q (w 0x40407a43ad85c2 0x193c227857b0056 0x1941bd8b5f0b8a 0x17dc41743db89de) (w 0x4d42e181b30376 0x15fc16c86530b0e 0xd9c1ee891f0a02 0x1584226844901b2)) (q (w 0x1cec46684cd0876 0x4d445684cf07b6 0x170c09d83e90cae 0x130426284ef01a6) (w 0x3fe07f80d302ae 0xebc46941578b02 0x29b21edc83b0ce2 0xeb4160856f04d6))))) (q (q (q (q (w 0x19cc33585ed0d0a 0x157c42c85030a5a 0x36448b873b09a2 0x101409d8285083e) (w 0x13bc069867f07d2 0x3fc0ab81350b86 0x144c2cc85b081ff 0x15ec2bf84130a96)) (q (w 0x11f42f2885d148e 0x55e16c87e901fe 0x1a1416184fb0add 0x36434b86930bda) (w 0x11f41bb844f132e 0xa462a6829101fe 0xa442d8888701fd 0x125c2cd849506ca))) (q (q (w 0x20e2148c0d301fe 0xa4442e88c70a26 0xd940ab84cf0fd2 0x34c24b859b092a) (w 0x2da442d415781fe 0xd92148c1bb0586 0xdec39844ad9066 0x12bc3ef84ac895f)) (q (w 0x55c24a849708fa 0x55e2c080d301fe 0x125c1b2839311fd 0x166c06980ff092a) (w 0x1f743fa449782ae 0x34c23e8619156e 0x16040ab80ff092e 0x7ac3e6873a82af)))) (q (q (q (w 0x22b442c847d099e 0x125e0ab80ff09de 0x163a256c1570759 0x22a441744af864e) (w 0x13ee0ab83ad02c2 0x109c22682e50a91 0x19427d85f50f7e 0xeb4341854b09a2)) (q (w 0x125c1ed873b0a06 0x11f40ab885909de 0x55c277879f01fe 0x243a1d6c0d3098e) (w 0x14b41358673095a 0x1cec26885030a92 0x107c21f80d9122e 0xeb41f4813b050a))) (q (q (w 0x170c27780ff01a6 0x55c24b8859026a 0x125e53d88cc875b 0x1e7c1ed80ff0b86) (w 0x12b60ab84ef075a 0x19420f843f0519 0x220a146c3ad01fe 0x4d60ab81350376)) (q (w 0x109c22680e9030d 0x20bc3e0808d0f7e 0x162434b85dd026a 0xf8c466806d0a96) (w 0x12b414683650782 0x1e7c1ed873b09a2 0x274426384ef08fa 0x34c07f85c3075a))))))) (q (q (q (q (q (q (w 0x60450f413582ae 0xa343cf80f4851b 0x4d434c8733116e 0x13bc07f8065098e) (w 0x2332032c15701a6 0x4ec21c843f122e 0x170c1d68065080a 0x34c07f815709de)) (q (w 0x34e1fa857480cb 0x3fe3a086b10e7a 0x146a09ac161098d 0x112a0abc195033e) (w 0x152c440428d86f2 0xeb62bf857705b2 0xf0637488790e79 0x276a1edc9610dd5))) (q (q (w 0x22ec262444b841e 0x13be1c98448895b 0x42408782ab01ad 0x804193872e81af) (w 0x1adc35c86b3074a 0x93c12480fb04aa 0x95c07d44fb80ca 0x1656032824f0492)) (q (w 0x12aa2ccc0650fa5 0x12163a98751090a 0x1ba22cdc9f10df9 0x150c22445b193e2) (w 0x170e1cc83930aee 0x25c22e2c6330955 0x26422f2c065064e 0x88c13445f780ca)))) (q (q (q (w 0x152c48c87b48c33 0x113417280e90a92 0x6541c1842709ea 0x11f44ee89f9117e) (w 0x13d62c18161143e 0x16c42cd859512d5 0x262c10980651532 0x160c0b0847d09ea)) (q (w 0x1d444bc86ea8427 0x16e227ac0650ea6 0x16561938a9b15d6 0x166e032858309ea) (w 0xa60148025089d 0x13d4109806d0b35 0x84e0b0858308fa 0x2a6412b82011135))) (q (q (w 0xeb453f89dd1316 0x13d62c1832702c2 0x16c62dc832715d5 0x1b42cac0650b29) (w 0x1b4227ac16109ea 0x18d40c285c112ca 0x212447a86358d66 0x1d4c3a886eb022e)) (q (w 0x11f410984f50e7a 0x13ea109c0650b06 0x17f418789b703ee 0x13d62dc85b70be6) (w 0x128e0fb83c90945 0xd245a180751629 0x13ee1938aeb0bfe 0x61448c882d0691))))) (q (q (q (q (w 0x584193859b09f6 0x166e451830e89f7 0x166a27dc47d09f5 0x36422789e3114e) (w 0x13d44bd88f701f6 0x13d603283271532 0x128e21c84a30b35 0xeb427a8185140e)) (q (w 0x58423e83270b2a 0x2a6427d80090b06 0x58423e859500da 0x253408b863489eb) (w 0x1d4c3a886eb1092 0x160c10984f50e7a 0x134c388421380ca 0x13d606c80f30e02))) (q (q (w 0x11342f78547113d 0x113227ac72909ea 0x16c447b80d90946 0x11f4193859500da) (w 0x13d40328a990b06 0x84e109847d02c2 0x23d4418868d07b5 0x84c3a987510dd6)) (q (w 0x1aa2109c58308fa 0x23da1edc17102ce 0x1bc2251c0650b62 0x59c03286ef0cde) (w 0x11f41b380d90946 0x112422684c707d2 0x128e10988d70872 0x1d4c37581170909)))) (q (q (q (w 0x10e422483670946 0x84c26388d707d2 0x1712109c58308fa 0x12163bd876f0246) (w 0x128e3bd84d30edd 0x1adc5a18261141d 0x21bc03a86b889eb 0x13d627a8065163e)) (q (w 0x95c2de883d1011 0x13ee4c5897b16a6 0x15dc2ae82ff034a 0x1942c183950afe) (w 0x944ee84fa834b 0x109c07a8003117e 0x273c27a81a50892 0x160c23e80d90946))) (q (q (w 0x58410981830302 0x37c36e41a580ca 0x22641a444a38e92 0x1644302832701fe) (w 0xe544e740ff80ca 0x150c07f8ab70aee 0x60c0d2844d089e 0x160c10981610302)) (q (w 0x194091846c81ff 0x1e045b2877c834b 0x13dc3518643034a 0x170c22484130a8a) (w 0x1941f483990726 0xe6424289ce8733 0x84c23e80ff098e 0x104c35640ff80ca)))))) (q (q (q (q (q (w 0x37c16f89bc8733 0x60c36886b304c2 0x121603281610302 0x131c1c983990891) (w 0x1d444e7848509eb 0x3fc3ac873d0ea6 0x3fe109858308fa 0x13ee3de88e50349)) (q (w 0x27443b780d30d7d 0x9841778a0e8a8b 0x151e35b87750daa 0x12be418868d095d) (w 0x3642268413034a 0x34c35c455d89a6 0x151e2a3855d01a7 0x98450782d91001))) (q (q (w 0x15763b486b7064e 0x134e22680d909a5 0x13ec2bb80d910c5 0x34c26984130a86) (w 0x60c2a285470aba 0x11f40b084bf0302 0x692069c21301fe 0x104c2a38a2f0c66)) (q (w 0x20542e1844901de 0x103e032840f0726 0x1dbc09184af0955 0x131c207840b0ef6) (w 0x128424f847d01a6 0x27fa069c21301fe 0x1acc130807507ea 0xe9427a80650306)))) (q (q (q (w 0x1d643a98751139e 0x160c23e821301a6 0x20c44af84e081a7 0x3fe03283a5108a) (w 0x5be0b78aa50db1 0x1dda109c1750ed5 0x5b436c440f82ea 0x5ec3b444a182ea)) (q (w 0x24ea0bdc0650ed6 0x16bc4a040ff81fe 0x12be3bb8a9f064e 0x1c8207fc06501fd) (w 0x12bc0bd84bf80ca 0x34c23e84af02ea 0x10b408e88b482f7 0x14d435687d50146))) (q (q (w 0x3fc1f583ef00ca 0x1d443a9847d02ea 0x5ec06987550eae 0x93c2fb40a38b06) (w 0x3fe032863281a7 0x1b1a0bdc1670de1 0x1943ea44af82da 0x1942e2876a89a7)) (q (w 0xb8c0db82c289eb 0x240c1b389be85c7 0x196c43a84e10a3e 0xfcc3468695108a) (w 0x199227dc3a50b1e 0x2adc4664543817e 0x151e03287d88a8b 0x12ba2aec0290d35))))) (q (q (q (q (w 0xfcc3b444af82ce 0x166e1d2851e8b2b 0x16be2068185098d 0x1bca2d8c3791005) (w 0x1cda2e1c17502ce 0x95c1a345c58192 0x18d648c834c8c67 0x25c2326c0650f71)) (q (w 0x18d2329c0651232 0x197e03285910c0a 0x1ac2332c0651215 0x1d52335c6c10376) (w 0x72c27f466f82ea 0xe941ec43818702 0x49c380467180ca 0x83c0cb467f8256))) (q (q (w 0x10fe21f85448d07 0x25aa349c0650d3d 0x5d43c5469580ca 0x1a6e0ba87448d2f) (w 0x28ca34fc06511cd 0x1afe05189250756 0x273a390ca150ee9 0x6cc123472f92ba)) (q (w 0x574161824f00da 0x18142e085ed069a 0x284c4a1424780ca 0x9ac444473185ae) (w 0x7242f382d705b2 0x56603281588e67 0x12e20aec06502b9 0x1940ad44b980ca)))) (q (q (q (w 0x57e032815e82b7 0x11b2237c06508dd 0x194235446d80ca 0x12ee03284ba88d7) (w 0x203a238c06508e1 0x1941ea473780ca 0xf5e03283d687ab 0xf621e9c06507a5)) (q (w 0x19440f43d980ca 0x1e9e032886e8e77 0x217a3d7c0650ff9 0x19442a47b580ca) (w 0x15c603285708f73 0x1a2a2d3c0650b4d 0x1942c8468b80ca 0x1a8e03286a28b23))) (q (q (w 0x25da3dfc0651261 0x19449147cd80ca 0x17a603285e88fa7 0x3ea392c0650e49) (w 0x1943ed40fb80ca 0x1f6603288b28fab 0x1f8a3edc0651265 0x1944dd47dd80ca)) (q (w 0x1f8e0328a548fbf 0x28423f4c06512c9 0x19448947fd80ca 0x203e03289109007) (w 0x2aaa40ac0651241 0x19455e481780ca 0x20b60328ace903f 0x2bba417c06511d1)))))))))) (q (q (q (q (w 0x1942ed483380ca 0x8ce03282328bb7 0x1fe234ec0650d39 0x19459047f980ca) (w 0x19ee032867a9073 0x2cea424c0651621 0x19447b485180ca 0x21660328b5290ab)) (q (w 0x2023f3c0650fcd 0x1945a6408180ca 0x12f603284bc90bb 0x2c7a336c0650cd9) (w 0x194586485f80ca 0x21be59486a280cb 0x1afa43cc0ff1299 0x92407d487f9176))) (q (q (w 0x221e20e847a9103 0x22260ac87bd1545 0x1bea44cc07502b9 0x2da41eb489b9372) (w 0x228e0318146913f 0x1842397c4990e5d 0xbfa453c45508b6 0x1ec44d142ad855a)) (q (w 0x25f407d42ff900a 0xd2416c824f1153 0x15ea456c34b155a 0x1f92459c2f3147e) (w 0x2141f248bf8766 0xa0e1418a84918f 0x22d2435c0f110d5 0x199c298442d885a)))) (q (q (w 0x16143bf48b587ee 0x235e465852e919b 0x12ea46ec07f07ad 0x1bea473c3eb0902) (w 0x218c28c48e9866a 0x23ce13086c290c7 0x2ae247ac11502b5 0x2d430448f783da)) (q (w 0x76c28548fd885e 0x8e405680470032 0x17740ae815b0476 0x23ea285c29b0b82) (w 0x11c2d148ff884a 0x8ec11c80ad0032 0x16dc3e3806502b6 0x1980fe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,1022662088029662530512739385376),(14,59485062437019639940388342522091995207),(19,127008760782983),(20,1171591),(50,1288072927291637782),(53,4462635249165255837419295248351370),(64,1117019163707097185),(68,114363102011527),(76,71334740848004539675189385),(78,8929264587446643253417),(81,133605495619790),(91,282280555164973319511150526504),(93,8117414157133615882380),(101,64383048328715367900954771),(105,11878752288),(106,465519862336850895076083253388),(107,64078972100324597892792456),(110,123615100178949695544115210),(114,14462490561363849658374),(115,73148498570856949995421830),(124,114363102224523),(125,1425454),(127,347),(140,599232500034115663481835536518),(146,539769060099315557196938428422),(151,707150362641645626),(152,129361814882669232803545114),(154,15101198369),(155,119857237680263),(156,119859250954395),(157,1026944424327389391),(161,121508719665298),(171,9150625516328473149574),(172,157232310468630),(173,157232310468622),(174,157232310435854),(175,157231907782670),(177,9187568534729971564688),(181,842273747645841542),(183,123155504037921),(187,14094557385),(188,1666466566462398514),(189,119857237147681),(197,80273610948643),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(210,1558296054712647739),(216,194621209362531),(223,10847144907794660253702),(226,1040455771018895529),(230,1040432681274515591),(231,8523413689381267292294),(232,1035923583082487942),(233,1035927981128999046),(234,1035927981531652230),(242,96218677321870),(245,1117025763998843087),(259,10994520702001000833034),(264,837766299459616934),(265,123159127375905),(269,63145794013751172652914733379593117730),(270,1026919682966642856),(271,103915594293390),(275,544750745893543643508466991252),(277,130302866497678),(281,3288653839),(283,8412728727938398822607),(291,130872677099352133174820886),(313,2028404386284037923462673126735878),(316,13651113095329265180691),(317,11289668611578937106450),(318,896312544523829383),(319,282270278373146871828672757766),(321,101167352160403),(322,8966144564246968131734),(326,115462211027079),(327,1089971177462849682),(328,108210298381827194577412143),(342,1103483625746530456),(343,1026942225773822109),(348,96218677297201),(355,136351858450599),(359,828762946816860199),(369,11437526317883373985814),(370,98416425255046),(376,1035928531287326867),(378,824251651280019601),(383,409860005442093070),(389,52174511276858908223245567086349860904),(392,1414228695392411695),(404,1414162722278776874),(423,1035907085977919535),(428,14794739153262386675778),(429,981898531710288010),(438,1468216364308684806),(439,1468229558448218118),(447,1040455772629557383),(448,127008761045127),(460,116004651491407),(467,127558852821199),(469,1035949424625959112),(470,1121523856738582560),(480,94907539848284707880296474),(482,569508639874179046496250413171),(484,68010231737543660301041803),(489,1504246261309063238),(490,1504246261309063182),(491,1504246261309030414),(492,1504245711217672206),(493,10470162465),(502,202317119479885),(508,2028448958774950037906251193794577),(513,8043712772873949134986),(517,1026944424327389329),(519,123159932780577),(520,123159598211216),(524,1522266157712302098),(525,1801502528748806162),(534,34458075608697675058839570),(543,1121522765885251784),(544,66499000698578074529357971),(546,10403102867),(549,69520134529876093897367686),(561,297135835857880420980431011864),(565,1558296054712647754),(566,1558296054712647706),(567,1558296054712582170),(568,1558295504352788506),(569,121510733373638),(578,68008940267284168001929271),(587,9187568546276320190664),(589,66196547657538609962229900),(592,15033630753),(593,125906296438807),(594,1585320401255530513),(595,12987052816778052313120),(596,3579078221850168524822),(597,1558296054712623130),(598,1026944424797077664),(599,10470228001),(602,133053390143549),(603,62871558931738411075223692),(604,1585320401323098144),(605,1585320401323032608),(606,544988887131815968),(607,53332488609824),(609,8412728728488221343889),(615,1982691),(616,1884387),(617,53332488683552),(624,1504252308690165830),(630,1612371138091737126),(631,14094573769),(632,128108608643282),(634,8265069139327850340378),(637,8522832661801310216252),(645,71946493676245460195525294270208802830),(648,13282196222757367775272),(650,1121523315976298665),(652,128108541313192),(653,1117019716348870822),(659,114902924787729),(660,7674777882052365959310),(669,13893034119),(671,8929174493463661822102),(673,102266997989527),(674,136905574105288),(675,53332488618016),(682,123314898239734150616121410),(683,7637789816663504404615),(684,13724918087124272185396),(686,7674566194725924208775),(687,9187573049875947495624),(689,134706416484532),(691,208913719582780),(696,66528171720760),(697,1026944424327372960),(698,43984424796177),(700,136904768422005),(712,432),(713,14351864145614343323654),(714,981897974974726225),(715,14499438098204019736582),(716,413),(717,199018182041679),(718,14315123789751604543522),(719,2312442300355490579888528234397714),(720,14942159955973048975366),(721,15089733908562725388294),(722,15089887040847405711394),(723,30790016974870),(724,3023169),(725,3514655),(726,3547451),(727,123708548259985),(728,13490135175),(729,2434178864865653283477311055216692),(730,1441182120080048145),(731,3383583),(733,2547999),(735,1117015865104793657),(736,3547423),(737,15033663521),(738,720662262310920328),(739,14499591248083033849922),(740,14315123807345938333762),(741,3187043),(742,14698340499),(743,10884029392041627942946),(745,3186987),(746,163425616307353245215308726278),(747,24697970768),(748,29922832695026112912244742),(749,463901001410535438),(750,3547439),(751,1396182408629731366),(753,1117012562409168989),(754,3959881760),(755,1040432681274695830),(756,2147696662),(757,788210208669253766),(758,3547447),(759,824241204979908742),(760,3383611),(761,3416379),(762,936862534161784971),(763,3959816224),(764,13208332681418425950255),(765,1035908187906162790),(770,3547457),(771,1720455),(772,2028448957264014187361744988487686),(773,3187015),(774,14942313105852063088706),(775,1089951383434608754),(776,15052993570294320398402),(777,1116972981198831736),(780,97318054527117),(781,3023183),(782,12483526717),(783,53332421574681),(784,3514703),(785,3187027),(786,136904767873081),(788,3514721),(790,9003002016999626956948),(791,1720343),(792,127007485812883),(793,175925887434799),(794,11807033199947459985440),(796,123709018448075),(798,16308682899),(800,3023201),(801,3514715),(803,1441184320109936669),(806,4026925088),(807,127008761307302),(808,3449191),(809,1116992773347049504),(811,136905439715529),(812,297137347494716228791800496162),(813,3383659),(814,3416427),(815,1116992773346951200),(816,3481963),(817,166029410254886),(818,416),(821,8486322008206566809616),(822,66527366348848),(823,123157785034785),(824,1504252308622983182),(826,7674750867052342616200),(827,93468153200689),(828,3449203),(829,66524144853024),(831,7600900817820719300686),(833,842269349062525062),(834,3449209),(835,8486326530506415587462),(836,13873608934620694110269),(837,8121122920),(839,7707612789455138874577703754334274),(840,1288072926284955665),(841,420),(842,66524144861216),(843,136354475212833),(844,133055538389193),(845,123157516566561),(846,32989308600346),(847,50583642456090),(848,1288082823433101326),(849,428),(850,8412557571359201657000),(854,50583642456143),(855,1049465170840576134),(863,1035949424961503432),(869,684627416971264024),(895,1026942225236975816),(896,927821796849270862),(898,819735405792378934),(900,837749804301860922),(902,837748699420827695),(904,981864992377716826),(906,936862535235256395),(908,125903880405126),(910,1585320401323024416),(912,1117025762320228430),(914,436893148279734301),(915,819750799357165583),(916,16308953235),(917,1121530459916132503),(918,247605539200129040543652315146),(919,8929264588548772438173),(920,6752310067930112245898),(921,571983612963129055019895357466),(922,202325776531504),(923,15200662105623265411104),(925,270242368068960270),(975,13960339591),(976,1878064824006098994),(977,11678122033),(978,172627285393455),(979,2147663886),(980,113813011112078),(981,14295441555),(982,1360113478899417105),(983,1771099121151471960078),(984,2629919),(985,1117019166458323040),(986,252227969559478286),(987,172627285393434),(988,3221487645),(989,157783945510944),(990,1288079525166710806),(991,424),(992,932357836364963985),(993,157783677075488),(994,1008908577555570715),(995,3383599),(996,1585320401054597152),(997,193520556769360),(998,100957333674368742474727496),(999,1035947773545725979),(1000,3579078210303484370958),(1001,32438948806682),(1002,53332220182560),(1003,53332421509152),(1004,3959832618),(1005,852048),(1006,63228831383590),(1007,63779392733266),(1008,3481959),(1009,32438814507037),(1010,127007486197902),(1011,66527433523256),(1012,1288059731944095769),(1013,9150625517433353994438),(1014,1026944424864284879),(1015,11437499272096421175334),(1016,1026937277300465809),(1017,11142297321521979711530),(1018,15369625702),(1019,175925618925600),(1020,43432856961041),(1021,43432856993809),(1022,100952906816085069752877070),(1023,96722109052197495193927712),(1024,55617339620464475131740192),(1025,950364),(1026,1288079525166710798),(1027,15503843478),(1028,1360119526280519694),(1029,15033565217),(1030,13577348622738778431536),(1031,66528171753532),(1032,175925820325936),(1033,208915329933365),(1034,32989308665882),(1035,1288061932712206361),(1036,123709354000541),(1037,2629947),(1038,1044962122311065775),(1039,5301993489),(1040,8929061901822569136274),(1041,3579078221850168655904),(1042,3481935),(1043,50033148420110),(1044,3449143),(1045,2028481146123219314910669719347234),(1046,802858),(1047,655408),(1048,3383643),(1049,3959808032),(1050,2580767),(1051,1008886590141939808),(1052,50031738871840),(1053,127007553347786),(1054,3481903),(1055,1396217593001721878),(1056,1040432131183337622),(1057,3416445),(1058,3383631),(1059,3416411),(1060,4026916896),(1061,7674777888649368436870),(1062,16712106041),(1063,2454431560583041301546289728946210),(1064,517946946456313882),(1065,1040432130981970062),(1066,10552519480646496944150),(1067,679959),(1068,86446239720610822038487062),(1069,1612355193964904486),(1070,53332220174368),(1071,50031738748950),(1072,127558852665510),(1073,128108541051030),(1074,1008926173768187931),(1075,842269899086766219),(1076,932347939015483531),(1077,14295687315),(1078,1035930179346415643),(1079,50029926785038),(1080,16711983288),(1081,842274297670213779),(1082,3481969),(1083,123159933321309),(1084,6107553821),(1085,1035941177415876742),(1086,6494024117452704669832),(1087,8486529218331325087944),(1088,96768432914478),(1089,166029410222094),(1090,226503422312480),(1091,990912328840593562),(1092,10552375365460568571926),(1093,8412728722437417648273),(1094,2028404384168011861222355525255174),(1095,247607957051772772851671777286),(1096,3416435),(1097,936862533691826311),(1098,1666398390298755122),(1099,53332421574688),(1100,1288072926284922897),(1101,73148424815376715154866204),(1102,1116994973847191595),(1103,1504246261308645390),(1104,7859263322892843270280),(1105,66496823744058005491163275),(1106,11585073225236054728730),(1107,123314123386405014953541657),(1108,1040432681274703918),(1109,12013715603),(1110,1441278886632980512),(1111,113808983597131),(1112,8412728729037641613469),(1113,136901480063142),(1114,226505905512496),(1115,13893181590),(1116,8412728721340859244694),(1117,1026944424931451080),(1118,927827290380279867),(1119,1040451924338524299),(1120,99517681959056),(1121,1612398076126617698),(1122,1338782651207984607975840436797446),(1123,936862535235281035),(1124,136905506611381),(1125,16711614569),(1126,133053457252442),(1127,136901547139241),(1128,28521873450),(1129,127007485673606),(1130,136905439903956),(1131,202326851125296),(1132,100617260679225),(1133,936862535503691847),(1134,1504246261309030447),(1135,932353984919879819),(1136,8523332624589384106118),(1137,16712106153),(1138,2842911),(1139,12986944727088460570656),(1140,133051376877629),(1141,931005871208383140415272714336),(1142,127007620407462),(1143,175925618802717),(1144,116009685147786),(1145,133050571571249),(1146,1288061931168702478),(1147,8929061901823307538601),(1148,9150625516330956480680),(1149,127007687565462),(1150,16617236416925606785221221818539524102),(1151,1040451924338589843),(1152,202317052518473),(1153,202317119627343),(1154,61057026490673648194666635),(1155,247606446115881703097323814922),(1156,13892763783),(1162,27649802300),(1163,15503868111),(1164,136351656902713),(1165,11437499272096421175318),(1166,136904701657289),(1170,126457931743432),(1171,932356186828890247),(1172,1950088878576943126),(1174,202316649717808),(1179,1612355193965133894),(1182,10067009607),(1183,128108541313191),(1186,1612416766616289350),(1187,2914918868503589240846),(1188,208913383776285),(1189,981899081869263046),(1190,190221619159069),(1192,24696717329),(1193,468418345671458848),(1195,133055538405577),(1197,1842027227269890082),(1198,133056410894537),(1200,25502122013),(1201,15089733922307694616582),(1204,43984492036128),(1206,1666395641519857714),(1207,16617053857906804222980023630287929378),(1209,1121529363693338845),(1210,1842027226665984034),(1213,113259361722383),(1214,1040432681274704047),(1215,1622039),(1217,792729752087707787),(1218,1666466560019808338),(1219,1630417428209287183),(1220,1035948325114331336),(1222,16711065657),(1223,1711504753772953657),(1225,468418345470132256),(1226,175933739171872),(1227,208915330392156),(1228,175929981050912),(1229,133055538430150),(1230,1711543786435682336),(1231,1666456668710273139),(1232,14942272563556993163270),(1233,175925820325920),(1234,13289054361),(1235,43433863675926),(1237,199018182058061),(1238,15503376519),(1239,226503153811488),(1240,127558852821063),(1241,1049465719119863958),(1242,136904701304985),(1243,175925820260384),(1248,842273746773524627),(1249,102816619479187),(1250,134706416484541),(1251,136904701305001),(1252,62870046285209169762017416),(1254,9187568546276320116936),(1255,1026944424931295389),(1256,1026944424058880157),(1257,1441184319908610073),(1258,14905419600110645796898),(1259,9150404814659709632569),(1260,932356186829086859),(1261,8486322025257252274310),(1262,837765749099577482),(1263,1044962122311000233),(1264,927843788289327131),(1266,1040428282691272873),(1267,1008892084880891931),(1268,1288079523153321998),(1269,1504255607157899278),(1270,175934544412704),(1271,24696913967),(1273,9150675030637351862389),(1274,1896072624640639014),(1276,13288923274),(1277,8412526042313250930856),(1278,56826413423925238221193362),(1280,202318260527152),(1281,127008760971335),(1282,7416311777694326096007),(1284,9150566928848098377817),(1285,9187568546273367064743),(1286,8265123232005697019962),(1289,100617260753031),(1290,1089984367642452046),(1291,1089950282781990928),(1292,56826413423925238221193367),(1293,1035927977571672118),(1294,842269348727054478),(1296,15100805213),(1297,127558852501670),(1300,202318260527151),(1301,7416311777694326096017),(1302,1896078671618916402),(1305,73148498570860252624437448),(1306,981896331680506002),(1307,1013423729169260689),(1308,136355079921832),(1310,1013430876733292688),(1312,128108541395150),(1313,96768768655499),(1314,9150625516330419536014),(1316,927841585306673206),(1317,123709756276893),(1318,6789217058629136621704),(1319,927841582420713487),(1320,134706416558269),(1321,3506273),(1323,1582191371073917348503010435743750),(1324,73146875099735434166681735),(1325,1269907),(1326,16309248023),(1327,1612351895497400358),(1328,1013427028308377744),(1329,1008919575893114961),(1331,564555066033151200969620537478),(1332,1116991675178483832),(1333,1630356947285434410),(1335,101167352135833),(1337,1026919682631073959),(1338,9187568546274843492532),(1339,1089990967061004381),(1342,1693419988130259000),(1344,16309248135),(1345,6899906541816393212043),(1346,101167352135827),(1348,1103498469489172659),(1349,102816686727315),(1350,6936818046012461760659),(1351,1040432681274720431),(1352,134706416222343),(1355,1026919682631098536),(1356,119857236893723),(1358,1035947768780972122),(1359,1008926177123631179),(1360,1008905284121591904),(1363,810742502202146832),(1364,1035926881885814886),(1366,175925887361056),(1367,175925887426585),(1368,94018513068170),(1369,1121498024188764299),(1370,1008919572671488015),(1371,2040037),(1372,8929061902373466005673),(1373,62870562861605474578579596),(1375,6936696433977169379421),(1378,297140974715023048830978760738),(1379,15052993577442286829634),(1380,15091148083931199635490),(1381,6863017558368784269427),(1382,10847144907794660253719),(1384,932341891634380939),(1385,172627285393437),(1386,14351864159359312551942),(1387,6510051384),(1388,123708950970513),(1389,1026944420837302417),(1390,14351864157160289263626),(1391,202316649463825),(1393,2028404386283927211470834052063238),(1394,1711431636585504828),(1395,14942159963120948363279),(1398,50581494693920),(1400,10551947481162623344672),(1402,101167352037399),(1403,123709823328401),(1405,1116992773615460380),(1407,113260167282749),(1408,117269494108169190139822114),(1409,1825612478804273427330400673480719),(1410,932341341542989959),(1411,113259362132049),(1412,1103503417291497651),(1413,842269349196734606),(1417,68916815309192502525001883),(1418,1116992772810154000),(1419,202316649717807),(1420,828762946549137542),(1421,468427693735141408),(1422,981863890114289680),(1426,792372905794208177751364730894),(1427,91276150149420264703877134),(1430,6493974569610130817105),(1431,247617327739620402908436430882),(1432,837769592356388891),(1433,66498483964537087903039633),(1434,39216688545572550453213186462837874828),(1436,9187433414645045977267),(1440,136905506594969),(1441,1117005969499996217),(1443,13208386727914703872047),(1444,927843781712404495),(1445,837755302261776400),(1450,124806851911818),(1451,8117553796212875042955),(1452,1040445325389774995),(1457,981886983817609243),(1461,56825417187140971892138077),(1463,1837511533753065478),(1464,247610677356250354299502420008),(1465,828762947891314822),(1467,7674777876554807623819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2a485c1e30cb1 0x142e302834d0a16 0x243630285dd1649 0x15fc1ca893f05a9) (w 0x57a487c2f9089e 0x17042c849118226 0x1b0a48fc15f1227 0x2144e4492182e2)) (q (w 0x1e4c0b3889a9247 0x226e49081750f12 0xd1c490c5990bf9 0x24be42186649257) (w 0x1a72498c0091305 0x5b4370493383ee 0x18dc249489b9136 0x24e6127864c926b))) (q (q (w 0x2ab249dc2010fa5 0x9643d64941866a 0x250e0418b0a8f5b 0x253e582808d0331) (w 0xf5a201c40307cd 0xa240ca49558c36 0x256616a82d3038e 0x11c230dc61b07a9)) (q (w 0x1c53348e591ca 0xbec54b495f8016 0x29042bb496585fa 0x25ae2cc89ae92cf) (w 0x20243ad85db0e79 0x20d641a830e9013 0x25c63aa86470de5 0x1d4a442c5991109)))) (q (q (q (w 0x1efa42ac8551112 0x21d4406488990ea 0x1bba406c7bf12d6 0x1e84332497782ce) (w 0x234646887be8f43 0x56225cc4830971 0xab42bf49798f62 0x19843df42ad8aee)) (q (w 0x24562cc89149303 0x260e28f8b710a41 0x167a062c0c5051d 0xfcc3e44297852e) (w 0x262e1308ade8b3f 0x23424c8c6210d45 0xcdc4fd48d1874a 0xe9423849a98672))) (q (q (w 0x26e6497858e935f 0x8ec11e82010e19 0x4c0fe888c8e1b 0x17a40ad830f008a) (w 0x19942f986a30b56 0x12462488546861f 0x200a446c3271371 0x21fc26049bb8a9a)) (q (w 0x7c083803a90ff 0x13f41f281e7012e 0xdcc263857f073a 0x59c323401f8a26) (w 0x41e4bc83488077 0x1e9a1b9c2b10af5 0x1b43d344fd82e2 0x25e60b387b88c8f))))) (q (q (q (q (w 0x1d7a292c9810a49 0x67c133498185c2 0x5ec3ff419f8342 0x24a42c842678ea6) (w 0x24a613a87d28fff 0x22342c584370ab1 0x26f62cc868d064e 0x56a2d4c5a9162d)) (q (w 0xb6c16e832315c6 0x25ac32685c101c6 0x16724dfc5910f4e 0x55456e830d0642) (w 0x169c56a8b009393 0x16b413989c90bd2 0x1e403e89c98b22 0xd344df832305ba))) (q (q (w 0x26fe2cc85fd0696 0x2ab230dc61b0a61 0x5fc51545a98b52 0x43404b810a9397) (w 0x4360938144812f 0x20523d7c0730f5d 0x1a424f1c2d304d6 0x1a4a348c2610f76)) (q (w 0xa0453a47bb93ea 0x271c145808d0592 0x27c65838a628517 0x5742de88750a66) (w 0x25f41278a230a02 0x202c046806d01b2 0xd7459c45bd8106 0xb244bec57f0a32)))) (q (q (q (w 0xb34164828b0b7a 0x2c2451e8a888517 0x23414582c90af6 0xfcc417428b8106) (w 0x27d626687868b7b 0x5aa4fbc2570a61 0x212439c49ff81e6 0xc7c3264a079136)) (q (w 0x90c467897c941f 0x83c16482cd10a6 0xa2e4ff828b13fe 0x15ec467c43b0851) (w 0x27fe0b084c492fb 0x170c405812b1145 0x5d43c24a1182c2 0x2896267864e943f))) (q (q (w 0x27ba513c0d90c8d 0x1664333857f0a02 0xa2e14580fb0592 0x23d2164c25712d5) (w 0x2012515c06d1226 0x3644f14a2f9226 0x28c612b853293c7 0x242a51dc5730e81)) (q (w 0xae407d4a3d871e 0x28fe4fb85310573 0x14b2523c18315b1 0x285252ac3870716) (w 0x7041084a158b06 0xefc1f2421193f6 0x44c0a343bf87ce 0x29965428b1894c7)))))) (q (q (q (q (q (w 0x6960d2853915c9 0x24fa29cc9e30bd1 0xa2c16a49e389e6 0x231c4254a6785a2) (w 0x7e202801e9097 0x25ca463c18515b1 0xd742af4973956e 0x110606084408abf)) (q (w 0x212a1d5c35d0755 0xd4c47e484b8006 0x23f63a48a3a86a7 0x125a4e6cab71399) (w 0xcfc2c74497956e 0x29b62b280809477 0x22aa2afc3630abd 0x3c417840bf817e))) (q (q (w 0x22ae077890e85e3 0x3ea27dc48309f5 0x1fc4044490f80fe 0x29c603a8aa68113) (w 0x11c42358113157d 0x29e60d98a6694eb 0x1eea4f1c39513c5 0x1eee3c3878913ea)) (q (w 0x13fa53dc2df1109 0x104c2364a7f8392 0x1b5c06f8742950b 0x4e4027814e950f) (w 0x89c0a4404f827a 0x1b44177875e8273 0x277c0f889e4844f 0x1da4091875093bf)))) (q (q (q (w 0x2a4e09189ae9513 0x4f254ac4f30afd 0x240494a9b80aa 0x1ff43a14aa3800a) (w 0x2a96489815a8ffb 0x2a9e3bb88d10ed5 0x12ac1d2815307a9 0x5840a585c29557)) (q (w 0x2af6130880c955b 0x23ae3c587b311d5 0x268a4c0c9810e79 0x2b063c08abf85c2) (w 0x31a561c2d91109 0xbec2bd4acf81d2 0x13e027814885f7 0x17a256fc4830ed1))) (q (q (w 0x253c1264ae18226 0x25d4175834c929f 0x118c3068611033a 0x1e8e3d1864c95cb) (w 0x432497c92f12c1 0x152c401410d8192 0x3bc17c89b295d3 0x2bae1d283d49367)) (q (w 0x2bbe08782ab0211 0x1a72579ca9916c5 0x1641e54af98402 0x1a460b8869095fb) (w 0x1d0a580c1710d61 0xfd44a84b079662 0x1e7c470883a9613 0x7600e84e88f3f))))) (q (q (q (q (w 0x1b1a41dc5810145 0xee428f48e185de 0x78c0ed84ea8773 0x2c36266875a89d7) (w 0x22ea3f9c2010fe5 0xdac3044b0f8b5e 0x105c20a8a6b008e 0x12ac1ec83b9070e)) (q (w 0xe9457586ad099a 0x190c3df8661104a 0x2224299436b8d46 0x1826039850a8773) (w 0x1822588c7650d86 0x27d428f460984aa 0x2c7e19a86f8962f 0x5c43628a010d81))) (q (q (w 0x2c862cc866712d6 0x1e663cc8a010f39 0xb5416b81f50d49 0x5d43d94b2389be) (w 0x133a592c2570772 0x18242c84b298b06 0x2cc641987549657 0x1ec64d187b10f79)) (q (w 0x2b6a52cc00514b1 0xc2ab4b378306 0xdd401a839c8aaf 0xc046844a806b) (w 0xe760b386f686eb 0xf6c0b084c71116 0x12bc077844b8b86 0x12b62d784ac9117)))) (q (q (q (w 0x1f52460c1a71181 0x2912406c257101a 0x146a59cc0270396 0x86a0fac4f903ea) (w 0x1bd4564421b8ad6 0x143456381e30dca 0x153437686f50ada 0x86c2cc868d0d02)) (q (w 0x1bd42cc86670d1a 0x12342a686ed0dca 0x2b262b886fc8ad7 0x15bc287895b1229) (w 0x116456385990d02 0x1b9437a856b1592 0x1bcc37e854d0dda 0x15ae4dd86fc8a1f))) (q (q (w 0x2ca440e450f8a1e 0x1a2c34485010df2 0x193434a86eb0dd2 0x182413086e70bee) (w 0x1bd40b081850d52 0x199c2c886ed0dca 0x15ac51085990d02 0x1a2637e854d0a1e)) (q (w 0x10241dd87cd0ddd 0x25d435486170c22 0xadc31a8abd1332 0x17f437686e50dea) (w 0x117c22b86a30c42 0x15342cc868114fa 0x13041f484c502c2 0x15c42b5847d0d8e))))))) (q (q (q (q (q (q (w 0x143c37e868911c2 0x1b9c267881c8777 0x5841dd86e90fee 0x15bc37c8501098a) (w 0x1a0434488e114fa 0x153429a85990bfa 0x15ac23e850f0dfa 0x1d1c39f830e8777)) (q (w 0xa540c780af0576 0x1a7440a85e904ba 0x97619385f7110a 0x115e1f484c113e1) (w 0x193c0e7802b1211 0xefe1df836488bf 0x28c287c37b0f3d 0x15ec2a185488ad7))) (q (q (w 0x150e20f855b089a 0x1a9a277c4ef1249 0x1fd41df45718aea 0x245c20f83bf86f6) (w 0x107c27885428d13 0x63c0c98a6a89e3 0x1a2e33e89bc8a87 0x14843ec89750a6e)) (q (w 0x16b43df86610652 0x1aa619389150b22 0xb02345c9750d15 0x9b44d1881502a2) (w 0x16442f6860505b6 0x48c249426d864e 0x9d445283fb15a6 0x25d434586370c22)))) (q (q (q (w 0xef419385910b5a 0x14ba249c26d111a 0x1f6435485370b66 0x198443a83290a42) (w 0x10dc2c885ad0f7e 0x22341de8327122a 0xca41c7896e8653 0x20bc29782dd077a)) (q (w 0x18143df88751022 0xc9c48a84370b22 0x7ac3ba4329911a 0x14d4310851d07a6) (w 0x119c05a8418871f 0x1e6c1c785410a3e 0x1d9c308838b0a0a 0x1efc33086a30f2a))) (q (q (w 0x245421b86651122 0x189c3af888d064e 0x26ac2668658816b 0x198429580b506ae) (w 0x1a2c4ba888d0f7e 0x97c391825b0ebe 0x124c3ed40b58f2a 0x9d445284cf016a)) (q (w 0xca4354868b0a6a 0x16b43ca87670e46 0xc9c48a84370b22 0x1d7c136875f111a) (w 0x5640388ad4816b 0x9844b5426d82ba 0x20ba1abc1710653 0x119e1f4838f84c2))))) (q (q (q (q (w 0x1e4c56d84c70d86 0x14de59b86fa8927 0x2b8a2d9c18311e5 0x19844c3462793a6) (w 0xc2a31bc7bf0f4e 0x268c16f830b867e 0x18143c8825104a6 0x1ce410085910b5a)) (q (w 0x5f42c88605136e 0x9442c2875c84a3 0xb7c16442518dc2 0xcfe370817d0e72) (w 0x198a30fc61f0efd 0xc8c10c875d14f2 0x20f42fe88b515ca 0x1efc2cc82d905ce))) (q (q (w 0x1c7c12b82c91092 0x5f439c87910eca 0x11743ce845b08aa 0x1d3412886e10c3e) (w 0xbac4b54251867e 0x2cdc474425384a6 0x164430486c3140e 0x1c7c12887891136)) (q (w 0x1ce43c987910eca 0xcfe12b873884a3 0x142c03f88c70ee5 0x1d9438f833f1622) (w 0x164412887390f22 0x161425a433f9136 0x115639c889b1092 0x11762f480b108e1)))) (q (q (q (w 0x242440388ab0101 0x17a406c80e10e9a 0xcfc44d8789023a 0x67a25ac77f04a2) (w 0x44405380350192 0x18c21583650072 0x140455d861100d2 0x27dc297817f07f6)) (q (w 0x1d9410a83310df6 0x212412887930f22 0x166445a87bf10ea 0xb2416c878904ae) (w 0xd619f889b0e72 0xe3457284350b11 0xbb425c84830fae 0x1a8c3148035033a))) (q (q (w 0x22d42fe86651086 0x212414d87890b32 0x1dc2d1877f0592 0x115425a8ae700f6) (w 0x142c036807f0ee6 0x226c12b87650b22 0x1c7c39c8791067e 0x10ac1c885c8806b)) (q (w 0xfa43f883b90faa 0x115425a8593006a 0x1fc03b807b0ee6 0x16642c888b50a16) (w 0x1e443b2871f04ae 0x226c3c487390f26 0x47422e4035867e 0x2caa0cfc6a30c86)))))) (q (q (q (q (q (w 0x226c3c887650e3e 0xd639c80350d86 0x1cd2128c89b15c1 0xdd42fa83a707d2) (w 0x1664333824f099e 0xcc601a820f15a2 0xb3419fc9ed0639 0x9342cc85fd0662)) (q (w 0x226c568808d049e 0x3641288035041e 0x219c127892c8663 0x1fe42cc86c30cce) (w 0x36444d83310ee6 0xb9419f4331806a 0x924126824f0056 0x1e9c2fe811300da))) (q (q (w 0x36401a85990bd2 0x1f5c1f48636867f 0x1ab222ac89b0efe 0x11543b988e7085a) (w 0x1f5c44b8483071a 0x166431d87910efe 0xcfc0fb85851136 0x364198860f0156)) (q (w 0x1c743b9442d9136 0xd42a383e91126 0x11562cc863b1136 0x6c41f7836909c1) (w 0x164c32485250b92 0x268423f84690ee6 0x1dfc201811d0902 0x18843c887650e3e)))) (q (q (q (w 0x115402185850d46 0xb401285e90f4e 0x7dc06c842d0022 0xb644d8331067e) (w 0x1dca021c0d904a1 0x219c56886c31132 0x1d32128c035041e 0x36413582cd058a)) (q (w 0x283c18e43318366 0x1e9c036824d0662 0x16ac2f68251049e 0x83c06c86a30b22) (w 0x10e44d8043006a 0x10e021889b067d 0xf8c36183e912a1 0xd4291839f146e))) (q (q (w 0x1664333804303ee 0xb43c487bf0cc2 0xb44688772805b 0x16143bf804303ee) (w 0xb606c889b0c8e 0x572021c1810925 0x484466425181b2 0xcc6182876504fe)) (q (w 0xcac01a89330491 0xcae3ae86fb022a 0x1d74195816101a5 0x1d7437d81611456) (w 0xcae150884081a7 0xcfe1f3805f0805 0x256c48a829d1109 0xe44563836992ea))))) (q (q (q (q (w 0x1d942a387d507df 0x199c29887db03c2 0x1c7c3c8889b0b32 0xb540178a6c83c3) (w 0x1a3a216c44f0bce 0x1a343c88765116a 0x784259838d0b32 0x10b43a644558aca)) (q (w 0xd422a879d0d2a 0x1d74016896b05b2 0x226c2cc85fd136e 0x115444b88cc88ab) (w 0x16642fe89b70eba 0x7244e044559136 0xe7c0fb852288bb 0x1b0c04583e30492))) (q (q (w 0x93c1f983ff0ee6 0x1efc330803508aa 0xbfa0f0c1e107d2 0x2644270445580ea) (w 0x163c39788e8896b 0x1e4c23e86651086 0x1dca2fac1e10f12 0x113440384130d5a)) (q (w 0x1e2426280d3005a 0x29dc3bf85f503c2 0x183c2c280d28c1f 0x17d40f08789098a) (w 0xfa42d9853081a7 0x7843c484c10926 0x34c2fa87bf10ea 0x221418385a681a7)))) (q (q (q (w 0x273c47444938bd2 0x17d60f087890f26 0x17d4262818111d1 0x19344b582df0dc2) (w 0x183e0f087891136 0x131423e85f50b1d 0x166434681e10f12 0x1b0c130860e8beb)) (q (w 0xcb403e83308c1f 0x2abc3d385a70eba 0x37c3f482df102e 0x61437d87730dc2) (w 0x1e2444d81830812 0x17042cc85fd03c2 0xcb62fa860f0b22 0x274423e892f0df5))) (q (q (w 0x7843c487930982 0x23bc29b432d865a 0x1e4c2d786e105be 0xcb40f087891136) (w 0x1bea196c5990bfa 0x7843c483350086 0x19344b582df0dc2 0x226c19686c304c2)) (q (w 0x226403a889e8087 0xb6446b8798865b 0x1664333889b12d6 0x16cc56d40d381a6) (w 0x256416c88ef0df6 0x1e2444d80350f26 0x1b0c2cc85fd03c2 0xb4021874d04c2)))))))) (q (q (q (q (q (q (q (w 0x1b0c127803510ce 0x292a016c0d304c2 0x201437d877f0b66 0x7dc124806d11ea) (w 0xb43ae89a30616 0x34c127825b04be 0x1e2444d80350f22 0x17f435185ab03c2)) (q (w 0x10c2c885ad0b32 0xd6091815e805b 0x2452021cb370d4d 0x160c01640d38a9a) (w 0xc2e1358a8e83c3 0x14e459b81150d8d 0x1b741a582610d4e 0x9840b885f68663))) (q (q (w 0x214419886ce8a6f 0x12bc01d811505b2 0x14dc3538b370d8e 0x1b7419385990bfa) (w 0xd142994331805a 0xcc436845b38ade 0x12bc0b880428663 0x36442f40438dba)) (q (w 0x17d654089ad0dae 0xd9445d83c30ad5 0x11f41d684f10a26 0x160436b43ad864e) (w 0x1b5435384550a27 0x156c16c87ed0816 0x10c36e85770afe 0x115626086d10662)))) (q (q (q (w 0x254c20582610d4d 0xfa422a850109e2 0x1b4436e83ad0982 0x14ba1d6c3310086) (w 0x18045218875049e 0x1ca445681c90d96 0x17d428083270ca6 0xeb436883310086)) (q (w 0x1b542cd851288ab 0x17f443084cb0cb6 0x194c45681c9103a 0x10c3688455064e) (w 0x1b5a1d6c3ad0662 0x196578806514ba 0x36421187bd0dad 0x19436a8807122e))) (q (q (w 0x95c4db85fd0b6e 0x10c36883ad0d9a 0x20cc36840658662 0x2ddc36543ad8086) (w 0x1ca429d84090116 0x14dc329824f0d4e 0x10c36883270bee 0xeb61d680fb0662)) (q (w 0x11f4193898f1345 0xeb42af87ed08ab 0x1b4436e85fd0d1a 0xeb603280430662) (w 0x13041f4840b0ae1 0xcc436886dd0abe 0x1552278c0650086 0x26641f8891512ea))))) (q (q (q (q (w 0x17dc29683ed064e 0x1b2427886e30a06 0x10c36886db0da6 0x199c2fe80650dbe) (w 0x10e2cc83ad0daa 0x28c24c861d0b1d 0x1a341d6804308fa 0x160c021c3310b32)) (q (w 0xcc623e89b880cb 0x19741d6c4cd0b35 0x1b7c36a83ed8cca 0x194016872f0d32) (w 0x1b1c24c89cf0dae 0x19636e8331066a 0x1b1c43c85850dad 0x1a9c2048b370daa))) (q (q (w 0xfa402186dd071e 0x58a021c0650982 0x2cc2a040658786 0x11fc24085c88167) (w 0xcc60ba86d882c7 0x1b621c7c5810059 0x1d43a043c38086 0x1d43ba43f18d62)) (q (w 0x37c021447f8d8a 0x13c629a85868903 0xd222fc22d08bd 0x1744ec403580fe) (w 0x144e318837b0c26 0x270c126820f0c25 0x15ae1b387dc8aab 0x2762228c0c308a2)))) (q (q (q (w 0x1144309805d0ad6 0x160c01685550366 0x2a92228c5130f36 0x1556126851380da) (w 0x56c036845113b5 0x1408986a30b56 0x1b1205ec4e5017a 0x5a40b2878b15b2)) (q (w 0x49c05e86fd02c2 0x2f4318879a817b 0x2c140178402817b 0x1cb4290402f811e) (w 0x198414d8333099a 0x1efc32687810242 0x1e542c28b210aaa 0xb40eb822d060a))) (q (q (w 0x1b140b8824f0b06 0x9143cd81e50116 0x23e12281f11446 0x147c1cf846707bd) (w 0x1f743df83670cc2 0x6cc0e1879b099a 0x1b142c1802d011e 0x28fa047c1e50116)) (q (w 0x8540b885b507f2 0x29a436285510aa6 0x9ac143808b0a7a 0xc743a789db03a6) (w 0x1c8c3ca8767151a 0x13342728005011e 0x181405e8583005a 0x199c34986790b22)))))) (q (q (q (q (q (w 0x93c4d441658b32 0x27a40b886fd0c9a 0x1e5c036808b0d8a 0x16442e085850f02) (w 0xa0c53441d7863e 0x5940eb821f13b6 0x596002808f09ca 0x75c2c2837b0805)) (q (w 0x5943cd8009011e 0xc741728b5883e3 0x140b2879b03e2 0xc020b2c0bd0012) (w 0x87a0f8c289050e 0xc741548a6903ae 0x2f4047816503e2 0xbe0178612817b))) (q (q (w 0x27640b2c39f0a3d 0x1f743df83670cc2 0xf920ebc79b099a 0x75c1bd84f71472) (w 0xbc046824d0366 0x16142c1802d099e 0xc0a017c08f017a 0x209c3c0408f81de)) (q (w 0x1efc330851e817b 0x13343c083a503af 0x1e6c2c1802d0b0a 0x184a0f8c02f0eea) (w 0x2f2043c0870106 0x16143ba806d07ea 0x584263869685cb 0x1dd403680bd07d2)))) (q (q (q (w 0x18f4016437b8b0a 0x1d9c1b7836b07bf 0x6c06c87230f2a 0xe943df882507b2) (w 0x121c2e4436b8eea 0x168c30b836b077a 0xe1c00d81210b26 0x20942d583d902b6)) (q (w 0x2f43df86a30f4e 0xe9439187950ece 0xdec05587750f02 0x161417286c5010e) (w 0x1334416401b80da 0x193c3cd802d010f 0x7dc2c184cf0482 0x2bda00dc01b005e))) (q (q (w 0x58456c84ad0146 0x170c25783db073a 0xb9603f8aa4817b 0xb943b488390ea1) (w 0x5c40b686a686d7 0xdbe09187b682e3 0x1c921bdc0831209 0xabc5ab438782d2)) (q (w 0x8d43ff439d8766 0xb21ecc92904ea 0x152401643f98846 0x114629a85628847) (w 0xa3a233c535099d 0x14d4214428f8a6a 0x107e20f802c8853 0xb2213c4270059))))) (q (q (q (q (w 0x14d446a44cf8ab6 0x152629a899a89ef 0x195a2a9c53512b9 0x14d44ab45558a6a) (w 0x158e394802c8ab7 0x1a622b5c8c90059 0x14d441045718a6a 0x160e29a89cc8b03)) (q (w 0x25ca2c3c5351389 0x14d452845b58a6a 0x183e29a8a0a8beb 0x27ca309c535142d) (w 0x14d4548461f8a6a 0x7ae29a81ea8c63 0xb231bc5351571 0x14d408c455f8abe))) (q (q (w 0x14fe29a853e8233 0x39a142c2850059 0x14d404e40e78a6a 0x28e051802c813b) (w 0x1c8224bc535092d 0x14d447b463d8a6a 0x194e29a8a328c93 0x1eea32bc53512f9)) (q (w 0x14d451246598a6a 0x1a2e29a88ce8cb7 0x296234cc83b0059 0x1a2401646a98a6a) (w 0x31629a80c48d13 0x192356c5350e5d 0x2f401640658a6a 0xb65a0802c817b)))) (q (q (q (w 0x1a4a29acb0f15ed 0x298421446c39052 0x13d627a87768d8f 0x13da364ca9f162d) (w 0x98c00546cd8842 0x9d42d346d384ca 0x1b7604387708db7 0x19844688a9d0a41)) (q (w 0x194c49245218f7e 0x1b8e4bf82c28dc3 0x1d6a373c7dd0df1 0x4f40a546ed8fba) (w 0x140c52f40bb8176 0x14c451e852e827b 0x1bd629f844c8ddf 0x1bee3ad8b470e79))) (q (q (w 0xcc238fc3fb1055 0x1d420becaa102fa 0x24ea198c75510ba 0x59c374472184ea) (w 0x5843a48ada8e4b 0x88419d47258e4a 0x1a6e392869a8677 0xe44e780d10985)) (q (w 0x186e1d2861a8987 0x2cda34dc69b1601 0x24644d147258e92 0x1a6c2f247298d36) (w 0x1a6c19445e58e7a 0xca639289190d62 0xf5c397c3670a91 0x22c447e83f107ea))))))) (q (q (q (q (q (q (w 0x13143588499093e 0x131239ac7490e4a 0x188439a47399162 0x286c4c147358d46) (w 0xbac173834b0666 0x2cac1308537069a 0x6040c186cf0d62 0x1efc2fe86610e6a)) (q (w 0x1cfc38187470b32 0x232c29946cf8d36 0x197c4b5866705b2 0xfa4196465f8b32) (w 0x1c9435886ad0982 0x1d04367869b0e92 0x1ab635186210b56 0x604130869b0cbd))) (q (q (w 0x102435883e9098a 0x1d243568405139e 0x143e36786ad0a1e 0xcb62db88450659) (w 0x1d2400f852713a1 0x1c94358873d0d36 0x1d0c4bf87bc803f 0x1fb44e7849906e2)) (q (w 0x26dc2fe855f0b6e 0x143c34d874904c2 0x1cf400f87250d62 0xfd434d8574803f) (w 0x149e3a087250d62 0x149a32fc4990145 0x1ce200fc73d003e 0x7c3a483290302)))) (q (q (q (w 0x201439283f08653 0x149e194873d0d36 0x149c3a1850f071d 0x60432f84c48a4f) (w 0x149c2db85fd0e52 0x1cf4194801f0a1e 0xca60c084c4803f 0x7e28781e1003d)) (q (w 0x1e6a293c55b0dc1 0x176a356c75f0fe6 0x82c56846cf80e6 0x1c962df89708dc3) (w 0x1ca61608acd057d 0x1cd641b8173001d 0x1dda39fc3d9123d 0x1d2a0b4c6f102d2))) (q (q (w 0x4b4382474d810e 0x364486475d8252 0x178e2f1878a8ecb 0x1e023b3c2e10691) (w 0x23bc37b4773874a 0x276237bc1610302 0x284c274871906ce 0x3ec3b78813109e)) (q (w 0x14742448487073e 0x11c41008a9303fa 0x108c20984270d3e 0x1944423884304d6) (w 0x1a4c33288150d3a 0x1d8c38b84e309ba 0x23c16b44278246 0x194409e81b31596))))) (q (q (q (q (w 0x109c40a826b0d26 0x6a41938aa90f2e 0x1d6409181ad035e 0x24da047cab70ef6) (w 0x1e5c1b184cd0e5e 0x7843498651156e 0x6a40d68aa9011e 0x6cc27c408f835e)) (q (w 0x137c26e807f0476 0xd8c1d3876e86c7 0x3ec12b87bf107a 0x137c26e808f103a) (w 0x137426f83a6811f 0x12ac23e84c886c7 0xb0c2518155030a 0x19941f48829108e))) (q (q (w 0x29c43bd84e10d26 0x1d240d481af035a 0x1dbc55b89d71322 0x6b40d781a906c6) (w 0x137c04784f90366 0x137c26e89b109ba 0x2adc4eb86e286c7 0x1d240d681af0352)) (q (w 0xb6443889d6874f 0x109e0d681a9035e 0x1fd41b186710edd 0x209442d877b0f1e) (w 0xd9c34987bf0ca2 0x2adc3cb86c3074e 0x10240514363811e 0x131c2628023007a)))) (q (q (q (w 0x128c22786f7021e 0x17f4180835f01b2 0x6a42138ab70b32 0x247a180c08f035e) (w 0x1d6409188110466 0x109c3bd830103c2 0x23c2cc85fd06c6 0x29f427c878e8603)) (q (w 0x137c26e83010c3e 0x6b40d781a9084e 0x1a4c34283630366 0x23e0478ab70f2e) (w 0x34a0d4c2d90a71 0x1e5c3ac81ad864e 0x23c1c781af956e 0x1dea047c08f0b0a))) (q (q (w 0x3cc3544301871e 0xd8e38f854686bf 0x2b1a1d3c08f143d 0x1c5c26a83691202) (w 0x97c04787850ec6 0x26e42418300884f 0x1d64193808f0f0a 0x97c1f741af835e)) (q (w 0x16f442e871d1206 0x1e143b1871709aa 0xc062cc8667011e 0x25ac29781e312b5) (w 0x13542138ac70c9a 0x199c48087630e2e 0x265c04787850b32 0xc043b787f503c2)))))) (q (q (q (q (q (w 0x18a43468ab70f2e 0x23c3c28a530b32 0x1b3a047c3a7035e 0x36448841af84b2) (w 0x5d441b41e380da 0xc06405808504b3 0xe9e2a2872b0cb5 0xfbe04287f107c1)) (q (w 0x214365816d0f4d 0x30406c83e700da 0x14c2213c0ef0a76 0x15cc40544a387d2) (w 0x3643d3808f02c2 0xf6a26ac06d084e 0x289c26ec161028e 0x10f42138055009a))) (q (q (w 0x1ed226ac4d50872 0x2c6412282d9049e 0x65c048817109bf 0x36403684d511e2) (w 0x109c077853b0182 0x135603987a6884f 0x2392213c42707cd 0x1acc42c84e18246)) (q (w 0xb9c1a644e38d72 0x1ec2fe888f0462 0x1664129819f0a4a 0x138c0f084cd0f4e) (w 0x3c36083b30d72 0xe7c35e86b50d4e 0x1a22118c41309aa 0x94e272865b11da)))) (q (q (q (w 0x221212ac2550f5d 0xc7c32b86c505de 0x1a9c27181e1063a 0x6cc16682550596) (w 0xecc02f805d04a6 0xe7c209823111a6 0x3bc21383e502e2 0x8c606c80c10a76)) (q (w 0x1acc12ac4e10f79 0x1ae4326831f063a 0x62421e813a85cf 0x2bcc23e8a75029a) (w 0x23c209847108d6 0x1c431340ff81fe 0xd340ae815905d6 0xc8c2c886050b82))) (q (q (w 0x1c3c3bc86d70ea6 0xc7c18e80ff0ec2 0x5c4326407182e2 0xb9c1f2805300e2) (w 0x924127824d059a 0x17ac1d9805f00ba 0x8c407d80c10a76 0x109c1cf80ef02e2)) (q (w 0x242038c0d90826 0x164478819709be 0x3640b8807100da 0x109c077853b0182) (w 0x17ac16480fa80e3 0x191c060853b05b2 0x30406c86cb02da 0x128207fc0ef0a76))))) (q (q (q (q (w 0xb220a6c161098e 0x93420480fb0942 0xb2c16c80ef07ca 0x17c07f8071010a) (w 0x28c207fc42701fe 0x27d4040857d0a02 0x1a4c33386790a82 0xb4407d826b0b32)) (q (w 0x14ec209824d04a6 0x5b621d841f07d2 0x1e2c3c385030cb1 0x6cc49f857d0102) (w 0x65c1d381ea832f 0x119c21d853b02da 0x10243f88407083e 0x1c404280ff07ca))) (q (q (w 0x1c6047842700be 0x2c620b6caf30bd1 0x30429d80ff00e2 0x15402684dc80e3) (w 0x14c02e814681ff 0x1ddc12a8754832f 0x9260c081968463 0xf9a129c08f07dd)) (q (w 0x228a168c7a700da 0x111c03842e782fe 0x1cc58a896a80e3 0x1b021d3c40904ae) (w 0x17221f7c6b1168e 0x1c3c3bc875304da 0x16ac241848f0ec2 0x1a8c3ea8433163a)))) (q (q (q (w 0x191c1f2426d8a8e 0x20dc0ba815c880f 0x30406c806d004a 0x111c35185ab07ce) (w 0x1f7c2bc86c4884f 0xfbc266813d0a02 0x6ec3498651035e 0x16442f681bb107e)) (q (w 0x1e1c0b984d4835f 0x1c9c3d341738d82 0x73c0b981af0d36 0xc12989d901f6) (w 0x1c420980d9084e 0xfe4233841d088e 0xcfc126417388ee 0x1d0c12a873c884f))) (q (q (w 0x1e04170849288ef 0x91c2c8449384aa 0x91e23b84931302 0x75223bc33f13b5) (w 0x2acc2bd41d5839e 0x70c4a181eb0016 0x23c01581d506ea 0x7542e1816c83ab)) (q (w 0x2141f3805d05ce 0xac07a894b0822 0x1a2c03880d913f2 0x10f41b084670182) (w 0x5cc22385490872 0x5840cb85c28057 0x756046842682db 0x109e42c82e710a9))))))))) (q (q (q (q (q (q (q (q (w 0x51c0cb804d07cd 0x11b41ec8a0c809b 0x134579816902be 0x57e21381610d36) (w 0x190c0af805511bd 0x75407d86a30b56 0x104c06c800301ea 0x152421c843d0182)) (q (w 0x1c40158173088e 0x1a4c13a8a2c82bf 0x5a62fd8709099a 0x1c120cbc0ed0941) (w 0x57c1db892702d2 0x15241b080c10826 0xac3278173088e 0xb420afc07108ce))) (q (q (w 0x15241b083b701b2 0x9620b4c173088e 0x5a60608169032e 0x1bc44778a3b0f71) (w 0x1a342fe887708d6 0xe7c35186430b32 0xfa443b84ba832f 0x18ec432819707c2)) (q (w 0x1e9c03685e90b32 0x14042be8b14832f 0x19ac1f781010586 0x65c173804d0e4e) (w 0x17a43d3811300e6 0x1a4c2f686511422 0xdd407a80fb0b22 0x193c0af81690006)))) (q (q (q (w 0x119c21e84390056 0x104c06c85490d16 0x5cc22380710182 0x101a026c1e10057) (w 0x11dc07d415f81b2 0x1e9c2d5806d10b2 0x8c20b4c0030d46 0xefc1cf838504da)) (q (w 0x1394209808d13b2 0x107c1f487f102d2 0x244c42c4169811e 0x57c3f8816901f6) (w 0x107c0b980d9009a 0x23c03884470056 0x107c3f8880a809b 0x57e047804d0056))) (q (q (w 0xebc02984b706c9 0x57c405808504a6 0x3d4223802b083e 0x1340b080c10006) (w 0x5ba026c08f00e2 0x100a029c73501da 0x36402987a700da 0x1340b984470182)) (q (w 0xac20f808900a7 0x7843844089811e 0x364044871110be 0xac02681730182) (w 0x1fc422383e4809b 0x23c015841f00a6 0xac01283008057 0x3a015c04d0182))))) (q (q (q (q (w 0x1b4012808b09fa 0xf92026c0c101b2 0x1342018053846e 0x136047802b088e) (w 0xeda029c08f00a5 0x1c9a044c3e10c72 0x20bc3d3834f035e 0x1f94262816101f6)) (q (w 0x100420f8439076e 0x2241f484090276 0x226047841300a6 0x9407a88c70121) (w 0x30406c804d0112 0x96015844700e2 0x58407d83a70f4d 0x23c09d8439098a))) (q (q (w 0x9422380d91096 0x212a026c02b00e2 0x1312044c025088e 0x107c21c86570202) (w 0x134044813b083a 0x9400180f50056 0x13604780c100e2 0x3fc1ed824907cd)) (q (w 0x7ac1ba82468113 0x22426281010af6 0x107c21e843b08ce 0x1014204813b0dfe) (w 0x14c1f2839f00be 0x3d4026808d13b2 0x111c01580250006 0x30420980d900e2)))) (q (q (q (w 0x276c07d4025811e 0x14c432084a48057 0x940bb404d87fe 0x1c6012844880a7) (w 0x28a044c4d10845 0x8bc3d640918852 0x3fe0478b368183 0x4061b0849d0121)) (q (w 0x22e20afc08f06c9 0x23c09d4169811e 0x5be04787ea8277 0x2a006c08f0019) (w 0x23c003400b811e 0x5ce04782ae800f 0x1bfa0cbc08f0815 0x23c4fd41af811e))) (q (q (w 0x8c604786a483ab 0x2a5a11bc08f1625 0x23c1424247811e 0x9b604788ba8493) (w 0x2592142c08f139d 0x23c4af42af811e 0xd3e04789a885a3 0x1fc210ec08f0439)) (q (w 0x23c1084365811e 0xe9e0478a728423 0x1fb21dbc08f10fd 0x23c29a43bf811e) (w 0xfbe04784ac87b3 0x1b4a1cec08f0739 0x23c2614401811e 0x23e0478738880b)))))) (q (q (q (q (q (w 0x221432684371589 0x25aa203c9151372 0xd440eb42bd857a 0x9440341d786aa) (w 0x4840ad4351922e 0x36c06e435580f2 0x65c26040dd83ae 0x13a449e85408817)) (q (w 0x109e3e1815a8847 0x1b438085eb121d 0x11ae07f8170886f 0x11de250846d895e) (w 0x562065c4210195 0x14dc3aa4493906a 0xd0c1b1449d8d76 0x3c447f436383ae))) (q (q (w 0x12de5a182c8895b 0x142427483890ad9 0x6a60d488848987 0x12cc0b183890969) (w 0x16ec0ac44b383ae 0x7cc08544d18582 0x7ce06481810b8a 0xf7a26ac0e90899)) (q (w 0x60404744dd81d2 0xf41cd84c689bf 0x223a01ec5c503e6 0x75c00041f383ae) (w 0xe6e0eb85a08003 0xd62270c1d70b45 0x75c306435983ae 0x13f60eb85c889c7)))) (q (q (q (w 0x171a284c1d70c21 0x75c2c9451d83ae 0x14d60eb85968a63 0x258a29cc1d70d1d) (w 0x75c2ea456d83ae 0x15e60eb8ac68ae7 0x2b722c9c1d715cd 0x75c139459783ae)) (q (w 0x16860eb8ad484e7 0x2c0a13fc1d704fd 0x75c28545a383ae 0x16ee0eb88a68a17) (w 0xc3a00cc1d70031 0x75c4e4430f83ae 0x17260eb89be8b8f 0x295a231c1d708c5))) (q (q (w 0x75c38f45d583ae 0x18460eb8b2a8c1b 0x182210dc1d70435 0x75c313460983ae) (w 0x189e0eb88c48c3f 0x58a31cc1d7165d 0x2c9c1a5416383ae 0x16ac30285dd02b6)) (q (w 0x1d520ebc6a30b22 0x24c2320c5e913ce 0x212407d46479272 0x191e30e86470cb3) (w 0x170c1ed88c7095d 0xfbc25746478c8e 0xfbe0b085c307b6 0x18741f7808d0cb1))))) (q (q (q (q (w 0x82c1348a428cb3 0x214c0e48a45138e 0x192632482688cb7 0x1b9c37681150d39) (w 0x82c3248a430366 0x2b42324c36703ee 0x192403081e50c32 0x119c1d989d90cb6)) (q (w 0x18741f787a3071e 0x22fa30cc6470cb2 0x20432046498cb2 0x11ec21fc0d9087e) (w 0x10241b2841d078a 0xc32487a907c6 0xfbc1c783b30012 0xf1630c86470cb2))) (q (q (w 0x107423d843f0899 0x1f940af83b30006 0xf143e08a370f52 0x191c1f786590c32) (w 0x20424e43c58766 0x10741df83650b06 0x5cc012853f0392 0x2343d483e3073a)) (q (w 0xf141c783b30006 0x5de0bb839c87df 0xc0bb80250231 0x2143864025871e) (w 0xd44012411980da 0x962c283c507de 0x276a0bbcad907b5 0xecc3f2800300b6)))) (q (q (q (w 0x20ba1e2c025011a 0xecc1f183ef87d2 0x4ea21fc24f011a 0xf8c3d4826d110e) (w 0x1c9224ec3b3011a 0x27c23e81610a8e 0x1074208839d08f6 0x1441f183e90f52)) (q (w 0x69c0f3860f03d2 0x290c2c8860503a6 0x127421f800313b6 0x1f941ba83c5071e) (w 0x146012808d0766 0x19341a482611629 0xc9c2c8860503d3 0x1441b2880b0dda))) (q (q (w 0x74c0f381a70c1e 0x127421f8a430366 0xd9c00183c5071e 0x1f941ba83e313b2) (w 0x146012808d0766 0x74e39e85750d61 0x1cf437483870e89 0x82c111806083cf)) (q (w 0xecc24a888680c3 0x82c09d83e28417 0x160c356420b8766 0x10442c281d30d2a) (w 0x17743d483e307d2 0xecc3f2838f0b22 0x95c105880b004a 0x1d520e9c05101f6))))))) (q (q (q (q (q (q (w 0x151a105c6f31292 0x1664346820b0b86 0x11f413683e307d2 0xecc2c2847b073a) (w 0xf8c20e83648417 0x82e10581d30766 0x82c1ae837104a5 0x19aa0e9c1d30766)) (q (w 0x202404281190182 0x119c0e785910bba 0x3ec01280030b0a 0xe3c0e9806d00a2) (w 0x16ac128844c810b 0x44c1e040c18d46 0x4cc2c885ad025a 0x14407d8025010a))) (q (q (w 0x14145b787dc8233 0x1c1c37d81bb09c2 0x3840e7c7210eb6 0x19440ad80130232) (w 0x1a8c34985e90b56 0x44c02083cd071e 0x214099805101f6 0x9dc1624119804a)) (q (w 0x1d6c03d81bb039e 0x16442f6873f123e 0x73a0e9c6930ca2 0x19440e980e101c6) (w 0x46434d838f0d26 0x3ec0128041079a 0x214099811300a2 0xecc04280550fca)))) (q (q (q (w 0xccc176859c804b 0x17f44cc864d12d6 0xaec2f440518b32 0x14c42ce4055902a) (w 0x44617e8110810b 0x46607782f90215 0x25aa0e7c1b30fb9 0xe4448541d385b2)) (q (w 0xd2c1a6859f0536 0x179a105c5fd0c76 0x206c3b342518656 0x1f43134253914a) (w 0x16ac1aa87a710be 0x36c1cd426d8d46 0x19c42ca83d681b7 0xe2429881628577))) (q (q (w 0x11a41e983d5002e 0x3920b1c355023a 0x20143de807d0a6a 0x120c4dd40e586aa) (w 0xdc628585908657 0xe1e076803115dd 0xeea1cec80f0d2d 0xece2b2880f0916)) (q (w 0x18521e0c54b0b15 0x156c32f43c58a6a 0x165c48f43d5850a 0x35c450844c87af) (w 0x10460d982c481af 0x6e42ce85a107ad 0x8ec0ff81f9036a 0x6d62c885dd0472))))) (q (q (q (q (w 0x27a0fcc0ed1409 0x19d2053c0a7078e 0x19c0af800706f2 0xa405041ff80d2) (w 0xf5e0b0855c86f3 0x202c26485b10509 0xde21ebc16107ae 0x5c426482850066)) (q (w 0xce0b083d70942 0x1324142814103f1 0x42406881fe8283 0x202c0188387021e) (w 0xcc0a680ed0282 0xc406b403382c2 0xcc25783db01da 0x1e1a018c00502c2))) (q (q (w 0x84227403382ea 0x7b410e40218046 0xa32011c24b049a 0x131424c82850122) (w 0xc400280d10276 0x58423680ed0212 0x11b407680d70042 0x35e010800502c2)) (q (w 0x11e421481e10175 0x181c0028003155a 0x7b40038221078e 0x57c0538387021e) (w 0x42406880290b62 0x170c250802101da 0x35c0b0880b0062 0x16c4303815f0202)))) (q (q (q (w 0x4240688365000a 0x1284010816101da 0xc406b880b0b86 0x52c18f80d28007) (w 0x170c0b08063025a 0x4a423d40059016 0x2cb43ed4007884a 0x13dc2bd8501020a)) (q (w 0x161c19d80050d2e 0xb9c24d814b019e 0x1c12c8063025a 0x12840018161071e) (w 0x3ea003c80b0b86 0xdec14e8345036a 0x5440fb858d0db6 0x20543ec868d02a6))) (q (q (w 0x1e0c19382750b32 0x202c33785c30e26 0x86001825902ea 0x1a6c07784750899) (w 0x1a64250847d0042 0x9640968007004a 0x5ca010c5c30006 0x8407480c91396)) (q (w 0x202c2e184a1000e 0x52c067833a800f 0x11cc010c06305ce 0xe4050809f0726) (w 0x1641d8849b02be 0x170c250816100c6 0xe42e240299016 0xa8c09c403182e6)))))) (q (q (q (q (q (w 0x109456780310292 0x58401482590192 0x202c2e184a10006 0x4b409482588053) (w 0xc2e180070052 0x1c24c89fe800f 0x12bc1ec83da8053 0xfa003c0070052)) (q (w 0xa605080a503de 0xc604783d50989 0x214201fc0ff095d 0x59c37540599532) (w 0x1874445869b00b2 0x16600380ff017a 0x23e42883410db5 0xf6c00381610061))) (q (q (w 0x344173405980b2 0x103c1f484b4814f 0xd9c02c8213000e 0x35e20f84488177) (w 0x36421c8a63011d 0x35c0b0844f0892 0x90c07d40ed81a2 0x24ac319824f0203)) (q (w 0x51c18f8a9b00b6 0x4162cc85fd009e 0x77419181b904e5 0xee41a380fb09b2) (w 0x4a6020824f0802 0x4a404f806d15d5 0x58408280cf01fa 0x18c207866f0942)))) (q (q (q (w 0x16642fe880b0b86 0x6cc2d386a30c42 0x36434b82e10586 0xfa42c885ed0d36) (w 0x2acc52641058426 0x26ba04dc4010136 0x27c07e81470226 0x12840b080830136)) (q (w 0x202c2e180630426 0x26c01a80fa8137 0x1a8c2d58643020a 0x12844d28213081e) (w 0x364337800304b2 0x11240488413089e 0x3b400380bb00b2 0x170c001825900c6))) (q (q (w 0x269434d866f1016 0xd602c84a10176 0x2ec01a80e9089d 0x22201ac0590942) (w 0x1a6a02cc41f099e 0x9ac02c88510232 0x3440b0832706de 0x19942f981230b86)) (q (w 0x216a02cc4a106a2 0x18ac0d984610712 0xa640fb89750486 0xd1440a869d0fce) (w 0x16cc045824f0686 0x2c943d980fb0a66 0x1a0432880590d2e 0x48c2cc86930cce))))) (q (q (q (q (w 0xcc0ba87130f06 0x3dc1b2842b06a2 0x1284405866f081e 0x16601a83e9000e) (w 0x10240b884df07b5 0x22da01ac03500b2 0x1324142805380a6 0x58440583db00b3)) (q (w 0x2460b383ba8113 0x13240298285017a 0x3ea04dc03502c2 0x22c294409f8116) (w 0x216c0d980350112 0x194404583e506ce 0x1a5c01a80890d26 0x1a1a045c09b0066))) (q (q (w 0xa4434d40bb817e 0x32408582d90176 0xc0b0830101d2 0x19442c885ed0b86) (w 0x3ec01986970d26 0x6ec3f783de81db 0x2ec085869b05b2 0xc0b080e90192)) (q (w 0xc4434340bb81f6 0x93c3f9869b01de 0x2ec12c8063014a 0x17b404580fb01da) (w 0x19942c885f30bba 0xd4044800302c2 0x1c207866f0b86 0x1282045c09b0066)))) (q (q (q (w 0xd4044808b007e 0x22601a8134807f 0x22433781ad0d2d 0x28454d80208117) (w 0xe0c1cb809b8152 0xd40b080bb889e 0x96403180070146 0xc01f847709ba)) (q (w 0x3b6405808b017a 0x100403685db01f5 0x3f405480a1049e 0x26ba082c063019e) (w 0x1a8c321840f0826 0x2a6c0508039124a 0x1a6c08281470226 0x96403180ed01de))) (q (q (w 0x58440582130066 0x28c05e80350006 0x11dc04584dd000e 0x22c05184c9007e) (w 0xd40038161007e 0x22e5748544807f 0x12840b089230072 0x2f623e880b0b86)) (q (w 0x28c05e84dd04b1 0x58426384a10006 0x2f42b88496817b 0xb6436d869a81db) (w 0x39c2bf80d901de 0xe42a485c50d5e 0x2f407686bf0756 0x128440585c30006)))))))) (q (q (q (q (q (q (w 0x15fa05ec161098e 0x1b6c16c86571482 0x39c06c80ef0d36 0x272c32940ed8006) (w 0x3a406487ab089a 0x128440585c301da 0x57c0618b3281db 0x3a406487ab089a)) (q (w 0xd9c4a285768233 0x4a6226844f0d16 0x15ec02782b10675 0x1944094810301fa) (w 0x248c05284cd0d26 0x46412c830100c6 0x170c00180ed0ae2 0x2f425080331016))) (q (q (w 0xfc0b084c70cde 0x57a076c007006a 0x28d411280d10132 0xcec010800b029e) (w 0x248c05280370072 0x58412c830100c6 0x8640585c30942 0xb9c19d8a9b0149)) (q (w 0x1a6a04cc063009e 0x2ec0b080ef020a 0x96401080630132 0x2f4076802d09ba) (w 0x202c2e180070006 0x131c25080330cde 0x8601f8161006a 0x1132016c0630135)))) (q (q (q (w 0x1c20780e90732 0x8414283510426 0x214434d403388fa 0x272c0198118807f) (w 0xce06480e902c2 0x584019803d1015 0x3a422580e90006 0x15fc4f185808067)) (q (w 0xf607789a505f2 0xe742da89b3007d 0xc9c23e840f0246 0x1c1a880a30cde) (w 0x10a201fc0890042 0x3640a7844d01a2 0x584428808f063e 0x18c337869b0246))) (q (q (w 0x170c001803304b2 0x1c207803f1016 0xaa404c408f8112 0x10a4068810b009e) (w 0x1c0b080ef089a 0x96440585c3006a 0xfc00180330112 0x18b406b408f811e)) (q (w 0x57c11583ca8133 0xac4154810b0132 0xdc01c82210016 0x13c54d80a1014a) (w 0xd40b0814702da 0xcc12c8063000e 0x22440585c30006 0xb2047c08f007e))))) (q (q (q (q (w 0x1c01a816101fa 0x202c001803304b2 0x2242e1808f007e 0x2a40f6810e805b) (w 0x2bf40524099806e 0x264005833b0452 0xb4227837702be 0x18c010803502c2)) (q (w 0x202c001803304b2 0x23c06880cf007e 0x2cd2010c0890b86 0xe4005815f044a) (w 0x2a6c05080a5006e 0x33c0688021155a 0x964031803f011e 0x58404485c31016))) (q (q (w 0xcc01a80070006 0x860f0800788ee 0xb606783370289 0x161407784290899) (w 0x8340a280d113fa 0xce408682590256 0xc0b081ab00ce 0x202c2e184a1000e)) (q (w 0xbd44fe40338042 0xd60b08007005a 0x8406988e30d2d 0xd8422880330016) (w 0x34450840398042 0x170c25085f508a2 0x44423e839c807f 0x128401b81611422)))) (q (q (q (w 0x120c47540679016 0x14407840f0aa6 0x1601085650a9a 0x1a5c17e85170af9) (w 0x57c2cc8681000a 0xfc03380d10286 0xd418f82f50072 0x2c00480211016)) (q (w 0x12842e1812b005a 0x160198161000e 0x21f4050824f07dd 0x2c01b800500ae) (w 0x1c0b0812b005a 0xcc40585c30942 0x3401b8108800b 0x49c07480c9005a))) (q (q (w 0xc0b0800504b2 0x202c2e184a1000e 0xa1c06540058066 0x272c01b815f001a) (w 0x171409380e90192 0x14031806904b2 0x12842e1880b0066 0xe003800302c2)) (q (w 0x5da002ca4b0061 0xc0b0847709be 0x18843218aaa800f 0xf640bd89770d46) (w 0x13141f4847d07b6 0xc0b08477098e 0x5842638005000e 0x95c1b840038006)))))) (q (q (q (q (q (w 0x17a442b869e800b 0x2e1ee8448800f 0x1f72010c11d0bd1 0x1492016c015002e) (w 0x4c2018c0470092 0x82407d403381b2 0xde1938a7a806b 0x3ea01cc3230695)) (q (w 0xc40ad403f9672 0x11e31c8a7a8063 0x174202bc62309f9 0x1a60df80678736) (w 0x23e2044c7c50eed 0x21743b8408f813a 0x26e1fd87d48133 0x27635c85370ea5))) (q (q (w 0x8f2050c39b13a9 0x179a052c18f031a 0xc9c20340a98046 0x1d1c381873d0177) (w 0x3262e78728817b 0x2a60e482510151 0x32e2a383cf08dd 0x56c06c806d0151)) (q (w 0x2a635185ab0bd2 0x16ac0ad84830195 0xbbc1e140cb8d46 0x34607f86b2819f) (w 0x106a06bc0d90e65 0x67c21780018002 0x1f41d28a930956 0xc2a074c123145e)))) (q (q (q (w 0x17cc3d8836f05b2 0x94a076c7bd0b72 0x35c07640fd864e 0x1d0206bc123064e) (w 0x3b63a88775157e 0x20e4081c0d701f5 0x3ec0b180a8820b 0x20342a385ab0c42)) (q (w 0x1d541f9885d0d46 0x1d5c38387510ebe 0x2a407d41098ea6 0x72437a410d85ca) (w 0x203450480fb01de 0x1e043bb83f310ba 0x48c1b541118ed2 0x2b7c44641038206))) (q (q (w 0x42408181108253 0x4261f987d68207 0x1672088c7510eaa 0xc84022825f0b2e) (w 0x1724517885f0646 0x1d3c13a88150fa6 0x4b609187950e46 0x464214843d009d)) (q (w 0x13e0bf844d0aa6 0x48c35186430195 0x1dd407e87408197 0x44409180cb01fb) (w 0x97c2e341198206 0x38c517869500f2 0x9d412984d10646 0x16fc38987830f16))))) (q (q (q (q (w 0x48c08c876b0e8a 0x13a088c1030222 0x1ae423e80d9063e 0x28242d3888504ce) (w 0xb8430282610a8e 0x1a541f9885d04ea 0x1e043bb87430b22 0x40c08887690ea6)) (q (w 0x14f4265808e809f 0xadc4d3826d01f6 0x2102081c10d023a 0x1407d808f133e) (w 0x266408180d902aa 0x1814448810d0a9a 0x1d443af85910cca 0x432081c7570e0e))) (q (q (w 0x3fc4bd41118246 0x22b445e80a901f6 0x48c2c88a2f0c0a 0x2a602781030222) (w 0x1f344dd84690bd1 0x185c286852b0b2e 0xcbc4ad856f0b3a 0x97c34083550a9a)) (q (w 0x22142d5862104b6 0x260435186950b32 0x1c1c3a8875f0e7a 0x143c1d941038eae) (w 0x48c096832710a2 0x139402780a90206 0x2a4081812301fa 0xc9c456404f89ca)))) (q (q (q (w 0x164430287530153 0x40e55f874281fb 0x1e042c8860501fa 0x1cda027c04f0ea6) (w 0x13a08cc26107fe 0x1814054404f86a2 0xc02740a98b22 0xfcc1058532809f)) (q (w 0x1dd4088875e825b 0x172c4ba80508263 0x147c4cc81b10c96 0x150c0918757074a) (w 0x164430284e5021a 0x4340828750821b 0x13c33281310cba 0x38c03340fd81fa))) (q (q (w 0x67c14b85a70e52 0x19ec1d2825b04be 0x1cf44c086950ece 0x17b430287570ebe) (w 0x150c2c885c106aa 0x150c07486650cba 0x190c2c885c106aa 0x19e332865d0d46)) (q (w 0x18143a981030f01 0x3b2074c0fd0b22 0x164430280e900ce 0xd4402784e501fa) (w 0x9f 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34457485285838776661262342),(1,33),(2,450385803542265870),(3,50583642046490),(5,115462748364943),(6,98967590600851),(7,657604719695413264),(12,124836680667673518697365536),(13,1116995523670302840),(14,7261360160768999016160686343028808),(15,123707273224246),(16,50029926727699),(17,833264898855452814),(18,14698537099),(19,127008760782983),(20,515043508537341656271311437958),(21,8486322022506594091054),(22,63228830932999),(23,9150517408498885935224),(24,1288083371645321227),(25,129361814477344714772398103),(26,102815948431406),(27,32439284269081),(28,1441184319573172256),(29,175925820325917),(30,9187316318853630410867),(31,1117019716348600366),(33,15100739608),(35,2028481148842970291074770065948697),(38,436899194855489553),(39,1117019715812147232),(40,14315218391732326776864),(41,1695945),(42,2213875032562933694490),(43,1526775254897754184),(44,1013424279260496029),(48,61057284826165919385501835),(50,9187473959137796292723),(52,252553672137058329290067755014),(53,4462635249165255837419295248351370),(56,13893157015),(64,1117019163707097185),(66,247603725516224686323537100806),(67,7718363178),(68,1008926175781453851),(69,136904634335324),(71,74961924229784845294100595),(72,136349911769121),(75,6789090952341408063631),(76,8486430071511235362848),(77,53332220125216),(78,119859250856026),(79,113809185431598),(80,247603725700723652258024210438),(81,121510666289266),(82,166029410197518),(83,66498779098929819039178891),(84,127005874413600),(89,13651108582383788711955),(90,136351925076023),(91,282280555164973319511150526504),(93,4427732043027353714720),(94,6863008516530483150880),(95,1466515),(96,14093123598),(98,950359589014364275),(100,421967084667289578646179748031015021772834),(101,436899196936085536),(103,83571004670009),(104,1013412181276311568),(105,8121114684),(106,465519862336850895076083253388),(107,8523220016998996467744),(109,14942015835837506338822),(110,1841990940970115082),(114,5800994475609989576861643159306258),(115,69521278336081311319507059),(118,96723216082074683948253216),(124,114363102224523),(125,1425454),(127,15100780689),(128,792727004046802990),(131,270246766115504150),(132,53332421500960),(136,8523219970818702794784),(140,1855549573439946769),(146,539769060099315557196938428422),(148,981897974974627899),(150,68462706006793751885177676274103238688),(151,707150362641645626),(155,119857237680263),(157,123709286916303),(158,1612355194770481190),(171,9150625516328473149574),(172,157232310468630),(173,157232310468622),(174,157232310435854),(175,14228750536),(177,3724613747799689189566023328769629919654445083),(178,24295071842),(180,1013423729303707798),(181,842273747645841542),(183,1117019716349132998),(185,121510733349021),(188,1666466566462398514),(190,8264952087524081336353),(197,80273610948643),(202,91819019944070),(203,123709286916241),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,50032745381907),(208,95117554827398),(209,99515601338502),(210,7708172338655016640902271632629811),(212,824191721117319194),(214,8121114683),(215,121510196502728),(226,1040455771018895529),(230,1040432681274515591),(231,91816939282502),(232,1035923583082487942),(233,12415533088),(234,810744701695393960),(235,265738769448304654),(240,1532018),(241,157240565883023),(242,96218677321870),(243,8264979114618597802038),(244,11807033199946923212832),(245,1117019716349190259),(248,9150620991290315456632),(249,30225064163442219831934982),(250,1117019716349010086),(259,10994520702001000833034),(264,6863013053119621095596),(269,7708226809830834939358811037048866),(271,103915594293390),(275,1116994972370288697),(280,842273747646120104),(281,3288653839),(283,8043591158639566749851),(291,98967590625448),(292,1013424829016227954),(298,3357676757270472687638),(302,819687569922146321),(316,13651113095329265180691),(317,11289668611578937106450),(318,896312544523829383),(319,34456525915544701768908806),(321,101167352160403),(325,1121499123834839191),(327,819754100241612915),(331,2312442301262406305528384630046738),(342,1121523862779265176),(343,1121498023584948377),(348,93469628833838),(349,100953349646032528306913294),(350,247724370401951767),(355,136351858450599),(356,3758481440),(359,828762946816860199),(360,810744151738220686),(369,11437526317883373985814),(376,126456119541907),(381,136905573703833),(383,409860005442093070),(391,2028389531003455768889838083981330),(404,123709823361177),(405,66528171794523),(406,1860030631870988305),(408,8265069188805604884512),(415,981898531509198990),(423,6973711529761297465501),(424,1892559),(425,2028471242300489109506482273075206),(426,1288079526508888075),(427,458769),(428,1805998431794724936),(429,981898531710288010),(431,837770147750010995),(433,247617327702780955207162798114),(436,15089887039197869785120),(438,1468216364308684806),(439,172629432950834),(441,136901882740917),(442,8486434621845811880075),(447,1040455772629557383),(448,127008761045127),(455,1794162),(467,98967590600871),(470,1630366293939675215),(475,1035951623313670344),(477,136349911769116),(479,123709823811791),(480,25503375420),(481,10201333784),(482,1472695771055865862),(484,68010231737543660301041803),(489,1504246261309063238),(492,123709756219537),(502,63228831555663),(504,927841588460568591),(508,14698569842),(512,810745251450986635),(513,981898531508961418),(514,68007981018575742270840969),(515,4427732043027420823584),(517,123709823811729),(520,1396207697397170198),(524,1522266157712302098),(529,916183833466578105988018880562),(531,252227969559511054),(534,6789226074074258546785),(539,927821796849270799),(544,8117553794013985955987),(546,10403102867),(554,14020966784804046987296),(555,120960104661073),(558,8523238035801190350995),(559,1040455772629549103),(561,36271464338120168576712728),(563,1859699),(565,123705595461665),(568,1558295504352788506),(575,1117005966950203407),(576,123705259122711),(578,68008940267284168001929271),(584,53331682918429),(585,2213875024315052933142),(587,1121522765885145203),(592,15033630753),(593,24697774128),(594,1585320401255530513),(595,12987052816778052313120),(596,3579078221850168524822),(597,1558296054712623130),(598,1040451924338860179),(599,10470228001),(601,117269494288334069110087759),(603,9150512902143968927776),(604,1585320401255989280),(605,1585320401323032608),(606,544988887131815968),(607,53332488609824),(609,113652235457531251960594505),(617,53332488683552),(618,14094114963),(623,123708950945945),(624,1841990940500246534),(625,1824012830304206920),(629,1612345298024603689),(630,1612371138091737126),(631,126457931768014),(632,14631256179),(634,8265123242996786757658),(635,136904768651379),(637,1040384846344085564),(638,1747451636638908488),(644,1837523629186318408),(645,130869909538296972991266830),(647,1013409982253522998),(648,13282196222757367775272),(649,9596829722),(650,1121523315976298665),(652,128108541313192),(653,1117019716348870822),(654,1769969634775760968),(656,1035947768780808234),(658,6577274922),(659,8486484175187420495987),(664,1751918947952836614),(667,483345),(668,940870701837785507150598602824),(669,13893034119),(671,7785363769252576936051),(673,199017712181283),(674,136905574105288),(675,53332488618016),(676,119860996128883),(681,127008224387187),(682,136903225057395),(683,932347389729431687),(684,13724918087124272185396),(685,119860794826867),(687,136904634441842),(689,12282126450),(691,208913719582780),(693,136901480063090),(694,1842004685469474822),(696,119860660609139),(697,17531121683048928624328710),(698,43984424796177),(700,1837523630058872904),(705,1121522765281165427),(712,432),(713,1823983689890152463),(714,981897974974726225),(715,1751930493898776586),(716,413),(717,199018182041679),(718,14315123789751604543522),(720,1751932692922064902),(721,222853085496281288740656267279),(722,15089887040847405711394),(723,30790016974870),(724,436892598591152160),(725,3514655),(726,3547451),(727,123708548259985),(730,136904768725107),(731,3383583),(733,15052993577442018426905),(734,6510207024),(735,1117015865104793657),(736,3547423),(739,16616546745664767841152858178443100166),(740,30226060341671993282936864),(742,14698340499),(745,3186987),(746,193132550029904561722414415878),(747,24697970768),(748,29922832695026112912244742),(750,3547439),(751,1396182408629731366),(753,1117015867520909405),(754,102266795655222),(756,2147696662),(757,788210208669253766),(758,3547447),(759,824241204979908742),(760,3383611),(761,3416379),(763,3959816224),(764,13208332681418425950255),(765,1035908187906162790),(770,3547457),(772,15975330753636013965329),(773,3187015),(774,30226724537062931430776866),(775,9187514477788802637939),(776,450385803542265873),(777,648584874647511056),(781,409871551857819662),(782,12483526717),(783,53171148218447224378777976373453725702),(784,3514703),(786,136904767873081),(788,3514721),(791,1720343),(792,134702255104115),(794,11807033199947459985440),(795,6863017558368448749683),(796,30226724577590380878692386),(798,1117005965138223182),(801,3514715),(806,4026925088),(807,127008761307302),(808,3449191),(814,3416427),(816,3481963),(817,166029410254886),(818,416),(822,66527366348848),(823,123157785034785),(824,1504252308622983182),(827,93468153200689),(828,3449203),(829,66524144853024),(831,7600900817820719300686),(833,842269349062525062),(837,1103501769634365555),(840,43434736042001),(841,420),(842,66524144861216),(845,12214255649),(846,32989308600346),(848,1288082823433101326),(849,428),(867,68010121084111809313636467),(868,109416273186324023828439136),(870,1121523864725250163),(877,517946396499173398),(878,1035941171711033386),(880,932341891634405515),(887,911160140452020846007029170210),(896,927821796849270862),(900,837749804301860922),(904,981864992377716826),(906,936862535235256395),(910,1585320401323024416),(918,247605539200129040543652315146),(920,6752310067930112245898),(921,571983612963129055019895357466),(923,15200662105623265411104),(925,270242368068960270),(934,1035927977571303466),(942,8080493645739030790198),(946,130872971697813208642543630),(947,1441218405239021600),(953,1117012562409021515),(976,63779392602162),(978,172627285393455),(979,2147663886),(984,409860005442093078),(986,252227969559478286),(988,3221487645),(990,1288079525166710806),(991,424),(995,3383599),(996,1585320401054597152),(997,193520556769360),(998,100957333674368742474727496),(999,1035947773545725979),(1000,3579078210303484370958),(1002,53332220182560),(1003,53332421509152),(1004,3959832618),(1005,852048),(1006,63228831383590),(1007,63779392733266),(1008,3481959),(1009,32438814507037),(1015,11437499272096421175334),(1019,175925618925600),(1020,43432856961041),(1021,43432856993809),(1022,100953349646079257618071566),(1024,55617339620464475131740192),(1025,950364),(1030,544988886594871328),(1034,32989308665882),(1036,123709354000541),(1038,1044962122311065775),(1039,5301993489),(1041,3579078221850168655904),(1044,3449143),(1046,802858),(1047,655408),(1048,3383643),(1049,3959808032),(1051,1008886590141939808),(1054,3481903),(1057,3416445),(1058,3383631),(1060,4026916896),(1062,16712106041),(1064,517946946456313882),(1065,1040432130981970062),(1066,10552519497145680920598),(1069,1612355193964904486),(1070,53332220174368),(1073,128108541051030),(1075,842269899086766219),(1076,932347939015483531),(1077,14295687315),(1078,1035930179346415643),(1079,50029926785038),(1081,842274297670213779),(1082,3481969),(1083,123159933321309),(1084,6107553821),(1085,1035941177415876742),(1088,96768432914478),(1089,166029410222094),(1090,4026990624),(1092,369),(1094,753723),(1096,3416435),(1098,1666398390298755122),(1099,53332421574688),(1100,1288072926284922897),(1102,1116994973847191595),(1108,1040432681274703918),(1109,136904634196121),(1110,1441278886632980512),(1111,113808983597131),(1113,136901480063142),(1114,226505905512496),(1118,927827290380279867),(1120,12148154512),(1121,1612398076126617698),(1123,123708950913169),(1128,6107553834),(1132,100617260679225),(1133,936862535503691847),(1134,1504246261309030447),(1141,113648177664786774172270688),(1143,175925618802717),(1148,9150625516330956480680),(1149,127007687565462),(1152,202317052518473),(1153,202317119627343),(1155,247606446115881703097323814922),(1156,13892763783),(1162,950332),(1164,136351656902713),(1165,11437499272096421175318),(1166,136904701657289),(1168,321),(1170,126457931743432),(1172,517946396431958042),(1178,123313975794438577060413468),(1179,1612355193965133894),(1180,11878760480),(1184,175925014822941),(1187,2914918868503589240846),(1190,190221619159069),(1191,7637758287067730985106),(1193,468418345671458848),(1194,1661872248266997774),(1196,6899911046515867697290),(1197,1842027227269890082),(1200,25502122013),(1203,1121530463070601422),(1204,43984492036128),(1205,3758489632),(1206,1666395641519857714),(1212,393245),(1213,113259361722383),(1216,1116994974383554617),(1218,1666466560019808338),(1220,1035948325114331336),(1221,24696856593),(1222,16711065657),(1225,468418345470132256),(1226,175933739171872),(1227,208915330392156),(1228,175929981050912),(1230,1711543786435682336),(1233,175925820325920),(1234,13289054361),(1235,43433863675926),(1237,199018182058061),(1242,136904701304985),(1243,175925820260384),(1244,753724),(1245,8121114716),(1249,102816619479187),(1258,14905419600110645796898),(1260,932356186829086859),(1261,8486322025257252274310),(1262,837765749099577482),(1263,1040455770481967273),(1264,927843788289327131),(1266,1040428282691272873),(1269,1504255607157899278),(1271,24696913967),(1272,123159127916625),(1274,1035951067315855456),(1275,24696717359),(1276,13288923274),(1278,56826413423925238221193362),(1280,202318260527152),(1281,127008760971335),(1289,100617260753031),(1290,927844335696650318),(1292,56826413423925238221193367),(1293,1035927977571672118),(1294,842269348727054478),(1297,127558852501670),(1300,202318260527151),(1303,50031738748942),(1307,1013423729169260689),(1312,128108541395150),(1314,9150625516330419536014),(1315,123708950945937),(1316,927841585306673206),(1319,927841582420713487),(1322,24696660039),(1325,1269907),(1330,828762948696621190),(1331,1121499123901980838),(1334,1035928528602734689),(1335,101167352135833),(1341,32989040082969),(1343,1040455772025577647),(1345,6899906541816393212043),(1346,1558361475721682970),(1347,981884784526180375),(1348,981897980947316763),(1349,102816686727315),(1353,1558295504352829499),(1354,1121523314164433063),(1359,1008926177123631179),(1361,113259563843727),(1363,1008926177123631146),(1368,94018513068170),(1370,1008919572671488015),(1376,96723216136065094663987232),(1377,12415631392),(1383,7748434236364347834515),(1385,172627285393437),(1387,6510051384),(1391,981897974974750798),(1398,50581494693920),(1401,119859250954267),(1402,101167352037399),(1404,32989308641306),(1405,1116992773615460380),(1407,113260167282749),(1411,981886985562406939),(1412,24696709137),(1413,842269349196734606),(1414,1035930176594927674),(1419,13356478660433031200842),(1420,828762946549137542),(1421,468427693735141408),(1422,981863890114289680),(1423,126454307012669),(1425,8597025012095827361942),(1428,1859771),(1432,1008908577555210272),(1441,1117005969499996217),(1443,13208386727914703872047),(1444,927843781712404495),(1445,837755302261776400),(1450,124806851911818),(1461,56825417187140971892138077),(1465,828762947891314822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a033c4d90a5d 0x123c25d404f8006 0x199c09640e987d6 0x2c42a7827881fb) (w 0x168429885090bd2 0xc8c448859d0b4a 0xfdc1fd807b00ee 0x212433282e905da)) (q (w 0x40e164880d000a 0x86a082c3f31019 0xb842b487470e06 0xc8412f80c8821b) (w 0x1f42e3412d8646 0x1e9c12d825f00f2 0xe407e41318b92 0x9dc2d140398bfa))) (q (q (w 0x1d4425f875481fb 0x4e6223853e826b 0x17e429805f13b9 0x1d3c37e827515a5) (w 0x1f1c11c41418ebe 0x227403f82570072 0x1c8c3ba875f0f16 0x4143aa414381f6)) (q (w 0x95c0eb41058ea2 0x1c2c081414580fe 0x12081c1450eda 0x40c3898783156a) (w 0x23c07d8143020a 0x1d3a081c46709ca 0x97c31c4105816a 0x4d425386950ece)))) (q (q (q (w 0x1c1c3a887550e7a 0x166431d85fd0eae 0x50e26c8902826b 0x2174219810d1345) (w 0x199c31d85fd0e3a 0x4b2086c5990d1a 0x12dc56b834d04ea 0x1db43858b430e82)) (q (w 0x20a42cc85fd021a 0x1d9a086c4e50d26 0x1a5413a812d825a 0x1e0c3a285bf0cf6) (w 0x41409a810d0e26 0x166434985fd1052 0x40e00184e50206 0x9432784ad0329))) (q (q (w 0x13c233810586fe 0xe3c1a88102821b 0x2d5447d4103809e 0x41601283f9020a) (w 0x45419280550075 0x142a09ac5990bfa 0x51607d807f04ae 0x198a0a3c0e302b9)) (q (w 0x1fc0024149831a 0x1c1c5a480048297 0x3ec419814d8eae 0x13c1c78467011e) (w 0x414086808f8006 0x1d42047c04f011e 0x1e9c2f4870701fa 0x3f609f86db0b4e))))) (q (q (q (q (w 0x41630e80d30281 0xb8407e83290901 0x41424c850f016a 0x13c23285910b5a) (w 0x13c1c7808f0206 0xa54057830e809f 0x2d617080b4811f 0x13e0018351009d)) (q (w 0x29b207ec5210db9 0x1de42ce41038a76 0xb52082c1230b42 0x216c0d9823303a6) (w 0x1a4c328844f06ce 0xe7c0cf85d4821b 0x8b420183e70082 0x4b209fc06d079a))) (q (q (w 0x9d434a82e10cf6 0x17f43c6871b0e96 0x4b634988290b32 0x20c442181a506dd) (w 0xc9c2fe85ff0be2 0xda448085788283 0x54607f86c0829f 0x2954274415386ae)) (q (w 0x26ac2a885090a0a 0x13344dc891506d2 0x21d43f0866103be 0xc9c3df85f7110a) (w 0x1e54391879b0ebe 0x216c167889482ab 0x269422683670826 0xb644c0822701de)))) (q (q (q (w 0x1a0432886790ade 0x1d6c2cc86930a06 0x5560aa81ad0a9a 0x9c41874161809e) (w 0x5b62f48815015e 0x29b20b8c1b70bbd 0x96c2e3417581e6 0x5de2e4807904be)) (q (w 0x5620bdc55701f5 0xc9c0d4415981b2 0x96c12f872c82ff 0xf340a68a0111a2) (w 0x2664333875b0eae 0x4843af85990bfa 0x98406841a58ea6 0x2a2408180891402))) (q (q (w 0x1d6c3af8af3034a 0x2081c5990cce 0x12ac0cf8471090e 0x4c3218079074a) (w 0x17a435185ab02b6 0x56c06c810c8003 0x1a8c2d581030bd2 0x40e027875f0eb6)) (q (w 0x42c08784050139 0x3ea086caf30302 0x29b421680110142 0x1b5c077810d0112) (w 0x221416c82e905de 0x1e0438787790bee 0xc9c091811f0236 0x13c08183270352)))))) (q (q (q (q (q (w 0xb8c14b82c08023 0x9fc0b8859c8143 0x47405080e30b2e 0x120c00340a18242) (w 0x6041248058800f 0x3b436880070eaa 0x17a400080d901be 0x1d9c30e83330142)) (q (w 0x1d4c39e89811332 0x1d5c383875f0eb6 0x16642fe86931052 0x60b08011009e) (w 0x16658381231581 0x4c2ea80e50e85 0x1540c880af008a 0x205434e815b15f2))) (q (q (w 0x3dc02c825d0bd2 0x419389a31232 0x16642fe86a30b56 0x60b0838f0022) (w 0x164c29889d500a1 0x16642fe899900ee 0x14626d858a8023 0x142a000c0030001)) (q (w 0x5da02ac5dd014a 0x1d140988a2f0026 0x1c4c3c1876b0eee 0x22240a140138eaa) (w 0xc9c0a088ac80b3 0xfcc050c75115be 0x4443bb40a58b2a 0xd32072c7550ed6)))) (q (q (q (w 0x119c40e40ed84be 0x18fc43a81450bae 0x1d4c24184bb0c8a 0x208a07bc7570e0e) (w 0x35e06b80fb04ae 0x15b406e807d02b9 0x5643994103823e 0x26d436b85bb0206)) (q (w 0x15e2081c7790e1e 0x6446e89530716 0x3a408180fb04ae 0x211431487cb0976) (w 0x22b42fe86030b6e 0x35c3878779064e 0x2843b4401981ee 0x6607280a50032))) (q (q (w 0x16b43a8827506dd 0x29242ca859107e6 0x2963eb87528143 0x18ec22688311509) (w 0x120c25484bb01b2 0xb6c08240d78246 0x221412f825b01c6 0x1d0c42885c90262)) (q (w 0x16419380d70e1e 0x35c3b44059814a 0x4c05080a500b2 0x1d4200cc0010032) (w 0xe44296405987e6 0x32c09440a18a3a 0x3b2065c59500b2 0x1f40a340d785ba))))) (q (q (q (q (w 0x32e06587d681cb 0x1c3c00085650175 0x6406587530ef2 0x1c4c3c180ba81db) (w 0x159400c80ed0eaa 0xbcc14140198002 0x3de02c87d681db 0x3dc081c123000d)) (q (w 0x268c280862481ef 0x41619387db122a 0x1d4c2ca85990bfa 0x1d5207bc00101ee) (w 0x3de07b808902fe 0x20041b7825f016d 0x16e416c81fd0be6 0x1ef43d8849304aa))) (q (q (w 0x29205bc327056e 0x1414211410d80b2 0x10cc4d580d908c6 0x9d409880df099a) (w 0x1da43a187d50a8e 0x1df438787790b2a 0x19e432e810d0206 0x159434986650ca2)) (q (w 0x6607b80190002 0x32c38787790175 0x42b28019021a 0x2552009c0f70026) (w 0x207453f85d706ce 0x27dc28586728033 0x1d5c00c80fb04ae 0x11f423d40198e0e)))) (q (q (q (w 0x140409c805b1636 0x29fc429805f13ba 0x2d2407d81c9103a 0x1d44233801900da) (w 0x4c1c7801300b2 0x2cc27040198152 0x5742f4807d06a6 0x2c344d585bb01ba)) (q (w 0x1c24368804108b6 0x1d5c2e6835f007a 0x1643ea85470e0e 0x1a4c33c86a30b56) (w 0x53433280fb0cba 0xbdc31b403d8002 0x17f41f9810480b7 0x6401e805f8b32))) (q (q (w 0xb4a01ec0010026 0x150413583071586 0x56c06c844d0826 0x19e435185ab0f4e) (w 0x46c2ea407d8d26 0xb419385370352 0x1c0402084cd00fa 0x1d443b8822d06be)) (q (w 0x17a203ec5cd0e16 0xc8c30f819d01b6 0x1ec03b82eb0642 0x1416488490daa) (w 0x403e80fb1156 0x17f4385876d0026 0x6401e87510b32 0x162a00cc013071e))))))) (q (q (q (q (q (q (w 0xc9c01ec9a3131a 0x1d542cc868d0bfa 0x1f6200cc0010032 0xe203bc2750402) (w 0x56a01cc261065a 0x16ac07281770ada 0x104c4c2407d8d46 0x16a2054c9250a8a)) (q (w 0x29c1da40b3864e 0x113423d844101ea 0x29e0b9815f083a 0x19a430288430079) (w 0x13dc28089030ce6 0x1d740538361064e 0x119c48e838103ce 0xe435880b301f6))) (q (q (w 0x1d0439e87031492 0x6427280130aca 0xe4428840398002 0x123405086550fb6) (w 0x16407480d70e3a 0x13942b287570662 0x1664333863b0bfa 0x20b201ec0390002)) (q (w 0xf202cc18f0326 0x41201ec00100be 0x268c24682db0c1a 0x1d44385888d0bee) (w 0x16642fe803d0eda 0x41201cc0010072 0x16642fe873d1492 0x10cc0238462807b)))) (q (q (q (w 0xe144c48582808f 0x3a406b871d008e 0x15943ab87070662 0xf42cc863b0bfa) (w 0x35c0a7404780be 0x1c2c02fc88d0bee 0x11c3b8876d0ea2 0x166433385fd007a)) (q (w 0x4c0008039007b 0xe3c00940398032 0x76c0c68068808f 0x1f2425c859480d3) (w 0x46c03482c48143 0x276a034c2751236 0x212053c3e704fa 0x108c058829f0a0e))) (q (q (w 0x194418685410a7a 0x16442d686930cf2 0xfdc29c408581b2 0x106424780568167) (w 0x150418484310b1e 0x9d4266808712da 0x46c34986790d1a 0x199c48081230ef2)) (q (w 0x1c3be40578b32 0x14f426d80848197 0x24a42668219040a 0x1a4c33c885104ea) (w 0x216a042c5e901c6 0x38c0de87a7002e 0x26a00bc6930ca2 0xf141b6409b88b2))))) (q (q (q (q (w 0x7ca06dc0e301c2 0xb1403d827704de 0x39634988290f4e 0x1e40ad804913d5) (w 0x278444c8b4a8093 0x1e635185ab0bd2 0x3d63a984a50d65 0x25b207bc42509a9)) (q (w 0x40e3b887750a9a 0x15042a5841312cd 0x182c3e641058a7a 0x1f5c3a1410d8966) (w 0x1acc1fa87da821f 0xfd41e941118ea2 0x1acc1d2859b09ce 0x4463a987510222))) (q (q (w 0x55a08dc4df0775 0x70407d411d8336 0x4c60e380fa8253 0x3ea09cc1cb01f5) (w 0x92c07d4141848a 0x51e12680fa828b 0x3ea0abc20f01f5 0x90407d41598392)) (q (w 0x23604680fa82c3 0x3ea041c08301f5 0x99407d41718386 0x5de13180fa82e7) (w 0x3ea0bfc23f01f5 0x8b40e8418190d2 0x66e10f80fa8327 0x3ea0d2c1e501f5)))) (q (q (q (w 0x279407d41a98bd6 0x6c650e80fa835b 0x3ea0daca1301f5 0x28dc07d41b783aa) (w 0x6f640e80fa8373 0x3ea0dfcb0b01f5 0x276407d41c191f2 0x71e28a80fa8387)) (q (w 0x3ea0e4c38101f5 0x8b417841cb8e62 0x74e4ac80fa83a3 0x3ea0eac2d101f5) (w 0x84407d41db869e 0x77e43380fa83bb 0x3ea0f2c94f01f5 0xdd407d41e793be))) (q (q (w 0x7be22e80fa83db 0x3ea0f8c1f101f5 0xbc07d401b8036 0x7e634180fa805f) (w 0x3ea0feca4501f5 0x1b8407d41ff8802 0x18603080fa8403 0x3ea011c02301f5)) (q (w 0x4fc07d405b80b6 0x29e05380fa827f 0x51207dc35f01f5 0x6cc0a34205849e) (w 0x15ec0bc8a408413 0x135c29e41798afe 0xb640bc420b89b6 0x13142aa849682f3)))))) (q (q (q (q (q (w 0x614359420d898e 0x29ec32686d104c2 0x160a107c4850c3a 0x84622685450876) (w 0xc840ec818d0191 0x22144b587ef0646 0x19e410585910bda 0x1d52064c2750d26)) (q (w 0x766337818d8072 0x1c6484837d00e1 0x7dc359809f0055 0x1d6c3aa80871316) (w 0x1c42cc8667056e 0x17ec0c5805e8427 0x166433385fd106e 0x1b7c0a786d880bf))) (q (q (w 0x35c01b85f7111a 0x82c2cc86670bfa 0x164349867904ea 0x9d4105805f01ee) (w 0x1a4c33c80710426 0x10bc49a405f804a 0x223403e85410742 0x1c4c3b589f5162e)) (q (w 0x197415b803d026a 0x9d410584650cca 0x76400086930cf2 0x27c457403d80be) (w 0x1d5407a80a50a3e 0x19742cc863b161a 0x21202fc03d0cca 0x32a02bc05900ae)))) (q (q (q (w 0x1dda02bc0570f9e 0x16442d6805706de 0x4c02f8275007a 0x1e6a009c003007a) (w 0xcbc483403d825a 0xb6c12d872c80af 0x12c02b88850c9a 0x2c3406b80870a3e)) (q (w 0x16642fe87570eb6 0x1be202fc6650cba 0xb7c09a86df09be 0xdc02140718192) (w 0x221442681e8806f 0xadc26f83d90c3a 0x152c01b85990bfa 0x1a4c33c84cd0a7a))) (q (q (w 0x17c009807104ea 0x3240bc803c806f 0x19e413a82b7099a 0x1a4c33c81050d26) (w 0x17c01ec00104ea 0x15c42a24037806e 0x1334000853d0a96 0x9d4349867900e2)) (q (w 0xf402f8013006e 0x1d42009c00300be 0xf441f4806d07c2 0x27dc4418367073e) (w 0x2c340dd85f90a3e 0x17742cc86670eb6 0x197434986510b22 0x4c03b80130cca))))) (q (q (q (q (w 0x47c00a80688027 0x4c1a8818c802b 0x127c30e89b8806f 0x1314359819708fa) (w 0x1d441078b09098e 0xf62cc866706a2 0x137c2bd861d0781 0x17e16c82df0da2)) (q (w 0xde009803d006d 0xb143d380150bd1 0x3642c885ed04ea 0x152c3d08413089a) (w 0x32416c82750af6 0x4c2728037009e 0x63c0a440138006 0x13e19986ee802b))) (q (q (w 0x16b401b82750f49 0x4e00180130b22 0x200c26984350ab1 0x1f541c887da806f) (w 0x19f401b863907f6 0x1594203832f12b6 0x1d5c38387550002 0x984068861c806f)) (q (w 0xdc3af86950ece 0x1a62cc85fd01ae 0x1acc088805f06ad 0x1a8c31080ff071e) (w 0x199432e85990d1a 0x35c01b875b0026 0x101c30e85990bfa 0x1d5c38380690aca)))) (q (q (q (w 0x4c01b803d0026 0xde2cc85fd01ae 0xb6c19986670ddd 0x95c16488490b32) (w 0xc01b403d8cf6 0x17f405a89a2806f 0x17e00180370b32 0xc9c02880590175)) (q (w 0xdc00985990d1a 0x4e001805f0aca 0x16442e0806f0061 0x27c517809c8063) (w 0x13ac0b6403780da 0x2234275814e80a3 0x199c32885e50bee 0x1d2c50d85990d26))) (q (q (w 0x1cf438187470e8a 0x93c25140598026 0x1acc04f888107c6 0x147c4c581f7073e) (w 0x1d6c3aa8b0d010e 0x199432e85990cce 0x942e681a880bf 0x13c402c853b00d3)) (q (w 0x17bc2e6803680df 0x1b404687a701b2 0x16402f853b00de 0x42b280bc806f) (w 0x17e009803700b3 0x1f5c44b89010165 0x1d6c3aa87530906 0x166434686670eae)))))))) (q (q (q (q (q (q (q (w 0x7fc02686b280df 0x8040ee404d849e 0x1d54026875280e3 0x1de4c586b8809b) (w 0x180442188750ace 0x1f64db83270bfe 0x142408380dd0785 0xb6417c83bd090e)) (q (w 0x20044b48aed07fa 0x1ddc04486bb064e 0x13403e87130f06 0x104038824f03fe) (w 0xe3c2b585630352 0x17c00080370a76 0x1362b187088083 0x1c4441b87d1001d))) (q (q (w 0x158c046809f00da 0x104046838f009a 0xd4401b805f0a76 0x21ac2c140378006) (w 0x5940dc40418ae2 0x1f8c32e82610d62 0x1ba43a584cd0cca 0xdc39e8059003e)) (q (w 0x1a4278404d8026 0x14dc007405982f6 0x1734046809f0e12 0x1340bd805909e2) (w 0x57c07c83c8801f 0x14c0d483bf0276 0x3c0bd85630abe 0xde01b8001009a)))) (q (q (q (w 0x6640ca88d905fd 0x5ec2b187110e12 0xdc046806d071e 0xd44001804d001e) (w 0x1cf434d8832801f 0x187201bc00f0026 0x182432686b3148e 0x1c1c3ab82570b22)) (q (w 0x1ec0f9404d801e 0x1427580870156 0x1d5c3ad8b0d0e12 0x212414d86930ca2) (w 0x54419800f0592 0x14ec00785910bba 0x138a012c025006e 0x24041fb819d0aa2))) (q (q (w 0x13ac24181fb1006 0x21c4fb88490536 0x1d6c58682c90ea6 0x194441980150eae) (w 0x1a4c59886670bba 0x9400785990b22 0x42b2806e804b 0x94007838f1066)) (q (w 0xde14d804e804b 0x3a012c3510049 0xc012804d1066 0x9622a84c0801f) (w 0x3c00980390e89 0x11e00780468073 0x11c00780190071 0x1f8426680508033))))) (q (q (q (q (w 0x17f408a803b064a 0x1d2c2cc86e90f7e 0x1cf43818747003e 0x107427b40398026) (w 0x258201dc44d10c6 0x1bac20684c108fa 0x1acc58680ff0152 0x16442e087511132)) (q (w 0x1a4c33c85990d1a 0xe402d803b01b2 0x11e00c800f02aa 0x1334054840d0049) (w 0x166434685910c0a 0x1302012c6930cf2 0x1a4c33c80a90aaa 0x13424c8078809b))) (q (q (w 0x3640238025099a 0x3c01c805b0076 0x21b2012c1550032 0x1dc42f487f902a2) (w 0x3640128019001e 0x55401c805b0076 0x1b3407340258032 0x3ec02d844d10c6)) (q (w 0x6400781550072 0x290427b403b804a 0x215407f88190d8e 0x364078800f0032) (w 0xe42c885c10076 0x96012801902aa 0x28c2054039871e 0x1a44358803b8abe)))) (q (q (q (w 0x458386e9064a 0x4c39e801f0e82 0xe4012800f0032 0x98403a861a808f) (w 0x3c3a887530d66 0x13e2ba86b6809b 0xe943218033016d 0x1ae435e81231526)) (q (w 0x1340278575064e 0x130422b84ef0826 0x6400780a30076 0x40238039004a) (w 0x96007814c8003 0x3fc12b897b03ae 0xce00780010032 0x2124033814b1179))) (q (q (w 0xcc00a802504ae 0x3c3df8875107a 0x97c04740018002 0x1f8c2f48815110a) (w 0x7c3748115064a 0x4c39e87030e8e 0x3fc30e40138032 0x98440f40198032)) (q (w 0xc9c00787510d66 0x16642fe88ad0032 0x1312000c0010026 0xb52007c4c700ca) (w 0x2009c0eb0262 0x6618280018006 0x1e6a012c1e10001 0x21c3c34033810e)))))) (q (q (q (q (q (w 0xee2c280008073 0x2023c2810001 0xcdc000404d850e 0x1460998000809f) (w 0x2029c3170001 0xc6c00040598256 0x17e093800080b7 0x9ea032c31d0001)) (q (w 0x6410340698032 0x1c618a800080df 0x201ac0350001 0xc64000407582ae) (w 0x1f6144800080f3 0x2042c3130001 0x6409740898672 0x2764398000811f))) (q (q (w 0x15ca051c1810001 0x6c400040a58032 0x2ae50c80008153 0x2059c9fd0001) (w 0x8c400040b59446 0x2ee00c872c816f 0x205ecb290001 0x6409240c99506)) (q (w 0x3760df800081a3 0x2075ca8b0001 0x270c00040f58cfe 0x3e60e9800081ef) (w 0x207dc1db0001 0xa2c000410594ce 0x44650a8000820f 0x208ac1df0001)))) (q (q (q (w 0x7b4000411f9646 0x4960f780008247 0x2093c1f10001 0xbc000401b8036) (w 0x4ae0fc8000805f 0x15a000c16b0001 0x6940ea40198032 0x2c450d854080af)) (q (w 0x56a070c0e1015e 0x2654080412d80da 0x4be2cc85fd0a26 0x4ce17b81290209) (w 0x1e6a09ac5bf1109 0x177c3a54149899a 0x2c744cb414d827a 0x4f4195877c829f))) (q (q (w 0x53c04f81450366 0x1d320a8c68d0232 0xcc0a8824f0d2a 0xec3df87e10b32) (w 0x3f400181f70072 0x5320a8c03b03ee 0x53c135809f0412 0x34c18f811900ca)) (q (w 0x166434685910bda 0xc09387bf0fc2 0x4642a688ea8233 0x46609385990d02) (w 0xfcc0d982b90e6d 0x1941358103029a 0x17b42cc80d3063e 0x1a4c33c87e10b22))))) (q (q (q (q (w 0x46400187bf024e 0x19840a881190d92 0x100a08cc03b0f7e 0xa7c2ec414f86fa) (w 0x5c1aa819f01ae 0x1e1c3c58745026a 0x5e2c885c10c0a 0x43a09ac1430ed9)) (q (w 0x1dcc3ba410f9492 0x7dc55341438a46 0x46608c802482a3 0x1b426688c30805) (w 0x16442e0815b0196 0x32e09187bf0fc2 0x32a0aac05b0231 0xbc08c81130076))) (q (q (w 0x32e001802502aa 0x29410b82190695 0x56c071804501c2 0x19e408780fd0bd2) (w 0x164434986050b82 0x32c08c81130076 0x216a022c003004a 0x16fc1b3896b0466)) (q (w 0x1f840ad806d0806 0xec2c887bf0b82 0x48c3c3878b0226 0x29600180450232) (w 0x23ac12d80170b35 0x18143408661069a 0x16442cc87bf0b7e 0xc3b58777153e)))) (q (q (q (w 0x5e01d8045014a 0x217438e854302c5 0x18ec2c885c107e6 0x198435186210b32) (w 0x166433381350f7e 0xffc24880d0808b 0x1e9c35c80ad01c6 0x29c036809f02b6)) (q (w 0x147c0fb804b073e 0x1d0c3be84cd010e 0x1efc33085910b82 0x12c241808a8097) (w 0x9400b803b0ae2 0x13f42e9806e8097 0x16f42468901042e 0x3a438e8049010e))) (q (q (w 0x17043b487790efa 0x1664333863b0b22 0x1b72024c6a30c42 0x141c00e406f87e6) (w 0x86414f85510176 0x163c40184cd003b 0x4d402283f70ee2 0x1f842cc868d0cce)) (q (w 0x48424187d70f7e 0x1f5c1c6806f000e 0x166431d80a10092 0xec0258025008b) (w 0x11a40ad40498006 0x29c00c806d0b1e 0x2c5c0fb839f0752 0x1ddc01287830072))))))) (q (q (q (q (q (q (w 0x19842cc868d0b82 0x164430280d70f7e 0x12e02487450076 0x27d45538019080d) (w 0x12c3b583550b36 0x18142e0866101ae 0x5c2b285910f7e 0x1ddc38987830e8a)) (q (w 0x5e001803b0092 0x202024c367039d 0x12244dd404b8a76 0x105c03485e106b2) (w 0x1f7c29e84c3082a 0x181415b854d1332 0x1f842cc86810b22 0x1e1c34986790f7e))) (q (q (w 0xc4fa87770f06 0x5c01d804b0f16 0x6d413584228097 0x1df4266850302ea) (w 0x19e43df87e10f02 0x113a034c0810d26 0x133449b836702ea 0x432037c7bf0fc2)) (q (w 0x2641d2871d07e6 0x18ec04d806f0ee2 0x199c09a86a30c42 0x5242cd406f8b32) (w 0x1efc330806f0eea 0x68a034c00300d2 0x1a2037c05900be 0x1b2402580170076)))) (q (q (q (w 0xec02587bf0cc2 0x1240a3404b804a 0x27c1cf81f707ce 0x133403b851f010e) (w 0x1b9409f40498efa 0x17a41b3802d022e 0x36406487dd0f4e 0xb4c58c812b0366)) (q (w 0x2dc17980ed020a 0x25404f80dd03aa 0x72016c53b0266 0x16241d483a307f6) (w 0x147c3eb80871372 0x1f842cc868d0906 0x7626687bf0cc2 0xb400e898b0d79))) (q (q (w 0x1242cc8667079a 0x166433387bf0cc2 0x1834377896a803b 0x16244ce83330aa2) (w 0x1e3424187d71372 0x1984024801d0e36 0x1efc30286670d1a 0x762b285910b32)) (q (w 0xd40b088b3048d 0xc00e40498266 0x7601d80170096 0xd5c32684eb0031) (w 0xe43df87e104c2 0x1e1c4fa80310f06 0x1e1c3bb802d0d76 0x12c01d8003003a))))) (q (q (q (q (w 0xec0224017802e 0xfb43b54019802e 0xc00c87870eee 0x5e012803b002e) (w 0x663a5885b0e9d 0x16ac0ae886f150d 0x6bc1f1401d8d46 0xb6210813b077e)) (q (w 0x2c7a018c0870ef9 0x6409e82e102a6 0x1a5200cc7bf0fc2 0xd9c00c81b3040a) (w 0xcc0698017067e 0x120200cc1f70e9a 0x1b40ae886f0236 0x1a8c2d5874d0032))) (q (q (w 0xec0fb80170062 0xce24086e88033 0xec00c81f701f9 0x57400e80328033) (w 0x2bea00ec6a30b56 0x18d41a684df0f72 0x5340d98141049e 0x34c18f806504d6)) (q (w 0x16642fe8127002e 0x1efc3f085910bda 0xeb43a140338032 0x50412786950e96) (w 0x9ac081814d0366 0xcc069831f00ca 0x17b43f086610cf2 0xec2c887bf0d26)))) (q (q (q (w 0xd2a00cc019024e 0xce00f86e9066a 0x1d0200cc0190049 0x1d0c00f86e9129a) (w 0xe602d8018803f 0x1a2a022c0870d81 0x4dc43d404b8186 0x1d3a034c0ff0b5e)) (q (w 0x53c015407781a6 0x16ac096802b8246 0xe400c81130d46 0x1b1c22640878076) (w 0x11fc33b86948117 0x364240806d00d2 0x5c00f85e902b6 0x16ac01c80190226))) (q (q (w 0xec04386a30c86 0xce49080328033 0x40200cc0030031 0x1e9c03683f10822) (w 0x61a01cc5910bda 0x4ac567840900d6 0x18c41b0843b0982 0x160c24b85610886)) (q (w 0x1c42b8820d0a8a 0xec091803500f2 0x842034c0170032 0x1b43d3857101b2) (w 0xec00c80690056 0x149c21d854480d3 0x1522035c55b09de 0x13041ae85b5072a)))))) (q (q (q (q (q (w 0x1a4035c06b076e 0x1a601d8019002e 0x12c260800b0055 0x15c42a2849700b6) (w 0x6400b806900d6 0x2e00180250076 0x6dc051812916e5 0x221432682d9049e)) (q (w 0x14ec18f804f0112 0xb406680c68033 0x15c409481610606 0x940e580eb01e2) (w 0x4ac03a801709be 0xec03c800b0a76 0x93c067834c8057 0xbc03280010146))) (q (q (w 0x12c400c84df0056 0x1644302853b002e 0xaac12340198016 0x3ac0168129018e) (w 0x17a41ad80d90396 0xc4437811700da 0xd403a80790256 0xec29d801703ee)) (q (w 0x2c01280190776 0xbbc53783c28033 0x19418f888505b2 0x1841d781688057) (w 0x28c04682cd00ae 0x11c03e800103ca 0x14ec00b84b10056 0x6600c802f0016)))) (q (q (q (w 0x112416583dd0045 0x13042bf8561089a 0x125c28c85830d16 0x9402085710a8a) (w 0x224134402d8266 0xb400b404181f6 0x2c00c802d8076 0x3fc02240198006)) (q (w 0xb6447783570776 0xc00b80f301f2 0x11600585910c0a 0x11e36284ed0d81) (w 0x11c07f83ad163d 0x6cc16c888506ae 0x4ac07b80eb01e2 0x1efc3f08661008a))) (q (q (w 0x6400b80310dba 0xc03a81f70076 0x652018c0250016 0x3bc07340458262) (w 0xb6417783c30026 0x4c416680e68027 0x4c4b5824f0282 0x49c001802b00fa)) (q (w 0x5dc05b4013804a 0x4c4000402b82e6 0xae01581150282 0x12c401d80310025) (w 0x4e0058019002e 0x94018c03b00d5 0x4e00c80170026 0x111200cc1b514c9))))) (q (q (q (q (w 0x72c00c812b0596 0x14c03a800b036a 0x4b444040198026 0x1a8c2d5864d049e) (w 0xb5c0f180a8808f 0xd9c42d8b1e80a7 0x65402e80590386 0x6cc017800b0a76)) (q (w 0x11c0298a5b005f 0x1a8c2d580130226 0x6400587bf0fc2 0x3642f440578006) (w 0x296c009811301ce 0x4c02981310026 0xec02b86a30b56 0x11402940578016))) (q (q (w 0x59c1dd805f00b2 0x1a8c2d5801300ae 0xc02340458016 0x4c08981e5005e) (w 0x1f43df87e10032 0x17a2017c00b008a 0x4c409782d915ea 0x402880e6808f)) (q (w 0x44c2f480d9008e 0xbc009807d0032 0x94001800b008a 0xc4005802d0003) (w 0x601280170002 0x94005c46703d6 0x2d0c27d87808027 0x164430288850ece)))) (q (q (q (w 0xaec0884017821e 0x7f4280806d0ade 0x6601d8001016a 0xa4c0c8863906c5) (w 0x6cc0b883a70bbe 0x154c0b783670032 0x35c04d84bd08a6 0x18842338001026a)) (q (w 0x16442f686050d46 0xec2cc86810cce 0x1e0200cc69505c2 0x5c00c87750212) (w 0x401d8151021e 0x1ae200bc013006a 0xeea016c6b711a2 0xd5c01680ff11de))) (q (q (w 0x50c2c8860505c2 0x7dc00b803b003e 0x1efc33086a30c86 0x4e01280030026) (w 0xb84127801b1101 0xe9a00bc8850c9a 0x5c0488089009e 0xc7c0f380770a36)) (q (w 0x4c03280bd004a 0x7e03c80178002 0x43c25d80190bc5 0xd342df8b4307e6) (w 0x181435186290c9a 0x177c3fe40198b22 0x454036801b13e2 0x188400c824f1102))))))))) (q (q (q (q (q (q (w 0x6cc2c885ed0d46 0x6623380010a36 0x246406c81850215 0x93c01982bf058a) (w 0x1b1c317401b822a 0x6400d88c10072 0x47414781ab054a 0xfc2c885ed04d6)) (q (w 0x428d82c70366 0xec00b80bf08ce 0x2a8a00cc00b003e 0x6b4147814702e6) (w 0x2c00c81a702e2 0xc00f80170002 0xd44000400b804a 0x1d0c43c86e8802f))) (q (q (w 0x2ac22640198e82 0x16408e401b818a 0xeea00fc00100be 0x2204127801f12f2) (w 0x40ad806d0392 0x119c009800b0226 0x9400186a30b56 0x7d40e288a88017)) (q (w 0x2c05e81590382 0x2a54227400b8002 0x1522009c0010016 0x71c12385610076) (w 0x2c01a800108ce 0x4c05c82b5152a 0x71c1238071009a 0x2c01a800108ce)))) (q (q (q (w 0x27e427982ac8027 0x71c03a8013055e 0x2c01a800108ce 0x2a1c33886d48027) (w 0x16ac310810f0d42 0x7e35181510f4e 0x7400f402d81fe 0xacc04b801d805a)) (q (w 0x119c0e382470af6 0x4005803b006a 0x2ac400e401f80da 0x1b401d8075003e) (w 0x7c157801c803f 0x5141b3806d0126 0xec00b801309fe 0x2c233812b00ea))) (q (q (w 0x14ba009c0350002 0x140412785990cce 0x119c009817f09f2 0x72400040138002) (w 0xc009401d88ce 0xaa41b94013803a 0xc7c49c80fa803b 0x6c032401f8166)) (q (w 0x7c00680890037 0x4c000846703ce 0x1a3418f858e803f 0x7c00d88770b32) (w 0x302016c03b0026 0x66c041806d0d8e 0x2a52017c33d0342 0x5041a489f905b2))))) (q (q (q (q (w 0xbc004800d0442 0x423381e7063e 0x6c00585910c0a 0x5c01d8013005a) (w 0xa842bd4009803e 0x2400e8065054e 0x251a004c0130016 0x65421b83a51406)) (q (w 0x17c02c808f01ea 0x1bba006c1130002 0x2bfc16d87fb0d56 0x374127864d12d6) (w 0x8540ad806d1102 0x166433386a30b56 0x79c00682370032 0x42b284e508ce))) (q (q (w 0x2401d80170226 0x1652006c00b0026 0x21dc27a8547000e 0x10c02582fa800f) (w 0x36406f8007089a 0x1bc00c81130bd2 0x2400b803b001a 0x2f401340078016)) (q (w 0x1a004c139028e 0x400980090006 0x22c0c44007804a 0x2140f2822301aa) (w 0x49416b811f0056 0x119c0de803b05f2 0x8c02480250282 0x2c0ac810505e6)))) (q (q (q (w 0x1cea004c0070002 0x22402080ff02fa 0x3640838065063e 0x93c03682f90012) (w 0x8c02481330282 0x2c0ac810505e6 0x27c2004c0070002 0x7940c38993001e)) (q (w 0x36409282d70056 0x140400484af0f6a 0xb640128467037a 0x504127806d05f2) (w 0x41417980230092 0x1c00081590016 0x3603684268013 0xb64006846b0941))) (q (q (w 0x1240a0824f05f2 0xbcc01180090226 0x1c0ac800b020a 0x12bc213400d8002) (w 0xb640048113001a 0x504127806d05f2 0x41417980230092 0x400381590016)) (q (w 0x8d411780548003 0x52c06d80e4800f 0x1364101818f0a0e 0x1efc3f08b470716) (w 0x20f433181bb0fba 0xda004c1bb0f7e 0x95c42487f705c2 0x199c2fe80090e36)))))) (q (q (q (q (q (w 0x1c5429240098b32 0x19b411a836707d2 0x1efc3f0813d126e 0x236c3ee400b80da) (w 0x147c00383e9073e 0x1b4527874d13ee 0x1d1c3a58a1b000a 0x199c33080090e06)) (q (w 0x42cc87bf0b22 0x4436240078006 0x2603986ab0d7a 0x1e9c12b82bd0475) (w 0x3600085910bba 0x3403f870b0079 0x36000800709ca 0x34000846708bd))) (q (q (w 0x14000400d800e 0x452787470e06 0x1e0038351001a 0x1fc2c88765134d) (w 0x95c033814a801b 0x32007c5990cce 0x199c01b400d84ae 0x95c2cc82c91092)) (q (w 0x42b284e50e16 0x460008007001a 0x256c40185510a11 0x19441fd84eb0c72) (w 0x212441784cd116a 0x1dac2cc86930592 0x343b8876d0e16 0x4003801104ae)))) (q (q (q (w 0x200c17686388027 0x18f416488490136 0x1db4385876b0eea 0x40038013001a) (w 0x4c00880308027 0x200c07a8b6a8023 0x7342a68aff0e02 0xc7c36a809d030a)) (q (w 0x212435b82d905de 0x1c2c3ba86110592 0x4003800d0eda 0x1dd2006c0110026) (w 0x5400787711452 0x16442cc85dd0cce 0x360008011001a 0x3e05780b10f41))) (q (q (w 0x32008c4d913dd 0x69c307401386a2 0xb2416c81050326 0x34009853b0002) (w 0x95c0054017800e 0x1e1c3c589f5000a 0x2e2cc86670022 0x60c03188c70051)) (q (w 0x3c01040198812 0x2436286b90c26 0x2c644a083bb0032 0xb24036807b05b2) (w 0x18440e88605000a 0x15c42cc86670022 0x400a80810016 0x4c2c885dd0076))))) (q (w 0x14ec003800d002e 0x940018007001a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h32 h53 h55 h56 h59 h61 h62 h79 h95 h96 h97 h107 h108 h111 h117 h119 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u54 := (R u62 (R u56 (R u53 Z2755 53) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u53 Z1038 53),Z2039,Z3617⟩,⟨Z323,Z1262,Z2331,Z3858⟩,⟨Z597,(R Z1442 u96 96),Z2647,Z3982⟩,⟨Z816,(R u107 Z1792 107),(R u127 (R u125 Z3162 125) 127),Z4131⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1113 82),(R u107 Z2094 107),Z3686⟩,⟨Z401,(R u82 Z1316 82),Z2370,Z3884⟩,⟨(R u15 Z633 15),(R u32 Z1501 32),(R (R (R (R u53 Z2722 53) u54 54) u55 55) u61 61),Z4012⟩,⟨(R u82 Z902 82),(R u53 Z1855 53),Z3325,(R u82 Z902 82)⟩⟩,⟨⟨Z194,Z1167,(R u98 Z2161 98),Z3762⟩,⟨(R u65 Z447 65),(R (R Z1364 u31 31) u59 59),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3912⟩,⟨Z715,(R u32 Z1618 32),(R (R Z2938 u59 59) u61 61),Z4038⟩,⟨Z948,(R u98 Z1936 98),Z3467,Z948⟩⟩,⟨⟨Z244,(R u56 (R u32 Z1202 32) 56),(R Z2245 u43 43),Z3806⟩,⟨(R u15 Z524 15),(R u32 Z1401 32),(R u98 (R u82 Z2586 82) 98),Z3937⟩,⟨Z777,(R u98 Z1739 98),Z3007,Z4083⟩,⟨(R u18 Z983 18),(R Z2006 u111 111),Z3559,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1051,Z2046,Z3632⟩,⟨Z333,Z1273,(R u62 Z2337 62),Z3866⟩,⟨(R Z613 u108 108),Z1455,Z2655,Z3986⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1801 34),(R (R u62 (R (R Z3198 u54 54) u61 61) 62) u64 64),Z4138⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1120 82),(R Z2115 u97 97),Z3726⟩,⟨Z405,(R u82 Z1325 82),(R u63 (R u15 Z2392 15) 63),Z3896⟩,⟨Z651,(R u62 Z1507 62),(R (R (R Z2801 u117 117) u120 120) u126 126),Z4018⟩,⟨(R u82 Z909 82),(R u53 Z1872 53),Z3335,(R u82 Z909 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1179 u95 95) u119 119),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3773⟩,⟨Z486,Z1370,(R (R Z2487 u108 108) u128 128),Z3920⟩,⟨Z720,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2962 u123 123),Z4043⟩,⟨Z961,(R u98 Z1949 98),Z3493,Z961⟩⟩,⟨⟨Z288,(R (R Z1234 u96 96) u120 120),Z2285,Z3827⟩,⟨(R u107 Z542 107),(R u32 Z1407 32),(R (R Z2615 u55 55) u59 59),Z3944⟩,⟨(R u15 Z781 15),Z1752,Z3087,Z4104⟩,⟨(R u82 Z999 82),Z2011,Z3575,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1074 u117 117),(R Z2063 u120 120),Z3641⟩,⟨(R Z347 u79 79),Z1286,(R u62 Z2345 62),Z3875⟩,⟨(R Z617 u108 108),(R (R Z1473 u31 31) u61 61),Z2671,Z3998⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4147⟩⟩,⟨⟨Z172,Z1132,(R u34 Z2125 34),Z3738⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),Z2435,Z3901⟩,⟨Z663,(R u32 Z1514 32),(R (R u56 (R (R Z2883 u54 54) u55 55) 56) u64 64),Z4025⟩,⟨(R u82 (R Z916 u66 66) 82),Z1887,Z3385,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1184 32),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3787⟩,⟨Z498,(R (R Z1389 u95 95) u123 123),(R (R Z2537 u97 97) u117 117),Z3924⟩,⟨(R u15 Z725 15),(R u34 (R u1 Z1666 1) 34),(R u62 Z2971 62),Z4053⟩,⟨Z966,Z1971,Z3505,Z966⟩⟩,⟨⟨(R u15 Z305 15),Z1242,(R Z2302 u61 61),Z3831⟩,⟨(R u107 Z554 107),Z1418,Z2623,Z3951⟩,⟨(R u32 (R u15 Z785 15) 32),(R u107 Z1777 107),(R (R Z3094 u59 59) u64 64),Z4108⟩,⟨(R u82 Z1009 82),(R u56 Z2017 56),Z3589,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1081 18),(R Z2086 u43 43),Z3661⟩,⟨Z391,(R u18 Z1297 18),Z2359,Z3880⟩,⟨Z628,(R u125 Z1491 125),(R Z2696 u120 120),Z4004⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),Z3320,Z4155⟩⟩,⟨⟨Z185,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3756⟩,⟨(R u65 Z434 65),Z1343,(R Z2458 u64 64),Z3908⟩,⟨(R Z667 u79 79),Z1534,Z2922,Z4031⟩,⟨Z934,(R u34 Z1906 34),Z3462,Z934⟩⟩,⟨⟨(R u65 Z233 65),(R u56 Z1192 56),Z2240,Z3800⟩,⟨Z512,Z1394,(R u34 (R u18 Z2557 18) 34),Z3931⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 (R Z1729 u2 2) 34),Z2989,Z4058⟩,⟨(R u18 Z971 18),(R Z1984 u55 55),Z3536,(R u18 Z971 18)⟩⟩,⟨⟨(R u15 Z315 15),Z1254,(R u125 Z2321 125),Z3837⟩,⟨Z575,Z1430,(R (R Z2642 u119 119) u123 123),Z3955⟩,⟨(R u32 Z791 32),(R u107 Z1781 107),(R (R Z3119 u123 123) u128 128),Z4125⟩,⟨Z1025,(R u56 Z2027 56),Z3596,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u53 Z1039 53),Z2041,Z3618⟩,⟨Z329,Z1264,(R u62 Z2332 62),Z3859⟩,⟨Z599,(R Z1446 u96 96),(R u56 Z2652 56),Z3983⟩,⟨Z818,(R Z1795 u97 97),(R u127 (R u125 Z3163 125) 127),Z4133⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1114 82),(R u107 Z2102 107),Z3697⟩,⟨Z402,(R u82 Z1319 82),(R Z2380 u126 126),Z3885⟩,⟨(R u15 Z634 15),(R u32 Z1502 32),(R (R (R (R u53 Z2724 53) u54 54) u55 55) u61 61),Z4013⟩,⟨(R u82 Z903 82),(R u53 Z1860 53),Z3327,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1176 u95 95),(R u98 Z2163 98),Z3763⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),(R (R Z2483 u108 108) u111 111),Z3915⟩,⟨Z716,(R u32 Z1620 32),(R u125 Z2944 125),Z4040⟩,⟨Z950,(R u98 Z1942 98),Z3488,Z950⟩⟩,⟨⟨Z275,Z1211,(R Z2247 u43 43),Z3809⟩,⟨(R u15 Z529 15),Z1403,(R u98 (R u82 Z2587 82) 98),Z3938⟩,⟨(R u15 Z778 15),(R u98 Z1742 98),(R Z3016 u126 126),Z4088⟩,⟨(R u18 Z985 18),(R (R Z2008 u111 111) u119 119),Z3560,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1052,Z2052,Z3633⟩,⟨Z336,Z1274,(R u62 Z2339 62),Z3868⟩,⟨(R Z614 u108 108),(R (R Z1469 u31 31) u61 61),Z2656,Z3993⟩,⟨Z830,(R u34 Z1802 34),(R (R u62 (R (R Z3199 u54 54) u61 61) 62) u64 64),Z4139⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1121 82),Z2117,Z3732⟩,⟨Z406,(R u82 Z1328 82),(R u63 Z2396 63),Z3898⟩,⟨Z652,(R u62 Z1510 62),(R u56 Z2878 56),Z4020⟩,⟨(R u82 Z910 82),Z1874,Z3337,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1180 u95 95) u119 119),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3774⟩,⟨Z489,Z1375,Z2488,Z3921⟩,⟨Z721,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2965,Z4044⟩,⟨Z962,Z1955,Z3495,Z962⟩⟩,⟨⟨(R Z296 u66 66),Z1235,(R Z2297 u61 61),Z3828⟩,⟨Z546,(R u32 Z1411 32),(R (R Z2616 u55 55) u59 59),Z3945⟩,⟨(R u15 Z782 15),Z1765,Z3091,Z4105⟩,⟨(R u82 Z1000 82),Z2013,Z3577,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1075 u117 117),Z2064,Z3642⟩,⟨(R Z348 u79 79),Z1288,Z2351,Z3876⟩,⟨Z618,(R u125 Z1480 125),Z2681,Z3999⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),Z3317,Z4148⟩⟩,⟨⟨Z174,Z1135,(R u34 Z2128 34),Z3739⟩,⟨(R u1 Z423 1),(R u82 Z1334 82),Z2446,Z3902⟩,⟨Z664,(R u62 (R u32 Z1515 32) 62),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4026⟩,⟨Z917,Z1893,Z3424,Z917⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1187 32),Z2235,Z3789⟩,⟨(R Z506 u66 66),(R (R Z1390 u95 95) u123 123),(R (R Z2539 u97 97) u117 117),Z3926⟩,⟨(R u15 Z726 15),(R u34 (R u1 Z1668 1) 34),(R u62 Z2972 62),Z4055⟩,⟨Z967,(R Z1979 u55 55),Z3517,Z967⟩⟩,⟨⟨(R u15 Z308 15),Z1247,Z2307,Z3832⟩,⟨(R u107 Z558 107),Z1424,Z2630,Z3952⟩,⟨(R u15 Z786 15),Z1778,(R (R Z3096 u59 59) u64 64),Z4111⟩,⟨(R u82 Z1010 82),(R u56 Z2019 56),Z3591,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1087 18),(R Z2088 u43 43),Z3680⟩,⟨Z398,(R u18 Z1299 18),Z2362,Z3881⟩,⟨(R u15 Z630 15),(R u125 Z1493 125),(R Z2699 u120 120),Z4005⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),Z3321,Z4156⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3758⟩,⟨(R u65 Z437 65),Z1344,(R Z2459 u64 64),Z3909⟩,⟨(R Z668 u79 79),(R (R Z1548 u96 96) u126 126),(R (R Z2933 u59 59) u61 61),Z4032⟩,⟨Z935,(R u34 Z1910 34),Z3463,Z935⟩⟩,⟨⟨(R u65 Z237 65),(R u56 (R u32 Z1197 32) 56),Z2241,Z3801⟩,⟨(R u15 Z513 15),(R u32 Z1395 32),(R u34 (R u18 Z2561 18) 34),Z3932⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1735 98),Z2994,Z4059⟩,⟨(R u18 Z972 18),Z1985,Z3540,(R u18 Z972 18)⟩⟩,⟨⟨(R u15 Z317 15),Z1256,(R Z2324 u111 111),Z3848⟩,⟨Z592,Z1436,(R Z2644 u123 123),Z3958⟩,⟨(R u32 Z793 32),(R u107 Z1789 107),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4126⟩,⟨(R u53 Z1027 53),(R u56 Z2028 56),Z3613,(R u53 Z1027 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u53 Z1043 53),Z2042,Z3619⟩,⟨Z330,Z1265,Z2333,Z3860⟩,⟨Z605,Z1447,(R u56 Z2653 56),Z3984⟩,⟨Z821,Z1799,(R u127 (R u125 Z3166 125) 127),Z4134⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1115 82),(R u107 Z2103 107),Z3703⟩,⟨Z403,(R u82 Z1322 82),(R u63 Z2385 63),Z3886⟩,⟨Z643,(R u32 Z1503 32),(R (R (R u53 Z2726 53) u55 55) u61 61),Z4014⟩,⟨(R u82 Z906 82),(R u53 Z1866 53),Z3328,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1177 u95 95) u119 119),(R Z2166 u108 108),Z3764⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3916⟩,⟨Z718,(R u32 Z1623 32),(R u125 Z2955 125),Z4041⟩,⟨Z952,(R u98 Z1943 98),Z3489,Z952⟩⟩,⟨⟨Z281,Z1214,Z2276,Z3823⟩,⟨(R Z536 u43 43),Z1404,Z2594,Z3941⟩,⟨(R u15 Z779 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3071,Z4097⟩,⟨(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),Z3572,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1057,Z2055,Z3637⟩,⟨Z342,Z1282,(R u62 Z2341 62),Z3873⟩,⟨(R Z615 u108 108),(R (R Z1470 u31 31) u61 61),(R u56 Z2664 56),Z3994⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4141⟩⟩,⟨⟨(R u65 Z129 65),Z1129,(R u34 Z2119 34),Z3733⟩,⟨(R u1 Z417 1),(R u82 Z1329 82),(R u63 (R u15 Z2398 15) 63),Z3899⟩,⟨Z653,(R u32 Z1512 32),(R (R u56 (R (R Z2880 u54 54) u55 55) 56) u64 64),Z4022⟩,⟨(R u82 Z912 82),Z1880,Z3339,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1181 u95 95) u119 119),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3784⟩,⟨Z491,Z1381,(R u53 Z2499 53),Z3922⟩,⟨Z722,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u62 Z2966 62),Z4047⟩,⟨Z963,Z1958,Z3496,Z963⟩⟩,⟨⟨Z300,Z1236,(R Z2299 u61 61),Z3829⟩,⟨(R u107 Z547 107),(R u32 Z1412 32),(R (R Z2619 u55 55) u59 59),Z3947⟩,⟨(R u32 (R u15 Z783 15) 32),(R Z1768 u43 43),(R (R Z3092 u59 59) u64 64),Z4106⟩,⟨(R u82 Z1007 82),(R u56 Z2014 56),Z3579,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1076,Z2070,Z3644⟩,⟨Z353,(R u18 Z1290 18),Z2356,Z3877⟩,⟨(R u15 Z621 15),(R u125 Z1482 125),Z2682,Z4000⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z3318,Z4149⟩⟩,⟨⟨Z176,Z1141,(R u34 Z2131 34),Z3741⟩,⟨(R u1 Z424 1),Z1337,Z2448,Z3904⟩,⟨(R Z665 u79 79),(R u62 (R u32 Z1516 32) 62),Z2912,Z4027⟩,⟨Z922,(R (R Z1901 u97 97) u117 117),Z3445,Z922⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1190 32),Z2236,Z3794⟩,⟨(R Z509 u66 66),(R (R Z1392 u95 95) u123 123),Z2541,Z3928⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1669 1) 34),(R u62 Z2977 62),Z4056⟩,⟨Z969,(R Z1982 u55 55),Z3524,Z969⟩⟩,⟨⟨(R u15 Z309 15),Z1248,(R u125 Z2308 125),Z3833⟩,⟨(R Z559 u79 79),Z1428,Z2636,Z3953⟩,⟨(R u32 (R u15 Z787 15) 32),Z1779,Z3112,Z4112⟩,⟨(R u82 Z1011 82),(R u56 Z2021 56),Z3594,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1103 82),(R u107 Z2091 107),Z3682⟩,⟨Z399,(R u18 Z1303 18),Z2364,Z3882⟩,⟨(R u15 Z631 15),(R Z1494 u95 95),(R u53 Z2719 53),Z4006⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1850 u108 108),Z3323,Z4165⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3759⟩,⟨(R u65 Z443 65),Z1349,(R Z2460 u64 64),Z3910⟩,⟨(R Z670 u79 79),(R (R Z1552 u96 96) u126 126),(R (R Z2934 u59 59) u61 61),Z4034⟩,⟨Z937,(R u34 Z1916 34),Z3464,Z937⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1199 32),Z2242,Z3803⟩,⟨(R u15 Z517 15),(R u32 Z1399 32),(R u98 (R u82 Z2577 82) 98),Z3933⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1736 98),Z2995,Z4062⟩,⟨(R u18 Z974 18),Z1991,Z3543,(R u18 Z974 18)⟩⟩,⟨⟨(R u15 Z318 15),Z1259,Z2329,Z3849⟩,⟨Z593,Z1440,(R (R Z2645 u119 119) u123 123),Z3959⟩,⟨(R u32 Z796 32),(R u107 Z1790 107),(R (R Z3121 u108 108) u123 123),Z4127⟩,⟨(R u53 Z1032 53),(R u56 Z2030 56),Z3614,(R u53 Z1032 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1044,Z2044,Z3620⟩,⟨Z332,Z1267,(R u62 Z2335 62),Z3861⟩,⟨Z608,Z1453,(R u56 Z2654 56),Z3985⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1800 34),(R (R u125 (R Z3175 u117 117) 125) u126 126),Z4135⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1119 82),(R u107 Z2106 107),Z3706⟩,⟨Z404,(R u82 Z1323 82),(R u63 Z2390 63),Z3895⟩,⟨Z650,(R u62 (R u32 Z1504 32) 62),(R (R (R Z2800 u117 117) u120 120) u126 126),Z4017⟩,⟨(R u82 Z907 82),(R u53 Z1868 53),Z3333,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1178 u119 119),(R u107 Z2211 107),Z3765⟩,⟨Z455,Z1369,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3918⟩,⟨Z719,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u125 Z2957 125),Z4042⟩,⟨Z960,(R u98 Z1944 98),Z3491,Z960⟩⟩,⟨⟨Z287,(R (R Z1230 u96 96) u120 120),Z2281,Z3826⟩,⟨Z541,(R u32 Z1406 32),Z2597,Z3943⟩,⟨(R u32 (R u15 Z780 15) 32),Z1746,Z3085,Z4099⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),Z3574,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1063,(R Z2060 u120 120),Z3639⟩,⟨Z345,Z1285,(R u62 Z2343 62),Z3874⟩,⟨(R Z616 u108 108),(R (R Z1471 u31 31) u61 61),(R u56 Z2665 56),Z3997⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R (R u62 (R (R Z3201 u54 54) u61 61) 62) u64 64),Z4142⟩⟩,⟨⟨(R u65 Z130 65),Z1130,(R u34 Z2122 34),Z3735⟩,⟨(R u1 Z420 1),(R u82 Z1331 82),(R u63 (R u15 Z2402 15) 63),Z3900⟩,⟨Z654,(R u62 (R u32 Z1513 32) 62),(R (R u56 (R (R Z2881 u54 54) u55 55) 56) u64 64),Z4024⟩,⟨(R u82 Z914 82),Z1882,Z3341,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1182,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3786⟩,⟨Z497,(R Z1388 u95 95),Z2512,Z3923⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),Z2968,Z4048⟩,⟨Z964,Z1962,Z3498,Z964⟩⟩,⟨⟨(R u15 Z302 15),Z1239,(R Z2300 u61 61),Z3830⟩,⟨(R u107 Z548 107),(R u32 Z1413 32),(R (R Z2620 u55 55) u59 59),Z3949⟩,⟨(R u15 Z784 15),(R Z1770 u43 43),(R (R Z3093 u59 59) u64 64),Z4107⟩,⟨(R u82 Z1008 82),Z2016,Z3582,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1077 18),Z2083,Z3651⟩,⟨Z384,(R u18 Z1293 18),Z2357,Z3879⟩,⟨(R u15 Z622 15),Z1490,Z2693,Z4002⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),Z3319,Z4150⟩⟩,⟨⟨Z184,(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),Z3749⟩,⟨(R u1 Z426 1),Z1341,Z2453,Z3906⟩,⟨(R Z666 u79 79),Z1532,Z2921,Z4028⟩,⟨Z926,(R (R Z1903 u97 97) u117 117),Z3460,Z926⟩⟩,⟨⟨(R u65 Z232 65),(R u56 (R u32 Z1191 32) 56),Z2239,Z3799⟩,⟨(R Z510 u66 66),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3930⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 Z1719 34),(R u62 Z2978 62),Z4057⟩,⟨Z970,(R Z1983 u55 55),Z3525,Z970⟩⟩,⟨⟨(R u15 Z314 15),Z1251,(R u125 Z2319 125),Z3835⟩,⟨Z565,Z1429,(R (R Z2641 u119 119) u123 123),Z3954⟩,⟨(R u32 Z789 32),(R u107 Z1780 107),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4124⟩,⟨Z1023,(R u56 Z2025 56),Z3595,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1107 82),(R u107 Z2093 107),Z3684⟩,⟨Z400,(R u18 Z1306 18),Z2368,Z3883⟩,⟨(R u15 Z632 15),Z1500,(R (R (R (R u53 Z2721 53) u54 54) u55 55) u61 61),Z4011⟩,⟨(R u82 Z901 82),Z1852,Z3324,(R u82 Z901 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1156,(R u98 Z2160 98),Z3761⟩,⟨(R u65 Z446 65),(R (R Z1363 u31 31) u59 59),Z2476,Z3911⟩,⟨Z671,(R u32 Z1617 32),(R (R Z2935 u59 59) u61 61),Z4036⟩,⟨Z940,(R u98 Z1932 98),Z3465,Z940⟩⟩,⟨⟨(R u65 Z239 65),(R u56 (R u32 Z1200 32) 56),Z2243,Z3805⟩,⟨(R u15 Z518 15),(R u32 Z1400 32),(R u98 (R u82 Z2583 82) 98),Z3934⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1737 98),Z3001,Z4063⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),Z3553,(R u18 Z981 18)⟩⟩,⟨⟨(R u15 Z320 15),Z1260,Z2330,Z3854⟩,⟨Z594,(R Z1441 u96 96),(R (R Z2646 u119 119) u123 123),Z3981⟩,⟨Z814,Z1791,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4130⟩,⟨Z1037,(R u56 Z2031 56),Z3615,Z1037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
