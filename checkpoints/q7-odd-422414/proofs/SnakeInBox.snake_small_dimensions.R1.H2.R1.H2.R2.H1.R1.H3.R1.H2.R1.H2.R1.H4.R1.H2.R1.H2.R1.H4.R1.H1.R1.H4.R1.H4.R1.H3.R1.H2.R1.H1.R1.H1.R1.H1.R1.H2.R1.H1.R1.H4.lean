import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1238218 : Store4 := (node (node (node (node (node (lf 1138823) (lf 59380809351210) (lf 1138823) (lf 1138823)) (node (lf 123708011454621) (lf 11677319198) (lf 123708011454621) (lf 123708011454621)) (lf 103366643761306) (lf 14564368595)) (node (node (lf 13624500363) (lf 15570960560) (lf 13624500363) (lf 13624500363)) (node (lf 1908921) (lf 105564793733166) (lf 1908921) (lf 1908921)) (lf 385055) (lf 66526963769369)) (node (node (lf 14161240211) (lf 136355885498580) (lf 14161240211) (lf 14161240211)) (node (lf 1450159) (lf 12214550582) (lf 1450159) (lf 1450159)) (lf 8486466154191170060422) (lf 139103053717661)) (node (node (lf 1269787) (lf 139104597278908) (lf 1269787) (lf 1269787)) (node (lf 100617260679318) (lf 136352327729216) (lf 100617260679318) (lf 100617260679318)) (lf 1712209) (lf 133606435250403))) (node (node (node (lf 1597579) (lf 129758144512202) (lf 1597579) (lf 1597579)) (node (lf 1008894837687255184) (lf 1597470) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139101174472891) (lf 16443449557)) (node (node (lf 96216999387275) (lf 134156727894194) (lf 96216999387275) (lf 96216999387275)) (node (lf 58827831894059) (lf 11677679662) (lf 58827831894059) (lf 58827831894059)) (lf 106115490054320) (lf 136904298930377)) (node (node (lf 47830836387863) (lf 66528238829624) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460881) (lf 136351656640566) (lf 12953460881) (lf 12953460881)) (lf 1663051) (lf 1843407)) (node (node (lf 102814874558603) (lf 100065222246416) (lf 102814874558603) (lf 102814874558603)) (lf 106115288719513) (lf 15101206735) (lf 57181517660230))) (node (node (node (lf 11208351879) (lf 16980484331) (lf 11208351879) (lf 11208351879)) (node (lf 15503646887) (lf 15033171998) (lf 15503646887) (lf 15503646887)) (lf 532535) (lf 48384350666774)) (node (node (lf 113811198697607) (lf 133605831098546) (lf 113811198697607) (lf 113811198697607)) (node (lf 102266259726474) (lf 133052584837166) (lf 102266259726474) (lf 102266259726474)) (lf 1663171) (lf 50583642390554)) (node (node (lf 118209782145171) (lf 136905573990584) (lf 118209782145171) (lf 118209782145171)) (node (lf 133602945163411) (lf 13087801408) (lf 133602945163411) (lf 133602945163411)) (lf 14832738507) (lf 53332488683600)) (node (node (lf 1318945) (lf 100065759117336) (lf 1318945) (lf 1318945)) (lf 12953526425) (lf 15101206729) (lf 127008761233574))) (node (node (node (lf 10403045515) (lf 15906513073) (lf 10403045515) (lf 10403045515)) (node (lf 1515687) (lf 16643981342) (lf 1515687) (lf 1515687)) (lf 483375) (lf 1777753)) (node (node (lf 10403111059) (lf 136905641320661) (lf 10403111059) (lf 10403111059)) (node (lf 96768768688270) (lf 105565330604086) (lf 96768768688270) (lf 96768768688270)) (lf 116561924391106) (lf 68725718605853)) (node (node (lf 963870386017198226) (lf 68727262117948) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 828762948696850582) (lf 123158187999296) (lf 828762948696850582) (lf 828762948696850582)) (lf 43985767284750) (lf 15101206689)) (node (node (lf 35736342700049) (lf 100066027552796) (lf 35736342700049) (lf 35736342700049)) (lf 103916399583387) (lf 63228026216531) (lf 16712016103)))) (node (node (node (node (lf 1204359) (lf 58830449360938) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 12214255646) (lf 106113677861009) (lf 106113677861009)) (lf 102816283967642) (lf 14832804051)) (node (node (lf 112159850864778) (lf 1990771) (lf 112159850864778) (lf 112159850864778)) (node (lf 1908873) (lf 13087653934) (lf 1908873) (lf 1908873)) (lf 1581121) (lf 136903762043093)) (node (node (lf 7748434236364146507923) (lf 138554908754132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 123157516910646) (lf 12953460911) (lf 12953460911)) (lf 14564335817) (lf 139103053652125)) (node (node (lf 50029859676187) (lf 139104060407996) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515577) (lf 15033172058) (lf 1515577) (lf 1515577)) (lf 53331750412305) (lf 128658297348290))) (node (node (node (lf 1597587) (lf 129758144512170) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 13825064990) (lf 12282355879) (lf 12282355879)) (lf 139100906021021) (lf 16443482325)) (node (node (lf 96216999387271) (lf 134156727763122) (lf 96216999387271) (lf 96216999387271)) (node (lf 102816082649227) (lf 123156980039726) (lf 102816082649227) (lf 102816082649227)) (lf 106115489988768) (lf 136903761928345)) (node (node (lf 118207768879251) (lf 136905641107641) (lf 118207768879251) (lf 118207768879251)) (node (lf 63225878470707) (lf 138550679928886) (lf 63225878470707) (lf 63225878470707)) (lf 58829979639883) (lf 1761487)) (node (node (lf 85772310036618) (lf 105562780467216) (lf 85772310036618) (lf 85772310036618)) (lf 136902151184567) (lf 14027448465) (lf 127558852821190))) (node (node (node (lf 13355835527) (lf 15906726093) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 15435874334) (lf 100617059360903) (lf 100617059360903)) (lf 532527) (lf 47834259308566)) (node (node (lf 927820697673220230) (lf 2007157) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 128654538793098) (lf 136351119769646) (lf 128654538793098) (lf 128654538793098)) (lf 1728707) (lf 50033282596890)) (node (node (lf 118209782145159) (lf 136904768684216) (lf 118209782145159) (lf 118209782145159)) (node (lf 133603213598867) (lf 113262583201856) (lf 133603213598867) (lf 133603213598867)) (lf 14832771277) (lf 53332488683552)) (node (node (lf 53328528793625) (lf 105563317338136) (lf 53328528793625) (lf 53328528793625)) (lf 16711688377) (lf 14027399313) (lf 1908841))) (node (node (node (lf 11476787339) (lf 15839592656) (lf 11476787339) (lf 11476787339)) (node (lf 1908903) (lf 16912449566) (lf 1908903) (lf 1908903)) (lf 483359) (lf 66526963769431)) (node (node (lf 12013723795) (lf 139104664576213) (lf 12013723795) (lf 12013723795)) (node (lf 96768768655502) (lf 13087719478) (lf 96768768655502) (lf 96768768655502)) (lf 1630279) (lf 68725987057693)) (node (node (lf 963870386017198214) (lf 68726725247036) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101167352135846) (lf 126456722931776) (lf 101167352135846) (lf 101167352135846)) (lf 14027448463) (lf 1013430876934635680)) (node (node (lf 53330676293657) (lf 10469720092) (lf 53330676293657) (lf 53330676293657)) (lf 102816351084699) (lf 133605092925651) (lf 2040041)))) (node (node (node (node (lf 1597575) (lf 130307900334283) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 12482723870) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 16443416787)) (node (node (lf 1171471) (lf 63779392733234) (lf 1171471) (lf 1171471)) (node (lf 1044936280432230536) (lf 113261375242286) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 106115557171361) (lf 136904298930389)) (node (node (lf 117108257235091) (lf 138555110105300) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581233) (lf 128655075131446) (lf 1581233) (lf 1581233)) (lf 15638143177) (lf 1008927826794610844)) (node (node (lf 50031738740763) (lf 9663922192) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136281) (lf 16912449626) (lf 66524279136281) (lf 66524279136281)) (lf 14027448525) (lf 133056343859394))) (node (node (node (lf 106662426919046) (lf 129207784521898) (lf 106662426919046) (lf 106662426919046)) (node (lf 11745419399) (lf 14362001438) (lf 11745419399) (lf 11745419399)) (lf 138551351550108) (lf 48384350765126)) (node (node (lf 113811198713999) (lf 1099011914909499570) (lf 113811198713999) (lf 113811198713999)) (node (lf 129205167055019) (lf 126455514972206) (lf 129205167055019) (lf 129205167055019)) (lf 106115221553312) (lf 8265118743802991411352)) (node (node (lf 100615582834823) (lf 136905574121688) (lf 100615582834823) (lf 100615582834823)) (node (lf 102816619585683) (lf 105565599039546) (lf 102816619585683) (lf 102816619585683)) (lf 129206509478091) (lf 15034138830)) (node (node (lf 121506840682651) (lf 10200793112) (lf 121506840682651) (lf 121506840682651)) (lf 12416639129) (lf 15101206733) (lf 127558852821158))) (node (node (node (lf 11208417415) (lf 16980484301) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 15704342558) (lf 127005875364007) (lf 127005875364007)) (lf 532511) (lf 14564384967)) (node (node (lf 114909770817679) (lf 68727597867123) (lf 114909770817679) (lf 114909770817679)) (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (lf 1859779) (lf 68725987057755)) (node (node (lf 819738705199775878) (lf 2072701) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 102266796662930) (lf 117660629778496) (lf 102266796662930) (lf 102266796662930)) (lf 15906513101) (lf 53332488618016)) (node (node (lf 53328528793617) (lf 10469228572) (lf 53328528793617) (lf 53328528793617)) (lf 1531963) (lf 15101206673) (lf 16712016103))) (node (node (node (lf 11476885643) (lf 15839592624) (lf 11476885643) (lf 11476885643)) (node (lf 1515697) (lf 100067235512366) (lf 1515697) (lf 1515697)) (lf 450607) (lf 53332287348761)) (node (node (lf 14161207443) (lf 139104933028053) (lf 14161207443) (lf 14161207443)) (node (lf 96218677297294) (lf 113261912113206) (lf 96218677297294) (lf 96218677297294)) (lf 56630687948871) (lf 139103322218709)) (node (node (lf 119307817394327) (lf 139104597410012) (lf 119307817394327) (lf 119307817394327)) (node (lf 101167352135830) (lf 128655746220096) (lf 101167352135830) (lf 101167352135830)) (lf 13893198023) (lf 1859683)) (node (node (lf 53330676293649) (lf 123155772080156) (lf 53330676293649) (lf 53330676293649)) (lf 103366643826858) (lf 133604958691475) (lf 1908937)))) (node (node (node (node (lf 1204363) (lf 130307900334251) (lf 1204363) (lf 1204363)) (node (lf 123708011454609) (lf 12885426206) (lf 123708011454609) (lf 123708011454609)) (lf 106115557187741) (lf 14832836821)) (node (node (lf 43432789811215) (lf 134156727894226) (lf 43432789811215) (lf 43432789811215)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (lf 106115557105825) (lf 136903762026649)) (node (node (lf 1237015) (lf 66528238960696) (lf 1237015) (lf 1237015)) (node (lf 1450129) (lf 133053121708086) (lf 1450129) (lf 1450129)) (lf 14564270217) (lf 1843415)) (node (node (lf 102814874558611) (lf 95667175669776) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526455) (lf 138553498501216) (lf 12953526455) (lf 12953526455)) (lf 14027448521) (lf 133056612294850))) (node (node (node (lf 10134610055) (lf 1941613) (lf 10134610055) (lf 10134610055)) (node (lf 12282290311) (lf 737310) (lf 12282290311) (lf 12282290311)) (lf 532539) (lf 48384350765078)) (node (node (lf 113811198697611) (lf 1099011914909499570) (lf 113811198697611) (lf 113811198697611)) (node (lf 129205167022219) (lf 128654538260526) (lf 129205167022219) (lf 129205167022219)) (lf 1630403) (lf 50583642456090)) (node (node (lf 118209782161559) (lf 136905574121656) (lf 118209782161559) (lf 118209782161559)) (node (lf 133603213631667) (lf 13087752250) (lf 133603213631667) (lf 133603213631667)) (lf 927853687049044106) (lf 1843297)) (node (node (lf 8117414155484147122316) (lf 95667712540696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16711622839) (lf 14027432081) (lf 127558852591782))) (node (node (node (lf 13356032135) (lf 138554371817676) (lf 13356032135) (lf 13356032135)) (node (lf 1450151) (lf 16241279006) (lf 1450151) (lf 1450151)) (lf 483383) (lf 14564384919)) (node (node (lf 12013707411) (lf 139104933028083) (lf 12013707411) (lf 12013707411)) (node (lf 96768768688294) (lf 102266795671606) (lf 96768768688294) (lf 96768768688294)) (lf 1745101) (lf 53332555816989)) (node (node (lf 963853893275631750) (lf 68727262249020) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107957911) (lf 12885639232) (lf 101717107957911) (lf 101717107957911)) (lf 43985767317518) (lf 53332220182560)) (node (node (lf 53330676293663) (lf 95667980976156) (lf 53330676293663) (lf 53330676293663)) (lf 103916399648939) (lf 1728595) (lf 1908967))) (node (node (node (lf 13624369291) (lf 15839396016) (lf 13624369291) (lf 13624369291)) (node (lf 1908913) (lf 102266258800686) (lf 1908913) (lf 1908913)) (lf 450591) (lf 66526426882073)) (node (node (lf 12013756563) (lf 138555110105330) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 117659958689846) (lf 12953460911) (lf 12953460911)) (lf 7896134315035445444742) (lf 139103322218701)) (node (node (lf 7969822186296669536392) (lf 139104597409980) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101167352037526) (lf 133053792796736) (lf 101167352037526) (lf 101167352037526)) (lf 936862535504150670) (lf 63229100089443)) (node (node (lf 106113677893785) (lf 138548935098396) (lf 106113677893785) (lf 106113677893785)) (lf 103366643826842) (lf 963886882651390098) (lf 59380809351242)))))
set_option maxRecDepth 65536 in
private def p1238218 : Prog := (q (q (q (q (q (q (q (q (w 0xba6070809901b9 0x136026809301bd 0xae615c811f050d 0x86a175c0d30019) (w 0x31409642ed8422 0x45e08b828485df 0x1a603380690019 0x32178c2d10019)) (q (w 0x6f409c42cf859e 0x46c14341bf837e 0xaec006410f821e 0xafc0cd82c88577) (w 0x2fc14e42bf8586 0x2ac01780bc85e7 0x446088828285eb 0x82a17bc0c30251))) (q (q (w 0x27c12942f983c2 0xa0408d829e85f7 0x48408c828485fb 0x2540f7411985fa) (w 0xa1c0898280812b 0x45409082a08227 0x4d40f841138226 0xa8c00641ef825e)) (q (w 0xa5c0ef829485fb 0xbc05580b883bf 0xc0604d822085ff 0x882181c0bf0175) (w 0xaca0a2c143028a 0xb8a182c2a70336 0x9f613e82e70372 0x85a171c19f0491)))) (q (q (q (w 0x85e110821d02aa 0x33407f42e78142 0xc260598102860f 0x95a185c2350531) (w 0xc2c14d430d820a 0xc3e0b381388617 0x922188c0e70251 0x27c10f43138466)) (q (w 0x51c09c43158436 0x6a409c41478312 0xc5e0b881388353 0x40a18cc0cf01c1) (w 0x62412e431b819e 0xc7e11b825c863b 0xc8612680a104a1 0x872191c0cf0461))) (q (q (w 0x6940d44325818a 0xc5e0b683168353 0xc9e0a580630361 0x882194c16303ad) (w 0x26c0f84097812e 0x4b2196c1eb0657 0x67c0c840c98192 0xcbe08f82808323)) (q (w 0x1cc0eb4331853a 0xc840cc81a704de 0x5ac13343338472 0xccc18281d700ea) (w 0x8e40d183208667 0x73e0e781cc8347 0x46418dc0af0635 0x7b219bc331066b))))) (q (q (q (q (w 0xce60f0809103ee 0xad219dc1a103a5 0x8cc11d810504b2 0x9dc11580fd036e) (w 0xa8c08c8069019e 0x740e382ab0552 0xcca19ec331066e 0x57c14082ab02c2)) (q (w 0x15a0afc0190392 0x39c09680dd010a 0x3f411d810d018a 0x46403480cf0456) (w 0x1c15181cf0556 0x50419b815f003a 0xcc419c82a3067a 0x354186810080af))) (q (q (w 0x8cc11d82b5066a 0x7c10282270462 0x83c00380570042 0x8c41038102803f) (w 0x3c4064405785d6 0x1dc13782670542 0x1a6038807300ea 0x46203bc1bb03a5)) (q (w 0xba202bc2a300ae 0xa7406880570072 0xa8c00f800d065e 0x15e0858276803f) (w 0x40c03581070225 0xc8c067820701fa 0x7c08c80030002 0x408f829c8003)))) (q (q (q (w 0x5840ea40018502 0x3260b081d0803f 0x34613b81b90361 0xa7206ac0c50251) (w 0x42e08c811f019e 0xa8c00082130271 0x43609e818c8003 0x50608981090231)) (q (w 0x4e40c281810641 0x57e00082a30426 0xa040e7c06903a5 0xaa40da815f060a) (w 0x4e40bd8211056a 0x57e00082a30426 0x2140ed82190259 0x67c137811301e2))) (q (q (w 0x4f419082b3031a 0x57c15581c9054a 0x60c0c2818102ee 0x84c09c817b054e) (w 0x57e15680010546 0x7e40f6809904a5 0x7b400b813e8307 0x7d4126401783d6)) (q (w 0x7840fb8016831b 0x6d418281ce83a3 0x7440e482810556 0x6040c282a9031a) (w 0x84c15a813902f6 0x57c00082a30422 0x1ee03d81d68003 0x89a0afc1b503a9)))))) (q (q (q (q (q (w 0x914113418d83ba 0x1ce03981d2839f 0xa7a0e8c16d0629 0x15e032806300ae) (w 0x57c15a814104c5 0xaac133828100ea 0x58418b815302de 0xa8c09c8001062a)) (q (w 0x99c013815880cb 0x19603282a880eb 0x1cc13741598346 0xa041908199034e) (w 0x1ce0328239036a 0xa940f9813d03d1 0xaac0d481c9049a 0x77409b82a300e6))) (q (q (w 0xa9c0328239044e 0xc82039c2ad02b2 0x1cc15a831f030e 0xaa403282390002) (w 0x326064831480e7 0xa020acc0850225 0x6f412e410b8216 0x5be085822a82bf)) (q (w 0xc540ba816100e9 0x7241528281027a 0x3220bac2ad00eb 0xaac18282a9036a) (w 0x5bc11d82b502ea 0x40328073054e 0xc54034801e80e7 0x5bc11d82b5036a)))) (q (q (q (w 0x71c15582810552 0x7e000806500e6 0x2c2032c10701fd 0xa8c0a7406981ee) (w 0xcb2039c1370042 0x82417c807302ba 0x1ce00f800103c2 0x7ac00b81950305)) (q (w 0x1a413181cf03f2 0x54417c82310042 0xa8c0398139029a 0x7c00081e10412) (w 0x1a607380dc803f 0x942039c063035d 0x403a40b181d6 0x79203ac2a7055a))) (q (q (w 0x4cc0bf40c9826a 0x4be097813e8267 0x78a098c131029d 0xa24006413f826a) (w 0x4e40bd8074829b 0x74203ac2a3003e 0xcaa03ac0750002 0x4dc0998003025e)) (q (w 0x71c0e480170262 0x78417c82090042 0xa8c000801f00ea 0x7e00e80b2802f) (w 0x10600380410611 0x1d611481850461 0x46411880410265 0x41c06840418216))))) (q (q (q (q (w 0x29c08180fd00c2 0x1d4030c1dd0406 0x52c08c810b0226 0xa941518139055e) (w 0x29e00b82a90392 0x6cc0ff81770319 0x9840af8057041e 0x29c15a81bf0476)) (q (w 0x52c14082a30272 0xabc15481c9054a 0x1840894057802e 0x52c08580410232) (w 0x94a020c017055e 0x1041524061813a 0x15c09b81c70392 0x3fc00f80fc8083))) (q (q (w 0xad408c810b0282 0x98a00bc0170082 0x14c17e401f8212 0x5c154404180a2) (w 0x15e0bc8072802f 0x87a053c1c7054d 0x63a059c25b041e 0xa04068c19f0092)) (q (w 0x344137412f84de 0x5e40ac812e81a3 0x4ce008800c825f 0xa7406880e905dd) (w 0x71c1538113023e 0x71c15381790502 0x34600b82b10566 0x5c158812f014d)))) (q (q (q (w 0x3a60bc810c814f 0xaa415980a701a1 0x94c04f812c814f 0x44c08f829d01d6) (w 0x4e405381a50502 0x6e403940d18546 0xa04089808104ee 0x5e415340738552)) (q (w 0x5c15881c700e6 0x2c200bc2a901a2 0x5c15a8113047a 0xcc41518139034a) (w 0x70c09c4017814e 0x61c18e40738382 0x2c60848100814f 0x55a068c0cf01b5))) (q (q (w 0x6ec0ea410d8296 0x6ac0d38138825f 0x186030821c826f 0x182070c0cd01c1) (w 0x962030c21103f6 0x594187414f846a 0x55e0fb832482a3 0x63a069c0d30205)) (q (w 0x6dc0d8415982f2 0x57e083811882bb 0x90a0b2c10b0561 0xa720b7c24f0312) (w 0xa04085811f01b6 0x5d60dd82588217 0xb220bbc1a103ad 0xac05d417b8342))))))) (q (q (q (q (q (q (w 0x40401f80fc82ff 0x2a60548200807f 0x7c20c1c03b0019 0xa0a009c0110026) (w 0x59208ec121023a 0x45c14141658242 0x6401f814c822f 0x40405c80b70022)) (q (w 0x2dc00c8132830b 0x46c15b41338172 0x45e08b8187823e 0xcc20a5c14b02b9) (w 0x454088411d823a 0x9020c6c2b90223 0x62e131825f0316 0x8cc1858229052d))) (q (q (w 0x8a403a8244832b 0x3c4076818c80eb 0x3c60dd814e81db 0x6ec0d1c16303a9) (w 0x69e0b1810c834b 0xb520d5c1b9029d 0x2da09ec2db027a 0x9fa0d7c09d0132)) (q (w 0x8820d8c1b5036e 0x6ec19d41b3862e 0x9ec0dd82e4836f 0xbcc09641b18362) (w 0x6fe04c80ba837b 0x70615d811f0299 0xb0a0d8c1b104f9 0x9220e1c291023e)))) (q (q (q (w 0xa6414b81a10616 0x746095818c839f 0x85a0e9c1b90581 0x2840d781d5815a) (w 0x7440c6810903b7 0x30c0c6812d023a 0x2da0e8c18d023a 0x9540ed41d583aa)) (q (w 0x47405a81bd023a 0x4aa05ac11f031a 0x63405a82cb0212 0x63408e80bf023e) (w 0x2fe0e38290816b 0x2ac006808d02fd 0xa4006412b8512 0xa2409580b90056))) (q (q (w 0x4ae0dc828e8053 0x5fe00780150175 0x93c0528155028d 0x7ec0458253043a) (w 0x296144821901de 0x37c06d817f0305 0xa440d48250828f 0x96c12b81b50616)) (q (w 0x6320aac29b0512 0x6f609181b581de 0x9240d080ed04d9 0xa620edc2330522) (w 0x4a20dec1db037a 0x54c0e241db8212 0x7160d3828e82a7 0x6d20eec0f303b5))))) (q (q (q (q (w 0x6d60fd824f01e6 0x8820f0c1df0449 0x44c060821d014a 0x29609181fb0222) (w 0x29414380c503b5 0x6f2052c1b50496 0x3cc04e82870366 0xc84129823d01c6)) (q (w 0x29614481fb014a 0xa0c14980cb03c1 0x79c04c80ef03da 0x7ec144806104a6) (w 0xa1411b82970466 0x43a030c321014a 0x32e142824f01e6 0xa4c14081df0151))) (q (q (w 0x25c0f6820f0182 0x8dc0f3821b0442 0xa2417682950196 0x1f40eb4097850a) (w 0xa2405383170522 0x99414381610332 0x25c06380c50432 0xa1c079824e80fb)) (q (w 0x9b4148823d00f6 0x85409b81a90272 0x664144807d043a 0x29404b814302c2) (w 0xa5a030c1fb00c2 0x94c14c407b845e 0x45a03ec1990336 0x3ac129409781ea)))) (q (q (q (w 0x29e073812c814b 0x6e05d801b016d 0x2a604f809b0175 0x79a063c1fb042d) (w 0x2d40c340cb826a 0x164001805a816b 0x82c010813080b3 0x23418140218412)) (q (w 0x47408080ab0382 0xafc0eb405b831a 0x53400581468223 0x4c60be822c8247) (w 0x4d608780e7012d 0x48c09bc00f01bd 0x46409a80bb0036 0x22c07a811b012e))) (q (q (w 0x25e07a8119012e 0x53207ac0f50231 0x43a08dc031005e 0x25e04b80f50186) (w 0x22c05b80f701b1 0xa1406180e705ee 0x72401940d9812e 0x2ca07ac003010e)) (q (w 0x76c14d81bb020a 0xbdc08382750186 0x17a059c097050a 0x54402280430302) (w 0x41c01680890166 0x2c05180f701f2 0xbdc0ea80f50386 0x76c05d801b016e)))))) (q (q (q (q (q (w 0x3640618097050a 0x20c0db826c8087 0x3d40e180430066 0xa6c06c80710006) (w 0x6c05d810704ea 0x76c0ea81fb0532 0x30c04b828505ee 0x3940ca82468087)) (q (w 0x6940e1808504da 0xa408d82650516 0x7dc09f82990086 0x2b407b81f303f6) (w 0x1c405b80bb03aa 0x76c14d80d90506 0xa1417b810704ea 0x70a021c0c3012e))) (q (q (w 0x8840b081d9025e 0xa6c13a80430136 0x30c17b81db020e 0x3640388097050a) (w 0x11605681848087 0x30c04b828505ce 0xc4c130405f824a 0x38c014808900da)) (q (w 0xa640d08097050a 0x1b6076826d0386 0x9401881c50515 0x1b4014805b04ca) (w 0x11414a800301e6 0x17c0e180c3024a 0x1ba001c097050a 0x8c044816700e6)))) (q (q (q (w 0x2ec10a80350066 0x2c01b821d0442 0x2ac0e080a10132 0x8e076810101fe) (w 0x1b401a80670111 0x28404c82210176 0x8c0768097050a 0x17c09280c301e6)) (q (w 0xe0018097050a 0x28401bc1d90441 0x10c06180d90006 0x30c05381d08087) (w 0x10c0e38058808b 0x114073800301da 0x73a001c097050a 0x3d407281c300ea))) (q (q (w 0x2a40fb8299027e 0x40c0568217018e 0x76c00380390076 0x9b414180030186) (w 0x25c14280450086 0x70c0d2828a80b3 0xa404282ff04ca 0xa6c03880550382)) (q (w 0xbdc083827503b6 0x114021817f0006 0xa60618097050a 0x5d4119830b00f5) (w 0x85c06381f7027e 0x40c04280ad0386 0xe401d803d00b2 0x41402280430052))))) (q (q (q (q (w 0x9d406181db0536 0xa1400182f7020e 0xc2c0ba4029812e 0x1161488043852e) (w 0x22c05b80f701b5 0xc17b802900b3 0xe0618097050a 0x494014c08b01b5)) (q (w 0x16e01d80c30622 0x17e00380f50151 0x882036c12501fd 0xb12037c0c300be) (w 0x2e416080ad021a 0x5a415e8033004e 0x21c134806f02c2 0x30c0bf8003023e))) (q (q (w 0x1e02d8117000e 0xb1416080630295 0x2e415e80ad004f 0x45c044803502d6) (w 0x1be08f82c304f2 0x40c05680c70221 0x1bc076804b03b6 0xec01c80c302c2)) (q (w 0x1c161811700e2 0x1be001811f00b6 0xb2c0fd82bf00ed 0x30c076804b03b6) (w 0x5ec03b404b8586 0x30c0ed82cb03f6 0x12c138806d00e7 0x1c161806f0442)))) (q (q (q (w 0x30c001811f04f2 0x45c038803b0072 0x16c08b806500b6 0x2d2003c03b0072) (w 0xee061812d01ce 0xb3c025c08b0035 0x1c061817f012e 0xbdc02c80030076)) (q (w 0xb2a02cc0c301ce 0xb0c13c8163025e 0x1fc15e81db04d2 0xbfc0768083010a) (w 0x16408b82bb00aa 0x47c061817f000e 0x1e001803b00e2 0x15617f81a30579))) (q (q (w 0x544163813f0261 0xcc0a780ad01ee 0x26c05482c9016e 0x87410f815703f6) (w 0x96412d8233041e 0x6ec02a81c10016 0x76c165807f04f2 0xb0c07682f7020a)) (q (w 0x45c0418269010a 0xc08f803b00e2 0x69415e400b8186 0x2c04680bb0062) (w 0x9a416182790596 0x20c042807f03b6 0xec03880c301da 0x2e001811f022e)))))))) (q (q (q (q (q (q (w 0xaf416283270581 0xb2c13c81d3023e 0x2dc0568109020e 0xc08f80c3022e) (w 0xdc0bb82c280ab 0x284164822102c2 0xc402a82f701e6 0x1c4061808d0176)) (q (w 0x47c00582710076 0x47c01340558006 0x9e08f82c304f2 0x1660b581690111) (w 0x85a02dc1c90111 0x19c17b80a10046 0xec06181070102 0x45c05581c10006))) (q (q (w 0x17c0e1402380aa 0x16411080a100e6 0x1c4061802304f2 0x47c00582710076) (w 0x45c05581c10006 0xcc054405980aa 0xc02a803b010e 0xb0c050807280bf)) (q (w 0x45c01d807100be 0x47c13c800b04e2 0xcc0df405f8006 0x85c0ed8027010e) (w 0x2ac01d80c300be 0x16415e8055022e 0x8e0118003023e 0x9e08b80190201)))) (q (q (q (w 0x41c013803f0381 0x30c05c8055022e 0xb6016805a804f 0x64058809b042d) (w 0x8c05c80b7022e 0x17c11040198186 0xb400c8033006a 0x30c01180b9004e)) (q (w 0x15400580030076 0xec01a83008033 0x2b405c80b70006 0x8e06181170032) (w 0x2dc016c09b006d 0x9c01180890186 0xec08b8019015a 0x22c001c00b0006))) (q (q (w 0x39c003800301be 0x5bc05240038006 0x33c06281dd03f6 0xc08c811d01d6) (w 0x7640cb81ac800f 0x62402e8221028a 0x3ac09680a5049e 0x1c06e81fb018a)) (q (w 0x1e001811d01d6 0x2e17e81210299 0xaa413b8057054d 0x35200cc1210562) (w 0x68411a824901c6 0x9bc15982ab056a 0x38c12440238562 0xa44094830b0342))))) (q (q (q (q (w 0x31414b826d0532 0x1c00180230242 0x8c108818a8047 0x84400f4023800e) (w 0x41c0628310803f 0x9e0018119023a 0x2bc035803900d1 0x9d40db82908067)) (q (w 0x48414d826d0532 0x1c404481730002 0xa3403e8076806b 0x48414d82750522) (w 0x13c0e681670002 0x26c10e8221006a 0x49c09280dd01b6 0x474067803301fa))) (q (q (w 0x1c40018119000e 0x10406f4001804e 0xcc08580188067 0x10a019c11d0242) (w 0xa6c13a829101a2 0x464005808f0066 0x9d2005c1b1023a 0xad2019c29b008a)) (q (w 0xacc13b82ab01e2 0x36c019812102ca 0x18c0ae4035823a 0x48415482770556) (w 0xa3c0aa8296806f 0x84c1068149006e 0x24410e80c9041e 0x8fc08e80350136)))) (q (q (q (w 0xd4000831a806b 0x9c003811d015e 0x31408c8129020a 0x81c10e40358006) (w 0x406880d30136 0xd400580cd00ea 0x9c0628129020a 0xc08c811d000e)) (q (w 0x14400c80328003 0x406e81b1023a 0x41401a800b019a 0xc08e81190252) (w 0x39c01380c5000e 0x54a000c003023a 0x3b4011821f0476 0x504108825f003e))) (q (q (w 0x314013800103b6 0x472000c0030232 0x82005c00301ce 0x55c0b4816d0192) (w 0x6ac14b4019843e 0xa6c14c828f04ea 0x5c400bc0170242 0x5e0fe8016803f)) (q (w 0x84c00b801f0441 0x76c04080070032 0x3140058129020a 0x5e00181190002) (w 0x2c00b802d01a1 0xc08e81190002 0xc08e80a7018a 0x24409f4001818a)))))) (q (q (q (q (q (w 0x594005c0d100ea 0xad413b81ab0562 0x39c09082b30552 0x2e067800a802f) (w 0x2c14b830b04b1 0xa3c14d82750372 0x76c082815f002e 0x46400080e70252)) (q (w 0x3140038003023a 0x44a001c18d0003 0x56414740078002 0x406081128017) (w 0x3406680da802f 0x7b40f780130142 0x3bc17182988027 0xf4146822b0466))) (q (q (w 0xc640bf814d00a2 0x44c055818d019e 0x9b40718097050a 0x4c142401981da) (w 0x67c0054013812e 0x3840288047051a 0x63414b80ed04da 0xa6400c8097050a)) (q (w 0xa2c074828e8017 0x71c1948290803f 0xac145826500f2 0x53404980bb0236) (w 0x25c14280ab050e 0x634076826d0226 0x63404580188043 0x68405f40198226)))) (q (q (q (w 0x63404581128047 0x2c0118020804f 0x9c076826d0532 0x7a010c18d01de) (w 0xa64005819f0236 0x2ec009829301de 0x3b413680ab031a 0xa1405682230196)) (q (w 0x841468113012e 0xa5c089818d0116 0x27404c80b70032 0x2e00180e70226) (w 0x1600280090299 0x5ba004c011026d 0x2c04b828501a2 0x1a008c0610006))) (q (q (w 0xc00880138116 0x6606080b68023 0x26c008401f800e 0xbec05b4011803e) (w 0xc045800b0022 0xe40814007800e 0xc066800b01ba 0x36a008c097050a)) (q (w 0x4e00580030026 0x66001808b0031 0x1c14c812b029d 0x41c13a829b052e) (w 0x33c00c81130282 0xc04b82850026 0x4cc0894007820a 0x1c0808001002e))))) (q (q (q (q (w 0x25c1428011000a 0x5401c814c800b 0x7407d80db01ba 0xc0058097050a) (w 0xc1c0014007800a 0x1e0038097050a 0x24c00480170175 0xc0058007029a)) (q (w 0x25c14281130156 0x2c0144007800a 0x44c00380f70006 0x40028097050a) (w 0x41694003822a 0x6c0a340058006 0x2601880bc800f 0x12005c15b0441))) (q (q (w 0x14407040058392 0x4e060804a8023 0x37a00ac09d0175 0x64a00bc08b035e) (w 0xc400a401982f2 0x2ac07080df001a 0x3c00982f08037 0x440898017017a)) (q (w 0x25c166818d004e 0xac0d3826a801f 0x14c06f8015004a 0x2b4055800d05ba) (w 0xb440138011001e 0x6340898097059a 0x32007c1cb05a6 0x6c00a8009005e)))) (q (q (q (w 0x63a004c0df01c2 0xb7c1398179033a 0x35c0c180cf009a 0x44c04b82cd05a2) (w 0x11c00782d5031a 0x28404e800a801b 0xb5c00680db002a 0xb34089818d0012)) (q (w 0x9c17a82d1012e 0xb3416b800f039a 0x2616c8113012e 0x2e09d80950279) (w 0x642006c2df0032 0x9cc00582e10092 0xa1c07680a101de 0x240e382d5000a))) (q (w 0x32005c18d0226 0x37c068809f008e 0xb5c045800b000e 0x240e3800505aa) (w 0x44c04b82cd05a2 0x8003031a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1238218 : (runProg 5 (evenMask 217) (s1238218,get4 s1238218 0) p1238218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h31 h79 h84 h90 h95 h109 h119 h120 h123 h125 h128 h143
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u66 := Z3894
  have good : Claims4 f s1238218 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z819,(R Z3963 u79 79),Z819,Z819⟩,(R (R Z1497 u95 95) u125 125),(R u98 Z2145 98)⟩,⟨⟨(R u65 Z239 65),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z4019,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,(R u63 (R u31 Z1573 31) 63),Z2242⟩,⟨⟨(R u65 Z450 65),(R (R Z3015 u90 90) u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4040 u109 109),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,Z1796,Z2374⟩,⟨⟨Z618,(R (R Z3226 u125 125) u128 128),Z618,Z618⟩,⟨(R (R Z1393 u95 95) u123 123),Z4077,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2011,Z2525⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2747 u119 119) u125 125),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z825 u79 79),(R Z3968 u79 79),(R Z825 u79 79),(R Z825 u79 79)⟩,Z1530,(R u98 Z2157 98)⟩,⟨⟨Z329,(R (R Z2960 u123 123) u125 125),Z329,Z329⟩,⟨Z1038,(R Z4024 u109 109),Z1038,Z1038⟩,(R (R Z1654 u95 95) u128 128),Z2266⟩,⟨⟨Z519,(R (R (R Z3094 u59 59) u64 64) u188 188),Z519,Z519⟩,⟨(R u120 Z1228 120),Z4048,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z1852,(R u127 (R u111 Z2416 111) 127)⟩,⟨⟨Z652,Z3901,Z652,Z652⟩,Z1426,(R u120 Z2045 120),(R (R (R Z2615 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u120 Z2781 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z952 84),(R Z3972 u79 79),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u63 (R u31 Z1560 31) 63),(R (R (R Z2195 u47 47) u59 59) u171 171)⟩,⟨⟨Z345,(R (R Z2964 u123 123) u125 125),Z345,Z345⟩,⟨(R (R Z1070 u81 81) u86 86),Z4031,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u98 (R u65 Z1692 65) 98),(R (R (R Z2300 u47 47) u61 61) u173 173)⟩,⟨⟨Z554,(R (R Z3120 u123 123) u128 128),Z554,Z554⟩,⟨Z1277,Z4066,Z1277,Z1277⟩,(R u98 Z1936 98),(R (R (R Z2456 u47 47) u64 64) u176 176)⟩,⟨⟨Z777,Z3923,Z777,Z777⟩,(R u84 Z1437 84),(R u120 Z2054 120),(R (R Z2646 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u120 Z2901 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z3979 u79 79),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,(R u63 (R u31 Z1568 31) 63),Z2223⟩,⟨⟨(R u65 Z443 65),Z2994,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1179 u95 95) u119 119),Z4035,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2339⟩,⟨⟨(R Z561 u79 79),(R (R (R Z3200 u61 61) u64 64) u190 190),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R Z1388 u95 95),Z4070,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R (R (R Z1983 u47 47) u55 55) u167 167),(R u111 Z2470 111)⟩,⟨⟨Z794,Z3944,Z794,Z794⟩,Z1481,Z2076,(R u84 Z2682 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z820,(R Z3964 u79 79),Z820,Z820⟩,(R (R Z1499 u95 95) u125 125),(R u98 Z2148 98)⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2912,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z4021,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,Z1606,Z2252⟩,⟨⟨Z455,(R (R Z3016 u90 90) u114 114),Z455,Z455⟩,⟨(R u120 Z1217 120),Z4041,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u98 Z1836 98),Z2375⟩,⟨⟨Z622,(R (R Z3227 u125 125) u128 128),Z622,Z622⟩,⟨Z1394,(R Z4124 u109 109),Z1394,Z1394⟩,Z2020,(R (R Z2537 u81 81) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2748 u119 119) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R Z3969 u79 79),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1536,(R u98 Z2160 98)⟩,⟨⟨Z332,(R (R Z2961 u123 123) u125 125),Z332,Z332⟩,⟨Z1063,Z4025,Z1063,Z1063⟩,(R (R Z1656 u95 95) u128 128),Z2269⟩,⟨⟨Z542,Z3113,Z542,Z542⟩,⟨Z1248,Z4049,Z1248,Z1248⟩,Z1866,(R u127 (R u111 Z2425 111) 127)⟩,⟨⟨(R (R Z666 u79 79) u109 109),Z3903,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,Z1427,(R u120 Z2047 120),(R (R Z2641 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u120 Z2782 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,(R Z3975 u79 79),Z960,Z960⟩,(R u63 (R u31 Z1562 31) 63),(R (R (R Z2196 u47 47) u59 59) u171 171)⟩,⟨⟨(R Z348 u79 79),Z2965,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4032,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2302 u47 47) u61 61) u173 173)⟩,⟨⟨Z558,(R (R Z3122 u123 123) u128 128),Z558,Z558⟩,⟨Z1280,Z4067,Z1280,Z1280⟩,(R u98 Z1942 98),(R (R (R Z2458 u47 47) u64 64) u176 176)⟩,⟨⟨Z784,Z3925,Z784,Z784⟩,(R u84 Z1438 84),(R u120 Z2056 120),Z2647⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z3980 u79 79),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,(R u63 (R u31 Z1569 31) 63),Z2229⟩,⟨⟨(R u65 Z446 65),Z2997,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1180 u95 95) u119 119),Z4037,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,Z1746,Z2345⟩,⟨⟨(R Z563 u79 79),(R (R (R Z3201 u61 61) u64 64) u190 190),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R (R Z1389 u95 95) u123 123),Z4073,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u111 Z1993 111),(R Z2487 u128 128)⟩,⟨⟨Z796,(R Z3951 u109 109),Z796,Z796⟩,Z1490,Z2093,(R u120 (R u84 Z2691 84) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z822,(R Z3965 u79 79),Z822,Z822⟩,Z1500,(R u98 Z2151 98)⟩,⟨⟨Z300,(R (R (R Z2934 u59 59) u61 61) u185 185),Z300,Z300⟩,⟨(R u84 Z1021 84),Z4022,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1644,Z2261⟩,⟨⟨Z489,(R (R Z3017 u90 90) u114 114),Z489,Z489⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4045,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,(R u98 Z1839 98),(R Z2377 u109 109)⟩,⟨⟨Z634,(R Z3897 u79 79),Z634,Z634⟩,⟨Z1404,(R Z4132 u109 109),Z1404,Z1404⟩,(R u120 Z2040 120),(R (R Z2538 u81 81) u114 114)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z2752 u119 119) u125 125),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u84 Z949 84),(R Z3970 u79 79),(R u84 Z949 84),(R u84 Z949 84)⟩,(R (R Z1552 u86 86) u90 90),(R (R (R Z2191 u47 47) u59 59) u171 171)⟩,⟨⟨Z336,(R Z2962 u123 123),Z336,Z336⟩,⟨Z1064,Z4028,Z1064,Z1064⟩,(R (R Z1657 u95 95) u128 128),Z2271⟩,⟨⟨Z546,(R (R Z3118 u123 123) u128 128),Z546,Z546⟩,⟨Z1273,Z4050,Z1273,Z1273⟩,Z1881,(R u111 (R (R Z2430 u79 79) u109 109) 111)⟩,⟨⟨Z701,(R Z3919 u79 79),Z701,Z701⟩,(R u84 Z1428 84),(R u120 Z2051 120),(R (R Z2642 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u120 Z2793 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z961,(R Z3976 u79 79),Z961,Z961⟩,(R u63 (R u31 Z1563 31) 63),(R u111 Z2201 111)⟩,⟨⟨Z388,Z2966,Z388,Z388⟩,⟨Z1129,Z4033,Z1129,Z1129⟩,(R u98 (R u65 Z1695 65) 98),Z2332⟩,⟨⟨(R Z559 u79 79),Z3177,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z4068,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u98 Z1943 98),(R (R (R Z2459 u47 47) u64 64) u176 176)⟩,⟨⟨Z786,(R Z3940 u79 79),Z786,Z786⟩,Z1447,(R u120 Z2057 120),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z4017,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,(R u63 (R u31 Z1571 31) 63),Z2230⟩,⟨⟨(R u65 Z447 65),Z3003,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1181 u95 95) u119 119),Z4038,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z1763,Z2367⟩,⟨⟨Z598,(R (R Z3224 u125 125) u128 128),Z598,Z598⟩,⟨(R (R Z1390 u95 95) u123 123),Z4074,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u111 Z1995 111),Z2488⟩,⟨⟨Z797,Z3952,Z797,Z797⟩,(R (R Z1495 u95 95) u125 125),Z2100,(R u120 (R u84 Z2692 84) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z823,(R Z3966 u79 79),Z823,Z823⟩,Z1529,(R u98 Z2154 98)⟩,⟨⟨Z309,(R (R Z2959 u123 123) u125 125),Z309,Z309⟩,⟨Z1023,Z4023,Z1023,Z1023⟩,Z1646,Z2265⟩,⟨⟨Z512,(R (R (R Z3093 u59 59) u64 64) u188 188),Z512,Z512⟩,⟨(R u120 (R u84 Z1227 84) 120),Z4047,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,(R u98 Z1840 98),(R u127 (R u111 Z2414 111) 127)⟩,⟨⟨Z650,Z3900,Z650,Z650⟩,⟨(R u84 Z1425 84),Z4140,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u120 Z2043 120),(R (R Z2539 u81 81) u114 114)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2753,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z951 84),(R (R Z3971 u79 79) u109 109),(R u84 Z951 84),(R u84 Z951 84)⟩,(R u63 (R u31 Z1557 31) 63),(R (R (R Z2193 u47 47) u59 59) u171 171)⟩,⟨⟨Z342,(R Z2963 u125 125),Z342,Z342⟩,⟨Z1069,Z4029,Z1069,Z1069⟩,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2299 u47 47) u61 61) u173 173)⟩,⟨⟨Z548,(R (R Z3119 u123 123) u128 128),Z548,Z548⟩,⟨Z1274,Z4052,Z1274,Z1274⟩,(R Z1900 u109 109),Z2435⟩,⟨⟨Z722,Z3922,Z722,Z722⟩,(R u84 Z1429 84),(R u120 Z2053 120),(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2804 u86 86) u114 114),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z3978 u79 79),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,(R u63 (R u31 Z1566 31) 63),(R u111 Z2203 111)⟩,⟨⟨(R u65 Z440 65),Z2992,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1177 u95 95) u119 119),Z4034,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R u98 Z1739 98),Z2333⟩,⟨⟨(R Z560 u79 79),(R (R (R Z3199 u61 61) u64 64) u190 190),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1370,(R Z4069 u109 109),Z1370,Z1370⟩,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R (R Z2460 u47 47) u64 64) u176 176)⟩,⟨⟨Z787,Z3943,Z787,Z787⟩,Z1478,Z2064,(R u120 (R u84 Z2680 84) 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z4018,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,(R u63 (R u31 Z1572 31) 63),Z2233⟩,⟨⟨(R u65 Z449 65),(R (R Z3013 u90 90) u114 114),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1213 84),Z4039,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z1794,Z2369⟩,⟨⟨Z615,(R (R Z3225 u125 125) u128 128),Z615,Z615⟩,⟨(R (R Z1392 u95 95) u123 123),Z4076,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R Z2007 u119 119),Z2499⟩,⟨⟨Z815,Z3960,Z815,Z815⟩,(R (R Z1496 u95 95) u125 125),(R Z2112 u109 109),(R (R (R Z2721 u55 55) u61 61) u181 181)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1238218 ok1238218)
