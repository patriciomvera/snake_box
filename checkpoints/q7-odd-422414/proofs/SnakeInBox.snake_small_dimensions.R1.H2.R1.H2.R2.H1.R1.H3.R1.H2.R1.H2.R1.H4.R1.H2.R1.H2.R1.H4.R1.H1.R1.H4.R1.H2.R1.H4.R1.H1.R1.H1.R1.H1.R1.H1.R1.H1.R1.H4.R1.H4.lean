import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2573788 : Store4 := (node (node (node (node (node (lf 155655) (lf 16174686377) (lf 66526426882073) (lf 3162407)) (node (lf 26939175854089) (lf 11584834534455804051482) (lf 15705358563) (lf 3408231)) (node (lf 50031738724379) (lf 7047028807) (lf 132507057627309) (lf 85772107743256)) (node (lf 15637749897) (lf 44535523155985) (lf 1135043461982617780) (lf 133054732320846))) (node (node (lf 11208417415) (lf 133602945179827) (lf 9150562459341049888920) (lf 3408183)) (node (lf 3422773267) (lf 68723570810909) (lf 66528037642343) (lf 3441009)) (node (lf 51131384569877) (lf 58829979639883) (lf 1080992568866095278) (lf 119857237147676)) (node (lf 1053937981860438154) (lf 63228026216531) (lf 14020102025498824769596) (lf 133056342933606))) (node (node (lf 10403029131) (lf 12685058227) (lf 68725718605853) (lf 3227973)) (node (lf 1237015) (lf 4228341815) (lf 1080992019110232232) (lf 3449251)) (node (lf 1319069) (lf 5436448843) (lf 64329148424243) (lf 1982578)) (node (lf 15906218125) (lf 5973385299) (lf 8658067569) (lf 15906218125))) (node (node (lf 1171471) (lf 100617260679318) (lf 6376087631) (lf 3408215)) (node (lf 963870386017198214) (lf 47834057990151) (lf 15772246187) (lf 3441023)) (node (lf 10847144912192706764806) (lf 1695823) (lf 66528306159701) (lf 136351656640566)) (node (lf 792729753094504590) (lf 52232641470535) (lf 3457297) (lf 792729753094504590)))) (node (node (node (lf 1204363) (lf 1466419) (lf 136903762043093) (lf 3309867)) (node (lf 44533509398541) (lf 103916399648923) (lf 57731273482311) (lf 3342697)) (node (lf 102814874558603) (lf 15638012103) (lf 1135037413930401964) (lf 117657945423896)) (node (lf 58827831894059) (lf 14027448525) (lf 1693423836756607064) (lf 128657222615126))) (node (node (lf 13745036271623) (lf 133603213631667) (lf 12765570287955624935450) (lf 3522871)) (node (lf 12013723795) (lf 12685107373) (lf 66527500754985) (lf 3539313)) (node (lf 85837127663781805736230924) (lf 120410416455883) (lf 62129454063665) (lf 133051376877596)) (node (lf 4094042157) (lf 118211795902611) (lf 139104664395965) (lf 133056611369066))) (node (node (lf 13624270987) (lf 1482901) (lf 14832853197) (lf 3162443)) (node (lf 47832447000599) (lf 1548449) (lf 59930565173291) (lf 3187075)) (node (lf 368681) (lf 7315628109) (lf 1666395641519685682) (lf 128654538260526)) (node (lf 34637904994347) (lf 14564368595) (lf 3195139) (lf 34637904994347))) (node (node (lf 43433863553039) (lf 1499289) (lf 14832771233) (lf 3539287)) (node (lf 84628054144109948558278664) (lf 118211393167559) (lf 62129722712141) (lf 83572547584016)) (node (lf 127005875364007) (lf 12322848423588720623686) (lf 68727597867061) (lf 119859250413626)) (node (lf 26941189333009) (lf 12617996332616565440534) (lf 3408153) (lf 26941189333009)))) (node (node (node (lf 2617368583) (lf 63225878454323) (lf 14564384921) (lf 3440943)) (node (lf 82209907429036952849055752) (lf 103366643826858) (lf 1612345848116297766) (lf 3457387)) (node (lf 837755303000948874) (lf 15638143177) (lf 1974479) (lf 131951596797976)) (node (lf 102816082665643) (lf 16174948557) (lf 16712016089) (lf 138552827412566))) (node (node (lf 756688309946753158) (lf 1089973376620331187) (lf 121510733373595) (lf 3473723)) (node (lf 14161436819) (lf 139100906021037) (lf 13282196222757367775272) (lf 3473779)) (node (lf 6936696433977169445004) (lf 129207314800843) (lf 13577380161131920359472) (lf 1490998)) (node (lf 12684992683) (lf 120410953375891) (lf 139104597278908) (lf 136355548954736))) (node (node (lf 7453250302387237781643) (lf 1396149973036711974) (lf 139103053766861) (lf 3440975)) (node (lf 118207768879251) (lf 1679561) (lf 1630362445917470762) (lf 3416479)) (node (lf 1482925) (lf 13758980237) (lf 134706483585203) (lf 138550143057966)) (node (lf 34637770711055) (lf 16443449557) (lf 3350935) (lf 34637770711055))) (node (node (lf 96216999387275) (lf 2039989) (lf 14765654176) (lf 3473755)) (node (lf 10805780631) (lf 127008023109831) (lf 68727060930637) (lf 117657408552976)) (node (lf 1035927981128999046) (lf 114912858300615) (lf 136905641320629) (lf 133053390143546)) (node (lf 62125695639569) (lf 118211661586583) (lf 3244315) (lf 62125695639569)))) (node (node (node (lf 10134560903) (lf 63225610002451) (lf 14564368537) (lf 3162419)) (node (lf 7674638256168252833928) (lf 1548349) (lf 15504007367) (lf 3342701)) (node (lf 981886983751221386) (lf 1663051) (lf 1925295) (lf 100066027552796)) (node (lf 102816082649227) (lf 16174948497) (lf 68727329235005) (lf 136354072559706))) (node (node (lf 2885902347) (lf 7852171315) (lf 120960977617050) (lf 3350935)) (node (lf 810733705035423890) (lf 16980091053) (lf 136905372803273) (lf 3252619)) (node (lf 18143888220177) (lf 981897982156300426) (lf 16174948529) (lf 1785946)) (node (lf 11879686285) (lf 981902380739747986) (lf 1056831) (lf 138555109113976))) (node (node (lf 112711552835723) (lf 11437260579116744491030) (lf 14832738461) (lf 3162451)) (node (lf 118209782145159) (lf 1630279) (lf 15906726091) (lf 3539325)) (node (lf 56628540153895) (lf 15906611405) (lf 1099011914909499570) (lf 126456051843126)) (node (lf 11142112669538808283150) (lf 1761367) (lf 3514795) (lf 11142112669538808283150))) (node (node (lf 113811198697611) (lf 1116992775226982552) (lf 63229100089443) (lf 3514795)) (node (lf 1269787) (lf 1035945575462789254) (lf 139104127639725) (lf 131951059927056)) (node (lf 1450153) (lf 13893198023) (lf 139104933028021) (lf 119860592590926)) (node (lf 11879686289) (lf 118761685827734) (lf 3178789) (lf 11879686289))))) (node (node (node (node (lf 141838208024582) (lf 132503030800529) (lf 66526426865689) (lf 3326247)) (node (lf 44531361898505) (lf 11584834534455803985946) (lf 16242229475) (lf 3424615)) (node (lf 50031738707987) (lf 7047159881) (lf 139104127393965) (lf 1245208)) (node (lf 1400875) (lf 62127843434513) (lf 2039929) (lf 136353267253326))) (node (node (lf 13355901063) (lf 102816485367955) (lf 1794139) (lf 3424567)) (node (lf 5570453523) (lf 68723570745373) (lf 62129454243913) (lf 3457393)) (node (lf 51131384569869) (lf 50033081278475) (lf 1974385) (lf 126454307012636)) (node (lf 1417261) (lf 12470512453668838203410) (lf 14020102025498287898684) (lf 136354877866086))) (node (node (lf 13624254603) (lf 12148170901) (lf 68725718556701) (lf 3293509)) (node (lf 47830433718291) (lf 4228341807) (lf 1117020816129196200) (lf 3473785)) (node (lf 10805780625) (lf 6241755211) (lf 63228563054643) (lf 2031736)) (node (lf 8707709976289488486540) (lf 6241820755) (lf 8658034801) (lf 8707709976289488486540))) (node (node (lf 25839664226315) (lf 1499317) (lf 6376054863) (lf 3424599)) (node (lf 963870385950048390) (lf 56630151012359) (lf 1062978719843958954) (lf 3473791)) (node (lf 100617059377319) (lf 44535523139655) (lf 66528306159669) (lf 138550679928886)) (node (lf 1450033) (lf 12617996333166656897094) (lf 3490065) (lf 1450033)))) (node (node (node (lf 9799024774) (lf 32439284441139) (lf 119311441764505) (lf 3522861)) (node (lf 82208726765350394861289480) (lf 103916399583387) (lf 57731273482279) (lf 3359083)) (node (lf 120409073885339) (lf 14564335817) (lf 1135039063399170220) (lf 119856968712216)) (node (lf 58827026554891) (lf 14027448521) (lf 1693423836756508760) (lf 131955757547606))) (node (node (lf 22541666230281) (lf 133602945163411) (lf 12765570287405265141786) (lf 3359035)) (node (lf 14161207443) (lf 12685107357) (lf 66528037642313) (lf 3359091)) (node (lf 103914654638235) (lf 113813212455051) (lf 13577380161132188991568) (lf 136349911810076)) (node (lf 7315267629) (lf 133605361361107) (lf 139104127525053) (lf 136355146301546))) (node (node (lf 11476885643) (lf 2007221) (lf 16980353243) (lf 3342667)) (node (lf 47832446984211) (lf 1450145) (lf 59930564976683) (lf 3219847)) (node (lf 160532187676712) (lf 14027432139) (lf 1666395090623021106) (lf 131953073193006)) (node (lf 26941189349391) (lf 14832804051) (lf 3260675) (lf 26941189349391))) (node (node (lf 43433863536651) (lf 2039991) (lf 14564335777) (lf 3359067)) (node (lf 10330573015638421454868) (lf 113812943986823) (lf 62129722712109) (lf 1179664)) (node (lf 127005875298439) (lf 12322848423588720623630) (lf 13724918087124272185396) (lf 126456320278586)) (node (lf 62125695688745) (lf 119311441748167) (lf 3473689) (lf 62125695688745)))) (node (node (node (lf 4764852231) (lf 63225475784723) (lf 136903762043081) (lf 3457327)) (node (lf 6493974569610265067656) (lf 103366643826842) (lf 1612345848116068390) (lf 3539307)) (node (lf 981870491076804746) (lf 14564270217) (lf 1974447) (lf 133051108442136)) (node (lf 96218878664843) (lf 14027432081) (lf 136905574121688) (lf 126458467762266))) (node (node (lf 900812294652502150) (lf 1089971177462849682) (lf 120410684874907) (lf 3506491)) (node (lf 15944596496403) (lf 12685058205) (lf 13282196226605859799080) (lf 3506547)) (node (lf 8117414157133615939724) (lf 120410416439435) (lf 16175177961) (lf 1523770)) (node (lf 11611234445) (lf 133605092909203) (lf 139104060407996) (lf 138554572243056))) (node (node (lf 15944059559947) (lf 1396149973036711958) (lf 16980353237) (lf 3457359)) (node (lf 118207768879239) (lf 1745097) (lf 1630362445917274154) (lf 3441021)) (node (lf 12081004712) (lf 14832771277) (lf 134156727894226) (lf 102266795671606)) (node (lf 11142112670088899674150) (lf 16443482325) (lf 3416479) (lf 11142112670088899674150))) (node (node (lf 113809185431691) (lf 1384601) (lf 14497218720) (lf 3490139)) (node (lf 119307817394327) (lf 118211393151111) (lf 68727060930605) (lf 119856431841296)) (node (lf 3288670247) (lf 14027448523) (lf 139104664576213) (lf 136351925076026)) (node (lf 11879702701) (lf 118761685926086) (lf 3277083) (lf 11879702701)))) (node (node (node (lf 10134610055) (lf 11289920813158069854226) (lf 16711885001) (lf 3309875)) (node (lf 1812127763) (lf 33539064504349) (lf 15504007335) (lf 3285391)) (node (lf 1286173) (lf 50033081294923) (lf 1892559) (lf 102265050841116)) (node (lf 129205167055019) (lf 8855378520966094717072) (lf 68726792364093) (lf 138553095848026))) (node (node (lf 5033385995) (lf 7852236853) (lf 120960977551514) (lf 3547567)) (node (lf 954848893111279762) (lf 16980091037) (lf 136905372803241) (lf 3375481)) (node (lf 10805813401) (lf 1053955576194228362) (lf 132507057660081) (lf 1884262)) (node (lf 15906250925) (lf 1089988771796639890) (lf 778303) (lf 15906250925))) (node (node (lf 112711552966797) (lf 12282388647) (lf 16980353181) (lf 3293523)) (node (lf 819738705199775878) (lf 47834058006599) (lf 15906726059) (lf 3359103)) (node (lf 56628540203047) (lf 14832738445) (lf 133605831098546) (lf 128655075131446)) (node (lf 11879702699) (lf 52232775721043) (lf 3547567) (lf 11879702699))) (node (node (lf 927820697673220230) (lf 1531963) (lf 194620672491619) (lf 3162467)) (node (lf 32437539397651) (lf 1646665) (lf 130307900154029) (lf 133050571571216)) (node (lf 15637815465) (lf 13893197967) (lf 1135043461982863540) (lf 126457662455886)) (node (lf 16174686381) (lf 118211594469526) (lf 3227941) (lf 16174686381))))) (node (node (node (node (lf 1138823) (lf 16174686353) (lf 66526426767385) (lf 3162411)) (node (lf 26939175837705) (lf 11584834533905444192282) (lf 16242262243) (lf 3457383)) (node (lf 10404369013426299748362) (lf 14027399367) (lf 1135039063399416012) (lf 102264782405656)) (node (lf 58827026571307) (lf 62127843418129) (lf 13872528070710125199448) (lf 138552290541646))) (node (node (lf 13356032135) (lf 133603213615283) (lf 12765570287955625001034) (lf 3473719)) (node (lf 10403094675) (lf 11658617006051033448476) (lf 62129454243881) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 12175256455500821782538) (lf 70926084186217) (lf 128653330300956)) (node (lf 3288703019) (lf 120410953392339) (lf 139104664527069) (lf 138553901154406))) (node (node (lf 10403045515) (lf 16443154611) (lf 68725718491165) (lf 3342661)) (node (lf 30238247673863) (lf 4228309039) (lf 1117024664621220008) (lf 3506553)) (node (lf 1319065) (lf 7315497035) (lf 1666395641519816786) (lf 2064508)) (node (lf 1433647) (lf 7852466261) (lf 3162371) (lf 1433647))) (node (node (lf 43431850270731) (lf 16711606453) (lf 14832836817) (lf 3473751)) (node (lf 48929945329673) (lf 56630687883271) (lf 1941613) (lf 3506559)) (node (lf 100616656707719) (lf 52232104534087) (lf 68727329415221) (lf 113262180548666)) (node (lf 26941189365777) (lf 12617996333166656897046) (lf 3522833) (lf 26941189365777)))) (node (node (node (lf 1105927) (lf 63225610018867) (lf 14564384969) (lf 3359023)) (node (lf 82209907429036952849072140) (lf 102816351084699) (lf 56631493189671) (lf 3391851)) (node (lf 120409073868947) (lf 15638077641) (lf 1974507) (lf 126454038577176)) (node (lf 10994520702001000833034) (lf 16174948559) (lf 16712114409) (lf 133055269191766))) (node (node (lf 40133852274697) (lf 133603213598867) (lf 121510733439179) (lf 3391803)) (node (lf 12013756563) (lf 16980091067) (lf 66528037642281) (lf 3391859)) (node (lf 121506840682651) (lf 129207314784459) (lf 13577380161132188991536) (lf 138548935098396)) (node (lf 90673421238059478307651596) (lf 120410819158163) (lf 139104597410012) (lf 138554169589866))) (node (node (lf 13624369291) (lf 16443220149) (lf 14832853149) (lf 3359055)) (node (lf 47832446984199) (lf 12617908384) (lf 58830516477995) (lf 3375485)) (node (lf 1417385) (lf 14832738507) (lf 134706483716307) (lf 133052584837166)) (node (lf 34637904994343) (lf 16443416787) (lf 3293443) (lf 34637904994343))) (node (node (lf 43433863536647) (lf 16711606441) (lf 14765719760) (lf 3391835)) (node (lf 10330573015638421454856) (lf 127008023060679) (lf 68726792478797) (lf 100065222246416)) (node (lf 819750800968704134) (lf 12322848423588720590862) (lf 139104933028083) (lf 128655343566906)) (node (lf 62125695688721) (lf 119311441748119) (lf 3490073) (lf 62125695688721)))) (node (node (node (lf 4765048839) (lf 32439284424723) (lf 119311441666201) (lf 3506479)) (node (lf 7674638256168252850316) (lf 103366643761306) (lf 1612345298024710182) (lf 3178861)) (node (lf 981886983818403986) (lf 15638012041) (lf 1925351) (lf 138548666662936)) (node (lf 102815948431499) (lf 16174948553) (lf 2072701) (lf 128657491050586))) (node (node (lf 1138699) (lf 1089973376486105234) (lf 120960977617098) (lf 3522875)) (node (lf 29139004497941) (lf 16980091061) (lf 136905372803303) (lf 3539315)) (node (lf 8117414157133615890572) (lf 129207314768011) (lf 16175177937) (lf 1687630)) (node (lf 15906218155) (lf 133605361344659) (lf 1139544861982818492) (lf 136355683172466))) (node (node (lf 24740957921293) (lf 1396146124410372118) (lf 14832803997) (lf 3490127)) (node (lf 118209782161559) (lf 1745101) (lf 1630361895557480490) (lf 3473789)) (node (lf 1368103) (lf 15906513101) (lf 134156727894194) (lf 113261912113206)) (node (lf 11142112670088899674126) (lf 14832803989) (lf 3449251) (lf 11142112670088899674126))) (node (node (lf 96216999387271) (lf 2039977) (lf 120960776274080) (lf 3539291)) (node (lf 10805780629) (lf 127008023044231) (lf 13429788193594314162220) (lf 126453501706256)) (node (lf 7046832169) (lf 14027448519) (lf 139104664576181) (lf 138550948364346)) (node (lf 11879702697) (lf 118761685926038) (lf 3490077) (lf 11879702697)))) (node (node (node (lf 11208351879) (lf 11289920815357093109778) (lf 14564270233) (lf 3391797)) (node (lf 3422740499) (lf 68723570860085) (lf 1044962122311188646) (lf 3375473)) (node (lf 15944730714125) (lf 58829174317131) (lf 1892527) (lf 113260167282716)) (node (lf 129205167022219) (lf 1728595) (lf 14020102025498824900700) (lf 128658296356966))) (node (node (lf 5033517067) (lf 11363716799950764785684) (lf 120410617757850) (lf 3178821)) (node (lf 954862087250813074) (lf 139100905971869) (lf 132506789159081) (lf 3408249)) (node (lf 10805813393) (lf 1053962173263995018) (lf 1085497268139327664) (lf 1917034)) (node (lf 12684992653) (lf 1089990970819895442) (lf 210015311609918) (lf 12684992653))) (node (node (lf 918820095555379338) (lf 12282388631) (lf 9298154428528259072156) (lf 3342675)) (node (lf 963853893275631750) (lf 56630687899719) (lf 130307900137643) (lf 3383707)) (node (lf 56628003266567) (lf 15906480269) (lf 2007157) (lf 131953610063926)) (node (lf 11745452199) (lf 52232775721031) (lf 3383707) (lf 11745452199))) (node (node (lf 927837190347636870) (lf 33539064422427) (lf 194621209362531) (lf 3342691)) (node (lf 50029725442067) (lf 5436416071) (lf 139104396091597) (lf 136349106503696)) (node (lf 1384585) (lf 936862535504150670) (lf 1117027414004367540) (lf 128656685744206)) (node (lf 132503030833297) (lf 1777753) (lf 3309861) (lf 132503030833297))))) (node (node (node (node (lf 1204359) (lf 8855234388183685070992) (lf 14564384981) (lf 3244331)) (node (lf 44531361882121) (lf 103916399648939) (lf 1892455) (lf 3309929)) (node (lf 102814874558611) (lf 14564270279) (lf 1080994218401956012) (lf 113259898847256)) (node (lf 32438747488267) (lf 62127843385361) (lf 1693423836756607080) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 102816619585683) (lf 12765570287955625000986) (lf 3506487)) (node (lf 10403111059) (lf 12685107381) (lf 66527500755017) (lf 3506545)) (node (lf 85837127663781805736280076) (lf 12175328519691929477130) (lf 62129722695729) (lf 131951865233436)) (node (lf 4094009387) (lf 133605092925651) (lf 139104664527037) (lf 131957099724906))) (node (node (lf 11476787339) (lf 1548469) (lf 14832853205) (lf 3211591)) (node (lf 47830433718279) (lf 1548465) (lf 1925227) (lf 3539321)) (node (lf 1319057) (lf 7315529805) (lf 1666395641519816754) (lf 126455514972206)) (node (lf 26941189349415) (lf 7852499029) (lf 3187075) (lf 26941189349415))) (node (node (lf 43431850270727) (lf 1499305) (lf 14832836769) (lf 3490135)) (node (lf 10330320810210796666888) (lf 12027664488512367419398) (lf 68727060930667) (lf 3539327)) (node (lf 100617059360903) (lf 43435743043599) (lf 68727597867093) (lf 117660227125306)) (node (lf 62125695688749) (lf 12617996333166656798742) (lf 3375385) (lf 62125695688749)))) (node (node (node (lf 1543626759) (lf 32439150206995) (lf 16711885015) (lf 3408175)) (node (lf 82209907429036952849072136) (lf 846779546229620890) (lf 1612345848116297798) (lf 3441003)) (node (lf 120409073868939) (lf 14027399305) (lf 1974503) (lf 128653061865496)) (node (lf 10994736874783114616842) (lf 14027448465) (lf 16712114393) (lf 136353804124246))) (node (node (lf 92918464454791) (lf 837769598330101906) (lf 121510733439131) (lf 3440955)) (node (lf 14161240211) (lf 139100906021045) (lf 62129453998121) (lf 3424627)) (node (lf 121506572230805) (lf 120410282221707) (lf 13577380161132188794928) (lf 1425454)) (node (lf 11879686315) (lf 133605361377491) (lf 139104597409980) (lf 133057014022256))) (node (node (lf 13624500363) (lf 1499191) (lf 139103053766869) (lf 3408207)) (node (lf 100615582834835) (lf 178126521466952) (lf 1630362445917470794) (lf 3391869)) (node (lf 1482921) (lf 15906480331) (lf 134706483716275) (lf 136351119769646)) (node (lf 26941189316623) (lf 14832836821) (lf 3326211) (lf 26941189316623))) (node (node (lf 9961593105863866925062) (lf 1482905) (lf 14765719712) (lf 3440987)) (node (lf 10330573015638421438472) (lf 118210990497927) (lf 68726792478765) (lf 102264245534736)) (node (lf 1035923583082487942) (lf 12322848423038629232654) (lf 136905641320661) (lf 131953878499386)) (node (lf 62125695672337) (lf 119311441649815) (lf 3522841) (lf 62125695672337)))) (node (node (node (lf 9597689991) (lf 63225878470707) (lf 16711885013) (lf 3522863)) (node (lf 7674638256168252850312) (lf 102816283967642) (lf 128108608643271) (lf 3244397)) (node (lf 981886983818403978) (lf 8560262142083443769480) (lf 1925327) (lf 1277980)) (node (lf 129205167038635) (lf 14027399313) (lf 68727329366077) (lf 131956025983066))) (node (node (lf 5033287691) (lf 4094074931) (lf 990912328639266970) (lf 3244349)) (node (lf 46731190542357) (lf 12684992669) (lf 136904835915977) (lf 3309941)) (node (lf 1318945) (lf 1053962173398221003) (lf 16175145169) (lf 1753174)) (node (lf 12685025453) (lf 1089990970954121427) (lf 1056863) (lf 138554706460786))) (node (node (lf 42333143965709) (lf 1396149973036613654) (lf 16980353229) (lf 3539279)) (node (lf 118209782145171) (lf 14228750536) (lf 15906726115) (lf 3506557)) (node (lf 56628003282983) (lf 14027432077) (lf 134156727763122) (lf 119858981978166)) (node (lf 11142112670088899641358) (lf 9003002018649834406036) (lf 3482023) (lf 11142112670088899641358))) (node (node (lf 113809185431687) (lf 2039961) (lf 1859683) (lf 3318163)) (node (lf 7969714099905612644488) (lf 1035941177416278150) (lf 139104127639757) (lf 128652524994576)) (node (lf 1384615) (lf 14027448463) (lf 139104933028053) (lf 117661569302606)) (node (lf 16174686383) (lf 972895731106496662) (lf 3522845) (lf 16174686383)))) (node (node (node (lf 13355835527) (lf 102816619602099) (lf 16711884953) (lf 3359031)) (node (lf 5570224147) (lf 68723570860061) (lf 1908841) (lf 3408241)) (node (lf 51131384602653) (lf 58829979623499) (lf 1695919) (lf 117658213859356)) (node (lf 1053944579064430763) (lf 63227623530515) (lf 14020102025498824900668) (lf 131956831289446))) (node (node (lf 9597722763) (lf 1482931) (lf 1810525) (lf 3195205)) (node (lf 954862087519248530) (lf 9298010295745849426076) (lf 1117024664621465768) (lf 3424633)) (node (lf 10805813393) (lf 1679437) (lf 1990771) (lf 1966192)) (node (lf 15906349229) (lf 1744981) (lf 8658067577) (lf 15906349229))) (node (node (lf 918828892453707914) (lf 12282290327) (lf 6376087639) (lf 3359063)) (node (lf 963870386017198226) (lf 56630687948871) (lf 15772442795) (lf 3408255)) (node (lf 10847144907794660253702) (lf 8707854109071898132620) (lf 68727597867123) (lf 133053121708086)) (node (lf 11745452175) (lf 52232775720983) (lf 3211535) (lf 11745452175))) (node (node (lf 1187857) (lf 11584834534455804051498) (lf 194621209395299) (lf 3359079)) (node (lf 50029725442059) (lf 5973286983) (lf 139104396091565) (lf 138548129792016)) (node (lf 1908905) (lf 1712209) (lf 1135041812513849524) (lf 131955220676686)) (node (lf 11879653521) (lf 66526426882121) (lf 3326245) (lf 11879653521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5a3ddc3af07e5 0x1b7433f47bd8616 0x1f06250873a8f7f 0x1afa3e1c6c10c21) (w 0x1b0435047c58d82 0x1f2629887c78d7e 0x183220ac41505ad 0x12842c247cb8dba)) (q (w 0x177436d85bc8f9b 0x1f4636e86ba8f9f 0x1afe2ea86bf0b11 0x1aea3e9c6dd0db5) (w 0x1f3424787d58f7e 0x1b7431547d78942 0x190c33b85fc8c57 0x1a123ecc2cf0296))) (q (q (w 0x1f7624a87db8bae 0x16f43e9c7d30d75 0x187a3f0c7cd0fbf 0xcc421a47d18fa2) (w 0x1f961a587bc8fc7 0x1b6c3f3c6dd0d39 0x178e33c85e28db7 0x1a723f4c15b03a5)) (q (w 0x1b942de47eb8f96 0x1fbe06983f88fdb 0x1ccc3f8c18903a9 0x8b400547f38e5e) (w 0x17e436486188feb 0x160210dc14b0436 0xa742cf46198496 0x14b214ec5bf0ad2)))) (q (q (q (w 0xfe23fbc1eb095a 0x19fa3fcc3050616 0x124c33fc52b0fce 0x1fee2df84e70942) (w 0x1ff62c587c70a59 0x16fc3ffc4e70942 0x200e11f822e9003 0x20160d881b50b5d)) (q (w 0x11bc23883c90fc9 0x1dd2403c43b0872 0x9bc0a948098556 0x202615d88089017) (w 0x1b32406c38d08e5 0x1a94329480f8bba 0x20461ca84728ca7 0x185432ac6790ca9))) (q (q (w 0x204e2ea86228c2b 0x1cca40ac45f0e71 0x42400548178582 0x1b743354107820e) (w 0x116c15d81348cd7 0x18ce2ec86329033 0x19ca40dc6d10c59 0x19ac36646338c66)) (q (w 0x20660a08818903b 0xb5a40fc5d10c89 0x115c22988218716 0x2082411c46f08e6) (w 0x1b842de48218892 0x115c22982d68dc3 0x16cc0dd82cc904b 0x9cc40548278572))))) (q (q (q (q (w 0x102e20584149017 0x75a20ac5d70c25 0x452306c5dd0c1a 0xb5a08ac1170012) (w 0x118c39b41178712 0x1b7430f48298e6a 0x20b610482809057 0x10d22ecc5d90c4d)) (q (w 0x20be22584710fca 0x197a331c6c10cc5 0x20c635d865f8dba 0x20ce29885db0d51) (w 0x16f430986a50dc5 0x185a41ac1d70c27 0x20e60eb88378bb6 0xf9c41dc6630ca1))) (q (q (w 0x7cc166483d86da 0xb5a420c2b9107f 0x1b44367484388a2 0x211e0f98152908b) (w 0x54a424c63d059d 0xb14398484b84e6 0x17fa427c72f109b 0x211a2e8c14b0ba2)) (q (w 0xab414945ff83ea 0x214e0cc800a90a3 0x155242ac3b107e9 0x12c00548578ada) (w 0x216e36e864c90b3 0x198442ec6d10cd9 0x1eca430c42710bf 0x164a431c785071a)))) (q (q (q (w 0x1f0c31148658ada 0x219e1a684708f87 0xae4434c1fb0599 0x1cbc161873290d7) (w 0x1cdc41e873490db 0x205640a8736907b 0x124a437c3330869 0x4bc05f48718942)) (q (w 0x1cf2052c0a507aa 0x4be3a080bf88f2 0xa42372c6790dc9 0x1a8a439c2a7043e) (w 0x1b7434546a38bae 0x162a43bc6bb10eb 0x62414148798f8e 0x54413c487b853e))) (q (q (w 0x2b4119487d829a 0x14b243fc291052a 0x1b0435748818fd6 0x1a2a441c62f0d5f) (w 0x2216296868b8fce 0x1ad236ec6dd0d55 0x1cc00548878bb6 0x1b7434e488980ee)) (q (w 0x223636886209117 0x824148488f8d5a 0x1aaa448c2990306 0x203e2d086ab901e) (w 0xa4a449c6bb0b15 0x1af244ac23f048e 0x161c2ce8897908a 0x226e0bc81529133)))))) (q (q (q (q (q (w 0x22760ec87c304a1 0x68244fc7c303b1 0xa4c14b88a18362 0x229636485c49147) (w 0x229e0a580030bf2 0x1d0a454c1850316 0x1b4435648ab8abe 0x22be36e86ba915b)) (q (w 0x223c12948b18a8e 0x1ab436886809167 0x22ae45587448d5b 0x17162e385c50005) (w 0x94a2e3c6bf0da5 0x1aec10485dd0c3e 0x22d6422869e8d7f 0x162a45bc55f0a91))) (q (q (w 0x183a3e8c2570fa2 0x1d3a316c62d0da2 0x95a45cc7730312 0x139c39f48bb82b6) (w 0x22fe053800a917b 0x23062dd82170509 0x12522edc5db0c69 0x18ac366463582b6)) (q (w 0x230e2eb86248c57 0x162a447c88f0a91 0x1f9c32648c58942 0x1f9e2ae85ac8c9b) (w 0x231e2ae82990b61 0x15f2227c44f1085 0x13943f3484387a2 0x10bc14a48c98a8a)))) (q (q (q (w 0x233608684389197 0x1a12467c6a50d21 0x9342be48c39186 0xa02468c5b30b5a) (w 0x62426948d3842e 0x235e368868c91ab 0x15742d748d98c42 0xf341dd48db89ca)) (q (w 0x14ee29d850691bb 0x16ca46fc08101d9 0x9fa470c29909ca 0x1fac0ea48e38bb6) (w 0x23960ad82508fd7 0x1962473c3d30b65 0x15742c446598d92 0x1926364864891d3))) (q (q (w 0x11cc410c4471041 0xe3423648eb88de 0xc4e189809891db 0x2312477c2ad0b61) (w 0x139c2d148f18b6e 0xba420382d691e7 0xfe247ac3fb07ea 0x125247bc40d05d2)) (q (w 0x1a3434184d506ca 0x183c30885d30baa 0x16ec23c818903b2 0x1a361d7843c8ba7) (w 0x1a0a47cc4e70a5d 0x22040eb46838d82 0x220622482d68d83 0x23ee203844708d9))))) (q (q (q (q (w 0x23f6010802507f5 0xfd447fc3cf05ad 0xdf2480c3530ff2 0x152a481c01d004a) (w 0xfd2443c629110e 0x13242964905814e 0xb5a483c1d30922 0xfea484c407081a)) (q (w 0xc1416b490b85e6 0x243623683f90696 0x1622487c41b05ad 0x22343364911915e) (w 0x162445785488cdb 0xf2c16b488d8abe 0x164c125857e9227 0x245e2238880922b))) (q (q (w 0x162241cc8390d8d 0xdc41f949198802 0x232646484ce86e3 0x95a48dc82b0d39) (w 0x164a48ec4931186 0x167448fc49f0aba 0x16dc34e86cd0a5a 0x184434289069243)) (q (w 0x17742ea85d70d3a 0x95c30f86230c4a 0x56c2dd85b70942 0x164c0bf84c08bab) (w 0x177646784d28baf 0x45a245c48b0a59 0x20e447841178716 0x185a30fc5bb02b6)))) (q (q (q (w 0x5dc0b746179066 0xfca311c26102df 0x20ce239868586ea 0x81c41cc2470599) (w 0x18f2483c14f02a2 0x18f61678003114a 0x2dc059802d0052 0xa609c80eb01da)) (q (w 0x229628e85190901 0x82e1058215114d 0x16a4491c24d0b01 0x249645285548b53) (w 0x249e166817904f1 0x982494c39505ad 0xd4c237492b8452 0xb54210892d88e6))) (q (q (w 0x141c2d6492f85a2 0xcf41b988669263 0x8a414b48678a2e 0x24d615482949267) (w 0x24de2b485670fb1 0x24e6238830b08dd 0xfd249dc3d10b59 0x102c3f7493d875e)) (q (w 0x1fbe1e985528817 0x16c249fc3ab0872 0x5fc2c949418896 0x35c06c800a9287) (w 0x10f41a68438928b 0x2b41448110928f 0x252e114855a9293 0x11c24a6c2630bfd))))))) (q (q (q (q (q (q (w 0x16224a7c1470726 0x157c3e9c5bd0fa6 0x254e42e86de92a3 0x3b24aac5bd084a) (w 0x19b412949578056 0xb041d08217084e 0xc6c191863c8583 0x18f620783f48637)) (q (w 0x10e421a804d0675 0x9142a8857c8cdb 0x11bc09f839a92b3 0x256e16a82d308da) (w 0x133a284c3590a11 0x106416b495d89ce 0x105c487495f883a 0x24a61c88928921f))) (q (q (w 0x1a4634886a50ce1 0x258619084d5084a 0x26404a80170065 0x151433c86b28067) (w 0x8a42aa49638ce6 0x17662ec866692cb 0x24ca4b3c27502a5 0x1b943334969833a)) (q (w 0x1b7c2de46e58b7a 0x1b3c36886de92d7 0x167436fc5bd0d9f 0x191632282ce92db) (w 0x36a4b7c6cd0b3d 0x19e433349718152 0x16f436785a28ccf 0x25d62ed86e692e7)))) (q (q (q (w 0x14aa4bbc5bd050a 0x18ec31449798f8e 0x16f412986e70c53 0x25ca4bec0c912f7) (w 0x8c1fa4973853e 0x1b3c2cf402387e6 0xa7c14046cf8b7a 0x8c17b83f292ff)) (q (w 0x260e1fe83f29303 0x11b24c2c40f0bad 0xd542364987881e 0x1b6c2de498986b2) (w 0x262e13681528db7 0x54a4c6c4a1091d 0x1904167498f847e 0x264645a859c8c83))) (q (q (w 0xa1c11749938a56 0x12d625a8592932b 0x16b24cbc3cd0b25 0xb641fb49998ada) (w 0xcb422484349337 0x190e32182ce933b 0x16024cfc4770aa5 0x26862a9855b048a)) (q (w 0x180e167881f0c05 0x54a40fc40f1301 0x19e433949a38976 0x2696087843c8ce7) (w 0x26024bac9750b79 0x25d414049a7880e 0x26a622985ac92eb 0x7ec0a949ab8ae6))))) (q (q (q (q (w 0x16f44a98426935b 0x11c41e7847292a7 0x26c61558292935f 0xfca4d9c2df06d1) (w 0x13419c49b585e2 0x16a61e985a8936f 0x1f324dcc2c50e5d 0x170c3fb47cd8b86)) (q (w 0x1f5e2e187d68fef 0x1fca4adc45512b5 0x20a441e47f390da 0x17362e68002907b) (w 0xa2e7c5cf0005 0x172c00145c98b92 0x172e2fc814a8007 0x52a2fcc5fb0295))) (q (q (w 0x182c0d6414b8bfa 0x8f630e823c835b 0x16f2167c63f059d 0x1b8c2de45fb8dce) (w 0x8f6368823c8b7b 0x17b22f0c6a50bc1 0x19e42fa45ed8cf2 0x179631d85e48beb)) (q (w 0x17da2f7c63b0bdd 0x18ec0d645f78c76 0x17f6364867a835b 0x1812300c6c90c01) (w 0x1b2c2e446058d92 0xb3e36582ce8b93 0x19022fcc6b90bf1 0x1a6c001460b8d72)))) (q (q (q (w 0x187633b865a8007 0x190a2e6c6770b99 0x18e42e7463b8cee 0x18e61e689588b9f) (w 0x21ea29dc3550a75 0x117c160463f8586 0x19062b881528583 0x164a321c3211365)) (q (w 0x2174327465b8a6e 0x19e6080897e8cef 0x1f6233dc25d1005 0x68234dc4a70952) (w 0x2ac31146a58096 0x12c08946b9800e 0x228414946c98526 0x2405788a28d97))) (q (q (w 0x1b8e36d852e8da3 0xf92373c20102a5 0x1b9a418c5891062 0x18a412946e783f6) (w 0x1fbe1e587ee90f7 0x22862aa83cd0ab5 0x16c44acc1bf0a0d 0x10a24d4c9a912ff)) (q (w 0x4042d189b3903a 0x12d24ddc29f0882 0xadc16644b58ade 0x12b425587d8937b) (w 0x267e1ce899e937f 0xee24e0c0ab0771 0x173c33e49c38162 0xe4c09f8470938b)))))) (q (q (q (q (q (w 0x22d42cf49c788b2 0xe742ab49c98a5e 0x273615685b29397 0xfea371c4e70dc5) (w 0x1b2c49949cf928a 0xd2c21a46cb8452 0x274617a83fa9267 0x78c4e9c2990599)) (q (w 0x1946357865093ab 0x275e03382e306d9 0x20c240ec81d084d 0x9c44b348318192) (w 0x207640e85a093b3 0xdba4edc86d0f9d 0x150421349dd8ca6 0x1f624efc5a10cf2))) (q (q (w 0x3041fc49e1895a 0x1a1e31d868693c7 0x11e43e6887712b9 0xdfc23848778abe) (w 0xace159815293cb 0x13ce27984f10fb1 0x279e0fd82a90599 0x265a4f4c6db0a55)) (q (w 0x265e33685378a6e 0x15dc4bfc97f0b59 0xe7418c843493d7 0x110408089de93db) (w 0x27be16f848e93bf 0xa4a35cc0b10d71 0x1abc33749f18412 0x258e4b1842493e7)))) (q (q (q (w 0x23424fac01f07f5 0x1841b749f786aa 0x27ee190842493f3 0x1a624aac32112a9) (w 0xf3c49d46998ba2 0x27e616c89f89277 0x7f610181fd02a5 0x1672101c93b11a1)) (q (w 0x139c2ce493b908a 0xb641ce83f293fb 0xfcc05583bc93ff 0xe9c2a94a0187f2) (w 0x15d42aa4a038ae6 0x281e286866c940b 0xda401b800f0b9d 0x27c1d1865d06da))) (q (q (w 0xcea04fc3e307ce 0xdc193465d869e 0x2742193c36d06d2 0xb641fc4a0981b2) (w 0xd241a184ce9417 0xd262e886888687 0x2682344c2ed07e5 0x157c4fe4a0d8fde)) (q (w 0x43c19a843a93fb 0xa5c15881a0941f 0x284e15682949423 0x8ca50ac2f507f1) (w 0xa5c14a8a178482 0x286e17782d69433 0x4260ce81090529 0x34c50ec0d10015))))) (q (q (q (q (w 0x10ec05783ba943f 0x288e49484709443 0x10e42ab80f91059 0x289616f83e2905b) (w 0x1a92368c0b10da1 0xa52513c293035e 0x11ba514c2a9032e 0x2802515ca23080e)) (q (w 0x10ea516c2d3060a 0x240578a2f8676 0x63a518c66d0776 0x21220c7c5f90c0e) (w 0xfe2193c3270c92 0x1a1c258460785de 0xe7418c88c88963 0x8d2324c4390876))) (q (q (w 0x10d211ac261047e 0x102416b4687873a 0x36450a44098826 0x23261e989149093) (w 0x1ef61e783530f79 0x28ce16984b91229 0x5b2510ca210869 0x1274010817704be)) (q (w 0x28d6176802187f2 0x28de27c82b10b65 0x28e62bc82af0b61 0x169e26d85a710fd) (w 0x245251dc5150905 0x63251ec2d3061a 0x1512302c5cb0c0a 0x98251fc6e10d5e)))) (q (q (q (w 0x247c2954227844e 0x53c2bf491f8b3a 0x87c0a9414f8982 0x28961d08a248aff) (w 0x19ac21246e58dca 0x290e4a181529483 0x16c2522c3b50ab5 0x14040a94a47837e)) (q (w 0xd641a784349493 0x293622889989497 0x1022159c2b70565 0xb5a527c3af1496) (w 0x8a41494a5186a6 0x10245278a4c94a7 0x293e27f85ae949b 0x270e2a989c30aa9))) (q (q (w 0x138a52ac43109c5 0xa7c4ef4a5788ee 0x1f8c1e48a2093bf 0x296e1948a2094b3) (w 0x297616985770bad 0xb5a52fc4f90b5d 0x93414949eb93d6 0x1594106854694c3)) (q (w 0xb5c27b88d094c7 0xb4c1748a0094cb 0x29a62af85a094cf 0xb3c00a864705cd) (w 0xb3c3234a6b8922 0xae415a8152859f 0x12a40ac84908c8f 0x18ec35b856a94db)))))))) (q (q (q (q (q (q (q (w 0x1fb433984288ad7 0x8ec1e2856a8d6f 0xecc06b83f48477 0x168c11d859c8ad7) (w 0x29be11682968477 0xef2489c34d1225 0x15742a44a718792 0xb5427e88d094e7)) (q (w 0x29de27f815294eb 0x16c42d6835512b1 0x29e616a850692b3 0xf8a53dc3a107c9) (w 0xecc1f94a7d8742 0x18cc1414a7f85d2 0x29964128a649503 0x11c4541c41b1049))) (q (q (w 0x15d42d84a8588e6 0x2a262ba85ae950f 0x95a545c5db0505 0x3241604a8d8c52) (w 0x2a4627f89d8951f 0x16ba549c389121d 0xa9c0a94a958376 0x2a660fc8152952f)) (q (w 0x16e44e44a9b83fe 0x15a42b384f29393 0x2a7e0808426953b 0x2a862d08a9d0b45) (w 0x2762551c54f09c5 0x10441fc4aa58552 0x2aa60cd8296954f 0x168a555c85b06d9)))) (q (q (q (w 0x12b42794aad853e 0x28410d4aaf8956 0x116422a82d69563 0xa5a55ac46d1567) (w 0x16ca55bc2950482 0xf242a94ab988a6 0xe844304abb87a2 0xcc452c486194fa)) (q (w 0x22061e78880957b 0x2afe21d80af0869 0x224a4e0c3c91381 0x8941484ac18cbe) (w 0x135434884289587 0x118c321809e8d23 0x11c204fc65f10b6 0x7e44de4ac5871e))) (q (q (w 0x2b261168292958f 0x1f562c587d50925 0x2640c083150065 0x6dc0dd85b28303) (w 0x8942b885549597 0x2b3e00f83f8959b 0x2a5a4cfc99f12b9 0x2b41484a978552)) (q (w 0x7b40ea4ad1852a 0x2b56080863e95a7 0x1cfa56bc51f0e5d 0x146c39d4ad98a22) (w 0x2b761e985d695b7 0x1c5a56fc5170e79 0x6c1be4ae1853e 0x23ca571c2f31216))))) (q (q (q (q (w 0x2b9614f863f0c56 0x1de179807706f9 0x1922573c55b0e81 0x164a324c8d7115a) (w 0x53c2eb48c99192 0x222c295414f922a 0x1ab6356854495d3 0x14ba575c2450465)) (q (w 0x22fc1fa4aed89ca 0x2bb634e8aec95df 0x230e12b88c30929 0x22be3e688af0a89) (w 0x14b424881c709a1 0x16dc35187db119e 0x2bc641b81d4838f 0x1faa30bc61703ad))) (q (q (w 0x1b523f5c8f90312 0x29c41fc4af3838e 0x10ec1e58a5094e3 0x9141174a51887a) (w 0xbda57ac55b0aa6 0x2bde1fd83f5060e 0xebc2ad4af98762 0x154c122855a95f7)) (q (w 0x8bc2ad4afd875e 0x286257fc3af15fa 0x22d44794b018332 0x2c1619d84369607) (w 0xbcc48583c907f1 0x2c26316827e960f 0xbb416b4b0b83aa 0x2c3e0b78234961b)))) (q (q (q (w 0x2c460ae8157114d 0x1522589c4790a89 0x7b437748839106 0x2c5e10b8548962b) (w 0x53a167c2cf05cd 0x20dc0e942e7947a 0x2c6e10b82509633 0x2c76188830907f1)) (q (w 0x1460da81c100a1 0x2c7e2dd881304a5 0xcb421d835909c5 0x142e0df850a9643) (w 0x2c8e587801d0469 0x282a584cb0903b1 0x16ec5854a0b87fa 0x284650882929617))) (q (q (w 0x141a592c4010f99 0x225c2cf4b278376 0x2ca61e583ba912f 0x2cae2398455022d) (w 0xa2596c82b04ad 0x140c2d94b2f8bda 0x171e2e389fc9663 0x11bc599ca9308e1)) (q (w 0x2cde0e18152966b 0xbe259cc4e70b3d 0x15445342f9860e 0x11e42a34b3b80a6) (w 0x2cfe2b68964967b 0xd34120899509c5 0x265627b85ad0b5e 0x16bc216828709c5)))))) (q (q (q (q (q (w 0x16ac4654b418b5a 0x16c4144843a9197 0x2d0426c84db1196 0x265420489c31006) (w 0x15b42aa85530162 0xac42d748cb9576 0x200c11f815309f2 0x154c05888cb1286)) (q (w 0x1baa465c56d0aaa 0x2d0639a899580d2 0xdb25a1c40f1051 0xe0c2984b4585be) (w 0xcb4224843a968f 0x138c27d89669693 0x243c1968b49051a 0x15540588803047e))) (q (q (w 0x23943974b4b8aa6 0x259a4dcc9b911cb 0x270a5a6c23f1452 0x2d2e55d8b4b081e) (w 0x14aa5a7c5c10e89 0x4b422e4b518b82 0xa545a9c46d08e6 0x70a5aac803037e)) (q (w 0x232c5aa8b578552 0xebc18682d305a2 0x65c28685150bae 0x250c11f81531006) (w 0x164c2aa85530162 0x26dc14a48cb9696 0x65c0dd81b709c6 0x138c0218338936f)))) (q (q (q (w 0xebc4db88cb0382 0x14542eb82d10a2e 0x54c40181970a1a 0x154c0588943047e) (w 0x2d32465cb4b0aaa 0x10ce05888030866 0x6fc14a842f08d9 0x232c4e1843309c6)) (q (w 0x14542eb82d3061a 0x8fc0a981970a1a 0x2d2c4a185931006 0x10ce2aa85530162) (w 0x17ea285c50b0529 0x7443e748cb91c6 0x216c3df836d0926 0x173430441d185be))) (q (q (w 0x205c398418d831a 0x182633b836a8b9b 0xb3413482a90b99 0x9cc1378153028a) (w 0x205e28f866c8cef 0x211a471ca970599 0x213c33b827304de 0xef2423c2690cef)) (q (w 0x54a4dbc42f0796 0x19341b54b4b8322 0x2d361c1832111f2 0x2d562d783d30af9) (w 0x26cc4794b598b66 0x26ce2dd85b90642 0x22ac458c8b10b0d 0x8241148741025e))))) (q (q (q (q (w 0x161a5adc7430b72 0x1d0244bc5b9112e 0x15744558b5d8aaa 0x2d6c1488299112e) (w 0x128439e874509ce 0x16e45a64b5f8e86 0x128444b4b4d8b76 0x18625b0c4e7112f)) (q (w 0xa425b1c5551142 0x2d5451b4b65848e 0x21fa51bc2b109f2 0x239c2be4b558562) (w 0xd64289850691cf 0x20142d885af0342 0x291e52385ac96cf 0x7825b2c23f16c9))) (q (q (w 0x15ea5b4c17902ee 0x219422e457b91ce 0x2c7426148e7930e 0x2db60158b3a96d7) (w 0x2bda5b7c5030b5d 0x19f423e4b718a3a 0xc841b4447d8ba2 0x2dce190836a8cfb)) (q (w 0x116423883570269 0x10f44a3833a96eb 0xb644ee867096ef 0x59c13049dd884a) (w 0xea61d482d696f3 0x2dee44a82330525 0x99c5bec26302a5 0x2e062af87a896ff)))) (q (q (q (w 0x2e0e37f855f0df5 0x2e16286850f0901 0x2e1e237892d08b9 0x2d325c4c56d0b5d) (w 0xd5c02f4b4d80d2 0x1202049c093012e 0x25e28b855b0a36 0x141a0edc1db16c9)) (q (w 0x16bc0cd835786b2 0x92c5b28b8b8b62 0x272e2ae89ca971b 0x2e3e16882d308b9) (w 0x1fd45b14b919272 0x1cf25c9c009000e 0x1cfc39d8b9596c2 0x2e5e289851d0a32))) (q (q (w 0x2e5a5ccc4010e6d 0x1d0c3a287411156 0x2e5c4528b92972f 0x9d41568299109e) (w 0xb3415482a702a6 0x7d40ed81529727 0x213c5c981db83e6 0x16bc1ab85b09727)) (q (w 0xff421f85c686af 0x157c2dc847308e2 0x2e6e1fe846e8b8f 0x36a0edc1db109d) (w 0x2a5cec3f50046 0x1cf203ac07500e2 0x2e8639d8b9f8a2a 0x10fc22088070e71))))))) (q (q (q (q (q (q (w 0x201c581852a900f 0x128414484e70706 0x1cec5b1873d0e6a 0x147445285190a3e) (w 0x1d0c3a282990b72 0xa1c03a8b68900f 0x201c37588a516c6 0x9d45cb85130e7e)) (q (w 0xab415381530e2e 0xb3414c82a90556 0x1d64278b9303b6 0xb5a0edc9990e81) (w 0x54a1c9c393072e 0xdfc2394807836a 0x2da6250852c9607 0x20a25c9c54f0905))) (q (q (w 0x20942d94b9787f6 0x2e96286873c9747 0x4425d3c5130e5d 0xae45d14ba9809a) (w 0x130a5d5c4ff072a 0x11b25d6c53d0a1e 0x154c3a04baf9252 0x2ece15a85ae9763)) (q (w 0x1cea5dac3210e71 0xc842144bb7825e 0x2eee36f85a09773 0x123a5dec8450cc1) (w 0x146439746ad8d5a 0x280400382f6977f 0x139c4f44bc1877a 0xaf42d849e98b82)))) (q (q (q (w 0x5fc18884c4857b 0x62426844c58b22 0x2f1630a81d69787 0x16ca418c4011061) (w 0x12dc16b4bc7887e 0x191401680ee9793 0x1f625e5c1f10ba2 0x2445e6c02d0056)) (q (w 0x48c15182a11796 0x1bac22284430242 0x5140a387170e06 0x3ba5e7c1370282) (w 0xac090811f0bde 0x14b42528ada97a3 0x178404883830e6a 0x2f4435480ef0bd6))) (q (q (w 0x166c39f85c10056 0xae0918121023e 0x1d0c42388290fa5 0x257c20f84710712) (w 0x3be1fe8411028a 0x2442f186a70a5d 0x17443228387005a 0xa8407787030056)) (q (w 0x47c22181230546 0x10fc39f85c1088a 0xae2cd859907fa 0x24623c87dd0b79) (w 0x3be16181010d6d 0x47e3b984010e09 0x782091c27b0b99 0x35c005819304be))))) (q (q (q (q (w 0x1e41cd419383e6 0x2c0c980710a26 0x98c0a983f501ae 0x1d0c20087370046) (w 0x1c0c16b83cb04d6 0x11cc237892d0246 0x157c5ca407187fa 0x10b4241874109c6)) (q (w 0x1d145c783f30f76 0xae40d881bf0e6e 0x1d0c0a98401056e 0xb3413582630532) (w 0x2df20c9c73b07fa 0x1c0c39f819303e6 0x1c41ca83050a3a 0x48c1fe847308de))) (q (q (w 0xe6a038c12304ce 0x11b40c9c2d305aa 0x1d0a0d8c8c9122a 0x50408a425f84d6) (w 0x97a161c27b00e2 0x174638187370802 0x11241f9830905ad 0x178623688fb085e)) (q (w 0x12422f5c2cb03c1 0x1a743dd87bf025e 0x139c3fd852b05b2 0x19fa353c4a10e7a) (w 0x4bc468849109ca 0x112c21a83af074a 0xe0c25086a70e8a 0x146428987350e7e)))) (q (q (q (w 0x1cec2f581550a3e 0x12c02680450a3a 0x19fe3a181470dd6 0x44406b80af07e9) (w 0x5042e8826b0cfe 0x16e413d83fd0586 0x2a161c0710246 0x17461fa802301ae)) (q (w 0x2c0b380d90469 0x17462e883af0762 0x1a9c236844b0e89 0xbdc39f8383060a) (w 0x147c28c85130e6a 0x19fe0aa81690e76 0x1d14340844b0c91 0xe0c25086a70922))) (q (q (w 0x1cd439e812f0e7e 0x1cec28f85190a26 0xebc3a0815502d2 0x1240f981e082d3) (w 0x10ec1a78507009e 0x144c28c844b11a2 0x1514355859e8c93 0x1d14455829f09ce)) (q (w 0x1cf4097873f0c92 0x1d042dc85190a26 0x147439d4649873a 0xe940b486490d03) (w 0x17443a185b9075e 0x1242f5416984f6 0xfcc33f843d009e 0x1c5c2e8800502d2)))))) (q (q (q (q (q (w 0x1cdc0a381410dd6 0x9ec1fe87430802 0xb0c03881230b72 0x147c39a40498e06) (w 0xfcc184898082d3 0x48c13580488587 0x1cf44d9873e8093 0x147c28c85130e6a)) (q (w 0x11b22e8c441053e 0x17443a2464986fe 0x1ce40a087170202 0x10aa2e8c0710092) (w 0x1a9e1b4867f93fe 0x1ade2dd885b0cd6 0x1aec29588db0b0d 0xc8425086b70d3a))) (q (q (w 0x1cd439e873b0706 0x1cfc28f85190a3a 0x100439b85d10a26 0x40413582c90e86) (w 0x51c0a086eb0e2e 0x1c402487030e72 0x21b409185b907fa 0x2042024c84704f6)) (q (w 0x2d02038c2d112be 0x12c22e8c38d0732 0x242423942db85b6 0x24a41c982068963) (w 0x1f7620688808d6f 0x270229dc1bb0a75 0x2bc4db47fb87da 0x23e62e088f891b7)))) (q (q (q (w 0x23ca47dc5bf14d1 0x117c53d48f38b82 0x270606c8b78936f 0x28b2321c4610c85) (w 0x118451249ff8616 0x28b60a88a36944b 0x2b92372c4610dc9 0x146440b4a378b82)) (q (w 0xb6e16f82da902f 0x25423f0c5c30fc1 0x11844b049518b7e 0x264e2e0899292c3) (w 0x382534c5c31125 0x29f206fc0df000e 0x147c5b840e188be 0x27f62e189fc94f7))) (q (q (w 0x255253ec0091601 0x117c430495588c2 0x1fae2e087ea88bf 0x239a0e8c46303a1) (w 0x6d42834861881e 0x134218833c91cf 0x22842c0855495cb 0x27d600d89f49603)) (q (w 0x4420b3c1670469 0xdb25b8c005000e 0x19e2dd806705c2 0x21b2170c4790921) (w 0x124a5bcc27b0a26 0x289439b4b9585be 0x2f4e13d886c97a3 0x48a5eac2b902a5))))) (q (q (q (q (w 0x2b041f34bd784d6 0x16ec2dc82df0942 0x2f660a386ea9583 0x4042144bdb8706) (w 0x10fc22587390642 0x139427387450b66 0x1b0c33586a30a56 0x1c5c164858b0d76)) (q (w 0x16ec2dc8bdb0282 0x1cd428c873d0092 0x2f5c3a184a10a3e 0x147439d8b790e7e) (w 0x14ac21f89e497bb 0x1d1427389e591e6 0x1b0c15c88450d46 0xa642c581530d7a))) (q (q (w 0x2f74166883904ce 0x1d0c39d873d0942 0x16e428e85190e7e 0x2f5c5bc81230092) (w 0x139c28c873c8093 0x1e9425087b896f3 0x2f763f789c297af 0xb541e5839b08d9)) (q (w 0x15843224bdf85a6 0x9ec024886c97c3 0x26464c8852c8093 0x48c5e9894d0091) (w 0x48e25086808093 0xa7c47d4bd38e86 0x1946328836c97c7 0x2f963d084a10f69)))) (q (q (q (w 0x2f9e3c6855f0f21 0x15625f4c32109a9 0xf341fa4beb8aba 0x2fbe4f38b7e97db) (w 0x213a5f8c0a70525 0xa4a5f9c51304d6 0x54443986a58d4a 0x98c4274873854e)) (q (w 0x112c4e64bf58a26 0x2fe6133815297ef 0x21b25fdcbf50dcd 0x2ff6289884f17de) (w 0x2ffe2898b7f109d 0xa4436881950225 0x2e14114894b0526 0x2d8a600c5af0af6))) (q (q (w 0x60c3484c038452 0x16ec149829101f2 0xfd4235853c8d23 0x1cdc348825d16d6) (w 0x22ac4b1839d0742 0xc84601812f0e82 0x144428787350e76 0x110439e85bb170a)) (q (w 0x213c4368c010e8a 0x1cd2348c7170e72 0x10a419089638a22 0x22ac2ce86cd0cd6) (w 0xa4407c82290e82 0x13fc3a28441126a 0x1c5c34884e5036a 0x21b42dd85b90282))))))))) (q (q (q (q (q (q (q (q (w 0xb245fd8bf5109e 0x1cf42898bff17fa 0x19ae39c8bf30a1a 0x19aa348c50f0e75) (w 0x19ae289884f04ce 0x2fd627f857b149d 0xc7420182a10d35 0x1b3426785890b3e)) (q (w 0x1ac436e88cf0d76 0x1d0409788ab0a8e 0xa44104822916b6 0x68c2dc84e5036a) (w 0x14f2600c73d0e86 0x2d6c02e849f0722 0x24d414881c3021e 0x1cd43a28c01028e))) (q (q (w 0x143c286873b0a22 0x1c0c0a0871717f6 0x2ff41648bff108e 0x21b44278bf30cd6) (w 0xcec5284c058a26 0x127c29e83950722 0x1942528cb5b051a 0xe7439b854505be)) (q (w 0x24a41c8866d074a 0x1cd42dd837f08d2 0x1cdc3df89ee8ca3 0xc442c385e10d76) (w 0x194429e8bad093e 0x30140ca8a510526 0x300c3a0812f1156 0x1d0c2dc87451802)))) (q (q (q (w 0x50438b88470e06 0x1cec5f9850d0902 0x14445a087350a1e 0x19ac164826717fe) (w 0x144c436884f17f6 0x16ca328cbfd028e 0x19ac32884ff0896 0x1cbc5ff8bfd0592)) (q (w 0x25e42c346518a26 0x161c20289e08cd7 0x23e24bcc5b90b12 0x24224f0c5c706fe) (w 0xa844df4a5188b2 0x167c2968443088a 0x2d1a4dfc5b90b3a 0xa8c0a54b5b8942))) (q (q (w 0x141402e81c297e7 0x78412d829080bb 0x1eba5fdc04504b7 0x1e625fec7b30abe) (w 0x1b625ffc72b0882 0x15447981270bee 0x222c29640558546 0x16e423c84a10a8e)) (q (w 0x69e0d386049117 0x1d2600c9d90e85 0x301e2e68c058282 0x302e1518c098e2e) (w 0x1d0a606c1410e2d 0x54c39b82751062 0x1cc43a08225075e 0x1a3c35785490e06))))) (q (q (q (q (w 0x82418c839d09a6 0x10ec21c81830322 0x16ec2dc82950526 0x173403a8145109e) (w 0x175c1fe8bce981f 0x19a416885e50bde 0xb7c4ec83e900ba 0x20c439a87430706)) (q (w 0x1cdc39d851f0192 0xebc2a8851d0bfe 0x16542dd85b9044a 0x46c328873f109e) (w 0x1bac0a28703021e 0xa341ce8731028e 0x1ce403a873d181e 0x10fc2cc859b0882))) (q (q (w 0x46e2e682991812 0xa3408d8b650465 0x166c39e8c0f021a 0x1ce414c843f0b32) (w 0x46e2e68c090882 0x2f2c0a584050c75 0x211435189bf03e2 0x1b1c35e86c30bde)) (q (w 0x4dc4ec874312f2 0xa8460586510e7e 0x16640908443088a 0x1bac0a287030b36) (w 0x173403a8c09028e 0xa445e5c1910243 0x173414c884f0236 0x17345e5884e8237)))) (q (q (q (w 0xd2c08b833a9797 0x914121846d07ae 0x10fc0f185ff0056 0xd3c1a881c28057) (w 0xa4401588170242 0x1bac08d84351796 0x43c0a38651109e 0x166c03a873d181e)) (q (w 0x173414c843f0b32 0xae60484410e72 0x46e194890f08d9 0xae42785190055) (w 0x4863af855f0ec1 0x213a121c8ab0e81 0x2f6c39a43518a32 0x194439f85cd00ea))) (q (q (w 0x166e28f884e8b33 0x44a121c5950485 0x1d7e5688295009a 0x19843518845123d) (w 0x172330c5b90cca 0x17616589d90322 0x16e424f85990a55 0x2e722ccc6510e7e)) (q (w 0x6441488ad10aa2 0x16640d8857102a6 0x139c2ce86d50d46 0x16e420785190e7a) (w 0xac328873f0b2a 0x173403a8145028e 0x1574427829904ea 0x17345ed80748b33)))))) (q (q (q (q (q (w 0x18ea40bc6510e7e 0xfa41f3831d0782 0x16ec16f84a306d2 0x9540af85190e7a) (w 0x172c03380c90c02 0x1bac39887370296 0x264c29781750e06 0x18a442d865f0d46)) (q (w 0x167436c86cd0daa 0x194439f884d0b72 0xac60482a11816 0x1d40a38817028a) (w 0x54c0c882910412 0x19e2e68299109e 0x1cdc39d812f13dd 0x14bc46f836c82bf))) (q (q (w 0x17bc351865307fa 0xfa433486650cc2 0x1cec2a982df073a 0x1cdc064851d114a) (w 0x8cc38186eb0e62 0x6442ae829115a2 0x16e4138815300ce 0x51401581370b76)) (q (w 0x9d4328873f16f2 0x51c40b884f0532 0x2d4a033c5cd00ea 0xc340c889350bc2) (w 0x13040a982d105a6 0x16642c9851d04e2 0x165439a8067081e 0x213c13a86510b9a)))) (q (q (q (w 0x54c0c8887e80cf 0x19a12ac84f0b9a 0x161a033c84f0a3e 0x100456044c18942) (w 0x1cc43a187370192 0x1666328873f0e06 0x1ce434e83211481 0x166425083af0a56)) (q (w 0x1cf42a9839d0e86 0x147428c88a50e76 0x194439f85bb0b72 0x147c39a8817028a) (w 0x90c2e68075109e 0x1cfc5bc802b0aba 0x178642780670ca2 0x205c2f08bd31325))) (q (q (w 0x2de4033851f0e6a 0xac328873f109e 0x1cfc5bc884e8057 0x166c39a40678ca2) (w 0x16ec40b836a8bc3 0x1986057855a8c03 0x14bc00981a50319 0x1a8c300836909a6)) (q (w 0x3fc07e885b10ea 0x23cc4d986cd0daa 0x1242dd85b90882 0xac328873f109a) (w 0x1cd4190881700ce 0x3f61a8873d0b36 0x2cc05a800d1675 0x43c09381250016))))) (q (q (q (q (w 0x4dc568829501f2 0x2cea07fc5cd00ea 0x49c09280b3016a 0x41400185f2831b) (w 0x1c0c16480fe8007 0x5d40a381450dd6 0x17dc351852f0a56 0x16e447986d90daa)) (q (w 0x194439f85cd00ea 0xd4439e80670056 0x1ce42cd8735102e 0x3fe603871701fa) (w 0x173403a82c90529 0x57c4c382428be7 0x1efc07f843f06a2 0x1a7c422859f0d3a))) (q (q (w 0x166c39a88170a56 0xac2dc86510e7e 0xebc2a9415f80ce 0x1cdc16f809e8c03) (w 0x15740af853f0c02 0x1a7434f88450b3e 0x194439f85b90a56 0x205c39e80670056)) (q (w 0x3f439c859b0e6a 0x301c38b80ff0886 0x27e1a884870902 0x14bc059808101d1) (w 0x1942f786a30b9e 0xf9c41e86690cca 0x261c39b80c905b6 0x128c25287430c8a)))) (q (q (q (w 0x16ec2dc809f0942 0x19c328873f026e 0x1cc42cd8735102e 0x1bac2218445087e) (w 0x3fc0a28703028e 0x173403a8c070e2e 0x213c23683fd0d02 0x2c00680ff087e)) (q (w 0x1ce42f9810d021e 0x1734603871701fa 0x176164805c80cb 0xe742cf8bbd07d1) (w 0xd2c2eb84350aba 0x166416f805d05a2 0x1cdc064851d0e76 0x213c2ca85bb0b72))) (q (q (w 0x1cd41a880670056 0x10fc0a287030e62 0x3f439c85f3021e 0x3fc0a3806508d6) (w 0x173403a8c070e2e 0x8a02ec6510b36 0x225c3a14081875e 0xac328873f0486)) (q (w 0x1cec173809f80ce 0x194442785950a3a 0x11ac0c9805d0102 0x434087800b00ca) (w 0x1ce42cd86510be6 0x301c38b814701fa 0x63202ec5cd00ea 0x51438b8703018a))))))) (q (q (q (q (q (q (w 0x173403a81370282 0x147457d8bb680cb 0x1c0c14680c90e6e 0x110439c81450876) (w 0x173402e819b00ea 0x10fc23b8731109e 0xc640f88065181a 0x1a8c26884d30a5e)) (q (w 0x1b3436a85f710ea 0x1cfc03a85b90db2 0x60c033802b0ca2 0x173402e819b0e7a) (w 0x27a032c731109e 0x1cec240860113b2 0x1c0c06487370a3a 0x1c5c2208739028a))) (q (q (w 0x23cc2cf855d180e 0x194439f80750b72 0x1cf40c880670056 0x213c2e6805d0336) (w 0x2f6c0b440e98e62 0x1d4074806501fb 0x213c2e686510e7e 0x1962e6807517b2)) (q (w 0x3fe2e6814700e9 0x31400183210bc1 0xec398809b0092 0x3a4366887509a6) (w 0x66c39e80670306 0x19442785cd00ba 0xa4032c6770e06 0x6b204dc6eb0bda)))) (q (q (q (w 0x3162e58b3b03de 0x4a404380850a5d 0x17d42f685b901ce 0x22c0f880c4810b) (w 0x21408e80b501ca 0x19403a81370136 0x1b5435186d90bc6 0x1bc18f85c50dd6)) (q (w 0x1b3443a84d30642 0x194439f802b11e6 0x66c39e80670306 0x177c42785cd00ba) (w 0x14b2037c84d0b92 0x2dc0f88645095e 0xc7c0378125031a 0x17d403a81370b72))) (q (q (w 0x21d426986d50d46 0x1cfc01588f30d9a 0x1cf403381830ca2 0x213c2e6805d0336) (w 0x23e2037c5cf0dd6 0x15c0f88325102e 0x1bc0018127031a 0x4dc02485cf0c96)) (q (w 0x1b5435185f500ea 0x23cc366887509a6 0x60c328873f0056 0x1740cd873d00ce) (w 0xe375884f0b9a 0x4dc00180b30109 0x23cc36a86a300ca 0x19c328873f0056))))) (q (q (q (q (w 0x213c02e819b0e7a 0xe2e680750dd6 0xee01d8053024d 0x14ac31d83030051) (w 0x16e40f880890296 0x14e02b86d50d46 0x14c037c0fd11f1 0x49402a80b7016a)) (q (w 0x1a8c2f68065024e 0x21d4269803b0daa 0x194439f88f30d9a 0x66c39e80670306) (w 0xac2fa884f00ba 0x1bac2e68075026e 0x1cfc08e808480a7 0x173403a81370ca2))) (q (q (w 0x14ac2518ada80ab 0xc7c39a863b070e 0x52c2f881050642 0x16e40f881ef0bf2) (w 0x1bc328873f0092 0x15409480b7016a 0xec001800100a6 0x19403a81370dd6)) (q (w 0x134c36a86a30bea 0xac47986cd10ea 0x19c0c186510e7e 0x173402e819b0e7a) (w 0x1d407f8c0d109e 0x6444ec40018b9a 0x1734427805d0007 0x14e2ae86008077)))) (q (q (q (w 0x1cec2408b61013e 0x1d0c20087370a3a 0xac328873f0076 0x213c02e819b0e7a) (w 0x200434040558b9a 0xb431d814b03de 0x255c07580ed016a 0x194439f8075026e)) (q (w 0x173402e819b0e7a 0x1546008065109e 0x110c39c81470dd6 0x17b400084450882) (w 0x173402e819100ea 0x66038717109e 0xec3a181230b15 0x23cc220873900aa))) (q (q (w 0x1c5c00086c50dae 0x194439f85b9180e 0x1740cd873d0056 0x1c0a000c84f0b9a) (w 0x173403a8001028a 0xae2ab87408003 0x23e2016c3351349 0x156479803b916a)) (q (w 0x2fe202eca3b09c5 0xa42032c2a70552 0x4f416640678452 0x2160d78b7e80df) (w 0x21e0a981af0599 0x2782044c5b91161 0x1c5c0a082cd03c6 0x211435189fd0882)))))) (q (q (q (q (q (w 0x194439f86bd0d86 0x26e22087168117 0x9842ad849b0a41 0x44c05386d1012e) (w 0x8a4365812d0896 0x6d416689cd16b2 0x19440c881af032a 0x1ccc154826b04c6)) (q (w 0x236c2d840978092 0xc1c47f409f8c72 0x2d1a059c3f507f6 0x1cd40f686a3093e) (w 0xdf43978671062e 0x109c16c8031104a 0x117c002804517f6 0x1bac39c81130742))) (q (q (w 0x16e40a3894108d2 0x2b44328873f0b76 0x100409680f90e82 0x119c3a187030e6e) (w 0x140c49a809f0166 0xb342d8829104ba 0xaa40338b590376 0x124399826302a6)) (q (w 0x16c4572884704d6 0x19c49a8b590a06 0x98c0a982a9012e 0x2de13580490e66) (w 0x1cec39781ed1115 0x1bac0c9851b0a3e 0x1694421814708da 0xb3405b855d0afa)))) (q (q (q (w 0x2d6410484e50376 0x25c03382910e82 0x1d0c328873f0e7a 0x98c0a982a904d6) (w 0x28b204bc0490e66 0x2de154819700ce 0x1ce439d851b0cd9 0x15242a383a1025e)) (q (w 0x10042c486bb0dba 0x97404f83f50e6e 0xa443a088430412 0x6d42ae8067126a) (w 0x10fc4e685b10a06 0x1c0c2dc80b7012e 0xaa41358743108e 0x124399826302a6))) (q (q (w 0x19444c48504812f 0xc640e484d2818b 0xe7438b8435137e 0x1a8c39c85490216) (w 0x22c43a86dd108a 0x1ccc35d86bd0d86 0x194439f84e70092 0xb2c02081c28117)) (q (w 0x314424846f0016 0xff402487330552 0x22c2c484010e6e 0x2d7c39d851d0e5e) (w 0x1c0c2dc873d090a 0x1d0c328873f108e 0x2b4449a87450346 0x1d0445582910412))))) (q (q (q (q (w 0x12439982a900ce 0x7345a3404184d6 0xb644a788710dd6 0x12842dc83fb1212) (w 0x11c2045c6510e7e 0x1cdc0e8837f17b6 0x1cfc25085b90116 0x10fc045c7bf0ca2)) (q (w 0x1cdc32481d0818b 0xe7406280e587ea 0x1b0c36e86a30a92 0x1cd425085870d76) (w 0x145428b872f0e76 0x16e421f80410a32 0x8243a186510e7e 0x1d04455829104ba))) (q (q (w 0x12439982a900ce 0x22c07240c584d6 0x1b743518549073a 0x12842c386bb0d86) (w 0x145c397873b0e6a 0x16e402085190a2a 0x8243a186510e7e 0x1d04455829104ba)) (q (w 0x12439982a900ce 0x295439c404184d6 0xe8423b84e50e7a 0x15242a3859d13fa) (w 0x1aec35e86dd108a 0x1c0c2dc84010b12 0x295c39e408b908e 0x119c36e85c70a8e)))) (q (q (q (w 0xd641a685890d76 0xfd448080b307fa 0x10446d808b0e6e 0x82412e88ab018a) (w 0x19c49a82910e82 0x1d0c328873f0b72 0x12439982a904d6 0xe0c47c40418e8a)) (q (w 0x1b5428d86a30e6a 0x1d0409789fd0e76 0x1d143a184771806 0xe1449b408b8e7a) (w 0x1fdc47c859d070e 0x134443a869d0d9a 0x51c37581ed0116 0x1d0c02487330b72))) (q (q (w 0x1cf4273872f04d6 0x22e328873f0e8a 0x128424881cd0a59 0x146c39a40c58b72) (w 0x23e439d8bdb01cb 0x21d4341869d018a 0x1cfc27384d10d1e 0x1f144bc40c58ca2)) (q (w 0x23e44e486a10542 0x1cec28d873517b6 0x300c3a0812f1156 0x110c22280c508ee) (w 0x1bac0f681410e2e 0x1cf4273808b028e 0x6bc0cb872f059a 0x1d1402081830322)))))))) (q (q (q (q (q (q (q (w 0x54c0d182a9012e 0x9ac131873f0e86 0x1c0c02487330ca2 0x5a2020c267108e) (w 0x10442788470b32 0x6444ec808b8d02 0x1243998041109e 0x31621783b8812f)) (q (w 0x22942d885530fde 0x22a073c2790ada 0x2b4411980e704ea 0x25c5b282950522) (w 0x1d4164884f108e 0x1ccc02080010e8a 0x116c089408b8092 0x27d42a883af0b62))) (q (q (w 0x78411980450016 0x2d9414a829115a2 0x1d416482cb109e 0x39e2338b9c812f) (w 0x1f142c483fd0045 0x1ce419084d30d1e 0xd3c3468ae30e6a 0x2734272850706aa)) (q (w 0x16e45bd800b01ce 0x157439e808b108e 0xb24000874506ae 0x104427851300ea) (w 0x15f2073c0490e66 0x3a61ab8b5914f2 0xa3431c822d01cd 0xd5c0cc81830e86)))) (q (q (q (w 0x1d14423887d0336 0x144c03a82c90002 0x1243998041109e 0x1ccc0208c0481cf) (w 0x229457d40fd8092 0x29ea07fc84f0226 0x3fc00380a7015e 0x3f40cc80e70526)) (q (w 0x43a2808b012e 0x1ccc42780750592 0x3a2073c0410092 0xd5c07380fd8496) (w 0x211c43e80970336 0x1d4164884f0a26 0x43a280490e66 0x44a04bc08b0082))) (q (q (w 0x16c43008045025a 0x15b44528ad103c2 0x276412a8191126a 0x213c04b827504e2) (w 0x1d1403a82c90596 0x12439980410002 0x1408940978116 0x16c43008171025a)) (q (w 0x15b4452851d15a2 0x276412a8191126a 0x1d4164884f04e2 0x1ccc02080010e8a) (w 0x25c0bb808b0092 0x21f45c682788117 0x1d1404b81770116 0x1d400085130592))))) (q (q (q (q (w 0x1ccc4238041109e 0x10c43af40418092 0x25e175837c8117 0x39e07481bb16b1) (w 0x23ea07fc1ed0dd5 0x1682082c5bf0dbe 0x19cc36684271396 0x124208ec7ed0f9e)) (q (w 0x1cd2091c12f0942 0x2bcc2cf412585be 0x139c2e0855f0942 0x100406487d0824f) (w 0x57e10b82528253 0xa4a0b4c2651315 0x29844b24171855e 0xe74441828482ef))) (q (q (w 0x12421d843501f2 0x70e0c88ad0835b 0x7263bd815b0ea9 0x1d4a0e6c4790f25) (w 0x9420e8c049058a 0x11e40ad8bc311b2 0xa420f8c217058a 0xab42d74243855a)) (q (w 0x16345d5853c84ab 0x27640fd82b90b5e 0x56c48e42659522 0x1d4c0c4875a855f) (w 0xb9e0248b1a85b7 0x1cd2175c1010e2d 0x2dcc3aa430388c2 0x1f0c17343078eb6)))) (q (q (q (w 0x1cec3a0815b03a6 0x75430a836a863f 0xe1e58c85fa86a3 0xebc4a380b30871) (w 0xc1418587ba8863 0x1242e085bc88bf 0x16660248974895f 0x28122cdc15b0e5d)) (q (w 0x65c03345c7844a 0x173610a82588b93 0x2cda2efc3a1162d 0x2f0a023c047007e) (w 0x65403345e189ce 0x8a42ab45e38552 0x17c605483f48bdf 0x1b8a2f9c1f90599))) (q (q (w 0x10a22fac5c10706 0x1f7c2c346159502 0x199635c83b88c8b 0x58233bc5670c75) (w 0x5860e981d50022 0x1e1a302c03d0c09 0x2a7429546818942 0x1b1646784d08d1b)) (q (w 0x17ea365c4e7095e 0xcc440a46d59516 0x22841dc46d79052 0x132c21446df8ab6) (w 0x157440e44cb8b46 0x112452d4753873a 0xe244af47c385aa 0x1f7e2728bc68fa3)))))) (q (q (q (q (q (w 0x257a322c4a10c89 0x45c236481786aa 0x20f62258814903b 0x211e511841708dd) (w 0xe4a426c04911a5 0x216e23784710832 0x1302441c56d0b61 0x13b434d488b8b86)) (q (w 0x22c6224890e912f 0x22d602481891195 0x2042465c1eb1539 0x243c23948d3921e) (w 0x115422c811711b3 0x23fe0f688f891bf 0x11c42398459121d 0x172c2fe847a9203))) (q (q (w 0x2476058822e88f7 0x11b248fc1471589 0x9cc4d6493787fa 0x80a4a3c26f059a) (w 0x112c238846f102e 0x255e412846e902f 0x9fa4bac58f08dd 0x11e436549798312)) (q (w 0x262e1258bb28d97 0x28124c9c4790a95 0x1a6427a49a58442 0x25ac46b84d48d33) (w 0x8ac52249b388f2 0x235619088d4937f 0x20924e4c90f08dd 0x50c42d49cb872e)))) (q (q (q (w 0x15dc26c8a2090b7 0xa0a4f0c9410b66 0x18b60c487f10c5a 0x1ca6394855f0e59) (w 0x87631d861b0439 0x1c0a30dc2df0c69 0x15b452149ef8192 0x20d60ad8834945b)) (q (w 0x8cc00481a115a1 0x1a9635282909477 0x137602784dd0cb9 0x2d1232ec56d0e81) (w 0x1662520c15b178a 0x40438e4a438412 0x1c0894a458ef2 0x15fc0b84a55800a))) (q (q (w 0x1c08c417182a6 0x22e43d54119800a 0x22e655785308aff 0x166244fc89f04b1) (w 0x56c39d4599842e 0x296e0ad8b9494af 0x200a530c2250525 0x200e2a985550162)) (q (w 0xb8253cc0af0525 0xb9c3994a7b82b6 0x2a2e15c8bf49503 0x2a4610b88ab0a8d) (w 0x2f54560c6e70599 0x1e9c26087aa958b 0x13043b94ae38f3a 0x1fca572c76b0ede))))) (q (q (q (q (w 0xad41ab4af39682 0x3fc39f4b1782a2 0xfde2a683f681ff 0x2c6641b80ff03ad) (w 0x1cf2126c24d0aa9 0x6243d34b1b8fe6 0x1fac39f4b3b8ede 0x2c225a9c7330e8a)) (q (w 0x2c543b74b098312 0x2d7e4f38152962b 0x54c5b9c2a90be5 0x7e40ff8b7c96f3) (w 0x1a43794b8d859a 0xf5405e4b958ef2 0x1ba098c1310266 0x1be3928153056e))) (q (q (w 0x1cfa099c8bd0e79 0x54454543d58a1e 0x2a2e15485c8917b 0x1eea5d5cabb1341) (w 0x155c24c861907a2 0x19b25d9c3af16c6 0x2ede30c82d507a6 0x16c0e0833909c5)) (q (w 0x4f4563405b8366 0x70624d84808367 0x2b1e495826b1806 0x1eba5dec319086d) (w 0x1eb25e2c7b312a2 0x1ec25e3c7750312 0x1e8c3d5857f0d96 0x1b2e3b987b90f6a)))) (q (q (q (w 0x1ae411a8025161d 0x21ce10f88729797 0xfe25e2cbc50f61 0x10bc52a42f185e2) (w 0x1f3c4494bcf825a 0x2a5654a83569127 0x224a52fc2b914bd 0xf343364bd38942)) (q (w 0x16c42d9857d0a06 0x13e42bd8a5e97f7 0x2fb42be457b8572 0xae42834bed9086) (w 0x80c602c5b1069e 0xfbe1f7884306fa 0x2a2c26f89a517f1 0x2a2e15680670a42))) (q (q (w 0x27341668bcf0015 0x2fb405985b0979f 0x301e0d9815297db 0x1cea604c3af0e81) (w 0x3fc5794c0b97a6 0x12046014af3838a 0x6d40578bce981b 0x19c4a58293035e)) (q (w 0x2f3e15682290bc6 0x14ba607c1bb040d 0x1b6c5a348b99172 0x2ff459e46db83da) (w 0x2e02608c7af0f4e 0x157c59c4b8189ce 0x1e7c3d287a10f3a 0x304e273896c9673))))))) (q (q (q (q (q (q (w 0x1c7247fc6a311fd 0x3056390872511aa 0x126e130849b16c5 0x1e0a434c2b710d1) (w 0xa0260bc6fd00d2 0x12414142818092 0xa1602482848507 0x19e213fc04904fd)) (q (w 0x1243f846798092 0x118e2318b448fe3 0x22f233ec4610cf9 0x5442bd48bd84ca) (w 0x2d1602487ce8af7 0x5da5f8c0a917e1 0x170c5b44177843e 0x18b6024862c96d3))) (q (q (w 0x2fd24d4c4531351 0xf245ef4bf582a2 0x1fae02487ea97bf 0x20d230ac0490c29) (w 0x1244bb4835858a 0xabe16282ae92ef 0x227a36ac0490da9 0x22c14a489f858a)) (q (w 0x277e02489de8117 0x2d4a093c479024d 0x1244164b538082 0x2c660208b18905b) (w 0x63245cc5bf1171 0x10418f418d8272 0x57e024815e863f 0x25e2230c4611771)))) (q (q (q (w 0x15cc4d449798092 0x28f61858a3c9353 0x2902371c5c10dc5 0x30443cf4a41858a) (w 0xb545174bb98f62 0x28be5bb83bb0796 0x29c64fa801f14e1 0x78c1bf849f0a79)) (q (w 0xb7c3f88463091e 0x19342314c1180d2 0x1f4a60cc5310c9b 0x1d0c3a080411156) (w 0x307620087029837 0x1d0c60d8c1f8e6e 0x1cd2610c1451837 0x139c2fa8b6915b6))) (q (q (w 0x1bac020873f01fe 0x496092873a95b7 0x2b6c2878c238a22 0x145428b812495b7) (w 0x186256dcadb0e7a 0x82421c8557088e 0xa7c13f80f90e72 0x1ccc0c4863f15aa)) (q (w 0x2b563a2873d158e 0x143439d88c50e7d 0x3041ce8ad50a2a 0x1aec56d83e707c6) (w 0x1f3c33385db0d3a 0x1d1402087ed0bf6 0x1c5c3a187030802 0x100438a48c58e6e))))) (q (q (q (q (w 0x5044628c2095ab 0x2502462c145028e 0x1352474c2ad11d2 0x1ccc0c489770a86) (w 0x10d407c831911d2 0x1ce41ce844b0872 0x1aec3a189b707ca 0x233c3f686670f9e)) (q (w 0x1043a0873d0b7a 0x15744a0873891d3 0x8242a585470742 0xab426881830486) (w 0x1cd45ed852e95b7 0x143c28d80ff0e7e 0x139456d812f0e76 0x714156887316b2))) (q (q (w 0x2b6e39e8741028e 0x3fc2888c110e69 0xb745f04c118dd6 0xc941d080e1147e) (w 0x1a403185cf0c96 0x13941a28c1103aa 0x1bac09789b31786 0x195439b87030802)) (q (w 0x17ec41b87ed0cce 0x1d042de88cf0fb6 0x18e39e81890082 0x386287851b15e5) (w 0x2b6c39980630e76 0x20dc3e7869d028e 0x1abc2de88cf0bf6 0x30c020873d0dc2)))) (q (q (q (w 0x1d0c20088e9018e 0x1cdc0a28703118a 0xb762bd8b7e80c7 0x2bc2031c8c500c6) (w 0x3fc28d86c71682 0x2f3c5c284811232 0x12c5b381a10aba 0x8a403382930306)) (q (w 0xc9602081c5055a 0x26ac2d6844b1385 0x2da43f084e50aba 0x173e02080ff0e7e) (w 0x1f4c0a9855d149d 0x26942e782670592 0x1a7420084810e76 0x51438180630f9e))) (q (q (w 0x231439b8743028e 0x17ec41b80e10082 0x1cdc020873d064a 0x51438181470e86) (w 0x2d1a031c8c500c6 0x2d042508bdb0c9a 0x1cec07f873f0e6a 0x18c28a850d0a2e)) (q (w 0x1cdc3a181470dd6 0x284c133880680c7 0x19b2070c2ad16b2 0x2624236843506e6) (w 0x4344a0884311ba 0x3841568b590896 0x704130432590e6 0x112c08980a7179e)))))) (q (q (q (q (q (w 0x12c0d081b5139a 0xab411480670526 0x10d41158ba88383 0x2b7a2e7c55b0872) (w 0x2d1c296873509ce 0x192e3a286eb01fe 0x18a324c43f0c91 0x824147406384d6)) (q (w 0xdfc3e4464d81f2 0x26bc21047c98b16 0x24bc1cd87e188e6 0xee01d89fc918b) (w 0x23a602e85170671 0x26ae25786a31171 0x11cc29e83110fc1 0x224c4a88bd6935f))) (q (q (w 0x1d0404d81049367 0x9a460d409b8e72 0x2b7e15b8bf895b7 0x2f8623887e51441) (w 0x2df2608c95f08e5 0x288a60dc2cd03f6 0x2b6a610c46f0832 0xb7c3c94c2584d6)) (q (w 0x16c2613c3e7136e 0x2a52614c46f1086 0x114c2be81530af6 0x98c13382cd1852) (w 0x99c3238063184a 0x21ac5fc457b984a 0x3094131857b1857 0x19a2bdc26b00c6)))) (q (q (q (w 0xd043014085810a 0x62447c84d302c2 0x1d920b0c04909ce 0x1db43b48b4d0a36) (w 0x19da301c0490ed6 0x52c046859d00ae 0xa8409c85e5108a 0x15438d86a90d3e)) (q (w 0x1a421f844d11f2 0x23143b289390706 0x12b425586030a36 0x139c40087fd0ed6) (w 0x1dbc3b987050eda 0x1243778767023e 0x128443c8b4680ab 0x145c02bc76b0eca))) (q (q (w 0x47c37780550a2a 0x1d9c3b987750ede 0xe143ec40558092 0x15a42b384ad0956) (w 0x1db448c858b0dc6 0x1dd43b7811f0dde 0x1aec3b387050ee6 0x159c0b046038f9e)) (q (w 0x2f5c25684a10956 0x1f3c34e88930fa6 0x16f420a896b11ae 0x1c6e1bf86e28cef) (w 0xff420084730e2a 0x122c2f048798cee 0x21e43dc87a309ce 0x1f3c34e8189070e))))) (q (q (q (w 0x2f4a245c96b11ae 0x1c3c3ce88798802 0x2da2245c48b0f56 0x1e3c3c3878909ce) (w 0x1f3c34e848b0f22 0x1fdc14e847c8917 0x1d1423ec4e70bc2 0x235c3e786cd0d3a)) (q (w 0x305a5a6c48712d6 0x10543f88b4d0a36 0xe1431d4b4d8b7a 0x12b4255814b1172) (w 0x246444985690ace 0x1e2437b870f0802 0x122c5a687ab0f5a 0x1f3c35d869d049e))) (q (w 0x1bba301c6030e7e 0x1dcc3b7811f00ae 0xe0c45c40578ece 0x15a42b386f50ef6) (w 0x1a7444987d30942 0x2d6c38346ef8f9e 0x5a6c6e90e1a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12214837311),(1,136901748449451),(16,70126220951342823417364654),(17,118761685926023),(20,693273021171880193123770572810),(21,134154512908402),(22,1058466323049701515),(25,515043509127709532471063355532),(29,309521584070648513798452412464),(32,63),(35,71333560143779537324466315),(36,516155),(40,8744666513181148037259),(41,1094498968963571829),(42,23021416407072971624890131005063470616451251298348),(43,337599989490928612675095648624786335547440),(45,581900130816645208529855160458),(46,1090000867967975594),(49,7896030710798773633071),(50,12685107383),(51,1094478076094898346),(55,70728802068048245284487196),(56,132504641339545),(58,102816552321087),(59,7933036814230610911367),(64,1094495120471548039),(66,1094478076094898353),(67,846775697469145248),(68,36574286205938771480272946),(69,8154375214670621786268),(72,316947410622438425180156444710),(73,435806883542358030672054009992),(75,7674777890850203615367),(77,599228871227240217818761248828),(79,76473708765672976156090523),(82,121508115734677),(89,995413729243398294),(91,9335169523209788121261),(95,128650578813027),(98,8154424767462272884882),(111,117659959230615),(112,76473708765659781681021082),(114,1892430),(115,626472622208523650349258932401),(116,626472622208523650349258932396),(119,316941063208429071974319644701),(126,626472622319213125292392939692),(127,131951059410991),(130,37783396492988639789695036),(131,102814874558598),(132,1058449279075721355),(138,119859250954395),(139,14228791503),(140,119859250946183),(141,9187469461035861795019),(142,40378910957826702094111176657683841050),(143,9150422813659485626426),(144,9150675031733708955702),(145,108207790133549827401506854),(146,126457662332999),(147,2535600816706752625042970483589167),(148,316949223900415307494430392345),(151,133056611278947),(152,465519862336850895076083253388),(153,131957099831405),(165,222104838832168),(167,623997044361407791259610415304),(175,1396179110363324438),(176,275403362341466700853890314268722080336439429663416360),(179,73146875099735434166681735),(180,16711606444),(183,126455515504774),(184,9334894775044209442970),(187,8966135536155247419546),(192,70427603630808318149271692),(198,5760432126539666074735619711574022),(199,32038452888361113923944458),(201,1080981022584717456),(211,18438258805648117498970122),(214,544759813427198308464242081834),(216,623997044361407792359121993872),(217,11611119761),(224,76473524262190247566491804),(225,846779546028318867),(227,8620303888645783627377463232553007),(228,8486430115490425069607),(230,8486484121854260568154),(232,102266795712559),(237,1139547610761887858),(248,34760602292582298973298735),(254,132503232192657),(257,9335169527061367455961),(261,17833685210871661313736710),(269,34456378341592113233592338),(270,282275719203508000156018958354),(275,842273746773524627),(282,8929061901822569136274),(285,63140926257734053179022696360545189960),(286,15385107008019447037972),(289,139100771729578),(294,1094498966950027442),(298,139104597409979),(301,56826413428426639160983694),(303,1499256),(306,16980582641),(319,1414163272303001642),(320,1414163272303001626),(321,1414163272302936090),(322,1414162721943142426),(334,14020088512500382261301),(343,3837386676579804241942),(345,12684951709),(350,1139544860908757149),(352,284754017687187866719820660758),(353,8597218685024632193230),(359,25995004526041467670028294),(365,8633913996085943459883),(366,1139547061408850103),(368,13208386729564038815782),(371,1396179110363324454),(373,85768014356507),(376,1040450275608486038),(380,1035947225669755014),(385,13825204315),(387,6774904225824438227951665614864398),(393,65591900464948588764602508),(397,27506161805062804009533446),(399,73148497854701589269700650),(402,5132063721132004315192544370024622),(403,55497418992198156086805039802011418694),(417,1630361895557636173),(420,198465338834984),(424,1906744597028558015456429025345550),(427,9335151511563211866284),(440,7969961829225159319755),(451,38689094494803559316799526),(457,14228791441),(468,968389932053233811),(490,1892464),(503,23112760262132732957335903419060965283370491895950),(507,74055672591451736891768982),(516,136903762043084),(517,968386083359498375),(522,3481903),(536,1094495120403939478),(537,9187577560622870315190),(551,139103053766856),(559,1094495120404390089),(560,12765628834750780792858),(561,12322888959833724805134),(573,3911169165217732329512),(574,4237642543515028428393852329292736487647207468),(581,1544941102201744020924735562325227528757759738796111691823),(589,76171477315283913270509718),(599,1909594969065898043),(600,118211460300960),(602,9187573055923462799573),(608,13872528070710125273191),(610,16108036313),(613,517286689427102108695301729244003095109658),(622,130305953980587),(633,37783101318056363772248104),(644,1135037413930541228),(645,76171182140342293014855834),(667,9187564034979104710865),(669,130307833077937),(693,1094493471136735379),(701,8929188002609584914479),(703,9150639005139001606187),(716,38689869402176441069002778),(717,95664424280103),(723,626471715514145429128184512692),(724,136355885326525),(734,233105055793214),(738,213856219643910),(739,1139544311555645621),(740,8966176069101918019757),(741,213308745809960),(742,93694038682141518159069203),(743,601707171519056836361146785948),(744,132505177284623),(745,2332742054721694262400277683683342),(746,2454451368833296749082463590277142),(747,9187577558973267247304),(748,2810167),(749,3547451),(750,1914089222441615402),(751,111829918476942290041921591),(752,109412398870107956040917039),(753,1094477526070567051),(754,3547409),(757,788223404419588238),(758,3514649),(759,1099011913835569335),(760,972895731106341011),(761,103365704155281),(762,309519165923775795572653817873),(763,3547421),(764,218256548134952),(765,237503102304318),(766,3187043),(767,12081045679),(768,1099011914909573335),(769,103679242352449826199475771265736127212743003546658958621461045292),(770,22669499174299319677575208),(771,972895730502123655),(772,12802463769505168965646),(773,218258695880776),(774,15237289854452420100110),(777,166584602312766),(778,232760536037143348928926007322),(779,2596428235151315378489095767769102),(780,138555110105300),(781,108202661326189092844003375),(782,3318099),(783,2454451367624075750037457671151630),(785,8486326530506415587462),(788,3547447),(789,3121467),(790,32340979549718945017839630),(793,2842939),(794,13208332681418425950255),(796,136355885244595),(797,222656742391880),(798,136903627784342),(799,94905289007684416478355482),(800,1121531013698519208),(801,100949254004974105169363023),(802,38690090862213657397018686),(803,16980091048),(804,14496276561),(805,911200040095761348067016376367),(806,846779545691775003),(808,1974335),(809,3481935),(810,3514703),(812,3187027),(813,1121530463808848081),(814,139104933027954),(815,3383639),(816,1094498966211616915),(817,3449175),(818,69521278372144197561409710),(819,3514711),(821,38690090862213657732644944),(822,8634067138824709456076),(825,3514715),(827,188591443095120989623295184220840279034981375040421935),(828,11585118278274758623261),(829,102266595106962),(830,12322906976431257542726),(831,856719797112265680298453819418),(832,8486466110754688671830),(833,3449191),(834,972895731106586831),(835,120960977551443),(836,1040450275608510665),(837,3023211),(838,61147084264056981711824878464278265896),(840,1974374),(844,37480832969660159670714408),(845,36573880323514957748928556),(849,3481969),(850,8633923006042299809964),(851,57495885677360311363497576222870290458),(853,3121523),(854,35063091988392191936053318),(855,3449203),(859,7822360836893427728552),(860,1035943925054292115),(863,1697955469970563094),(864,2596428236361126641819263000952846),(866,1914089222441812010),(868,65893393987040003142942866),(869,41875712504042078808148148795432960094),(871,38690238436163497690120252),(872,1053958323832209555),(874,4722789854223926640666),(875,129206979223647),(877,316946806048807612779791245329),(878,3383667),(879,8966135553199758000274),(880,230906032537662),(881,37783101309054662612598832),(882,316947410474810426097557692478),(883,16174710961),(887,313094008109138781329325994249247600918576),(909,63170986269848389839994928),(916,9298248970029465772060),(937,4969712802281476021418593589100570),(943,8043694750228364476572),(989,1094495120471548102),(990,14832836817),(991,3383655),(992,126451958292585),(993,1089991520709894349),(994,3449209),(995,3088753),(996,63171096986344928322453552),(997,3383599),(998,13872496542763753201752),(999,227057741840446),(1000,119311039062169),(1001,4722911482202540408894),(1002,38690090808164963303604262),(1003,36574286196931022469922886),(1004,3099395317540793450536),(1005,3481959),(1006,121510733488343),(1007,139100838273117),(1008,9150548945242827260056),(1009,1058466873409683663),(1010,119311240405195),(1011,139104060407925),(1012,91277699689437103546294314),(1013,309519165923712734181814820878),(1014,235304079048766),(1015,133605831188693),(1016,11142315338119512449038),(1017,11142671185715952746510),(1018,1094477525801844870),(1019,13577348635934796931113),(1020,118211527385238),(1021,119861331779735),(1022,38690090848700109802897456),(1023,316950433453541338962274746416),(1024,37783396483988588098945072),(1025,1099011914909302966),(1026,139104596893867),(1027,130304208887976),(1028,103914385932346),(1029,1409177),(1030,132505648357536),(1031,13688060632172052840508),(1032,132505648308384),(1033,3449143),(1034,14631485535),(1035,9335169527060226113689),(1036,139098758217868),(1037,3416379),(1038,120960776306895),(1039,9187514494833246453960),(1040,121510733422799),(1041,139102718124192),(1042,16980353224),(1043,139102986281120),(1044,14362984543),(1045,3383607),(1046,777500098112323837167787278395),(1047,9335038908926667669664),(1048,316949224343168704206558650393),(1049,972895731106570400),(1050,38689426680315922522431502),(1051,3547439),(1052,12148146336),(1053,2810191),(1054,139103053725791),(1055,103365838479520),(1056,139099966382240),(1057,1117027414004408500),(1058,3416445),(1059,136905372696736),(1060,1040450275608289415),(1061,12081004697),(1062,11585073225236054728730),(1063,12215238719),(1064,139100771729562),(1065,842269349062525062),(1066,986407080079573139),(1067,1139547611231699122),(1068,94018647244934),(1069,14765203601),(1070,3416411),(1071,2842967),(1072,5050921700294099916831578119569564),(1073,1135022013384884302),(1074,1139547611231748312),(1075,981898531844653194),(1076,132502762291357),(1077,139104395567264),(1078,12483674175),(1079,990912328639307915),(1080,13208413754460270542886),(1081,1053945129424298158),(1082,3383659),(1083,309521584070648513799190675530),(1084,316949224232528776009573974041),(1085,1950092727203282966),(1086,136351657074840),(1087,8929070911221921120426),(1088,121510733488328),(1089,1139547611231649980),(1090,13392912720395093475376),(1091,1400682712608161842),(1092,113809252556943),(1093,1693419988130340967),(1094,38690238458685343715180594),(1095,1400683263504826418),(1096,102808431255595),(1097,4722911475605470642238),(1098,12550840474),(1099,2535600814893142525684942213906476),(1100,38690238458685894813352028),(1101,12081045676),(1102,18740379571080682969284622),(1103,16624574905800796888285198),(1104,133605831123122),(1105,8633918497494601515146),(1106,1859759),(1107,1918659564040838266886),(1108,32340684347767820887670790),(1109,138555109056627),(1110,3416435),(1111,299616552599090951114170499154),(1112,136904030511321),(1113,1670869550306312214),(1114,38689574254271261716135983),(1115,13651153631026661179442),(1116,911161652310523858267926855728),(1117,11437445230550092996630),(1118,139104463233197),(1119,85222285721734),(1120,94904920018759747295854618),(1121,31133455732201210788495382),(1122,614090802930859809133275840656),(1123,139102985822269),(1124,9298280542513307295960),(1125,309521584144435491191459815471),(1126,990912328639144083),(1127,3481963),(1128,9335169527061367455956),(1129,1121528812058255520),(1130,109411771653779054783848495),(1131,3416427),(1132,136903157973152),(1133,133055739748507),(1134,1103514963975757970),(1135,1121517817142968477),(1136,139102985756733),(1137,102816149733536),(1138,11437765008664094498866),(1139,1080994218401956011),(1140,73148720008353628869181578),(1141,120411020452000),(1142,132505916866767),(1143,139104597278907),(1144,13872496541113814605912),(1145,14020088508102268911676),(1146,968389382498779286),(1147,118211393167510),(1148,13577366650333239574576),(1149,14020088512500852293692),(1150,118211594215559),(1151,128452980529038364334481425),(1152,136903157612701),(1153,936862535503896711),(1154,972895731106144403),(1155,1080963428049485968),(1156,14564384972),(1157,968389382498336903),(1158,8117540288163443466390),(1159,16711885004),(1160,1670905838619754584),(1161,121510196502728),(1162,9298280542513307254996),(1163,14832853192),(1164,13872528070710125060121),(1165,3023159),(1166,950361788171845811),(1167,14765645969),(1168,8356969316130658788217708012601392),(1169,1135043461982617789),(1170,134156727500975),(1171,9150431837357522288792),(1172,16174973137),(1173,1094477526070509718),(1174,14497194144),(1175,1117010369090683032),(1176,76473561182725833756344492),(1177,990912328639324365),(1178,102815948423322),(1179,14765654105),(1180,14765596832),(1181,15385161086953331720284),(1182,1094495120471548054),(1183,1094498968963555482),(1184,139104597270716),(1185,136905573990569),(1186,118209782145162),(1187,132503768924313),(1188,851278746333962378),(1189,1094498968359362743),(1190,12282372271),(1191,14765629585),(1192,4612231017210527285310),(1193,38689094629935189986885658),(1194,38689574245281106435366974),(1195,139102718066848),(1196,9335151511563212128465),(1197,1080982672120594589),(1198,13356005721448725102666),(1199,14564294809),(1200,32342381650910976496230442),(1201,1974350),(1202,1099011914909311159),(1203,16711581868),(1204,8966176068551893532811),(1205,228707009282110),(1206,38690238436163497690366014),(1207,15200693646216236204092),(1208,819753548673900678),(1209,316950432973840416403817455645),(1210,136905641132192),(1211,4722789853673566847002),(1212,11585037196439035723823),(1213,4722789855323169898518),(1214,38689094607401247119392793),(1215,9335151511563212128460),(1216,8486475169637500305608),(1217,118211594469465),(1218,9187577558973267239112),(1219,136903963369680),(1220,15906570445),(1221,16980476085),(1222,13208413754460270772294),(1223,12013895848),(1224,316950433269073898775002185776),(1225,13651108587333000773682),(1226,79170139185167),(1227,41377110008942423982986738212496064716),(1228,1139547611231781084),(1229,972895731106103367),(1230,129207314825421),(1231,896342341883292443312474710090),(1232,9298276039463033012434),(1233,1121528814004240556),(1234,1139544311555612853),(1235,8486470664938361307336),(1236,9335147007963584700620),(1237,2535600816101588635365416704049200),(1238,132503232192680),(1239,614091105974007485229929070744),(1240,102816283861146),(1241,41875712474297663772867697827912548414),(1242,1040450275608510671),(1243,12618090910408166268950),(1244,1396211548909133874),(1245,316950432973840415854866948125),(1246,96768634388637),(1247,1094498968963309715),(1248,968374537145409671),(1249,9003105606939157643476),(1250,195164521971718),(1251,13758603409),(1252,136903963279520),(1253,139103053684881),(1254,139104060407995),(1255,968389381894627466),(1256,1040449725516660871),(1257,11812470845),(1258,10737918001),(1259,100949106390483070995275783),(1260,2039980),(1261,1860088912363389022),(1262,492728548786953075409384194062),(1263,63145348290971402350547985950191345693),(1264,626472924439956028313915015356),(1265,118761685827607),(1266,63145794122697150587391188619190140988),(1267,132503701921952),(1268,37783101309060161110409278),(1269,76473745650166570851860680),(1270,120960976576587),(1271,83568722632727),(1272,103366643630131),(1273,3039579),(1274,118211594018951),(1275,76473708765677925569274061),(1276,12323321336185217474634),(1277,104576031423286146071412815),(1278,114852565094406983399596124),(1279,1089990971021205705),(1280,8929206035155875692742),(1281,1139544311555875029),(1282,1139544311555596466),(1283,8892321555856643178700),(1284,1040449725516931207),(1285,118207567044679),(1286,9298276039463033086162),(1287,1058466873409495179),(1288,76473192009122789901680778),(1289,139100771664026),(1290,1040450275608019079),(1291,1089975025887764626),(1292,8929066404872709161106),(1293,968390481809039495),(1294,968358042658750598),(1295,118207768879242),(1296,8929215044004330766538),(1297,132505916833952),(1298,103367400792108542938767439),(1299,70729097265498520244568235),(1300,129205167038618),(1301,132505916858528),(1302,9335174031209408135340),(1303,599233709255209296722970951818),(1304,599233709292125307270466224332),(1305,9298280542513911234761),(1306,70126220951342823417389230),(1307,309519165923766777377276010522),(1308,1139547609687875765),(1309,4908922536848503224489126426689708),(1310,1135044011537080521),(1311,38689906390261073732845630),(1312,2089320948200596116642836349575182),(1313,6604510890821396422682),(1314,8043708243427744768027),(1315,139104597278893),(1316,1085497816082972840),(1317,130306826453197),(1318,9335174031209609765079),(1319,1139544862318100653),(1320,121510599254173),(1321,1094478076094898330),(1322,119857237680263),(1323,126447528566823),(1324,599234011523580212577161568458),(1325,108202698242195238399959087),(1326,9335174029561080512725),(1327,139104597401773),(1328,1094478076094881946),(1329,13651153627726985224245),(1330,9335169527061300281544),(1331,8929206035155875651785),(1332,1855549574514278488),(1333,59485062437019035034756677438475403335),(1334,13208413748962376736809),(1335,1094477525197996179),(1336,73148055835457595490033799),(1337,1666466560019677234),(1338,9335169527061703000269),(1339,1139543212782157992),(1340,950362888019001491),(1341,108203104088588605979025455),(1342,8929066404873044705419),(1343,8966090515553747280019),(1344,1396218146784206886),(1345,139104932831449),(1346,139104932724896),(1347,1139544311153000629),(1348,1139544312226742453),(1349,626471110977417104378448765102),(1350,1950092727203184662),(1351,284754017687187866719820660761),(1352,111834936590322284357967927),(1353,136903761993935),(1354,9335151511563211866289),(1355,12685107368),(1356,98967926145169),(1357,12081045649),(1358,37783396502006285545832488),(1359,104575551798932480008347677),(1360,7707632599821088302430669345620008),(1361,74055672631994578025996458),(1362,16711655611),(1363,118210788794518),(1364,1058448728716075162),(1365,15237433987234829746190),(1366,114852675792881974466011165),(1367,37783396483989687744757812),(1368,34456378341592113233592347),(1369,14832697501),(1370,118761216082077),(1371,102816485294234),(1372,139104060350652),(1373,133605831155925),(1374,73148683047312037668110543),(1375,120960977551507),(1376,132503769088160),(1377,1094478076094881962),(1378,1139543208956854432),(1379,9298253516514476351638),(1380,1094478076094660755),(1381,139102986313901),(1382,1121529913046163637),(1383,972895727079514247),(1384,103366643761299),(1385,91278068624314179287916558),(1386,9297843628470816153687),(1387,1695790),(1388,1695856),(1389,76171477310770967793893470),(1390,75264487744115471537578184),(1391,103916131221661),(1392,85770296074299),(1393,931005871798913197878790750314),(1394,931005871798895159291025457210),(1395,124258908258418),(1396,13688060625574446301264),(1397,1103514961828012178),(1398,15201184540224685473840),(1399,7969961829221534875782),(1400,15975159617400802197518),(1401,91282754745903670759350319),(1402,8966135548799832473746),(1403,8486470663288824971398),(1404,69521315270132641979064454),(1405,1094498968963571890),(1406,1094498968963571893),(1407,73450582456316567458594962),(1408,9298276039463032750258),(1409,14496825425),(1410,579422437386256546727319519370),(1411,968391031765778567),(1412,264937908971150434294726705166),(1413,235226743528457478738983337998),(1414,1040449725651321031),(1415,599232499111764944048062873734),(1416,31131758528153741401669642),(1417,13651113095330943262802),(1418,8855274904080005603375),(1419,1139544862251368629),(1420,15975961310911032246286),(1421,11142887365099632590862),(1422,128107534688406),(1423,1896067673616695318),(1424,8670987648569556943002),(1425,599232499111764944048062873743),(1426,113643491678320666228744217),(1427,1080994218401956017),(1428,1089992620221554834),(1429,995414278797525149),(1430,1860020734655774742),(1431,1062179152878923515043709591562),(1432,1139531665762648237),(1433,1121517268058628256),(1434,136903963304096),(1435,71333560143779537458888844),(1436,63143441566239147381290725659529494588),(1437,8855491099955487432747),(1438,13651113095330943262770),(1439,9335174031210079281335),(1440,113259361722383),(1441,136903761969247),(1442,227057741840443),(1443,111225898279992691517685777),(1444,129207314784410),(1445,842272098110234792),(1446,61149153270392210717733482316461113368),(1447,16912490609),(1448,13577366650333306880080),(1449,623994322211679260863409545230),(1450,76473487157030168680571050),(1451,8707705472689861116044),(1452,9335169527061367193780),(1453,911162559004888579685101207569),(1454,134155586650226),(1455,1085470326614458528),(1456,309521584107542001946609573948),(1457,1135043461848514738),(1458,12550840490),(1459,9335151508261589835914),(1460,13577348635934797389872),(1461,9150634525731381903510),(1462,128754529720290032476517113862),(1463,1139544859902181549),(1464,102265051635847),(1465,102815948341393),(1466,923341288442667156),(1467,8634062630277010899082),(1468,842272097640382609),(1469,8929070911221920907410),(1470,12282331304),(1471,1499308),(1472,73148645725928042867335277),(1473,9298248963432396005392),(1474,1974499),(1475,9298140916629864972444),(1476,1139547611231781052),(1477,626471413208682846405227020459),(1478,103366375243921),(1479,1135028616763613340),(1480,1135026966354985116),(1481,134705611301043),(1482,8043708236831480209423),(1483,945869184734249055),(1484,117655865073689),(1485,14765260889),(1486,7969961829223346929810),(1487,1892458),(1488,868454),(1489,139104060244156),(1490,1974378),(1491,1974318),(1492,914332989407846546),(1493,9298276039463033053394),(1494,74962293209714411527602344),(1495,132505916866772),(1496,134155586912370),(1497,76171477315283915686731954),(1498,119853948723275),(1499,76171477324292764208873678),(1500,7505115550093248009750285254524978),(1501,38690238436155800974508092),(1502,990912328638873675),(1503,1925166),(1504,4908912642396202648349303235002568),(1505,13355929156955920621615),(1506,623996742129952822722942402622),(1507,9298212957725321977899),(1508,1121524415823773900),(1509,599232500034174211926862971030),(1510,25390246351217788077613065),(1511,9335147000263848943789),(1512,103371053301484930229534799),(1513,38690090848697360352739390),(1514,139100905963688),(1515,9298276032309361516649),(1516,1318928),(1517,88518270001231),(1518,9003105606939359002838),(1519,1080981022718935184),(1520,73148129640485127041220768),(1521,114852565094406981989916701),(1522,9150675058121249792105),(1523,9298249001915302977622),(1524,13355924648408021327914),(1525,1094498968359288949),(1526,5132063721131303298379849269674134),(1527,132503702003872),(1528,103366643605651),(1529,14905532195049333653533),(1530,9335169527061702738093),(1531,139104060399803),(1532,12282396844),(1533,42041866003513379386973340070493716653),(1534,9298249016208954138736),(1535,9150566931049000927325),(1536,1409144),(1537,9298276039463032807607),(1538,76473561182727483963441355),(1539,98967322075281),(1540,120410953375858),(1541,69517957539321730818572350),(1542,76171477315285565692141751),(1543,8855504605810728960144),(1544,114362900807833),(1545,316950433269073898224575283262),(1546,7342811698354348181614135569932316),(1547,9150512881256066572303),(1548,2596428235152164041324071425015822),(1549,1085470876571599008),(1550,83571004612695),(1551,117657945710681),(1552,132505916407961),(1553,132506586898503),(1555,6937153602757642903437406078885910),(1556,76473708765677923958423712),(1557,1139543209158279328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573788,get4 s2573788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbe44986ef17ad 0x1bc43c38b5b0eed 0x1a745a686ef0802 0xe0c23146ef8f9e) (w 0x1e8c60b87830eef 0x1bbc3c78b5b8dfa 0x1f62377c5bd0ca6 0x15a42b384630702)) (q (w 0x224c3e986530952 0x1dfc20080690b7a 0x1e2c38886f90f3e 0xbec37787b10f66) (w 0x180c28a8517118a 0x2df40d181f900aa 0x9a404281e30a7e 0x15ec1338063059a))) (q (q (w 0x2161c187ea80ab 0x18c1338c1b00a9 0x1dbc45a87a680ab 0x24e421f8aa08703) (w 0xb1c02a4aa185f6 0x15403287329837 0x180e0248602984b 0xca245c0490915)) (q (w 0x26ac256837f1542 0x10042b485671126 0x11f43c4870f1232 0x1f3c36686bb0d3a) (w 0x121c024896b11ae 0x93c30187430916 0x1d140de81a30a7e 0x194612826716fa)))) (q (q (q (w 0xa6460d82690af6 0x122e39f806300aa 0x1ba437b887908f9 0x1f3c366869d0de2) (w 0x180e024896b11ae 0x624141829d1561 0x2ab2374c4e7116a 0x2abc31d86f1888a)) (q (w 0x159c449814b0956 0x1c3c48c84010ad2 0x180c374878900de 0x206c3e786cd0d76) (w 0x2ac2037c04912d6 0x246445a82830472 0x1e443d68bc70e2a 0x7ac0f3874300de))) (q (q (w 0xa6429f824f03da 0x1aec13482671072 0x1244b5881b0f9e 0x15ec02a806300ca) (w 0x224c0ba821a80df 0x68c20085690142 0x54c38889190506 0x1ecc3c58b3b0702)) (q (w 0x206c245806f0f62 0x1243e7896b0d76 0xa6429f824f184a 0x19413482671072) (w 0x15ec02a80631836 0x2860808a3680df 0xdfc4d08abb08e5 0x2634298839d08ee))))) (q (q (q (q (w 0x197c3df86a307c6 0xb7c2c586bb0d86 0x47c3b587650942 0x246210dc7670ee6) (w 0x1284255870d153a 0xe062978531095a 0xce23983130065 0xdfc29883810d01)) (q (w 0x1f3c35186bb0066 0x1f22189c049095e 0x1c545eb80330802 0xc6a189c3130f22) (w 0xc9c2798679041e 0x13c425284a300da 0x206c298846306d2 0x1a8c329852f077e))) (q (q (w 0xb7c1bf839312d6 0x1e8c3c18033095e 0xc4c3c787b90e56 0x6f410d80490dde) (w 0x9a41338b7d056e 0x1540318c1b00ca 0x1bc28a8517098e 0x73c555406d8af6)) (q (w 0x162c3ea837f0d76 0x6f425082df0066 0x47c3b58765162a 0x83e3b3877302a6) (w 0x18ea10dcaa11189 0x2ab4189c14b088a 0x149c391829d064f 0x13ca14ec4a10956)))) (q (q (q (w 0x161c29583ff0ad2 0xe4c1df829d0b16 0xadc0de803306fe 0x9a4133883917f2) (w 0x1b3435d84af0d46 0x1a3214ec0490f9e 0x162c2c3837f080a 0x1e1c55084a10fc2)) (q (w 0x1b3410d829d0e12 0x12bc3e786a30d76 0x86e02482690532 0x1c545eb84011125) (w 0x124134821b0f22 0x7ac0f3820f0e86 0x9a4133883900da 0x1540318c1b00ca))) (q (q (w 0x1b603785150a2e 0x17141d1832301dd 0x30c063861d088a 0xf8c0a585cb0fb2) (w 0x129c2b4856707ce 0x224c3e986630952 0x100416f86e10e4e 0x1dfc02481a3056e)) (q (w 0x1dbc0a987110f3e 0x1b43d887b30f16 0x19403785150a2e 0x306c41c826704d2) (w 0x1542bd853f00c6 0x2aec3f7846e80cb 0x6fc4d789290902 0x99c2bd850d16fa)))))) (q (q (q (q (q (w 0xb1c134806500c6 0x1004387405580aa 0x143c02a406d8f12 0x21c033405580ca) (w 0x1aea032c263055a 0x1dcc382891913b6 0x2a542ae81c50ece 0x15ec1338065059a)) (q (w 0x1be031805504d2 0x208c1fe87d30e85 0x2a542ae81c50a42 0x1240318055059a) (w 0x2d043f8408780de 0x30e02485bd082a 0x30c3d5806d0fa5 0x21c28d815303f2))) (q (q (w 0x99c131806f0092 0x2a542ae81e304d2 0x2f5402a8063059a 0x1be02a826304ce) (w 0x15a043cb4d0e21 0x15e0f1815303f2 0x1e0c3bd8b250e0d 0x305c3bb40c38efe)) (q (w 0x31e3d887a30dfa 0x30c0638919010d 0x1e2c2608786810f 0x1aec32980870f1e) (w 0x15743e785bd0d3a 0x78c0e2820714be 0x112c23840878092 0x15c54c80868187)))) (q (q (q (w 0x18c13182cd04d2 0x1bc28a85171516 0x99c0e280550af6 0x154131826717aa) (w 0x18c02a82631856 0x15e28e872e80ab 0x18e5b487c70f99 0x22ba037c0490e65)) (q (w 0x26cc5f2408788f2 0x100438640c79126 0x157c3a040ef8f0e 0x2ce2107c74503cf) (w 0x1e4210dc7a5053e 0x1545d3429d95aa 0x100414f87008647 0xa7c3b3411f823e))) (q (q (w 0xb3208fc11f0e3e 0xe064a6883915be 0x2f121ffc0550e5d 0x229460140c7818e) (w 0x17fc397448b8e5e 0x27a432488f289e3 0xa741fe811f09e7 0x1b65e984a100da)) (q (w 0x1b3439d873f0e86 0x9a40a0806f0f9e 0x154245872f0a32 0x154397851d15b6) (w 0x1a8c14c89e4823f 0x1af436182cd108a 0x139c400858b03c6 0x147c3c1429d8942))))) (q (q (q (q (w 0x180e4de81528af7 0x54c55681a30625 0x159c3b58723153a 0x2f4c25684ab0ad2) (w 0x98c133858b0b12 0x122c3e786cd0d76 0xc4e0208adb00aa 0x24e441683c90841)) (q (w 0x10fc5ff855d08de 0x139c14f8aad0b3e 0x18763b987ab0e56 0x1874189806d01dd) (w 0x1f3c366811f0a32 0x1cbc020896b1036 0xc4e56d80550916 0xc4c3dc806d0f49))) (q (q (w 0x1cbc3e786cd0a32 0x10456d80550916 0x47c02a872f0702 0x1a6c27686f080db) (w 0x162c2b485670346 0x98c133891902a6 0x1f3c36686bb0e4e 0x1dbc3cf87b30082)) (q (w 0x122c39785190f4e 0x1c442008adb00aa 0x1b6036878b0f62 0x1b2189c2b7107d) (w 0x47c02a872f0702 0x154397851d04d2 0x47e2868c0c80db 0x192a036c32300d9)))) (q (q (q (w 0x1f142c343238d3a 0x157c29683818d42 0x1d343a484a109ce 0x1d2c3a787510e8e) (w 0x11344ff82d68917 0x24b4239846f08aa 0x19260a380fe8c3b 0x1f042968b810b0d)) (q (w 0x197e3e786bb0d3a 0x2d1c1c28a6b1319 0x11e420284030a62 0x1e9438a8bd70dfe) (w 0x1a7432f87b70f5a 0xe1637086830f9e 0x1d0c3e784a10645 0x104191c73f0e76))) (q (q (w 0x192a340c1470cbf 0x1cfc3a1873b0942 0xb1c5c6865e8c97 0x1a04471465f8596) (w 0x2d1a32fc2670cbe 0x197c39743818702 0x12044398b008cbf 0x12841c046818452)) (q (w 0x1cfc091873a8703 0x974567807a8247 0x147c49a8291008a 0x96c0a381910552) (w 0xff403685ff059a 0x54c0c882a9018e 0x197c020826304ce 0x1a3616c89e280f7))))))) (q (q (q (q (q (q (w 0x1204601807b0e85 0x1c8a03dc65f0a32 0xb3a10dc76b0436 0xe1439f465f8ac2) (w 0x21b4063815303f2 0x1ec03683d90bfe 0x78c133826904c6 0xe144a686ca870b)) (q (w 0xd0431d438580f6 0x10140c4814b09a6 0x1ea43b887f70a56 0x157c2b48b810e26) (w 0x55c3ec46e9878a 0x1014268849109d2 0x1c545e3856308f2 0xf1437487b70f5a))) (q (q (w 0x18721e2c4a10b0e 0x225c5e1461d8282 0x161c23c84030422 0x1e9c3888bb90ede) (w 0xf143d787b317fa 0x54c0d1861d0436 0x235c456868307fa 0x31c34e86bb0d9a)) (q (w 0x21b43e7896b0dc2 0x98c03d806d0e5e 0x18121e2c26704d2 0x133c2688b6902e6) (w 0x1efc43a86a30922 0x22435d86c3046e 0x11e45b081a315ca 0x54c2af84a109ce)))) (q (q (q (w 0x1dc43b7876d0ed6 0x1ca2044c0490eea 0x11cc0a084f3053e 0x1ea43b8852b06fe) (w 0x1b3434e855f1702 0x1aec2c380c707fa 0x22ac3db46058f9e 0x1aec25085870c0a)) (q (w 0xf140e280890f9e 0x181603d826304ce 0x1f3c366861d0435 0x11144b6421b87fa) (w 0x187434d872709da 0x1dbc2c384030422 0x2ff43d387111772 0x86c30287af0f66))) (q (q (w 0x22b41fe81530346 0x1f3c4b580c70d76 0x1b41e281c50112 0x99c134826300f6) (w 0xf1c2b287d88113 0xa7c556859f0686 0xadc0a082cc818f 0x129425180c70e56)) (q (w 0x1b340d1847909ce 0x86e25788cf168a 0x27a424783630af5 0x1f6c46784cf0436) (w 0x12425784e708f2 0x1dcc3d586cb02a6 0x1ed43dc87b10f46 0x98c13383850112))))) (q (q (q (q (w 0x14c3c9408980f6 0xa7c55684410b3e 0x14c41fe8b0280a7 0x1f3c34e84a117a6) (w 0x100c0a481608437 0x1c3433b847d080a 0x86c3d2876b0f3a 0x20dc34e86cd11ae)) (q (w 0x21b42fd87cf12d6 0x1ec12785ff0e5e 0x9a413180890a7e 0x16720a4c2cb03c6) (w 0x1cca0b0c5670886 0x504570421b80f6 0x11cc1fe804909e6 0x27a436683fd06fe))) (q (q (w 0x86c02487cf17a6 0xd0e3a2873d0942 0x14c39181410c05 0x12427387cf0d9a) (w 0xd0c3d2876b0f3a 0x22403d848100da 0x1cfc0a4826704c6 0x1f042c340538e86)) (q (w 0x1243e786bb03ce 0x14aa044c73f0436 0x12842c385311196 0x79e21f81048293) (w 0x192a044c0890e89 0x12bc351821b828e 0xdfc0a443438e66 0x101434e86bb08e6)))) (q (q (q (w 0x1c145e987cf07fa 0xe9c16b43858ed6 0xdfc0a482fb1302 0x2f4c1fe8473125a) (w 0xc9a0a4c7cf0d76 0x12ac2b38569153a 0x1b3444987d3095a 0x7ac45c43278f9e)) (q (w 0x16845568569153a 0x11cc237837f087e 0xc9c1fe84050806 0x54c386829f0346) (w 0x1a8c36681490e46 0x11ca0a4c4af0f9e 0xc9e2068b9108be 0xebc4ce89091301))) (q (q (w 0xd0c0a48384878b 0x145c133826904c6 0x1464397806d10da 0x1cfc03d80530112) (w 0x6cc19140898e8a 0x98c133886d02a6 0x14c28c872f0112 0x1cd2029c74300f6)) (q (w 0x1cf407f86eb0bea 0x146c020814700f7 0x1d1439780530a2a 0x226029851d0e7e) (w 0x21203dc07b0e89 0x178c005408583da 0x21cc06c80d702a6 0x145428e8ac704ce)))))) (q (q (q (q (q (w 0x6ce1d784348293 0x1bac39a838316a5 0xc8e5a0873d01fe 0x1c5c39c84410141) (w 0xfea050c7330e7a 0x2edc12e85530932 0x26c3a243439766 0x10403d873e8137)) (q (w 0x145428d807b8e5e 0x98c0448b7900a6 0xa7c367408984ce 0x1d0438b84e71156) (w 0x1cfc3a287330e7a 0x26a044c08910da 0x1d143998717053e 0x14c28a8088870b))) (q (q (w 0x1d14050873e8113 0x14541d783428887 0x524397851b0886 0x14c03680890a2a) (w 0x1ea044c0530a3a 0x98c1338c070a2a 0x1ee04480530a36 0xb5a044c3230e7d)) (q (w 0x147403d43238d12 0x43c04d405380a6 0x654588828f046e 0xb640058091006a) (w 0xfd41f9802301ae 0x1f4c0a983fd0346 0xe7413182670592 0x151c2a282090146)))) (q (q (q (w 0x1cf43a088ab025e 0x1cbc4b588ad0e76 0x14c03686510a1a 0x1ee0298bef0282) (w 0x26e07c839d1779 0x62431f8a3f09aa 0x235c2fd85db08f2 0xa7c0f3804912d6)) (q (w 0x1cec38b873d070a 0x1d04397855f0e66 0x14343a281410ca2 0x28aa051c07b00a6) (w 0x1d043a2829f03ce 0x14c32887330e2e 0x1ee03680a300f6 0x1ec029886916fd))) (q (q (w 0x14c28787430146 0x28e2208be280f7 0x1b520d1c86916f9 0x1ce414f818905d6) (w 0x1ccc38b87450e7a 0xebc50685ce83cf 0x1b4286848103ce 0x1ec029811f0e5e)) (q (w 0x1b203dc14100db 0x14c03d82670346 0x14c28980530a1e 0x97404f8bec80a7) (w 0x53428188070486 0x21cc07080e916b2 0xffc16e806d855a 0x2f3c0d0407b80a6))))) (q (q (q (q (w 0x12c28b8481023f 0x8a40338a8b0526 0x1ee02982ad00f6 0xab41338bf516f9) (w 0xa4c025811e8347 0x143411480670902 0x14c156807b0346 0x44c2258bfa80f7)) (q (w 0x96c022851f0282 0x54c07088070386 0xb2c131826716b2 0x38603d8053055a) (w 0x384166826301cd 0x14c03d8519055a 0x28140c88bf881c3 0x146411480670902))) (q (q (w 0xab403d851301c2 0x15f454a407b80a6 0x98c1638c2908a6 0xb3a070c0530596) (w 0x44201840509d2 0x2f4c3f98bc3131a 0x1c0c097812301fe 0x1cfc3a187330e7a)) (q (w 0x235c2fd88370e5e 0x47e370868312d6 0x114c1f9837508d9 0x68e421857d079a) (w 0x16c42338a671049 0x70e29081a31282 0xf641b0811f0e75 0x20dc0a3873d15e6)))) (q (q (q (w 0x154134886d0bf6 0x2fe208fc07b0e5e 0x47c16682630572 0x14c16e805301c2) (w 0x47e22585ce81c3 0x16c412e88f71049 0x191439d41e78aaa 0x47a12dc73f0e86)) (q (w 0x157412d411f875e 0x140c02c835e84b7 0x45c412800b06f2 0x23dc48583fb11ea) (w 0x974115855102a6 0x21b412d81e680b3 0x1cbc02a84810a42 0x96e02980e100f6))) (q (q (w 0x1cec37583810e69 0x54a147c73f0e86 0x3fc14742c794be 0x51c163855d051f) (w 0x96c28b826304ce 0x96e16480530e5e 0x45c206882508e1 0x12042908a031046)) (q (w 0x96c070872f00aa 0x2a6414740e180a6 0xb34163855d0e5e 0x99c070851704c6) (w 0x99c323805304b6 0x1ec03740e180a6 0x1cfc605874280df 0x1bc1348743183e)))))))) (q (q (q (q (q (q (q (w 0x96e272806280df 0x1d0a163cc1f0e85 0x21045bf42dd983a 0x1ccc0248bd28687) (w 0xd7e3a1807b0e76 0x1cca1bcc2eb0e71 0x19fc4c6438180f6 0x4bc39a82eb0642)) (q (w 0x23421c2c73d0e72 0xdfc0c9852b09ca 0x147c1c2844b08da 0x16f433986830d46) (w 0xe0402487ed0dc2 0xff40a381410942 0x384037851906be 0x64e39d874300a6))) (q (q (w 0xbac19083830d4d 0x1cf437587390e6a 0x1243f686550ce6 0x146428f83fd0e66) (w 0x51c1af8193023e 0x1464240807b0282 0xd0c02980e100de 0x1be39f805301c2)) (q (w 0x38613382631589 0x84414d80b50479 0x13541a286990ac6 0x7940f481891786) (w 0x1cf438186eb025e 0x2d0458d87170e82 0x1cbc29185950a22 0x14340a381450282)))) (q (q (q (w 0x1ccc39d874311ae 0x19442fd896b106e 0x4043ef84608327 0x1c5c39c82c911aa) (w 0x235c39e87350e66 0x5043f6896b0ce6 0x64c08f85110ca2 0x15428684810282)) (q (w 0x1ec397806f00a6 0x144c037805301c2 0x99c032405580de 0x98c15682cd01ce) (w 0x70403683fe80cb 0x50402980550a2a 0x21b43098af280df 0x146c03dc73d0e5e))) (q (q (w 0x1bc0a380550a2a 0x126402689ce80df 0x112c08f8439086a 0xaec61440e1875e) (w 0xae42f940e788b6 0x146c0a9807b023f 0x1bc032826304ce 0x19602980550a2a)) (q (w 0x1ce41c1832106a1 0x1cfc39a86eb01fe 0x14ec2d9406f9682 0x116c15d8471059a) (w 0x15428e806480f7 0x69a02ac0550a1e 0x134401e823702e6 0x21dc2cf85470922))))) (q (q (q (q (w 0x122c3a484e708f2 0x1b7443a87bf0942 0x1f3435e88450d76 0x1d3c3a6855f0e8e) (w 0x35c42a403d8e96 0x12040bb8b0080cb 0x24aa0b9c22912d2 0xccc290417782de)) (q (w 0x2c842854193866a 0x43c0c9819d00ba 0x2c411a41938906 0x5bc11341a784c2) (w 0xa54158817082df 0x7940ca817083cb 0x764246836e82e3 0x7a63fc82f683cb))) (q (q (w 0x1e02113c30505ed 0x1b944b1423d85be 0xbde1d089928537 0x26dc1f3823d0f41) (w 0x1cd44aa873c847b 0x8ac35c855a8687 0xd7e35c8b0e86a3 0x188a0b9c1730015)) (q (w 0x144c58743818a26 0xffe0568660870b 0x100e39e84610e69 0x20a2108c2111621) (w 0x26245d144058a36 0x11f65d782d7029e 0x11b208dc11b0875 0x2212245c43b06e6)))) (q (q (q (w 0x13b62db85e109ce 0x45a181c3030e71 0x13ce47584711576 0x1d12276c4ed0e89) (w 0x1cec39f87431002 0x157412d450b81fe 0x20f416485b10b66 0x1c0c07f84010a16)) (q (w 0x9ac3a18145028e 0x1cbc39d85110e7e 0x20a428b851b0e7a 0x2684216809684b7) (w 0x23ac279844b1102 0x2dc449f811704b6 0x145c28d848104d6 0x50427940979052))) (q (q (w 0x25c39b425b889a 0x145c28d848104b6 0xf241dd40979052 0x20a441e848b0872) (w 0x1d1414f81268777 0x1c5b887170776 0x1ccc41485170e7a 0x3fc27641278e82)) (q (w 0x504131891f01ce 0x128423c8127089a 0x1ccc39f873b0e82 0x145c39e826b0e86) (w 0x20a439785111052 0x25e414851b012e 0x1cec1fe84670539 0x1d1416b83170e7e)))))) (q (q (q (q (q (w 0x24fc21d844b0892 0xdec240825b16e2 0x146c25f873d06ee 0x1d0c2db82670a2e) (w 0x144400f801704d6 0x25c00e801b046a 0x20a428f8829000e 0x760a0807a802f)) (q (w 0x1ee226814108e1 0x25e1ed83dd0d59 0x139c0e386c30b0a 0x4bc19287451156) (w 0x1cbc39e85b70e82 0x20a428d873b0942 0x702093c73f0e86 0x147c135868104b6))) (q (q (w 0x5c414851b0902 0x71c36185868383 0x1e2c27384a108f2 0x1d145f387870f1a) (w 0x1cbc0e08325024e 0x1d0c2db851f0a36 0x5c288873d04d6 0x22ac04b40179052)) (q (w 0x20a428b8016824f 0x20bc0958b70802f 0x16045bb8a4b0b66 0x101c20689091102) (w 0x2bf4300890b1296 0x9ac00283af0102 0xdf20e0c01701b2 0xb5c12dc3291646)))) (q (q (q (w 0xbcc583851f022e 0x5c06c800711ee 0xbbc1c9839a864b 0x19b41fc846d074a) (w 0x270429043779212 0x10ec5b8812b013e 0x292c1aa834f08e2 0xc941bb82d511a2)) (q (w 0x5c06c826b0896 0x96a192c4810382 0x70400389090712 0x36417983f90902) (w 0x286a12dc51f002e 0x242401183f9074a 0x1cbc4a7808886ef 0x96c1bb844902ce))) (q (q (w 0x5c06c8007064a 0x1b20b3c4810382 0xa2404f425b8a3e 0x10ec12d85211382) (w 0xb544688a4b069e 0x364135844b06ee 0x59c24081c1002e 0x1d1407f87fe84b7)) (q (w 0x16dc39f873d0e5e 0x1edc264854a864b 0x16dc40087fd03aa 0x1b1c41b84a10b76) (w 0xdee47886bb0dba 0x7b437d8b831679 0x23c435d86dd06f6 0x1ea445b87ac86f7))))) (q (q (q (q (w 0x23c435d86dd06f6 0x2ff44888bb886f7 0xf43a843bb8b6e 0x22343d2403d8b6e) (w 0x16dc1dd837b0f42 0x984104803d0e86 0x1dc1be890300c2 0x9ac48483890652)) (q (w 0x59c13d84810382 0xff4485839d04b6 0x5c06c82f307f2 0x22ac59e437b8a3e) (w 0x1aec36e87410e7a 0x270410483bb11e2 0x9ac3a183fd0a42 0xa342f543bb8e76))) (q (q (w 0x1484496890d0876 0xfe4012801f04c2 0xddc16a84490776 0x3640b3825b06f6) (w 0x7e24081c1002e 0xd3c012c2cb0a79 0xe440a08b710876 0xddc22482d51446)) (q (w 0x9ac0b28b6b003e 0x36424081c1046a 0x2eb20b3c017000e 0xb4416582671492) (w 0xe44135816710e6 0xddc16a84491446 0x144c00f801701b2 0x143c262401f803e)))) (q (q (q (w 0xbd41d78485093a 0x7c0b58a091092 0x26741bb401f802e 0xadc5ba4167875e) (w 0x5041318153017a 0x59455381c185aa 0x26745b882351796 0x59c00383771692)) (q (w 0x8d600b80d9003e 0x54c12dc4fb00b9 0x9841318267051a 0x96e0cb825a86f7) (w 0x2d241bd816516f9 0x3640b3832d04b6 0x8d41bb801f002e 0x7c28c801701b2))) (q (q (w 0x205400bc01f0a2a 0xfe41d38a1a803f 0x79a0b3c9090046 0x219c03b41e78572) (w 0x54c0f38325028e 0x984110863904ce 0x9ac3a18481000a 0xe2448580170e76)) (q (w 0x59c17983f907fa 0x16ca03bc01f01b2 0x244c22189a517aa 0x59448181c1069e) (w 0x5c240800700ee 0xbcc55383891216 0x3640b382d10e5e 0x295203bc51f003e))))))) (q (q (q (q (q (q (w 0x284441284710282 0x1dc1148c031382 0x23dc240826b000a 0x45c003890b077a) (w 0x36400b8303160e 0x1c538401f803e 0x59628b830280ef 0xc0a00fc01f002e)) (q (w 0x7c00b81678a22 0x70628d8302803f 0x13ca00bc01f002e 0x23ac20e888101e6) (w 0xd4400b80dd028a 0x11b200fc4810a3e 0x11408b837d05f2 0xccc437843b0756))) (q (q (w 0x2ab4315827e81e7 0x1c5c2738189053e 0x11343a2873f0e66 0x2c079843f0896) (w 0x5dc1a886230412 0x147c00b85b70e5e 0x20a400f84810e7a 0x156a00fc8290a2e)) (q (w 0x21ba0f3c3af04ba 0x79c47a800b0892 0x79e1d789bf002e 0x156c0f3825d15ed) (w 0x18620f3c3af002e 0x111c2ab823584d6 0x2c19a84350896 0x267448480170ad6)))) (q (q (q (w 0x7c1d781e70902 0x267448483f504ba 0x7c1d781e70902 0xb2c1338b36803f) (w 0x11a021c043009e 0x10c1be82cb04ce 0x208c23685a90b4a 0x2c1818857134a)) (q (w 0x5c00f881501ae 0x1fec1f88117046a 0xc0c2aa855b1142 0x974240801f102a) (w 0x10e00f83030a2e 0x1202023c0a10e89 0x504050423582ca 0x11c39740a18e5e))) (q (q (w 0x9762b7898484b7 0x11dc16c87d70e85 0xfec1fe840f0aba 0xecc2b585570ab6) (w 0xbac31642618456 0x1ce439e873301fe 0x16c414c88190e5e 0x2f419282f9904a)) (q (w 0x5dc31182210aa2 0x147c030803f00e6 0x10441f5874306fa 0xb5c19583fd081e) (w 0x98400588f7074e 0x2054021873b0e7e 0x11b201fc017003e 0x5dc12d4261904a))))) (q (q (q (q (w 0x1cfc55a80170a3e 0x10c47b803f04c2 0x16201fc01f102a 0x101c110858104ce) (w 0x156c2a983f5081e 0x20540218517007e 0xe9c47a403f803e 0xfa02cc389022e)) (q (w 0x20540218059046a 0xecc2ad403f803e 0xfc18140438456 0x21dc39f401f803e) (w 0x1e3201fc73b0e82 0xfc3a2417790ee 0x10f421c83190896 0x3743a180a70156))) (q (q (w 0x1f0c1fe895f121e 0x142a06ec8151052 0x33c38181471732 0x29c05584390896) (w 0x37440a88eb0016 0x1cbc00b801f0e7a 0x9ac3a188290a3e 0xfc2508126819f)) (q (w 0x1d0c39b8741025e 0x112c18c874504d6 0x1ae40568439087a 0x205400f80170c46) (w 0x37639e873f0e76 0x1aec1f086dd1625 0x22ac04b87cd0fae 0x1d0c2508741025e)))) (q (q (q (w 0x20a428f80dc812f 0x145c00b800b019e 0x23744bf40cf9052 0x20a43e1883d10de) (w 0x1cf206ec009102a 0x147c5874097812e 0x1cdc1358096824f 0x7c39f873b01ba)) (q (w 0x33e4148517019e 0x23d206ec0170015 0xec455f8af70652 0x5c22580dd01ae) (w 0x140c5fc4221819e 0x68c35c85ad11ea 0x209400f851f04c6 0x33c18180d711ee))) (q (q (w 0x23dc1d488f48457 0xe244c3822a846b 0x35c47b8825046a 0x5c11083030016) (w 0xfb440e4221819e 0x260a115c435074a 0x2c4c2c282d9073a 0x1efc36e87c5131a)) (q (w 0x11e42db86cd0da6 0xdc421a425b8942 0xcb619482348657 0x2bdc19687dd157d) (w 0x37406b83b100ca 0x28206ec0cf002e 0x11c428f801702de 0xc0c06b82350712)))))) (q (q (q (q (q (w 0xcb639f80cf0e8a 0x147c397816f008d 0x8d419684590e7e 0x33c06b80170606) (w 0x37400b800b0442 0x11c06e8164808f 0x10ec0878126808f 0x5c19980dd8456)) (q (w 0x80a0b7c44b0012 0x112c1f689091496 0x5440df8bfa8443 0x19b41d288d10a0e) (w 0xb544fb422b8896 0x112c110846d0456 0x33c023816f04d6 0x58c5be4235803e))) (q (q (w 0x43c00b835f034e 0x234419785030876 0x2bdc1d2844b0456 0x11c0b78017046a) (w 0xfe20b1c0cf003e 0x58c5a1898703d2 0x5c225816f046a 0x58e02380cf003e)) (q (w 0x33c00f801701b9 0x37602383330012 0x5be25f8031062d 0xdf403981a784ce) (w 0x45c16b890905d2 0x33c06a8047002e 0x7a612d89fc80e7 0x11c199826b00e5)))) (q (q (q (w 0x1ce06e84470892 0x111c03988f705ad 0x1ce06780dd0892 0x242406ec32f0869) (w 0x4bc4ae423587da 0x139c295869d10ea 0xe74589425b8b6e 0x1a7421a86dd065b)) (q (w 0x157c12d852b0632 0x1cf427385b70942 0xe944c0425b8e82 0x1d0c51e814f06e3) (w 0x1cec236837f04b6 0x8d41bbc7450e7e 0x7c0b18047019e 0x157c043437b80e6))) (q (q (w 0x21e1fe840f0e86 0xdec57b839d06ee 0x1d1439f80cf002e 0x1cf400f874102c6) (w 0x7a2039c0730e76 0x1aac58941e98abe 0x97a1bdc5b70b3a 0x1d04039843f03d2)) (q (w 0x58c3a2873d003e 0x1ce067873b0e7e 0x12c02e84f916fd 0xcd400f844b0876) (w 0x19aa0b1c04700e6 0x28f43a184a10abe 0x11b44c4837f05ae 0x1464272835f046a))))) (q (q (q (q (w 0x10ec1d2804b00ba 0x5c2db8a0f086a 0x1d0439f873b066a 0x1cc0b18745003e) (w 0x226212fc0cf008e 0xea6250835f8b6e 0x10f40a383f1034d 0xea4272805d0096)) (q (w 0x10fc39f873b08e6 0x111c22482d71212 0x240c98b0f01aa 0x5c19a825f0a32) (w 0x7c3a087430abe 0x11c03981630e8a 0xe4c1474193819e 0x16dc3a1855f0326))) (q (q (w 0x1cbc22387450e82 0x58c12f85190a2e 0x2642039c073003e 0x9ac03941638b6e) (w 0x98c42182f880e7 0xfbc03080bb1426 0x98c08a8127033e 0x11c448f814100da)) (q (w 0x80c08b850306ba 0x1044203840d1212 0x11c004801f002e 0x1cc06783030a3e) (w 0x68c15c8930808f 0x147c00f82630386 0x11c411846d0712 0x11e03980cf0606)))) (q (q (q (w 0x11a036c40d14cd 0x1cc181806d104a 0xc92023c01f019e 0x1cec1fe851f123e) (w 0x1cc02387430606 0x157c19683f28177 0x1b74181874106ea 0x11b41bf852b0d3a)) (q (w 0x2ec27384a10b6e 0x1cec3a1801f019e 0x1cf439f80470e8a 0x10fc0f440bb80e6) (w 0x1d0c02380bb0e8a 0x1d0439f873b019e 0x982023c73d003e 0x261a05dca5d022e))) (q (q (w 0x53c1e983cd0d0a 0x11c20789850176 0x1cc067830300da 0x1cc1818517003e) (w 0x11e0c48732803f 0x16dc267868b0a55 0x139c5748b1280e7 0x210c4a040cf8b6e)) (q (w 0x112c1018151037e 0x49c55e8506824f 0x64e3e1844b0406 0x7a0cfca3d0735) (w 0x69e41481a38a22 0x10ea0e1c0d715f1 0x2c3c12fc32f021e 0x2c23682351212))))))))) (q (q (q (q (q (q (q (q (w 0x79c28980170386 0x68c181801f170a 0x3ec1084235834e 0x6344bc8bc30356) (w 0x17dc2ed88750fe6 0x55c36c86cd106e 0xa7c2e985a102ba 0x1cd438b87330dd6)) (q (w 0x35438181471682 0x2c01a85b7070a 0x144c39780170386 0x143439e873b08f2) (w 0x79c3a087450abe 0x69c181801f170a 0x203c59e40d58346 0xa5c14a82090532))) (q (q (w 0x87c5fc40fb8b6e 0x1b3447d82990526 0x10f41ce8b130dba 0x43c07d804f032a) (w 0x28cc3a1855f01aa 0x1d1448482d708e6 0x112c2248447089a 0x79c3a08235087e)) (q (w 0x7c2868b850e7a 0xc0c0e1800b0e76 0x13e00b81a3034e 0xc0c494890906e1) (w 0xe441ca81a70346 0x146c00fc01f009e 0x126a06ac829009f 0x35c08680ad01c2)))) (q (q (q (w 0x10e421a804d0016 0x35400f8017075e 0x11b40938b7e81af 0x35e238814101ae) (w 0x97c00583b11199 0x51c06b808881c3 0x7c28e872f0a2a 0x11b448480e108e2)) (q (w 0x35e00b80d5009e 0x51c04482c90525 0x1b3436e88b70412 0x1d041ce88db13fa) (w 0xb5c17687bb07e6 0x1cfc06a801f08ce 0x111c224843f0e7a 0x3ee027844b0e8a))) (q (q (w 0x1cba06ec0dd0cd9 0x147428a847301f6 0x3542248909003e 0x232206bc74301ae) (w 0xb5c17684b70f76 0x261c2258449088e 0x35400f80d7081e 0x7a06ac04f0606)) (q (w 0x35606a80d78a1e 0x3ee33683350869 0x554176830d0939 0x20dc12f81d70736) (w 0x14bc3f586a90e66 0xe4c3758b4103da 0x121406e84e7074a 0x2c28a872f0e7a))))) (q (q (q (q (w 0x16dc23580650a3a 0x3541bf801f0b76 0x1cfc00b83031052 0x222086c74501ae) (w 0x101c484839301c2 0x147423785150e5e 0x20a406b80d5003e 0x43608680170606)) (q (w 0x14bc272826b11a1 0x1bac0f6837f0b6e 0x2c06e83a50726 0x35428a846b00ca) (w 0x1cbc06b873f002e 0x20a4181810d0a3a 0x9b40b84157803e 0x1ccc12f810f0456))) (q (q (w 0x55c35488370fe2 0xe4c3758b4103da 0x19400580dd074a 0x1cfc00b80d508d6) (w 0x1cbc28a873d01ae 0x20a4181810d0a3a 0xd541014157803e 0x11bc0aec40f1212)) (q (w 0x20a406a810d02ae 0x2c4848064821b 0x10e421a804d0696 0x20a406a810d075e) (w 0x2e7a00bc0170606 0x1d0c39781ed0076 0x117c51e851d0e82 0x1d141c982d70dd6)))) (q (q (q (w 0x10fc2258449088e 0x20a4181873f002e 0x35c06a837f003e 0x7e1d28116802f) (w 0x1cc400bc04f002d 0x240538b048077 0x13c1a58436809f 0x5c1fa8b9d014e)) (q (w 0x31c38b404f9052 0x14ac0ba81ef0946 0x1a8c46786cd11f2 0xe742a586b10dba) (w 0x51c0a286eb009e 0xec10b85b70282 0x11e4273837f0e66 0x1cec39f846b0e7a))) (q (q (w 0x127c0aa849c809f 0x14b40eb82f500cb 0x2d0404481ed01c2 0x147439781470dd6) (w 0x1b1c36188370d46 0x1d142af84e70b12 0x24241fe85bb0b6e 0x1cfc39e87431052)) (q (w 0x10540a38af2818f 0x9ec0c488c10c62 0x27c12140d58076 0x97c0d0809f855a) (w 0x147439780d50e66 0xd3c525843b01f2 0x143c063812711a2 0x11c43a0873d090a)))))) (q (q (q (q (q (w 0x261c2368909080e 0x1cba063c5151052 0x3426a85131152 0x1ccc21a80e10632) (w 0x83410b8219073a 0x1b745368b3d1626 0x162435d87bf10ea 0x16dc53a87450abe)) (q (w 0x1d0c236890907fa 0x11e401d8829130e 0x35639d87410e7a 0xbf41b183c3059d) (w 0x96c0f4808710ee 0x54484833f07b2 0x1aec3df8491131a 0x128441483fd11e2))) (q (q (w 0x35e3a0873d08f2 0x2c4c1b282fd0cbd 0x13941ce84cf0a56 0x1d1411088d1172e) (w 0x124416c801501ae 0x21d436e86a3131a 0x23c435d86c30f7e 0x11e406a873f0942)) (q (w 0xf643a085b70e7a 0x242419f840707fa 0x20a44c3874308da 0x1cba00ac0c70e76) (w 0x1b0c35185190436 0x2994286873f11e2 0x1034063873b002a 0x11b423883fd080e)))) (q (q (q (w 0x20a44c387430b6e 0x31e0cd872e802b 0x80c1ce888d0e89 0x1d0c3f28355086a) (w 0xff420784071212 0x3563a088290b6e 0x15a06bc9330cd9 0x24a42ca804f0112)) (q (w 0x20a406b83a50726 0x2624115404f84f6 0x29cc4a0408991a2 0x2c2c3078299115a) (w 0x6245a081ed0fe2 0x43601d82170dd6 0x10ec14c80f91099 0x55e168834b08fa))) (q (q (w 0xb5c3fc80c102bd 0x1ad431485db02ae 0x147439d84790a96 0x1d14044810d0e5e) (w 0x85c06a846f009e 0xe7439e803b0e82 0xe94494873f0726 0x13e00a882901ae)) (q (w 0x162439788ff0d85 0x1d0c39d855f0a3a 0x16dc1fe840f010e 0x21e39f839d1052) (w 0x7542a488910b3d 0x1a7c41b86dd108a 0x7b447c86a90d3a 0x157c28e872f1682))))) (q (q (q (q (w 0xdfc2dd85b70e86 0x1cfc27383930dd6 0x2db438b410d9252 0x2d040f6808f011a) (w 0x179410682190e5e 0x1aa43508b1f0a3a 0x14ac08580c10e06 0x10ec0068a1501a6)) (q (w 0x6c41a580e1093e 0xddc09b810d033e 0x1654273808708de 0xdfc01d87410b6e) (w 0x24a439f839d0e7a 0x35c1d283930dd6 0x13c39980151052 0x5744c489cc801b))) (q (q (w 0x90a043c829002a 0x8cc04389cd11ce 0x1d140ae80891472 0x5c0278733001a) (w 0x35c1d289290762 0x2b4a006c0151052 0x1b1c39788371682 0x1ccc2c481830336)) (q (w 0x157c39f86eb00ba 0x24a41c98355042e 0x242406a87e50e86 0x16dc1fe840f080e) (w 0xec3a088290b76 0x22fa027c00d002a 0xfd4043c43901f6 0xe4449483a50046)))) (q (q (q (w 0x267404340899052 0x21e414802307ea 0x26240d6818300b9 0xa3c397408d8696) (w 0x1d0c2af85190a2a 0xe4c04487410b6e 0x340278087074a 0x53a047c0151052)) (q (w 0xe940478a3d0a2a 0x20a40278089010e 0x13e2ca800d002a 0x7bc250856308f5) (w 0x14ac2a4854b02ea 0x188435188ad0a5e 0x1fe4060815f0c4a 0x1d0c4688a6509ca))) (q (q (w 0x20a4263837f0b6e 0xec10b83930dd6 0x1f9c046408f8e82 0x1574447408d9312) (w 0xc34060859302be 0x23c04682d70ff2 0x1cfc01d8741042e 0x21c1d2839d0112)) (q (w 0x54027874502ba 0x2732046c829001a 0x56c0eb87cb15da 0x1cbc39d8b4103da) (w 0x23439985190a2a 0x1cfc1d283930dd6 0x1d140ae8089010e 0x541bf800d009e))))))) (q (q (q (q (q (q (w 0xec41485bb0b6e 0x561948908801b 0x13e13d81410221 0x7b4031408988e2) (w 0x1d6444486ed09ce 0x48a031c75b0242 0x157c3e686bb0f7e 0x1cec0ad87410e76)) (q (w 0x146c00b873f00c6 0x22401e87430e8a 0xfac1be851f008a 0x5455f84350876) (w 0x14444c3851b07fa 0x27c399403d801a 0x147c02281a1009e 0x10d421d83eb06fa))) (q (q (w 0x49c2388015157e 0x145c0068987007a 0x29c5ce403d801a 0x11600b843907ea) (w 0x11b2027caef0871 0x25c0bb403d807a 0x144439f851b0e76 0x1f0c487874307fa)) (q (w 0x3401e873d0e8a 0xfa031c4350632 0x288418c851b0a22 0x1d0c1fe80630792) (w 0x1d1400687c3121e 0x296201fc03d0e7a 0x64a031c00d0dae 0x243c031803f0a22)))) (q (q (q (w 0x11b4006803d0f86 0x139c23c8072807b 0xe24484832a807f 0xf400f800d007a) (w 0xdcc21a401f801a 0x1ce28d800c80c7 0x1e3401f89ed019d 0x1cfc1bf80970942)) (q (w 0x1d14006803d071a 0x7c39e8743041e 0x224039873a8113 0x2132044c00d0a2e) (w 0x1a4c38b85db053e 0x1d04097895d0282 0x23639e803b0e66 0x18ec31b84450549))) (q (q (w 0x8340f7814b0bf2 0x2cf447c859f0b3a 0x21d4357869d0d9a 0x257425284a30d1e) (w 0x139c2db8479007e 0x92407a80b8807f 0x1d0401f855d07ae 0x23413d810b119a)) (q (w 0x10e421a80f90632 0xe3439f803b06fe 0xe3c3758117077e 0x2cd401e8a930e8a) (w 0x1cec39e8089001a 0x23742eb403f80e6 0xe2c039803f075a 0xf45498117071a))))) (q (q (q (q (w 0x145c044801f001a 0xf34031401f801a 0xe3408b838912fe 0x145c006801f007a) (w 0x7e0b3800d801a 0x1f3436181c715ad 0x1284273855f0606 0x1d0439d84790e7e)) (q (w 0xfe17f87d8807b 0x7c28d89370079 0x3439e87430606 0x1cec250866a803f) (w 0xe3439f851b09ce 0x16dc39e801f06fe 0x1d043a1855f0606 0x343a28165001a))) (q (q (w 0xf62dd88c2803f 0x7042eb83cd0d09 0x20542078117147a 0x103c4c388ed0606) (w 0x341818815003e 0x12440ad8ad6803f 0x23c425086bb0f7e 0x1cec23c85110e7e)) (q (w 0x1d0423683fd0a36 0x1d0c39e803b0606 0x3440a8987001a 0x263416c83f280e7) (w 0x161c35d87bf0113 0x16dc4bf855d079a 0x7c1c48909022e 0x12843a0873d08f2)))) (q (q (q (w 0x1d0c40a851b0e76 0xc0c039838d0e7e 0x70405d408d801a 0xe2c1c48909011a) (w 0xc0c40a8073071a 0xc0c28b800d003e 0x3044e8400d801a 0x82405682530016)) (q (w 0x1f142c4855d0aae 0x16dc349868f0c52 0x7e01d83fd0b76 0xc6400f895d07a9) (w 0xebc21c8435009a 0x28741fa401f801a 0x120400f8081008a 0x19b416a89a108ee))) (q (q (w 0x13439e87430e8a 0x341d78439086a 0x7c00a846c803f 0x7e00683af086a) (w 0x7c06b80150655 0x7e00683af086a 0x192456b4045880a 0x1cec288873f1002)) (q (w 0x1cf44148471008a 0xff400f87450e86 0x1ce4f78736808b 0xeac031408d84ae) (w 0x340228063822e 0x11b2022c01f1052 0x20a4022800d00c6 0x62426a401f803e)))))) (q (q (q (q (q (w 0x229423b87330e5e 0x1aec57d8875139a 0x157409585891292 0x11c42d685b307fa) (w 0x19b406b8a4b08da 0x7c2db873d0e86 0x10e421a804d0632 0x11b2022c00d075e)) (q (w 0x10d402280150656 0x20a2022c00d075e 0x18e022804d8a22 0xdf407f80610c3d) (w 0x56c3ea82d9028e 0x147c39d872f0942 0xec41485b70a36 0x56c046408f8e7e))) (q (q (w 0x146c28f873b0e5e 0x15742c486c70c52 0x23c194895f12fe 0x20a42dd85b700c6) (w 0x11c423683fd0076 0x18e0228743003e 0x45a046c12b1291 0x23e1c683891352)) (q (w 0x7c022882900c6 0xcac06b401f801a 0x1161d7840f130e 0x114414800501e5) (w 0x75a031c00d003e 0x1bac07f852f0106 0x10542f680ed028e 0x95c31286270d46)))) (q (q (q (w 0x1cf42dd85b709ce 0x1cbc0ad873f026e 0x20e01d80730e06 0x1d1442b808d1105) (w 0x1cec24080630106 0x107c288851b0a3e 0x2cd4236811b07fa 0x7c00680451052)) (q (w 0x15bc28d85d680c7 0xe341c581171526 0x7c022882900c6 0x2424043401f801a) (w 0x341d787e3133a 0x145c4144045803e 0x70400fc01f008a 0x2da426481d2808b))) (q (q (w 0x56c248814701fe 0x1efc351851f0e5e 0x1b1c35d86c3106e 0x11439d88f10942) (w 0x16ec23885110e7e 0x1d0c1fe873d0606 0x7c01d8815130e 0x8245f5404588da)) (q (w 0x16ec2db82530b0e 0x1aa435086290f8a 0x139c3a184a10a56 0x1d1439d848104ba) (w 0xe9c4d480c1136a 0x45c02c873f1212 0xdfc1c6838b0712 0xc0c2db873d008a))))) (q (q (q (q (w 0x3400f88150076 0x3600f83030a2e 0x1f1412b80650b0d 0x30436c86d30c52) (w 0xbb439f83f913fa 0x10fc2dd85b70a1e 0x157c39e803b001a 0x144c2cd401f8e8a)) (q (w 0xfcc06082d9007a 0x1124484803b0166 0x2d02022c73b001a 0x56c0eb8063828e) (w 0x14f428981e30e5e 0x20dc35d8587093e 0xdec35a86dd09ca 0x1cfc022839d1626))) (q (q (w 0x10fc2dd85b703d2 0x112448484730076 0x3422587450abe 0x7c39e873b08f2) (w 0x242422382d70896 0x57a022c00d0892 0x2dec3998217110e 0x10bc06084790592)) (q (w 0x2c7439d839d0762 0x1d0c48a84b70586 0x1d0400b8473008a 0xb5c39e84850076) (w 0x112c2248909088e 0x7a439d4045801a 0x95c346887080cb 0x1efc28c872f02b6)))) (q (q (q (w 0x161c36386bb0c52 0x1cec286873f0942 0xec2dd85b70a2a 0x157c02284491212) (w 0x1d04006844b0e8a 0x56c03181d88107 0x2482031c03b0b76 0x51c27286eb03da)) (q (w 0x1054031818309c6 0x56c12b86251056 0x10b406085190e5e 0xb0c58e873b0906) (w 0x28cc48a873f096e 0x16ec23980830e86 0x112c3a2803b087e 0x111c22482d71212))) (q (q (w 0x36a022c045001a 0x10b41be801b028a 0xba447b83f30762 0x5c484847305ae) (w 0x11400684470892 0x2a40788b9c808b 0x2424059801715f6 0x112416b844b064e)) (q (w 0x3422683af088e 0x20e452872e80c7 0x18c23b803d02b6 0xb6401d80b30182) (w 0x24243dd82ed0e76 0x34223844905ae 0x7a01ec045075e 0x7e28a8741090a)))))))) (q (q (w 0x18a4022c8bb0e5d 0x1cf42c386c70a32 0x7c39d81e90942 0x28f406087430abe) (w 0x10fc2dd85b70ff2 0x1d1401d874108ca 0xb5c494873f0896 0xf400684470892)) (q (w 0x7c22f82d6803f 0x342238449007a 0x16742738ad8803f 0x1cf42c486bd108a) (w 0x10fc2db83fd0a2e 0x34414844b0e8a 0x3d803e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12214837311),(1,136901748449451),(6,1802335),(10,986407629835854027),(11,1499231),(14,16980459677),(15,14698602591),(16,70126220951342823417364654),(17,118761685926023),(18,1085497268139327649),(20,693273021171880193123770572810),(21,134154512908402),(22,1058466323049701515),(25,62870636630567371377090700),(29,778294),(30,986407623526875231),(31,26901698881742490174849064),(32,63),(33,1094498968694874259),(34,11437765008664094498838),(35,102261762416683),(36,516155),(38,16174989407),(39,66499000725604620498452614),(40,8744666513181148037259),(41,1135043457821179998),(42,136351723815006),(43,1892398),(44,1094492920978464918),(45,581900130816645208529855160458),(46,1090000867967975594),(50,4665486560840173404025160576262236),(51,1094478076094898346),(54,1089990971021189321),(55,4868318108998522181930668511322154),(56,132504641339545),(57,117657945169943),(58,102816552321087),(59,8929206034601757237383),(61,14698545309),(64,1094495120471548039),(65,1859630),(66,309519165923708230582120095758),(68,886430358055637240948099702882),(69,8154375214670621786268),(71,1139544312092696783),(72,316947410622438425180156444710),(73,435806883542358030672054009992),(77,990912320115400731),(80,70730204065637143092895857),(81,114852565094406981922807837),(82,121508115734677),(91,9335169523209788121261),(93,76473745650164371560194248),(95,128650578813027),(97,139102919458976),(98,8154424767462272884882),(99,129205167022126),(110,8634067138824709456011),(111,117659959230615),(114,1892430),(115,9335169527057608867997),(116,626472622208523650349258932396),(119,8486466127797655748697),(126,626472622319213125292392939692),(127,131951059410991),(130,37783396492988639789695036),(131,102814874558598),(132,1058449279075721355),(138,119859250954395),(139,14228791503),(140,119859250946183),(142,40378910957826702094111176657683841050),(143,139099832058001),(146,126457662332999),(148,316949223900415307494430392345),(151,133056611278947),(152,465519862336850895076083253388),(153,131957099831405),(164,9298253514867087990967),(174,9335142493367700218065),(175,1396179110363324438),(176,114852675792889122365546525),(177,309520072839564499569942954032),(178,15772368991),(179,16175022175),(180,16711606444),(183,337599989490933565040269309454190415839366),(185,5111781311830436381587432015020166),(192,70427603630808318149271692),(199,32038452888361113923944458),(217,1094495670428688586),(228,8486430115490425069607),(230,8486484121854260568154),(232,102266795712559),(237,1139547610761887858),(242,454667422652547997477842833014256977657870),(248,34760602292582298973298735),(254,132503232192657),(261,17833685210871661313736710),(263,138554706436213),(269,911200040391341654888911208495),(270,282275719203508000156018958354),(275,1035942827086372998),(285,63140926257734053179022696360545189960),(286,6937183316948720518830955654995990),(289,139100771729578),(294,1094498966950027442),(298,139104597409979),(302,75264598469620857803808968),(303,990912328303599755),(306,16980582641),(319,1414163272303001642),(320,1414163272303001626),(321,1414163272302936090),(322,1414162721943142426),(327,614090803521155588703508135983),(333,596725788804996018383469862974),(334,396179502809780372213198544984),(343,3837386676579804241942),(345,12684951709),(350,1139544860908757149),(352,284754017687187866719820660758),(353,8597218685024632193230),(355,136353804386393),(365,8633913996085943459883),(366,136349643120727),(368,13208386729564038815782),(371,1396179110363324454),(373,85768014356507),(376,1040450275608486038),(379,111829881547431942942285874),(385,14631419999),(387,6774904225824438227951665614864398),(393,96218878574749),(397,27506161805062804009533446),(399,73148497854701589269700650),(401,8523368657785053659340),(403,9298253506070055223452),(417,70729761082525511001456702),(420,198465338834984),(424,8966153571994233585811),(427,9335151511563211866284),(431,37783396497499936804036700),(444,119857236893723),(448,8892366572059559641222),(451,38689094494803559316799526),(457,14228791441),(482,73450914547251691101208776),(490,1892464),(507,74055672591451736891768982),(511,133605830647955),(513,12766200854575686836250),(514,15503900767),(516,136903762043084),(517,968386083359498375),(522,3481903),(536,1094495120403939478),(537,9187577560622870315190),(551,139103053766856),(559,1094495120404390089),(560,12765628834750780792858),(561,12322888959833724805134),(599,1909594969065898043),(600,118211460300960),(602,9187573055923462799573),(608,13872528070710125273191),(613,517286689427102108695301729244003095109658),(622,130305953980587),(632,12081045550),(644,1135037413930541228),(667,9187564034979104710865),(693,1094493471136735379),(703,9150639005139001606187),(716,38689869402176441069002778),(723,626471715514145429128184512692),(724,136355885326525),(734,233105055793214),(738,213856219643910),(739,1139544311555645621),(740,8966176069101918019757),(741,213308745809960),(742,93694038682141518159069203),(744,132505177284623),(746,2454451368833296749082463590277142),(747,9187577558973267247304),(748,2810167),(749,3547451),(750,1914089222441615402),(751,111829918476942290041921591),(758,3514649),(759,1099011913835569335),(760,972895731106341011),(762,309519165923775795572653817873),(765,237503102304318),(766,3187043),(767,12081045679),(768,1099011914909573335),(771,972895730502123655),(772,12802463769505168965646),(773,218258695880776),(774,15237289854452420100110),(777,166584602312766),(778,232760536037143348928926007322),(779,2596428235151315378489095767769102),(781,108202661326189092844003375),(788,3547447),(789,3121467),(793,2842939),(794,13208332681418425950255),(796,136355885244595),(797,222656742391880),(798,136903627784342),(799,94905289007684416478355482),(800,1121531013698519208),(801,100949254004974105169363023),(803,16980091048),(804,131952200261679),(806,846779545691775003),(808,1974335),(809,3481935),(810,3514703),(812,3187027),(813,1121530463808848081),(814,139104933027954),(817,3449175),(818,69521278372144197561409710),(819,3514711),(822,8634067138824709456076),(825,3514715),(828,11585118278274758623261),(829,102266595106962),(830,12322906976431257542726),(832,623996742166819354150025224366),(833,3449191),(835,120960977551443),(840,1974374),(844,37480832969660159670714408),(845,36573880323514957748928556),(850,8633923006042299809964),(855,3449203),(859,7822360836893427728552),(863,1697955469970563094),(864,2596428236361126641819263000952846),(866,1914089222441812010),(868,65893393987040003142942866),(872,1053958323832209555),(874,4722789854223926640666),(877,316946806048807612779791245329),(879,8966135553199758000274),(880,230906032537662),(881,37783101309054662612598832),(883,16174710961),(909,63170986269848389839994928),(937,4969712802281476021418593589100570),(943,8043694750228364476572),(955,100949475365900790123339790),(989,1094495120471548102),(990,14832836817),(994,3449209),(999,227057741840446),(1000,119311039062169),(1001,4722911482202540408894),(1002,38690090808164963303604262),(1004,3099395317540793450536),(1005,3481959),(1006,121510733488343),(1012,91277699689437103546294314),(1014,235304079048766),(1015,133605831188693),(1018,1094477525801844870),(1020,118211527385238),(1021,119861331779735),(1025,1099011914909302966),(1026,139104596893867),(1027,130304208887976),(1028,103914385932346),(1029,1409177),(1030,132505648357536),(1032,132505648308384),(1033,3449143),(1034,14631485535),(1035,9335169527060226113689),(1037,3416379),(1038,120960776306895),(1039,9187514494833246453960),(1040,121510733422799),(1041,139102718124192),(1042,16980353224),(1043,139102986281120),(1044,14362984543),(1045,3383607),(1048,316949224343168704206558650393),(1049,972895731106570400),(1050,38689426680315922522431502),(1051,3547439),(1052,12148146336),(1053,2810191),(1056,139099966382240),(1057,1117027414004408500),(1058,3416445),(1059,136905372696736),(1061,12081004697),(1062,11585073225236054728730),(1063,12215238719),(1064,139100771729562),(1065,842269349062525062),(1067,1139547611231699122),(1068,94018647244934),(1069,14765203601),(1070,3416411),(1071,2842967),(1072,5050921700294099916831578119569564),(1073,1135022013384884302),(1074,1139547611231748312),(1076,132502762291357),(1077,139104395567264),(1079,990912328639307915),(1080,13208413754460270542886),(1085,1950092727203282966),(1086,136351657074840),(1087,8929070911221921120426),(1088,121510733488328),(1089,1139547611231649980),(1092,113809252556943),(1093,1693419988130340967),(1097,4722911475605470642238),(1098,12550840474),(1101,12081045676),(1102,18740379571080682969284622),(1103,16624574905800796888285198),(1104,133605831123122),(1105,8633918497494601515146),(1106,1859759),(1107,1918659564040838266886),(1108,32340684347767820887670790),(1109,138555109056627),(1110,3416435),(1112,136904030511321),(1113,1670869550306312214),(1114,38689574254271261716135983),(1115,13651153631026661179442),(1118,139104463233197),(1123,139102985822269),(1126,990912328639144083),(1127,3481963),(1128,9335169527061367455956),(1129,1121528812058255520),(1130,109411771653779054783848495),(1131,3416427),(1132,136903157973152),(1135,1121517817142968477),(1136,139102985756733),(1138,11437765008664094498866),(1139,1080994218401956011),(1140,73148720008353628869181578),(1141,120411020452000),(1142,132505916866767),(1143,139104597278907),(1144,13872496541113814605912),(1145,14020088508102268911676),(1147,118211393167510),(1148,13577366650333239574576),(1150,118211594215559),(1152,136903157612701),(1154,972895731106144403),(1155,1080963428049485968),(1156,14564384972),(1159,16711885004),(1161,121510196502728),(1162,9298280542513307254996),(1163,14832853192),(1164,13872528070710125060121),(1165,3023159),(1166,950361788171845811),(1167,14765645969),(1168,8356969316130658788217708012601392),(1169,1135043461982617789),(1170,134156727500975),(1171,9150431837357522288792),(1172,16174973137),(1173,1094477526070509718),(1175,1117010369090683032),(1178,102815948423322),(1180,14765596832),(1181,15385161086953331720284),(1182,1094495120471548054),(1184,139104597270716),(1185,136905573990569),(1186,118209782145162),(1187,132503768924313),(1189,1094498968359362743),(1191,14765629585),(1192,4612231017210527285310),(1193,38689094629935189986885658),(1194,38689574245281106435366974),(1195,139102718066848),(1196,9335151511563212128465),(1197,1080982672120594589),(1198,13356005721448725102666),(1199,14564294809),(1200,32342381650910976496230442),(1201,1974350),(1202,1099011914909311159),(1203,16711581868),(1205,228707009282110),(1207,15200693646216236204092),(1208,819753548673900678),(1209,316950432973840416403817455645),(1210,136905641132192),(1211,4722789853673566847002),(1213,4722789855323169898518),(1214,38689094607401247119392793),(1215,9335151511563212128460),(1216,8486475169637500305608),(1218,9187577558973267239112),(1219,136903963369680),(1220,15906570445),(1221,16980476085),(1222,13208413754460270772294),(1223,12013895848),(1226,79170139185167),(1227,41377110008942423982986738212496064716),(1228,1139547611231781084),(1229,972895731106103367),(1230,129207314825421),(1231,896342341883292443312474710090),(1232,9298276039463033012434),(1233,1121528814004240556),(1234,1139544311555612853),(1235,8486470664938361307336),(1236,9335147007963584700620),(1238,132503232192680),(1240,102816283861146),(1242,1040450275608510671),(1243,12618090910408166268950),(1244,1396211548909133874),(1245,316950432973840415854866948125),(1247,1094498968963309715),(1249,9003105606939157643476),(1250,195164521971718),(1251,13758603409),(1252,136903963279520),(1253,139103053684881),(1254,139104060407995),(1257,11812470845),(1258,10737918001),(1259,100949106390483070995275783),(1260,2039980),(1262,492728548786953075409384194062),(1263,63145348290971402350547985950191345693),(1264,626472924439956028313915015356),(1267,132503701921952),(1268,37783101309060161110409278),(1269,76473745650166570851860680),(1272,103366643630131),(1273,3039579),(1274,118211594018951),(1276,12323321336185217474634),(1277,104576031423286146071412815),(1279,1089990971021205705),(1280,8929206035155875692742),(1281,1139544311555875029),(1283,8892321555856643178700),(1285,118207567044679),(1286,9298276039463033086162),(1289,139100771664026),(1291,1089975025887764626),(1292,8929066404872709161106),(1295,118207768879242),(1296,8929215044004330766538),(1297,132505916833952),(1298,103367400792108542938767439),(1299,70729097265498520244568235),(1300,129205167038618),(1301,132505916858528),(1302,9335174031209408135340),(1303,599233709255209296722970951818),(1304,599233709292125307270466224332),(1305,9298280542513911234761),(1306,70126220951342823417389230),(1308,1139547609687875765),(1309,4908922536848503224489126426689708),(1312,2089320948200596116642836349575182),(1313,6604510890821396422682),(1314,8043708243427744768027),(1315,139104597278893),(1317,130306826453197),(1318,9335174031209609765079),(1319,1139544862318100653),(1320,121510599254173),(1321,1094478076094898330),(1322,119857237680263),(1323,126447528566823),(1325,108202698242195238399959087),(1326,9335174029561080512725),(1327,139104597401773),(1328,1094478076094881946),(1329,13651153627726985224245),(1330,9335169527061300281544),(1331,8929206035155875651785),(1332,1855549574514278488),(1334,13208413748962376736809),(1335,1094477525197996179),(1338,9335169527061703000269),(1339,1139543212782157992),(1340,950362888019001491),(1341,108203104088588605979025455),(1342,8929066404873044705419),(1343,8966090515553747280019),(1344,1396218146784206886),(1345,139104932831449),(1346,139104932724896),(1347,1139544311153000629),(1348,1139544312226742453),(1349,626471110977417104378448765102),(1350,1950092727203184662),(1351,284754017687187866719820660761),(1352,111834936590322284357967927),(1353,136903761993935),(1354,9335151511563211866289),(1355,12685107368),(1357,12081045649),(1358,37783396502006285545832488),(1359,104575551798932480008347677),(1361,74055672631994578025996458),(1362,16711655611),(1364,1058448728716075162),(1366,114852675792881974466011165),(1369,14832697501),(1371,102816485294234),(1372,139104060350652),(1373,133605831155925),(1375,120960977551507),(1376,132503769088160),(1377,1094478076094881962),(1380,1094478076094660755),(1381,139102986313901),(1382,1121529913046163637),(1384,103366643761299),(1387,1695790),(1390,75264487744115471537578184),(1392,85770296074299),(1393,931005871798913197878790750314),(1395,124258908258418),(1397,1103514961828012178),(1400,15975159617400802197518),(1402,8966135548799832473746),(1403,8486470663288824971398),(1405,1094498968963571890),(1406,1094498968963571893),(1407,73450582456316567458594962),(1412,264937908971150434294726705166),(1414,1040449725651321031),(1419,1139544862251368629),(1420,15975961310911032246286),(1421,11142887365099632590862),(1422,128107534688406),(1424,8670987648569556943002),(1427,1080994218401956017),(1428,1089992620221554834),(1429,995414278797525149),(1430,1860020734655774742),(1431,1062179152878923515043709591562),(1432,1139531665762648237),(1433,1121517268058628256),(1439,9335174031210079281335),(1440,113259361722383),(1442,227057741840443),(1443,111225898279992691517685777),(1444,129207314784410),(1445,842272098110234792),(1447,16912490609),(1448,13577366650333306880080),(1450,76473487157030168680571050),(1451,8707705472689861116044),(1452,9335169527061367193780),(1453,6774938895399978805198602399047727),(1454,134155586650226),(1455,1085470326614458528),(1457,1135043461848514738),(1458,12550840490),(1459,9335151508261589835914),(1460,13577348635934797389872),(1463,1139544859902181549),(1464,102265051635847),(1465,102815948341393),(1467,8634062630277010899082),(1469,8929070911221920907410),(1471,1499308),(1474,1974499),(1475,9298140916629864972444),(1476,1139547611231781052),(1477,626471413208682846405227020459),(1479,1135028616763613340),(1480,1135026966354985116),(1481,134705611301043),(1482,8043708236831480209423),(1485,14765260889),(1486,7969961829223346929810),(1487,1892458),(1488,868454),(1490,1974378),(1491,1974318),(1492,914332989407846546),(1493,9298276039463033053394),(1494,74962293209714411527602344),(1495,132505916866772),(1496,134155586912370),(1498,119853948723275),(1500,7505115550093248009750285254524978),(1501,38690238436155800974508092),(1503,1925166),(1504,4908912642396202648349303235002568),(1505,13355929156955920621615),(1507,9298212957725321977899),(1508,1121524415823773900),(1510,25390246351217788077613065),(1512,103371053301484930229534799),(1513,38690090848697360352739390),(1516,1318928),(1517,88518270001231),(1518,9003105606939359002838),(1519,1080981022718935184),(1520,73148129640485127041220768),(1524,13355924648408021327914),(1528,103366643605651),(1529,14905532195049333653533),(1530,9335169527061702738093),(1531,139104060399803),(1532,12282396844),(1536,1409144),(1538,76473561182727483963441355),(1540,120410953375858),(1543,8855504605810728960144),(1544,114362900807833),(1545,316950433269073898224575283262),(1546,7342811698354348181614135569932316),(1547,9150512881256066572303),(1548,2596428235152164041324071425015822),(1552,132505916407961),(1553,132506586898503),(1555,6937153602757642903437406078885910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ea026c01f0099 0x161c39e86bd09ce 0x16dc39d84a10a2e 0x83c3a28829087e) (w 0x7c39f800d0896 0x7c414804d0a36 0x1cc596892080c7 0x56c0a3814501fe)) (q (w 0x1cf4273851f0e5e 0x1cfc25b873b0a2e 0x243c519891508e6 0x10fc2dd80630e86) (w 0x208422587450076 0x111c22482d71052 0x1552031c01f001a 0x1cec24088f10d7e))) (q (q (w 0x1574288873f0a36 0x257c01e80730a2e 0x20a401d85bb07fa 0x1d0c031800d0892) (w 0x7c202403d803e 0x1f541ef8736810f 0x147c397815b055e 0x20a401d85b705b2)) (q (w 0x7c39f873b0942 0x19240ad86c0811b 0x147c03084730e5e 0x2684216808d06fa) (w 0x21c39d84810942 0x16ec2db873d09ce 0x112c3a2803b088e 0x18c414800d1042)))) (q (q (q (w 0x13439f803d0e86 0x7c4148517003e 0x11628f8044807b 0x1b64314827700e6) (w 0x16dc2c9855d0b3a 0x1d1401d843f0b76 0x243c28d873b0896 0x20a40068449007a)) (q (w 0x1834490404d803e 0x192423940878b76 0xf42888821121e 0x147c397800d0892) (w 0xdf2046c01f1052 0x15740308553085a 0x56c0468163010e 0x127c184851f0e5e))) (q (q (w 0x1cfc2738481009a 0xec21f873d0a22 0x146c39d844b0e8a 0xb5c031803d121e) (w 0x3441084470892 0x20a428b801f1052 0xf60b3801f803e 0xf439f851b00c9)) (q (w 0x1d043a1843f0e7a 0xc0c03688250e8a 0x13600f800d102a 0x136026801f02c9) (w 0x824296891b04a1 0x15740a3855501fe 0x10fc2dd85b706be 0x1d0c250804d001a))))) (q (q (q (q (w 0x1cfc273803b02b6 0x11cc1fe829c80c7 0x1d0c39f85b700c6 0x51c07f85d480c7) (w 0x103447b88230182 0x1cbc0318745104a 0x146c28f873b0902 0xc0c006803d0e7e)) (q (w 0x1cf440a87430076 0x21ec354403d803e 0x12842ac852b0412 0x26d4273873b0902) (w 0xe9c1e980c10e8a 0x45c02c88230e7e 0xdfc2348465071a 0x16ec2db873d007a))) (q (q (w 0x1d0c01d8303001a 0x145c00f8815009a 0x75a01ec01f0606 0xec2dd815b0c92) (w 0xa443688858809b 0x28416483f50526 0x95c12880c10412 0x134030837d05e6)) (q (w 0x1b641a688370c52 0xf4c0ad859d05ae 0x1cec39784e70aba 0x146c28f873f0bae) (w 0x16ec2db873d0a22 0x11cc01d8303087e 0x1d1401e8815081e 0x145c00f800d104a)))) (q (q (q (w 0xcf201dc01f0606 0x1400d837d0a2e 0x29fc47b80f101b6 0xec16882e914ce) (w 0x103c181801708e6 0x5e00f8815007a 0xf2c1e989b50bad 0x5c1c6838b022e)) (q (w 0x2054181803d081e 0x212006c00d003e 0xebc4ce401780d2 0x7e2038a651212) (w 0xee16a83ab0cd9 0x1eea01ec4010e0d 0x2d45e6404d961a 0x207a031c0eb01da))) (q (q (w 0x19620784b5074e 0x208a036c2c91105 0xc141f940859212 0x170c2df87b2810f) (w 0x25e1a68336811b 0x27e2df85c10f61 0x1ce2050c92908e5 0x2d61ce80b38686)) (q (w 0x1b5205cc9d511e5 0x29140c485bf053e 0x1df43c287830e3a 0xa7c30a40cf801a) (w 0x1caa069c00d0202 0x34a06ac00d1126 0x139c4b940d78642 0x27c02487970e42)))))) (q (q (q (q (q (w 0x9f447940e1801a 0x19cc36684d308c2 0x12bc3f687cf119e 0x3427385c10092) (w 0x2e605c88f881d7 0x340248a430239 0x624069871681db 0x16fc07640d38642)) (q (w 0x34c39287ab053e 0x18fc38b40d385d6 0x109c33a85db0e7a 0xbac2878981073a) (w 0x144c397843f171e 0x14343a28739001a 0x2acc0a0881081e3 0x184c0ec40f181e2))) (q (q (w 0x2762079c00d02b6 0xc8407540f583f6 0x3b2075c73f0e7a 0x1cd2076c29f0202) (w 0x3c4075c43f01d6 0x3c439f40fb8e72 0x10fc07687168217 0x8ba086c0f1013e)) (q (w 0x159c2c341118766 0x40c25089d70636 0x109439d87350dd6 0xc141f9839d084e) (w 0x1cfc55982fb072e 0x1f3c42e86550d76 0xdfc28a896b0fda 0x10fc086814108e6)))) (q (q (q (w 0x3c404f80fb0092 0x3ee39c8743001a 0x115422c8bc90b25 0x153428e80208207) (w 0x2acc19184b705da 0x2a433d41038206 0x175a086c3f50ab6 0x2e3c175881f0ea6)) (q (w 0x154a08dc00d087e 0x3aa08ec593092e 0x442075c0f10a2a 0x9ac2a9855504e2) (w 0x120405a810c8223 0x3ac13d8049087e 0x4860a08900821b 0x26142c98b8f061a))) (q (q (w 0x3ac570811a8247 0x4c208dc0f101f6 0x4644ec805b056e 0xecc2a680db000a) (w 0x1fe4135827707e6 0x5045598473060a 0x43409185710236 0x3ac07d80f104f6)) (q (w 0x16c2e0810a80b7 0xf4c08e83f280b7 0x16c39c40eb8796 0x2343dc405b8e8a) (w 0x1474069872e811b 0x1e5428780e081a7 0x10fc28a80cf01a6 0x16c28e872f081e))))) (q (q (q (q (w 0x1c742df80ec819f 0x3052069c7790f06 0x1a6c397872509de 0x15a42b385130a1a) (w 0x1aec25085890e4e 0x1cac39180d511ae 0x124076896b0f9e 0x35c3d540d5801a)) (q (w 0x144c286857f0e56 0x9ec06a809f0b7e 0x13bc3ca40d381a6 0x129c3cb87d90a1a) (w 0x2f4c2b485670952 0x1aec55685a10b16 0xa7c4b587cf108a 0x1e6439087930b7e))) (q (q (w 0x2424067833f01a6 0x12421f840f14a2 0x16e006805b07fa 0x2352067c9fb0e79) (w 0xc844ae40d389ce 0x38639f873d01ab 0x11ca02dc05b0e89 0x50c23940f1872e)) (q (w 0xbbc20540fb872e 0x2bd4054855a8217 0x34067410d87ea 0x46606c8606819f) (w 0xa1208dc2eb12a5 0x19d42ed873d0312 0x341758427023b 0x154c104839d0e72)))) (q (q (q (w 0x1cbc28784810aaa 0x8ba093c43f0a26 0x3461fa855701a2 0x2582095c82500b5) (w 0x170c3bf41318312 0x170c3d341378f06 0x170c3cb41438f56 0x3444b8414b8f32)) (q (w 0x3461fa80230aae 0x1ce400680490235 0x46c2e187428237 0x9ec39f80d1073a) (w 0xc8c24040d1962e 0xb4c1688553029f 0x51c4fc816e82af 0x9a4133805108d2))) (q (q (w 0xa642d78357059a 0x19c42ed86530502 0xbac06783210cea 0x1cba028c00d087e) (w 0x155449284770262 0x1cbc28e805082c7 0xa1414c8189152a 0x58c104800b0502)) (q (w 0xbac06786750bb6 0x50c0ab839d0296 0x1542b58119026e 0x49c095811501a2) (w 0x9ec04b805b087e 0x116c02d4051801a 0x5fc29e405180a2 0x79439d4097975a))))))) (q (q (q (q (q (q (w 0x1cd40c483210262 0x19c441b86530e7a 0x12417584270cea 0xe7439c800d1682) (w 0x51c240810d01a3 0x10fc09588110a1e 0x45613d85130e5e 0x7ec29e80d10585)) (q (w 0x24a4408814702a6 0x45428782670256 0x15cc21f85130e5e 0x16c02885750b4a) (w 0x4560a7810c81a3 0x49e3a185c30e7d 0x9ec08a839d0236 0x49c02a411585a2))) (q (q (w 0x10fc068812b022a 0x3402d80510ae6 0x3460fd853c80a3 0x14602d845b00a1) (w 0x2e742ae80a90aad 0x11cc0a38145051e 0xfd41f98323060a 0x3c60a380f0822b)) (q (w 0x49c08a839d0235 0x10fc22b8453104a 0x14428685190e5e 0x45602d845b00b6) (w 0x15408dc50d024d 0x1460068051022a 0x9bc08ac8411095 0x33e06787348257)))) (q (q (q (w 0xfca098c2eb0501 0x12dc24b82d70796 0x297c5c4848106b2 0x44413881530c8e) (w 0x1442b685931286 0x2092028c05b04f6 0x13fc0684111881a 0x16c0888050826f)) (q (w 0x16e175840280a3 0x267a06ac47701a9 0x304c4aa88d70aba 0x1cca0a5c32112d6) (w 0xf2c4d3414f80a2 0xe7406a855282af 0x52e006814a81ab 0x2cc0b1c5bf0e85))) (q (q (w 0x1d120b2c6510e8a 0xe740b2416382c6 0x143c5c281571342 0x28320b2cb8f087e) (w 0x27c05a83f30932 0x10fc233884f0e8a 0x27c04640b58a3a 0x1cfc0a58734811b)) (q (w 0x1d404687450e7a 0x27e21f8149016a 0xe743a280010165 0x14c24081571342) (w 0x10fc0b2808d013e 0x1ce4006814f171e 0x2742b3821c8003 0x1f4c12b84a70472))))) (q (q (q (q (w 0x1d740ad889311ca 0x18a41fe87b10f3e 0x168a04ec00d0bf6 0x159c54e863b17e6) (w 0x1c8c25584ad0ad2 0x1b345e988930fa6 0x1d421f800d0f9e 0x1d428c853f013a)) (q (w 0x1a7410d409d87fa 0x27e006808d0f9e 0x2e1c3a1809d0e89 0x1cbc19f8051013e) (w 0x14c22e8519109e 0x144399800d011a 0x14545c7850d02ae 0x60c5ab40018002))) (q (q (w 0x56c25d81d902a6 0x3d439d87310a7a 0x33c33a88370ca2 0x9ac39c8481159a) (w 0x51c3978b410e66 0xd6c40f839d0a26 0x11745c3850f06b2 0x14421f80651252)) (q (w 0x14e000840f171e 0x19620780eb04b9 0x1bc5ce818314dd 0x33c230839d01f2) (w 0xdaa037c00d0082 0x1bc338865317b6 0x345a0873f0642 0x1ccc13587350e7a)))) (q (q (q (w 0x103c28e872f0e72 0x1cfa037c145028e 0x1d14059809d8b82 0x1bc40f839d0082) (w 0x10fc0298065170e 0x42078b8f00a2 0x1bb2032c50d00a7 0x2eea037c6f502b6)) (q (w 0x1704020809f801a 0xa4c14c873f0e8a 0x138c399819d0226 0x175c2ae85510a9a) (w 0x244c22e835900ca 0x145440f81570766 0x2e3c000840f00a6 0x2d2a000c051087e))) (q (q (w 0x17c45ce4053844a 0x2d6006861280cb 0x14e14a80530525 0x266a067c7f51145) (w 0xe744ee40eb873a 0x44e00683f507f2 0x3660b580d91255 0x26841ce865112a9)) (q (w 0x16fc28784810fde 0x1d943b687750ee6 0x11ca0a4c051087e 0x2d8c11f82790822) (w 0x50416682010a72 0x143c24081658d02 0x428981490556 0x103c0a080a08293)))))) (q (q (q (q (q (w 0x143c24087ef0143 0x526000814902cf 0x143c240851302c9 0x1440a487690556) (w 0x52600081670002 0x115422c840f0205 0x38607087448207 0x1dbc39781d10295)) (q (w 0x2343b2876d0eea 0x22540ca81528297 0x5e408380cf052a 0x1ada067c2ab059a) (w 0x2944205847310fa 0xbd40bc845908aa 0x52c15582cd019e 0x10fc0a080550a3a))) (q (q (w 0x1440a4800d011a 0x78c38d40cf8002 0x15403a82cd08e6 0x34155814114a2) (w 0x1e6c3b487950f2e 0x4028808d019e 0x1d600081030292 0x10fc059c0410165)) (q (w 0x26841ce8149011a 0x33e03a84810fde 0x50416685ff0a41 0x5243998acd0556) (w 0x120406780510002 0x1d628c805180ea 0x1fe2067c50d00a1 0x241c0bc8279143e)))) (q (q (q (w 0x3c4166810908e6 0x294455982ab0282 0x403a814f00a2 0x41c0b940cf819e) (w 0x2944559856b0232 0x14400080cf0a2a 0xf4c2f740cf829e 0x2e4c14841078796)) (q (w 0xce40dd81af09c6 0xb3448081230d6e 0x50405082750212 0x1440a780750556) (w 0x4081845908aa 0x1d72000c0cf081e 0x156a028c79f02b6 0x2954005407580ca))) (q (q (w 0x154412182930332 0xd5a067c2ad0766 0x1f3a081c2ad10fa 0x20940004109801a) (w 0x154452a82928247 0x526156810301b6 0x2a54186854d0939 0x9cc166847302da)) (q (w 0xecc0a481450216 0x1474287832307f2 0xb4448482d305da 0xc84089410b855a) (w 0x5f418b873d07e2 0x954527853302a6 0x44e24085c7055a 0x52615686c90485))))) (q (q (q (q (w 0x1ce4240811300e9 0xecc39a81490aa2 0x1cbc0a28b4100ea 0xb4c28989291022) (w 0x1204168890901e2 0x33c03a41138216 0x51408a40cf8206 0x171c0898521019e)) (q (w 0xb44484810b0902 0x40a7843f0246 0x90c2a78254819f 0x254a085c4df09ae) (w 0x2f6c30b4113801a 0x1cfc07f815b0942 0x1cc409387430e76 0x14341568735124e))) (q (q (w 0x1cbc5a0810b0b8e 0x1d7c27141158a32 0xb341038c0f032e 0x3c408a814504e6) (w 0x145415688250222 0x33c085850d0a32 0x422d8001029e 0x42e5da873c819f)) (q (w 0x2c72067c041019d 0x2b444128a5501b6 0x9c413b88071426 0xd6420485931286) (w 0x15b40a782ad04aa 0x422d8001019e 0x19c08c8858819f 0x16a4412811114a6)))) (q (q (q (w 0x1092021c04312ca 0x45600683210c12 0x12e529804b00cd 0xfda033c2b10b91) (w 0x4442408499128a 0x8a41218b670086 0x53c00082ad0096 0x14545454043819e)) (q (w 0x8a4121819b0a1a 0x33c000814f0086 0x12c15881688087 0x17bc1d980d90016) (w 0x19c0b4404b8ada 0x53c59f804b0902 0x600080cf0086 0x44c081571781))) (q (q (w 0x28c31586788087 0x19e00683e28097 0x109a051c00d0851 0x341f340cf801a) (w 0x46600683e881b3 0x10aa091c00d07c9 0x341b5414b801a 0x55e006836c829f)) (q (w 0xdba0b2c00d06d1 0x344a84167801a 0x5ae006897a82d3 0x1f4a0b6c00d12f9) (w 0x342fd4171801a 0x5de00686e082e7 0x1fb20c6c00d12d5 0x342de4193801a)))))))) (q (q (q (q (q (q (q (w 0x67e0068830832b 0x277a0d1c00d12ed 0x344dd41a7801a 0x6c60068b44835b) (w 0x27a20e0c00d153d 0x3404841c3801a 0x71e00683068123 0x1852082c00d0209)) (q (w 0x342fa41d1801a 0x75e00684ae83a7 0x22d20f2c00d0995 0x3437141e7801a) (w 0x80e006838683d3 0x2902107c00d1069 0x3436a4211801a 0x87600685988437))) (q (q (w 0x304a10fc00d17a5 0x3436d4221801a 0x8d60068c268457 0x15211cc00d1125) (w 0x3411e4055801a 0x8f648b8042801b 0x1cc2124c66701b1 0x140429e407380e6)) (q (w 0x11c448782cb13b2 0x186a12ac5911252 0x194c3ed8167099a 0x34628080d084b7) (w 0x2eba12ec6411385 0x91c516425584aa 0x95420b846c848f 0x95420b856f0cb6)))) (q (q (q (w 0x142429e42558e82 0x270a130c14d02f2 0x15b4229844b170a 0x164c25c882484d3) (w 0x9a62b68269081e 0x21841d78b8500e9 0xe5416982d10142 0x1d625c826b04ee)) (q (w 0x94c44f825b0c49 0x49439e873102b6 0x2d0439a85b90e6e 0x1cc2ad82090e76) (w 0x56c54686688143 0x1cec09287310232 0xe7439b825b8b72 0x2e1428780730142))) (q (q (w 0x144c39785110a1a 0x1d4135827701e2 0x50443440758e82 0xd4c2c680d08143) (w 0x270c12e80a108ba 0x2e143f789170002 0x9a413a80750a22 0x270a03ac74104aa)) (q (w 0x105c3a08b850b1e 0x106c4408075081e 0x245a03ac25500ea 0x14fc13288b11466) (w 0xb544cb40a180ea 0x14342888baf08da 0x2f842c8802481a3 0x2884518834f0722))))) (q (q (q (q (w 0x2840688417081e 0x1d429f85110a1a 0x1ce41d0825a804b 0x14dc5d740a18e6e) (w 0x144440f8043130e 0x14fc51980250a1e 0x10e207826500ea 0x1d428785110141)) (q (w 0x9ac012872f00e6 0x9628981450086 0x21fa021c09d0e89 0xe00182ad04e2) (w 0x226a00dc01b00ed 0x29407b4077835e 0x1040f4409d88de 0x2960c481a28143))) (q (q (w 0x346231883b1449 0x44a07bc55f1231 0x6f404c41e98742 0x11e43d54099836e) (w 0x2ebc29b846c84ab 0x14442878981047a 0x9a65b2887e84bb 0xa12136c44b1461)) (q (w 0xb0c2c9427d842e 0xa764088956851f 0x33a152cbc1076d 0x113c2d842af93e6) (w 0xbb61d08118859f 0x3b20bdc17b097d 0x17043c240ed8882 0xbce333811885df)))) (q (q (q (w 0x308217ac5dd0329 0xa5217cc0711566 0x233c0ca42fb8556 0x1704084896e85fb) (w 0x2c411942ff89ce 0x3ee20e80fa8607 0x2d62183c85b104a 0x9a2186c269036a)) (q (w 0x6be0d781bb1712 0x253c01d893905ad 0x96218dc91f028e 0xd5a191c0f913e2) (w 0xbe2192c1510af2 0x19540c942f98276 0xcae4f389d88653 0x31217ac32105e9))) (q (q (w 0x316149855b07fe 0xf2c21780af0771 0x2e1412686a4815f 0x93611281510a1a) (w 0x1d041d083210295 0xcb639a87390e7a 0xb32197c3290c85 0x119c18b407780ee)) (q (w 0x64a19bc469104a 0x245a124c2df0492 0x103400f433d872a 0x10d45d48438803f) (w 0x13e45518a5e8687 0xa8415185ca869b 0xa8e02081048543 0x142217ec2fd09a9)))))) (q (q (q (q (q (w 0x64a1a9c1bf0b56 0xf041d143558b82 0x29921aec0d90232 0x1baa1afc419083a) (w 0x10e21b1c73f168e 0x4fc4e44365922e 0xbb21b4cab3138e 0x2a4c54242ed85be)) (q (w 0xac4598436b9046 0xe0c0ab436d88ae 0xdbe06480d882af 0x10ea1b8c56d1529) (w 0x9ac02a437396e2 0xbbe177877e86eb 0x9ac1bac12706e9 0xdee2bc8b1686ef))) (q (q (w 0x14441bb438582a6 0xe1e0b1805486ef 0x28e175811d0145 0x1e0a08ec3770e69) (w 0x10bc00043778b7e 0x13fc2d98a53018a 0x8a4450894b0562 0x8a617b873c818b)) (q (w 0x29d433683cd1461 0xe2e0a88b548713 0xe362258909175d 0xe56473838b0a0d) (w 0xb3e1698577059d 0x30c1e8815d17c1 0x15b42a9415d88de 0x936289824c85a7)))) (q (q (q (w 0xe021d1c2d51351 0x114453a43818a1e 0xede16287e88753 0x5821ddc0491611) (w 0x21bc06e41618b7e 0x35e22080d681bb 0x98207bc5bf01ed 0x6dc0d7426182fe)) (q (w 0xd7e20f835e835f 0x8821cac3950a09 0x50407342218b82 0x2d602080b481cf) (w 0x18a158c2b10619 0x276404640638272 0x87e2e1821e8273 0x2b8a079c2c501e5))) (q (q (w 0x103c00f41438286 0xac60a882b0803f 0x4a2162c2d90231 0x11ba094c15b0942) (w 0x14d4236430d8282 0x9b41c483c90b5a 0x160c1d4844b0cda 0xe321c4c11d06c2)) (q (w 0x112c3368389074a 0x160c1d4811d06c2 0x2dc24080c48713 0xab408e836117ea) (w 0x1542258162818b 0x90c31c866c8753 0x54c40380b706da 0x2734477811d06c2))))) (q (q (q (q (w 0x98c13383870752 0x19b44df8a74816f 0xf2450342678686 0xd0e0618a230722) (w 0xea41c3882716fd 0xc4409b8bf88723 0xebc5d789290842 0xe2413389a50076)) (q (w 0x49c287850d0902 0x5140a080b70e86 0x1541d483870722 0x16ca01dc11d06c2) (w 0x2de48484fd0592 0xee400380b10701 0xec3fd83c9016e 0x16b2058c05502c6))) (q (q (w 0x2ebc23683cd0a6a 0x2c602a81630162 0xa140a5854317d1 0x193c2ed885d11ae) (w 0x1a40c4814f0cae 0x24245e840b78642 0x1a3c236866307fa 0x4bc05b8be906fe)) (q (w 0x131c0b18a750e82 0x12345f440b78312 0x194c46781d902ce 0x8241428631082a) (w 0x1a40c480b70ab6 0x10408085130e5e 0x1ce4190873b00aa 0x131c240811d0076)))) (q (q (q (w 0x3145bf40b78a1e 0x1540b180b70e66 0x2f640588ba50a1e 0x1b7a058c1410e2e) (w 0x28c00083510412 0xae40628bf50e66 0x144c25e872f02a6 0x10fc0a083610a7a)) (q (w 0x143c2408263104a 0x11a4286873d0642 0xb2c08e803b0e72 0xee058805502c6) (w 0x98c01d84ff17f1 0xee1ba805502c6 0x28e3cc85bf0f35 0x2c637f85bf0df9))) (q (q (w 0x21c205bc2b5150d 0x1d0c39f873b024a 0x2e4404b40c58e6e 0xb340df886b10d2) (w 0x16fc3ba409783f6 0x21ac1c3411d8ee6 0x22da01dcb7f0076 0x4de39c87430742)) (q (w 0xee02a803b024d 0x15639685c10e4d 0x1dda01dc26b0075 0x49403341678652) (w 0x1cc2131c66700cf 0x8b42ad42678076 0x238446a422d8766 0x1cec260874284d7))))))) (q (q (q (q (q (q (w 0xc460bb87c5056b 0xca644181bf1331 0x10f215ec5750579 0x124a1a8c43b1652) (w 0x184294837d05b2 0xdfc07983b702b6 0xe061ce812286eb 0x8421c3c3cf15b9)) (q (w 0xcd402743898706 0x13e0d983af0046 0x9fc01c81a5031d 0x51440b40398502) (w 0x6960c182f4831f 0x1cdc03984010491 0x24041cb83688503 0x1c0c0208280866b))) (q (q (w 0xe4c1cc895a8503 0x271c2588909071e 0xe3e03a816286d3 0x146c39a80d50165) (w 0x8840c6855d11ae 0x1454287873f0b82 0x1ce421f8041173e 0x3564128745122e)) (q (w 0x146c13481a50e69 0x23cc39982990082 0x1b342ed885d034e 0x4cc0848173031a) (w 0x1ce421f80410e7a 0x1d045598717122e 0x1cfc2e0803b01aa 0xb0206ac8250e8a)))) (q (q (q (w 0x18cc42641a585d6 0xb0614f82eb0382 0x352025c2170095 0xe840cf40d58a2a) (w 0x35628780d4833f 0x1cbc10785111681 0x8f21c8c1e303ee 0x35423383978a22)) (q (w 0xb3414c81048753 0xe42082c7430082 0x10fc1d48105040a 0x1cdc3a280d50e76) (w 0x58c4558703033e 0x1cc43a08743104a 0x1cfa082c9170e72 0x35402081050622))) (q (q (w 0x1d0441288ab02c6 0x42435d8586820b 0x251a0cfc0410942 0xa9c4254205828a) (w 0x1cfc0a289e7040a 0x12c3998105033e 0x1d1448b87390e62 0x35439d8ab30e2e)) (q (w 0x209445581630e86 0x1cda025c03b0e82 0x1041fe840f0536 0x35439d89170e72) (w 0x2762082c04b0e82 0x1cdc0f480f91452 0x168439e855d130a 0x170408486cd11e6))))) (q (q (q (q (w 0x7a20cfc0410e7e 0x10439b80730646 0x145c11e42058e62 0x1cbc0ad8205081e) (w 0xa6413b86290a32 0x12c01d8731033e 0x19cc0d38733087e 0x424366874106aa)) (q (w 0x5cc2ed89170e72 0x1d1439f85c10082 0x1c5c06a873b104a 0x193417b42059566) (w 0x60c4c2873703d2 0x4bc11084d10aba 0xa64102873d0266 0x22b40d38733033e))) (q (q (w 0x19cc36685db11ae 0xd540848173031a 0x10fc020873f0b82 0x20943a289170e72) (w 0x1cec3a08ab30e2e 0x2ca097c04b01aa 0x1ce439b83a10a22 0x1d0448b843f072e)) (q (w 0x1434097810501aa 0x203411e4105825e 0xcac399419f881e 0x67c39b83a10582) (w 0x1ce421f8105004a 0x1c5c4128745122e 0x12c3a080d51566 0x416097803b0e62)))) (q (q (q (w 0x16342b889ad0a79 0x4bc12e89c2825f 0x1fbc16b835904c2 0x11a4233850d0902) (w 0x41406a8825122e 0x143424089c2825f 0x67c082891705aa 0x4bc46c80d5025e)) (q (w 0x27c14c8ac0833f 0x27e020855d0ae2 0x27c0cf87bd0cb5 0xe3c3a2843f025e) (w 0x27e082853f104a 0x14440008b8517b9 0x1cca097c105122e 0x1604126819f81da))) (q (q (w 0xe3c04f812f07a6 0x20943a289170e72 0x41429f8ab30e2e 0x12942fe82a0813f) (w 0x1cdc30d8a5b08fe 0x1cc429f87350002 0x146439785170076 0x157411085a10e7a)) (q (w 0x2acc38b8917087e 0x42436680d50e76 0x1cfc2e081950fb6 0x27c02088250e8a) (w 0x11dc219412f820a 0x56c43884950e86 0x41c3324205849e 0x814398819f0bde)))))) (q (q (q (q (q (w 0x1c5c48b8739038a 0x1f6c06a873b1566 0x1d1439f85c1032a 0x4bc04f8041104a) (w 0x60c1ba4107820a 0x3e425082950386 0x147c08987430e5e 0x244c3988001130a)) (q (w 0x259414c89c3073a 0x120447987ef0aa6 0x35439d843f0e7a 0x5cc41b81090d9a) (w 0x4bc02081950fb6 0x245c39c80ed0e66 0x1cfc2e08ab30e2e 0x41404f88250e8a))) (q (q (w 0x1cdc0928106813f 0x145c28c80010e5e 0x41406a8917013e 0x3562508c18813f) (w 0x41609382810e85 0x115c00089ff0961 0x842083c8250896 0x16d2089c06903da)) (q (w 0x114c5e4412f92ea 0x2e243a0419f88ae 0x1cda102c1b70376 0xabc2ef42119402) (w 0x1c743aa83a10202 0x16ba110c7790eca 0x9360db81bb0b1a 0xe0c0348515038d)))) (q (q (q (w 0x194c35785df0dda 0xe840e086710cde 0x2a3c38841c78e5e 0x1ce408081c70eba) (w 0x85c45985de838f 0x1c0439087190192 0x1a43bb40498092 0x177c3ac875d0dda)) (q (w 0x19c433786530d5e 0x1bca0e0c3a10382 0x1e4c3ab8b950712 0x71c1b081c10f2e) (w 0x1574024836b0442 0xb2c13d872f0b26 0x116c21f81e304ee 0xec1268acb0896))) (q (q (w 0x1260f981f904ca 0x69639c81a50e61 0x8120e0c85f0231 0x6bc39940498092) (w 0x12639b80490076 0x209418282cb08e5 0x6ec5c480491402 0x2b2c2258453036e)) (q (w 0x115c04281068093 0x5440008b58810b 0xc5c00c816e820f 0x146c17488f702f6) (w 0x6ec0a68825020e 0x51423481f90896 0x2b2c02481fb010a 0xc840a74019836e))))) (q (q (q (q (w 0x41e2738b50810b 0x86a0a7c56d1285 0x27cc17b416f8312 0x1d0439c873d065a) (w 0x213446385de82f7 0x5c20dbc8ad1036 0x89403b41bb824e 0x3ca0e3c293052a)) (q (w 0x1732035c18700d6 0xd1c26740cb8196 0x91c44141878682 0x1db423c876a840b) (w 0x8861d789f48437 0x245a123c7f51551 0xca4102424d81f6 0x9761538a60840b))) (q (q (w 0x1d1213dc2a71585 0x22ac15a4137826e 0x237c549846e8527 0x1cec11487388537) (w 0xa8633381228453 0xabe55f83730015 0x2422160cbab0045 0x1f4423742d5933a)) (q (w 0x29e40a442e988e2 0x291c4ec42f7855a 0xc46487856d08ae 0xc5e3a281c30e7d) (w 0xda2043c0871301 0x253c487413f827e 0x60429e432388de 0x30820c0c1bf037a)))) (q (q (q (w 0x245a038c071122e 0x6f6423844911a6 0xba2194c40106dd 0xec1c5432b828a) (w 0x60c0f043418322 0xd660a28c10868f 0x152a1b4c5970a8d 0x17143058213073e)) (q (w 0x13d434c86950d2e 0x4c0d581750a4e 0x7641018301006e 0x1f6c0b9883705c2) (w 0xd140c688ad032a 0x40a0d5c47905fa 0x157c17f42138076 0x2ebc1d38086868b))) (q (q (w 0x21921b7c8ed08da 0x245a0cfc205033e 0x116c237437388be 0xe261de8b9c86eb) (w 0x28e44c485a70729 0xec4e688ef00da 0x9c4403829480db 0x29fc47b80db14aa)) (q (w 0xec0008b89029e 0x20a7c44b055a 0x2dc406d437386e6 0x200c52f8480871f) (w 0xec0cf856d145a 0x139446a439184e2 0xa6446785af072f 0xc8423081d10ce2))))))))) (q (q (q (q (q (q (q (q (w 0x2bec3a041d18312 0x3f607e83568643 0x147c39d81050e69 0xd5c2b6851d0a26) (w 0x144c15685191016 0x2bc16941058076 0x51443e40af9106 0x64449a80af073f)) (q (w 0xb3401d88a5020a 0x15d45c540af855a 0x7d40f9815304f6 0x2be15680af03ee) (w 0x9a40cd851301f9 0x2bc156803b0006 0xc0c8838a8007 0x33a001c03b015e))) (q (q (w 0xc419b82d90382 0x112c21f80f914aa 0xcdc33382c4815f 0x1c2a480310d66) (w 0x2bc4288b7b0412 0x112c03987390742 0x163413b8141028e 0x1dc2ae89cd16b2)) (q (w 0x1d041c58805036a 0x544156803b0e6e 0x15b443e4031829a 0x1d0a057c03b100a) (w 0x1d0c20080cf8376 0x1cdc2ae856d0e06 0xb4c0cf848081fb 0x213c23380fd0206)))) (q (q (q (w 0xe8c1dc80030076 0xc405782ad15a2 0xb340d7892681fb 0x40e0a882ad0076) (w 0xab401d888310f9 0xc408180fd020b 0x3f4045834c81fb 0x40c082844b025a)) (q (w 0xab405789350522 0xc3c04e408b8062 0x38c1ac882512be 0x116c2258ad114aa) (w 0x5140e3882700ee 0xc40a882ad0076 0x99443e403186da 0xc601d80310116))) (q (q (w 0x4a439d408b93b2 0x1cc439f8743024e 0x1cdc397884f0e06 0x27601d808b0006) (w 0x189c3338c2301b1 0x1cec200815b04ae 0x1cc38187311802 0xc39b872f109e)) (q (w 0xe04e803b0062 0x27638880c90eb9 0x1e62057c50f0005 0x4641d0870b0802) (w 0xb1c06740d981b2 0xc415683570aba 0x145402080af0116 0xe018880b0006))))) (q (q (q (q (w 0xc622a89291201 0x22e14e81111455 0x112c28883430539 0x8140a78824815f) (w 0x9dc192840f10fe 0xec1568003003a 0x11e023873c819f 0x54c08184110031)) (q (w 0xb34134822502f2 0x11c15680030486 0x28aa00cc1830076 0x144424086010002) (w 0x23413d850f0b02 0x11c0258a2a808f 0x103c2068407011a 0x54a023c0190306))) (q (q (w 0x2344f38b6504c2 0x21742f4404b88ca 0x3e4177802908c2 0x1cb419f851b0dfe) (w 0x243c5b989350192 0x1c543cd89010a1e 0xff401d876302a6 0x9d420f8465087e)) (q (w 0x38c2e083d481c7 0x12c39b873d0316 0x38e0c18019008e 0xa412b882b0bcd) (w 0x1be404e805100aa 0xec2dc875d0e22 0x62c19f84590dce 0x107c39b83fd0e7a)))) (q (q (q (w 0x60c00c80470096 0x106c1e782d71536 0x2d3c0c180190096 0x106c48b801901c6) (w 0xa60c180190096 0xaa41a9853d0271 0x11942c88029059a 0x9c40c180190096)) (q (w 0xa600c81830096 0x218c3d2806901a1 0x3443d1404b86fe 0x12c2df8783182e) (w 0x2c433687410146 0xdfc1cc83c91576 0x14442388a23125e 0x54c28782730902))) (q (q (w 0xff4046852313ce 0x2cbc02a404b8e6e 0x2f412981350c4e 0xcfc1488ad10412) (w 0x1c4437c809d00a3 0xec2dc82d70eba 0x243c064805080ab 0x17043b187150dfe)) (q (w 0x2dcc16681b900aa 0x9d45af81530552 0x12c20f841b082e 0xff439e818b0b72) (w 0x11c39b802916ca 0xa60c180190076 0x452023c3770f09 0x1d041d0804700d2)))))) (q (q (q (q (q (w 0x10fc05880a30fde 0xdfc1cc833d1252 0x143c240847308de 0x54a023c80d04ea) (w 0x60c02389e716ca 0x11e01480190e7a 0x2044028c50f0479 0x2034023873708de)) (q (w 0xa600c80430052 0x26dc3b283fd1019 0x189c3ed86670c36 0x16e406482570c4a) (w 0x1c12023c15b0312 0x6f43b4804704ee 0x6243b5811d00ea 0x20442888050808f))) (q (q (w 0x11c39b840f1456 0x1dbc03a850f0436 0xb6c5e3811d0b82 0x62401d80190052) (w 0x33c02140198e7a 0x62439981270306 0x45d740298e7a 0x14f427e8909071a)) (q (w 0x14445c28a031252 0x2d94134827902fe 0x940a2803b0596 0x1ccc0b18003055a) (w 0x62400c8029004a 0x263a00cc1830e7a 0x1d82014c20103f6 0x58a023c7630b7e)))) (q (q (q (w 0xa40214051804a 0xdc4138823080ab 0x15401481270076 0x2761818064811b) (w 0x49c1b88277081e 0x2340018a95048a 0xa602a80290076 0xec11882b11475)) (q (w 0x2fc431e4055847e 0x8cc18180550006 0x15611f803b0462 0x119c40380cf0721) (w 0x23613a88831712 0x56c44e40a3824e 0x1cc4058c5b90e76 0x28c28785111682))) (q (q (w 0xb3411f814700aa 0x82400c81c50076 0x9402140558052 0x15401482cd02c6) (w 0x15613a81268053 0x90402182b902a6 0x2a9411840a38052 0x90401d80750a7e)) (q (w 0x2f60b180a30052 0x10e2023c03b008d 0xedc34840cf8896 0x1ccc13f8631082a) (w 0x28c14c82090e62 0xec01482ad0032 0x73c12840d1817a 0x38e01d87310b72))))) (q (q (q (q (w 0xeec07ec15b0d21 0x9fc317881301c6 0x824398873d0e66 0xab400c80a30532) (w 0x34405e803b0052 0x28e15c89d88053 0x9fc317881305cd 0x1d0205ec15b042e)) (q (w 0x6402380bd16c6 0x11e24384810052 0x1d5c06b85110ea9 0x1d8c15981bd0e32) (w 0x1d413a873d017a 0xa6400c803b008e 0x2a9439980478592 0x16fc3d140bd82c6))) (q (q (w 0xa9c4b3850f0f4a 0x9441c40d18552 0xadc4d1853c81c7 0x21439184e506fe) (w 0x1dec03480d711aa 0x194c46780e30a22 0x85c3c9827f0c62 0x1dac3ac879d037a)) (q (w 0x1d428787a50dea 0xa6400c803b004a 0x1d60b180bd01a2 0x202428780470f49) (w 0x28ac0258474817b 0x12e0a68261057e 0x54c13c8071012d 0x54a04bc03b0096)))) (q (q (q (w 0x25c13b82750302 0xe640a38839017a 0x51c41c409780ea 0x143c13b84c2817b) (w 0x60404c853d062a 0xe640a38153037e 0x12a04cc075017a 0x2f41cc814704ea)) (q (w 0x1dca025c09900ea 0x16fc13a87a3008e 0xaac04c850f012e 0x14416640478096) (w 0x295c1334047808e 0x58c07a80468097 0x14615686a4808f 0x9e203ac8bd0d49))) (q (q (w 0x25e01d82cd028a 0x2a244d68a8904ca 0x1cc287825a8133 0x155c1ce892906b2) (w 0x250422980010e6e 0xa401d8575016e 0x54c023896306c2 0x11c04c84ff09fa)) (q (w 0x2de53b80468133 0x2f6023824b0b61 0x11c17581d10e79 0x7c43c940d192c6) (w 0xec06887570f2a 0x1a9439940d189ca 0x116c2d2850f01a2 0x71405e843f0896))))))) (q (q (q (q (q (q (w 0x2dc02384ff0052 0x1ce205bc0990e82 0x262c2be405b80b6 0x11c1328ab90b5e) (w 0x11c3238099016e 0x24a425e853c8133 0x8042298353104a 0x11c205bc0470132)) (q (w 0x2f603485d117b2 0x206c39983790505 0x12c0ec40d18c1e 0xa6400c85b901a2) (w 0xab415d80bd0a1e 0x12e4b18047016e 0x3e4060843100e5 0x204c3a0828304ae))) (q (q (w 0x183c30882171036 0x1ccc07e81d90776 0xec2dc87310e7a 0x51415682990032) (w 0x2dc02580af017a 0x1ce2023c963008e 0x24a457d853d072e 0x1d0412b88a100e6)) (q (w 0x184410b88d71026 0x2d040ec80b10c1e 0x1cec0bf814702b6 0x143c5c28273059a) (w 0x1cc439e86a50e66 0x2640a68201008e 0xec2dc896306c2 0x11e0148019038a)))) (q (q (q (w 0xbdc482404b80aa 0x15600188510292 0x201443e8bf70b1e 0xec12186a5036a) (w 0xc140104099803a 0x2624290826d13d6 0x1634242846d103a 0x25c04682cf0b1e)) (q (w 0x112c4a085b30496 0x206c13e4021859a 0x754046860f0e82 0x3fc38b8101064a) (w 0x1ccc39c8731024e 0x5140a380990042 0x71401d85b9003a 0xb3402380290032))) (q (q (w 0x289c12140218096 0x16cc1a78b26812f 0xbac39c844b0876 0xdc43a040b781f2) (w 0xa143988127042e 0x1ccc00e803b016e 0x754307881b008e 0x25c00c85b903c6)) (q (w 0x860e280290042 0x8404bc0470085 0x11dc2a18ae68043 0x28c04b40b7873a) (w 0x11c09340218042 0x10a010c021012f 0x10a051cb4106d6 0x12c04b8047070a))))) (q (q (q (q (w 0x28e08f80a28097 0x1cc407f831f0e65 0x640e2803b0132 0x120442b82b904ee) (w 0x28c0a38b410a36 0x25c02580430052 0x12200cc0470042 0x303c103812f1506)) (q (w 0xe42010c2cb02f2 0xc8a014c8831506 0x11e0a38a851396 0x259a024c575162d) (w 0x7140218047120e 0xae401082cc8097 0x10c02381c50096 0x62010c0190a1a))) (q (q (w 0x404e404b8a2a 0x145c036844b00aa 0xec001840f04e2 0x6401080250282) (w 0x2c40c188e880db 0x29c23685a5019e 0x21c16885930012 0x18f44c082c3173a)) (q (w 0x6428b8b410076 0x10c0368733042e 0x840a380250096 0x2c2043c40f0e82) (w 0xce42d2805d0306 0xc24004846d0b26 0x28041c482d113fe 0x85c5a0803b054a)))) (q (q (q (w 0x297428b87410e66 0x1b40148087081e 0x9402580430032 0x1fe202ec021028e) (w 0x136416b843b071e 0xec44c385b309ee 0x2974043805d0896 0xa40a0803b081e)) (q (w 0x12c021801900da 0x2782025c021004a 0x13e44ec405d8896 0x692043c0190b66) (w 0x1cc02e8087087e 0xa43a0804b0e6e 0x1b439981410076 0x8400c80250086))) (q (q (w 0xec39880210592 0x6608d80188043 0xe7415040218042 0xa621f81b6804b) (w 0x6601082770031 0x643978513024d 0x9c4132808c8043 0x6456b404b8042)) (q (w 0x243c2c78b6e80bb 0x5ec184821080db 0x25042c985d706f2 0xd0439982170282) (w 0xec398804b0e82 0x1b452e873b00ba 0x147401082651082 0x1342043c0190e5e)))))) (q (q (q (q (q (w 0x55c2928061068e 0x1cc1fc82d9091e 0x2a040af81550182 0x18a432987db119e) (w 0x15742a386b50d62 0x1cec23c806d010e 0x9dc02e851d0e6a 0x84132873f03e6)) (q (w 0x1ccc10b8bd90e7a 0x1cc402587410682 0xec00c872f1082 0x9d419281528097) (w 0x1464025802104ca 0x9d432380190e5e 0x1cbc28980430042 0xe0c08940198032))) (q (q (w 0x10e53787408043 0x216a025cb8f013d 0x640c9405d813e 0x1bc03481c880db) (w 0x1be3fa874080d3 0x8ca043c53f0909 0x14fc1de408d8a7e 0x2661d58740812f)) (q (w 0x1d0204ec3b50e81 0x15443a040a38766 0x2c600c852a814f 0x210a05ec53f0905) (w 0x26843a040d18a7e 0x38e00c816a81af 0x234207ac01902d9 0x6408440fd8a7e)))) (q (q (q (w 0x41600c81708207 0x5da084c01902e5 0x640c641118032 0x45600c81948227) (w 0x1d0208dc0190345 0x640d3411d8fde 0x49e00c81ac823f 0x1d02094c0190475)) (q (w 0x640d8412d949a 0x4d657f8740825f 0x1d0209ccafd0e81 0x14fc50c4149959a) (w 0x53e29f8a7c829b 0x1d02048c0190121 0x215c3a041559592 0x58e492874082af))) (q (q (w 0x1d02040c0810e81 0x14fc5ac416b8c02 0x3a629f80e882db 0x7920b8c4310e81) (w 0x640f341738032 0x5e6441874082ef 0x83a0bdc0190405 0x6410e417f8032)) (q (w 0x62e00c822a8303 0x1d020c6c3c50e81 0x14fc45e4193864e 0x66e29f8bb8832b) (w 0x2ab20cfc0190471 0x14fc00641a38032 0x6e29f801a801b 0x39a02cc0590e81))))) (q (q (q (q (w 0xffc3a040e78a7e 0x60008740834b 0x1d02079c01901e5 0x6cc3a0410d821a) (w 0x14e0298740834f 0x1d020d6c53f142d 0x64059404d809a 0x1d0400c80ec8167)) (q (w 0x6be00c81e881db 0x9b20d8c53f145d 0x14fc43f41b38a7e 0x6e61698740836f) (w 0x2baa0ddc8650e81 0xc6c3a041bf8a7e 0x2d600c80b48383 0xbf20e3c0190491))) (q (q (w 0x6417a41c98032 0x74629f832c839f 0xe520eac019065d 0x641b141e58a7e) (w 0x57629f815c83cf 0x59a0f4c53f06bd 0x14fc1c541678032 0x7ce29f835083e3)) (q (w 0x1d020c7c53f031d 0xaf43a0404f809e 0x7de00c828083eb 0x29206ac01901a9) (w 0x6415a40a58032 0x806116874083f7 0x1d02035c01900d5 0x9ec3a0420384ba)))) (q (q (q (w 0x5be00c816e840f 0x1d02107c0190525 0x91c3a04205840a 0x86e49e87408423) (w 0x1d0210ec53f0605 0xb043a042259006 0x23e04787408457 0x1d02116c3110e81)) (q (w 0x14fc1a042218442 0x6600c81aa8463 0x1d020d5c36f0e81 0xe443a0423386e6) (w 0x1d629f80748473 0x216a024c0490e81 0x2f7c04b423b849a 0x8f623c8be8812f))) (q (q (w 0x5560aa88530529 0xa0a120cc0916ed 0x404220829f02e6 0x45423c86c48203) (w 0x1043bd877d02e7 0x73c0e684d0848f 0x7360208115119e 0x1b20e7c041039d)) (q (w 0x2fc5e142498082 0xb82126c73b0e7a 0x85c05242538942 0x96e104802a814b) (w 0x11ba069c0d300ad 0xa6c090425d9656 0x107455941218282 0x16cc27b895e84c3)))))))) (q (q (q (q (q (q (q (w 0xaec186801d124e 0xe7a133c45b0282 0x93e127886b04ca 0x5c2134c5170001) (w 0x4d419081a50152 0x5c62ae825a826b 0x5ca068c58f01a1 0xbcc036425b89ce)) (q (w 0x18a4060804480db 0xec398873b0212 0x3fc0bf40458082 0x18403c88890e5e) (w 0x11628d804480f3 0xcac23983cb022d 0x8245ae4117828a 0x7860f0872e84db))) (q (q (w 0x1cbc5a080ff1635 0x4240348af084f3 0x32412b406982f6 0x9f602282f084f7) (w 0x152a084c0410211 0x13a075c48f01d6 0x442027cc0905aa 0x137407e41118082)) (q (w 0x40e02081028503 0x9ee020815b04f5 0x4ec12e826105d1 0x12c422b84708277) (w 0x76602081d884c3 0x94212bc04104ad 0x10412c42518082 0x5a6020816884b3)))) (q (q (q (w 0x3d2071c04101c5 0x10408240f58082 0x44e0208112820b 0x70a08ac0410229) (w 0x10404841c38082 0x74e02081d28123 0x87a0bdc04102f5 0x1040c5421f8082)) (q (w 0x67e020819e8317 0x71a0d7c041035d 0x10417f41c78082 0x72602081c88507) (w 0x752142c04106a9 0x1040b341d58082 0x32e02080ca82cf 0x62149c041062d))) (q (q (w 0x1041a240198082 0x1a60208068852b 0x1b212dc04104b5 0x1040b9406d8082) (w 0x4140b880e28083 0x34612580d082e3 0x211a0b9c26506f5 0xab403a40318062)) (q (w 0x2861bf80a080eb 0x1b2125c8f7122d 0xd6439b82d900e6 0x2084224824b06fa) (w 0x10f421d839d008a 0xd62125c03b0666 0xa6e19588210892 0x144439880790e75))))) (q (q (q (q (w 0x92c28d803b0012 0xb94007835c80f3 0x1cdc2e5820b0cb2 0x8540d4866703d6) (w 0x3cc0bd8135046e 0x29408d816f0492 0x1ccc39f818902b6 0x108c398873d0e76)) (q (w 0xd428b85110902 0x3e428f872f0076 0x3e28d8079021e 0x4d201acc090871) (w 0x282c43840798402 0x150415040a5843e 0x32408280e30492 0x38e00c80408193))) (q (q (w 0x253a08dc8130221 0x5ee2068909013e 0x5ec23780f1013d 0x8cc08b883282f7) (w 0x45e208847308de 0x56c05280c104ad 0x1cf414a8744814b 0x7ae107873e8353)) (q (w 0x27c022c04511ed 0x8560c48ba68417 0x2420edc4f703b5 0x1cba008c0110026) (w 0x12dc22740138322 0x2da0c8c2050376 0x56c30d82590412 0x9240128170816f)))) (q (q (q (w 0x6ee1b3895c804b 0x8de104839d15cd 0x132125c9c508fd 0x13622384490fba) (w 0x2bc0ae89590185 0x23c06140af8896 0x13400a81a6811f 0x734123401584fa)) (q (w 0x61c27480b0809b 0x576225804e8187 0xae1ce855d0055 0x61e3d182ed0f31) (w 0x69e0ed84090409 0x6420e6c4131469 0x4b41474191825a 0x16b2096cc090cba))) (q (q (w 0x15741ce897f1496 0x245a0edc5470a96 0x3c60a3846f01e2 0xfe41f980a301b5) (w 0x81620e891681b7 0x1e0a038c14500e1 0x504515403d807a 0x23ac48b8b32848f)) (q (w 0x3c4458832284fb 0x11c449c839a851f 0x116c0fa8266852b 0x1a1c03341f58076) (w 0x11c414a83fd0696 0x11e41b4426788de 0x18d214ec73b049a 0x93423c815b0032)))))) (q (q (q (q (q (w 0x235c08886830e76 0x5dc14e81890226 0x235c08886af042e 0x62c39740198226) (w 0x33405b806c82ef 0x186c03580cb0496 0x18a4263815b05be 0x1ae08886830212)) (q (w 0x32e13d85d90651 0x5c397831313b1 0x202c0fb40cd8dd6 0xec39a87430e76) (w 0x24740dc418984ca 0x645d3424b82ae 0x208c1fe819e8033 0x78c4e98130833f))) (q (q (w 0x7a40f3873906ea 0x1cfc2508307031e 0x274c01c41318e86 0x158c0ad815903c6) (w 0x5ec0fd82e703ce 0x18a42ed813103ee 0x4bc084869d0d76 0x131c399803b042e)) (q (w 0x1cec250819f0e6a 0x2efa01cc7430e7e 0x1bac08b87370042 0x2e6a097c73b060e) (w 0x7dc10f815d04d2 0x1cd401c812f0076 0x1cfc39d84a1033e 0x14640bb40398e86)))) (q (q (q (w 0xe45ec85170e6a 0x1d0c39f873b0942 0x29a4275803e8073 0x1cdc130837f0162) (w 0x151c11485610ac6 0x2bc0ac898d0186 0x1ccc12980bf042e 0x40c34e873d0942)) (q (w 0x235c08886af0d06 0x1cba01fc73b0226 0xc1c375818b0256 0x8cc5cd40b18e6a) (w 0x2c40fb8261043e 0x128401f819f0e6a 0x3aa01fc03b0e76 0x2fc10b815f0182))) (q (q (w 0x1abc34181090c52 0x8bc5ae40b18222 0x2c4024810d0146 0xff416e855d0e6e) (w 0xfc0a2821f03f6 0xe424081030d76 0x1cfc39d87430942 0x11ba01cc03b0e66)) (q (w 0x23a00fc44b003e 0x99c39b403f815e 0x112c023836b003e 0xcc400782ae803f) (w 0x3fc5a0817e801f 0x3c047cbbf0093 0x11c225801f0282 0x3e39d82490cce))))) (q (q (q (q (w 0x11c39d836b011d 0x103c02280ba803f 0xa601481ae808b 0x1cdc014822d0471) (w 0xa4022808e8053 0x1ce400f814106f2 0x1cec0238113001e 0x85c0ed400f8e66)) (q (w 0x112c0b9824b017e 0xa200fc7330076 0x44c090804506f2 0x1cec00f87390e66) (w 0x3c24081110d5e 0x8e405580968053 0xb6420783f907e6 0xe0c0ea867d0e6e))) (q (q (w 0x7c39c80290e6a 0x1cec39e80470dd6 0x92432a84810e7e 0x3e00781110d5e) (w 0x1aec0f5401f8072 0x11340c940298206 0x2efa022c04f031a 0x128404bc73714b6)) (q (w 0x1cd439f873b0e86 0x11dc23380888147 0x4d40278c09008a 0xec01485170146) (w 0x1d140eb87db0e86 0x11639f873b0e66 0x1cbc38b813f0091 0x25c027c51901da)))) (q (q (q (w 0x1ce401485170e6a 0x75c25087db008a 0x1cfc39d87450e86 0x11600f80298e66) (w 0x1ccc39d80bf1521 0x25e08886af0113 0x1cc16e81ef00c5 0x247c19586eb0e06)) (q (w 0x68c0b0843f088a 0x2da41bf807b0e2e 0x1cf409984a1020e 0x1cfc39d87450e86) (w 0x1a7412485ed0e66 0x4d439b81030d9a 0x1ee240803b012e 0x87a04bc2050655))) (q (q (w 0x1c5c0a0825d07fa 0x1d0c39e87390202 0x1ccc39f873b0e8a 0x4242ed82490ce6) (w 0x1ee03d81030d9a 0x27c0bd841d03ed 0xe0c23884730dd6 0x1284149837f17b6)) (q (w 0x1cec3a1873d0e6a 0x1ec051c03b0e7e 0x23a022c01f008a 0x23a03dc73b051e) (w 0x1cec08f8717066a 0x2ae03d87390e8a 0x146439b806b0e5d 0x1ec39c80ab009e))))))) (w 0x19cc39985170e6a 0x4242ed8745050a 0x1cfc39d81030d9a 0x9f))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,16980295867),(6,846820507706404471567714803734),(7,9335174029561080266807),(8,517972787932028935),(9,102815948431406),(10,1040451924875927666),(11,37783101309046414865981457),(12,72846414743899047241146423),(13,981902925864427635),(14,16980459677),(15,1139542662556631095),(16,34155954825249060334985233),(17,118761685926023),(18,4464625524579582271510),(20,76171477301775316565835831),(21,97864387543123),(22,1058466323049701515),(24,136905372205213),(25,62870636630567371377090700),(26,990912328974418034),(28,9335169525961452896311),(29,183),(30,9150512885652033036366),(31,1139539363283722400),(32,517973337956999210),(33,842266599142613106),(34,1117024664419778615),(35,16980582545),(36,8855364976075572961327),(37,138553297944732),(38,579425459663894030720105799722),(39,623997044287598296964621664311),(40,9335106446426121814188),(41,6936818041063652671602),(42,9335034404775606501532),(43,1892398),(44,968388832742522994),(45,104580717454789898616406075),(46,13423026321),(49,5679292591859628260814357327429649),(50,7969961829223347151000),(51,12618608887587232473170),(52,69520835506133846121111594),(54,47834259308566),(55,842271545871089778),(56,16175030425),(57,117659959230487),(58,76473450475213952392740979),(59,103366174007456),(60,8338914727844826472562),(64,986407080079450226),(65,1859630),(66,12322906976431257542670),(67,15705333875),(68,916151800548456154392421097527),(69,139104395911328),(70,819754100241612915),(71,8855495614552379023415),(72,517972787932479526),(73,435806883542358030672054009992),(75,120411087560857),(76,120410819158130),(77,990912320115400731),(78,120410684416114),(79,1810632),(80,941321049181347888),(81,9298276037814302589134),(82,886458767811997359968151330863),(83,134704335839346),(87,1139539363283337331),(89,1053962173397303378),(90,303),(91,7261870192064704909931283600498710),(92,940945656935814670477473579088),(94,15436898419),(95,128650578813027),(98,108208011521560239842902054),(99,129205167022126),(100,4464630028179209642009),(101,36573806464473370882072601),(102,5050716179577488902430339757629499),(103,139102919475354),(104,16443449459),(105,896338408520893047877065629755),(106,299615645461887276137289482254),(107,9298276030116244635762),(108,846825948315481241548315213846),(109,65289927250954462520459378),(110,1053963273782313099),(111,117659959230615),(112,109417084915129649931706447),(113,307043890308155370335036063782),(114,1892430),(115,1139547057247461491),(116,626472622134709627167352127603),(119,8486466127797655748697),(120,14698610833),(121,463901001343385614),(122,47832447205401),(123,13872514559911175839769),(125,13490135185),(126,9335169523761758765171),(127,131951059410991),(128,940939013525403961419945697309),(129,413),(130,8121122904),(132,432),(133,128657490829387),(136,420),(137,416),(138,424),(139,118208238657650),(140,1540278906820018198),(141,311),(142,124259646742642),(144,16711803037),(145,1540279456911474710),(146,126457662332999),(147,4612172457219889520669),(148,7707625170669437038695704552898632),(150,76473745605122327905419378),(153,131957099831405),(154,8338914727845095194738),(155,111834936590378910347878450),(156,1017933926738862194),(157,13892821145),(161,113648177709828271225340010),(164,1121520564580032626),(165,1558295504352788506),(166,6899902032168378056819),(167,6899902034917157068915),(170,6936818041062712983666),(171,1139547610090455154),(174,1139539913039601778),(177,134152365400178),(178,1504246261309063238),(179,4169428079254035374094),(180,68727597850712),(181,1099002568590942322),(182,9335169523759611019379),(183,481918149437284378),(184,7748177509190992322582),(188,1139547609687883890),(189,14429716625),(191,463901001410535438),(192,517946946456313882),(195,6937198172229634782358807857717270),(196,9335137995265429586092),(200,9335174024612539981938),(202,139104395567219),(205,7505115550093174195750185911320626),(209,14020088505352482938909),(210,124255217016946),(211,9335174026811630346354),(212,9298212921990590636092),(213,8892366592403075424370),(214,851280397144834163),(216,579422134970316159343226077299),(217,626468390119487666072776704115),(219,6936818044912748806259),(220,1139547610090717298),(221,896306371543924375888534757391),(222,136905372688544),(223,1103481976277581939),(224,1053963273781780594),(225,563012083009781840),(227,463919145969901590),(228,58830449360938),(230,75264192600716640523985070),(231,486447589735653418),(232,104580717454789895864901658),(233,4612194984014454849553),(236,1360112928808026126),(240,792727004046802990),(242,72544293987523164351414387),(248,9334894774494520754291),(249,8080637785666051260531),(250,139104865198194),(251,7896026202250874249295),(253,1693489814769139825),(254,132503232192657),(256,1017931725836279922),(257,102816485163122),(259,102816485294194),(261,14832820431),(263,13873086586890558005361),(264,71031291772857637833588850),(265,76473708774696121416507544),(266,132498332278827),(269,986407080079573106),(270,950359589014364275),(272,986406525491798130),(274,1099002566376079474),(275,1035942827086372998),(277,76171477238713925323776114),(280,1139513521807401075),(282,846820508149126327687409426454),(283,124252465029171),(285,14698094737),(286,109412029908202684592807978),(288,70730241089747271422132338),(289,139100771729578),(291,132505916858525),(292,428),(295,139104395567159),(296,170427993702438),(297,108203325485551235583762470),(298,9150638968851158327395),(299,170427993604118),(300,1396146124410372118),(301,4612203994514123972650),(303,990912328303599755),(304,139102651023520),(305,15828342356412694454354),(306,16980582641),(309,7342858740676651187795383269417007),(310,134155586125875),(316,91282754872015458261123216),(317,11437445244293988343833),(318,1121516717631668384),(319,1414163272303001642),(320,626472621396740794924316057715),(321,563013732679901244),(327,136903895810193),(329,1135039054674198608),(330,8855428060561995464848),(333,14698537113),(337,563016481593065532),(345,12684951709),(372,120960171901081),(380,16174522521),(381,102815746990234),(400,1017933926738837618),(401,136903962919057),(410,136899936362641),(420,198465338834984),(427,9335151511563211866284),(434,120410617741466),(444,119857236893723),(448,1540347076943732758),(451,9187559539076595622088),(457,14228791441),(522,3481903),(551,139103053766856),(632,12081045550),(744,132505177284623),(749,3547451),(758,3514649),(788,3547447),(794,13208332681418425950255),(796,136355885244595),(810,3514703),(817,3449175),(819,3514711),(822,8634067138824709456076),(825,3514715),(830,12322906976431257542726),(833,3449191),(855,3449203),(1005,3481959),(1006,121510733488343),(1027,130304208887976),(1033,3449143),(1051,3547439),(1059,136905372696736),(1064,139100771729562),(1065,842269349062525062),(1093,1693419988130340967),(1098,12550840474),(1107,1918659564040838266886),(1108,32340684347767820887670790),(1109,138555109056627),(1126,990912328639144083),(1127,3481963),(1131,3416427),(1141,120411020452000),(1143,139104597278907),(1150,118211594215559),(1156,14564384972),(1169,1135043461982617789),(1178,102815948423322),(1180,14765596832),(1198,13356005721448725102666),(1201,1974350),(1203,16711581868),(1215,9335151511563212128460),(1219,136903963369680),(1220,15906570445),(1226,79170139185167),(1240,102816283861146),(1244,1396211548909133874),(1254,139104060407995),(1260,2039980),(1267,132503701921952),(1289,139100771664026),(1300,129205167038618),(1317,130306826453197),(1322,119857237680263),(1329,13651153627726985224245),(1334,13208413748962376736809),(1341,108203104088588605979025455),(1355,12685107368),(1371,102816485294234),(1384,103366643761299),(1387,1695790),(1395,124258908258418),(1403,8486470663288824971398),(1419,1139544862251368629),(1420,15975961310911032246286),(1424,8670987648569556943002),(1440,113259361722383),(1444,129207314784410),(1453,6774938895399978805198602399047727),(1459,9335151508261589835914),(1465,102815948341393),(1467,8634062630277010899082),(1480,1135026966354985116),(1486,7969961829223346929810),(1487,1892458),(1488,868454),(1491,1974318),(1496,134155586912370),(1503,1925166),(1516,1318928),(1517,88518270001231),(1531,139104060399803),(1538,76473561182727483963441355),(1540,120410953375858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x13c0a38517011d 0x7e4019404f8e76 0x1174138835b02a6 0x9d45c883870726) (w 0xce13b83350646 0x1ce421f893904f9 0x48438b81010346 0xf1c039806280d7)) (q (w 0x1c5c19f83fd081e 0xacc14a846f0506 0xb3413a843f0532 0xe0c0f181ef0172) (w 0x1cfc01d86eb03a6 0x16a031c7350e06 0xcd4191828f087e 0x1cf413b806b00c6))) (q (q (w 0x152a035c7450266 0x85c0c0895d0136 0x235c08886af017e 0x1574112873d0226) (w 0x68c39c8283087e 0x50438b8101053e 0x1d1439e813300d6 0xec399873f0e76)) (q (w 0x92433985ed0902 0x1b3434e81090bb6 0x114027c04f0206 0x22c0c4401f803e) (w 0x1cf400c8732808b 0x52c11b89b88033 0x1ce408583790a26 0x5040fb8019026a)))) (q (q (q (w 0x144439a8045028a 0x92408486730c52 0x93c399873b0e86 0x7c28684810076) (w 0x116286801e8033 0xec038813503ed 0x7dc000824680d7 0x1ce4080871705f2)) (q (w 0x224288873500d6 0x19cc2ed86cd0d5e 0x92408481030222 0x1cec3a287430e7a) (w 0x114240803b0e66 0x27a00cc019003e 0xc442381bd1722 0x85c10a827e8063))) (q (q (w 0xa7c08485db0e7a 0x1163a287330e2e 0x49403680b70e5d 0x4d439b80730a26) (w 0x1ce42888735008a 0x1b3434187170202 0x50433986290bb6 0x4240818111028a)) (q (w 0x1d1439e80310492 0x99401d87330e76 0x64018c50d0902 0xe040b84019803e) (w 0x5a400a873700e6 0x23ac3a283fd012e 0xec1248667007e 0x14740e08278802b))))) (q (q (q (q (w 0x15a00fc0af0896 0x8240154017802e 0x3d40648123020a 0x1cdc039870307fa) (w 0x1bac0bd823b01e2 0x1cd400f8745002e 0x1d0c39f8733002a 0x20dc12486670e7a)) (q (w 0x15a00ac03b0212 0x5ec1bf8085132a 0x92432a873d04c2 0x39a00fc7350e72) (w 0x3d41bc870304de 0x924339821703a2 0x10fc135816e8057 0x147402d83790e5e))) (q (q (w 0x7c39b802b03ea 0x146c39a811311ae 0x92433980150e72 0x1d1200fc7330e7a) (w 0x146c39a801f01a6 0x1cfc39980150e72 0x5608988d70e7a 0x20dc28d851d04f1)) (q (w 0x5600a81470212 0x1cba00fc1c50341 0x77c397402b8332 0x1160e2807c807f) (w 0x1cba02dc1c50a41 0x53c397406b83ba 0x1f60b1872e80f7 0x1cba029c0530e5d)))) (q (q (q (w 0x8c439740898422 0x1d60e280748117 0x1cba028c1c500a1 0x554397408f90a6) (w 0x26e0e281cc812f 0x6204fc1c504f1 0x143401440ab8a36 0x145428680388053)) (q (w 0xe428a80288073 0x99428a800e8053 0xc402740398052 0xa601c80290a2a) (w 0x642878019002a 0xa405a809e802b 0x11c00780570156 0x5c375400f802a))) (q (q (w 0xcd40664019851e 0x1ce408581270e2e 0x4cc39f873d0032 0x5c5ec40198e8a) (w 0x1cd439f87450032 0xa405587330e7a 0x3e00a800f009e 0x54007850f0061)) (q (w 0x2007c03b0e62 0x94200ac1a7025a 0x414314855d04da 0x59c37f40178212) (w 0x12ca00cc7a50f0a 0x82c4c340298692 0xe625b809a8063 0x363bc803d0019)))))) (q (q (q (q (q (w 0xb7c0c380ef0469 0x172006c0d9001a 0x40d5403d81f6 0x13e0df8356808f) (w 0x2dda02ec25b0e89 0x2adc14b807b043a 0x17439d409b801e 0x3a02ec73d0e7e)) (q (w 0x65c007409f8446 0x2be0ce800e8157 0x3a058c0c7001d 0x43c007406f80de) (w 0x2e6146800e816b 0x3a05dc289001d 0xa4400740c38556 0x32614b800e818f))) (q (q (w 0x3a009c013001d 0xab4007402b8056 0x34e154800e819b 0x3a06cc287001d) (w 0x24d400740e78516 0x3b64f3800e81d7 0x3a077ca29001d 0x10c00740f5919a)) (q (w 0x3ee568800e8087 0x3a080c9cd001d 0x5240074107952e 0x1ee03d800e821b) (w 0x3a087ca13001d 0xb40074113912a 0x47e121800e805b 0x3a090cb73001d)))) (q (q (q (w 0x84c007412384be 0x14e029800e824f 0x3a095c1b7001d 0xbec007412d91de) (w 0x4c64d8800e825f 0x3a09ac1e5001d 0x7c4007413f829a 0x526100800e8283)) (q (w 0x3a0a6c203001d 0x2144007414f840e 0x226044800e82ab 0x3a0accbf7001d) (w 0x22c00740038006 0x1d603a800e8117 0x3a02ac055001d 0x23c007405180a2))) (q (q (w 0x3e04b800e811f 0x23c037809d15cd 0xc8405c8240812f 0x1e4115800a813b) (w 0x222c3c140799812 0x23f40f040b98ef6 0x13c405a806f0442 0x5e2037cc09021e)) (q (w 0x3720afc0bb085e 0x302403c8581023a 0x1e8a03cc13902d6 0x27c07440dd84aa) (w 0x8f439c409f81b2 0x47639e87350e76 0x1f606c892300f9 0x13e07d804f018d))))) (q (q (q (q (w 0x2dda063c01313b1 0x366058808f0762 0x36409ccbbf0135 0x262407e40d980f6) (w 0x28a07ec44b0366 0xff407e8161974e 0xe741d6866700ce 0x2c40478b770492)) (q (w 0x2b5c06c873700f6 0x10ea033cad70272 0xe940b0844b0502 0x4fc0588b770362) (w 0x1ec56b8067000e 0x111c04c843880cf 0x1204016808880f7 0x33c3ee802301ae))) (q (q (w 0xb603d8c09006a 0x25fa015c02b012d 0x33c0918639174e 0x2b5c05140358896) (w 0x2c01a8ba70113 0x120401580c90086 0x98a015c067177e 0xd2c236824907fa)) (q (w 0xe74225843b0676 0xb64036403596ee 0x37c039817d004e 0x1ac029873704e6) (w 0x1ec01a807d007e 0x2ddc1ce802d0e6e 0x2b5c5df802b000a 0x301421d402780ce)))) (q (q (q (w 0x5842258ba70b5a 0x2ddc01380c90c72 0x2b5c5df802b000a 0x2e9c04f8154800b) (w 0x9e0098bbf011e 0x16bc272804d0e79 0x1c0aa81ad037e 0x145df8ad7004e)) (q (w 0x60c02e40278306 0x9e2888bbf004e 0x472015c23f0119 0x60c0138115119e) (w 0x222013c005177e 0x2e9c5df8027021e 0x73c0828798804f 0x2e401184e507fa))) (q (q (w 0x157405385b30286 0x2b5c000873f001e 0xc0668155024e 0x2c408186bb0306) (w 0x4c0a6815304e6 0x2c401380050112 0x43c0514005974e 0x2e9c0028ad7177e)) (q (w 0x151408280dc800b 0x292c4c4839d07fa 0xd5c2d9855d026a 0x17408886af0896) (w 0x39c0098183174e 0x233c08e80b1000a 0x60c0588ad7022a 0x22c066804e801f))))))) (q (q (q (q (q (q (w 0x2efc0518bbf001e 0x28a007cba715ae 0x3c04e80138006 0x2d456b8bbf0902) (w 0x1bc03c4023800a 0x4a013c14f0642 0x1204011802715ae 0x19b2009c00f177e)) (q (w 0x2e9c00940239496 0x2ec42ae81fa8027 0x1ce4085814b073a 0x3c5d3873f0e6a) (w 0x1aec12486730902 0x1407c80130206 0x31c002cad7177e 0x3c56b809a801f))) (q (q (w 0x2fc0704013977e 0x2b5c39d87350e72 0x43c5d38115119e 0x4e5df8013001e) (w 0x19f2013c0eb12cd 0x3845ed82930912 0x1cf439a87390e7e 0x45432a88cf0e76)) (q (w 0x31c013402d8492 0x4e0028013029a 0x9c413a81070255 0x6e2007c00f000a) (w 0x18a01ac15702be 0x103c10d403f851e 0x202021c0c100e6 0x10fc094404d881e)))) (q (q (q (w 0xe7418c831d086a 0x4940e3806d02ca 0x70c251804d0e6e 0x4cc005803f17b6) (w 0x1cf439a87450e7e 0x195434e86cd0e76 0x160c12481030bda 0x2b5c5df82770086)) (q (w 0x20c01a80b5034a 0x140078ba70026 0x13c401682cc806b 0xe7457381b90176) (w 0x1cd439c810b0296 0x2b5c07c82490ce6 0x4c041810d174e 0x140078bbf006a))) (q (q (w 0x6a43a140058076 0x15c002400f8532 0x4e07f8068800b 0x2bdc28b80d116cd) (w 0x2a4003800907ea 0xc066808d043a 0x4f403b402d82aa 0xd60c180130186)) (q (w 0xfe0a3817d0125 0x3c45a4890903e5 0x1cc333800c8087 0x10c00d82490e6e) (w 0x4c401781470126 0x1384057808d0016 0x145c009827303fe 0x2ac0a980050306))))) (q (q (q (q (w 0xd4022803e8017 0x4c0ff800b000e 0x2bc055851702a6 0x60c02e8183000a) (w 0x2ac4b3400b805a 0x60c016805d0016 0xd9418580948017 0x2c8402f814701e2)) (q (w 0x2f41248667001a 0x7fc039812f01de 0x14004804504e6 0x3240548af70e6e) (w 0x3628b813f000e 0x2d6c21f82a30031 0x4dc5a0873f01ea 0x92408886550d5e))) (q (q (w 0x2a457b8737001a 0xa640038209043a 0x4fc064851702a6 0x43c00280ef0256) (w 0x3c09540078016 0x1abc08782090336 0x2c06480070222 0x3a2003c00b004e)) (q (w 0x7a005c16d036a 0x654046850d0012 0x1a004c10f02aa 0x24003400d8a1a) (w 0x8341284009800a 0x13bc01b88a6801f 0x3cc02081c90022 0x22a417189628023)))) (q (q (q (w 0x151c00782190022 0x2fc0ad8a6d0c6a 0x22ac3a1873d0e8a 0x204c08a87db0e76) (w 0x1cc400281110d5e 0x3e0048007001a 0x3cc0ba81850051 0x174429e401182fe)) (q (w 0x7f41b384cf09ca 0x442888b410e6a 0x18d424f830114c6 0x1cf43a280bf14f6) (w 0x1f6c46786af0e76 0x1400681150222 0x3c2c180090a46 0x1e0898731000e))) (q (q (w 0x5440288245162d 0x1cfc138820e8013 0x3628681030d76 0x83a007c12102a5) (w 0x1cfc055815304ea 0x312009c1030d76 0x1240a3817b04ea 0x4ac069851702a6)) (q (w 0x56c08a87db0026 0x1434006873b0e62 0x2dc08c400d800a 0x60c015811e8027) (w 0x60c07d401983b2 0x3340ad80f30032 0x1fc5ec817a8033 0x6428b8b410037)))))) (q (q (q (q (q (w 0x1439d8115082a 0x36398800d0006 0x151c00cc2191151 0x3cc008855f14da) (w 0xc0408886af14c6 0x1f6c53d815b0122 0x6412c4011822a 0x24439b807305ca)) (q (w 0x2c6413b801b02b6 0x94c3a188130212 0x2fc531805d02b6 0x129408886af0e8a) (w 0x1f6c39e8a7b0e7e 0x1439d800d022a 0x72c050837c8033 0x257418c801900c2))) (q (q (w 0x233c288873f00ba 0xb643a280bf022a 0x56c006873d0122 0x265200fc0050e76) (w 0xb8c29180110036 0x46002815b0122 0x4439f81bb0031 0x7c39a81250e6e)) (q (w 0x1d1405f8115119e 0x56c006873d0122 0xaa008c0050e76 0x24200cc075015a) (w 0x504027401f81c6 0x7c0c18019019a 0x165439d873d02b6 0x3400280070022)))) (q (q (q (w 0x113c08040078e62 0x21413a8739100e 0x1dc0058bdb0072 0xc06680090256) (w 0x92432a8087000e 0x39439f80050e7a 0x143c0034009800e 0x6c00140098012)) (q (w 0x146c00480051682 0x260038515000e 0x2e01e80f70e05 0x74a006c515000d) (w 0x4639f86eb01fe 0x1cf43a287350036 0x7e0048019800a 0x51c059843f0645))) (q (q (w 0x1cd400887390742 0x9e002873d0e8a 0x1cdc0138bd9051d 0x1cd4008807f003e) (w 0x1439e80090e8a 0x640058736803f 0x1aec008801f0e86 0x3439e80050206)) (q (w 0x143c39a80090e8a 0xec003851b000e 0x2616f8012800f 0x2e236822701b5) (w 0x11a006c0070321 0x9ea009c007081e 0x295400540198236 0x13dc26d8909021e))))) (q (q (q (q (w 0x7d40ae80010202 0xc28a80150076 0x34000400b800e 0x8a006c00702f2) (w 0xc0ac8c090896 0x1540538064802b 0x1d0a00fc0030076 0x157400f83fd020a)) (q (w 0x334287800d024e 0x1c00a8003003a 0x7c27e8908801b 0x404006812d00b6) (w 0x2c00e80150002 0x2e00380050006 0x1439d801b0091 0x145401d850d0e62))) (q (q (w 0x260048004801b 0x1bac5ec828f0065 0x1cd439d873f0042 0x1cdc28a800b000a) (w 0xec398850d001a 0x1cec0658742802b 0x14540028703024a 0x1cc400a800d0e6e)) (q (w 0x9c4007400d8076 0x1d14008814704ea 0x2c00287350e7a 0x2e72007c50f001a) (w 0xec604816b0b1e 0x1c02d80130292 0x22009c481000a 0x1a0c009873700e6)))) (q (q (q (w 0x1cec08888130cc6 0xec00787350e62 0x10040124009801a 0x4400d873700e6) (w 0x1cc43a1873d0e8a 0x1c28787030e6a 0x14006800b0076 0x6ac051400f8012)) (q (w 0x1e400b800107fa 0x1cec3a1815b03ee 0x3c24087350e62 0x14005800d0012) (w 0x146c000c03b000e 0x1cc02c80308013 0x1cec0ad82570182 0x1c00281111026))) (q (q (w 0x1cc401d80010012 0x29439f400b8076 0x204c34187370a22 0x1cec3a181110032) (w 0x2c00080050e06 0x601d87310012 0x2004c0ed02a5 0x7b406a400b807a)) (q (w 0x1d743b087590706 0x9dc00287550dda 0x8ec08b873700e2 0xec0008007028a) (w 0x3e14d8000801b 0x7b40e985150eb5 0x1bb43ae8763001a 0x45c00180050eaa)))))))) (q (q (q (w 0x1c401d81450476 0x3600780070002 0x1d1402480111741 0x51408b80030e6a) (w 0x2d04006800700e2 0x14000823b001e 0x5141398008801b 0x1cd2004c00104de)) (q (w 0x1d1428d8b9f03a6 0x1c0a281170006 0x2407f873f0002 0x3e00586eb000a) (w 0x124174813b0095 0x14398800f0e76 0x45c001800d0076 0x400381450016))) (w 0x12 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h79 h92 h95 h96 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573788 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1226 96),Z2233,Z3498⟩,⟨Z359,(R Z1470 u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3786⟩,⟨Z628,(R u34 Z1802 34),Z2795,Z3918⟩,⟨(R u82 Z1012 82),Z2015,(R Z3017 u114 114),Z4111⟩⟩,⟨⟨(R u65 Z128 65),Z1265,Z2273,Z3574⟩,⟨(R u1 Z423 1),Z1519,Z2652,Z3828⟩,⟨Z690,Z1866,(R u119 Z2855 119),Z3951⟩,⟨(R Z1072 u81 81),Z2076,(R Z3200 u61 61),Z4155⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1319 82),Z2339,Z3635⟩,⟨Z512,(R u63 Z1566 63),(R Z2696 u114 114),Z3861⟩,⟨(R u112 (R u96 Z819 96) 112),(R u34 Z1906 34),Z2922,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u82 Z1121 82),(R u34 Z2119 34),(R u63 Z3266 63),(R u82 Z1121 82)⟩⟩,⟨⟨Z300,(R (R Z1393 u95 95) u123 123),(R u63 Z2396 63),Z3718⟩,⟨(R Z563 u79 79),Z1764,(R u119 Z2742 119),Z3883⟩,⟨(R Z941 u17 17),Z1958,Z2968,Z4048⟩,⟨(R Z1176 u95 95),Z2181,Z3395,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1235,Z2252,Z3524⟩,⟨Z369,Z1479,Z2597,Z3800⟩,⟨Z652,(R u98 Z1828 98),(R Z2804 u114 114),Z3929⟩,⟨Z1038,(R u112 Z2039 112),(R (R Z3094 u28 28) u59 59),Z4119⟩⟩,⟨⟨Z146,Z1274,(R Z2300 u61 61),Z3579⟩,⟨(R u65 Z446 65),(R u96 Z1528 96),Z2656,Z3832⟩,⟨Z697,Z1880,Z2878,Z3958⟩,⟨(R u18 Z1087 18),Z2094,Z3222,Z4159⟩⟩,⟨⟨(R u65 Z233 65),(R u92 (R u82 Z1328 82) 92),(R u112 Z2357 112),Z3661⟩,⟨Z522,(R u96 (R u92 Z1644 92) 96),Z2707,Z3866⟩,⟨(R u18 Z890 18),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z4029⟩,⟨Z1131,(R u98 Z2145 98),Z3319,Z1131⟩⟩,⟨⟨Z310,(R u96 (R u92 Z1426 92) 96),(R u112 Z2476 112),Z3724⟩,⟨Z587,Z1777,Z2756,Z3895⟩,⟨Z961,(R Z1979 u55 55),Z2978,Z4055⟩,⟨Z1188,(R Z2196 u59 59),Z3433,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1242,(R u112 Z2256 112),Z3539⟩,⟨Z379,(R (R Z1495 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨(R Z665 u79 79),(R u98 Z1839 98),(R u127 (R u119 Z2840 119) 127),Z3936⟩,⟨Z1051,(R u112 Z2051 112),(R u92 Z3117 92),Z4123⟩⟩,⟨⟨(R Z188 u66 66),(R Z1283 u81 81),Z2311,Z3594⟩,⟨(R u65 Z452 65),Z1535,(R Z2671 u50 50),Z3839⟩,⟨Z718,Z1892,(R Z2884 u55 55),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u82 Z1107 82),Z2103,(R (R Z3226 u125 125) u128 128),Z4163⟩⟩,⟨⟨Z244,(R (R Z1363 u28 28) u59 59),Z2363,Z3683⟩,⟨Z542,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),Z2948,Z4033⟩,⟨Z1146,(R u98 Z2157 98),Z3328,Z1146⟩⟩,⟨⟨Z329,(R u96 (R u92 Z1433 92) 96),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3738⟩,⟨(R u92 Z597 92),Z1789,Z2767,Z3907⟩,⟨(R Z967 u81 81),Z1985,Z2995,Z4062⟩,⟨Z1201,Z2211,Z3445,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1251,(R u112 Z2262 112),Z3553⟩,⟨Z405,Z1500,(R u119 Z2632 119),Z3817⟩,⟨(R Z670 u79 79),Z1852,(R u127 (R u119 Z2847 119) 127),Z3944⟩,⟨Z1063,(R u112 Z2057 112),Z3196,Z4131⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨(R Z506 u66 66),(R u96 Z1541 96),Z2690,Z3854⟩,⟨Z788,(R Z1900 u97 97),(R u119 Z2895 119),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u82 Z1114 82),(R Z2112 u97 97),(R u63 Z3236 63),Z4167⟩⟩,⟨⟨Z283,(R Z1367 u59 59),(R u112 Z2370 112),Z3697⟩,⟨Z558,Z1746,(R u119 Z2729 119),Z3879⟩,⟨Z926,(R u98 Z1948 98),(R Z2962 u123 123),Z4044⟩,⟨(R Z1155 u55 55),Z2170,Z3337,(R Z1155 u55 55)⟩⟩,⟨⟨Z342,(R u92 Z1444 92),Z2499,Z3763⟩,⟨Z618,(R Z1796 u97 97),Z2788,Z3914⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u119 Z1996 119),Z3004,Z4104⟩,⟨(R u96 Z1222 96),(R (R Z2221 u111 111) u123 123),Z3488,(R u96 Z1222 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1227,Z2239,Z3506⟩,⟨Z360,(R Z1471 u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3787⟩,⟨Z637,(R u34 Z1813 34),Z2799,(R (R Z3919 u15 15) u79 79)⟩,⟨Z1023,Z2021,Z3071,Z4112⟩⟩,⟨⟨(R u65 Z129 65),Z1267,Z2276,Z3575⟩,⟨(R u1 Z426 1),Z1520,Z2653,Z3829⟩,⟨Z691,Z1867,Z2859,Z3955⟩,⟨Z1076,(R Z2089 u33 33),(R Z3201 u61 61),Z4156⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1322 82),Z2348,Z3639⟩,⟨Z516,(R u63 Z1568 63),(R Z2697 u114 114),Z3862⟩,⟨(R u112 Z821 112),(R u34 Z1910 34),Z2932,(R (R Z3979 u15 15) u79 79)⟩,⟨Z1126,(R u34 Z2122 34),(R u63 Z3269 63),Z1126⟩⟩,⟨⟨Z303,(R u96 (R u92 Z1421 92) 96),(R u63 Z2399 63),Z3719⟩,⟨(R Z564 u79 79),Z1765,(R Z2751 u125 125),Z3884⟩,⟨Z948,Z1959,Z2969,Z4049⟩,⟨Z1182,(R Z2191 u59 59),Z3397,Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1236,Z2253,Z3534⟩,⟨Z374,Z1481,Z2598,Z3801⟩,⟨Z654,(R u98 Z1836 98),(R Z2805 u114 114),Z3930⟩,⟨Z1039,(R u112 Z2042 112),(R (R Z3096 u28 28) u59 59),Z4120⟩⟩,⟨⟨Z158,Z1277,(R Z2302 u61 61),Z3589⟩,⟨(R u65 Z447 65),(R u96 Z1529 96),Z2664,Z3833⟩,⟨Z700,Z1882,(R Z2880 u55 55),Z3959⟩,⟨(R u18 Z1089 18),Z2096,Z3223,Z4160⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R u82 Z1329 82) 92),(R u112 Z2358 112),Z3670⟩,⟨Z528,(R u96 (R u92 Z1649 92) 96),Z2710,Z3868⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z4030⟩,⟨Z1132,(R u98 Z2148 98),Z3323,Z1132⟩⟩,⟨⟨Z316,(R u96 (R u92 Z1427 92) 96),(R u112 Z2479 112),Z3733⟩,⟨(R Z588 u28 28),Z1779,Z2757,(R (R Z3897 u15 15) u79 79)⟩,⟨Z963,(R Z1982 u55 55),(R Z2989 u50 50),Z4059⟩,⟨Z1189,Z2198,Z3436,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1245,Z2257,Z3540⟩,⟨Z400,(R (R Z1496 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨(R Z666 u79 79),(R u98 Z1840 98),(R u127 (R u119 Z2841 119) 127),Z3937⟩,⟨Z1052,(R u112 Z2052 112),(R (R Z3118 u123 123) u128 128),Z4127⟩⟩,⟨⟨(R Z191 u66 66),(R Z1285 u81 81),Z2320,Z3595⟩,⟨Z460,(R u96 Z1538 96),(R Z2673 u50 50),Z3840⟩,⟨Z721,Z1893,(R u119 Z2886 119),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u82 Z1108 82),Z2106,(R (R Z3227 u125 125) u128 128),Z4164⟩⟩,⟨⟨Z249,(R (R Z1364 u28 28) u59 59),(R u112 Z2367 112),Z3684⟩,⟨Z547,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3876⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨(R Z1151 u55 55),(R u98 Z2160 98),Z3331,(R Z1151 u55 55)⟩⟩,⟨⟨Z330,(R u96 (R u92 Z1437 92) 96),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3739⟩,⟨Z598,Z1790,Z2768,Z3908⟩,⟨(R u18 Z971 18),(R u119 Z1987 119),Z2997,Z4063⟩,⟨(R u96 Z1210 96),(R (R Z2217 u111 111) u123 123),Z3446,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1259 u17 17),(R u112 Z2266 112),Z3560⟩,⟨(R u1 Z417 1),Z1506,(R u119 Z2633 119),Z3823⟩,⟨Z671,Z1854,(R u127 (R u119 Z2849 119) 127),Z3945⟩,⟨Z1064,Z2060,Z3197,Z4132⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨(R Z507 u66 66),(R u96 Z1542 96),Z2691,Z3858⟩,⟨(R u112 Z816 112),(R Z1901 u97 97),Z2901,(R (R Z3975 u15 15) u79 79)⟩,⟨(R u82 Z1115 82),(R Z2114 u97 97),(R u63 Z3246 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z293,(R u92 Z1369 92),(R u112 Z2371 112),Z3704⟩,⟨(R Z559 u79 79),Z1751,(R u119 Z2730 119),Z3880⟩,⟨Z935,(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125),Z4045⟩,⟨(R u119 Z1159 119),Z2171,Z3339,(R u119 Z1159 119)⟩⟩,⟨⟨(R Z348 u79 79),Z1447,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3765⟩,⟨Z624,Z1799,Z2789,Z3915⟩,⟨(R u82 Z1009 82),(R u119 Z2000 119),(R Z3013 u114 114),Z4108⟩,⟨(R u96 Z1223 96),(R (R Z2222 u111 111) u123 123),Z3491,(R u96 Z1223 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1228 96),Z2243,Z3517⟩,⟨Z365,(R Z1473 u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3789⟩,⟨(R Z644 u15 15),(R u98 Z1826 98),(R Z2800 u114 114),Z3924⟩,⟨Z1027,Z2027,(R Z3092 u59 59),Z4113⟩⟩,⟨⟨(R u65 Z130 65),Z1268,(R Z2297 u61 61),Z3577⟩,⟨(R u65 Z437 65),(R Z1521 u32 32),Z2654,Z3830⟩,⟨Z694,(R Z1874 u33 33),Z2870,Z3956⟩,⟨(R u18 Z1077 18),Z2091,Z3220,Z4157⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),Z2349,Z3641⟩,⟨Z520,(R u63 Z1571 63),(R Z2699 u114 114),Z3863⟩,⟨(R u112 (R u96 Z822 96) 112),(R u34 Z1911 34),(R (R Z2933 u59 59) u61 61),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1129,(R u34 Z2131 34),Z3317,Z1129⟩⟩,⟨⟨Z304,(R u92 Z1424 92),(R u112 Z2472 112),Z3721⟩,⟨Z580,Z1766,Z2753,Z3885⟩,⟨Z951,Z1969,Z2972,Z4053⟩,⟨Z1185,(R Z2193 u59 59),Z3399,Z1185⟩⟩⟩,⟨⟨⟨Z88,Z1239,(R u112 Z2254 112),Z3536⟩,⟨Z377,Z1490,Z2610,Z3803⟩,⟨Z663,(R u98 Z1837 98),(R u127 (R u119 Z2834 119) 127),Z3934⟩,⟨(R Z1044 u17 17),(R u112 Z2045 112),(R u92 Z3112 92),Z4121⟩⟩,⟨⟨Z159,Z1280,Z2307,Z3591⟩,⟨(R u65 Z449 65),(R u96 Z1530 96),Z2665,Z3835⟩,⟨Z701,Z1886,(R Z2881 u55 55),Z3960⟩,⟨Z1100,Z2097,(R (R Z3224 u125 125) u128 128),Z4161⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R u112 Z2359 112),Z3680⟩,⟨Z532,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2719,Z3873⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z2946,Z4031⟩,⟨Z1134,(R u98 Z2151 98),Z3325,Z1134⟩⟩,⟨⟨Z319,(R u92 Z1429 92),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3735⟩,⟨(R Z590 u28 28),Z1780,Z2761,Z3901⟩,⟨(R Z964 u81 81),(R Z1983 u55 55),Z2992,Z4060⟩,⟨Z1192,Z2200,Z3437,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1247,Z2258,Z3542⟩,⟨Z403,(R (R Z1497 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨(R Z667 u79 79),(R u98 Z1841 98),(R u127 (R u119 Z2843 119) 127),Z3939⟩,⟨Z1057,(R u112 Z2054 112),Z3177,Z4128⟩⟩,⟨⟨Z194,(R Z1286 u81 81),(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨Z471,(R u96 Z1539 96),Z2678,Z3841⟩,⟨Z723,Z1898,(R u119 Z2888 119),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u82 Z1109 82),Z2109,(R Z3229 u128 128),Z4165⟩⟩,⟨⟨Z261,(R (R Z1365 u28 28) u59 59),(R u112 Z2368 112),Z3686⟩,⟨Z548,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3877⟩,⟨Z917,(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125),Z4038⟩,⟨(R Z1153 u55 55),(R u98 Z2161 98),Z3333,(R Z1153 u55 55)⟩⟩,⟨⟨Z332,(R u96 (R u92 Z1438 92) 96),(R (R u112 Z2487 112) u128 128),Z3741⟩,⟨(R u92 Z603 92),Z1792,(R Z2779 u50 50),Z3912⟩,⟨(R u18 Z983 18),(R u119 Z1990 119),Z2998,Z4064⟩,⟨(R u96 Z1213 96),(R (R Z2219 u111 111) u123 123),Z3456,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1260 u17 17),(R u112 Z2267 112),Z3564⟩,⟨(R u1 Z420 1),Z1507,(R Z2644 u123 123),Z3826⟩,⟨Z676,Z1855,(R u127 (R u119 Z2850 119) 127),Z3949⟩,⟨Z1069,Z2064,(R Z3198 u61 61),Z4153⟩⟩,⟨⟨(R u1 Z213 1),(R Z1311 u28 28),(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨(R Z509 u66 66),Z1545,Z2692,Z3859⟩,⟨(R u96 Z817 96),(R Z1903 u97 97),(R Z2911 u128 128),(R (R Z3976 u15 15) u79 79)⟩,⟨(R u82 Z1119 82),(R Z2115 u97 97),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R Z295 u66 66),(R u92 Z1370 92),Z2380,Z3706⟩,⟨(R Z560 u79 79),Z1754,Z2736,Z3881⟩,⟨Z936,(R u98 Z1950 98),Z2965,Z4046⟩,⟨(R u119 Z1168 119),Z2175,Z3341,(R u119 Z1168 119)⟩⟩,⟨⟨(R Z352 u79 79),Z1455,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3774⟩,⟨Z625,(R u34 Z1800 34),Z2793,Z3916⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2006 u111 111),(R Z3015 u114 114),Z4109⟩,⟨Z1224,Z2223,Z3495,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1231,(R u112 Z2250 112),Z3521⟩,⟨Z366,Z1478,Z2594,Z3799⟩,⟨Z650,(R u98 Z1827 98),(R Z2802 u114 114),Z3928⟩,⟨Z1037,Z2030,(R (R Z3093 u28 28) u59 59),Z4118⟩⟩,⟨⟨Z139,Z1273,(R Z2299 u61 61),Z3578⟩,⟨(R u65 Z443 65),(R u96 Z1527 96),Z2655,Z3831⟩,⟨Z695,(R Z1877 u33 33),Z2872,Z3957⟩,⟨(R u18 Z1081 18),Z2093,Z3221,Z4158⟩⟩,⟨⟨(R u65 Z232 65),(R u92 (R u82 Z1325 82) 92),(R u112 Z2356 112),Z3644⟩,⟨Z521,(R u96 (R u92 Z1643 92) 96),Z2700,Z3864⟩,⟨(R u112 (R u96 Z823 96) 112),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z4028⟩,⟨Z1130,(R u34 Z2134 34),Z3318,Z1130⟩⟩,⟨⟨Z307,(R u96 (R u92 Z1425 92) 96),(R u112 Z2474 112),Z3722⟩,⟨(R Z586 u28 28),(R Z1768 u33 33),Z2755,Z3886⟩,⟨Z960,Z1971,Z2977,Z4054⟩,⟨Z1186,(R Z2195 u59 59),Z3432,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1241,(R u112 Z2255 112),Z3538⟩,⟨Z378,(R Z1494 u95 95),(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨Z664,(R u98 Z1838 98),(R u127 (R u119 Z2837 119) 127),Z3935⟩,⟨(R Z1046 u17 17),(R u112 Z2046 112),(R u92 Z3113 92),Z4122⟩⟩,⟨⟨Z173,(R Z1282 u81 81),Z2309,Z3593⟩,⟨(R u65 Z450 65),Z1533,Z2666,Z3837⟩,⟨Z704,Z1887,(R Z2883 u55 55),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u82 Z1103 82),Z2102,(R (R Z3225 u125 125) u128 128),Z4162⟩⟩,⟨⟨(R u65 Z239 65),Z1341,Z2361,Z3682⟩,⟨Z541,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z2947,Z4032⟩,⟨Z1135,(R u98 Z2154 98),Z3327,Z1135⟩⟩,⟨⟨(R Z326 u15 15),(R u96 (R u92 Z1432 92) 96),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3737⟩,⟨(R Z591 u28 28),Z1781,Z2762,Z3902⟩,⟨(R Z966 u81 81),(R Z1984 u55 55),Z2994,Z4061⟩,⟨Z1198,Z2205,Z3439,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1248,(R u112 Z2261 112),Z3543⟩,⟨Z404,(R (R Z1499 u95 95) u125 125),Z2623,Z3813⟩,⟨(R Z668 u79 79),Z1850,(R u127 (R u119 Z2846 119) 127),(R (R Z3940 u15 15) u79 79)⟩,⟨Z1058,(R u112 Z2055 112),Z3195,Z4129⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1293 18),(R Z2324 u111 111),Z3601⟩,⟨Z472,(R u96 Z1540 96),Z2681,Z3848⟩,⟨Z777,(R Z1899 u97 97),(R u119 Z2891 119),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u82 Z1113 82),(R Z2111 u97 97),(R u63 Z3235 63),Z4166⟩⟩,⟨⟨Z262,(R (R Z1366 u28 28) u59 59),(R u112 Z2369 112),Z3688⟩,⟨Z554,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u119 Z2727 119),Z3878⟩,⟨Z924,(R u98 Z1944 98),(R (R Z2961 u123 123) u125 125),Z4040⟩,⟨(R Z1154 u55 55),Z2166,Z3335,(R Z1154 u55 55)⟩⟩,⟨⟨Z333,(R u96 (R u92 Z1439 92) 96),Z2488,Z3756⟩,⟨Z613,(R Z1795 u97 97),Z2787,Z3913⟩,⟨(R u92 (R u82 Z998 82) 92),(R u119 Z1994 119),Z3003,Z4103⟩,⟨(R u96 Z1217 96),(R Z2220 u123 123),Z3458,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1262,(R u112 Z2268 112),Z3572⟩,⟨(R u1 Z421 1),Z1510,Z2647,Z3827⟩,⟨Z687,Z1860,(R u127 (R u119 Z2852 119) 127),Z3950⟩,⟨(R Z1071 u81 81),Z2074,(R Z3199 u61 61),Z4154⟩⟩,⟨⟨(R u65 Z221 65),(R u92 (R u82 Z1316 82) 92),Z2329,Z3633⟩,⟨(R Z510 u66 66),Z1551,(R Z2695 u114 114),Z3860⟩,⟨(R u112 Z818 112),Z1905,Z2912,(R (R Z3977 u15 15) u79 79)⟩,⟨(R u82 Z1120 82),Z2117,(R u63 Z3265 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1375 92),(R u63 Z2394 63),Z3716⟩,⟨(R Z561 u79 79),Z1763,(R u119 Z2739 119),Z3882⟩,⟨(R Z940 u17 17),Z1955,Z2966,Z4047⟩,⟨(R u119 Z1171 119),Z2177,Z3384,(R u119 Z1171 119)⟩⟩,⟨⟨Z353,(R Z1469 u61 61),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3784⟩,⟨Z627,(R u34 Z1801 34),Z2794,Z3917⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2011,(R Z3016 u114 114),Z4110⟩,⟨(R u96 Z1225 96),Z2231,Z3496,(R u96 Z1225 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
