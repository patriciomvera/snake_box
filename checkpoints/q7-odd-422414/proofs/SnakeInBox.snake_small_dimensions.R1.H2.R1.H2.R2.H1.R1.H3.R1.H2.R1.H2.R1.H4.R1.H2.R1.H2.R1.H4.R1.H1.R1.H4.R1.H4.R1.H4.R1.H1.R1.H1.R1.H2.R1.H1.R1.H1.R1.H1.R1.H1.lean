import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119857237147676) (lf 155655) (lf 155655)) (lf 12416524455) (lf 15906480269) (lf 132507057873069)) (node (node (lf 87420906365067) (lf 136355146301546) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 6241853525) (lf 208914457788476)) (node (lf 84023517546404981246148614) (lf 101167352135846) (lf 12765570287405265141786) (lf 3211577)) (node (lf 1310879) (lf 5839069255) (lf 194621209362531) (lf 3285391))) (node (node (node (lf 13355835527) (lf 100067235512366) (lf 13355835527) (lf 13355835527)) (lf 58827026554891) (lf 5436416017) (lf 1085497268139327664)) (node (lf 82209907356971112272592904) (lf 1466419) (lf 48934106488855) (lf 3482023)) (node (lf 972865490711117960) (lf 136901614297257) (lf 6510321749) (lf 3244363)) (node (lf 88521357631641) (lf 7047028807) (lf 127558852821190) (lf 3408249))) (node (node (node (lf 2885902347) (lf 123157785346106) (lf 2885902347) (lf 2885902347)) (lf 1053944578930204810) (lf 1080978823225868432) (lf 8121131123)) (node (lf 3422740499) (lf 102816619585683) (lf 53332287348761) (lf 3522847)) (node (lf 85232590831888008332066826) (lf 11584834533905444192282) (lf 1008927826794610844) (lf 3211609)) (node (lf 12081004712) (lf 6107537483) (lf 132506789404841) (lf 3473791))) (node (node (node (lf 112710479126669) (lf 128657222615126) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 133605092925651) (lf 1693419988130267224)) (node (lf 954862087519248530) (lf 12685090997) (lf 119311441666201) (lf 3244331)) (node (lf 990895282853224588) (lf 103916332548252) (lf 12986944728738600517712) (lf 3260771)) (node (lf 127005875314855) (lf 1679437) (lf 130307900334251) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 5436399631) (lf 130307833036972)) (node (lf 96217938927759) (lf 62125695672337) (lf 14564368595) (lf 2040033)) (node (lf 48932092846103) (lf 12282380454) (lf 14765744338) (lf 3506491)) (node (lf 1318945) (lf 5839052807) (lf 16242229475) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 133052584837166) (lf 92918464454791) (lf 92918464454791)) (lf 102816082665643) (lf 62128917192781) (lf 1666395641519816786)) (node (lf 97316510998665) (lf 32439284424723) (lf 12617996333166656798742) (lf 3408145)) (node (lf 7969822190145161560200) (lf 1116994424628740264) (lf 105180088500219139439820828) (lf 3440975)) (node (lf 123705863954585) (lf 7047159881) (lf 1908841) (lf 3187075))) (node (node (node (lf 11476770955) (lf 133053390143546) (lf 11476770955) (lf 11476770955)) (lf 7315234859) (lf 50033618231379) (lf 8121131093)) (node (lf 5570453523) (lf 837769598330101906) (lf 66526426865689) (lf 3277089)) (node (lf 51129505521691) (lf 12617998514) (lf 6510338079) (lf 3473755)) (node (lf 56628540153895) (lf 6107521035) (lf 132506789159081) (lf 85771570872336))) (node (node (node (lf 1171471) (lf 128657491050586) (lf 1171471) (lf 1171471)) (lf 26941189316623) (lf 133604958691475) (lf 16712114393)) (node (lf 17044108140551) (lf 16443220149) (lf 123709622395033) (lf 3408175)) (node (lf 18144022454295) (lf 4228341791) (lf 12986944727638820388896) (lf 3424615)) (node (lf 127005338427527) (lf 6241787981) (lf 129758144512170) (lf 117657945423896)))) (node (node (node (node (lf 2617368583) (lf 117658348077086) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 1504253957957533710) (lf 1657386792527921232)) (node (lf 783705509597364358) (lf 132503030849709) (lf 14832836821) (lf 3187075)) (node (lf 84628054252200188107210760) (lf 66524279136281) (lf 1810525) (lf 3178821)) (node (lf 18144022437905) (lf 127008023060679) (lf 57731273482279) (lf 3391859))) (node (node (node (lf 92919001391241) (lf 123157516910646) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 62127843385361) (lf 134706483716275)) (node (lf 7674566190327676371080) (lf 11289668611578937106450) (lf 14497276114) (lf 3244315)) (node (lf 50029725442067) (lf 1531963) (lf 121510733455517) (lf 3162451)) (node (lf 123705863938193) (lf 13490512009) (lf 66527500755017) (lf 3416479))) (node (node (node (lf 13624500363) (lf 1835104) (lf 13624500363) (lf 13624500363)) (lf 11879686315) (lf 50033618214931) (lf 136905641320629)) (node (lf 115460667506835) (lf 4094074931) (lf 103972048106303450790821912) (lf 3227941)) (node (lf 103914654638229) (lf 4094124085) (lf 778327) (lf 3375457)) (node (lf 56628540137479) (lf 129207314784459) (lf 1117024664621220008) (lf 1179664))) (node (node (node (lf 3154255887) (lf 128657893703776) (lf 3154255887) (lf 3154255887)) (lf 11142112669538808283150) (lf 133605361344659) (lf 16711884985)) (node (lf 47832447000599) (lf 31339772796951) (lf 1794139) (lf 3211569)) (node (lf 34636696870935) (lf 630857) (lf 15101304993) (lf 3309929)) (node (lf 1035927981128999046) (lf 14832738507) (lf 7584194667) (lf 128653061865496)))) (node (node (node (node (lf 9597689991) (lf 128653464518686) (lf 9597689991) (lf 9597689991)) (lf 58827026571307) (lf 7583965261) (lf 16175177961)) (node (lf 1187857) (lf 132503030833297) (lf 14832803989) (lf 3293443)) (node (lf 119309428007061) (lf 11511308765289616048152) (lf 53332555816989) (lf 3293509)) (node (lf 53328528777233) (lf 126457260597382) (lf 1612345848116068390) (lf 3277173))) (node (node (node (lf 900812294652559497) (lf 136351656640566) (lf 900812294652559497) (lf 900812294652559497)) (lf 129204361715851) (lf 123709085524113) (lf 134156727894194)) (node (lf 7674638256168252833928) (lf 100617462112403) (lf 53332287348821) (lf 3408159)) (node (lf 32437673615371) (lf 32439015923739) (lf 1008927827197329612) (lf 3424599)) (node (lf 160532187676712) (lf 14564270217) (lf 13282160193960348811304) (lf 3359103))) (node (node (node (lf 86321394720907) (lf 1982578) (lf 86321394720907) (lf 86321394720907)) (lf 12685025453) (lf 12470404365078758055954) (lf 66528306077785)) (node (lf 117110136283283) (lf 12416622771) (lf 123709622509769) (lf 3211559)) (node (lf 121508719730829) (lf 4094009373) (lf 53332555800657) (lf 3514795)) (node (lf 100617059377319) (lf 128657491853515) (lf 1630362445917470794) (lf 126453501706256))) (node (node (node (lf 25840603750407) (lf 131956831289446) (lf 25840603750407) (lf 25840603750407)) (lf 96768768688294) (lf 1744981) (lf 7852499005)) (node (lf 30238650327047) (lf 11437260579666835947542) (lf 50033349713947) (lf 3309875)) (node (lf 86441664369572614550798350) (lf 1745097) (lf 1013430876934635680) (lf 3457387)) (node (lf 3825606697) (lf 15906513101) (lf 7584194605) (lf 100066027552796))))) (node (node (node (node (node (lf 141838208024582) (lf 123155772080156) (lf 141838208024582) (lf 141838208024582)) (lf 11342766217) (lf 8707854109071898132620) (lf 130307900154029)) (node (node (lf 96216999387275) (lf 136355548954736) (lf 96216999387275) (lf 96216999387275)) (lf 62125695688749) (lf 7852466261) (lf 778303)) (node (lf 1253401) (lf 12349530290) (lf 121510733439179) (lf 3277113)) (node (lf 10738720910) (lf 6912811079) (lf 194621209395299) (lf 3375473))) (node (node (node (lf 13356032135) (lf 1425454) (lf 13356032135) (lf 13356032135)) (lf 58827831861259) (lf 7584096337) (lf 1990771)) (node (lf 82209907429036952849072136) (lf 32439284441139) (lf 47834326425623) (lf 3514795)) (node (lf 972878685320454292) (lf 136901614297241) (lf 6510321741) (lf 3342667)) (node (lf 88521357631633) (lf 5973352521) (lf 127558852821158) (lf 3424633))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 1417261) (lf 1080987069898653840) (lf 66528306159701)) (node (lf 5570224147) (lf 133603213631667) (lf 66526426882121) (lf 3178785)) (node (lf 85232590957988797898440714) (lf 103916399648939) (lf 6510338139) (lf 3359067)) (node (lf 1368103) (lf 7181279307) (lf 136904835915977) (lf 3506559))) (node (node (node (lf 774704907479523466) (lf 136353804124246) (lf 774704907479523466) (lf 774704907479523466)) (lf 15906218125) (lf 118211795902611) (lf 1693419988130267192)) (node (lf 954862087519273109) (lf 12416622741) (lf 136903762043033) (lf 3309867)) (node (lf 990895282651824268) (lf 103915929829532) (lf 12986944728738600517664) (lf 3309923)) (node (lf 127004935774343) (lf 5436448843) (lf 130307900137643) (lf 100065759117336)))) (node (node (node (node (lf 9799024774) (lf 100066161770526) (lf 9799024774) (lf 9799024774)) (lf 15637815465) (lf 5033746447) (lf 131957301805228)) (node (lf 96217938911371) (lf 62125695639569) (lf 14832804051) (lf 1974497)) (node (lf 48932092911641) (lf 1515577) (lf 14765744330) (lf 3522875)) (node (lf 18144022470681) (lf 6912794631) (lf 16242262243) (lf 3482023))) (node (node (node (lf 110510650499207) (lf 1490998) (lf 110510650499207) (lf 110510650499207)) (lf 96218878664843) (lf 53331750395921) (lf 1666395641519816754)) (node (lf 114908697043081) (lf 63225878470707) (lf 12617996332616565440534) (lf 3522833)) (node (lf 32437673631771) (lf 1116994424628740248) (lf 123709890978005) (lf 3457359)) (node (lf 123705863954577) (lf 14027399367) (lf 66528037642343) (lf 3219847))) (node (node (node (lf 13624254603) (lf 136351925076026) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 63227757764691) (lf 8121131061)) (node (lf 12013707411) (lf 1089971177462849682) (lf 66526963769417) (lf 3293473)) (node (lf 33537051025429) (lf 12617998506) (lf 6376087639) (lf 3490139)) (node (lf 30239724199943) (lf 7181262859) (lf 136904835670185) (lf 86871082516496))) (node (node (node (lf 1140973575) (lf 131956025983066) (lf 1140973575) (lf 1140973575)) (lf 11142112670088899674150) (lf 133605361377491) (lf 136905641107641)) (node (lf 30238650343447) (lf 16443154581) (lf 136903761928345) (lf 3457327)) (node (lf 18144022454287) (lf 4228309039) (lf 15101305049) (lf 3457383)) (node (lf 127005875298439) (lf 7315529805) (lf 129758144315562) (lf 119856968712216)))) (node (node (node (node (lf 4764852231) (lf 119857371365406) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123400) (lf 1504253957554880526) (lf 1657386792527921200)) (node (lf 783713206245908618) (lf 97318524493969) (lf 16443449557) (lf 3195139)) (node (lf 101715631349909) (lf 66524279119897) (lf 53332555817045) (lf 3195205)) (node (lf 53328528793625) (lf 118210990497927) (lf 57731273252903) (lf 3424627))) (node (node (node (lf 110511187435657) (lf 126456051843126) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498123) (lf 62128917192721) (lf 134706483585203)) (node (lf 7674638247921714299016) (lf 11289920813158069854226) (lf 14497276102) (lf 3277083)) (node (lf 50031738724379) (lf 33539064487979) (lf 121510733389981) (lf 3342675)) (node (lf 123705863905425) (lf 14564335817) (lf 66527500754985) (lf 3441021))) (node (node (node (lf 909820592747806859) (lf 1884262) (lf 909820592747806859) (lf 909820592747806859)) (lf 12684992683) (lf 63227757748243) (lf 134706416484532)) (node (lf 86321931657363) (lf 4094107701) (lf 123709622509781) (lf 3309861)) (node (lf 121508719763613) (lf 4094124077) (lf 6376054815) (lf 3408225)) (node (lf 10846928735012546469894) (lf 120410282221707) (lf 1925227) (lf 117657408552976))) (node (node (node (lf 25840603750411) (lf 131956428636256) (lf 25840603750411) (lf 25840603750411)) (lf 97318524477583) (lf 981902380739747986) (lf 136904835801273)) (node (lf 30238650327059) (lf 31339772698647) (lf 51133398278219) (lf 3244337)) (node (lf 34636696870927) (lf 696397) (lf 15101272273) (lf 3342697)) (node (lf 3288670247) (lf 15906480331) (lf 7315742797) (lf 131951596797976)))) (node (node (node (node (lf 11208302727) (lf 131951999451166) (lf 11208302727) (lf 11208302727)) (lf 58827831877675) (lf 5436448785) (lf 16175177905)) (node (lf 44531361898509) (lf 132503030800529) (lf 1761367) (lf 3326211)) (node (lf 119307817394313) (lf 101717107974297) (lf 6241869909) (lf 3342661)) (node (lf 53328528744465) (lf 1646665) (lf 1612345298024710182) (lf 3309941))) (node (node (node (lf 1138699) (lf 1523770) (lf 1138699) (lf 1138699)) (lf 129205167022219) (lf 132505178546321) (lf 134156727763122)) (node (lf 1204243) (lf 133602945179827) (lf 66526426882133) (lf 3440927)) (node (lf 50029859659787) (lf 11584834534455804051498) (lf 1008927827197329564) (lf 3473751)) (node (lf 1417385) (lf 15638012041) (lf 13282196222757367775272) (lf 3383707))) (node (node (node (lf 95117487743115) (lf 2031736) (lf 95117487743115) (lf 95117487743115)) (lf 11879686285) (lf 12470512451469814947858) (lf 66528306077753)) (node (lf 99516339658901) (lf 12685058227) (lf 136904298930391) (lf 3309863)) (node (lf 846764701413179532) (lf 103916399665309) (lf 53332555800609) (lf 3539297)) (node (lf 96218610196615) (lf 119860459298954) (lf 1630362445917470762) (lf 128652524994576))) (node (node (node (lf 2080497671) (lf 133056342933606) (lf 2080497671) (lf 2080497671)) (lf 96768768688270) (lf 5973385299) (lf 208914994790492)) (node (lf 47830836371463) (lf 11437260579666835849238) (lf 12765570287955625001034) (lf 3424567)) (node (lf 86441664369572614550765582) (lf 1745101) (lf 1859683) (lf 3506539)) (node (lf 7046832169) (lf 14027432077) (lf 7315497005) (lf 102265050841116))))) (node (node (node (node (node (lf 1138823) (lf 128653330300956) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 5436432455) (lf 132507057627309)) (node (lf 87420906365063) (lf 62125695688745) (lf 7852499029) (lf 25636356158)) (node (lf 31338296188951) (lf 101167352135846) (lf 120960977617098) (lf 3359035)) (node (lf 10738720910) (lf 56630687899719) (lf 133606435250403) (lf 3408241))) (node (node (node (lf 891803995215036551) (lf 119858445107246) (lf 891803995215036551) (lf 891803995215036551)) (lf 10994520702001000833034) (lf 6510223377) (lf 64329148424243)) (node (lf 88520417992841) (lf 63225610018867) (lf 12617996333166656897094) (lf 3547567)) (node (lf 972878684850651272) (lf 136901614280857) (lf 6510321693) (lf 3359055)) (node (lf 123705863954589) (lf 7047094345) (lf 127558852591782) (lf 3449251))) (node (node (node (lf 5033517067) (lf 128655343566906) (lf 5033517067) (lf 5033517067)) (lf 3288703019) (lf 1080987069898621072) (lf 7852679253)) (node (lf 3422773267) (lf 133602945163411) (lf 66526426882073) (lf 3211553)) (node (lf 1286173) (lf 103366643826858) (lf 6510338135) (lf 3391835)) (node (lf 30239724216359) (lf 58829979623499) (lf 136904835915945) (lf 3539327))) (node (node (node (lf 918828891648401546) (lf 123159932829786) (lf 918828891648401546) (lf 918828891648401546)) (lf 8707709976289488486540) (lf 133605361361107) (lf 1693419988130136120)) (node (lf 17044108140563) (lf 16443187381) (lf 123709622493337) (lf 3457325)) (node (lf 8117414157133615890572) (lf 4228341815) (lf 12986944728738600452128) (lf 3342691)) (node (lf 100617059360903) (lf 6241755211) (lf 129207851638955) (lf 102264782405656)))) (node (node (node (node (lf 1105927) (lf 102265185058846) (lf 1105927) (lf 1105927)) (lf 12416524425) (lf 1504253957957566534) (lf 1974385)) (node (lf 96217938911367) (lf 11215841098488869093392) (lf 16443416787) (lf 16644964576)) (node (lf 48932092846089) (lf 66524279136309) (lf 120960977617098) (lf 3350935)) (node (lf 18144022470673) (lf 56630687883271) (lf 1892455) (lf 3539313))) (node (node (node (lf 92919001325703) (lf 117659958689846) (lf 92919001325703) (lf 92919001325703)) (lf 129204361732267) (lf 62127843418129) (lf 1666395641519685682)) (node (lf 97317584773257) (lf 63225610002451) (lf 118761685926086) (lf 3326231)) (node (lf 50029859676187) (lf 1116994424628641944) (lf 123709890977997) (lf 3490127)) (node (lf 88521223381137) (lf 14564270279) (lf 62129454243913) (lf 3375485))) (node (node (node (lf 11476787339) (lf 1753174) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 63228026200147) (lf 13724918087124272185396)) (node (lf 14161191059) (lf 1089973376486105234) (lf 66526963769369) (lf 3178789)) (node (lf 51131384569883) (lf 12550815914) (lf 778331) (lf 3342685)) (node (lf 56628540203047) (lf 58829979607051) (lf 1080992019110232232) (lf 100065222246416))) (node (node (node (lf 25840603766799) (lf 136354072559706) (lf 25840603766799) (lf 25840603766799)) (lf 11142112670088899674126) (lf 120410953375891) (lf 16712016089)) (node (lf 47830836387863) (lf 1499191) (lf 9150593986187843240136) (lf 3506479)) (node (lf 18144022421519) (lf 4228309023) (lf 123709890961569) (lf 3178857)) (node (lf 819750800968704134) (lf 7315628109) (lf 129207784521898) (lf 123155503644696)))) (node (node (node (node (lf 2617434119) (lf 123155906297886) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 1712209) (lf 1657386792527724592)) (node (lf 783713206245908614) (lf 132503030849705) (lf 14564368533) (lf 3227907)) (node (lf 119307817394325) (lf 66524279021593) (lf 53332555817037) (lf 3227973)) (node (lf 53328528793617) (lf 127008023044231) (lf 1612345848116297798) (lf 3473779))) (node (node (node (lf 900812294115631238) (lf 128655075131446) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082649227) (lf 123709085556881) (lf 133605898215603)) (node (lf 7674638256168252850316) (lf 11289920815357093109778) (lf 14430126278) (lf 3326235)) (node (lf 32437673615379) (lf 33539064487963) (lf 123709890928797) (lf 3359063)) (node (lf 1008894837821505680) (lf 15638077641) (lf 66528037642313) (lf 3473789))) (node (node (node (lf 15944059559947) (lf 1917034) (lf 15944059559947) (lf 15944059559947)) (lf 11611234445) (lf 63228026183699) (lf 136355885252788)) (node (lf 99516071190675) (lf 7852204085) (lf 136903762043093) (lf 3326245)) (node (lf 121506572181645) (lf 4094124061) (lf 778271) (lf 3440993)) (node (lf 10847144907794660253702) (lf 129206375243915) (lf 59930565173323) (lf 119856431841296))) (node (node (node (lf 2080497675) (lf 136354475212896) (lf 2080497675) (lf 2080497675)) (lf 96218744414351) (lf 1089988771796639890) (lf 1121530463204868280)) (node (lf 47830836371475) (lf 30239992635415) (lf 51133398278171) (lf 3162419)) (node (lf 34636696838159) (lf 178126521466952) (lf 123709622460577) (lf 3359083)) (node (lf 3825541159) (lf 13758980237) (lf 7315742765) (lf 136349643374616)))) (node (node (node (node (lf 13355786375) (lf 133051511095326) (lf 13355786375) (lf 13355786375)) (lf 32438747488267) (lf 6510223433) (lf 16175145169)) (node (lf 44532435656719) (lf 1080961229026328744) (lf 48934106587207) (lf 3350935)) (node (lf 119309428072601) (lf 136901614297269) (lf 6241869901) (lf 3342663)) (node (lf 10625473221738958618640) (lf 5436416071) (lf 128108608413863) (lf 3252619))) (node (node (node (lf 1812062219) (lf 117660227125306) (lf 1812062219) (lf 1812062219)) (lf 837765199746654346) (lf 132506252353681) (lf 133605831098546)) (node (lf 1812111379) (lf 102816485367955) (lf 53332287348809) (lf 3473695)) (node (lf 50031738740763) (lf 11584834534455804051482) (lf 1008927827197264028) (lf 3490135)) (node (lf 1482921) (lf 8560262142083443769480) (lf 13282196226605859799080) (lf 3408255))) (node (node (node (lf 112711552835723) (lf 119861129461846) (lf 112711552835723) (lf 112711552835723)) (lf 15906250925) (lf 12470512453668838203410) (lf 66528305946681)) (node (lf 117108525703317) (lf 12148170901) (lf 123709622509721) (lf 3326247)) (node (lf 990879889489035404) (lf 103916399599773) (lf 53332555735073) (lf 3162467)) (node (lf 127005338443943) (lf 128656552321162) (lf 1630362445917274154) (lf 131951059927056))) (node (node (node (lf 3154239495) (lf 136354877866086) (lf 3154239495) (lf 3154239495)) (lf 96768768655502) (lf 6241820755) (lf 208914994790460)) (node (lf 47832447049751) (lf 11437260579116744491030) (lf 12765570287955625000986) (lf 3506487)) (node (lf 86441664369572064459407374) (lf 14228750536) (lf 63229100089443) (lf 3244397)) (node (lf 7046897705) (lf 15906611405) (lf 13429734148749316948012) (lf 1277980))))) (node (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 12416589993) (lf 5436432399) (lf 131957302050988)) (node (lf 96216999387271) (lf 62125695688721) (lf 6241820693) (lf 2040049)) (node (lf 31337759301641) (lf 12349530278) (lf 120960977617098) (lf 3391803)) (node (lf 1302670) (lf 6912925767) (lf 15705358563) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 126455514972206) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380184383498) (lf 7583965201) (lf 63228563054643)) (node (lf 114908697059465) (lf 63225878454323) (lf 12617996333166656897046) (lf 3383707)) (node (lf 972878685320454280) (lf 136901614182553) (lf 6241820701) (lf 3408207)) (node (lf 88521357598865) (lf 5436416009) (lf 127008761233574) (lf 3539321))) (node (node (node (lf 9597722763) (lf 131953878499386) (lf 9597722763) (lf 9597722763)) (lf 4094009387) (lf 1728595) (lf 7852679221)) (node (lf 5570256915) (lf 133603213598867) (lf 66526963769429) (lf 3244321)) (node (lf 33537319477275) (lf 103366643826858) (lf 794719) (lf 3440987)) (node (lf 56628003282983) (lf 7181393995) (lf 128108608430249) (lf 83572547584016))) (node (node (node (lf 918828892453707914) (lf 126458467762266) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 120410819158163) (lf 1693419987324829752)) (node (lf 47830433718291) (lf 12685058197) (lf 136903762026649) (lf 3359023)) (node (lf 1302559) (lf 4228341807) (lf 12986944728738332016672) (lf 3408231)) (node (lf 127005875364007) (lf 7315497035) (lf 129758144512202) (lf 1245208)))) (node (node (node (node (lf 1543626759) (lf 1294366) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 1504253957957566478) (lf 62129722695729)) (node (lf 711647915559436422) (lf 97318524526737) (lf 14295916693) (lf 3162371)) (node (lf 84628054252200188107210772) (lf 66524279136297) (lf 14698561738) (lf 3547567)) (node (lf 53328528793629) (lf 12027736550504451858438) (lf 57731273482311) (lf 3359091))) (node (node (node (lf 110511187370119) (lf 119858981978166) (lf 110511187370119) (lf 110511187370119)) (lf 102815948431499) (lf 62128917192777) (lf 1666395090623021106)) (node (lf 6493974569610265067656) (lf 63225878437907) (lf 118761685926086) (lf 3522841)) (node (lf 32437539397651) (lf 1116994424494424216) (lf 123709890977949) (lf 3539279)) (node (lf 123705863938201) (lf 15638012103) (lf 62129454243881) (lf 3391869))) (node (node (node (lf 13624270987) (lf 1785946) (lf 13624270987) (lf 13624270987)) (lf 90673421238059478307651596) (lf 63228026216531) (lf 136905641320661)) (node (lf 14161436819) (lf 3825639475) (lf 66526426767385) (lf 3195173)) (node (lf 51131384602653) (lf 1548349) (lf 6376087583) (lf 3318163)) (node (lf 56628003266567) (lf 12175328519691929477130) (lf 1117020816129196200) (lf 102264245534736))) (node (node (node (lf 2080514063) (lf 126458870415456) (lf 2080514063) (lf 2080514063)) (lf 11142112670088899641358) (lf 133605092909203) (lf 16712016057)) (node (lf 47830433718279) (lf 31339772796967) (lf 9150593986187708924056) (lf 3522863)) (node (lf 17044242358287) (lf 4228243487) (lf 123709890896033) (lf 3211625)) (node (lf 1035923583082487942) (lf 14027432139) (lf 1941613) (lf 126454038577176)))) (node (node (node (node (lf 4764917767) (lf 126454441230366) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 6510223437) (lf 1657386792259289136)) (node (lf 783713206178758790) (lf 132503030849681) (lf 16443482325) (lf 3260675)) (node (lf 119307280490633) (lf 11511025036863824265240) (lf 6510321755) (lf 3260741)) (node (lf 53328528777241) (lf 117661167575174) (lf 1612345848116297766) (lf 3506547))) (node (node (node (lf 900812294652502150) (lf 131953610063926) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167055019) (lf 132505178579089) (lf 134156727894226)) (node (lf 7674638256168252850312) (lf 102816619602099) (lf 1777753) (lf 3359007)) (node (lf 50029859659795) (lf 33539064422427) (lf 123709890863261) (lf 3408215)) (node (lf 1008894837687255184) (lf 15638143177) (lf 66528037642281) (lf 3506557))) (node (node (node (lf 24740957921293) (lf 1966192) (lf 24740957921293) (lf 24740957921293)) (lf 15906218155) (lf 12470512453668972429395) (lf 2039929)) (node (lf 117108257235091) (lf 7852236853) (lf 119311441764505) (lf 3162407)) (node (lf 121508719730837) (lf 4094074909) (lf 1843297) (lf 3490145)) (node (lf 10847144912192706764806) (lf 129207314768011) (lf 59930564976683) (lf 123154966773776))) (node (node (node (lf 3154239499) (lf 128658296356966) (lf 3154239499) (lf 3154239499)) (lf 792729753094504590) (lf 1089990970819895442) (lf 7852630077)) (node (lf 47832446984211) (lf 11437260579666835947558) (lf 51133398212635) (lf 3277107)) (node (lf 86441664369572614550798358) (lf 1679561) (lf 15101272225) (lf 3391851)) (node (lf 7046766631) (lf 14832771277) (lf 7584194637) (lf 86871887822876)))) (node (node (node (node (lf 11208351879) (lf 136350046027806) (lf 11208351879) (lf 11208351879)) (lf 58827831894059) (lf 7583965257) (lf 16175145137)) (node (lf 44533509529617) (lf 1080961228892078224) (lf 48934106587159) (lf 3449251)) (node (lf 828750302635262088) (lf 101717107875993) (lf 6241869853) (lf 3162443)) (node (lf 10625756950164750401552) (lf 5973286983) (lf 127008828350631) (lf 3375481))) (node (node (node (lf 5033287691) (lf 119859250413626) (lf 5033287691) (lf 5033287691)) (lf 1053937981860438154) (lf 1008921229187940496) (lf 2007157)) (node (lf 1812127763) (lf 133603213615283) (lf 66526963769431) (lf 3490079)) (node (lf 85231410240267290920763402) (lf 11584834534455803985946) (lf 995415378645057692) (lf 3539287)) (node (lf 1482925) (lf 1663051) (lf 132506789404873) (lf 3441023))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 120410953392339) (lf 66527500640313)) (node (lf 954862087250813074) (lf 16443154611) (lf 136903762043081) (lf 3162411)) (node (lf 990895282853224596) (lf 103916332548268) (lf 53332287299617) (lf 3228003)) (node (lf 100616656707719) (lf 128657491845258) (lf 1630361895557480490) (lf 136349106503696))) (node (node (node (lf 3154370575) (lf 131957099724906) (lf 3154370575) (lf 3154370575)) (lf 96218677297294) (lf 7852433491) (lf 208914994659388)) (node (lf 47832446984199) (lf 101717107957927) (lf 12765570287955624935450) (lf 3522871)) (node (lf 10738720910) (lf 1630279) (lf 194620672491619) (lf 3309933)) (node (lf 11879653543) (lf 14832738445) (lf 132507057873101) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x208a442c46b0959 0x1032443c7d1050e 0xdf2444c4230a8e 0x1b4136488b8766) (w 0x1ade3dd86b6911b 0x1e1a447c7a50f45 0x2102448c7a30f4a 0x16142d04893827a)) (q (w 0x225e270837c912b 0x1d52373c7bb0dcd 0x226e3d188998f4a 0x1d4244ec5ab0cc1) (w 0x22860bd889f8d6e 0x228e35387b90d09 0x1ee2452c7bb0ea1 0x22a63a888a78f76))) (q (q (w 0x22b62b388ab8d0a 0x1daa382c7bb0e09 0x22be2cd876b8d42 0x1a14453c8a70f3d) (w 0x22ce10285d09163 0x1ee445ac7bb0f05 0x22e6201837c916f 0x1b0245dc2c50605)) (q (w 0x8dc13f48bd8d4a 0x23060e6826a917f 0x1e0a461c2c30605 0xb0c1a346e78dce) (w 0x231e3e18684918b 0x1b0434286a50f89 0x1bac3c586bc8d83 0x232e16383489193)))) (q (q (q (w 0x23362cd81c30611 0x233e219819b0acd 0x203a468c3671045 0x235641588d386da) (w 0x12fc46bc4b11099 0x12cc42648d9896e 0x150c2a2885c91b7 0x237e09e817891bb)) (q (w 0x7842d2820f0601 0x238e10f826c91c3 0x1fa428c81a10ffd 0x159425f84cd10ba) (w 0x16923ffc1890ace 0xb1c00548e583d2 0x23a60d5818491cf 0xacc36687a90de9))) (q (q (w 0xb9432a42b38372 0x192c1a8867c8deb 0xa142db861291d7 0xeac1d984b291db) (w 0x9ec02785ea91df 0x8b4148860111e3 0x23d6464817891e7 0x5ea47bc34f0691)) (q (w 0x23e61b6819301d6 0x168a47dc1af10a1 0x1ec43a948fd83ce 0x22c00548ff8f5e) (w 0x240e35387ac9203 0x1d5a482c31f023d 0x1e2c39549078eb2 0x1cb63ac872c8e57))))) (q (q (q (q (w 0x1a7c37d46ed8dda 0x242644f85648df7 0x1d44485c7bb0e85 0x1c263518708921b) (w 0x1ae4487c7b10e0d 0x1c26384874a9223 0x1c6a489c90b0f59 0x245636a83750d3a)) (q (w 0x225a3dfc7bf0d09 0x1a84375489789ae 0x1bf635186fc922f 0x1aec48cc7a50e71) (w 0x1cd248ec4a91237 0x247e3cf87358f76 0x1e3235dc6fb0d75 0xbf2490c6170d4a))) (q (q (w 0x203a37ec6bf0dfa 0x1e2c3e0492386d2 0x9bc375c6850dd6 0x249e35286ee924b) (w 0x12a4494c9190e51 0x8ac13d492b8822 0x24be0f38308925b 0x20c441684bf1071)) (q (w 0x24ce39a87509263 0x1afa49ac7b10f5d 0x1eac36746bf8d46 0x159249bc1b90e02) (w 0xdd2351c6a30eae 0x1a7436a49398e22 0x8a41a5469d8372 0x24ee026834c8dab)))) (q (q (q (w 0x12c249ec2350015 0x8dc13c493f88da 0x250e04581869283 0x17aa4a2c36b1045) (w 0x16142f44947846e 0x252e2a285649293 0x1d444a6c7bb0e49 0x1d124a8c411129f)) (q (w 0x1cac35e49538f62 0x7742e085a492ab 0x12640ab80e092af 0x24740bd415785ce) (w 0x25660f385a4923b 0x215a4adc1e704fd 0x1a24345885b0b56 0x213c227885892bb))) (q (q (w 0x203c1b7882292bf 0x258e2d5859892c3 0x2062495c92b1099 0x15f443849658afa) (w 0x25a616e80e092cf 0x21924b5c53302b9 0x9ea4b6c803025a 0x118c258496f846a)) (q (w 0x1f0a4b9c4d712e3 0x1b040bd47c38eb2 0x25de160830292eb 0x2192350c6a10f11) (w 0x17aa3c4c8030a3e 0x25e6129880384c2 0x199a3bac7bb0ee9 0x6f419548919122)))))) (q (q (q (q (q (w 0x111c287432b865a 0x1e4e3d28792865b 0x25ee024804d015d 0x6023ddc7bb0f1d) (w 0xb841b1497d8342 0x6ec0df832892ff 0x260e0a983629303 0x1e3a4c2c7750f59)) (q (w 0x226c2b4478f9206 0x226e10783bc8ad3 0x1eca481c79f0ccd 0x1a7e3d1867f0d3e) (w 0x1e8e16c82e10691 0x1a3a3d9c9350f41 0xc36689878f52 0x86411089898372))) (q (q (w 0x263632186649317 0x207a4c7c4cd0cc9 0x1ec43c849918c82 0x265610f82709327) (w 0x1d9a4cbc1c30b35 0xd23b3c7910f62 0x1a3c00143b98772 0x24d43c2468f8d22)) (q (w 0x1e16320862c8d23 0x1ba23c8c2510481 0x122c2a049998f62 0x1a96352870a9337) (w 0x263a385c5ef0d01 0x13342b4898f8622 0x26760e6859a8ad3 0x19ea382c7050f59)))) (q (q (q (w 0x13c2f6499f8a4a 0x16ac33349a1809a 0x1c9645a87249347 0x2142448c8910c2d) (w 0x16a41de48b58a8e 0x1de63c58778934b 0x269e129825904f5 0x17724d4c1ff04f5)) (q (w 0x1ec43bb49ab843e 0x26be352833a935b 0x1dda4d8c6e704d9 0x1ea439847779332) (w 0x1c7a4ccc7110e63 0x17c4340471f8f52 0x26d6188885a9367 0x344171849501c5))) (q (q (w 0x26e61d68398936f 0x26f625a89bb8962 0x61c40749bf83ce 0x142a4e1c5551383) (w 0x11ac28749c58ae2 0x27262f88614938f 0x1da24e5c56d0961 0x14b41be47698f4a)) (q (w 0x27361aa87fc8f4b 0x14224e7c0230969 0x26a40f849cb9396 0x274e295850893a3) (w 0x14224eac3ad0961 0x155440749d787e2 0x134c26c837c93b3 0x27762bb818093b7))))) (q (q (q (q (w 0x12ca4efc1bb065d 0x21442aa880f13ba 0x27862a8884d0a8e 0x11b44f1c9dd0961) (w 0x13c4f080210016 0x21442aa880f1386 0x21342a6884f0a8e 0x17ac42a49c38aa2)) (q (w 0x2796245837c93c3 0x216a4f3c52b0f49 0x15c40c049e98d12 0x270c427850b13b2) (w 0xd2441d49c38a9a 0x27ae262866493b3 0x21524e1c9c31169 0x14224f6c8530afa))) (q (q (w 0x1de42ee49ef88d6 0x26c64d8861493e3 0x7ba377c9210ddd 0xc24490c3030402) (w 0x1a9c3d6868093e7 0xc4c387108d4f 0xaa44c4498786ea 0xba432a49f58546)) (q (w 0x27e6040818293ef 0xd324fdc2c30611 0x24540dc49fd8586 0x27fe04088e8922b) (w 0x14f2500c3ad072d 0x12c229dc53b06f6 0xf44285453d88d6 0x281644b84b29407)))) (q (q (q (w 0x1424503c4970c6d 0x6a40c04a0988ca 0x283629785089417 0x143a4eac9d50969) (w 0x167c2c449d793ae 0x284615c8302941f 0x199235cc7b10d71 0x1904509c685114e)) (q (w 0x285e4558562942b 0x13ec50cc9530f79 0x150c28b8a1b8d0a 0xf041e48986943b) (w 0xed41d585a4943f 0x288e1fe86089443 0x1a9e27d86a70e85 0x159a3a1c5f10bb1))) (q (q (w 0x5da499c4a91266 0x1d12512c13d06d2 0x11244c346b98d72 0x16bc0e9474588a2) (w 0x13a4272837c83a7 0xf1c09684fe89cb 0x2c11581c0944f 0x28ae0f481dd1453)) (q (w 0x10940bc889f0acd 0x68c0c1489f80de 0x2d400c8036945b 0x145c27f4a2f8172) (w 0x26a64d4827e9463 0x28ce27e890d0ac5 0x1d2c31487590f2d 0x28de0d38184946b))))))) (q (q (q (q (q (q (w 0x184251cc2c30c71 0x1592217c5ad085e 0x22642b14a3b8846 0x108c30847398e72) (w 0x28f602c80529133 0x168a51fc23b13f9 0x159a520c1e10b82 0x13342b14a43883a)) (q (w 0x291e0ff81ee948b 0x1f0e34287c30e79 0x1b045124a498952 0x29363de86849497) (w 0xc1a527c525142d 0x285a528c1df063e 0x1ec43de4a538a2e 0x19ec3d7c6850f5e))) (q (q (w 0x1c6e38d83748f7b 0x19f252ac027023d 0x15ec2f64a578f5a 0x1ee4452856094b3) (w 0x1cf63ac873c8f73 0x229607e836d1491 0x1a141a086a50f89 0x1bfe38786fe9493)) (q (w 0x296e34282f90f8a 0x1a0252ec0f10622 0x158c3ab87590f6e 0x1ede1aa833c8eaf) (w 0x227252fc6ff05f9 0x4f452448b19162 0x298e486856494c3 0x5da532c3870949)))) (q (q (q (w 0x22dc3424a6781fa 0x1d743d48710916f 0x16ac2ca471186ea 0x29ae103830694d3) (w 0x1714536c1e10b45 0x194415d863894df 0x1c5638a837494e3 0x29ce2d18023072d)) (q (w 0x22cc2d34a758b42 0x1ec452648b38b42 0x1ec619f87078e0e 0xc0a53bc2e90691) (w 0x9c058466b8cd6 0xf44296850494f3 0x173610285cc94f7 0x13fa53ec57b0b29))) (q (q (w 0x1c641ba4a7f827a 0x2a062a786848e33 0xc4454088a70ccd 0x15ec31b48a786da) (w 0x18f416f86549507 0x1ee43424a858c6e 0x103c4a785648f73 0x11442248a1e950f)) (q (w 0x26664cc83749513 0x1d2a4a8c9510acd 0x1f04342474b8eb2 0x1f0607e82f88eb3) (w 0xf6a545c4d30961 0x2a362f485e700a2 0x1592383c7070679 0x22a628b8a811152))))) (q (q (q (q (w 0x28663428a1909f9 0x2222540c3870819 0x1bc0bc4a8f870e 0x2a4e1bf84109523) (w 0x27da4b4c0cb12d1 0x152447c4a95892e 0x28962a78a2491f3 0x299a518c5431461)) (q (w 0x23743ff4a6786da 0x23760c088d48fff 0x227a499c5451265 0x150c529489f8aaa) (w 0x28ce2a18a32952f 0x24aa454c5491151 0x1a64001492b9386 0x1a6e34d80028d33))) (q (q (w 0xa349c6930005 0x1a5c00146958d2a 0x1a5e36681b88007 0x6e2366c6cf0371) (w 0x1b4c0dc46cf8da2 0x93e372824e8373 0xdd2368c71306e9 0x1f1434243758e2e)) (q (w 0x93e3c5824e8d0b 0x1aba355c70f0d55 0x1ea43ae46af8e1e 0x1b5e3d486d68da7) (w 0x1a4a36fc7a90dbd 0x1eac36646938f56 0x1b463d586d08d9b 0x1a52372c79d0ebd)))) (q (q (q (w 0x1e7436746958f3a 0x1c3e3ce87148d9f 0xa389c7810ec1 0x1e041ba40038f02) (w 0x1b2e3a786ca86eb 0x1c6234cc74f0d31 0x1c3435647158e9e 0x1ad638686b48d5b)) (q (w 0x1a6a36ec70d0db9 0x154c533469b8e1a 0x1c5e0ca889e8e1b 0x1c5238cc5531149) (w 0x104a3a7c4c30976 0x1cac28084ab02de 0x1efc3ac89531232 0xf1c540475d949a))) (q (q (w 0x1d864a987268ebf 0x7ba3c0c1330f6d 0x7c184478b8036 0x1ea61e385008f3b) (w 0x286a3d5c9531499 0xe8c48a47b7878e 0x16c42d989148f8b 0x229600389f2913f)) (q (w 0xd341a48253047d 0x19fa533c0091437 0x22dc30a48f791ee 0x2a6619b85dc9503) (w 0x104a54dc6990df1 0x122c5034a9d9252 0x18e4246863c940f 0x104c4aa8178891b)))))) (q (q (q (q (q (w 0x3ec07a869a92ab 0x244c27f4a9f82f6 0xd5428f81330d02 0xe241c089869543) (w 0x2a9645b86109547 0x2a0a553c51f144d 0x1eac5134a83888e 0x2aae0f583069553)) (q (w 0x8fa556c69b0ec9 0x1a6c3994aaf809a 0x2ace223863a9563 0xdfc2d481c30b49) (w 0x2ade3608176956b 0x1422540c5f11501 0x115450f4ab9888e 0x2aee3b084fa88ab))) (q (q (w 0x1a9a55ec91309f9 0x19fa55fc5f1078e 0x2af61aa8133157a 0x13f2560c72b0825) (w 0x2b0e33f87810c4a 0x17b4562c2570c15 0x2b2607884a6958f 0x287a34fc69f0cc9)) (q (w 0x1dc2565c3890702 0x264c3144acd8e2a 0x17f438a877e959f 0x2140c2477f849a) (w 0x2af628f8abc95a3 0x2b4e2fc85f71229 0x184256ac2a10c55 0xefc2854ad78be2)))) (q (q (q (w 0x2b6e22384b095b3 0x2b0e28f81331585 0x2b76096851f09f9 0x1d1a452c0cf1149) (w 0x28d427d47478f26 0x2b7e01084b4946b 0x116a570c1a512c1 0x108c3dc4ae39332)) (q (w 0x2b960fe85b88f73 0x198a573c44709f5 0x2ba62db861703f2 0x1682575c5f10cf5) (w 0x18aa576c3910b7e 0x111c27e4aef8af6 0x2bce1c885a095e3 0x12ca576c58515d9))) (q (q (w 0x16145424af5872a 0x2be62c285e695ef 0x103257dc3910b49 0x1a6a57ec3e907ca) (w 0x1044206803f001e 0x12a4061845c95ff 0x2bfc3994b01894a 0x129425480c308ba)) (q (w 0x2c161eb850a9607 0x2b963308ae50cc9 0x2bba583c2f10561 0xf442f34aef8542) (w 0xfc1e74b098bfe 0x2c2585c411081a 0x11b40054b0d87ea 0x2c461bf84b2961f))))) (q (q (q (q (w 0x2c4e1f683e50bb1 0x158a58ac69d0ee5 0x2c6633f8b1791fe 0x84a58dc64115d5) (w 0x25a40924b1d8062 0x169c1d785a2963f 0x2c8e37a83029643 0x161457c83f11519)) (q (w 0xd2c16d82ca964b 0xe4c2594b27869a 0x242648481769653 0x342595c23b0695) (w 0x14b45014b2d81a6 0x2cc63d7867e965f 0x287a573c3bf15cd 0x33c5334b3381f6))) (q (q (w 0x2cd61da857894cf 0x106459bc5f70c21 0x2cee1c884b29673 0x2cf615084470c59) (w 0xc0259fc3dd0a15 0x14c41be4b418586 0xff45624b438a66 0x1592562c5e70bda)) (q (w 0x1c7c49c48ab9156 0x2b342dd471f9616 0x168401181ec959b 0xb641664b458b46) (w 0x7ac5a3c309060e 0x12cc0348a929693 0x3d42554a93830e 0x13541be4b4b88a6)))) (q (q (q (w 0x170c2d044d589be 0x2bce2e18af2969b 0x2d3e29084b90ac1 0x2d462d083ad14e9) (w 0x2d4e27584e706f9 0x222e24883f71115 0x24ce0c980ed1265 0x1d403d869b0e45)) (q (w 0xe1c5a584111616 0x1efc3c986289617 0x2d5e2d485a096ab 0x49a5acc2c10611) (w 0x113422a4b5b8062 0x2d762278a6488ab 0x19ac31c4b5f8f86 0x2d86238863c8cd7))) (q (q (w 0x14125b1c0eb02ed 0xd225b2c3fd07e6 0x108c56b4b678586 0x194415f863a96d3) (w 0x2db64bc834a96d7 0x2b0a5b7c05f015d 0x95c11e4ac386aa 0x1bc636686f096e3)) (q (w 0x142a564c4c11591 0x35c0684b739686 0x2dd6320867e81af 0x2dde2d981c90b2d) (w 0x7b25bcc0fd02f5 0x1e6c3264b7b803e 0x16a42d2479b8e2a 0xb5c241879a96fb)))))))) (q (q (q (q (q (q (q (w 0x2e0623784b096ff 0x193e230864f0c6d 0x2dfe3408b7f0cf5 0x13b25c1c4710a1d) (w 0x18825c2c37706f6 0xedc2764b878bde 0x2e2616d82c889db 0x27925c5c2c70699)) (q (w 0x1bdc15849e587e2 0x1bde25f85668563 0x11da5c6c4710a11 0xedc4594b8f8912) (w 0x1cf43cb4b918b42 0x2e560ff81ec9727 0x12925cbc44f094d 0x16ac30b4b99889e))) (q (q (w 0x2e7647383489737 0x1dea5cfc709067d 0x2b3c39b477b8e5a 0x1d5e2928756959f) (w 0x2c625d0c5251631 0x17425d1c5250332 0x199a5d2c3b70416 0x13f25d3c5b7062a)) (q (w 0x16144594ba98266 0x9f40f485869167 0x8d41a54bab846e 0x17c42f58834975b) (w 0x13742594baf8bde 0x2ece11b88349763 0x25425dac2670121 0x12c425a84b706fe)))) (q (q (q (w 0x8dc1a64bb78a8e 0x2eee2c285ec9773 0x13fa5dec3550d01 0x2ecc5d74bbf878e) (w 0x1592410c8210be2 0x16dc5694baf884a 0x8ec1a645b58b6a 0x2f062668a169767)) (q (w 0xd745e1c35b0381 0x4d409c869a978b 0x2f2616a867e978f 0x2f2e09b813b0d31) (w 0x2f3629b853506f9 0x2f3e1a582db0699 0x2e525e8c6410c51 0x28ca5cac01f04e6))) (q (q (w 0x15ec5ab4bd38a32 0x124c244863696af 0x2f5e043827c97ab 0xd2a5ecc29704f5) (w 0x16145ea4bdb846e 0x2f7e148827a97bb 0x1e92507c623141d 0x1e4413f47a58922)) (q (w 0x3b448e479184fa 0x2f8614b827c923b 0x177a5f1c1dd0b45 0x1cd44814be5878e) (w 0x158c48684fa97cf 0xe1c54e8b5c921b 0x17a41f983da953b 0x103a5f5c5ed17d3))))) (q (q (q (q (w 0x8140f84bed929e 0x2be42c28ac697df 0x2d441db837c958f 0x18e25f8c58517ba) (w 0x19ea5f9c2bf0ca2 0x842594bf58cb2 0x2a0e541874297ef 0x5e25fcc1dd04f1)) (q (w 0x165a5fdc12d0a9e 0x1d9c3144bfd8ed2 0x19d25ffc59b0ecf 0x12442844c018c7e) (w 0x3016493826c9807 0xdf2377c6ef04dd 0xeb4601c9d71806 0xd8a603c4b50962))) (q (q (w 0x302e12c8c0985b6 0xb22606cb8f0965 0x303e31e863705be 0x19f2608c323036d) (w 0x11b44de4c138bea 0x305e235863c982b 0xc1a60cc235164d 0x8140f64c1b83ce)) (q (w 0x182a60ec5a10b4e 0x2dc42f34c1f87fa 0x1ddc2ee4b718bda 0x30861c8837c8eef) (w 0xc0a611c1c31441 0x7bc0de8201059a 0x17bc2f54c25968e 0x264c3164c27877e)))) (q (q (q (w 0x30ae493826a9853 0x12ca616c2ab05ed 0x14a617c3b7075e 0x26e2618c25704c6) (w 0x26e625a84b10042 0x182a619cac50a15 0x13c0054c3584c2 0x30e625b8b10986f)) (q (w 0x30ee00f80210b4d 0x12d425883911805 0x11d4245850a987b 0x1ecc33e4c3f8a1e) (w 0x1904266869e8f67 0xa8c1a8833a8d3f 0x1b640eb4c4186ca 0x15c4c44c438d26))) (q (q (w 0xfcc2f6405580aa 0x1fc3e540578bd2 0xe1c2084c4580e2 0x31262138616988f) (w 0x25d24a2c9451055 0x2a5c4274c4b80fe 0x313e21387d6989b 0x129a5f6cbed0acd)) (q (w 0x6543e84c5181fa 0x158a629c851101e 0x18042f44c558a4a 0x3166211840e98af) (w 0x15c2f48c350695 0x26be4d78684986b 0x13fa62dc07f101d 0x298e341851914c6)))))) (q (q (q (q (q (w 0x89462ec6990dc5 0x31863b0840e98bf 0x160a631c9070f2d 0x1ecc3314c658da6) (w 0x319e11481c08f67 0xc6c18f8c698696 0x248c41d896111aa 0x31b60f2830898d7)) (q (w 0x1ece2f885ab0f65 0x31be31c848d0de9 0xbfc1a64c7190b2 0x31ac12c827918e7) (w 0xc7c41d8c670382 0x248c4b088d50636 0x31d6046800a98d7 0xd9c63bc2791045))) (q (q (w 0x2dd263cc9fb1076 0xa84292862b0f1e 0x1ff4345830910a2 0x208c1b3883b06ba) (w 0x15f43d9885704f2 0x214c63c88590c82 0x964129885b069e 0x94c1a6478f8382)) (q (w 0x1ecc4be83608f67 0xc7c3c782ff0382 0xd861708c6b0616 0xd844c0897d06c5) (w 0x269a1b0c2e118d6 0x7c413c478f811a 0x70412982590f1e 0xd841918327128a)))) (q (q (q (w 0x25121b0cc6b05c2 0x20ac1b2883b18d2 0x213c23684ae8f1f 0xdfc1c383c7109a) (w 0x1d444a68411081e 0x4743fe85250aca 0x10940c081890342 0x2c3e88a0b10a2)) (q (w 0x8d4034808d0112 0x31ac341827904fa 0x20ac1b2883b128a 0xf1c42744af840e) (w 0x12be25788528f67 0x298e1e3842514c5 0xd22634c08b18e9 0x20ec257878f05b2))) (q (q (w 0x12be1b0882b06ca 0x12fc3c7c68b10a1 0x12dc42b84b1109a 0x1e7c33186650b56) (w 0x19042be862b0f76 0xa8416280cf10b2 0xc8c42d88530616 0x31d62578309095e)) (q (w 0x61a55ec6411579 0x14945d74c7998d2 0x6a43fe87d110a2 0x6040c481a1034e) (w 0x15f43158797120e 0x20ec4fd88590c82 0x1a0c63c882306ce 0x216c63a83090542))))) (q (q (q (q (w 0x214c63584af0646 0x195c17f8c6e895f 0x31ba63ac64110b2 0x216463a832905b2) (w 0x8042e985870c82 0x61a63ac657095e 0x25140f88c7b811a 0x12bc1008c6b18fb)) (q (w 0xe1c2278bfe98ff 0x1a2c3a1885697ff 0x145c3ca88510ef2 0x28d63418a350c52) (w 0x26ee25a89cf1375 0x2ffc4268a35088e 0xf1c0e188530afa 0x31fc17f865718e2))) (q (q (w 0x174c2c38c75095e 0x2ffe0f28822946b 0x2e8c638c4bf1099 0x3441aa846d1747) (w 0x44c41d87fd10a2 0x1f441a281a10352 0x9d463480890302 0x213c0c3801f03de)) (q (w 0x31d463f82ff146a 0x8041b08c6b0d06 0x6645314113895e 0x216c1918c7c83df) (w 0x31ac25782010226 0x6642128a868227 0x1a404487fd0fa2 0x319c1a589a706ba)))) (q (q (q (w 0x20ac0e083651076 0x1a0c1918325128a 0x27621b0c20118d6 0xd94257c2d905c2) (w 0xd224ecc82b0652 0xd9c41d834d04a6 0xbfc0f381c11046 0x276610089d90636)) (q (w 0x213c1a680cf0a1d 0x253420783bf078e 0x31a421285650ea2 0x61c292806904ea) (w 0x20ec3fe87d110a2 0x6240d081a70352 0x251441588dd06ca 0x2a1a51acc6b0d06))) (q (q (w 0x298e3418425078e 0x44c51a832313b1 0x2a1e468883a946b 0x25fe1a4822912fd) (w 0x31d663480cf069a 0x299c57a89fb08e9 0x122c63a89450122 0x31d6635850f0a16)) (q (w 0x169c18482c50b15 0xd9c415882318d2 0x2a4c23a4c7d86ca 0x122c1a689450586) (w 0x142c004804d0116 0x31f441d8c750a1e 0x103c427837f077e 0x61c0348a630822))))))) (q (q (q (q (q (q (w 0x10942b28751129a 0x1ff43e888510a4a 0x6840d381a9023a 0x174c63586830312) (w 0xe5a089ca350226 0x44c0c04a359642 0x31a44a2411398d6 0x31fe320885898eb)) (q (w 0x2e8a640c18718d5 0x6a408e88510966 0x8404287d10302 0xd743fe834f0d06) (w 0x27ec42c86410696 0x3204639832310b6 0x44c42a823118d6 0x251418f831b0382))) (q (q (w 0x2e8e41183671076 0x2e8c005804f12f1 0x31cc18482c10696 0x20ec0e082311902) (w 0x25141b3831b063e 0xd9e08988551046 0x2e8e2928a0b10a1 0x223c5498c710cc9)) (q (w 0x15943a88755129a 0x6a408e8851084a 0xc2c34181810312 0x2243e88ba318d6) (w 0x1ff2640c36718d6 0x31ac6408c8392fa 0x32162c285a69903 0xdfc1c3885313b2)))) (q (q (q (w 0x25345498411109a 0x2e8c21285650ea2 0x6a408e87fd10a2 0x21640c081890342) (w 0x21543418c810c82 0x2243e880690226 0x276632b836718d6 0x320642983871099)) (q (w 0x9e41df8ba306c1 0xd7412c89790ffa 0x20ec505834b10a2 0x20ac0e08365045a) (w 0x216c1918325064e 0x21541b38c6b13b2 0x16142d141138226 0x31ac089818686c3))) (q (q (w 0xd9e17083468227 0x2766103820104f1 0x69c5684ba38382 0x31ae1bf85a695a3) (w 0x321e4298a3518f9 0x9fc13e820718cd 0x322e24584729913 0x323628789d707b9)) (q (w 0x1e42017c02f0241 0x61a647c27f045a 0x8c45334c918122 0x14645314c93869a) (w 0x299625f8a64992b 0x325e11489a70695 0x9f21b3c2d906cd 0x136c1974c99811a))))) (q (q (q (q (w 0x79c0484c9b836e 0xdec21f4c9d9372 0x21b426687ea887f 0x1a0c2128950993f) (w 0x159428b884e92a3 0x1094549894d0ea2 0x11b40c081890d06 0x2243e888510962)) (q (w 0x32860c3808b0016 0x328e0c380890fa1 0x12d4652c37f12a1 0x6240f38309019e) (w 0x14e40b14ca7896e 0xcbc0df82e100ca 0x44c2778377036e 0x334231846d0302))) (q (q (w 0x26e406783090402 0x1a46538671030e 0x61c04580890302 0x2c6508ca310a2) (w 0x2af2650c1870116 0x216442789e90d06 0x12c45c0844708da 0x32840d287fd13ba)) (q (w 0x61c045800b1076 0xc2255eca870302 0xcbc0f28ca185b2 0x2a1a653c113150e) (w 0x326610382011932 0x702653cabd194e 0x2a1c0f2808d191e 0x1464c8ca7063a)))) (q (q (q (w 0xd944154abd957a 0x3292653c83b1933 0x329625884b5096e 0x1602654c94d081d) (w 0x1032655c69d0eca 0x11bc4de4cad878e 0x32c655e8ca6995f 0x32324dbc9b70961)) (q (w 0x31ec0058cb388da 0xcaa65ac237046a 0x26dc16084b10ce2 0x8d463d800b0226) (w 0x145c5314cb79962 0xdfc56087489973 0x33c4bf474989f6 0x8d463d800b196e))) (q (q (w 0x10942b3497f9962 0x214465c884e9583 0x6940c3885500d2 0x8dc651818912fe) (w 0x25fe0c08cb1196a 0x32960348ca510a1 0x32de0038c9d16b1 0x32dc19584db1949)) (q (w 0x62465180990962 0x32c40c381811286 0xd32651c11318f2 0x25fc63c8ca3019e) (w 0x31cc658497f9962 0x6da639c97f128a 0xc840e0835d0d12 0x1a7a651c9450226)))))) (q (q (q (q (q (w 0x214442c885b0a2e 0x44c18587e7109e 0x2b841b1469f869e 0x328c19781bb0d3e) (w 0x12cc010800b0102 0x2d644fd84770912 0x32c40c3818105b2 0x25fc4a281130612)) (q (w 0xcbc0dd83629947 0xc2416c8ae10d12 0x2a570c9450226 0x2fb2652c081010a) (w 0x1a0c3e88851084a 0x318c3164bed80d2 0x12cc25b8bec98c7 0xefc027800b0042))) (q (q (w 0x2b840db81530a16 0x32940c081891946 0x32c40898b59030e 0x702570c97f128a) (w 0x1a7c1ae8bed8642 0x15dc4a28113036e 0x84005804f0a1e 0x329457084b1096a)) (q (w 0x2d644fd8181030e 0x251418482d91962 0x31cc1a5869f92fe 0x840054ae19962) (w 0x12d40c38c73809a 0x61c0d18c9c9947 0x6041608b59136e 0x26de65180070012)))) (q (q (q (w 0x324c64ec7a30381 0x2d6410089450582 0x25fc4a28ae1136e 0x58a649c1131962) (w 0x326c26f82551686 0x137e089832f0382 0x216c2b1864118c5 0x1444341885110b2)) (q (w 0x13bc1bb806502c6 0x19625b8189034a 0x1940db8b2f13b5 0x137c0dd8321047e) (w 0x11dc15082d901be 0x12244fd83090d3e 0x31cc00584b3003e 0x6040c3804d194a))) (q (q (w 0x251457089b7088e 0x324c0898cb112fe 0x137e010818680cb 0x1a7e3418abb0825) (w 0x25fe28b85251001 0x20ca39cc739172d 0x13c4e349b78afa 0x2b860cc8c949577)) (q (w 0x21625f5c23717d5 0x18fc5594c638c7a 0x31ce31d88589567 0x324e1bb83790a7d) (w 0x1e2264ac68b10ad 0x17c440c478992fe 0x30ec0f4827c9947 0x32de0ed8bd69963))))) (q (q (q (q (w 0x32e604380830015 0xa4c0ed808704ed 0x10d421c837c9977 0x95e12b81c0997b) (w 0xa5465fc2910381 0x330e1168c569983 0xb1415c81c10b12 0xb4c1f487c4998b)) (q (w 0x19ec308824b03f2 0x179a3e2c6130cfa 0x10fa663c5e900a2 0xddc222443f86f2) (w 0x13412044438886 0x6ec4ec824184fa 0x184a222c2070402 0xcc0904cc98b56))) (q (q (w 0x1294494840c9997 0xb3c0608b06999b 0x333e1e38812960f 0x1652668c43b06f9) (w 0x1c1cc47678ece 0x2a92669c4770966 0xedc2e84aa58be2 0x176a66ac673041e)) (q (w 0x145c4094cd7843e 0xedc1d6889499b3 0x33762e285a299b7 0x2d1266fc5c10c41) (w 0x83c1834ce18ba2 0xe5c003847299c7 0x339e1eb800a99cb 0xc0a674c6ed04dd)))) (q (q (q (w 0x338c2d14ceb98de 0x33b618382c899c7 0xdf2677c66f060d 0x19a678c5ff0b7e) (w 0x22bc3ac40678092 0x44c0914cf38afa 0x20e426287e299eb 0x12fc26287ec99ef)) (q (w 0x1fd4260887499f3 0x13343f44cfb99f2 0x33c1664cfd90be 0xe6267fc2df0c66) (w 0x218a680c47706f2 0xc0a67dccfb19fa 0x2a67ec4b119fe 0x12c4181808b019e))) (q (q (w 0x9e267fc18718f6 0xe642594d03809a 0x19d41d785cc9a0b 0x12cc1838cfd03ce) (w 0x216c42680650d0e 0x1f9c42884cd0982 0x2af467f4cfd896e 0x1f9c42d84c5109a)) (q (w 0x12dc4078cfd0d12 0x2a1c64c83690662 0x32c4804abd8662 0x31e2480ccf5030a) (w 0x23fc4a54cf58196 0x14941aa84330cfe 0x1a1c33a88570c7e 0x281442684bf10b6))))))))) (q (q (q (q (q (q (q (q (w 0xd41bb83bb0762 0x1f443fe8cf5024a 0x6240d381a110a2 0xc0c0ec81e51202) (w 0x44c25b882b060e 0xcc41b28abd150e 0x20421b2cabd1416 0xd9440748ff897e)) (q (w 0x8e4478436586d2 0x2406681827c91e3 0x113c5cb8b930c5d 0x82c102827c957b) (w 0x2d8e0c58b6299eb 0x20da566c3811599 0xfd40b04cfd8846 0x4a606d812887eb))) (q (q (w 0x1e9267fc07f02f5 0x153c53f47a589b2 0x31462a98c5094ff 0x289a5cbc54b172d) (w 0x15343af4a278a9a 0x2b762a78adc8ebf 0x2a9a548c5551521 0x15145a74aa78a9a)) (q (w 0x237e2a788de969f 0x2d2a5aec54d16b9 0x154c5bc4b4b8aa6 0x2d260038b4896f3) (w 0x2d7a499c4c11265 0xe1c5664b5f8a9a 0x24762a9891c959b 0x326a666c5511999)))) (q (q (q (w 0x154c54f4c9b823a 0x1d762aa875c8aa7 0x25254fc5551615 0x2352049c093000a) (w 0x1514564409598ea 0xda61b488de9593 0x2de246fc54b1731 0x151c62c4b0b86da)) (q (w 0x28ee2a38a3a96f3 0x1ee25ccc0091831 0x15343db47b98a8e 0x2a762a88a9c8f6f) (w 0xe1c21280710821 0x195431c4c198a8a 0x7945a34c59891a 0x2f4e2278bd298eb))) (q (q (w 0x2544681c069030d 0x342628885089a0f 0x29ce44a858514e5 0x1d5a685c57d0b2d) (w 0x10943e447578d06 0x1d5e1aa87568f93 0x1f42550c3c71541 0x68c0334d0d884a)) (q (w 0x2dc059837704aa 0x22413d85cf0776 0x79c0ec84250fa2 0x2246864067882a) (w 0x32643c7806704fa 0x19e1988a871246 0x60c3fe81890ead 0x10943e88089145a))))) (q (q (q (q (w 0x188434585ef10a2 0xcc4543841506ca 0x1a1c03343bb9246 0x70c13e40678776) (w 0x6240c043bb80d2 0xd9434185670eaf 0xe1c4294d0d9246 0x79c687c84d094a)) (q (w 0x33c181830900ca 0x2a1c1b28683088e 0x344664c89230662 0x1994172864118e5) (w 0xc0c1858113065e 0xd940f381d9198a 0x216c64c8331150e 0xb1463f866485cb))) (q (q (w 0xb9418383090616 0x1d5439a888f1a22 0x214442d8d0d0ea2 0x32641b2868b0d0e) (w 0x31fe3b2858285cb 0x2a72172c06705c9 0x1a4646884f078e 0x331642a8187153b)) (q (w 0x2a72686c1871245 0x111c17288550012 0x10443948919094a 0x34341c3806700d2) (w 0x18f254ec68306ca 0x111c54e8859058a 0x10443948919094a 0x1a0c4298587070e)))) (q (q (q (w 0xb940338c9906ca 0x2c82033cd0d00d2 0xc241cb82c50b16 0x343403381e718fa) (w 0x1c1988a870936 0x19e1728c991246 0xc0c18380cf137d 0x1c033884d00ca)) (q (w 0xcc454389231932 0xb966348d0c80cf 0x248c1988a8700ce 0x2c06789bc80cf) (w 0xc0a4dfc0650606 0x1a0c5d04a9d85b6 0x1d4c49a89b29743 0x31a4162830898fb))) (q (q (w 0x28a2689c27d1a23 0x2142514c2bb058a 0x1d444678d158d12 0x21341c38411129a) (w 0x44c03288530fce 0x1a0c184830303ce 0x109c64c806906ca 0x2a1c49180890fa2)) (q (w 0x17c42ed48cf8662 0x79c67789589a2f 0xdfc426838710a6 0x1a244288951176e) (w 0x1a41b281810312 0x2243e884271932 0x19c42b88cf019e 0x248c1988a8718d2)))))) (q (q (q (q (q (w 0x104449488de919f 0x8b40e04929909e 0x233e4678d0c9a33 0xb140678cc510b1) (w 0x1ff2662cc690116 0x143c4944197832e 0x168c4ac85e506fe 0x2134197820f088a)) (q (w 0x44c03282d9019e 0x344c183830910b2 0x1a464c83650d06 0x2243e8842718d2) (w 0x215c13c89231a1a 0xcc454388cf00ce 0x41c02a80a0888b 0x199c5d380ef05aa))) (q (q (w 0x223c3fe87e70cc2 0x1ca40d281a90d56 0x104449588510e5e 0x16ac42683871a0e) (w 0xd943418853137e 0x6040c484271932 0x79c22240559246 0x22c05d87d100aa)) (q (w 0x1a46348089011a 0x215c543885b1a1a 0x19c64c83311246 0x2c842e84055919e) (w 0x2f9c25440678b46 0x28634183870b56 0xc5e3668701062d 0x8f2222c6350b11)))) (q (q (q (w 0x199e2f485e700a2 0x1d122ddcb150b75 0x7940054683870a 0x109c3e84701860e) (w 0x2244748850919f 0x233e21188d1119e 0x248a474c08911d1 0xd545ba48cf919e)) (q (w 0x17a402b860a9253 0xa041b288909257 0x2342448c8cf00aa 0x3312172c92305ca) (w 0x248c4688c9906ca 0xc24426858b190e 0x169a467c9231932 0x19bc4ac49bf946a))) (q (q (w 0x345251acc9911a2 0xd9451a837f12a2 0x323c034828f0fa2 0xc740e083310012) (w 0x6244688055040e 0x248c64c82e50302 0xd942c485e886cb 0x9741288065119e)) (q (w 0x323c18482c5000e 0xc740e083310012 0x326402a82e5040e 0x3042172c92311a2) (w 0x9cc0c343658d12 0x15442d82e5119f 0xc1a172c92311a2 0x234402a8c99119e))))) (q (q (q (q (w 0x18d428748cf9246 0xb944674a358b16 0xc240f3885285cb 0xcbc44882d90b56) (w 0x233c1858113040e 0x195c46880551932 0x19418142e585ca 0x9cc15c83089123)) (q (w 0x70464c818718d2 0xb9442b82950522 0x156491805511a2 0x2452172c22d04f1) (w 0xb0c6374315862a 0x31640f08586919f 0x276a468c2c31682 0x109c4e449238a6e))) (q (q (w 0x2e9e15b81c0962b 0x20b2608c6411071 0x16ac3314c6f99ee 0x1bc6378828c990f) (w 0x28ea64cc46b0c6d 0x3a434d4c7d98fa 0x26cc34889c8998b 0xd2c1ae8ba68d23)) (q (w 0xadc1a24cf7869a 0x2e9c1814d0786b6 0x13145cb4d0d83be 0x346e1ca85a49a27) (w 0x7c1834d1d8b0e 0x2e4e5c9862c9a3f 0x17a2690c4270d21 0xc02691c92b04ba)))) (q (q (q (w 0x111c6844d2583ce 0xc1c0f08ba69a4f 0x1ebc5ba4d298606 0x13f4559867e8f5f) (w 0x228c3a587ad1567 0xe1c5814d2b918e 0x16d426186609607 0xaac17c4d2d95a6)) (q (w 0xd9e1b38ba29a5f 0x28e25d1c31d17d9 0x1cb42094a7794ee 0x1444e34bed918e) (w 0x200609588009a63 0x238a699c17906d2 0x1dde02a821f0eee 0x219269ac57d10cd))) (q (q (w 0x10dc1be4d37878e 0x200609e88009a73 0x1fa23a3c7470c5d 0x1f923f4c0fd01d6) (w 0x1f9645a88411782 0x1fda45ac0551859 0x32b23fbc133027a 0x15343d44bc18a9a)) (q (w 0x1f8c076882c985b 0x1bb420747e98fd2 0x30ac34246ed84da 0x301e2358c06905b) (w 0x30ae1d783b71109 0x228651d807f1141 0x1d624aac55512a9 0x1fc2094cad80aa))))))) (q (q (q (q (q (q (w 0x3f417d4d3b870e 0x2d8e0958b629a7b 0xd32383c0550e0d 0x143c11d85ed088a) (w 0x29661df8a58888b 0x186e2f4861b1a45 0x182a691c2a905f9 0xb540dc44018802)) (q (w 0x18429c42d583ea 0x203a69fc15f02b6 0xf1c43b4d4186de 0x350e208840f070e) (w 0xa726a2c88710ad 0x17c466b4d47840e 0x2c4104829c9a93 0xb0c31d4d4b816a))) (q (q (w 0x353e06784b09a9b 0x2a024efc1bf13bd 0x2e7c27f4d51884e 0x354e0ed827c973f) (w 0x1a026aac5210e29 0x10a459b45fb8bf6 0x355e1638b60966f 0x356614782930381)) (q (w 0x356e29185210e35 0x230a6aec3d70bd9 0x132c52148cf919e 0x35562918d549487) (w 0x19826afc7630b01 0x17045f14d61874a 0x359615e83489ac7 0x1a726b3c01503a9)))) (q (q (q (w 0x33d40334d69842e 0x2fd42b04cf58b46 0xc3c186869c97eb 0x35b611a834c9ad7) (w 0x79c033820f1835 0x6940c04d6f91fa 0x35ce02c815a9ae3 0x9ea6bac4470c51)) (q (w 0x30ec1cb4d778472 0x22aa6bccb210b4e 0x20c4b74d7b8a32 0x24b6041892c92df) (w 0x15926bec7790bb5 0xf5c2224d7f8a2e 0x360600f89fa888b 0x1a3a6c1c4710c75))) (q (q (w 0x108c4564d858272 0x33760ee8cdc9b0f 0x36262f88d7d1959 0x362e31e848d08e5) (w 0x13fa6c6c4251155 0x2aca6c7c6810bae 0x9da559c93512a6 0x10cc6bf4d918386)) (q (w 0x364e07c868e9aff 0x15409e85171211 0x1ae451345498a92 0x289e00f8bee9213) (w 0x1a5a5f7c5191751 0x1b0454846d78dae 0x35ee02a8d7a8d83 0x165c2cd83a10b79))))) (q (q (q (q (w 0xc3c0e282f68b7b 0x9c40b782fc9b2b 0x361609a8d849b2f 0x1a5a6ccc5f10c25) (w 0xd4c0e581c51b0a 0x292419d8c411b2e 0x1a1435286ff124e 0x3cc6c94d9780aa)) (q (w 0x366e26585609b27 0x26be02a821f135d 0x15fa6cec0690309 0x1a626cfc6970da6) (w 0x20426d0c07900e6 0x16144df4da38fd2 0x369e1e38a7e9b4b 0x1346368874109a1))) (q (q (w 0xcea3a0c43719a1 0x10742064cd1843e 0x1c8c38d83cf0706 0x36a628b8a3a8707) (w 0x161a6d5c57d0c5d 0x83c5364dad83ce 0x36be019812494db 0x15f452689ad0bbd)) (q (w 0x16f63b985bc9b63 0xda2180c2e10601 0x1544514db380fe 0x2d861628b609b6b) (w 0xc1a4d5c3c71355 0xc6c0944db783b2 0x36e606d835e8253 0x21b215aca9b0569)))) (q (q (q (w 0x94c1b14a9b8a2e 0x220a6ddc349069a 0x1ac40a14dbd9476 0x111c6284dbf8d2a) (w 0x50c35a87329b83 0x208a6e1c0c708ba 0x70c1348dc584fa 0xad2134c28100d2)) (q (w 0x301434240c5818a 0x30160248162856b 0x17aa6e3c5170cfd 0xe1c4ce46038c06) (w 0x372e0e188be9b93 0x1f7a6e6c2310c05 0x2ebe5d78563097e 0x149440487c90ded))) (q (q (w 0x108c3ee46f7975e 0x17142d247dd884a 0x2ebe1308c089013 0x145c5984dcf8696) (w 0x3746147827a9663 0x1f9a6e9c07f1015 0x3c43f049b5936a 0x24926eac49b0fd2)) (q (w 0x78c5904925839a 0xa6414d81c09baf 0x376e1eb85ea9bb3 0x1f426eec42310ad) (w 0x2d744134ddf80e2 0x1f52412c8251052 0x4b443548278a2e 0x10944544807900e)))))) (q (q (q (q (q (w 0x22a64848bfa9053 0x24260e68ce9188d 0x1c1a5fdc94d1831 0x7841834ce98542) (w 0x217407e882e9bc3 0x379609b89869bc7 0x1dfa6f3c1e11681 0x1dfe33d867f07d6)) (q (w 0xd2a6f4c3e309fd 0xb7c0e04deb845e 0x37b6030815c85bf 0x36e60b08db902b9) (w 0x37be29880dd02b9 0x2d6a6f8c0db023d 0x1bac1384b5b863e 0xc6c15d83028dd7))) (q (q (w 0x37d606d81229be7 0x9926fbc2c10691 0x99602f82310c02 0x1c1a300c2010b45) (w 0x1ac409f4df98556 0x1ac6063813f8d2a 0x13f26cdc41d1b35 0x48a22ac4ff08aa)) (q (w 0x22b2273c4e701ba 0x1c6a6fdc4bd083a 0x1e2a6fec5150a26 0x145c434478b8406) (w 0xd7c12f815c9bff 0x38063208b5484bf 0x261a49bc9370631 0x87c5304e038896)))) (q (q (q (w 0x298615082c31076 0x1a0e25386830951 0x1cc341816d152d 0x1efc48c84bf00f2) (w 0x15840b58de88d07 0x254c3418515142e 0x12fc4518a4d0ea2 0x63e0c787fc8d07)) (q (w 0x13f26f4c3c31599 0x38162278b9702d2 0xf3609d83cd0a01 0x342a703c2510381) (w 0x13e43174d0b839a 0x21fc643888089f3 0x321c4254e0990ee 0x19a705c843108e))) (q (q (w 0x2c7c18141ed83da 0x8542f789b0963f 0x38360c987e69363 0x1f1a707c38710f1) (w 0x159421287df099a 0x2d7c4294e118ac6 0x145c7084e1390b2 0x385e28b87b89c2b)) (q (w 0x56c0b0849901bd 0x38662c288ce8933 0x2a124ddc9bb060d 0x1f745db4e1b97aa) (w 0x209c64f8ac09c3b 0x14e2560ce111c2a 0x8c6124c9f87ee 0x32a2708c8a5168e))))) (q (q (q (q (w 0x17b2654c751084a 0x228c4814e158476 0x12d41d684ee9207 0x16ac48143ad8962) (w 0x388614181b89c3f 0x20fa711c4231035 0xc5a712c7fb025a 0x123c4b44e2783fa)) (q (w 0x25a618184b10246 0x22de14388b71891 0x3322714cc4504d9 0x17c43de4e2b8be2) (w 0x78410585a29c5b 0x23d647a826c9c5f 0x30ca5fdcbfb0ea1 0x14943e44e3187a2))) (q (q (w 0x38ce4d9886a8f93 0x212a71ac2d10565 0x11ac56f47e58fca 0x38e602a8a969c6f) (w 0x3512131c2630801 0xd6c6b2440184ce 0x24b6147892c9a8b 0xcf26b2c2ed1ba9)) (q (w 0x15419f433d80aa 0xd0602a8340867f 0x1e0219dc0550675 0x154471478180aa) (w 0x311e2a88c4691c7 0xf325f7c54317dd 0x68c4fc43cd8a9e 0x34ee2a88d3a9bab)))) (q (q (q (w 0x2d8a53bc2b714ed 0x151c5214b6386da 0x35fe2a18d7e9487 0x2a72132c29904c9) (w 0x1546994a9d85c2 0x2e7e02a8b9e9a67 0x2922492c36b1249 0x152c6a14a4980aa)) (q (w 0x22862a388a09a87 0x1ec2625c5551895 0x150c39c47b180aa 0x2b0e02a8ac28e73) (w 0x2fb2468c1bd11a1 0x15543604bed8a9a 0x15162a286f68aab 0x18da360c54b1c09))) (q (q (w 0xdb469e46f78b0a 0x34be02a8d2e9a7b 0x366a6cac36b1b29 0xdb43e04d9b8a8e) (w 0x9961ae826486db 0x33423e0c54d177d 0x152c55e4bbf80aa 0x22861b788a08a97)) (q (w 0x312a2a1c5431661 0xdac4844abd86de 0x2cc65848e309213 0xe0a22ac54d08a9) (w 0x153c53043838a8e 0x15362a88b028a8f 0x311a2a7c425081d 0x13c61f4551884a)))))))) (q (q (q (q (q (q (q (w 0x122c1bd8b3e94c3 0x2a581cc8d08ea 0x846064b3f94c2 0x17c44384c0d95be) (w 0x2b3e56784a49897 0x311a668c00914c1 0xe1c4334e058e56 0x23b44758caa9c63)) (q (w 0x311a476c5f11a92 0x9844954cab884e 0x25060ec89409c77 0x210271ec2c10015) (w 0x177241ec83d097e 0xc1584e3f8816 0x198c08686608563 0x1e1c355888f0146))) (q (q (w 0x4362138c490f1a 0x19416089430e01 0x149c33d46ab9122 0x14443d7467b8c92) (w 0x29ec4ed84b08e03 0x4ac19e478788d6 0xf1c3bb478d86aa 0x390649388e28eef)) (q (w 0x2b6a2aac13d0aa9 0x147c4944e43896e 0x1b6400081d69253 0x100a000c6cd0566) (w 0x90413c405d80ba 0xace41e884a8483 0x9ea41ec1d91201 0x35da55dcd311576)))) (q (q (q (w 0x108c6234d318106 0x3916706880e9aef 0x9c2723c19b0fa1 0x29dc62c4e4998b6) (w 0xb0c51f8a778b0e 0xb0c49089fa9c97 0x39360d181809243 0x150a727c2c113e5)) (q (w 0x250c0054e518c82 0x39560d381809ca7 0x19042588b3d13e5 0x12fc25b8859109a) (w 0x395e725800a967b 0x371a51bc089146d 0x2d1a58bc517162e 0x26ca72cc309019e))) (q (q (w 0x155c3464e5b8a2e 0x397e727800a9cbb 0x1ce2730c3c710a9 0x37dc0054e638a32) (w 0xc0a732cbad1bef 0x399e26687e70226 0x1f9a734c081030d 0x24fc4264e479c8e)) (q (w 0x47a735c4b7097e 0x203a736c0d3035a 0x8e46ae418f831e 0x39be0d6815a9abb) (w 0x8dc738c2c10699 0x27e46b9818e9ce7 0xb3416d82dd0312 0x21543d4884e9ae7))))) (q (q (q (q (w 0x48c1dc811e8f53 0x1a6c6fd871a8773 0x58a6fdc00f01ea 0x2bc44de42dd85ba) (w 0x285c72184fc95e3 0xcba73ac8c70e96 0x3440ec82e30232 0x11bc45d8b810612)) (q (w 0x12dc2584119858a 0x1f4460c88249cef 0x39a44a1894d0e6a 0x214c28c85630ea2) (w 0xf1c6664825909e 0x21342278c81084a 0x1a9a666cdd50fa2 0x17bc1a783bf0a2e))) (q (q (w 0x8ec2f48b2b0bda 0x1a9c66688548d4f 0x113c25f88250ffa 0x162442c884f109a) (w 0x3412353c80f1c96 0x209623b83790912 0x61c4a189211372 0x1a9e353880f0012)) (q (w 0x1ff425f812d17a5 0x33367258859109a 0x158c34d83851bf9 0x2e5c07d80f511be) (w 0x214c42c884d097e 0x261a6fec9070e7a 0x237c07d80f5070a 0x31c454b4e79972e)))) (q (q (q (w 0x15f43cb8bd098e3 0x213442a8dfd089e 0x392c01d885310b2 0xec6fe88c69cf7) (w 0x9ea6fec16712c2 0x341c0e08dfd052a 0x39ec11d89a118ae 0x16243538e5d199a)) (q (w 0x2a5a666c84f1c96 0x1e4c59e816712c2 0x1a9c0b389610f7e 0x1eec56a83449a0f) (w 0x158c58b8751069e 0x70c45743458a2e 0x12cc183879506fe 0x1f9c15081130c56))) (q (q (w 0xd1425b84cd1cce 0x216442a857d0c82 0x20c5ec434590a6 0x12c468084b2915f) (w 0x241a28a53096e 0xd166838235199a 0x1efc3c98b3d1899 0x8ec30d827b12c2)) (q (w 0x59c1a285891342 0x8d449043458d4e 0xd161a282c3069a 0x186e4d0861b04f5) (w 0x36aa1a2c345109d 0xd1472f46a7889e 0x145c3bf88aa95ab 0x33364ef8c9c962f)))))) (q (q (q (q (q (w 0x2d644bb81d90226 0x340656a83450016 0x31c2683ce730015 0x285442c4c719a02) (w 0x216467988549bfb 0x12cc1bf8e4b90a6 0x2d640e18dfd096e 0x31c400589770616)) (q (w 0xd1456a8d071a02 0xd3411b8a76868b 0xd144908a778586 0x15441d4345909e) (w 0xe341ce874495ab 0x2e5c43d84a9094e 0x30960048c2490f7 0x24412c8251379))) (q (q (w 0x30961a28c2498e3 0xda240ecb5d1039 0x39e44248b5d9bf6 0x144c463873d0d7e) (w 0xec40e8a170a2a 0x210a40ec8c70e7a 0x250c40e881716ba 0x1cf4289851510f6)) (q (w 0x231c50b88ad0d7e 0x1fc240ec4bf0076 0x2132421c81912fa 0xd1456a8c71103a) (w 0x151c407481d984a 0x2a1c54b454790aa 0x21ee42684bf1093 0x2012424c3451091)))) (q (q (q (w 0x39d409e87b71086 0x2016463874b17de 0x2012421c4bf1c71 0x133402a88d9088e) (w 0x210c4268e390a2e 0x2702402c3451076 0x4f44f986351342 0x213428b88d91cea)) (q (w 0x201441d8a97097e 0x210e1a2881d150e 0x20f2529c05514a5 0x8e430d483d852a) (w 0x4f428b8e748c37 0x21344a18df30fc2 0x15452984bf099a 0x20f447981c11076))) (q (q (w 0x397440e88051086 0x22944de47e1868a 0x12cc70888d8900b 0x212425b84bf109a) (w 0xd1443d481d868a 0x1f8440e800b195e 0x210e56a8a96903b 0x21261a2884d097e)) (q (w 0x210a43dc3f107b5 0x1547254843868a 0x228c3d68b1694a7 0x132c26385990cb2) (w 0x214c02a87bf0ed2 0xdfc3068a530ba6 0x20ec72e84b70966 0x210c46c8e590386))))) (q (q (q (q (w 0x2a1a2c3451092 0x20741a288490232 0x76413c41198fc2 0x4644274345852a) (w 0x1440048c3e8233 0x2b3a3f0c34b1bee 0x14442848447070e 0x15f43f0834f1632)) (q (w 0x2076426885910aa 0x210e50b8d2716a9 0x10943cb85110d45 0x13c3e8862b0a16) (w 0x22440c38e690542 0x2a351c9611cbe 0xd6c23681c1107a 0x1ff4288850906ba))) (q (q (w 0x39941a78ba11632 0x15f4421881d0d46 0x21644298e5d10aa 0x11146838e5e8d47) (w 0x216432081190d46 0x1dac4cb83068d47 0x18a45aa87950226 0x207642988550afa)) (q (w 0x111c236800b088a 0x1f9c25984b106fe 0x12dc25f84cd109a 0x46442c86410d46) (w 0x44c100832e8d47 0x16a45c348438f46 0x2c62424c6610cfa 0x2c3c4264a538c82)))) (q (q (q (w 0x163c42a84a507ae 0x142c2238b550afa 0x285c33085110a12 0x20ec6da879f0c82) (w 0x2cf42c7c8c70e7a 0x214c3df879310b2 0x2b3e08c86a3150e 0x20ec02a858f10a5)) (q (w 0xdfc30d881c8b1f 0x2c46c84b3088e 0x1334735884d0fce 0x19042c784b7097e) (w 0xc0a2c7c58910b2 0x163c567481d819e 0x12922c7c1190d46 0x2b54463873d1902))) (q (q (w 0x213425f8e57109a 0x1424223847108d6 0x3532351c1190b1e 0x395c1a48471152a) (w 0x14f44264acf8586 0x163c50b84b7097e 0x2c5e35185110232 0x22ec31d84970de9)) (q (w 0x2b3c56a46f5858a 0x163c3518b170232 0x163e29287fc8233 0x2582351c4910961) (w 0x384c4274acf8eae 0x464567884d097e 0x2164728884e962f 0x314c0c48d3f069e))))))) (q (q (q (q (q (q (w 0x25cc59ec18f0aae 0x63c58b882501a6 0x46456787571c8a 0x2d767278e56962f) (w 0x213c2c385471b15 0x34ec2d88a888a8f 0x160c6408595094a 0x1a643b185470ba6)) (q (w 0x4f40be80f501f6 0x20ec427880f0d06 0x1efc3b489190c46 0x1d643958685117a) (w 0x214c42684bf0076 0x4f428b8af08a8f 0x254c41d884f101e 0x1d5c0058547149a))) (q (q (w 0x299442645478232 0x34c068844708de 0x1efc48c8547058a 0x39140c7885316ba) (w 0x46456787571046 0xd3c3804547962e 0x1a0e23a87e10a12 0x225c380c3d316e5)) (q (w 0x8bc67b4a6589c2 0xadc5328b5b0382 0x37bc42c868313e6 0x314c005896100b2) (w 0x63c0c48e450aae 0x35cc4f946838eae 0x1d5c629800b0d06 0x1a0e08c85570a8e)))) (q (q (q (w 0xd3c05580a91091 0xcc5a1815f02ba 0x190450a830b1cda 0x39ac6da879f0f5a) (w 0x314c0c4883b10b2 0x391406989610aae 0x1a0c7278757031e 0x2a672e81190a8e)) (q (w 0x143c1eb85871509 0xe1c3e184a48d07 0x111c235884d097e 0x62402c8def0d06) (w 0x63c2ab8c531c8a 0xb14596468390a6 0x2a4341800b08e2 0x1d5c4b0818f1c8a))) (q (q (w 0x2f92054c1190a8e 0x213c42a85478afa 0x281c29c468390b2 0x26b43418db90f87) (w 0x161c56a8437149a 0x8541158235016a 0x22bc02c80831a62 0x214c0c78e450312)) (q (w 0x8ae2ab8c53052e 0x3802341c11312ed 0x1a0c42c88550afa 0x341c16080d1088e) (w 0x391400580d310a6 0x227c3304683831e 0x111c1f388d91093 0x13f43de835106a6))))) (q (q (q (q (w 0x145c32087af1462 0x4f442c8b3d08f2 0x1e7c407884f1076 0x2b5452689531146) (w 0x63c722800b01a6 0x1d5c429822b0d06 0xf9e72e81190152 0xddc1fb85cf0c41)) (q (w 0x17c130815d0a72 0x76418d8d3f06be 0x344184830308d2 0x34c1f38a77058a) (w 0x63c14b822b0016 0x155c3ab8e4518a6 0x397405481190312 0x1ff40cc87d08457))) (q (q (w 0x28c41f1889e8333 0x254c32586490ac2 0x293450989030ea2 0x34e21f3c5171146) (w 0x25ec6f780b50066 0xa5c45780590106 0x11a453b868288d3 0x39142ab8c53031e)) (q (w 0x624054822b0eae 0x7022e7ce5d0232 0x39b442a80311986 0x2854315830b0afa) (w 0x34415c82a10c82 0x11b4687468381a6 0x24643c98683088e 0x162473588590f7e)))) (q (q (q (w 0x624234800b15aa 0x39142ab8c53031e 0x214c2e78e5d0152 0x173e08c822b0eae) (w 0x173c23882c501a1 0x3974234800b01a6 0x314c72280a90312 0x8ac3ab818f0aae)) (q (w 0x46642d80a98232 0xd2c115c04d030d 0x1a0e2298e028b9f 0xb32532c0230965) (w 0x6f40dd83051a52 0x3032182c5d119aa 0x9fc4114acf800e 0xb14237863c95e3))) (q (q (w 0x2cb62478120962f 0x142259ec3d30a15 0xb0c49d4b5d88da 0x308c220493b830e) (w 0x2e866b28da2970f 0x2b125f7cbb91045 0x27965038a8513ca 0x1422606ccb50699)) (q (w 0x30844424c2388ca 0x30964f38c22910b 0x382638c0cd01bd 0x386090812705c6) (w 0x20aa66ac9c31145 0xfc41ec49b5936a 0x343e71988689a03 0x213c42a85f11541)))))) (q (q (q (q (q (w 0x2a864e188570ffa 0x34c64e1813d09f9 0x10fc64f4d398f56 0x1eae4e187aa887f) (w 0x62c4074c9f8f82 0x2e7a0c5c7fd0fce 0xf1c4e1813306aa 0x1f0419b89b2973f)) (q (w 0x1de43a587ad0bba 0x15465688c71146 0x34fe1e389c30be2 0x206a6b2c0710dd9) (w 0x1f026b9c86b1b4e 0x1dd448583c71532 0x1546748d2a9533 0xde429c4ce99386))) (q (q (w 0x32a42b24d2b86ee 0x32a64e1842500e2 0x1f42549c9c31525 0x1cb454984251c9a) (w 0x14ec02a8851118e 0x1f426d1c9c30d16 0x36364e188511b1a 0x1bae4e181cd0dd5)) (q (w 0x2c942c283fd0f85 0x111c69c880e8f87 0x368c02a85110962 0x2152592c84f1386) (w 0x15452689530f82 0x34fc42a4d399386 0x368e2888b2510ae 0x213a55fc9c3157d)))) (q (q (q (w 0xdfc5e04da39b46 0x111c3d684ad129a 0x2afe2118abf1366 0x369e1aa813319d1) (w 0x1ff26dccb2510ad 0x2b1a6fdc5111b4e 0x2b9e4e18af715ce 0x203a6fecd711bf5)) (q (w 0x380e6748e01827a 0x2a141bf857b14d1 0x34c44298447095a 0x14dc6fe880f15ce) (w 0x14446dc8dfb0a6a 0x1da452689531b46 0x270c02a8b250f7e 0x108c5494ae790b6))) (q (q (w 0x4f442b8851101e 0x154463872d19d2 0x19dc5744ce99386 0x366c44c84c715a6) (w 0x21442d584230f72 0x33a41a8885710a6 0x228c48387830f3e 0x216c4e18055118e)) (q (w 0x2c942888ae70f86 0x1f42451c84f1b46 0x68c42b88511afe 0x231c48381810312) (w 0x1a2429d89c300aa 0x203a451cb251146 0x12c428884471a62 0x15452689531146))))) (q (q (q (q (w 0xea42dd48a39386 0x27242b08b6903f6 0x2a6421187510f06 0x215c42a88510be2) (w 0x2a664e1835106a6 0x17645b4837f16ad 0x25343ba86a11782 0x17c421187ad0f6a)) (q (w 0x1f023dac3c71366 0x206a489c9b31226 0x228c4274ae79946 0x29e65fb8a789147) (w 0x228a455c9c31155 0x380469c4b258ad6 0x14ec2888b5792fa 0x34ac24884ef0f86))) (q (q (w 0x328e42788a3164a 0x215a625cc4b10e5 0x2a6442888550f6a 0x328c32b8687109e) (w 0x2c94288858d0f86 0x13bc5ab884e8f6b 0x12444be84ee9533 0x20ac177859a96af)) (q (w 0x29fc2b08303080a 0x254c48387690542 0x231c3df8a490616 0x214c09e83e7149a) (w 0x380c1a98851101e 0x15ec10a89c300aa 0x2d5c42d85e70bd6 0xfc41fe84b70a22)))) (q (q (q (w 0x14ec2888a99109e 0x228c24885391a56 0x215a177c7b5164a 0x144434383e78f72) (w 0xbbc42884b700aa 0x26aa177c8a3164a 0x108c43547b58be2 0x1fcc0c9881a9147)) (q (w 0x64e4e18a170f72 0x1d0a4d5cd7310fd 0xe4c5024a7f878e 0x26d452d882a9533) (w 0x29143f84b259386 0x1edc48388711102 0x21523f8c9c3118e 0x63c4284a458f6e))) (q (q (w 0x328e069812096af 0x2142674ce4710a1 0x1eda69cc51107ce 0xb0c5914a87950e) (w 0x2aa44074b239472 0x2aa64e188550ffa 0x244a6b9c68b0a75 0x21543fe880f025a)) (q (w 0x2374554491390ae 0xd3c4894aa98a22 0x60455482c30692 0x14441778d731076) (w 0x14ea489c53b0ae2 0x18fc5414aa98ae2 0x293471687b7135a 0xbbc41d4a83878e)))))))))) (q (q (q (q (q (w 0x2a2e2458a8a9ae7 0x24864fd8a651241 0x352c62284010569 0x85411d800b17ee) (w 0x12c423785eb1b9a 0x208c1ff83f70d16 0x35cc4a389611552 0x2a2c29f83fd07e2)) (q (w 0x15ac4e189130a76 0x213c554853b0302 0x14fe4e18a828a77 0x1f441e384271ac9) (w 0x270c200885510ae 0x214c375882a8ad7 0x14a489cd4118b6 0xf1c6544a658116))) (q (q (w 0x208c3e788411507 0x8ac0054a8b908a 0x2bd47298a8b0696 0x1a1c2774aa99702) (w 0x213a654cd2b0922 0x6840d18ca91552 0x54c0c482ef0a22 0x2102554c53b0d16)) (q (w 0x1f3e40687cf1052 0x1f92406c2bf18cd 0x2bd447347e595aa 0x352e5d683491053) (w 0x6246a58ad50f9d 0x2e765d68b9c95ab 0x2b540d68af50fca 0x54c0c482ef0a22)))) (q (q (q (w 0x1f96554853b0d16 0xafc1ca89570381 0xd2c1a48b9d0452 0xbbc3f2883f15ab) (w 0x1f9629d868702a6 0x270c41182810569 0x288c66f81c0856b 0xafc15a8829045e)) (q (w 0x2a2c1a58349042a 0xbbc288843f188a 0x14ec34581530312 0xad655489611046) (w 0x6b425884470fe1 0x1a1c0c48511056a 0x2aa44b0853b0d16 0x1f3a15ac84f0fca))) (q (q (w 0x54c0c482ef15aa 0x47460d88d5035a 0xad429d868b1952 0x285c432443f9552) (w 0x144460d88d5087e 0x47425b8aa90312 0x270c15a868b1952 0x25842888d8c887f)) (q (w 0xad465481ad087e 0x2aa429d868b0312 0xf403586b0856b 0x242c20784fb0f82) (w 0x10942b28751129a 0x363221fc9c3078e 0x20341a446b191aa 0x144435847cf8696))))) (q (q (q (q (w 0x1ac634582b50302 0x35cc35882c3125d 0x1f960f48bd68d63 0xd0c005846f0c75) (w 0x7040ee8bf91202 0x2e741ae835b152a 0x1fc614b87e50d0e 0x1ac629d8d730d62)) (q (w 0x60435887f118a5 0x14ec34582b51ae6 0x215454187d08d63 0x20362638ae28fe3) (w 0x20a602c805f047d 0x12c425984470e91 0x2a0e25b87499386 0x215462d83c7142e))) (q (q (w 0x208c345851110a2 0x1ac415a818112c2 0x602545c84f1386 0xdfc25a4a95856a) (w 0x1edc39584470826 0x215462d83c70eb2 0x14444a28823152a 0x25ea54ac9c30d62)) (q (w 0x23441038c53041a 0x286c1a681c11276 0xb0c5b3835b06ba 0x2a2c15a883b152a) (w 0xbbc29d86b10d16 0x354a15ac687109e 0x2e743e7808d052a 0x2912358c18102a6)))) (q (q (q (w 0x1ac453b893b91aa 0x14ec17785111076 0x161c5038a85088e 0x2a1c42246b1856a) (w 0x2a1e2238a4494ef 0x29dc59189451489 0x144454284470d62 0xad42c38a0705de)) (q (w 0x19ae161866a856b 0xad642786870569 0x1ac64918b3b1799 0x215429fc53f10ad) (w 0xad4358868c940f 0x108c43f4a458a76 0x29fc4c289b290ff 0xd224c2c87110e6))) (q (q (w 0x34740054a778c6a 0x70411a8a2b0b8a 0x29dc1ad835d069a 0x12c4515c46f0c6a) (w 0xe544724a8b9076 0xa4c0348e1c952b 0x26145fc8e4500a6 0xd741a18a650382)) (q (w 0x2a545ce800b069e 0x19b41ff863b058e 0x2a2c27184d50cd2 0x20ec5158b6b0af6) (w 0x2022515c5110d12 0x80983ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(23,7969898751338826858631),(42,516155),(43,129207784546474),(46,71334740861516989502693515),(50,118209916428351),(51,9150666051479267508390),(73,95668115996815),(74,100065357193279),(80,299615645461891783584133873686),(84,74961887142613322434355294),(98,34456525915544701768908806),(107,959382181297463443),(112,65289816399338940839116936),(134,2454458798286957872592375752302606),(137,12416393279),(140,9150620989088540139614),(148,65288746582760457151651976),(159,17530531315172179787726854),(171,121508719665298),(197,86871888822305),(199,86871888371745),(201,72541379032605518549680190),(203,85768416796697),(204,85771571437601),(220,222104838832168),(233,727942899128487870845396770822),(246,614090803558139169737283010694),(247,32342344752903832729763857),(277,11476918411),(288,8633913992795529773222),(295,128452353101016640017219596),(299,130304208887976),(303,66497893785832964295467156),(305,16108069005),(306,8892389092256384262289),(308,3288653839),(344,17531416866987303042629638),(345,9150593984536695742522),(346,8966203115990731669719),(362,1819518574713471015),(366,8117414168679964450956),(367,134702188298408),(370,1058442681200779430),(375,1094496220117393467),(384,851280947035127974),(386,41210976806738123073608851340905463954),(394,299606879753503323454850826265),(395,2103172047373022330904),(405,136351858475160),(406,14698496083),(413,1414163272303001642),(414,1414163272303001626),(415,1414163272302936090),(416,1414162721943142426),(418,1085468127255675049),(432,1094503917638443174),(434,9187311815254539993232),(435,842274846889312426),(436,10551947470165694996494),(438,11437373169657520209951),(442,220457719136328),(449,8276050094276458852959615952977930),(470,9150593985088197378200),(476,55616786528941771397922950),(477,96768767614991),(486,12765628834200420605963),(499,1080917243057602622),(506,8117490741968861659293),(512,131951059410991),(535,13577312604388663763017),(543,2170458015767001518919945061367825),(545,131956429430928),(546,1058472370967634059),(554,104576326562183575138156550),(564,596753294081258281509347008651),(582,133605831123122),(588,56826155070416368893575308),(599,12416622650),(616,36271058496239748084465688),(618,136903762043084),(623,13355966599),(626,123709622419609),(627,9187437916593795080345),(630,9150634522432981614804),(636,111829881506892948152139803),(669,1094496220117393564),(670,133605361385687),(671,8966198542563457851454),(673,522470889196339260),(674,106394622413788640529014816),(675,13355960682153648021546),(676,29319808793396580555415574),(677,34760233285634986286137366),(678,6937411062853300212682059015684176),(679,12322861942083848118286),(680,12322888965331752198158),(681,1012721393541556220450100592650),(682,3357586677029776121873),(692,299616551934913576221182001177),(693,72544182901672624834076714),(711,10469777501),(730,4464621032526035189812),(733,36271648864101102147436584),(734,1010267275345448851108805279782),(742,1080992019110232231),(743,103366643671179),(765,1711418441103540269),(768,1044962122311082153),(769,1058458625931321514),(781,129207784300683),(807,1121529913046393045),(819,8707921672960638042284),(821,9187573047676185829559),(829,1711434386102722589),(833,34759827421229969580310534),(834,28991799358),(839,213856219643910),(840,4169446096401391386672),(841,216055242899462),(842,218254266155014),(843,213308745809960),(844,222652312666118),(845,224851335921670),(846,224853617901608),(847,27808651527893742229381134),(848,3481969),(849,121510465020114),(850,3547451),(851,111829881547431942942285874),(853,7932942225442484772927),(854,3350807),(855,3547417),(856,1040455223813529757),(858,3350811),(859,3383583),(860,2842911),(861,2547999),(863,3514655),(864,7018560508610361091499881717309471),(869,3318049),(870,216057524879400),(871,218256548134952),(872,216059672625224),(873,3187043),(874,103366643802285),(875,162181455118376),(878,3350823),(879,3186987),(882,3252579),(883,3023151),(885,3800308532600788828174),(886,232756908632441156741873614862),(887,279805883901564223847603159054),(888,1918682085339255078928),(890,9150679556779517862035),(891,1099011915513651410),(893,3449143),(894,10588710351726105116694),(895,3547447),(896,986401031759044747),(898,3121467),(899,423371354281492506),(900,2842939),(901,208923114831932),(902,10551929453568162258970),(903,218258695880776),(904,195168951697480),(905,3285347),(906,222656742391880),(907,3579064701153802666001),(908,396364600662482975),(909,224306009833544),(911,6774587279321063975440068133847110),(914,3023183),(917,3481935),(918,3514703),(920,3187027),(922,3383639),(924,284755528881373903497283764246),(926,3514711),(928,132505379938449),(929,1630365194696540234),(930,27506272503542194532073478),(931,1562812299193499698),(932,7969961764346053345294),(933,3514715),(935,1824024375511933004),(939,1302561),(940,28454928446),(942,27506272499037495259283487),(943,12322906983029065572432),(944,2842959),(947,35063091988392191936053318),(948,3449191),(949,3481959),(954,3383659),(955,32644945142686766466457614),(956,3481963),(957,2974031),(959,940869492838205937824014409800),(960,1414180314733232157),(962,1666398390298755122),(963,1094503917168582871),(964,123159933321309),(965,126455515504777),(966,1414162721943052317),(967,1974368),(968,8633913992245169733770),(969,3449203),(973,36272091640008665385730100),(974,100617260490887),(977,12550873269),(978,1013431426891849943),(980,12766200861172890746906),(981,2842686),(983,4464630031478080127036),(984,423371354281426970),(985,14630608971),(986,13355951674953587712047),(987,481935743771099198),(988,508960090381549630),(989,3383667),(990,522476936711864382),(991,28186492990),(992,1558304301117038618),(993,8966176092743901356250),(994,7708226808319567020413126003294265),(996,702640713217318993),(999,1094478076094832808),(1006,131951059804241),(1008,73148092724463036754485382),(1010,1040428282691068039),(1012,963870386016215063),(1016,70727473546648782568284192),(1019,711654509138894875),(1023,871575682010008341325995057232),(1024,981870484633411611),(1025,1058456975791464618),(1026,8486470648443270488198),(1027,8855419025868774957083),(1028,1121523314097250473),(1030,2454453841690544221455374980022290),(1038,116010826260627),(1040,61057653792539602598674478),(1042,8929260079450915225734),(1043,981863890114289680),(1044,8633859946850014077069),(1046,3468267135425726201894),(1054,1085468127255666827),(1057,1116995524341588031),(1060,7626485627525184335897074103386156),(1085,121510666264714),(1087,1080992560543703121),(1090,73450766923757856256327884),(1091,95667176218673),(1092,1504264404458881094),(1093,14832836817),(1094,91276186993368266130579473),(1095,3449209),(1096,968374537145278527),(1097,8264979067335235330075),(1098,1094503917638443206),(1099,119311441690777),(1100,1657386792527921249),(1101,65289669010057027776749704),(1102,13872496542763753201752),(1103,36573880323514957748928556),(1104,34155733486820580227538966),(1105,1080983763846643793),(1106,1035943925054292115),(1107,36573843375985812415176729),(1108,264946977058509177485732847630),(1109,436899746759032864),(1110,3579091737048506679328),(1111,1085463728873414795),(1112,36574286196931022201487422),(1113,74962367014719950362837190),(1114,11437499272096421175334),(1115,4169432586700812836881),(1116,71334740879533037279838348),(1117,133603012305043),(1118,3547423),(1119,1058448728514674830),(1120,91277699689437103546294314),(1121,133603213639863),(1122,1094478076094898346),(1123,28723363902),(1124,2482463),(1125,133603280773267),(1126,13208693013371295645766),(1127,1117026313418793143),(1128,74962366987671961165291689),(1129,10603716663),(1130,12215107647),(1131,14497235030),(1132,115456841883737),(1133,14497136726),(1134,12215124031),(1135,12618090910408166268998),(1136,1040440377856114857),(1137,11142315338119512449038),(1138,1044962120431952007),(1139,1094477525801844870),(1140,123706803478673),(1141,1711434386102509621),(1142,517290349550164463064450039035320150122540),(1143,14430118089),(1144,1062978716488294539),(1145,1085496714558021771),(1146,1906700021816972425492386522808334),(1147,1711470674684313692),(1148,10551974489564368805902),(1149,88521223381088),(1150,1044962122311065775),(1151,7895918098815776399390),(1152,96768768655499),(1153,4464580491881910616120),(1154,6752269527285920596104),(1155,3514721),(1156,255044061059643067450268180494),(1157,3383643),(1158,240188780772735502628699062304),(1159,3416379),(1160,2580767),(1161,1035927980456927274),(1162,3099395317540793450536),(1163,3481903),(1164,3449175),(1165,2810143),(1166,217903743633626957657296543758),(1167,3088727),(1168,73450730016758358320013486),(1169,1013431426757615773),(1170,3800452647788931833870),(1171,3547439),(1172,14020070494802197045277),(1173,1080993118353195178),(1174,96218878451851),(1175,127005875388591),(1176,9150593984536427307062),(1177,3579060207452397232153),(1178,3416445),(1179,4427475311459307946008),(1180,213310893555784),(1181,8633895968495844941906),(1182,842269349062525062),(1183,120411020517523),(1184,8670811988390934077609),(1185,11745353867),(1186,12215238719),(1187,1062978718233223343),(1188,1094504467595583658),(1189,12986944727638753280032),(1190,3383631),(1191,2892111),(1192,29319698067898341047541774),(1193,3416411),(1194,22367710486281730232893454),(1195,1085494517078286505),(1196,1044962120432017583),(1197,1040432130981970062),(1198,15100354663),(1199,133055537406035),(1200,11678236735),(1201,13208413754460270542886),(1202,8633787858466026315806),(1203,8634085096041432768608),(1204,65289927187904618030137497),(1205,8080597230179862085772),(1206,8265123215508995563547),(1207,842269899086766219),(1208,118761685950611),(1209,118211795427475),(1210,3468267126628559273998),(1211,102816686727315),(1212,129206173802669),(1213,6494024117452704669832),(1214,10671595673),(1215,119857237205085),(1216,136351858475181),(1217,995399433578709153),(1218,594281949282012738326394265660),(1219,3099395317538511470598),(1220,1918659564040838266886),(1221,32340684347767820887670790),(1222,13872496542212319518776),(1223,13872496542762679066649),(1224,1116979576859156510),(1225,3416435),(1226,91277847263391892178780174),(1227,1612380482732572742),(1228,186372858675272),(1229,1008927826727501980),(1230,13208332681418425950255),(1231,1711431637323751453),(1232,129207784038539),(1233,13872496541113814548536),(1234,7969930299079226622057),(1235,103915594293390),(1236,96218677321870),(1237,856727051368718126064448798779),(1238,3416427),(1239,3948026603128125538351),(1240,586835264369383258416033947662),(1241,1711429987989159996),(1242,136351656902713),(1243,8486321992267675230262),(1244,126458267320463),(1245,1035946125889568951),(1246,126458267320454),(1247,1040455773099180166),(1248,1163294),(1249,95),(1250,123709756620961),(1251,133605361377482),(1252,1657386792460615728),(1253,1013430327111729313),(1254,10469482555),(1255,118211594215559),(1256,69519950030907412308934790),(1257,123709756711122),(1258,14430126281),(1259,14698561741),(1260,101716571013289),(1261,123709622509772),(1262,15101272223),(1263,136351858401432),(1264,129755929460842),(1265,123709488251039),(1266,74962367014719950027464904),(1267,123709890977992),(1268,1843320),(1269,13872496542762007986201),(1270,128658296430691),(1271,133605428519127),(1272,1914089222441615402),(1273,1035928531555958918),(1274,17833685210871661313736710),(1275,136355885252797),(1276,87971601719435),(1277,133603213631654),(1278,133603213631658),(1279,123705729622155),(1280,119311374540934),(1281,129207382008013),(1282,118211191816345),(1283,8966198612382446215230),(1284,133605831172309),(1285,15100797081),(1286,123709756686493),(1287,124807925784691),(1288,101167352160403),(1289,4464634535077439062072),(1290,4464630031477811691576),(1291,3579091739248066805792),(1292,3468402267056396288026),(1293,1053945129088696458),(1294,436899197137535038),(1295,3357685765020355543046),(1296,127007620407462),(1297,130307833176236),(1298,10551947470165694996502),(1299,1049465169229701263),(1300,73448995856160252103032966),(1301,22747329098213754984032885535495314820247902183482),(1302,87421711687822),(1303,515043509127709532471063355532),(1304,1558298803491651610),(1305,29319845736440270149648410),(1306,1053967122072944819),(1307,96217938993297),(1308,1099011914909311159),(1309,1585329197751697440),(1310,7453250304036706566283),(1311,1094503914618151051),(1312,1085494518957400233),(1313,1585333595798052896),(1314,74962366987696152904417495),(1315,1035925232752582790),(1316,423370803921633306),(1317,28413114347620815381717014),(1318,27918057534),(1319,3579091737047298474013),(1320,100616656593031),(1321,299616249703467686362427654176),(1322,6789122479188067098759),(1323,226507180834876),(1324,129204025581643),(1325,3468267139824309649430),(1326,36573474423075646063656985),(1327,15975159621249294188566),(1328,8929210537651360358539),(1329,264948488252807805351311319054),(1331,1053958323832209555),(1332,13208413754460270772294),(1333,100617193595046),(1334,1040455771153162409),(1335,1121523315976364201),(1336,1121529913046130869),(1337,8966176093294126874824),(1338,1044962122311319752),(1339,1094499518182293691),(1340,534855084408654759800486330503),(1341,1058469622188753101),(1342,1612413468148555846),(1343,1630365194696540251),(1344,4169446097500903030832),(1345,7932514332894577639438),(1346,1117026313418997970),(1347,1053958317456187454),(1348,3357699280217485934598),(1350,1062978719844090060),(1351,12322934004627232448586),(1352,10551816850933027127313),(1353,1504321037227253840),(1354,1044962121572802695),(1355,436899197540089888),(1356,968386083560824967),(1357,1117012562409168989),(1358,12685074613),(1359,56831271429371022594851252093598662687),(1360,1080992568060379195),(1361,3210111812980367835146),(1362,4169446102999400841278),(1363,1558304301049438237),(1365,127005942538375),(1366,195164521971718),(1367,1053937981860438159),(1368,186368428949510),(1369,1032515441575013017177448480794),(1370,127000640020519),(1371,3468267126628559306774),(1372,14765744211),(1373,8966104026350548803723),(1374,25840670990358),(1375,534855080903534664225538138172),(1376,871584749101188862989887586336),(1377,940939013525358918276846411805),(1378,1080993118353596618),(1379,8966198612941531087050),(1380,12618009843415447429145),(1381,3357699280767241740306),(1382,36271648796553706417479720),(1383,1089990971020664967),(1384,87421443252359),(1385,4169455099202062680104),(1387,1657386792460812368),(1388,14765744203),(1389,14497275987),(1390,1558295504352436253),(1391,118211594018951),(1392,32342344752903832729690126),(1393,34457559077345613054541842),(1394,931039717331005828323848421448),(1395,1080992564033462302),(1396,113652604392412726822567977),(1397,1711431637659377756),(1398,8966203116541158547657),(1399,1666456668710273139),(1400,93469629595694),(1401,1121523315976626377),(1402,127008090284167),(1403,9150679564477508780242),(1404,1094504467595583690),(1405,1044962121573015718),(1406,1504253958830006342),(1407,123624987904019421229932562),(1408,6937420966373282454330931436748870),(1409,8929278094399113412746),(1410,129207382007947),(1411,1378133375638200343),(1412,1085496717980950733),(1413,10551929453568162258958),(1414,62871706699349633019265160),(1415,986406530055225478),(1416,14497275975),(1417,1630361895557636173),(1418,1657386792460353553),(1419,1094498968694874259),(1420,35062427860563494133268512),(1421,14020070494803673833564),(1422,70124486732194071539032209),(1423,65289816507440175504367752),(1424,127008761258150),(1426,9150404799259163901974),(1427,1089973926376063122),(1428,118761685852295),(1429,129205234262155),(1430,7969952822572371615880),(1431,129207717552333),(1432,129207784661197),(1433,225331384385906642155947089938),(1434,8597196169225585631392),(1435,1657386792259428429),(1436,202317723664461),(1437,127008090284233),(1438,120960977576075),(1439,8929210537651360358534),(1440,1094477526137757862),(1441,121510733349021),(1442,8560329705972183711912),(1443,1089973376687325330),(1444,1089998115900416135),(1445,12618090908207934595091),(1446,1121523315976511686),(1447,1585320400987529296),(1448,1044962122311344342),(1449,136903761952921),(1450,4280162592940142247998),(1451,123155906789409),(1452,102816619479187),(1453,7969817691493806317713),(1454,120960977658003),(1455,4243215057748501389374),(1456,1094498968963309715),(1457,86441664356074460052430873),(1458,130306826453197),(1459,133603280773303),(1460,1657386792460812385),(1461,1121529911972421813),(1462,1058456975657246890),(1463,53199119357155448965939336),(1464,8670987639222433071242),(1465,120410080870557),(1466,1711434386572542012),(1467,13208413748962376736809),(1468,1504264404458881038),(1469,819750800968704143),(1470,127006881923177),(1471,940870701837821535947617566792),(1472,133605160050835),(1473,133605361270931),(1474,1117015867454570701),(1475,8855477601807163850791),(1476,851282596369686674),(1477,133603213525139),(1478,133605428519059),(1479,1089990971155439762),(1480,9150666051479267909830),(1481,1544798451580682290),(1482,100067437764751),(1483,12618090910408166268950),(1484,1089973926376104075),(1485,13577348635934461657136),(1486,1094478076094832774),(1487,3948017612971300962333),(1488,7896026205551489114135),(1489,136901614297260),(1490,1117024664621359281),(1491,842273747646120104),(1492,104575551798932480008347677),(1493,68613440138143526198296711),(1495,130304812933276),(1496,123709488152729),(1497,129205167079563),(1498,648596970684858415),(1499,7933045760948537917454),(1500,129205167079599),(1501,1094503917571096746),(1502,1711427238203187229),(1503,11585037196439035723823),(1504,1504261105521393734),(1505,851283145454321821),(1506,103916399558813),(1507,1842004685268148230),(1508,1711418439962665013),(1509,1824007878944710662),(1510,123709890822301),(1511,12550840490),(1512,1666398390298886226),(1513,284755528844466903997535723546),(1514,133605831155925),(1516,1085463728873414798),(1517,129205234262191),(1518,1094503917571219669),(1519,1085463729074946190),(1520,1085463728604979342),(1521,1044962122311000233),(1522,1630361895557619754),(1523,1544801199621603384),(1524,8670987648019666911370),(1525,8670987648018593210506),(1526,409868252719071246),(1527,129205167079470),(1528,8966176092743431536844),(1529,1121529913046163637),(1530,7708187195749282681807231766986832),(1531,118761685377159),(1532,1040428282691272873),(1533,13023865240132715405329),(1534,1896072624640639014),(1535,100616522227758),(1536,1121523865061097589),(1537,120411087585480),(1538,8117414163180929843339),(1539,16309248215),(1540,103915862720668),(1541,103915862761628),(1542,8080642281020952273055),(1543,8966135548799832473746),(1544,1116992770998689846),(1545,1711431637256339501),(1546,1035948325248065670),(1547,1094498968963571890),(1548,12322888965331752443921),(1549,127005942538415),(1550,8523413684433464967302),(1551,131957301944492),(1552,1040449725651321031),(1553,133605428519125),(1554,1094498419207741640),(1555,129204025663563),(1556,1878064824006098994),(1557,1094502817254269129),(1558,1558304301049856026),(1559,15638126793),(1560,1067464173972209803),(1561,1080993118353580234),(1562,1080993118353318058),(1563,111610229284998),(1564,14429134919),(1565,127008760782983),(1566,127008291610834),(1567,1089991520709853330),(1568,1414162722278776874),(1569,30829600828698431366184966),(1570,86871082655759),(1571,1504258906229702670),(1572,1657386792259026961),(1573,1080992568462647392),(1574,981838050986803232),(1575,1008885488952279121),(1576,12617969311018801094687),(1577,123155906691105),(1578,12986944728738331623453),(1579,1085496717980573866),(1580,1117026313418735794),(1581,10603585551),(1582,164378196393990),(1583,17531121683048928624328710),(1584,1562800753113382926),(1585,124258908258418),(1586,213862662881379),(1587,842272098110234792),(1588,96217938935951),(1589,127008760971335),(1590,100617260753031),(1591,9150548930945954291766),(1592,954879131560116373),(1593,134154512908402),(1594,8929061901823173083271),(1595,96768433111086),(1596,11745353874),(1597,11745353863),(1598,4169446099150975762464),(1599,224308023345251),(1600,15436791879),(1601,10671562780),(1602,1094503917571063974),(1603,13872496542763753201720),(1604,6899915548466227757198),(1605,995415378779332754),(1606,128657559011466),(1607,6862977020473640075402),(1608,783713756001681542),(1609,121510666248348),(1610,1843312),(1611,102816082665614),(1612,1099011914909573335),(1613,537330963638765373199603695760),(1614,102816753746088),(1615,481935743770935322),(1616,101717107974310),(1617,7969714102104837218440),(1618,87420973490319),(1619,12483739711),(1621,12322934004626560786446),(1622,28454928443),(1623,1094501167717834886),(1624,1040455770549117063),(1625,1053962723757547658),(1626,8080642281020750913695),(1627,792729753027223687),(1628,96217066512527),(1629,788223404620783751),(1630,123709286916241),(1631,1085466478122492072),(1632,132503232192687),(1633,1085496717980590253),(1634,15089576277628300705802),(1635,129758144512139),(1636,13577348635934797389872),(1637,7969898751338826858641),(1638,1116995524341596312),(1639,981871587366625310),(1640,1089991520709369995),(1641,599232500292505206097327055048),(1642,3383358),(1643,13355929156955920621615),(1644,981871586695684126),(1645,1094503917571219657),(1646,1121523315976298665),(1648,614090803558139179633424580776),(1649,1040455771018829990),(1650,8043744303020015943879),(1651,1058466322579603590),(1652,123155504037921),(1653,1117026313418760370),(1654,6863017556719449718930),(1655,136904835522726),(1656,8892398125847945208020),(1657,34760565381074805980643366),(1658,74962256293718159898493070),(1659,842273747042107549),(1660,1008889887535603799),(1661,1117015867252736089),(1662,1080963972637270070),(1663,86441664369580860955156502),(1664,128657693294795),(1665,1302543),(1666,1035946675981058182),(1667,8670811988390866665606),(1668,14698561629),(1669,108203104088588605979025455),(1670,6899911046515666509959),(1671,114856808354507317928738876),(1672,8965941874773059690639),(1673,103367622207080622914215958),(1674,2039904),(1675,1630365194696540202),(1676,1058444880224018600),(1677,1044962121572728967),(1679,101167351849095),(1680,4169446096400049111057),(1681,93694038682141518159069203),(1682,1040432681274720431),(1683,14697603155),(1684,1040434330609311916),(1685,123160135155913),(1686,7626485627525553365355790273511464),(1687,11437499272096421175318),(1688,12765561280206010277919),(1689,708167594684214036332414230542),(1690,8486484121854260568154),(1691,1008926170479853643),(1692,1080987070703009854),(1693,12322888959833321889823),(1694,11437373169657520111647),(1695,508965587939713083),(1696,10603716655),(1697,100953940049925980071526414),(1698,102816485187731),(1699,1080965627274182828),(1700,13355951674954057474095),(1702,1099011913835569335),(1703,118761685672083),(1704,4169446097499694956561),(1705,792729753027199111),(1706,222657614946376),(1707,1094498968963342483),(1708,98967926202513),(1709,224306882388040),(1710,1058470171944280203),(1711,222109000056931),(1712,13872496542762075299913),(1713,1085494518957334697),(1715,10847144907794660253719),(1716,15089702393262884872232),(1717,1842038771873669164),(1718,102816284008587),(1719,9150666051479267631279),(1720,15100797085),(1721,1094496220117393594),(1722,1666447868389384290),(1723,12322934004627232448526),(1724,1040455773099180175),(1725,29319919523412165397839901),(1726,1914089222441812010),(1727,12987016787981838319633),(1728,1094477526070321287),(1729,1099011914439475347),(1730,1751932692720738310),(1731,4169401061505166196768),(1732,4169446099700865785898),(1733,8966135553199758000274),(1734,1008885487542714400),(1735,7708172336237054321208571025776666),(1736,792729753094307879),(1737,1751930493697449994),(1738,11437526291494759424041),(1739,28411933724469953783218207),(1740,1657386792460812336),(1741,1585333595798208585),(1742,10738720783),(1743,3911169165217732329512),(1744,1823983689688825871),(1746,8966176092743229816966),(1747,1094425293093298205),(1748,1585329197751689248),(1749,13651108587333000773682),(1750,1053967119656804519),(1751,7969898764532966391953),(1752,34760565381074806249078826),(1753,10551947470166701637663),(1754,27716730939),(1755,101167352111273),(1757,102816418250908),(1758,106394622792077815088644128),(1759,27202970889757340920266758),(1760,12618523254323059023903),(1761,282277532887434866873424109578),(1762,96768164479022),(1763,1711431636585504828),(1764,13208332681419566800943),(1765,1058448728514478119),(1766,1058458625931436205),(1767,1067455928037884060),(1768,788225053955334286),(1769,819741997224288271),(1770,87421711687819),(1771,1040455772226789511),(1772,132503232192657),(1773,1062978719373934731),(1774,16106922065),(1775,9664061455),(1776,127005942538409),(1777,8043744286519219970071),(1778,225330477396380492665574211590),(1779,8966158054153451397289),(1780,297137952068374072137322389544),(1781,103366643785867),(1782,8117490718327281189009),(1783,8080633258976881090700),(1784,6789217058629136621704),(1785,133602945179801),(1786,7969822201690503487641),(1787,846779546564903046),(1788,4243174508307478405146),(1791,1053962166686457949),(1792,86867525984283),(1794,1914086472320417806),(1795,98967926169768),(1796,931005871798913197877985361976),(1797,931005871798895159290219675704),(1798,83569393541151),(1799,1080990361923018823),(1802,1058470170803527819),(1803,508960090314440766),(1804,9150679564477508575415),(1805,1117026313419038930),(1807,36574175471425635465281592),(1808,14905478146905801613352),(1809,1080950778497736734),(1810,8043618171433854951451),(1811,3874072990348069928984),(1812,91279729200584229332049962),(1813,13577348635934730281008),(1814,4280153590688689913918),(1815,1040455771018895529),(1816,1035947767103152199),(1818,34456636605016344422055954),(1819,1094495120403849351),(1821,8855504637700055998634),(1822,842273747645841542),(1823,13355929156954108542991),(1824,15975362285431414972430),(1825,14429134931),(1826,86871619936289),(1828,11142545023349708636198),(1829,73148646198791157179727910),(1830,10671595665),(1834,10671562897),(1835,74962366969657562588397702),(1836,1089987120784138406),(1837,14020034461607534485564),(1838,16644964449),(1839,8486344547653704040582),(1840,15704219723),(1841,284755528844466903997535723542),(1842,846779546565206150),(1844,10671497355),(1846,6789108968389117878408),(1847,6936682920978861400204),(1848,102816619511955),(1849,1058448729051619475),(1851,14430126169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29961ca81e90b4d 0x2e741ae8cdd0381 0x20ec5158bf314ca 0x291415a8d0105de) (w 0x2f9442a4a2b8a76 0x21442b187510eea 0xd2c24c82150312 0x232c4e184b70af6)) (q (w 0x10441e3887e8933 0x126243fc9c30826 0x138c5b586890a22 0x20ec25884d507fe) (w 0x29dc177853b148a 0x215a1ffc2ef1076 0x261424cc855157e 0x2c6253bc5110af6))) (q (q (w 0x2a2e4e1863b0c7e 0x12d4034837f10fd 0x2a2c473834300a6 0x158c3a8894d069e) (w 0x3984486487f9386 0x604722887f088e 0x12dc27189851386 0x5641a78d0114ee)) (q (w 0x15ec41d83ff02a6 0xbbc15a853b0d12 0x169243fca450a22 0x171443f839503c6) (w 0xffc1ad835d0382 0x14ec52282ef1076 0xd2c10a856a87ff 0x15ae41181810346)))) (q (q (q (w 0x12c431986010ce9 0x239c11781c10b8a 0x20ec5f983490696 0x1264428460195ea) (w 0x14443448601069e 0x1fcc0758cfe8933 0x18064e188371036 0x12dc4a2819310a1)) (q (w 0x25142b584e316ce 0x15ae344851116ce 0x24d430089b310a9 0x158c3ad8753117a) (w 0x208c0c088511c8a 0x270c27184b7128a 0x15ac1a781530cd6 0x28ac1ff883b0932))) (q (q (w 0xbbc2888a450d12 0xffe42782b50a76 0x233c6b888d5140d 0xffc2c3883b0a22) (w 0x1266177853b056a 0x213c24c82b50d19 0x6022b5c6890933 0x180663d8b9d02a6)) (q (w 0x21c229fc8d50a7d 0x12dc271853f0326 0x111c49d419391aa 0x15ac30081930962) (w 0xad424c82ef1076 0x12c20c9c5110a76 0x2a1c31b42b5950e 0x25142c382b50cd2))))) (q (q (q (q (w 0xffc24c85110326 0x31b449e834c8327 0x161c58b89210586 0x126441d81930cd6) (w 0x213c1ff858705de 0xad624586a28327 0x30d41a686350961 0x14ec29b868b13b6)) (q (w 0x251a177c193046e 0x14e21ffc3fd07e2 0xbbc1ff8499856a 0x2cea177cd730326) (w 0x14fe2c289e51246 0x7342cb857b1869 0x214c415895d042a 0x1da42b881811226))) (q (q (w 0x1a2c29f8d730f7e 0x2514411853b0326 0x395a29fc9c305de 0x248c5e68b811652) (w 0x64c29d853f1c32 0x61c489453f9ae6 0x12c4237800b17ee 0x13bc4be89128ad7)) (q (w 0x85411d82b50ad6 0x14e41fe83f10bd6 0x34ac6b9853b056a 0x14fc3e182ef1046) (w 0x37cc0e0453b8326 0x24844fd84ef03be 0x37342f5823b1cbe 0xad429c83fd07e2)))) (q (q (q (w 0x14ec0c987c31a56 0xbbe6b982ef0a7e 0x24d447b44ef8d12 0x12dc4a28d388a77) (w 0x8542b588228a7f 0x1a1c2f5853f0476 0xff41778d7307fe 0x1f0c15a853907e2)) (q (w 0x230a1ffc4ef0326 0xfc46b98dcd1746 0x13bc17782b50a72 0x2cea0c9c3ff0326) (w 0x22a442a42ef99b6 0x2540c343ff8ffa 0x109c03886ee89df 0x14fe42b87d10802))) (q (q (w 0x28622b5c6e50ef9 0x333c40c46019386 0xf1c63084fa8c67 0xad4669466b9386) (w 0x1e0215ac1930962 0x5da351c9290e0a 0x270c0bd41779386 0x12964e184a482f7)) (q (w 0x158a2b3c9c30acd 0x270c0bc45639386 0x5f64e1817c82f3 0x13f227fc9c309fd) (w 0x270c27d44fd9386 0x15964e1856489f7 0x12a22b0c9c30ac1 0x270c25544a99386)))))) (q (q (q (q (q (w 0x129e4e184a68957 0x103a280c9c30a01 0x270c208440f9386 0x10364e1840c8823) (w 0x25d2209c9c30825 0x270c50b46e59386 0x1c164e18a148ddf 0x29723bec9c314b5)) (q (w 0x270c50947c39386 0x1a164e186848fe7 0x29323dfc9c30f7d 0x270c463487f9386) (w 0x1d664e187589153 0x2922461c9c315fd 0x270c58048c79386 0x24864e18ab691ef))) (q (q (w 0x2bf2494c9c31585 0x270c38f493b9386 0x25d64e18db48e3f 0x2ea2456c9c31159) (w 0x270c55249859386 0x281e4e18cf293cb 0x22c2509c9c316a9 0x270c37648b19386)) (q (w 0x1ef64e187bc8ddb 0x1eba50ac9c31a65 0x270c38347af9386 0x285e4e18b628e0f) (w 0x32b250cc9c31aa1 0x270c6c44a2b9386 0x29264e18d8e948b 0x2a024d7c9c3135d)))) (q (q (q (w 0x270c5594a4d9386 0x29764e18d9694b7 0x35ea53bc9c317e9 0x270c6d84a819386) (w 0x20b64e1882c950f 0x2422492c9c31249 0x270c3d849099386 0x2a2e4e18df88f63)) (q (w 0x387a47ac9c311e9 0x270c7164aa59386 0x22de4e188b69553 0x31522a7c9c30a9d) (w 0x270c5604ab39386 0x240e4e18902956f 0x294a527c9c3149d 0x270c0544a539386))) (q (q (w 0x2afe4e18e4a8153 0x361a3d4c9c30f51 0x270c5254ac19386 0x24364e1890c9497) (w 0xad208cc9c30231 0x1cf425449c393ce 0x1fa45d0880a9587 0x2b560d287fc8fd3)) (q (w 0x1cec57ec72b0825 0x20ec1aa8bbe95ff 0x12aa580c8550ffa 0xe1c255491b9236) (w 0x7c600f81f0962f 0x9ea384c7091309 0x21824c2c279144e 0x5ea513c3c71a86))))) (q (q (q (q (w 0x2c442084b1980de 0x2d5602c815c9647 0x162a5b1c37f0821 0x2e9c1038a6d1282) (w 0x79c60d830913be 0x2e0603f841096d7 0x159202ec60500b9 0x5e2302c4170a2a)) (q (w 0x81c6db4ba18256 0x2ea621185669747 0x2eb623e80c7130d 0x121e24380bd130d) (w 0x7842e0831f1639 0x2f5e4a78564963b 0x5da402c0071009 0x2f6072810f017a))) (q (q (w 0x12fc45489070ac1 0x315603f817c97eb 0x5f4630c6bf1151 0x48444580b89953) (w 0x333e49a887e995b 0x182c131826102c9 0x57408b80b884c7 0x8dc4d44cd380c2)) (q (w 0x33ce0de85d099bf 0x2b1267fc21f118d 0xa1c4464d018a06 0x24aa446c1671a82) (w 0x1d842094d1d8d0e 0x5c60b881750f52 0x254c20981730f51 0x12ac39d87370e56)))) (q (q (q (w 0x35c43fe417182e2 0x5c4407851f02e7 0x145c428417589e2 0xe1c2e983c702ea) (w 0x1a7c03489c082eb 0x174c1e3817102ea 0x216a0b8c4f1070e 0x5d626284c11a2a)) (q (w 0x13043f381131a3d 0x21464087d112a2 0x1a424d82c10016 0x1d863ce89f28d3f) (w 0x20ec4b087a31911 0x2e5c427479d80aa 0x12be02a84ae9383 0x27ce46a8db712c1))) (q (q (w 0x2132699cc0b1201 0x34e6223844f1376 0x203c69c8747154d 0x258460d88530afa) (w 0x1a1c42d474791aa 0x26cc5ba8857154f 0x21541a7850b0a22 0x302c5d3826111e2)) (q (w 0x216418180051cca 0x27cc46a823519ee 0x34e64b080551076 0x13c3a18bdf10ad) (w 0x1de43d68d39077e 0x21542be87950f76 0x302c5d3826111e2 0x33dc18180051cca))))))) (q (q (q (q (q (q (w 0x15441d89f3046a 0x23544b08c1b10a6 0x29844d3479590b2 0x1e5431784471376) (w 0x21542be8747109e 0x1ff4605826111e2 0x240028cf71cca 0x2e9c1508c1b10a6)) (q (w 0x258411a88590606 0x15441d89f311aa 0x15441d823513fa 0x5c23a3c8d512c2) (w 0x25dc0054795889e 0x258402a883b03ca 0x21323a3c74711aa 0x1d1c18349bb8f2a))) (q (q (w 0x319c257874791aa 0x25840ec80551076 0x20ec184834d11aa 0x2562257c8d500aa) (w 0x2dac6448cef0042 0x2144213893293e7 0x203c343868910ae 0x24ce3a381130fce)) (q (w 0x1904254891f13d5 0xc2c499885b098a 0x20ec46a82c310b2 0x44c3f380ed00aa) (w 0x32043e8880f0e8e 0x25844f9879d010e 0x2c17f82b70586 0x20ec46a84af0582)))) (q (q (q (w 0x1d1c089849b00aa 0x5c45f588548f3b 0x15441d84f1089e 0xc2c320866482e3) (w 0xbfc644491f8e8e 0x23543a384af056e 0x24ce02a883b12c2 0x2152338c6710e8d)) (q (w 0x1e7c4a087bb1b56 0x216c197891f040e 0x2b7c25b84470ce2 0x1e74426893317ee) (w 0x2c42c89f310a6 0xb0c15b82c105fe 0x15441d84af0542 0x1d1c08988d512c2))) (q (q (w 0x39942978362895f 0x26ea338c50b0f46 0x2144338884f104a 0x20ec5b588530152) (w 0x2400288d500aa 0x216c2578961009e 0x21643a3811313be 0x21542c489a08ce3)) (q (w 0x12bc089867116d6 0x20ec46a874712c2 0xbfc699467180aa 0x141a68e6519ee) (w 0x8d44fe86710642 0x12bc46a874712c2 0x12be49980551076 0x2b52338c2590381))))) (q (q (q (q (w 0x1d1e28b88510a3e 0x8d464b89a90381 0x2724392840e8f3b 0x1f442008ddf084e) (w 0x94c0e048d590ae 0x27f45b381e1153a 0x842d2491f93f6 0x83c5ac8a610016)) (q (w 0x34a43d181c103c2 0x12bc0c3891f0936 0x1692499c0551076 0x8408989df0cde) (w 0x2cfa4a0c01f1a3e 0x1f84129834d0582 0x247c499894112c3 0x15441d81870936))) (q (q (w 0x315c61a4933895e 0x1c58182311283 0x61c24d8961000a 0x162425780551076) (w 0x6941b149619266 0xadc34f89a990a2 0x24cc0c08189069a 0x20ec002818712c2)) (q (w 0xc224ddc4af00aa 0x61c00f89bb0686 0x26ee25780551076 0x1ca448c81750949) (w 0x14241df84470826 0x12bc0c380690a16 0x216c320810c93e7 0x17242e588570802)))) (q (q (q (w 0x15bc4f383bd0b52 0x6a43f389f30ada 0xd245d3869f10a2 0x32043e888231376) (w 0x21404680210032 0x61c034849b000a 0x15441d81810312 0x258442c8933095e)) (q (w 0x15be1908302821b 0x7042b781191351 0x1f8459f82c1153a 0x61c24d8961021a) (w 0x12bc02a883b0302 0x9d43b0410d9266 0x43416189fb13fa 0x15441d81871266))) (q (q (w 0x19043b3410d895e 0x12fc4a8456f92ba 0x624034856f10a2 0x320404487d10302) (w 0x21642be84470936 0x25140458c8d08e2 0x12bc0c3810d012a 0x176a2b7c85510a6)) (q (w 0x215c2f88cab0ef6 0x1a42b7885b0d0e 0xd3410a80890fa2 0x323423888590afa) (w 0x214c0c380950116 0x4344a28bb910aa 0x15be02a883b095e 0x2f6c2f48153175d)))))) (q (q (q (q (q (w 0x16242848c8d046e 0x6042b782c7019e 0x25140c3808b012a 0x15441d84af021a) (w 0x15944a7854e8adf 0x15c442845c9884a 0x143c28883bf0b92 0x1a45dc80cf0a12)) (q (w 0x1f4404a81810312 0x61c08689450112 0x213c25780551076 0x162c13a89be8ecf) (w 0x32340678471069a 0x234045856f0ece 0x61c0868945012a 0x12bc02a883b109e))) (q (q (w 0x1e3c42b410d8936 0x14ea2b7c427084a 0x1d1c32087850542 0x20ec086844f095e) (w 0x12bc0c0899300aa 0x1d9e0c084ae8a77 0x287c4be80e70fcd 0x43428c85130ffa)) (q (w 0x2c1c316477b895e 0x1a644c686430df2 0x18b61e48055143e 0x6a43f380f11a25) (w 0x20ac46e87ff10a2 0x434278849b095e 0x28c08389ea8df3 0x215c68988870c82)))) (q (q (q (w 0x6a434587e716d6 0x20ec0c487ff10a2 0x13c424d84af00aa 0x26432b8623021a) (w 0x104464081810df2 0x1d4c35487270e6e 0x12bc2b7853b0f42 0x79c2d340a38936)) (q (w 0x237c1c0862c820f 0x1d5439a87bb111e 0x3bc48685630ea2 0x398c5e985190262) (w 0x21443f38cf90ffa 0x6240d581a70346 0x1d9c086844f095e 0x4c60c384ae81df))) (q (q (w 0x3bc3e880a300d2 0x39c09f8a328147 0x2e5c1e4877b01cf 0xe044a68735081e) (w 0x5142b389510ea2 0x1f9c0db84250982 0x347c04281130fa2 0x12bc0b38055001a)) (q (w 0x624428810d089e 0x39c39c40ef80d2 0x13044a885170712 0x1f4404887e70076) (w 0x1540a28e4d12fa 0x624086844f02ce 0x21440c380690302 0xc746dd40e7895e))))) (q (q (q (q (w 0x39a400582c10606 0x60402a883b036e 0x2db209fc4af128a 0x2443f88231009e) (w 0x4fc08981a71a52 0x3bc07387fd0a32 0x20ec0c081870312 0x208c08684af00aa)) (q (w 0x2152073c94510a2 0x1d8434f87951342 0x20ec0c081870312 0x214408684af00aa) (w 0x39c2c48853128a 0x22c0b840e78c46 0x12bc42985890262 0x19aa077c623021a))) (q (q (w 0x215446e81138e8e 0x20ec4df8beb03ce 0x434278849b00aa 0x1094045808d00d2) (w 0x4fe25780890fa2 0x1a1c4838d7f10ad 0x237431781890f2e 0x162c5dc8e730542)) (q (w 0x31a43e8813f0af6 0x188c02a883b0112 0x3bc428810d089e 0x12bc0c380e7095e) (w 0x17aa073c0a310b6 0x13c02681a51b9e 0x15441d800b0302 0x1a2407340ef895e)))) (q (q (q (w 0x1d82051c0a310b6 0x20ec4a282c3123e 0x39e257818700aa 0x1d8c3af858117c9) (w 0x1d4434c894d0eea 0x252c0f7806b007a 0x109402a843f14c6 0x4fe3a384ae80d7)) (q (w 0x27ec46e818900d6 0x2ee410a827510aa 0x1f4405d82c71716 0x2144098808918d2) (w 0x12bc0b380551076 0x28c42c80e7021a 0x340c207406b8d12 0x39e08683c7095e))) (q (q (w 0x43c27f814b1365 0x1c9c3578953126a 0x215c21380e70e5e 0x20ac4da80f10d16) (w 0x1f440c4810d078e 0x13140d287fd0356 0x216c25781a90fce 0xc0c1008ccc81cf)) (q (w 0x15441d82c313f6 0x52c3a380e68297 0x39e257810d0352 0x12bc3b381a90295) (w 0x214c0508c948297 0x3c44a18beb0b0a 0x52c4158945136a 0x39c3f38855098a)))))))) (q (q (q (q (q (q (q (w 0x13c425787670352 0x216c02a883b021a 0x4c45c580948143 0x15441d8945046e) (w 0x27ec421830281cf 0x52e02a883b0586 0x4fc53140e781ce 0x12bc03480890fa2)) (q (w 0x12bc0c389450312 0x21540508851021a 0x28c42c806b01ce 0x2164035814b11ba) (w 0x8040e0406b8146 0xc0c12982e10143 0xb0c4fd89fd16ce 0x39e02a883b0147))) (q (q (w 0x15b44ed857500b9 0x208c1e388d50e92 0x1d1c694804f00d2 0x347c04880e7104a) (w 0x6ac03289770d56 0x21340c0884f030e 0x12bc02a883b00d6 0x174077885480bb)) (q (w 0x1944bb8d1f1122 0x20ec035884d030e 0x13c4e284af00aa 0x1aac0c38d1f0122) (w 0x21340c081ab00ca 0x15441d84af00d6 0x39e045879c80bb 0x61c4e580cf0129)))) (q (q (q (w 0x1744a28cb5069a 0x12bc035884d0302 0x44a077c0551076 0x1f443458857084e) (w 0x2154077884f0356 0x251425781811772 0x17403480551076 0x278c22384af030e)) (q (w 0x3be257806b109a 0x12bc03589e31099 0x43406784ee821b 0x176257805d01de) (w 0x1f44077c425176d 0x1a404a8089019e 0x21340c081890262 0x17442884af00d6))) (q (q (w 0x25e46944095928a 0x213c41285170fe2 0x208c02e88510312 0x61c6528d1f0d56) (w 0x20ec03289770302 0x12bc035884d00aa 0x1e14271885a821b 0x6ec01a87bb163e)) (q (w 0x6dc60483770ea2 0x14440a985410aca 0x111c086850b08be 0xa840c48bb70696) (w 0x13c026806910b2 0x10943558d1f1922 0x6040c38ca50fa2 0x20ec03289770586))))) (q (q (q (q (w 0x12bc035884d00aa 0x19602e8851012a 0x6240b3813f087d 0x2ee442a805d10a2) (w 0x5140328891128a 0x21340c081a30fa2 0x12bc02a883b00d6 0x22457087d0812b)) (q (w 0x215402e885100d2 0x213c04a87fd1772 0x1944488945181a 0x20ec257806b109a) (w 0x176257818700aa 0xc0a032c44f0c01 0x246c0be406b8636 0x43620a840c812b))) (q (q (w 0x20aa089c06f081d 0x15f444041318646 0x52e1378822827f 0x5c619383250381) (w 0x68e3f380f11055 0x6de1268249067d 0x12aa0f7c911067d 0x1e4c3df443f889e)) (q (w 0x1a843ac44af8c56 0xe161c2859489df 0x14ee26280ed094d 0x37422b7c51f1b4d) (w 0x128c2094575845a 0x103a316c72d02fa 0x30a443f466b944e 0x14041e68de48d3f)))) (q (q (q (w 0xe044a9851d0a36 0x1d7443f87b70712 0x12aa1e6c44f078e 0x1aa6280817d0816) (w 0x2da355cccf1365 0x1d6237cc087004e 0x14dc6f6473593e2 0xb601689048e6f)) (q (w 0x153a39cc5170ac5 0x10dc05c4755878e 0x6fc14e443780c2 0x1fc0bc429d837a) (w 0x1dd63bc87588ecf 0x1dee2f88cd514ad 0x16923cac4231499 0x7c413c479796c6))) (q (q (w 0x33c16541f184f6 0x1e8639688a88f3b 0x103a39ac3c70e69 0x257c3d447bb877e) (w 0x1fc653488528fc3 0x1ffe25c84bd0e35 0x210e41c89a31065 0x1c6a3afc7a10ebd)) (q (w 0x22aa20fc41f0832 0x274413f48918a4a 0x237656188a891ab 0x15445648df870e) (w 0x244632087bc920b 0x1a5a48fc7450949 0x21fa499c35706b2 0x1dd42ef494580ba)))))) (q (q (q (q (q (w 0x252e27285788eeb 0x211a4a7c0fd1055 0x2142423c86b027a 0x98451149519c1a) (w 0x258652f868492bf 0x2fe24c6c6410c55 0x11ec22e49a3852a 0x2c324d4c4a90956)) (q (w 0x299c64649bb87de 0x6b466549c58012 0x2fe42c48bea9397 0x337c11b82930106) (w 0x494052812293a3 0x21ee43d85e6814b 0xc0a4f1c07f0825 0x2c3a4f5c31b056e))) (q (q (w 0x2c2a4f8c4b117ee 0x143a48dc0fd1236 0x1efa4cdc50b1336 0x32fc13c49f397fa) (w 0x12ba511c2b7068a 0x2e4c25344af8afa 0x1742008e28944f 0x39144a888149467)) (q (w 0x259e4b3886e94af 0x297e40c8b691035 0x129a530c4c10f8d 0x1efc48c86ef1a4e) (w 0x10fe1c3843e94c7 0x22a24e0c9c11099 0xf542f54ac380ba 0x2b8655e880e95ab)))) (q (q (q (w 0x314a583ccd91029 0x2c360c48b5716aa 0x21ca58fcae11045 0x314a3eec7dd189e) (w 0x17a2439c189015e 0x31841b44b3f846e 0x2d8e1908de686d3 0x1f325b5c4270821)) (q (w 0x80464e47cd80de 0x2db61df87428403 0xe761ce83a10c21 0x234e0b388d31951) (w 0x13045c9c0f10951 0x7040ec8240975f 0x90648c87be83b3 0x12922cec59d0b99))) (q (q (w 0x12bc42c45cd888e 0x2c82257c85510a6 0x99c4e24bb783d2 0x2f4e25f8562938b) (w 0x2ca22e6c3870b99 0xc1a594c37d09aa 0x104a5efc1df0642 0x6343e84bfd95b2)) (q (w 0x25420c6c7fd101e 0x8c462b49518206 0x30a618d8a10981b 0x2c7260ac0071829) (w 0xdac4604b1d8536 0x1cde0d887369183 0x2e7a5d0c0551741 0xddc54c4b9f8a3e))))) (q (q (q (q (w 0xdbe1b788f49533 0x292a47ac05d157d 0x174724405580aa 0x2afe0d68cd29497) (w 0x11a2257c05d095d 0x17429f4469835a 0xffe02e83fe8a7f 0x1baa054c6570151)) (q (w 0x174592436b86d6 0x250611b89408dd7 0x1822182c3b70609 0x1bc48d460984c2) (w 0x3f458b4b25870e 0x313e56c840e962f 0x319e0268bf70015 0x432609c3531825))) (q (q (w 0x4ac0f7410d877e 0x38c442e4c899742 0x1672335c66b0822 0x1e8465543af875e) (w 0x3276396840e8b3b 0x1d421ecc3ef07b1 0x1f243774ca999aa 0x25fc1ff47c9915a)) (q (w 0x5e21ffc84f10a2 0x2a3227ec4fd0d72 0x97c0af46b98c16 0x32fe18887f284bf) (w 0x2f8e5f1820b17f1 0x2852616c13d1859 0x7c20f7c80103de 0x38940bc4ccb845a)))) (q (q (q (w 0xb1c31e4a15942a 0x7fc5354ccd88de 0x333e1de88b894d7 0x334e0038009011d) (w 0x1cd2630cc6102f1 0x336643288711896 0x31267cc4251155 0x5845ab40c5859e)) (q (w 0x1afc3b342cf8312 0x10041b747679152 0x124c32a436f988a 0x195644b8ca28927) (w 0x213c3e885551075 0x340e02e880f0aab 0x1e42689c4cd0fcd 0x2b7c13e4d3383d2))) (q (q (w 0x23cc6d64d3983ca 0x2c480883d0382 0xb143468cc11a72 0x1a2c31d86370576) (w 0xb1c6c148f38c62 0x35061c384a49a73 0x95e2f382570bd9 0x132426783130629)) (q (w 0x15e4663887a8627 0x1a2c08c8850862b 0x12fc55344c98d0e 0x77414a8212899f) (w 0x20cc07e881690f7 0x20cc07887ee9a87 0x21426a5cd41094e 0x340431b41998332))))))) (q (q (q (q (q (q (w 0x10341f2871e9a03 0x12941c38d429aa3 0x6840c14d43894e 0x159c20e8d5a8307) (w 0xdfc2524d658ac6 0x35ee0f4827e9ae7 0x1a8a6bfc0d302b5 0x31bc42146a38556)) (q (w 0x1c414389089087 0x214c5cd885a80e3 0x2bf43ac4b9b90ae 0x31be1e3840e95fb) (w 0xb8e09382e30241 0x20fc09687f70ff5 0x1eac3f047f79002 0x18b635f862c8f57))) (q (q (w 0x214a3f0c21f0f61 0x100a3fdc857154a 0x16744294801809e 0x22cc6404d8380de) (w 0x171c44a4d8786fe 0x2aaa2e3c37f1902 0x100458a4aab8646 0x64a58ac8570fa2)) (q (w 0x1c6574d89938e 0x87403b836a995f 0x348e07b8d2280ef 0xfae1f183eb0bb1) (w 0x363e0fe81f50b2d 0x12c2671cce300cd 0x12c26cbc46109ae 0x20d25eac46117aa)))) (q (q (q (w 0x12fc45649b7936e 0x1bc70286bc9b47 0x23026d3cb19084a 0x372c41d4dab843e) (w 0x289417d8dad80d2 0x17445e86ff11f2 0x25444da805d0d0a 0x1f9c41580eb0aae)) (q (w 0x4401e8dbe9b63 0x5dc05e82fb1a5e 0x22f435786ff11f2 0x190455986650f4e) (w 0x155c4a884cd00ba 0x34bc6d640bd81d6 0x22f437f88f905f6 0x2f26d6c0eb00ba))) (q (q (w 0x216c6d88dad0eb6 0x2f63f389b51056 0x263e3d38641131d 0x4403983a7090d) (w 0x5dc088810f05f6 0x22f435786ff11f2 0x159c2b183e9131e 0x155c4a884cd00ba)) (q (w 0x2f44118ca901d6 0x20ac42d87e700ba 0xf1c5434073936a 0xdac4118beb10aa) (w 0x2f6278885300ba 0xdfc087c72d0825 0x2459341119152 0x215c2668aa6874f))))) (q (q (q (q (w 0x25fc3a88a3b0dde 0x393466a88510fce 0x17404881ab034e 0x2460c08189030e) (w 0x13c43118acf074e 0x3bc42843a7830e 0xd340678d4f0aee 0x31a404487d10312)) (q (w 0x61c0348181074e 0x2f408885a681df 0x8dc42a858b078e 0x1a4311805d04ea) (w 0x134048804d042a 0x188c4158acf01de 0x80205ec18709e2 0x9d404840ef8462))) (q (q (w 0x2b3c026800b16b2 0x61c2788623017a 0x12d41bf8bec8123 0xf1c3a38749171e) (w 0x44642a805d109e 0x1a1c42b84011a41 0x14441a787af10b6 0x604088850b0b9e)) (q (w 0x2154051885900d2 0x208c00f800b009e 0x32943e8805d18d2 0x30221d3c1871ce2) (w 0x142c2e7834d02a6 0xfa60c3804f0302 0x2142088c0690221 0x1f9c0d28705099a)))) (q (q (q (w 0xc8418f8c0910b6 0x121e185805d0376 0x14443d7836510b5 0x2fdc005804f0a16) (w 0xd3c2438cf71936 0x329415b81110696 0xe9c5ac8309060e 0x21640c0818700ba)) (q (w 0x2fdc61b41118146 0x33dc1308c9b0bd6 0xadc5d382310696 0x1c1425b89f086cb) (w 0xc2c18484871656 0xc1c190885b00ba 0x28c42c818106ca 0x2d6465283070612))) (q (q (w 0x121c5d34365830e 0x2c1a5804f12f2 0xd944278acf0122 0x61c5ac8309060e) (w 0xd9605188590302 0x20942f582611a51 0xb0417f800b009e 0x213c048834d0696)) (q (w 0xd9400f80a310b2 0x200c59542ff830e 0x61c026804f07d2 0x3bc1a642ff85fe) (w 0xbfc00589770582 0x3be0c38365003e 0x37c594853302c5 0x47464d848913be)))))) (q (q (q (q (q (w 0x2c6338adf1a3e 0xd0c0dd8255194a 0x286c55782c1056e 0x134048884f196a) (w 0x60442c80ef0222 0x2bf2048c1870146 0x2bf2077c05d1902 0x2d845bd837d0b8e)) (q (w 0x3bc2c289bf1412 0x275c28783bf180e 0x204044800b08e2 0x446034805d010a) (w 0x4443e887570b91 0xefc288806910a2 0x3bc3448af6823b 0xefc08e852b00d2))) (q (q (w 0xdac415411d8a06 0x17b45b882151b02 0x214c634882300d2 0x2c00f80210b4e) (w 0x215a0b1c50f08e2 0x9563e8805d0b3a 0x214208ec11d02c5 0x24646a0868b099e)) (q (w 0x320412a84130e52 0x8404285a710a6 0x111c238800b003e 0x4742858509077e) (w 0x1e3a08ec84d00d2 0x21420b1c72d1832 0x1da460c859512ba 0x320445487bf0e5a)))) (q (q (q (w 0x4742bd858510a6 0x23402e8823000a 0x95642680850fa2 0x1674454816310ad) (w 0x58e02e8823109a 0x4762c289a10239 0x1ff4387867b16fd 0x17ac29787210bde)) (q (w 0xec0268851079e 0x2c212841b0842 0x11c428884111a82 0x1eb4396873d088e) (w 0x3354454850f0a16 0x214c64080ef077e 0x1a44268255023a 0x13c402e85d30c46))) (q (q (w 0x44660381110fa2 0x1741df8a1d0f1d 0x66c626411d909e 0x28144ed87e710a2) (w 0x100408e85eb0bfe 0x1a41b58925042a 0x208c00f8c8510a6 0x2143e8808d00ba)) (q (w 0x8425984b70222 0x2dc20cdcadf088e 0x385c428411d823a 0x215c3fd885b09b6) (w 0x12dc02e884f023a 0x1d8418386350616 0x111c0cd882b13f6 0x321400284b315be))))) (q (q (q (q (w 0x234088801f0042 0x23404287d102c6 0x84642885300d2 0x1b8c113411d803e) (w 0x4ec5e5813d02c7 0xdac49288d3048a 0x4f44fd883a8337 0x22f40cd817d1056)) (q (w 0x67a12ac05d0d0a 0x1b1c04980990ade 0x3b407a821d0d2a 0x20ac4fd883b06d2) (w 0x174c006825501fa 0x213408e880f00d2 0x8464288531046 0x38d2049c05d003e))) (q (q (w 0x9b41a081c70496 0x247a0e3c33f04e2 0x311c1e0841d0abe 0x8740498c8101de) (w 0x20ec09e8369038e 0x3f407a882b13f6 0x1a94396873d04aa 0x208c34288a9124e)) (q (w 0x1742e9862300d2 0x213c08e880f001a 0x846428853109a 0x36044a74093803e) (w 0x1740ca85551b4e 0x360c64a41c78fa2 0x90425542ff80ba 0x71c17f88508683)))) (q (q (q (w 0x213404980870fa2 0x7c0108c8510a6 0x229a049c11d101e 0x15546c0882b12ba) (w 0x17404387d10322 0x213c08e880f10a6 0x216c5d887e7096e 0x321404984b309b6)) (q (w 0x66a0e3c01f0042 0x66e3f3884f01d6 0x954082868b0ff5 0x20ac4fd883b06d2) (w 0x1a40e388230336 0x214c006805d0ba6 0x12dc427811d101e 0x136c42d8bb10fce))) (q (q (w 0x8464280930966 0x18d45dc4105803e 0x1c5c09e883b17d6 0x1402e80870fa2) (w 0x2b7c427811d101e 0x214404984b3096e 0x9520cdc021020a 0x213c02e8c4d02d2)) (q (w 0x203c00685d300d2 0x41442884b3096e 0x24c0cd811d1046 0x7c0108c8510a6) (w 0x66c28b86008337 0x214456f8447109e 0x24e049805d020a 0x203c02e806918c1))))))))) (q (q (q (q (q (q (q (q (w 0x2bfc6a04105823a 0x66e39187ff079e 0x105c0e3c7a1188d 0x20ec5e381390336) (w 0x17448d882b13f6 0x5ec24f85628337 0x1cbc4a688bd0ea2 0x14241df85110826)) (q (w 0x4140cd84470a1e 0x3402e85d300d2 0x2134278811d101e 0x24c71b8c8110a6) (w 0x41600f8021190a 0x143c0cdc3bf01dd 0x38dc17fc06904ab 0xe9e1208d4086cb))) (q (q (w 0x3214049844706c9 0x142a1b2c01f0042 0x22f45d0419b8336 0x14bc3fe83e98d0a) (w 0x20ac4fd883b0336 0x41442883651236 0x203c02e80691902 0x24c71b884d023a)) (q (w 0x41600f8021190a 0x279c0c584e901c1 0x66e0c4852b0a5e 0x1742bc8415038d) (w 0x1cec3958bfc838f 0x111c1d343658952 0x3b43f384e514f6 0x66c0e384b706ca)))) (q (q (q (w 0x2134407805d1902 0x71e0c48c8510a6 0x216a1b2c05d0481 0x12fc07e81270262) (w 0x4c66a084ab096e 0xd94098844704a9 0x71c4288a571902 0x38dc42681050312)) (q (w 0x214c08e880f0126 0x7c00c8021190a 0x2ee200cc069000e 0x154c3ff410591ce) (w 0x311c6a084170abe 0x22a445e872d0e7a 0x203c02e80690d0a 0x2c1429788510076))) (q (q (w 0xbfc22384710016 0x163424d81110032 0x1cac1f18c46823b 0x2e844aa86bd079e) (w 0xcc4f341318256 0x4c40c68b570336 0x3ec3f3869b0e46 0x4ac04a80ed01ea)) (q (w 0x1ff440784f100ba 0x254222883a812b 0x143c28584471902 0x1a4004803b009e) (w 0x163424d81110ba6 0x11c417f4095823a 0x126c00c80950016 0x1741f440958b1a))))) (q (q (q (q (w 0x3f40e18960823b 0x18f441589bf0542 0x2684005847116c2 0x126c04a88530b0a) (w 0x444407801900ba 0x446297818a812b 0x25604a8c071099 0x213c42a83c701dd)) (q (w 0x179c4d885ec81df 0x21541df8ac68263 0x1d643958c6f081e 0x1f4402e806f084e) (w 0x64c6408b6a8337 0x66c3ac872b00de 0x1a2c42b805d0fa2 0x314c297884f0a6e))) (q (q (w 0x19b45c8419b831a 0x336c1be41c78b42 0x145c5fa425597ba 0xe9e02e8cd485ff) (w 0x12fc1f4c5670ea2 0x119c5a185088837 0x17428b88aa8843 0x133e0138120890f)) (q (w 0x37c26dc2e702c1 0x272229bc00900b2 0x185a2aac8570802 0x1224090457789de) (w 0xc241078ba68913 0x1cf425345a1860e 0x17260038c748b8f 0x12222f6c31b1be1)))) (q (q (q (w 0x11f422d4489891e 0xfdc1fe86208c7b 0x8a414882788cf7 0x1cb45c046af83ca) (w 0x70449688231152 0x122400e880f0016 0x10e421a837d12e6 0x2ec41bf805d082a)) (q (w 0xc6c258818d16b6 0x2d5c26e818912d2 0x1fdc30044898316 0x17423b80cf1b76) (w 0xc6c223848b0a22 0x279c42784b112d2 0x62c26e84890af2 0x279c0c98b570312))) (q (q (w 0x62c26e84890af2 0x38218dcb570312 0xec46498391182a 0x15e4258848b0636) (w 0x6242448bb109ba 0x2f6a18dc18b16ae 0x168a244cbb91812 0x7a461d827d0c3e)) (q (w 0x11c45048a848917 0x6240c08b568d8f 0x1c5e70d84b08e1f 0x1c8e61d81e919e9) (w 0x1d262d1820f00cd 0x48a3b0c7a10821 0x1fee0668dbb0f46 0x1fec06880d51b75)))))) (q (q (q (q (q (w 0x1fee71d85e881ab 0x238c4608da11abd 0xdac2c04803843e 0x1a5c0dc86d31b42) (w 0x35244018283050a 0x279440d4803843e 0x230633486f6914f 0xb7247cc0eb1449)) (q (w 0x28b216ec2c91712 0xaec6c5491b8112 0x1a41398796923f 0x1c963928c4884e7) (w 0x1e5e11b87fb17b5 0x14024aac4bf1565 0x1d2c09b89210186 0x12fc25449619152))) (q (q (w 0x2f5c2074969870e 0x143c28483bf0a22 0x26c618882fa931f 0x2e4a4ebc4231121) (w 0xc8c18149df898a 0x114407a86a893e3 0x108c25084108d53 0xb644974a059582)) (q (w 0x7940f380a8944b 0x82c0ff85a4945b 0x2abe12c8366950f 0xd1a4d4c7331351) (w 0x79c13c8d25155e 0x2e9c12c86d4955f 0x8dc0f38279040e 0x1b5611b8aaf1836)))) (q (q (q (w 0x240a139c5a904e5 0x4444a84aaf80ba 0xdfc427891d0a1a 0x9f44ac854b00d2) (w 0x83c4ec857b0bca 0xc1c1978a6d14d6 0x79c02e82b9019e 0x40c42c892f0542)) (q (w 0x79c5a380ed02ce 0x44632b884d0daa 0x215c286c7a116d5 0xe5c3e883ab0c42) (w 0x2564034808906fe 0x83c4ec85e104fa 0xb641978a6d14d6 0x4444078b49060e))) (q (q (w 0x24bc0f3805d0cae 0x185a088c1030daa 0x1d643c1872b04e6 0x1f44140842712ea) (w 0xcbe147885704e7 0x8b464782791982 0xae418383210382 0x20ec0f3805d0012)) (q (w 0x44442d86d5125e 0x5d436a81e7168e 0xa3c1394111909a 0x381c0e0885712b6) (w 0x20ec02e82b91982 0x208c36a8ba3125e 0x208c36a81e7168e 0xb6418f8d1882eb))))) (q (q (q (q (w 0x1f9c0ba8c1b04f2 0x208c49781e70222 0x32c41078a288223 0x5d60f38c1b04f2) (w 0x381c0e0825d1291 0x161415d81750416 0x9ce49781e706c2 0x70415cc2b9168d)) (q (w 0x1b54139892f03ce 0x152c148832e8a97 0x2e8c41d805d12b6 0xae4703432f8daa) (w 0x1b540f38ba3065e 0x13e215cc273125e 0x21fc4638bed1326 0x256461e837f109e))) (q (q (w 0x704536820f0af6 0x85411680691cb2 0x306c13c827d05b2 0x9cc42c81110572) (w 0x1b5441d892f0542 0x44641181e700ba 0x26fc48184b71a9d 0x16a40f3805d10b6)) (q (w 0x4442c58c3b11fa 0x9ce4118c1b0616 0x26fc209893f0f65 0xdfc088885503ce) (w 0x1d643958823020e 0x23f402e82730ce6 0x4442c58c3b00d2 0x30ec00588231836)))) (q (q (q (w 0x9ce088858b009a 0x9cc3c88009168d 0x9ce411811103ce 0x79c13982290b41) (w 0x208c088858b11fa 0x2daa139c823125e 0xa3c42b87d10e4a 0x24bc16c81c11982)) (q (w 0x2f8c03482811836 0xdfc139895b04f2 0x162c47e81070b52 0x41e088882303ce) (w 0x130c25d83c30e35 0x231c4818775178e 0x18d400688f3109a 0x5d410a8a290af6))) (q (q (w 0xa8416c8cc104f2 0x83c4fd892f1076 0x44442a805d0b52 0x79c0838d11101e) (w 0x5d6185885b1046 0x83e0e082bb125d 0x23c41e89010522 0x34440ba89590042)) (q (w 0x1a1c41181e7020e 0x20ea0bac8231836 0x32c46c0857b148a 0x9e448082150016) (w 0x44442a882303ce 0x3122139c857020e 0x215c02e85a909de 0xdfc28642b98fa2))))))) (q (q (q (q (q (q (w 0x17414082b912b2 0x1f440ba88571046 0x41c6888cd304e6 0x5d60ba882303ce) (w 0x25641bf805d0a19 0x1f4442b829f0416 0x5d413e895b04a2 0x83a139c82303ce)) (q (w 0x256c1288273052a 0x41c0f3817504fa 0x27ec3c841759046 0x29ac514427380d2) (w 0x9f44ad8107125e 0x9cc002882303ce 0x5d403481070222 0x83a0bac82303ce))) (q (q (w 0x41c411828f0526 0xb14497420f82ea 0x83c48087e50016 0x208c0f3810702ea) (w 0x83e09e817c82eb 0x2dd2139c1330ff9 0x22c2147c149028e 0x27bc42c42b980ba)) (q (w 0xcbe1aa87ae85b3 0x2f02277c6410ef5 0x11dc25844f98f42 0x152e2be8a7e8a1b) (w 0x16862c28b0917e1 0x1ebc54584f50d3d 0x216227ac6410556 0x2a2420645e1990a)))) (q (q (q (w 0x237c25584bd0abe 0x22a439e872d070e 0x144c28a89388ce7 0x145420b85608dab) (w 0x1c9610f8a5c8a2b 0xaac15182a91005 0x1d6439289270ef2 0x135444247918d0a)) (q (w 0x21623d9c5330a62 0x2ae434f4803982e 0x3ac3f3483d8556 0x15ec3138c6291e7) (w 0x30ac4f34627888e 0x1fc10748fd8326 0x24060378caa841f 0x88e11183cb0bbd))) (q (q (w 0x5d2038c42700e1 0x1bf458c45df84ce 0x240e04481868dfb 0x2f3c66f8c970381) (w 0x2e2c42c491d846e 0x2566657885892a3 0x18e424689f71195 0x13bc42b495b858e)) (q (w 0x14f442749ef90aa 0x2d5c0c584dd0ade 0x140c31d4a298ffa 0x17bc31f88550bd6) (w 0x14445de867f1366 0x10e46124a6b86aa 0x1dec42a4a6d997a 0x1dee31d8a7b0c7e))))) (q (q (q (q (w 0x361c0ba87e110a9 0x1294628882b1902 0x13a4272877b088e 0x2464514884d096e) (w 0x1c1c150805d0f7e 0x62c1aa880f0256 0x1dee5ab88570ffa 0x1dec5368a6b0af1)) (q (w 0x17466a87ad0312 0x1ec410a87070542 0x203c095818d06aa 0x1a245ab88570ffa) (w 0x15bc427477b96ae 0x2d5c34587fd0ef6 0x1dee3458b568adf 0x28a62bc841515d1))) (q (q (w 0x144429384e51a5a 0x19045ba8b2f0cfa 0x2134344885b13de 0x20ac494831b109e) (w 0x1eb44878953054e 0x1c1c545888f0f06 0x215c3df8cd510fe 0x62402e88590ef6)) (q (w 0x62c1aa880f0256 0x149e2b787fd16ae 0x1d122b7c68916ad 0x234c1ce8013007e) (w 0x353441580fd0e32 0x1dee223863f0cee 0x1dec3de85b50cc1 0x1e0c3df888f0892)))) (q (q (q (w 0x21fc4a984ff19aa 0x1dee26e84b08893 0x20ec0c58449109a 0x111c0a383570a4e) (w 0x17443f895315ba 0x214a224cb570ffa 0x215431f895d0dee 0x17dc1e287bd0c22)) (q (w 0x13fc223844907c6 0x33543c18b5715ba 0x51c02e887f12a6 0x1cc422b43c58ffa) (w 0x16dc32d893306da 0x20ac1508b390893 0x188c2238d4d0c76 0x274a22bc63f06e6))) (q (q (w 0x20aa2dbc88508d6 0x16dc4268c5116ce 0x115c59c895d10a6 0xf842fb84e50f7a) (w 0x1e0c3df89190df6 0x20aa22bc34f19aa 0x5f22dbcc510146 0x11244f28743080e)) (q (w 0x15ec150885501fa 0x18dc31d86f71056 0x188c31f86491a9a 0x2bda224c447028e) (w 0x198442a85b508f2 0x111c2248aa90f7a 0x1bec447885b0b6e 0x1d643bc87bf1232)))))) (q (q (q (q (q (w 0x11261ab88a90d7e 0x6e438c839d0e29 0x19dc66481f9062e 0x11e64588aa50c92) (w 0x40c23c844910a5 0xd5c66a878310b6 0x137429e435986b2 0x213c22b8359109a)) (q (w 0x216c0c5805d078a 0x149c41d8b570ade 0x20aa1acc7fd10ae 0x18e451c82a106da) (w 0x176c31f865d0af6 0x1efc37d85f11552 0x20aa1e2c7590ef2 0x5f40e180fd13f6))) (q (q (w 0x8dc4118c5b1496 0x245c10a83c510aa 0x17445486bf0eb2 0x1f141878ad28893) (w 0x20ac1b6865f0cba 0x115e1a388c50542 0x213426184bb0892 0x1bec293883b0a7a)) (q (w 0x33543d687830f7e 0x115a224c4b700ba 0x316c41144578986 0x8541e28855046e) (w 0x1bec24f817d08ae 0x33543d687830f7e 0x11ec02e88a90d7e 0x213c56e844711ae)))) (q (q (q (w 0x51c1ac84b70892 0x15bc42d834f06ae 0x21fc4a985271076 0x51e02e87fd10ae) (w 0x14f44278adb15b9 0x21fc4a9818b09ba 0xd5e5ab805d0ffa 0x251c10a89131045)) (q (w 0xefc16186f70bd6 0x2b7427f8a5b088e 0x29f21acc953025a 0x1bdc31b88531902) (w 0x9c25b80e0878b 0x1114429800b1a82 0x252a224c84d0312 0x161457c8d0107a2))) (q (q (w 0x111c2328cbd0892 0xd644278d39078a 0x21542f785b506ae 0x1a0431f86490c96) (w 0x6240a3867f1366 0x15bc42d818b031a 0x21fc293883b16ae 0x1eb43df87691232)) (q (w 0x1743fe885719aa 0x27ec0f58c80828f 0x129459e882b0016 0x15e425b84e518a2) (w 0x11942358cbd109a 0x14245c68189088e 0x51c288851f109e 0x63402e87bf1232))))) (q (q (q (q (w 0x149c41d8b570316 0x2d5c345880f0ffa 0xd5e293883a828f 0x103a1accaa11075) (w 0x9640b043c5988a 0x1904509425b84b6 0x17dc3de4449889e 0xf2428044578a3a)) (q (w 0x4dc35444798276 0x149e3f88856894b 0x2e042dacacb081d 0xa4417245b780fe) (w 0x18ee0418a3c85cb 0x216232dc94910b1 0x188c166446b88d6 0xaee15d8858859b))) (q (q (w 0x216215fc2bf10b1 0x18e442c46518ca2 0x18de31b88588c73 0x194a2c2c58510b1) (w 0x239c42c46538c46 0x162e311858a8cbb 0x2162318c63110b1 0x188c16546358c6a)) (q (w 0x11de31184768597 0x2162230c46110b1 0x188c23a446588ca 0x11c6238885888eb) (w 0x2162237c46f10b1 0xb1c42c42c38586 0xb161628858858f 0x216232fc8cb10b1)))) (q (q (q (w 0x188c2c4467f938e 0x1aa650488588b13 0x216237bca8510b1 0x27ec42c4715947e) (w 0x1f1657b88588f7b 0x21623f8caed10b1 0x123442c488f912a 0x193e3278858891b)) (q (w 0x216244acaf910b1 0x22cc42c48b19706 0x232e5ee88589167 0x2d1a473cb8d10b1) (w 0x2b1c42c49138c46 0x251e5f988589267 0x21624a4c6231731 0x316442c494b97e2))) (q (q (w 0x271e53988589367 0x216229ec53d10b1 0x231442c49d39932 0x27ee5a08858918b) (w 0x2162468c8d110b1 0x301c42c4a09981e 0x28f66ab88589473 0x216251fca7110b1)) (q (w 0x2eec42c4a5b9b16 0x29b6675885894d7 0x216245dc8bb10b1 0x188c66847878f0e) (w 0x1bd637a885894e3 0x216247ac62311e9 0x188c5674a7396c2 0x29f63118e5894f7)))))))) (q (q (q (q (q (q (q (w 0xc12412c6231049 0x233c42c43058c46 0x2a1655d8858919f 0x21620c9c19310b1) (w 0x308c42c4aa1973a 0x2aee5b388589567 0x21623e7c7cf10b1 0x27f442c4885910a)) (q (w 0x2b1e3118b0293fb 0x21624e8c62313a1 0x2d8c42c436186c2 0x12be31184ae9597) (w 0x2c9a051c0a310b1 0x188c5c74acf8c46 0x2b766c0885895a7 0x1eaa574c623187d))) (q (q (w 0x362442c47ab8c46 0x2bde666885895db 0x216257ccd8710b1 0x247c42c42ef85de) (w 0x95612a8858923f 0x216204ac09510b1 0x188c2e440938126 0x41608288588b93)) (q (w 0x216257ecbd510b1 0x188c3ce4aff9b2e 0x1c5e38b88588f3b 0x21620cdc19b10b1) (w 0x230442c46c78d8e 0x6600c88589183 0x2162083c623020d 0x188c2864b039b4a)))) (q (q (q (w 0x16862d088588a1b 0x2162311c7b310b1 0x256c42c47b391fa 0x51e0a3885891fb) (w 0x36ba0a5c8870295 0x6b44b5485989d6 0x256e30f8ba4910f 0x2c9e4298547109d)) (q (w 0x327a4e7cad3139d 0x2a594c05d0a3e 0x11ac6464b4198f6 0x16243858b3e968f) (w 0x213c5ae8c3d0a22 0x17466a87ad017a 0x1e745a0834b069e 0x21545e782ed069a))) (q (q (w 0xb9c0a883628e17 0x8dc42a4b3f81a2 0x8a459f470b8e16 0x2544163865f08de) (w 0x1c2e5a081810e16 0x12540a882e701c5 0x38e25880d1022a 0xd2205ec0bd109d)) (q (w 0x2f423740e381c6 0x2f208ac2ed08da 0xb1c07140bd85da 0x174c08a8c8d017a) (w 0x2f65a081810e16 0x250c05e80911055 0xd54524833e817b 0x34ca071c1330a3e))))) (q (q (q (q (w 0x363208ac00b18d2 0x60448d8747034a 0x33543d680e30ffa 0x21fc48788a90e96) (w 0x2142099c0bd1076 0xefc21285070ada 0x1f441bf84130822 0x240c03484b50962)) (q (w 0x213c0c0818708da 0x22a439681150266 0x2f465388551286 0x4ce2368c3c822b) (w 0xeb42b486411195 0x216c42884b10fce 0x1ff449487c482a3 0x1a1c0a881a112e6))) (q (q (w 0x215c352890b126a 0x2b043ad87510ea6 0x27744288563084a 0x6043a380bd1076) (w 0x12dc0c380890fa2 0x1c243c041518962 0x69467c885085cf 0x11bc15582e70ffa)) (q (w 0x1d1c3e88151088e 0x20ec0c381810112 0x546099884f017a 0x2a1c08d80ad0071) (w 0x9f401285a5076e 0x7a41ca8af5030a 0x250c0a8800b18d2 0x9605e8ca7022a)))) (q (q (q (w 0x14045823911a9 0x1d642be8d7c8073 0x1cd469a85da815b 0x1ff208ac7590ef2) (w 0x20d208dc855173e 0x24bc6f141518e6a 0x2efc16b869e85cf 0xb5e34286a5054e)) (q (w 0xcfe41582ab095d 0x214c42a8d0b1055 0xede1558cfe875b 0x11522b4c07b02f9) (w 0x22a43a589071b36 0x15b6292832e88ab 0x26d2384c9f90015 0x33423a470b8352))) (q (q (w 0x9061208b9688eb 0xd7a3a3ccbd0af1 0xb84194475384b2 0x37408b87468653) (w 0x31ca3adc033179a 0x111c31b47818542 0x232e1bf88da90ff 0x64a46ac52f15b1)) (q (w 0x16143cb48db8a5e 0x1b603689249217 0x24be0dd822903e1 0x1582139c273109d) (w 0x359c17b49dd8852 0x17c05c42f985f2 0x65c4284a498532 0xb5431541978fce)))))) (q (q (q (q (q (w 0x169442942d58afe 0x16a40a58b6b0b26 0x22a42bb89270e5a 0x1834200805d0d0a) (w 0x164e3e884271046 0x31a400f802100d2 0x175c4f04ad9810a 0x9b430a840f0bde)) (q (w 0x22a449387830e5a 0x100402e868519aa 0x1f4421388230c1a 0x2c027804d0102) (w 0x2060348c6915b2 0x1e020bbc05d02ed 0x1dc457247818c7e 0x112c2428a1295b3))) (q (q (w 0xe161d28384890b 0x20e46aa8c1115b1 0x2cfe1bf8b6a874b 0x1c125a0c05d19b1) (w 0x3c4120886d0622 0x1c14178869e90db 0x1fd422782410c82 0x2c823f1c7e30fd6)) (q (w 0x2346bd47eb8af6 0x298653087d69693 0x21d25acc6870fb9 0x162c4df4a9b9536) (w 0x2d8e227869e96c3 0x19d25b0c23716c1 0xe5c34683790ca6 0x82c54381a51402)))) (q (q (q (w 0x12240e08cc10302 0x26fc2c58367179e 0x2345b08279011a 0x1ff428f87ae834b) (w 0x2f3c0e04279909e 0x6960d281dd04ea 0x17f21b3c9ef10b5 0x61a2b5c57f0ad6)) (q (w 0x17f641181a5834a 0x2a2c03286790d3d 0x2b2329c2ab089e 0x10542bc4b618be2) (w 0x2dee1ee899a96cf 0x23ca036c28700d9 0x2f9c25342879762 0x2d560d68b549707))) (q (q (w 0x2e264288da310b5 0x20524e6c9cd1075 0x1f2c40d88a70866 0x140c64547cb9032) (w 0x229e23b81929037 0x20aa5c5c37b0a66 0x1f8e02e87e310da 0x3232436c0f11361)) (q (w 0x15ec31c49b188e2 0x2ac422e4b8d8bb6 0x237c1a0847b018e 0x248401e807b070e) (w 0x11ac426445d8dca 0x101407f84a8971f 0x107430084ff1512 0x22a43a5873d0aba))))) (q (q (q (q (w 0x16d62da84108abb 0x6fc18e8d0d060d 0xdf424b82d89727 0x16143f88b0913a6) (w 0x1fc614a827c892f 0x274e0f28d5d1a0d 0x2e4e5c98bdf0381 0x2e661bc84730f89)) (q (w 0x1a240e388b30966 0x2e7600385850d16 0x17441bb83db1265 0x81434586890c36) (w 0x161460e85e1111e 0xde43e24b9d973a 0xb7c62b86891166 0x8142c2863718c6))) (q (q (w 0x22ca16fc5e1111e 0x247c0e0868918ae 0x8142c2837908c2 0x2e7416f85e1111e) (w 0x18dc25984728c6f 0x161402b825505be 0xddc49942df8012 0x28fc2468cf10ba2)) (q (w 0x14444a82570576 0x223c102858505be 0x2dc216fcb9d0bc2 0x17441bb80a307b6) (w 0x79c44782050b0a 0x1a2c16f85e1173a 0x2fa453542058d12 0x11cc34487c485bf)))) (q (q (q (w 0xdf41c883db0012 0x8142c2805714d6 0x6ec2e889c688e7 0x141cb448d8c16) (w 0x15c535846107b6 0x16142398379040a 0x1a2c258848c87b7 0xde402b82550cb6)) (q (w 0xf6c344858508e6 0xf6e237800a86f3 0x1a243e28ce5072a 0x8142c28a8d06ee) (w 0x11ce1bc889500a2 0x1614239837b1519 0x18de345893288e7 0xde423985e306f6))) (q (q (w 0x6f415d8b44923f 0x7841644b9d8b0a 0x16141b08b9d04ae 0x1d240de8cec973b) (w 0x16145ce83af0ba2 0x29b40de8ce0875f 0x186c11d83af1366 0x33941ca846f0016)) (q (w 0xdf42ff86890f8a 0x11cc2f182050b0a 0x18da102c91f06f2 0xde423985e306ee) (w 0x1a6c4d44205840a 0x1d409d817886f3 0x11ce0728cc4875f 0x1f3a2e8c1dd0fe1))))))) (q (q (q (w 0x87c08d45e39786 0x1eac426411b8ba6 0xc0618083468c6f 0x20121a3c52f0af1) (w 0x2140c347498266 0x1eae1bf8bb0810b 0x1bba06bc46301ad 0x6ec66547f1899a)) (q (w 0x34f401e80c4923f 0x1bfc3868b0b05fa 0x17141b049a9917a 0x1f440c8880e973f) (w 0x393464841918fce 0x26ca5d0c009000e 0x15c1be4ba38b0a 0xdf412a8b3a9777))) (q (q (w 0x12c457a83da9783 0x213c28b890c87b7 0x614629490d90a2 0xefc48681891376) (w 0x81445985ff112a 0x6c223846b0cda 0x95444785e1096a 0xe5461d82ef096e)) (w 0xdc58515ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,129202213937266),(13,1058472920454586482),(18,69823399002447880066097184),(22,6752269527285920596103),(23,7969898751338826858631),(28,8671005642625087955083),(42,409860003831472150),(43,129207784546474),(46,63),(50,4243165518152533000218),(51,9150666051479267508390),(53,100617462104217),(54,4169428061659701960721),(56,4169428079252425007121),(57,74962071605560355104497695),(59,463903200903553035),(64,87420973473905),(66,10671497351),(72,118210050842783),(73,1058465768797167730),(74,129207314276466),(80,101716906573991),(81,12550856818),(82,7969822186296535294095),(84,1035928528602734689),(86,4243237584543737692202),(94,118210050777247),(98,34456525938062699905761286),(106,65288894143202247878844563),(107,968391029819646099),(112,65289816399338940839116936),(113,114860719424477891580616733),(115,842272098110136459),(119,1053968771273375758),(130,8670811983990337093746),(131,127005874872366),(134,183632469254214),(135,235850210787342),(136,129208119910446),(137,1504246260973166609),(138,69521277926230652866773034),(140,1117019163707097185),(141,702620371849273391),(142,265729972281516046),(148,65288746582760457151651976),(152,4766925866810822756533348409401358),(153,127008291610771),(159,9150638968851158327395),(163,86871888511009),(165,91280319496422626523660302),(168,70728875548737428693368874),(171,121508719665298),(177,14905446625006609326090),(184,136901614207129),(185,15100796956),(186,15503646766),(187,1288047087694594070),(188,10551816850933027127310),(189,10551816850933027094542),(190,10551816850382935736334),(193,87421711753358),(197,86871888822305),(198,86871888756769),(199,86871888371745),(200,86871620321313),(201,121510666362994),(203,123155772538913),(204,123155772473377),(205,8154172528493234233375),(209,100065759387671),(210,69823362131477731657113715),(219,1414190210337841178),(220,222104838832168),(227,1080990919330308294),(233,727942899128487870845396770822),(236,70729023460508926341406892),(246,614090803558139169737283010694),(247,539789007449265794708884676622),(248,8486322025807343861928),(256,102816753746087),(258,1058472921126355058),(263,86441553689123016774246422),(273,1630361895557357579),(277,11476918411),(288,4243161012903638188054),(295,128452353101016640017219596),(298,1058472920589369458),(299,1058470170803470504),(301,990889236411711645),(303,8117405160929678827668),(305,72544293924472767756083348),(306,8892389092256384262289),(308,3288653839),(313,119857236893723),(316,8043483044207405809724),(323,8302003215944525275159),(327,14020070494798304485403),(334,131953543487662),(344,17531416866987303042629638),(345,9150593984536695742522),(346,8486497689285307326664),(348,544999334170386520),(349,100617462112370),(351,102816485367922),(353,102816619585650),(354,100617327632498),(355,102816350888050),(357,819754100241612915),(358,837768498751094899),(359,8265132240304597991457),(362,67133519155187911042231414372339908647),(363,34760565286481620881547311),(364,120960977657970),(366,66497783087353573571444876),(367,71032915316054891789631602),(369,972877036053012616),(370,1085496714558021798),(371,571994192503022884788084400151),(380,6288274916705013683695291581448232),(383,4464548965035184619582),(384,6899906541816930189478),(386,5030631863352923613366808732647539),(393,4464512927989814886425),(394,584378731273543600310540959904),(395,2103172047373022330904),(397,7932924197298803843103),(404,1116996623853338792),(405,136351858475160),(406,14698496083),(407,4464630030376555208733),(413,1414163272303001642),(414,1414163272303001626),(415,8634112154473709068347),(416,391858252256100374),(418,1085468127255675049),(419,8302021240248908120221),(427,102265185861665),(428,1080992568060625052),(432,1058473471284396146),(434,343),(435,9150666053121084997692),(436,3357586677029776121870),(437,463901001343385614),(438,11437373169657520209951),(439,594258976739731295306709721114),(442,220457719136328),(444,6936866361981869341754688584892422),(449,8276050094276458852959615952977930),(450,13208332681419567013961),(462,1657386792527667271),(466,511825889608644089368301604118825305440310),(467,413),(470,108207494967663784778072111),(471,10551947471814962438155),(475,4243233054552609906714),(476,55616786528941771397922950),(477,96768767614991),(482,12323136689149311533103),(486,4243233072146943557663),(492,128657491894475),(493,1040450275607920754),(499,1080917243057602622),(500,53332220182560),(501,1630361895557537869),(506,8117490741968861659293),(511,70730425570671311420907534),(512,131951059410991),(518,183623811153990),(519,183623811153934),(520,183623811121166),(521,183623408467982),(525,544988887064903712),(527,224307956056145),(528,986405429805555859),(535,13577312604388663763017),(539,72845344589573134576918664),(543,12618090917005437362198),(545,131956429430928),(546,1058472370967634059),(548,4464630033677036478526),(554,299616249703458678611671990278),(555,522479685289484350),(558,282281462117727559900557729814),(560,118211795902578),(562,120410819158130),(564,72845861093901949281116299),(565,120410953375858),(567,118211661160562),(568,120410684416114),(569,1841989291702673418),(570,963886882651021427),(571,981901281160478835),(572,1558295504352436235),(578,4243192540849809039422),(579,53332421509152),(580,1058448728514723996),(581,1085494518957334663),(582,5030631864561997070001467347763314),(585,136355885293748),(587,8892389116448727556210),(588,1008927827197354188),(594,856757880895007686585502392339),(595,1540279456911474710),(596,1540279456911376406),(597,1540278906820018198),(599,1053968764427460658),(612,132506587684998),(615,7969714099905478402183),(616,36271058496239748084465688),(618,136903762043084),(621,8117382631936224305292),(623,13355966599),(626,123709622419609),(627,9187437916593795080345),(630,9150634522432981614804),(631,4464630041924447223868),(634,36574249204341140709924919),(636,481935193276989502),(637,1558296054712647754),(638,227808473316451472254693490702),(639,1558296054712582170),(640,1558295504352788506),(646,8043753311868604792947),(650,1585320401255989325),(659,13208949747138566045766),(667,544757696257672148603311890571),(669,12618117929806504124441),(670,120411020517490),(671,1080943082385825830),(673,522470889196339260),(674,106394622413788640529014816),(675,13355960682153648021546),(676,29319808793396580555415574),(677,13355960685452451438683),(678,6937411062853300212682059015684176),(679,1504255606821888014),(680,12322888965331752198158),(681,1012721393541556220450100592650),(682,13577884581332817412143),(686,1967619063240940100149240689598490),(688,1585320401323098192),(689,1585320401323098144),(690,1585320401323032608),(691,1585320401054597152),(692,10551816850382935736327),(693,33853944816855327812714540),(694,4464630033125334278173),(695,136899802136609),(698,1058442131310518414),(699,508963937866727472),(706,129208120270962),(708,15436898419),(709,15705333875),(711,10469777501),(713,7305694370793274613774),(718,4169428079252894523406),(720,72846451641947976275509362),(730,100948663637102303664816142),(731,826971452515142071624120131602),(733,36271648864101102147436584),(734,1010267275345448851108805279782),(739,1932092624492707862),(740,837770147750010995),(742,1540347077950373975),(743,103366643671179),(744,1085494515534733454),(751,15503646895),(753,6899870508071437705330),(758,6752323570481717518472),(765,1711418441103540269),(766,69823362131476081516896302),(768,414381199000584218),(769,1058458625931321514),(770,1585320401255899168),(772,130307833036989),(781,129207784300683),(785,75264155662188648540119154),(787,97863179329587),(790,1062178850905925710743150477326),(792,134705409581170),(793,1053962170175938590),(794,124808731189362),(795,8634058128870299123738),(796,134155586650226),(797,7453272829182474330251),(798,12470512455318239862802),(807,1121520566459342962),(808,136905640812658),(809,34759975013189260312764442),(810,64987289796530653948436616),(813,1062978720179241074),(814,842271545871089778),(815,103366643572850),(819,8707921672960638042284),(821,100953940049995807582715918),(824,103915929870504),(825,255044967901613260056501075974),(829,1085495068377850032),(831,120410953302130),(833,34759827421229969580310534),(834,3539006),(839,213856219643910),(840,4169446096401391386672),(841,216055242899462),(842,218254266155014),(843,213308745809960),(844,222652312666118),(845,224851335921670),(846,224853617901608),(847,522480784197009458),(848,3481969),(849,4464630029826598035485),(850,3547451),(851,111829881547431942942285874),(852,124259512524914),(853,508965587939475516),(854,3350807),(855,8892172917275381571719),(856,1040455223813529757),(858,3350811),(859,3383583),(860,8855495625552462184620),(861,2547999),(863,3514655),(864,7018560508610361091499881717309471),(867,1117016967099867250),(869,3318049),(870,216057524879400),(871,218256548134952),(872,216059672625224),(873,3187043),(874,1747449987975569480),(875,162181455118376),(878,3350823),(879,3186987),(882,279240771163570190),(883,3023151),(885,1116992773346967574),(886,24181246789665060838260750),(887,436899747295903776),(888,1918682085339255078928),(890,9150580471538589524082),(891,1117016966630621298),(892,62870636662092568835793031),(893,3449143),(894,153521189446252416989705453585),(895,3547447),(896,986401031759044747),(898,544998782736515128),(899,32989308665882),(900,720663361352769670),(901,9150598470542459920441),(902,10551929453568162258970),(903,15033663521),(904,195168951697480),(905,3285347),(906,1058448729051324530),(907,1117016966831947890),(908,396364600662482975),(909,224306009833544),(911,826975986097646090927729082438),(913,9150666051479267565703),(914,3947868974391784497183),(917,3481935),(918,3514703),(920,3187027),(922,486447589735514154),(923,1013422626637512849),(924,1585320401255989280),(926,3514711),(928,132505379938449),(929,1630365194696540234),(930,27506272503542194532073478),(931,8302025743848803926161),(932,986406528176472211),(933,3514715),(935,1824024375511933004),(937,103916332548273),(938,12322906979730530115598),(939,1302561),(940,3473470),(941,68007981018575742270840969),(942,27506272499037495259283487),(943,3948067152569081397310),(944,43985163239438),(947,279249017567961114),(948,3449191),(949,3481959),(954,481939041164967978),(955,32644945142686766466457614),(956,3481963),(957,123709488251033),(958,279253966913945622),(959,940869492838205937824014409800),(960,115456573587507),(962,1666398390298755122),(963,1058469622188793970),(964,123159933321309),(965,126455515504777),(966,1414162721943052317),(967,1974368),(968,34156102286600664210858015),(969,3449203),(970,508965588275019824),(971,1080993118353318063),(973,36272091640008665385730100),(974,950359589014364275),(976,2744382),(977,12550873269),(978,1013431426891849943),(980,1558374128561045530),(981,123709487784007),(983,544998783004950588),(984,32989308600346),(985,1049462423068270706),(986,13355951674953587712047),(987,481935743771099198),(988,508960090381549630),(989,183632065593358),(990,102816619479154),(991,3440702),(992,1558304301117038618),(993,4464503913093844582425),(994,9150643533480191475826),(996,5756032722675941490720),(997,594281949282282980693120630814),(998,819734300642762767),(999,846779546028277874),(1006,131956428898385),(1008,481918149437284378),(1009,74961444416261848979669079),(1010,1040428282691068039),(1012,963870386419859479),(1013,127007083249763),(1016,4464548965583262318617),(1017,544999332492329016),(1019,8043618172539943247899),(1021,1080993118353334442),(1023,1837521980254511180),(1024,71334740861516985543000203),(1025,1017933926738837618),(1026,1035946124077547667),(1027,8855419025868774957083),(1028,1121523314097250473),(1030,2454453841690544221455374980022290),(1037,995413179554685074),(1038,116010826260627),(1040,61057653792539602598674478),(1042,8486484176832459489395),(1043,981863890114289680),(1044,8633859946850014077069),(1046,279249568330498086),(1054,66499000275189672247255095),(1057,7626800098753644282063944331755574),(1059,8855419042361449373723),(1060,7626485627525184335897074103386156),(1068,9187383873397796798609),(1078,93696215524046854884212761),(1081,67706339863979995392180257),(1085,72846340961464289745772680),(1087,134155586125907),(1090,69823546729544850863652978),(1091,66196252496120432301318284),(1092,1504264404458881094),(1093,14832836817),(1094,11142342353119804121105),(1095,1058473471284658290),(1096,436893148481060893),(1097,8264979067335235330075),(1098,1062978720179503218),(1099,119311441690777),(1100,1657386792527921249),(1101,65289669010057027776749704),(1102,13872496542763753201752),(1103,36573880323514957748928556),(1104,34155733486820580227538966),(1105,1080983763846643793),(1106,1035943925054292115),(1107,8154442783510117376146),(1108,3506238),(1109,436899746759032864),(1110,436897547735777312),(1111,1085463728873414795),(1112,120410080436338),(1114,11437499272096421175334),(1115,508963936658645009),(1116,71334740879533037279838348),(1117,101167351881842),(1118,3547423),(1119,1058448728514674830),(1120,9187537021627946123378),(1121,15090940898555117887506),(1122,846779546565165170),(1123,32438948806682),(1124,2482463),(1125,14496219207),(1126,13208693013371295645766),(1127,1117016964952678514),(1128,74962034734607802572284018),(1129,247715023680618510),(1130,123709756252235),(1131,14497235030),(1132,115456841883737),(1133,1013431426622922866),(1134,396364600662540310),(1135,463919145969762326),(1136,1040440377856114857),(1137,11142315338119512449038),(1138,1044962120431952007),(1139,120960977100914),(1140,123706803478673),(1141,1711434386102509621),(1142,517290349550164463064450039035320150122540),(1143,14430118089),(1144,1062978716488294539),(1145,83566574952471),(1146,1053968764359983142),(1147,846853145309220565352855535686),(1148,86441553675610017862246425),(1149,88521223381088),(1150,1117016964952383602),(1151,7895918098815776399390),(1152,12322934004626560901137),(1153,11745353873),(1154,436897547735752736),(1155,3514721),(1156,31133049948863736691679246),(1157,8855495628299160641650),(1159,3416379),(1160,544998784078938174),(1161,837770147146121331),(1162,3099395317540793450536),(1163,3481903),(1164,3449175),(1165,96217939026065),(1166,129205167054990),(1167,8671005642625155195053),(1168,279240771163602966),(1169,1013431426757615773),(1170,463901001410535438),(1171,3547439),(1172,114860719424482289627127837),(1173,1080993118353195178),(1174,96218878451851),(1175,8486344547104082747565),(1176,9150593984536427307062),(1177,8855495628300301713522),(1178,3416445),(1179,4427475311459307946008),(1180,213310893555784),(1181,183624683593798),(1182,842269349062525062),(1183,120411020517523),(1184,1058470169796796589),(1185,11745353867),(1186,416),(1187,1121520564580032626),(1188,842273197621600371),(1189,8671010165468786425970),(1190,3383631),(1191,100061396852759),(1192,102815746908274),(1193,3416411),(1194,12987052816778588848157),(1195,1085494517078286505),(1196,126458266804338),(1197,136355079987377),(1198,15100354663),(1199,130307833176253),(1200,3357640721874572009491),(1201,13208413754460270542886),(1202,8633787858466026315806),(1203,8634112177563386011744),(1204,12618117938603604238358),(1205,8080597230179862085772),(1206,8265123215508995563547),(1207,842269899086766219),(1208,118761685950611),(1209,118211795427475),(1210,3383355),(1211,102816686727315),(1212,129206173802669),(1213,6494024117452704669832),(1214,10671595673),(1215,119857237205085),(1216,136351858475181),(1217,995399433578709153),(1218,8597218666330316988586),(1219,3099395317538511470598),(1220,1918659564040838266886),(1221,32340684347767820887670790),(1222,1666398390298886194),(1223,8080619713538214330382),(1224,1116979576859156510),(1225,3416435),(1226,91277847263391892178780174),(1227,1612380482732572742),(1228,186372858675272),(1229,1008926726746095772),(1230,13208332681418425950255),(1231,1711431637323751453),(1232,129207784038539),(1233,1085494515534741673),(1234,7969930299079226622057),(1235,103915594293390),(1236,589388002770728511383774110774541081034758),(1237,856727051368718126064448798779),(1238,3416427),(1239,481918149437308975),(1240,1053962719194071154),(1241,1117016964482875506),(1242,136351656902713),(1243,8634112154473641828406),(1244,126458267320463),(1245,7564079388915934544008),(1246,126458267320454),(1247,1040455773099180166),(1248,12618554848791562485782),(1249,8486515705333084250312),(1250,1053962721878499375),(1251,8671014676764995158130),(1252,1657386792460615728),(1253,7969898749689559416977),(1254,12483526717),(1255,65894464024291018871464051),(1256,71032435525044950306791539),(1257,71032730817071915745009831),(1258,14430126281),(1259,508960088367824925),(1260,101716571013289),(1261,123709622509772),(1262,12987016787981905887309),(1263,12618117929805699014681),(1264,129755929460842),(1265,1504242962169978911),(1266,508965588744929342),(1267,123709890977992),(1268,1843320),(1269,102816619602073),(1270,128658296430691),(1271,8855491064221560979516),(1272,136901480038553),(1273,468430992672538662),(1274,17833685210871661313736710),(1275,136355885252797),(1276,87971601719435),(1277,842274297670320242),(1278,102816619511922),(1279,123705729622155),(1280,119311374540934),(1281,129207382008013),(1282,826978101976098334461042810894),(1283,4243233078742872473638),(1284,8338874179505261527154),(1285,15100797081),(1286,123709756686493),(1287,124807925784691),(1288,101167352160403),(1289,522480785270915134),(1290,708167595791297905581151739918),(1291,10551803352778528759833),(1292,508965585926094865),(1293,1053945129088696458),(1294,436899197137535038),(1295,3357685765020355543046),(1296,127007620407462),(1297,72844680538322124993282214),(1298,1040433231030558895),(1299,35063091916325800731099158),(1300,62481180285764706409408955042008801321),(1301,3473467),(1302,824254950284402785),(1303,515043509127709532471063355532),(1304,1558298803491651610),(1305,11142914371302220750890),(1306,1053967122072944819),(1307,96217938993297),(1308,14698602610),(1309,1585329197751697440),(1310,1017933924859535474),(1311,1121520564311597170),(1312,1085494518957400233),(1313,1585333595798052896),(1314,508965588342104106),(1315,1035925232752582790),(1316,72845455256526777952116872),(1317,1360173952038944806),(1318,508965587134169136),(1319,436897546527571997),(1320,100616656593031),(1321,36574249231379233027620896),(1322,6789122479188067098759),(1323,123155906756641),(1324,129204025581643),(1325,8338910223695174844530),(1326,2176963526168177623071),(1327,111230030895630445861150750),(1328,8264825971336050040848),(1329,66192267688615847093600278),(1330,1040455773166362759),(1331,1053958323832209555),(1332,13208413754460270772294),(1333,1058472919582457970),(1334,1117016964684202098),(1335,1121523315976364201),(1336,986405975736017011),(1337,1017933924591100018),(1338,1044962122311319752),(1339,940940819793613608619046830160),(1340,534855084408654759800486330503),(1341,981902925864427635),(1342,950361788238839923),(1343,1630365194696540251),(1344,3579078221850168524829),(1345,7932514332894577639438),(1346,8080642274973436698738),(1347,127006882013353),(1348,3357699280217485934598),(1349,517946946456313882),(1350,1062978719844090060),(1351,12322934004627232448586),(1352,10551816850933027127313),(1353,1504321037227253840),(1354,1044962121572802695),(1355,436899197540089888),(1356,118210990121095),(1357,1117015867520909405),(1358,12685074613),(1359,56831271429371022594851252093598662687),(1360,846779546027999346),(1361,3210111812980367835146),(1362,4464621029226359275576),(1363,1974392),(1364,522479686363349054),(1365,1121523313090437255),(1366,195164521971718),(1367,66527433523256),(1368,186368428949510),(1369,120960977641586),(1370,127000640020519),(1371,106394622693016218626695200),(1372,14765744211),(1373,103366643867762),(1374,25840670990358),(1375,544759209186050283942687482001),(1376,508960090112901152),(1377,428),(1378,1080993118353596618),(1379,8634062632472007491699),(1380,12618009843415447429145),(1381,9187518983037898793074),(1382,36271648796553706417479720),(1383,842273197286113395),(1384,87421443252359),(1385,981904029939548275),(1386,1062978718434410635),(1387,1657386792460812368),(1388,1000369195234265582234898202696),(1389,14497275987),(1390,842273745229897842),(1391,118211594018951),(1392,86864572973078),(1393,34457559077345613054541842),(1394,931039717331005828323848421448),(1395,1080992564033462302),(1396,986405979695497331),(1397,1711431637659377756),(1398,121510464929906),(1399,1666456668710273139),(1400,93469629595694),(1401,1121523315976626377),(1402,127008090284167),(1403,1017931725836279922),(1404,74962256311725963015503943),(1405,1044962121573015718),(1406,124259244089458),(1407,118211795427442),(1408,11585609222867453886511),(1409,8671010163816297185394),(1410,129207382007947),(1411,1008926173902381086),(1412,1085496717980950733),(1413,10551929453568162258958),(1414,8265132223811252477985),(1415,986406530055225478),(1416,14497275975),(1417,1630361895557636173),(1418,1657456613932228655),(1419,12618036865013211652127),(1420,10551816850933027094545),(1421,14020070494803673833564),(1422,8892371075658583056529),(1423,95668115079190),(1424,127008761258150),(1425,1504321037226606606),(1426,31133049957870934872547345),(1427,13356478657134496407594),(1428,58829979230234),(1429,129205234262155),(1430,7969952822572371615880),(1431,129207717552333),(1432,129207784661197),(1433,225331384385906642155947089938),(1434,8597196169225585631392),(1435,1657386792259428429),(1436,202317723664461),(1437,127008090284233),(1438,120960977576075),(1439,1504311684532150286),(1440,8855491120853322301482),(1441,121510733349021),(1442,8560329705972183711912),(1443,1053962723757473906),(1444,1040427732599824519),(1445,12618090908207934595091),(1446,1121523315976511686),(1447,1585320400987529296),(1448,1044962122311344342),(1449,136903761952921),(1450,8117274541696272703627),(1451,123155906789409),(1452,136904231223377),(1453,7969817691493806317713),(1454,120960977658003),(1455,4243215057748501389374),(1456,4243260102541874544682),(1457,4280162589091381624882),(1458,130306826453197),(1459,1013430876934242385),(1460,1657386792460812385),(1461,1504264402646474766),(1462,1630414673122517090),(1463,53199119357155448965939336),(1464,8670987639222433071242),(1465,120410080870557),(1466,1711434386572542012),(1467,13208413748962376736809),(1468,1504264404458881038),(1469,8634085153222815875210),(1470,127006881923177),(1471,940870701837821535947617566792),(1472,1504246260704862239),(1473,36573843362474465589395478),(1474,1117015867454570701),(1475,8855477601807163850791),(1476,9150593914710593617952),(1477,8154429270511741804690),(1478,109416789487935323655462954),(1479,120410684145750),(1480,9150666051479267909830),(1481,1121499123834781831),(1482,100067437764751),(1483,12618090910408166268950),(1484,614089292400828640247793467506),(1485,13577920662914648899632),(1486,4766940730859290371193719403724914),(1487,9187537021624724537458),(1488,95668183212179),(1489,9150643533478043730034),(1490,1117024664621359281),(1491,842273747646120104),(1492,1585329197751664672),(1493,68613440138143526198296711),(1494,28110587807869520008265734),(1495,12618009843414642122777),(1496,123709488152729),(1497,129205167079563),(1498,648596970684858415),(1499,1040455772226838663),(1500,129205167079599),(1501,1058470171474722986),(1502,1711427238203187229),(1503,11585037196439035723823),(1504,8671010164369140580466),(1506,103916399558813),(1507,1842004685268148230),(1508,1711418439962665013),(1509,1824007878944710662),(1510,123709890822301),(1511,12550840490),(1512,1666398390298886226),(1513,12987052816778924843040),(1516,1085463728873414798),(1517,129205234262191),(1520,1085463728604979342),(1521,1040455770481967273),(1522,1630361895557619754),(1525,8670987648018593210506),(1526,409868252719071246),(1527,129205167079470),(1530,4464548965584940433470),(1531,118761685377159),(1532,1040428282691272873),(1533,13023865240132715405329),(1535,100616522227758),(1536,1121523865061097589),(1537,120411087585480),(1538,8117414163180929843339),(1540,103915862720668),(1541,103915862761628),(1542,1085496717980688557),(1544,1116992770998689846),(1545,1711431637256331309),(1546,126458535796883),(1549,127005942538415),(1551,131957301944492),(1552,1040449725651321031),(1555,129204025663563),(1556,100617461899411),(1558,12765628834200420835359),(1559,15638126793),(1560,1067464173972209803),(1561,1080993118353580234),(1562,1080993118353318058),(1564,14429134919),(1565,127008760782983),(1566,127008291610834),(1568,1414162722278776874),(1569,30829600828698431366184966),(1570,86871082655759),(1571,1504258906229702670),(1572,1657386792259026961),(1573,1080992568462647392),(1574,981838050986803232),(1575,1504323236518297614),(1576,12617969311018801094687),(1577,123155906691105),(1578,10551816859179364335638),(1581,10603585551),(1582,164378196393990),(1583,17531121683048928624328710),(1585,124258908258418),(1586,213862662881379),(1589,127008760971335),(1590,100617260753031),(1591,1504261105521393678),(1592,954879131560116373),(1593,134154512908402),(1595,96768433111086),(1596,11745353874),(1597,11745353863),(1598,4169446099150975762464),(1599,224308023345251),(1600,15436791879),(1601,10671562780),(1603,13872496542763753201720),(1604,18136064199188913963900942),(1605,995415378779332754),(1606,128657559011466),(1607,6862977020473640075402),(1609,121510666248348),(1610,1843312),(1611,102816082665614),(1614,235850613473294),(1616,101717107974310),(1617,7969714102104837218440),(1622,547222696003848360892736569480),(1624,1040455770549117063),(1625,1053962723757547658),(1627,792729753027223687),(1628,96217066512527),(1629,788223404620783751),(1630,123709286916241),(1631,4464634531777159290905),(1632,132503232192687),(1633,1085496717980590253),(1635,129758144512139),(1636,13577348635934797389872),(1639,39216931939441972540383522010923368584),(1641,86871284777103),(1643,13355929156955920621615),(1646,1121523315976298665),(1647,1058448728514699406),(1649,9150666051479267631270),(1651,1058466322579603590),(1652,123155504037921),(1655,136904835522726),(1656,8892398125847945208020),(1657,1117024664621220021),(1659,842273747042107549),(1660,436899745550827537),(1661,1117015867252736089),(1662,1080963972637270070),(1663,481917599077490714),(1665,981886983952531488),(1666,1035946675981058182),(1668,14698561629),(1670,6899911046515666509959),(1671,114856808354507317928738876),(1673,83571004678233),(1674,2039904),(1675,1630365194696540202),(1677,1044962121572728967),(1678,1121525514999529642),(1681,93694961032858202682998803),(1683,14697603155),(1685,123160135155913),(1687,11437499272096421175318),(1688,12765561280206010277919),(1691,1008926170479853643),(1693,12322888959833321889823),(1694,11437373169657520111647),(1695,508965587939713083),(1696,1540287703315832914),(1697,103371643899066700337438802),(1698,102816485187731),(1699,1080965627274182828),(1700,13355951674954057474095),(1701,103371643899063401802555474),(1703,118761685672083),(1704,826975986208353579167042306118),(1705,792729753027199111),(1706,222657614946376),(1708,98967926202513),(1709,224306882388040),(1710,1058470171944280203),(1712,13872496542762075299913),(1713,1085494518957334697),(1714,1837662168523931680),(1716,15089702393262884872232),(1717,1842038771873669164),(1718,102816284008587),(1719,9150666051479267631279),(1720,15100797085),(1721,1540340479873966162),(1722,1666447868389384290),(1723,12322934004627232448526),(1724,1040455773099180175),(1727,6936696433977102327948),(1730,1751932692720738310),(1735,1612345298024603689),(1736,792729753094307879),(1737,1751930493697449994),(1738,11437526291494759424041),(1740,1657386792460812336),(1741,1585333595798208585),(1742,10738720783),(1743,3911169165217732329512),(1744,1823983689688825871),(1748,1585329197751689248),(1749,91277847448039477437923375),(1753,10551947470166701637663),(1755,101167352111273),(1757,102816418250908),(1758,106394622792077815088644128),(1759,27202970889757340920266758),(1760,12618523254323059023903),(1761,282277532887434866873424109578),(1762,96768164479022),(1763,1711431636585504828),(1764,13208332681419566800943),(1766,1058458625931436205),(1769,819741997224288271),(1770,87421711687819),(1771,1040455772226789511),(1772,132503232192657),(1773,1062978719373934731),(1774,16106922065),(1775,9664061455),(1776,127005942538409),(1780,297137952068374072137322389544),(1781,103366643785867),(1782,8117490718327281189009),(1783,8080633258976881090700),(1786,7969822201690503487641),(1787,846779546564903046),(1791,1053962166686457949),(1792,86867525984283),(1795,98967926169768),(1796,931005871798913197877985361976),(1797,931005871798895159290219675704),(1799,1080990361923018823),(1802,1058470170803527819),(1808,14905478146905801613352),(1809,1080950778497736734),(1811,3874072990348069928984),(1813,13577348635934730281008),(1815,1040455771018895529),(1822,842273747645841542),(1823,13355929156954108542991),(1824,15975362285431414972430),(1825,14429134931),(1826,86871619936289),(1830,10671595665),(1834,10671562897),(1837,14020034461607534485564),(1838,16644964449),(1846,6789108968389117878408),(1847,6936682920978861400204),(1851,14430126169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbc45685191145 0x11bc57e87c485df 0x33cc5ce45e18b0a 0x6f40f648b38592) (w 0xfcc11c88b31366 0x11845e0837700ae 0x178400585851412 0x118425841ed8036)) (q (w 0x7b2459c2551782 0x17fc00583f31c2a 0x6c2f088b30b0a 0x3114098884683db) (w 0x4c63ee840106de 0x38bc10882cf0166 0x26cc0e0835f173a 0x1742c289a1040a))) (q (q (w 0x2852108c80f1046 0x301403f82711192 0x70c4fb82eb059e 0x6f415d80670c72) (w 0x7b40c3880f0422 0x2bb4411805d0bfe 0x22541fc89a10092 0x14411c82330476)) (q (w 0xdec00d85e10016 0x16144598057042a 0x28fc0e04051840a 0x203a0f6c58514de) (w 0x61c05988730262 0x7045cf81ff0406 0x2ce2c289a1040a 0x316c0f784fd107d)))) (q (q (q (w 0x1e242b789cd0fee 0x18e40c382dd101e 0x282422380b30ca2 0x1742ff83f903da) (w 0x8ec57685e71046 0x1241ea82390466 0x15c10a80091342 0x14410285851166)) (q (w 0xf6c23788c08093 0x6c02880490016 0xe7c330401b9472 0x1512024c5b10b2a) (w 0x1743d040518342 0xa8431f863880af 0xf449d89868167 0x287c5f684fb0a02))) (q (q (w 0x17422784c30976 0x7b602e89f28263 0x159a0f7c05d0d09 0xb7621282118982) (w 0xbae292835514a5 0x10741d78d930da9 0x22a445686ef0d7e 0xe7c27c435f80ba)) (q (w 0xdbe02e85590daa 0xf6e58580691239 0x28721f9cc2f15f5 0x15c5c044fb80ba) (w 0x328c106812280af 0x83606984dd035e 0x15661ae82310695 0x16c666f89d119a5))))) (q (q (q (q (w 0x194611d85851869 0x22b2342c23b1869 0x1e8602e88dd0812 0x17450382f50955) (w 0x105414080b88fef 0x280c233837c907f 0x16d2423cb430a12 0x22a602e88a90e5a)) (q (w 0x21b2032c05d00c9 0x1fca456c05d039a 0xec45d847f380ba 0x836651820d006a) (w 0x342459c2c513e1 0x17413748c188de 0x9b602e826c84df 0x9c2135c05d04d5))) (q (q (w 0x1740bd427180ba 0x5e602e817882f7 0xbea0bec05d02f9 0x17417b42fb80ba) (w 0xbf602e82fc85ef 0x1bba372c05d0dc9 0x17438246ef80ba 0x232602e8a968e0b)) (q (w 0x1f0a3bec05d0ef9 0x1743ae47c380ba 0x1ee602e87b88ebb 0x1d623dfc05d0f7d) (w 0x1743db475980ba 0x154e02e85528f6f 0x2a4246ec05d1241 0x1745af490d80ba)))) (q (q (q (w 0x274602e89e49243 0x284a4f2c05d140d 0x17445549f180ba 0x1bb602e86ec9157) (w 0x28623d7c05d0f5d 0x1745f649f380ba 0x284e02e8a4c940f 0x150a416c05d1059)) (q (w 0x174552454380ba 0x286602e8aa8942b 0x293a45bc05d116d 0x1745604a1d80ba) (w 0x293602e8c4c943f 0x18021f3c05d07cd 0x17458c460180ba 0x2a4602e8bf4949f))) (q (q (w 0x237a488c05d1221 0x1741e648df80ba 0x1dd602e8774879b 0x224239ac05d0e69) (w 0x1743af489180ba 0x298e02e8a628ebf 0x1a7a3e4c05d0f91 0x1742ce469f80ba)) (q (w 0x2a5e02e8cbe8b3b 0x348a27ec05d09f9 0x1741b44aa580ba 0x18b602e862c86d3) (w 0x15da17fc05d05fd 0x1744b0457780ba 0x275e02e89d692c3 0x83a3b3c05d0ecd)))))) (q (q (q (q (q (w 0x174339420f80ba 0x1e4602e87908ce7 0x13d23cac05d0f29 0x17422b44f580ba) (w 0x1bf602e86fc88af 0x13e241ec05d1079 0x17422444f980ba 0x52e02e814a8893)) (q (w 0x1292502c05d1409 0x1744f744a580ba 0x13be02e84ee93df 0x2e2213cc05d04f1) (w 0x1743e54aa980ba 0x1d8602e87608f97 0x33e22b6c05d0ad9 0x1745b04ac180ba))) (q (q (w 0xcbe02e832e95fb 0x31521a0c05d0681 0x1742b44b1980ba 0x115602e84548ad3) (w 0x2b2355c05d0d55 0x17408a40ad80ba 0x265602e8994822b 0xb5a0a8c05d02a1)) (q (w 0x1741b342d780ba 0xbe602e82f886cf 0x1212329c05d0ca5 0x174436448580ba) (w 0x117602e845c90db 0xeba2aec05d0ab9 0x17431b43af80ba 0x1fc602e87f08c6f)))) (q (q (q (w 0x9024d4c05d1351 0x174177424180ba 0x17602e8b6285df 0x1e063f987810ef9) (w 0x322a18dc1670635 0x59c0cd48a7914e 0x9617680248337 0x1a6a0d2c0bd0349)) (q (w 0x7ac4894b5f80f2 0x2d8e223834096c3 0x1ff25c0c68b18a5 0x20aa08ec83b023a) (w 0xbf25c4c83b1516 0x30e420846bb8d76 0x285461c8962973b 0x17641248c5e973f))) (q (q (w 0x171a124c3c717ca 0x2a5c3be8ac30c4a 0x184a2e3c31101e2 0xe9c41687830b22) (w 0x2a5e1e387748c4b 0x215c40789010fa1 0x21c5f0490190a6 0x1c48980189783)) (q (w 0xc040e0401983ca 0x79435783451446 0x1e5c2ef85888603 0x6411b830115ba) (w 0xc1c10381c08033 0x146478ca104fa 0x6445f830703ca 0xd94253401983ca))))) (q (q (q (q (w 0x23321a2c4b70603 0x265c13f45df8af6 0x22fe11c861b0af6 0x2c16285df14d9) (w 0x18fc43f42c5917e 0xcf22efc89d1a82 0xbfa43fc33b0082 0x1614504455d8aba)) (q (w 0x1be402c800a919b 0x63c7228189016a 0x1d042ab8c531972 0x1cd20c7c55718a6) (w 0x241c2a246f98be2 0x2e5c2ad8064932f 0x2b0a504c16d02d6 0x376a087c387021e))) (q (q (w 0x30c460f42398472 0x2c1411c83d70116 0x19b63368ba48473 0x18aa43dc87b1045) (w 0x289460d45918b22 0x29b609b869a944b 0x105c20783e51155 0x1a625cbcac30e5a)) (q (w 0xe2c20940e581ca 0x4f441d4ba580f6 0x1a3c36a4bc3909e 0x103c009839f17ab) (w 0xebc09b84f7081a 0x103e28b8910873f 0x364c1af84c71271 0x2f5e56186bf075e)))) (q (q (q (w 0x2f760f583950b4d 0x63a5efc02705c5 0x8744fa418f852e 0x1a9419e87b1042e) (w 0x147c3fe433d83de 0x1a8c3fe49f58f5e 0x2f862c28b448d47 0x12c25f2cd9311a5)) (q (w 0x1c12070c0e1165a 0x70c17e4b2d9cee 0x36546cf862a97cf 0x1a5c6c28be497d3) (w 0x87410b81c50396 0x7bc493826d04de 0xbe270802e843b 0x7ba3b0cc450ec1))) (q (q (w 0x210643888411c82 0x1f44049875510a9 0x24e034884f10a2 0x1d562598ad30969) (w 0x2ba205c40b0a01 0x295a05bc0b707f6 0xb644918b4309c2 0x2b4e3ab81470a7a)) (q (w 0x295c5ab8a991685 0xe4c5d84be58eae 0x2f9429789e70316 0x37c4b549e78eae) (w 0x2c405c8087053a 0x184269868b000e 0x13740c5819113b6 0x1d5c0c489e70af2))))))) (q (q (q (q (q (q (w 0x18426d873692d7 0x28bc12d81c109b7 0x1844b580298052 0x13644ed818b0322) (w 0x1d5c0c4857909ba 0x280c4f7425b93ce 0x9640e0829b069e 0x2e4443816101b6)) (q (w 0x138c44b885b00c2 0x2d5c4f38ad30312 0x96c52b8c53004e 0x81c33848878eae) (w 0x226a4b5c0b902c2 0x17c1be81c10726 0x2fdc058489b80c2 0x49c06e889b13cf))) (q (q (w 0x9c4438bdf0242 0x96c52b8b5718a6 0x29e212dc7570312 0x2a645e648878312) (w 0x6244438c530af2 0xac4f348878eae 0x295c0c88579179a 0x221e3ab8189110e)) (q (w 0xac1de850d0f65 0x15e429a8bcd0726 0x1c0c48a570322 0xba015c25b0eae) (w 0xbe2bc8bcd02aa 0x49c09080dd1135 0xbc629802717be 0x1d5c0c488870056)))) (q (q (q (w 0x63401380e08057 0x1c0c4802b0316 0x2494429402b8eae 0x21c411828100d2) (w 0x592017c75718a6 0x36c2f68a550652 0x138c524829b0382 0x1840c480270172)) (q (w 0x13746298b57112e 0xc1a0aac7570056 0x1694017882b12d6 0x8400f84e312b6) (w 0x2b7c5c58155053a 0x2c404380b9000e 0x225c0308189004e 0xac26e8c5316ae))) (q (q (w 0x37c39b402f8eae 0x2c405c8087053a 0x64403084d3000e 0x295c01589db0d16) (w 0x1d5c017818b0312 0x276c49180610052 0x295c0c5819109b2 0x1d5c0c4802b005e)) (q (w 0x6445d88c528053 0x12ca015c01d0eae 0x9c52b8cbd09a6 0xa43ab801d0056) (w 0x18cc0b587a88057 0x1cb43a5840d0822 0x16241bf8a8d1586 0x10543ab8af50966))))) (q (q (q (q (w 0x98c25884470052 0x12c422f8461091e 0x10d421e8bcd09a6 0x62c0c88439197a) (w 0xbe01487570312 0x381a06fc7611045 0x55613e827f040e 0x2fdc1bf802301be)) (q (w 0xb8c09384151762 0x137409080dd197a 0xbc014802b0312 0xbc26e80e10eae) (w 0xbe01580070312 0x215406fca1310ad 0x81c6a38e070c06 0x8c05b81550502))) (q (q (w 0x2fdc259837d1376 0x48406e87411532 0x10540c48bdf024e 0x314c5ab802b0052) (w 0xae3ab802f14ae 0x2b0c3968c6f109d 0x1d04271868c816f 0x295c0158c5309ae)) (q (w 0xa60148757005e 0x249442985bf15f5 0x208c0348281172a 0x1d040c780b10172) (w 0xa400580590312 0x314c52b803316ae 0xdfc4d2402b85da 0x1a414084110c2e)))) (q (q (q (w 0x12ca017c0b10172 0x215c211802f0756 0x2b0c3c1872d0056 0x20ec0c4885112ea) (w 0x2d5c014800b00b2 0xae6298a570066 0x17ac72e88411045 0x292403480830502)) (q (w 0x2c405c825104ba 0x49c47781c10646 0xac41585ed16b6 0x14cc44b85310312) (w 0x295c5a1803300b2 0xa4005850b18a6 0x225c4e5402b96ae 0x14cc01580d31686))) (q (q (w 0x314c5ab8a570a16 0xbe10381268057 0x2d540b080db0ea5 0x140c25640e180b2) (w 0x2c405783ab01c2 0x37bc44b837d0066 0x62402c804f07a6 0x2be6298b5714ae)) (q (w 0x14cc5a180330ca9 0x57c16d825e82cb 0x34c23680d102ca 0xa40c480af0016) (w 0xac6298b5714ae 0x2be014800a8057 0x584068c34f06cd 0xb64344850b0096)))))) (q (q (q (q (q (w 0x14bc58281890d16 0x12e1ab802b015e 0x2834236877b0315 0x1d5c015804b08da) (w 0x104441f826e8057 0x2b0c0f7872d124e 0x2d410480368097 0x27d442d40378162)) (q (w 0xcbc42d40af909e 0x5720b2c83b0ffa 0x62c0c484b1091e 0x62c29a80590eae) (w 0x10d44ed8cbd0eae 0x14d406e8b54831f 0x1d5c1ab818f197a 0x276c4b8800a831f))) (q (q (w 0x63c21a8029197a 0x1cb43d58b6a831f 0x203c3e8806f1586 0x63c0c8868b10ae) (w 0x13e442a418f8eae 0x96e23084ac84a3 0x57212ec2771045 0x272c055837d07ee)) (q (w 0x2ae06981891946 0x225c44583fb02b9 0x295c0c480d30156 0x1d5c0c78c5316ae) (w 0x98e72e88508157 0x295c2718c530e82 0x94213bc757031e 0xac2864251912a)))) (q (q (q (w 0xdf41f783f904a2 0x10541bf83ab0732 0xa4055802b109e 0x2ae13b84b304ee) (w 0x2c02c818902b9 0x314c5ab802904a3 0x25cc01584990eae 0x2d5c52b80dd06f6)) (q (w 0x2ae0c780ab0eae 0x1904330895d10a5 0x213c69f89aa831f 0x15e47058e090a22) (w 0x1e7c0c784b70216 0x190456183a70e96 0x31c2085c68b0312 0x1bdc030815d09b6))) (q (q (w 0x64c2bc84d313b6 0x1f9c01585870216 0x6440c581890156 0x42e3ab885b14ae) (w 0x2c13bc53702b9 0x134c4ed806112b2 0xac01481930af2 0x6440c581890156)) (q (w 0x244213ec75714ae 0x15e418a85110bde 0xe9c3cf818f096e 0x216c085827d0b12) (w 0x1d5c015818914ae 0x1954412410b8156 0xddc64984b30762 0x62426e85791386))))) (q (q (q (q (w 0x42c055802b0052 0x9f62078850831f 0xa454683771a09 0x216c13e85ef0b12) (w 0x9fe0c7802b109e 0x18ac199854310a1 0x26b442a857d0a8e 0x216c32089451326)) (q (w 0xa5c14c8666853b 0x19842d4868d0c42 0x1624055827f096e 0xa742f7864118a6) (w 0xe9c3cf885b04fa 0x20ec015884f10a6 0x1a320c7c757031e 0x9fe1ea84030bfe))) (q (q (w 0x9fc42a8c2d101d 0x164561874b112e 0x38405c427f98a6 0x12cc1cc83b10533) (w 0x6244de844704fe 0x213c41d81930156 0x256400580590056 0x63c0a380290216)) (q (w 0x15e213fc75718a6 0x63c0c9827f09ba 0x2ac01581890216 0x25cc6f6837c8217) (w 0x16414c418f81a6 0xcc2718d0484ff 0x2d5c014800b04fe 0x42c3448c5314ae)))) (q (q (q (w 0x9fe3ab81890156 0xac13f8d2b0569 0x1d5c3448a5709c6 0x272c1cc427f8216) (w 0x138c13f80d30966 0x1a2452b8b5718a6 0x42e3ab80290216 0x70412987b713c1)) (q (w 0xc4223815b05c2 0x62465184b10246 0x94e015884f01a6 0x16a433083a70f3d) (w 0x1a3414b84b70c42 0x389a13fc85b0c82 0x203c62d8661043a 0xa0412683510f3e))) (q (q (w 0x1c1448887af074e 0x9fc4118097016a 0x12dc271885b0c82 0xff41f8819304a6) (w 0x2f341be883b00c2 0x1d5c01580290312 0x25cc00481030156 0x13844e5421d8a22)) (q (w 0x94e3208660849b 0x624126821d031d 0x1374106421d81a6 0xa40c4821d18a6) (w 0x8763ab83570eae 0x6242bc86b106ad 0x93608580ab0eae 0x180213fc8af1045)))))))) (q (q (q (q (q (q (q (w 0x203c5e1829995b6 0x1d5c015884f0a22 0xa5e14b8822853b 0x2d5c014821d04a1) (w 0xa743ab824d18a6 0xc401780b884a3 0x98440080b4805f 0xdf401781c10ea6)) (q (w 0x2ac0c484b30722 0x87400580590216 0x36c14e8c530052 0x9345ab825101ba) (w 0x16414e82cf0eae 0x9345ab8c530016 0xbe10e87570052 0x2d5c0c4811702b5))) (q (q (w 0x54025425189ba 0x21445e18b1908aa 0x12d435f837f101e 0x1a404188231586) (w 0x64c45382510162 0x2ac0c482cf0a22 0x216c015884f09ae 0x874005805909c6)) (q (w 0x13746298b570052 0x2dd2128c757005e 0x38455f429d8a22 0x6244a28935053a) (w 0x1dda070cc5316ae 0x2afc42a85ef0502 0x3840c98a6b0806 0x13c02680831046)))) (q (q (q (w 0x20ec08580ab00d2 0x13841be802b109e 0x164271885b09ae 0x2d5c014821d0016) (w 0x1d5c01784dd18a6 0x2d5214ec251069e 0xad66298b570326 0xad216dc5ef04f9)) (q (w 0xa74058811701c2 0x216c02c8251069e 0x2d5c629800b06fa 0x137426b84e109c6) (w 0xa40c4821d005e 0xbe05587570056 0x181a070c1751369 0x8141ef840304c2))) (q (q (w 0x25c13380e10e0a 0x1a2c01b827702c2 0x134c26c892300c2 0x9344ed885b096e) (w 0x295c0c581910d12 0x1d5c055810b005e 0xae01481890056 0x164017c19302c1)) (q (w 0x34c46040ab8312 0xac014800b0cba 0x2ecc070cb5714ae 0x3cc0ce410b8056) (w 0x1b8c17e86950d96 0x89c1c586ff0dc2 0xdac02581ef048a 0x1a442981cd124a))))) (q (q (q (q (w 0x18ec0298a6b1046 0x51452b81030312 0x2d5c02c803b0132 0x2c208bc5d318a6) (w 0xf54027837d11de 0xc408582a1022e 0x2ac1ae835b0382 0x28e452b83310312)) (q (w 0x20ac11d8c5300b2 0xac5ab80e10e2a 0x3740c98b0c8157 0x38451c8a570156) (w 0xe4442940ab96ae 0x225c1be8925199e 0x2e420182810416 0x208c4fe882b0312))) (q (q (w 0x2c3406e80690c76 0xd741ad81c10062 0x28e40298193059e 0xac5ab80e100b2) (w 0x2142085cc5314ae 0x31bc39389351cb6 0x215c303810b082a 0x1a40558855109e)) (q (w 0x64c167835d069e 0x38402c8a3900a6 0x14e5ab802b18a6 0x14c3a0829b0171) (w 0xd6c06e81c10062 0x64c1678b0d06ba 0xac51c8a570312 0x314c5ab80e100b2)))) (q (q (q (w 0x36c1ad815a80a7 0xd3c58386908217 0xf1c37682cf00fe 0xa6c20a88570326) (w 0xc44bd80b10502 0x8d402688230382 0x28e44278215045e 0x16408580ab10aa)) (q (w 0x295c5ab80e118a6 0x2c208bc1890056 0xba105c03107b2 0x13c10581c106ba) (w 0x2ac085811700a6 0x62451c80e100b2 0x314c5ab8a570056 0x35fc6f5800a805f))) (q (q (w 0xa40c4805f06ba 0x314c5ab8a570056 0x2ae1a5802a80a7 0x213a070c29b086d) (w 0x21543808ad505b6 0x216c070885709de 0x62427084e3112e 0x14c0e08031005e)) (q (w 0x2d5c1a78c5314ae 0x24567802e81c3 0x14c0e08b5b0056 0x3840c48a5718a6) (w 0x295c5ab810b0156 0x37a017c1890056 0x2c4140829b082a 0x8ec026897b10aa)))))) (q (q (q (q (q (w 0x42c0e08031005e 0x2d5c52b802b0312 0x32b2017c05318a6 0x7040188e6d040e) (w 0x2c069810b02ba 0xac0148189005e 0x14c6298b5714ae 0x70415e80d6805f)) (q (w 0x34c4e5803106fa 0x18400588970caa 0x314c029802f00b2 0xa40c48a5716ae) (w 0xcc5e6402f8056 0x3342bc812101aa 0x25cc2588cbd019e 0x2c26e802b0312))) (q (q (w 0x2a026c02f0052 0x1374026818d041a 0x13601780290312 0x32f42bc85110f5d) (w 0xd3c258846f08c6 0x216c0158d4f0692 0x1340c881890d12 0x2ee404b4053805e)) (q (w 0x32c1a78c7313de 0x1cdc01b8161019a 0x276c2b9849300c2 0x351402984d91246) (w 0x1a24345885b0016 0x624026818b0322 0xa6017802b0052 0x164269892304ed)))) (q (q (q (w 0x5742478cbc806f 0x14d4453404d8af2 0x136258804d0a5e 0x62c0c88059006e) (w 0x2401781890206 0x16402640378052 0x137401480090312 0x24567404d805e)) (q (w 0xd9c0a78a1880a7 0x1904029823b10aa 0x1a2c344885710b6 0x1340a3831b0ffa) (w 0x1f9c40780290056 0x2c52026c02f006e 0x208c42a8a330dce 0x14e10a82350476))) (q (q (w 0x27bc46d82d9016d 0x1f44213806f10aa 0xd3c344885b10ae 0x203c34580530696) (w 0xac026818d005e 0x263432840618052 0x1ca44c987690a4e 0x12cc1bf84110e4e)) (q (w 0xa8403086850af6 0x1374344885b069a 0x215c3e8842700de 0x1a2c01b87e700a6) (w 0xa4026802f101e 0x20442b40298056 0xa63ab80288057 0x21446ee8b9d143d))))) (q (q (q (q (w 0xbe561872d0052 0xf3a01bc5110f71 0x2f5a026c6950e42 0xe9c3a880550c0a) (w 0xd4c2fd837480a7 0x18618c89370e06 0x18603082d31791 0x112c32284b9144d)) (q (w 0x2ae25f86ee8103 0x2f1a058c2a105f9 0x11ac38b40b780f6 0x35e09b88dc81ab) (w 0x37e008801313c9 0x38602080430ee9 0x9aa085c2ab05f9 0x230a08bc1f903ea))) (q (q (w 0x208a090c0f50942 0x8a4411415d8522 0x81e3578822831b 0x208a105cc971045) (w 0x194427420d9012 0xa84313421d9786 0x8a60e68dc905fa 0x203a126c7a10dc9)) (q (w 0x208a039c85100e6 0xf6c41142518e46 0x9de48e882284d7 0xa762f1835d0f9d) (w 0xe1215ac8df10a5 0xb6e544869b18fe 0x21ba170c90b1045 0x204a18ac8df049a)))) (q (q (q (w 0xc6640888171242 0x148420e899911ed 0xfa448c872b1276 0xc6e3df87590dde) (w 0x1d40bc8043021d 0x24ec20e8d410d06 0x3ec45e89190e56 0x1efc3ac86ef07d2)) (q (w 0xcbe1c388df03de 0x234a199c89310c9 0x1b6434980750272 0x34bc17e830f03aa) (w 0xdd60f786ff0556 0x2702192c3251be9 0x3f408543859232 0xe1c49d8a9e8217))) (q (q (w 0x24ba1c9ca3b0846 0x1ec4c342918522 0x24ec5a583cb188e 0xe1c54784230726) (w 0x2cfc2c943b19476 0x2b0c39688570fa2 0x208c200826f0386 0x21521dec1ef124e)) (q (w 0x20ba1e7c84f079a 0x306a1e9c835079a 0x111c3db43d982aa 0xee60da83b887b7) (w 0x160a1f8c3231835 0x9ec41143f9955a 0xfee07e8abc84f7 0xf621fec13b0e89))))))) (q (q (q (q (q (q (w 0x13fa1ecc1e7144a 0xf62207c8ab080e 0x2b0c35f817900d2 0x10465218bd687b3) (w 0x1afc0bc8517081d 0x2f0c21ac8511586 0x10de427894512a6 0x9f422481b70ad5)) (q (w 0x4f461685010782 0x213c41d885b089e 0x163421b8029109a 0x25144a9890f0c1a) (w 0xacc2f0800a836f 0x4f439c861b0916 0x161456189070666 0x25144a98435036e))) (q (q (w 0x366c40687b684fb 0x1ce4425884517a6 0x4f409b86050a2e 0x9f421a83c18666) (w 0x241c4a28953036e 0x6c159427d9586 0x36cc19983c11192 0x241c13e88230ece)) (q (w 0x6de0db8ac30d7e 0x2144518840705fd 0x4f441580fd11a6 0x213442d894512a6) (w 0x8543d8427d8052 0x99c0ba827c8567 0x18046cd8a8884fb 0x25144a985171462)))) (q (q (q (w 0xa44268ac3120e 0x208c10780fb10a2 0x4f456186bf04fa 0xa4426883b10b6) (w 0x4f6345884f036e 0x6de07e801b1099 0x9f63b383d91045 0xd7a199cd930d2d)) (q (w 0x57a029c0530996 0x2cec0c78477091e 0x27345e681ad0962 0x213442884dd1676) (w 0x3f4029834f0fce 0x22f44158b8911f2 0x7bc02a827d1a06 0x20ec5e1884f02ce))) (q (q (w 0x282428985b480a7 0x57e014884d0846 0x15fc21384850b69 0x1a643648763033e) (w 0x1fc10780fb0006 0x12940af844f08f2 0x21343a581ef117a 0x2b0c396873d0052)) (q (w 0x3f42b48374831f 0x14ec0c781071056 0x22f439e874b094a 0x174c0f78ac3043a) (w 0x20ec5e1858d0c6e 0x213c014884d089e 0x59c0298357028a 0x14e09e885b10ae))))) (q (q (q (q (w 0x9f20c7c5851add 0x1ccc31e420f9786 0x215434d87a90f82 0x1d40db80f301fa) (w 0xda402a874b00f6 0x14c107882b1586 0x83e41d8bc3109e 0x5b403a8aa30951)) (q (w 0x14542b085131152 0xe9c3a88423097e 0x2b0c39e874b094a 0xa442681ef117a) (w 0xd7e2c08a7e843b 0x1ec03a869b0eca 0x21543d483c70c5a 0x129410e8851040a))) (q (q (w 0x22f439e874b135a 0x16340f78ac3128a 0x215c5e1884f00a6 0xa4426885b027a) (w 0x148c2b24053841e 0x355456c413d882e 0x2f1c09e87fe841f 0xe9c46e807b0ea2)) (q (w 0x1dfa10ec6e5049a 0x1bbc45584c70c82 0x1eb42858a430a22 0x20ec2e989750ea2) (w 0x3f412643c190b6 0x14a1ecc84d097e 0xf0630688510782 0xe3c321844b13e1)))) (q (q (q (w 0x1d9438e871b0afe 0x290c4f18017178e 0x25d456187510e5a 0x316c3b38abd172e) (w 0x2c3c258438f82ce 0x225c21acaf5080f 0x41c415807307b2 0xefc1e883d7071e)) (q (w 0x14c2c681670782 0x214442d883b0ba6 0x4d42908aa280e7 0x2e5c377831b0272) (w 0xe3e0b38c5b0ece 0xe3c0ba894f0499 0x1cc24b884d097e 0x216c41d805309e2))) (q (q (w 0x2c1421a407390a2 0x2aa425b8511109a 0x37740298a1f1156 0x1ce039885710a2) (w 0x206c3e2424d8d16 0xf062c2852b158a 0x19c24681bb0ccd 0x2c1e881eb1642)) (q (w 0x1614539801b16e2 0xf045828067831e 0x1cc00d8a73049a 0x1aa20c7c58500a6) (w 0x19044f8424d8b0a 0x5c5e387650afe 0x142c22383bf13c6 0x2b0c297872d0a12)))))) (q (q (q (q (q (w 0x316c55e8767023a 0x14c2e9858d02ce 0x47642d883b00e6 0x144429789cd16e9) (w 0x115655c8784887b 0x1efc3d68793087a 0x216c029807312ea 0x41c41d882b0556)) (q (w 0x63e0c7811d823a 0x2be46ae8bb70015 0x111c2388341163e 0x1a2c0db884d0f8a) (w 0x63c4158a39049a 0x14c039811d0b0a 0x12ec551407382ce 0x14242238341094e))) (q (q (w 0x1afc58c8139026a 0x313a08ecac30e7a 0x2b0c396811d0832 0x10845b0800a831f) (w 0x13942bc8439197a 0x2a231c52f160a 0x32f406e8421099e 0x2c1427285790872)) (q (w 0x17b40e040dd8a5e 0x1dfa21ccb1d0843 0x19044ba8a910f5a 0x3f4155808108ef) (w 0x10ec52484391056 0x1ee41cd803310ae 0x295c0c485111686 0x214425f816718a6)))) (q (q (q (w 0x11da21cc029109a 0xdc61b883730a46 0x142c1b9c3bf0c59 0x2b0c53a857b13e2) (w 0x70421d8a4888ef 0x5a423b80330bda 0x19842d48371023a 0x316c4ba879f0c82)) (q (w 0x295c0c48107163a 0x213442884bf18a6 0x216c0b383570872 0xa402985d31076) (w 0xdd221dc60d00e6 0xdc41c48453023a 0x3f425f87190d3e 0x10ec41586410556))) (q (q (w 0xa4426858d0c1a 0x59c1ab843910a2 0x174c039883b10b6 0x316c627411d80a6) (w 0xdc6561872d02ce 0x31441c4845306e9 0x41c41580fd0e32 0x3774561873d06e2)) (q (w 0x174c2c68439023a 0x12fc1ab883b00a6 0x216c014884d10a2 0x223a08ec07302ce) (w 0x2b0c678873d1ae6 0x111c28188951266 0x12fc29885330f8a 0xdc642d8029109a))))) (q (q (q (q (w 0x4a46ec8b6f0381 0x37044664129963a 0x2b0c39e81291056 0x213425f81890b42) (w 0x9c04a885b0052 0xdc44738b050016 0x14c08e835710a2 0x59c0398a5718a6)) (q (w 0x111c1b28c508253 0x4a4033882b119a 0x14c1b88b0511ce 0x214425f816706ae) (w 0x216c0398029109a 0x2e1c0a5411d823a 0x1f9c27284630af2 0x99c62d818f01da))) (q (q (w 0x2cbc41d8189020e 0x1a2c42b81ef124e 0x14c08e83570a5e 0xa4426885b02ce) (w 0x1fac220412980e6 0x139432085790c56 0x42c37581c301ba 0x4a441580fd0556)) (q (w 0x6243df86fb0f26 0x1a2c426885b1076 0x2cbc0b383570a5e 0x47402980730052) (w 0x223c5c88b3481bb 0x111c1a0837f15f2 0x624033894f119a 0x1a2c5828029109a)))) (q (q (q (w 0x14bc06e88e70b0a 0x59c0398357023a 0x3f410e406780a6 0x3765e98dbc80e7) (w 0x26540f980151885 0x2af409c813511c6 0xbb4083827d18b6 0x7bc493858d02ce)) (q (w 0x1c6c2638d64823b 0xbe2094c13d1486 0x35ac33188b503ee 0x304c39281290dba) (w 0x47441582ab0c82 0x215442d883b0b1a 0x1eb43cf875110a2 0x19c3df86fb074e))) (q (q (w 0x745b784208297 0x70c2d389bf1af2 0x316c47189950502 0x20ec2c581071482) (w 0x760f7892710aa 0x114c1c4872506e9 0xaac07e8c510e32 0xa44268ac30e7a)) (q (w 0x75c16b86d685f3 0xf2c1c083890d06 0x15c14282830786 0x37744718b79132a) (w 0x41c00e8c5b10ae 0x314c25f82f91056 0xa44268a5716ae 0x1cb4493814b0312))))))))) (q (q (q (q (q (q (q (q (w 0x21544288ac303de 0x16340b3883b10b6 0x1b6c0eb401d80ce 0x52e6b083a4820f) (w 0x11ac28489d51685 0xb5e07c817a83af 0x2e3217cca391099 0x86c60985f50c7e)) (q (w 0x273464487fc86e3 0x87c029801d03ae 0x316c03388551076 0xe3a0ebc17502ce) (w 0x13c40eb884d097e 0x216c41d801d00a6 0x263a0ebc17510a2 0xe246214375971e))) (q (q (w 0x2c642548139026a 0x92c1688000871f 0xe3c0b487e119fe 0x249c136827103e6) (w 0x2b0c0f786bf0e7a 0x75c014884d097e 0x742c6816718b6 0x87c176885110b6)) (q (w 0x19c42a883b02ea 0x1b9405b88dc8003 0x3e4079869a816f 0x28e41ec41d7816e) (w 0xce417e424b9056 0x15ec31687750386 0x1bdc20284090b4a 0x2d0c29885610b7e)))) (q (q (q (w 0x1bec1d387510a22 0x314422380fd0f7e 0x1c641bf8ac30e7a 0x2d5c42a883b0a12) (w 0x1cf44158c51088e 0xa442684bf1586 0x740b380010496 0x216c428805300ce)) (q (w 0x215c68487b8871f 0x12fc6288447071e 0x1cf41258029109a 0x216c029801d1586) (w 0x6000882b10a2 0x47442a401d8d16 0x221208ec0671076 0xb64295852d0f4a))) (q (q (w 0x1a640f981068497 0x4d407d899504da 0x9f455e89270272 0x316c125884d03de) (w 0x20ec42a8175043e 0x14c2c68167023a 0x41e176800100ce 0x21544ca81c319c5)) (q (w 0x208c4938c5b1076 0x162c3458d6f03de 0x476000806702ce 0x1eb43d8835311d9) (w 0xe9c0b486a10ef2 0x87c62d818f1456 0x216c42a817510ae 0x51c297868b1076))))) (q (q (q (q (w 0x41c014884d023a 0x19c029858d02ce 0x137429e41078002 0x5a647986ea823b) (w 0x24343f381b30fa1 0x20aa0c7c12b142e 0x6bc3fe416982d2 0x44c146418f831e)) (q (w 0x1bcc294861507ca 0x35ac367874d083e 0x12dc46b4113861e 0x111c089870506da) (w 0x1e141a8835308fa 0x1e442f88b1b0f1a 0x14c27882ab06ce 0x216c41d80010aae))) (q (q (w 0x1eb43c1882b10aa 0x1bec561872d074e 0x7bc35287bf0f26 0x7442b810700ce) (w 0x144416c884c8227 0x1ff40958bbd0e1a 0x29120f9c5f11076 0x2dc19c87650b02)) (q (w 0x20ac479816911ba 0x142c2c08b6c82d3 0x2132125c0b70eca 0x5a412580fd023a) (w 0x215c08981f30a5e 0x1eb435f89ad003a 0x20ac1d38ac3128a 0x14c2c6883b10aa)))) (q (q (q (w 0x76083800100ce 0x1a5c46983891b09 0x7ec144806f16d6 0x32f44e889c90fa2) (w 0x1cac35080fd082a 0x15ec5b6406f9456 0xdfc2238b910a0a 0x47625b871918a2)) (q (w 0x15e442a8ab300dd 0x1cf43d688eb023a 0x28ac56183a70ef2 0x216c42a88570be2) (w 0x51c297868b1076 0xa4426882b0226 0x4083801d0312 0x60b3805300ce))) (q (q (w 0x2e7a00ecd911045 0x29f440e81c30616 0x14e2e489bd104a 0x232426384cb0efd) (w 0xe9c3d68517090e 0x86c2fa85da80df 0x44e2178d5a820f 0xc5a08ecac10fa1)) (q (w 0xcdc12388dd0666 0x363c2ec80ad008a 0x5a616987bf0ed2 0x23740dc80e901c9) (w 0x5a40228337048e 0x1da46c785d9015a 0x1152022c2d30f7e 0x244433e8511066a)))))) (q (q (q (q (q (w 0x46441540e58c82 0x4a434d81d7001a 0x216c41d8139026a 0x3a600083a70ea2) (w 0x6e40fa8b110b31 0x12fc265884d1aaa 0x227c3318661096e 0x23ac291852106a6)) (q (w 0x190441d89110cfa 0x1da41d387ad0f3e 0xabc34d41698f7e 0x854463812900ea) (w 0x3c0b485ef0bd2 0x162407488dd02f2 0x1d4442d88531076 0x456186bf074e))) (q (q (w 0x28a418b40e98f1e 0x1f9c15582a711f6 0x17e422383130f0a 0x1ff407285090bee) (w 0x20ec5e1812b087a 0x1eb43cf87830c82 0x12dc3df8793074e 0x1d6c68140e590a2)) (q (w 0x1ff447d8123024e 0x20ec0b3884f1252 0x1a943a583a70f5a 0x7ce561885103de) (w 0x32f40e080d90015 0x15e42ba8031004e 0x35740d98123024e 0x316c48688230fa2)))) (q (q (q (w 0x10f40bc806902ce 0x237408487e703e6 0xc2c72e885101ca 0x215c15c8c87096e) (w 0x1904429858901d2 0xe9c3d6879f10b6 0x3660008ac30d7e 0x158c3308521113d)) (q (w 0x214c0b485f311b2 0x1904609879f0ea2 0x20ec15383a70f5a 0x27c442a878f088e) (w 0x190406c84af13da 0x112072c00110b6 0x215c1b38c870be2 0x3644f6885501ca))) (q (q (w 0xe9c4a2879f135a 0x190400088531076 0xe7c51d404590b6 0x39607e845c81b3) (w 0x1172074ca2d060d 0x2134091c10f02de 0x3f417c4169877e 0xc1c15d815483e7)) (q (w 0x5520f2c1e518da 0xc22074c0e9145a 0x3a651680e90576 0x102a035c2bb00d5) (w 0x7944de82c5088e 0x1da4561874b00d2 0x2ac422d41e58f7e 0x91e07e89688437))))) (q (q (q (q (w 0x28ec125c51105b1 0x4a4006869a84db 0x21c411427d8152 0x208c00c82c4810f) (w 0x1efc3b48767070e 0x2b0c35f817900d2 0x140428d821a8513 0x1d41e387c112c2)) (q (w 0x1afc0bc800f0e96 0xa6210dc8dd1586 0xa3628b88c9096e 0x104c1f180430099) (w 0x103a026c0fb188e 0xa9e1b48ac30e96 0x213c42b8da910a1 0x2132157c3a70ea2))) (q (q (w 0x1d1a0f2c28903ca 0x63c26e8aff0326 0x20ac07e88f3109a 0x340c62d882303ca) (w 0xda45e1885302ce 0x1afc41d884f00aa 0x11400084371586 0x290c0618bd4831f)) (q (w 0x3c3d482a700ea 0x1d44427805506d2 0x216c561874b074e 0x7960c7883b1786) (w 0x116c3af841f1929 0x30c23e869b0e66 0x2f0c3d487c100ea 0x1541b4800f10aa)))) (q (q (q (w 0x2b0c3a5883b109e 0x1140c781e510a2 0x20aa02ac00110a6 0x4d4094827d03ae) (w 0xe9c3a8883b0272 0x20ac0eb81288273 0x5e4411807501d2 0x1d4435f81390ece)) (q (w 0x216c41d83a71586 0x15402280950002 0x5a428540e990a2 0x4ac3fe852f05b2) (w 0x253a0b4c4f11076 0x23743c3884d0512 0x4429804502d2 0x2132074c0e900aa))) (q (q (w 0x4a434d80f501aa 0x23740bc807b00ea 0x11402a885b0272 0x1afc1d387510b0e) (w 0x35600080e91586 0x4ac09188d50ff9 0x12ec20f412389e2 0x215c4ae8ad70bbe)) (q (w 0x5e403a868b0d36 0x117407a80fb0246 0x214c41d8a39109a 0xe9c3cf878309e2) (w 0x2144561873d0d7e 0x3a42c3885501aa 0x4022885b00aa 0x10fc07d8130808b))))))) (q (q (q (q (q (q (w 0x1afc4908387094a 0x2b0c3a5873d0e5a 0x13fc613868080ab 0x237c261874481ab) (w 0x43c0b6807b00ea 0x3a6014884d0a02 0x35041a084c31665 0x147428d80e909e6)) (q (w 0x1d2c35f873d094a 0xa442683871586 0xf1c49d80e88247 0xa442683870f82) (w 0x1d14008896281d3 0x127c261849d02fa 0x3ec16d8c468023 0x3a446f83c902da))) (q (q (w 0x1da4561874b0e5a 0xa442684510f7e 0x213459c83c90022 0x1afc1d387830052) (w 0x18043df87690b56 0x46561874b09fe 0x12ac03a80c906f1 0x1cf435f817d0ad2)) (q (w 0xd1c08685048257 0x12a425584b7088e 0x12dc2e6410d8a5e 0x10541df83470a0a) (w 0x4340b68c47021e 0xa44268189070e 0x14bc561873d0e5a 0x12542768212821b)))) (q (q (q (w 0xa6c18f81df16b6 0x29242f681c1005a 0x46420a8ddd004e 0x1cb40b6882b188e) (w 0x62456188df0e32 0x59c6298a5710a6 0x213442d8851097e 0xd5c013c0291902)) (q (w 0xb602281670002 0x1a2c42b81230021 0x21344278bc300aa 0xa4016885310b6) (w 0x149a008c001008a 0x434429412393da 0x1141ab80010022 0xb5a008c02d02ce))) (q (q (w 0xc74508402d80f6 0x1d444a68b22808b 0x356449681d8821b 0x4e60f58d1a8263) (w 0x2c0f58cef06c1 0x29cc51f825707ae 0xcba0b4c58514de 0xc846db416d8ffe)) (q (w 0x1cb450286e482fb 0x11cc05b418f9586 0x1ce445141d989a2 0x117c61041df8ace) (w 0x2aba0f2c4b10966 0x79213ec1c316fa 0x2e1412a4289912e 0xa6e388857e84ab))))) (q (q (q (q (w 0xe2462883e51759 0x1cf438c87b90702 0x2daa153c0431586 0xae61378c49156a) (w 0x85c34c876505a9 0x21fc19d8135178e 0x1e4c1558a8b177e 0x72c0f786a50f7e)) (q (w 0xbec1858126826b 0xdf459080330386 0xaee2c283d11296 0x16141268b0906f9) (w 0x16dc25c82a6858b 0x234c396813716f2 0x1162153c0fd1586 0xb4e317862b08fe))) (q (q (w 0x258a16ac28d10cd 0x3e40e886e50026 0x2af216bc7bf0ed2 0xeec17e42db83e6) (w 0xc4e3df86fb0dca 0x1e415682a51315 0x1efc37d86e505fa 0xbf406282fa862f)) (q (w 0x1e601e81cd00f2 0x104122869902c5 0x3e40b7836b124a 0x10c5bc40c581e6) (w 0x5ea03ac07502f2 0x22f437f817700f2 0x1be320806e80f3 0x238c1a9809b049d)))) (q (q (q (w 0xe1c6a8409b91da 0x12f425c84231476 0x5be25f8a1e82c7 0x2ba20bbc425090d) (w 0xbaa127c00907ae 0x2c1c45542eb897e 0x12fc0ef43219c46 0x2cb206ec0dd1536)) (q (w 0x21342bf87651ad6 0x1743158353088e 0x163432084f50f0a 0x1763df87930556) (w 0x21320efc69d0251 0x22b2197c26d02c6 0xd02199c73f0dfe 0x2a941fc80ff0452))) (q (q (w 0x7341c38dc900ee 0x1da40f786ff0ba6 0x16043ba43358f7e 0x355420283870ec6) (w 0x106c25f8bd30636 0xd5e56189071486 0xc6a1b0c487105d 0x14945de431b9192)) (q (w 0x84417c43698be2 0x22d42c8866286f3 0x171a1c7c2ab0c82 0x8b4411439f898a) (w 0x8de11b8822845b 0x208a0f4c1e91045 0x239441141db83b6 0x2360468822874b)))))) (q (q (q (q (q (w 0x8f214ac2951045 0x99c11f423d84ce 0x8d611a8822847f 0x208a0f3c1e71045) (w 0x224411408b8116 0x9d613a88228113 0x208a04bc267012d 0x77441140838106)) (q (w 0xa4e149882283bb 0x299a1ddc9a71045 0x99c45243c984ce 0xf661338b448797) (w 0x208a1f2c9571045 0x252441143f99756 0x102e5fc8822880b 0x208a207ccbb1045))) (q (q (w 0x2fac411441393b2 0x10e666188228843 0x208a21dcc6d1045 0x23a4411444197b2) (w 0x1156478882288a3 0x208a22dcd531045 0x99c333445d9ac6 0x118e4b7882288bf)) (q (w 0x208a239ca851045 0x357441144779286 0x121630d882288fb 0x291a234c4691045) (w 0x99c3c5448d84ce 0x125655088228927 0x208a24bc7cf1045 0x99c50d449999ba)))) (q (q (q (w 0x12a65328822893f 0x20a2261c7e51045 0x2a5441144cf84ce 0x134e4c2882289a3) (w 0x208a26bc2671009 0x250441144d997b6 0x39e073882289b7 0x208a0f8c1f11045)) (q (w 0x35b441144e19346 0x13be63d882289db 0x208a279ca231045 0x330441144f5946e) (w 0x140665b882289ff 0x208a281cbe31045 0x1724411450d9962 0x41608288228a27))) (q (q (w 0x208a28ac7971045 0x122c41144898912 0x146e48188228917 0x208a172c2e51045) (w 0x24f4411451d945a 0x14b663c88228a53 0x208a173c2e71045 0x9441142918522)) (q (w 0xe601c8822804b 0x208a29acb491045 0x69441140bd817a 0x14de4e98822834b) (w 0x208a2a1c5d11045 0x99c3a4429d853a 0x159e48f88228ac7 0x208a2b5c2671741))))) (q (q (q (q (w 0x246c41145738b62 0x8e611c88228aeb 0x208a1dec2670779 0x22fc411415582aa) (w 0x16465e088228b07 0x208a133c26717c1 0xfc441140198032 0xc4e189882287e3)) (q (w 0x208a0bec17d1045 0x4c4411405380a6 0x164e014884c8263 0x7b63618c6503d9) (w 0x27604f809d04dd 0x164c0c48d9d188d 0x1c1a04fcac30e5a 0xcea0a4c14f0292))) (q (q (w 0xc345f4821706a6 0x1c1437f86a50f26 0x53e15581ef0f7e 0xd4c1b882a1135d) (w 0xdfc13e437191da 0x1686008880e84fb 0x1ff42d8c97d1369 0x2144429856d071e)) (q (w 0x7bc37f83a70f3e 0xbb441d87bf0f26 0x68468945b78b42 0x17264ac852c8b8f) (w 0x213464084bf0635 0x16842db85c90637 0x16cc6b445b790a2 0xe2c007859906d6)))) (q (q (q (w 0xbec06082a30d36 0x1da40f786ff05ee 0x3e03b81cd0f7e 0xcec03e82a90d35) (w 0x35ac10b835306d6 0x4a42db8077001e 0xe9c0f787510d4a 0x3e41d885310a2)) (q (w 0x68c21284f50fa1 0x164c17688df013e 0x1a41b5407d90a6 0x67204fc33902fe) (w 0x1b3453b86c50856 0xd5433b8679113e 0x3fc04f833d06a6 0xbdc2d986490c96))) (q (q (w 0x62455787f305f6 0x1eb43a881cd097e 0x7bc37f88ad074e 0x19e4424409f8b26) (w 0x2745488b4f0a46 0xd5436686c5033a 0x1d442c984bf06a6 0x7bc49383a70f3e)) (q (w 0x262410b833a82ff 0x237c03b80ff05e2 0x27c187830d02fe 0x1bfc35288ad154a) (w 0x214c03e81cd03de 0x12fc2d080111076 0x216c428800f0b26 0x1de0e18af0801f)))))))) (q (q (q (q (q (q (w 0x321c45a80b305ed 0x7bc37f83a70f3e 0x16ac0e685970af6 0x35203ec7bf0ed2) (w 0x213c139851f0566 0x2b0c3a583a70f5a 0x14f4426409f8ffa 0x27c50587e7098a)) (q (w 0xe3c25b8d71139a 0x1bfc1d3879f142a 0x20ec3df879303de 0x2cc38581808167) (w 0xbb42d0800f10a6 0x216c007868b10ae 0x20ec19a8852801f 0x1a7c2d48c008167))) (q (q (w 0x12c41bf84470b32 0x3563df87690966 0x121c29081d70705 0x377409e8a3b00ea) (w 0x214c4288857101e 0x22f41d387510ba6 0x20ec561872d03de 0x2134277840682ff)) (q (w 0x121c25b884f02c6 0x214442b8ddd143e 0x1cb41d3875110a6 0x5fc01c85d31586) (w 0x354426417f85da 0x22d425b81630616 0x37740e68a1f090e 0x1d44155885310ae)))) (q (q (q (w 0x1cb40f786ff074e 0x5fc428883b1586 0x194a06ac00f0ba6 0x85e2c9884f1c02) (w 0xd0456284470a09 0x203c44480fd077e 0x2b0c396885110ae 0x164c10b83870547)) (q (w 0x3542c488531076 0x1cb46ce8d768553 0x214c42888571586 0x164c0c482a90567) (w 0x356007868901aa 0x2132154c5ad1229 0xc8440a42f184da 0x215c05982f085f7))) (q (q (w 0xe9c3a8885101aa 0x121c42740b382fe 0x2144059817f9bba 0x1df2059c00f0d12) (w 0x166c09581c900c2 0x15ec0b5855b097a 0x35dc5a7854d01fa 0x215c6ee880f0546)) (q (w 0xe9c3d6875110a2 0x1da4561873d0e5a 0xe1c52b81030f7e 0x214c32b84f10b26) (w 0x3f403d86728257 0x214442b880f1aee 0x213c561872d0b26 0x214c41d812b0393))))) (q (q (q (q (w 0xacc00780b301aa 0x1a2405985930312 0x2f0c14640b3801e 0x1cc40740d5909e) (w 0x7d4030407390a2 0xdb4040855b097a 0x203c07e87190216 0x295c081859310a2)) (q (w 0x7bc37f83a70f5a 0x163c08e40818556 0x3c34380b28257 0x50400186b2801f) (w 0x1c1c43f80f701fe 0xe0f786a50efa 0x2ce0078067101d 0x234268866d1b89))) (q (q (w 0x8e40058af503d2 0x25f43f340f78266 0x1334146c7fd0283 0x37744278a1f1502) (w 0xa8e42d885110ae 0x3c41d80b301ee 0x21440b7885681ef 0xace426816f90b6)) (q (w 0x9405940f781ee 0x282c3f342f1801e 0x216c155884d0f86 0x3c607887f4866b) (w 0x3dc05983351075 0x52464140f785e2 0x37743e18a910fce 0xaac2c9885b10a2)))) (q (q (q (w 0x52607b80b31076 0x2cc07b80290669 0x68a07bc83b0292 0x1e9c37f8d2f12fa) (w 0x213432084bf0cca 0xbb42d882ed004a 0xbac426414990b6 0x21440a487fd004a)) (q (w 0x2cc41d800f10b6 0x25f40d186ea8293 0x65a175c59305da 0xbac178c19909ea) (w 0x2cc0a4883b0556 0x2cc34580f68167 0x39346ef802e8167 0x15b43fe40f790ae))) (q (q (w 0x21440b7884d01ee 0x19c059880f10b6 0x283207bc83b001e 0x1743c2884f088e) (w 0x216c07b82ab0ba6 0x3c41d87bf0f26 0x144455c884e81ef 0xaac0b286a30f0a)) (q (w 0x20ec3df879310b6 0x19040a740f781ee 0x174c4288149897e 0x10f441e416f8b26) (w 0x5bc320805d109e 0x20ec42d89750f5a 0x3c059858d0ba6 0x390c0a7405d81ee)))))) (q (q (q (q (w 0x16342e986410f0a 0x1e4c41d82ab001e 0x52442640f78f7e 0x2cc2c685d301ee) (w 0x2144007885b1076 0x2cc345805c8167 0x3fc0e582fc80bb 0x61c13a82de8167)) (q (w 0x2c00d86c7137e 0x81207bc5850916 0x944346800b0d8e 0x3de2c2848501ee) (w 0x293407fc095030d 0x6c4268851097e 0x6f41648ba28293 0x1f142df847107b2))) (q (q (w 0x3dc2c2824d058a 0x203a0a7c067101e 0x3c02e80670292 0x30ec0c3414990b6) (w 0x11c41e08b050016 0x814126814f0f8a 0x19c407801b0292 0x174176800f0b0a)) (q (w 0xb8c4c080a080bb 0x1d5c02e4149824e 0x1760078067101e 0x792033cddd0421) (w 0x1cc41d414f89aa 0xdfc5a6884682df 0x1f74286840d0016 0xcec4e68575053e)))) (q (q (w 0x8540b7883b0556 0x3c343892b0932 0x1cb40f786a5109a 0xc920b7c05d1586) (w 0x1d5c52b8b5716a6 0x179c1df816f0312 0x331c24c81c1029e 0x174343860b08be)) (w 0xb7cb31001e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,1825632284031550256575039469240348),(7,129208052826167),(8,16644522015),(12,129204898291758),(13,129208120172658),(14,792727002435403815),(18,8523364123388563275808),(19,9150621011630071488543),(20,1761313),(21,131952066838671),(22,1288059732145463303),(23,1080987070300561422),(27,121503618965592),(28,8671005642624014049326),(34,136901480063123),(36,113652235457531251960594505),(37,396184641297983586949361090574),(38,454634856566628982002297133503377056088078),(40,7140022247410004531079960672788512),(41,487322569157760360045657953644001276780590),(42,4464630036425815547935),(43,43985163116575),(46,136355213951031),(48,7707612782805456480798398090641432),(50,517964540790104090),(51,12987588745134245937177),(53,100617461899378),(54,4169428061659701960721),(55,36574249298940924623806496),(56,4169428079252425007121),(57,8264852961595719344160),(58,100955857984391784306040843),(59,93468018196519),(60,8782565639842110285384908540207126),(62,36574175471406391864254511),(64,554644894597461671141515386913),(65,79724190720046),(66,10671497351),(67,79724190687278),(68,87420906364974),(69,87420772114478),(70,87420772081710),(72,118210050842783),(73,100953571061030451168731250),(74,129207314276466),(75,711647365468045359),(77,174853943860758061789738149713363946135413319794338230536721743889),(78,11142198237931459846161),(79,1058465769668968507),(80,101716906573991),(81,12550856818),(82,7969822186296535294095),(84,1035928528602734689),(85,544988887400505376),(86,517973337956999210),(87,1117012564825235516),(88,1396214294466838550),(89,11437373169107428827143),(91,1842004685335289878),(94,118210050646062),(98,262474420308425731350280232983),(104,1117024664688238707),(106,8043748792318340366367),(107,409845160357314579),(108,479173073694554327207190252340259489832987),(110,871584749913169902088208703520),(111,517972787932028935),(112,58830448975883),(113,114860719424477891580616733),(114,34458186293667914557161503),(115,842272097036230702),(116,7018540703383674711204479551922202),(119,1053968771273375758),(120,9150269673679834505239),(123,9150643533476633919534),(127,129207314407538),(130,8670811963649103380526),(131,1630361895557357613),(133,93695994163116321102151711),(134,1589889430146646030),(135,56630687907854),(136,129208119910446),(137,123324010913296564483792989),(138,8486484121854327742506),(139,1360118426701742121),(140,1117019163707097185),(141,702620371849273391),(142,79171347513376),(144,123624987881505272054931479),(145,108207716346633456483983430),(148,1837662170134618144),(149,85771571437600),(152,70729023460508924260737070),(153,127008291610771),(154,2332729662324020583085567151235103),(156,1044962121572868231),(158,193520556679200),(159,9150638968851158327395),(160,10671595544),(163,86871888511009),(164,74961370629293803499102344),(165,34348054017426506419979866338128772192913794408502),(167,1121523315506864332),(168,8633895941007986835498),(170,833264898251276334),(171,121508719665298),(174,132503030833198),(175,56831271429373137993688161804890660882),(177,58492806419150407278871016666615701536),(178,1116994972639191132),(180,9187537021628080119922),(182,1010193832474650401088337084447),(183,581900131038064691357357596727),(184,136901614207129),(185,15100796956),(186,15503646766),(187,53332421115921),(188,1288047087694594062),(189,1288047087694561294),(190,136901479964718),(191,131956025860128),(193,87421711753358),(197,86871888822305),(198,102815948431406),(199,4169401057653117149198),(200,86871620321313),(201,121510666362994),(203,123155772538913),(204,123155772473377),(205,995374690136760351),(209,100065759387671),(210,8523238029752802369582),(219,8671010108833265868823),(220,222104838832168),(227,1080990919330308294),(228,72543814300094359459520545),(233,727942899128487870845396770822),(235,15089702394911145582602),(236,556721892507939505766176609300892445040650),(237,92919940833326),(238,127004935774254),(239,106389936675030959196012576),(243,127005875298350),(244,127004801294382),(246,10662731543242737508390),(247,432),(248,8486322025807008301102),(249,986350994248163351),(256,102816753746087),(258,1058472921126355058),(259,8892172917275247042606),(261,102815948193838),(262,1121523314097201198),(263,7626485627525516440347943625228360),(264,12986944724889504055321),(267,8043492048104367513633),(269,34458333872123552561618970),(270,3579060195904975003670),(273,1630361895557357579),(276,886458763679773548573985464342),(277,11476918411),(278,129204227498030),(282,102815813951534),(283,129205167022126),(284,8855495621700211531822),(286,837764100167647279),(287,1053936882281431087),(288,517963990832963606),(291,103367622153040725920899103),(292,7342497225312351914061631659786246),(293,120410952581213),(294,1058472920723660914),(295,1058466323317743731),(296,9150666051479267237934),(297,1693419988063158360),(298,74962071826276326110314610),(299,1058470170803470504),(301,972895731307823218),(302,792727004046802990),(303,8117405160929678827668),(305,16644964576),(306,8892389092256384262289),(307,71032952232041246001872943),(308,3288653839),(309,708172733762614003680923615263),(310,106393552768328251789287456),(311,1360113478899384334),(312,1360112928808026126),(313,119857236893723),(314,94019452526638),(315,129205166784558),(316,981870488794849340),(317,96768432914478),(318,8522940745992001486887),(319,1085460978416574510),(323,8302003215944525275159),(324,1040451924875903129),(326,10670538776),(327,14020070494798304485403),(328,8892366574258851520558),(329,97318121644078),(330,132503030800430),(331,132503030603822),(332,972895723186774042),(333,3911169165219880075336),(334,842265499832041518),(337,74962256262188563385770016),(339,2292152473086532611699218925740046),(340,279806186981668449480836743208),(343,131956429504544),(344,17531416866987303042629638),(345,1117024664017354784),(346,126449743486998),(348,7464753769372479635635926917586958),(349,28319214875304370380707879509957363311291555831830),(351,102816485367922),(353,102816619585650),(355,102816350888050),(357,819754100241612915),(358,837768498751094899),(359,8265132240304597991457),(361,916177787546131378791088799762),(362,69521278376587316397604890),(363,36574175471404191230189575),(364,120960977657970),(365,8080187344882027986975),(366,12986944724886282772497),(367,71032915316054891789631602),(368,8855495628299160141870),(370,1085496714423746606),(371,571994192503022838055887429655),(375,8855418993431571333149),(376,1008893738174758945),(379,1396146674501828646),(380,14697775190),(381,8855446081554486657054),(382,1396146124410372118),(383,544988887333396560),(384,48384350765078),(386,5030631863352923613366808732647539),(393,53194765430097064021450774),(394,69521499165550797536878614),(395,19109822793423367188100046196108943382),(396,69521278372114504304230430),(397,8486466110754755715104),(400,72543814300094359056678942),(404,1116996623853338792),(405,136351858475160),(406,14698496083),(407,479173072335635364478863648536815962103840),(409,103669853607938883508887577),(415,8634112154473709068347),(416,47834259308566),(418,119302850756630),(419,8302021240248908120221),(427,299615947840961173878628237344),(428,1080992568060625052),(431,109420847483400613782143067),(432,8043600124601229033504),(434,343),(435,1117024664687632444),(436,14020034461607534223389),(437,463901001343385614),(438,11437373169657520209951),(439,14315155339691296514137),(440,63145794622822810432672123905678729263),(441,129664783923621704459567118),(442,66192894918446201316835342),(444,106393552313455341360906265),(450,15533140412437671641110),(457,3925396716716939097659451161463684616784445471),(462,1657386792527667271),(463,544998782669348889),(466,1044962120431624238),(467,413),(470,108207494967663784778072111),(471,1288079523354763275),(472,32156849903345165088018794460827794747627621580831),(475,4243233054552609906714),(476,4543715363933145492492729164365958),(477,103915459821614),(478,131951059394574),(482,12323136689149311533103),(484,1053958323831988271),(485,1035943925054070831),(486,517972787127312415),(487,1053962167290355743),(489,70730204047590304023756831),(493,116005658132571),(498,1085494517078237230),(499,131947905646680),(500,53332220182560),(501,1630361895557537869),(504,1121523313090437166),(505,127008023060646),(506,8117490741968861659293),(508,68613440138141325228826670),(509,391843407305375775),(510,225331384349017657608155389958),(511,70730425570671311420907534),(512,131951059410991),(514,842273195205484590),(517,1040428282355720238),(518,183623811153990),(519,765704855117422638),(520,7139707791294703826635941063417879),(521,101716235460654),(525,544988887064903712),(527,224307956056145),(528,8670987648018592907310),(535,13577312604388663763017),(538,1040451924943102090),(539,1008926175780929567),(540,1085496717980573742),(541,100617260425262),(543,12618090917005437362198),(544,1085460978416599086),(545,131956429430928),(546,1058472370967634059),(548,544998783407841367),(552,123705729622062),(554,1062978716487999534),(555,63779258458189),(557,792726452680319022),(558,1085494518957285422),(560,118211795902578),(561,842269897073451054),(562,120410819158130),(564,72845861012834956428271662),(565,120410953375858),(567,118211661160562),(568,120410684416114),(569,8080642274971020574766),(570,963886882651021427),(571,10671448110),(572,1558295504352436235),(574,1058470171943985198),(578,129207784005678),(579,53332421509152),(580,1058448728313266222),(581,1085494518957006894),(582,1035925232282550319),(585,126455045496879),(586,846779543276372014),(587,846779545558073390),(588,1121523315976249390),(591,1053945129088401455),(594,104584702257691367991140371),(595,1540279456911474710),(596,1040455773166034990),(597,1540278906820018198),(599,1053968764427460658),(609,1040428280677720110),(612,132506587684998),(615,8633846428353745231919),(616,1044962121572474926),(617,8597218666330316947502),(618,136903762043084),(619,1035946124077326383),(620,129205234262062),(621,1058470169796780078),(623,13355966599),(624,1085494515199189038),(626,123709622419609),(627,9187437916593795080345),(630,102816283713582),(631,10671415342),(633,72844680538322124657705006),(636,58829979648070),(637,53332421525578),(638,27808651527870649867649038),(639,132503232192558),(640,792726452881645614),(641,1040455770146414638),(646,1040455770548789294),(649,837770145065492526),(650,1080993118353317934),(653,10671497262),(654,824250549150687278),(659,13208949747138566045766),(660,842267148361449518),(662,10671505454),(666,1040424983082360878),(667,71032730817071915744944174),(669,12618117929806504124441),(670,120411020517490),(671,1080943082385825830),(673,1085494515131858990),(674,106394622413788640529014816),(675,13355960682153648021546),(676,29319808793396580555415574),(677,13355960685452451438683),(679,1504255606821888014),(680,12322888965331752198158),(681,123623216985036756824997898),(682,13577884581332817412143),(684,129205167038621),(686,299610809315891467297868750874),(688,1585320401323098192),(689,986406528176250927),(690,1585320401323032608),(691,8671005642625155178542),(692,1288046537603203079),(693,87421711704111),(695,136899802136609),(697,581897711821141205268292329518),(698,87421711687726),(699,62129386946608),(705,108207531464811524682989614),(706,129208120270962),(708,15436898419),(709,15705333875),(711,10469777501),(712,1085458779393286190),(713,704545),(718,508963388580306958),(720,16644522142),(730,100948663637102303664816142),(733,36271648864101102147436584),(734,1010267275345448851108805279782),(739,5940567750395011276889),(743,103366643671179),(766,69823362131476081516896302),(770,1585320401255899168),(772,130307833036989),(785,75264155662188648540119154),(786,34156139364758386114945066),(792,134705409581170),(794,124808731189362),(796,134155586650226),(807,1121520566459342962),(808,8855495628299160346738),(809,4243161012352003268634),(813,1062978720179241074),(814,842271545871089778),(815,103366643572850),(821,100953940049995807582715918),(824,103915929870504),(829,1085495068377850032),(831,120410953302130),(834,1080993118353318027),(839,213856219643910),(844,222652312666118),(845,224851335921670),(847,63779392602162),(848,3481969),(850,3547451),(851,111829881547431942942285874),(852,124259512524914),(853,62129588371516),(854,3350807),(858,3350811),(859,3383583),(860,8855495625552462184620),(861,1292563332980850710),(863,3514655),(864,7018560508610361091499881717309471),(867,1117016967099867250),(869,3318049),(872,216059672625224),(873,3187043),(874,1747449987975569480),(878,3350823),(879,3186987),(882,17594266599438),(887,53332488683552),(888,1918682085339255078928),(890,9150580471538589524082),(891,1117016966630621298),(892,62129588363306),(893,3449143),(894,16624574865262902214049809),(895,3547447),(898,66528171720760),(900,720663361352769670),(902,10551929453568162258970),(903,15033663521),(905,3285347),(907,1117016966831947890),(908,396364600662482975),(909,224306009833544),(911,826975986097646090927729082438),(917,3481935),(918,3514703),(920,3187027),(922,59380809293866),(926,3514711),(928,132505379938449),(929,1630365194696540234),(930,27506272503542194532073478),(933,3514715),(935,1824024375511933004),(937,103916332548273),(938,981902929555505267),(939,1302561),(940,424),(942,3357699279667662995487),(943,481941791085092944),(947,25840670990362),(948,3449191),(949,3481959),(954,58830449360938),(956,3481963),(958,30790016974870),(960,63473070155292609173970966),(962,1666398390298755122),(964,123159933321309),(967,1974368),(968,4169446078257771700255),(969,3449203),(970,62129588412464),(973,36272091640008665385730100),(974,950359589014364275),(977,12550873269),(978,1013431426891849943),(983,66528171753532),(986,13355951674953587712047),(987,58830046847058),(988,62128917282904),(989,183632065593358),(990,102816619479154),(991,420),(992,1558304301117038618),(993,544983387359035417),(996,702640713217277984),(997,72544183261997434166640670),(998,819734300642762767),(1006,131956428898385),(1009,74961444416261848979669079),(1012,963870386419859479),(1016,544988887400054809),(1017,66528238829624),(1019,6936868843000473018281953585455155),(1021,1080993118353334442),(1023,1837521980254511180),(1025,1017933926738837618),(1027,8855419025868774957083),(1038,116010826260627),(1040,61057653792539602598674478),(1042,8486484176832459489395),(1043,981863890114289680),(1046,26391433527334),(1057,7626800098753644282063944331755574),(1068,9187383873397796798609),(1078,11437526309087280939033),(1081,67706339863979995392180257),(1085,72846340961464289342849070),(1087,1414163272303001611),(1092,1504264404458881094),(1094,11142342353119804121105),(1095,1058473471284658290),(1096,53331682918429),(1100,1657386792527921249),(1102,13872496542763753201752),(1104,34155733486820580227538966),(1105,1080983763846643793),(1108,3357699280767576850446),(1109,53332488618016),(1112,120410080436338),(1113,1121496922798055538),(1115,62129386676241),(1116,71334740879533037279838348),(1117,101167351881842),(1118,3547423),(1121,15090940898555117887506),(1122,846779546565165170),(1124,53332421574688),(1125,14496219207),(1127,1117016964952678514),(1128,74962034734607802572284018),(1129,247715023680618510),(1132,115456841883737),(1134,17594266632214),(1136,1040440377856114857),(1139,120960977100914),(1145,83566574952471),(1146,1053968764359983142),(1150,1117016964952383602),(1151,7895918098815776399390),(1152,12323506031602990973015),(1154,436897547735752736),(1155,3514721),(1156,31133049948863736691679246),(1161,837770147146121331),(1163,3481903),(1164,3449175),(1168,517970588104065111),(1170,463901001410535438),(1171,3547439),(1176,9150593984536427307062),(1178,3416445),(1179,4427475311459307946008),(1180,213310893555784),(1183,120411020517523),(1186,416),(1187,1121520564580032626),(1191,100061396852759),(1192,102815746908274),(1194,12987052816778588848157),(1199,130307833176253),(1200,409868250168680467),(1202,8633787858466026315806),(1203,8634112177563386011744),(1206,8265123215508995563547),(1208,118761685950611),(1209,118211795427475),(1210,3383355),(1211,102816686727315),(1212,129206173802669),(1214,10671595673),(1215,119857237205085),(1217,995399433578709153),(1220,1918659564040838266886),(1221,32340684347767820887670790),(1222,1666398390298886194),(1224,1116979576859156510),(1225,3416435),(1227,129666444441370252142108704),(1229,1008926726746095772),(1230,13208332681418425950255),(1231,1711431637323751453),(1232,129207784038539),(1236,71946777681972486200700469567958466566),(1238,3416427),(1240,1053962719194071154),(1241,1117016964482875506),(1242,136351656902713),(1243,8634112154473641828406),(1244,126458267320463),(1250,1053962721878499375),(1251,8671014676764995158130),(1254,12483526717),(1255,65894464024291018871464051),(1256,62129588469840),(1259,62128916791325),(1262,12987016787981905887309),(1263,12618117929805699014681),(1265,1504242962169978911),(1266,517972787932479526),(1268,1843320),(1269,102816619602073),(1270,128658296430691),(1272,63779392733266),(1273,62129588011025),(1275,136355885252797),(1276,87971601719435),(1277,842274297670320242),(1278,102816619511922),(1279,123705729622155),(1280,119311374540934),(1281,129207382008013),(1283,50032745693198),(1285,15100797081),(1286,123709756686493),(1287,124807925784691),(1289,62129588273200),(1290,544997684231733304),(1292,63779258589276),(1294,53332219789341),(1295,62128917250080),(1296,127007620407462),(1301,3473467),(1304,1558298803491651610),(1306,1053967122072944819),(1308,14698602610),(1309,1585329197751697440),(1310,1017933924859535474),(1311,1121520564311597170),(1313,1585333595798052896),(1314,508965588342104106),(1317,1360173952038944806),(1318,119853277708320),(1319,1288047087694561297),(1320,100616656593031),(1321,36574249231379233027620896),(1323,123155906756641),(1324,129204025581643),(1325,8338910223695174844530),(1326,2176963526168177623071),(1327,111230030895630445861150750),(1328,8264825971336050040848),(1329,8080110801832988901398),(1332,13208413754460270772294),(1334,15089846496904746188806),(1336,986405975736017011),(1337,1017933924591100018),(1338,1044962122311319752),(1341,981902925864427635),(1345,7932514332894577639438),(1347,127006882013353),(1348,3357699280217485934598),(1352,544988887400505424),(1353,1504321037227253840),(1355,58830449500202),(1358,12685074613),(1361,3210111812980367835146),(1362,11437373171306787553299),(1363,1974392),(1364,1117015858729320480),(1365,1121523313090437255),(1369,120960977641586),(1371,106394622693016218626695200),(1372,14765744211),(1373,103366643867762),(1374,25840670990358),(1376,53332488224785),(1377,428),(1379,8634062632472007491699),(1380,12618009843415447429145),(1381,9187518983037898793074),(1382,36271648796553706417479720),(1383,842273197286113395),(1384,87421443252359),(1386,1062978718434410635),(1390,842273745229897842),(1391,118211594018951),(1392,86864572973078),(1393,34457559077345613054541842),(1394,931039717331005828323848421448),(1395,1080992564033462302),(1396,986405979695497331),(1397,1711431637659377756),(1398,121510464929906),(1399,1666456668710273139),(1400,93469629595694),(1401,1121523315976626377),(1402,127008090284167),(1403,1017931725836279922),(1406,517976086736068650),(1408,11585609222867453886511),(1409,8671010163816297185394),(1410,129207382007947),(1412,1085496717980950733),(1413,10551929453568162258958),(1417,1630361895557636173),(1418,1657456613932228655),(1419,12618036865013211652127),(1420,1288055334031802390),(1421,14020070494803673833564),(1422,8892371075658583056529),(1424,127008761258150),(1426,31133049957870934872547345),(1427,13356478657134496407594),(1428,58829979230234),(1429,129205234262155),(1431,129207717552333),(1435,1657386792259428429),(1438,120960977576075),(1440,8855491120853322301482),(1441,121510733349021),(1443,1053962723757473906),(1447,1585320400987529296),(1448,1044962122311344342),(1449,136903761952921),(1451,123155906789409),(1452,136904231223377),(1453,7969817691493806317713),(1454,120960977658003),(1455,15089648338520537948170),(1457,116004315774998),(1458,130306826453197),(1459,1013430876934242385),(1460,1657386792460812385),(1465,120410080870557),(1467,13208413748962376736809),(1468,1504264404458881038),(1469,8634085153222815875210),(1471,940870701837821535947617566792),(1472,132501755527201),(1473,36573843362474465589395478),(1476,837769593967050778),(1481,1121499123834781831),(1483,53331481591822),(1484,614089292400828640247793467506),(1485,13577920662914648899632),(1490,1504258905356886023),(1491,842273747646120104),(1492,1585329197751664672),(1494,28110587807869520008265734),(1495,12618009843414642122777),(1497,129205167079563),(1498,648596970684858415),(1501,1058470171474722986),(1505,119859249930267),(1506,103916399558813),(1509,1824007878944710662),(1511,12550840490),(1512,1666398390298886226),(1513,12987052816778924843040),(1515,2454411749915340110692377300295703),(1518,1040455773166428295),(1523,1396207697397170198),(1527,129205167079470),(1531,118761685377159),(1533,13023865240132715405329),(1535,100616522227758),(1537,120411087585480),(1540,103915862720668),(1541,103915862761628),(1542,1085496717980688557),(1544,1116992770998689846),(1545,1711431637256331309),(1546,126458535796883),(1551,131957301944492),(1556,100617461899411),(1561,1080993118353580234),(1562,1080993118353318058),(1564,14429134919),(1565,127008760782983),(1566,127008291610834),(1568,1414162722278776874),(1570,86871082655759),(1573,1080992568462647392),(1576,12617969311018801094687),(1577,123155906691105),(1581,10603585551),(1582,164378196393990),(1583,17531121683048928624328710),(1585,124258908258418),(1589,127008760971335),(1591,1504261105521393678),(1593,134154512908402),(1595,96768433111086),(1598,4169446099150975762464),(1600,15436791879),(1603,13872496542763753201720),(1606,128657559011466),(1614,235850613473294),(1625,1053962723757547658),(1630,123709286916241),(1636,13577348635934797389872),(1641,86871284777103),(1643,13355929156955920621615),(1651,1058466322579603590),(1652,123155504037921),(1655,136904835522726),(1659,842273747042107549),(1661,1117015867252736089),(1662,1080963972637270070),(1670,6899911046515666509959),(1671,114856808354507317928738876),(1673,83571004678233),(1674,2039904),(1675,1630365194696540202),(1678,1121525514999529642),(1683,14697603155),(1688,12765561280206010277919),(1691,1008926170479853643),(1693,12322888959833321889823),(1694,11437373169657520111647),(1697,103371643899066700337438802),(1698,102816485187731),(1700,13355951674954057474095),(1701,103371643899063401802555474),(1706,222657614946376),(1709,224306882388040),(1717,1842038771873669164),(1720,15100797085),(1722,1666447868389384290),(1723,12322934004627232448526),(1738,11437526291494759424041),(1740,1657386792460812336),(1744,1823983689688825871),(1749,91277847448039477437923375),(1757,102816418250908),(1759,27202970889757340920266758),(1761,282277532887434866873424109578),(1762,96768164479022),(1763,1711431636585504828),(1764,13208332681419566800943),(1766,1058458625931436205),(1769,819741997224288271),(1770,87421711687819),(1771,1040455772226789511),(1774,16106922065),(1775,9664061455),(1776,127005942538409),(1780,297137952068374072137322389544),(1787,846779546564903046),(1791,1053962166686457949),(1795,98967926169768),(1799,1080990361923018823),(1802,1058470170803527819),(1808,14905478146905801613352),(1813,13577348635934730281008),(1822,842273747645841542),(1823,13355929156954108542991),(1830,10671595665),(1834,10671562897),(1838,16644964449),(1847,6936682920978861400204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4c155832d0c5d 0x179441d81e58f7e 0x53c02e429f8af6 0x17940f2414f801e) (w 0x1dc17e41e58af6 0x22245bc84a300d2 0x17ac1df885110ae 0x20ec155862f03ca)) (q (w 0x2b0c39681ef0dfe 0x1de2bd87bf0f26 0x214442b8c5b16f1 0x20ec0f285eb077e) (w 0x2ea20f2cac30e5a 0x214442b8889093a 0x2b0c39683a70ea2 0x1efc3c982ab0c5e))) (q (q (w 0x17ac1df883b0eae 0x1dc0f2824f047a 0x53c426816f0af6 0x1de02e86870c16) (w 0xf440b7829f0bd5 0xaac41d414f80ee 0x111c3df87930c5e 0x5bc2bd814f16ca)) (q (w 0x2b240a0407780ee 0x213c329844f04e6 0x164c561873d10a2 0xabc0a7c83b042e) (w 0x1de02e868700ee 0x7bc45e807503ad 0xa6a0b7cac30e5a 0x111c426862f097a)))) (q (q (q (w 0x148c5828509086a 0x12dc24087930a22 0x377450f87bf1156 0x16342e9885110ae) (w 0xabc007883b0556 0x356a0f2c05d0d0e 0x7d40ea80610dba 0x42c1b683890702)) (q (w 0x295c40780810206 0xaac42885930eae 0x7bc37f83a70f5a 0x234c19b813483ab) (w 0x3f452e810b06da 0x1bfc155880f18b6 0x7f42bb413583de 0x1c7a030c06103f2))) (q (q (w 0x12840e285bb166e 0xc3be82f706a2 0x1ee425e84c100c2 0x7bc37f87ad0f06) (w 0x1d445a78ac30e5a 0x123c23a4003874e 0xc288850904be 0x6fc32b85d3028a)) (q (w 0xa40c480770486 0x59c155885109e2 0x7942c9883b026a 0xe007858d00ba) (w 0x4bc34d85f70ffd 0x2e2443f868107ce 0xc4e6858f0ffa 0x1a945a781d50166))))) (q (q (q (q (w 0x7bc3a887ad0dfe 0x215c6ee82ab074e 0x1634176883b10a2 0x7942c9805d0cae) (w 0xe02e8687001e 0x1a24001814f03c9 0x874426400380ba 0x37742a4884f1472)) (q (w 0x203c0db883b10a2 0x1f9a030c00f0006 0x11c463140778306 0x25403b87fc8167) (w 0x377415789d70422 0x21441d3875110ae 0xc030801b109a 0x18602e8689001e))) (q (q (w 0x161412682bb1865 0x6dc52b8c530312 0xa40f786ff101e 0x1de030800f0006) (w 0x28c43dc84bd1511 0x2f0c28b8d310ad2 0x22f43a58077109e 0x214442b81ef1586)) (q (w 0x6dc030883b0b26 0x604001800f101e 0x17434480610312 0x24fa001c05d0d0e) (w 0x44c51d400f89c6 0x203c42a85f102de 0x1d44429885110ae 0x20ec02ec3a70f06)))) (q (q (q (w 0x7d449b40618006 0x7bc37f810b06da 0x191c40782ab0b26 0x25144d68641020e) (w 0x1efc3c9857d0c56 0x20ec52b81030556 0xc030885510a6 0x22ac693862e80c3)) (q (w 0x1e4c4288ddd13da 0x20ec15580778f7e 0x1843ab82af0006 0x107c2d689d080c3) (w 0x19141e181d70e36 0x27b419f87430446 0x214c42b880f10aa 0xc4a289ad05da))) (q (q (w 0xa2c15441139076 0x109c4f983c313a2 0x41c3a186470c8a 0x21544f6833f0fa2) (w 0x25144d6885310ae 0xbb4089806108a2 0x2152030c83b0006 0x214c42b884f0a96)) (q (w 0x7dc0e889888227 0x191c4f2859508a6 0x320408382230c5e 0x214c42a89ed067e) (w 0x25144d6876905da 0x20ec3df87930556 0xc03080290b26 0x36ac3078cd680c3)))))) (q (q (q (q (q (w 0x215c42a89ed075a 0x249c41d82ed10a6 0x26b43df876903de 0x1860308003128a) (w 0x356a083c757101d 0x28ec03a81d70752 0x1d4442888991752 0x7bc45e83a70f06)) (q (w 0x1a2442b8ac30e5a 0x215440785f10022 0x4be001883b10ae 0x37744be82110fcd) (w 0x214442683690ffa 0x18442b802510aa 0xc1d387ad0ea2 0x273209ac83b025e))) (q (q (w 0x216c1b387c30282 0x9442686890006 0x20ec155812f00c2 0x31ac040412f826a) (w 0x4408586570386 0x1bfc2c9858b101e 0x20ec030800303de 0x44074081825e)) (q (w 0x1d5c040868900c2 0x1e444074001825e 0x441d885710aa 0x10cc2aa40618006) (w 0x3934040c8570fa2 0x1841d3878310a2 0xaac0f786a51602 0x4001883b10aa)))) (q (q (q (w 0x111c283884e80c3 0x2c6c3c2851109ee 0x177403089e9077e 0x215410f83b70be2) (w 0x1e4c1d387ad10ae 0x44a289ad0f7e 0x641d82ab0006 0x1865d786cb0339)) (q (w 0x286437784830c99 0x4be25b88ca8217 0xa8a09ac011020d 0xacc000883b1472) (w 0x60440741418b42 0x440838140829f 0x35651c80d4820f 0xc41d816700b9))) (q (q (w 0xabc6ee837880bb 0x174407897d0fce 0x1d443d683690ffa 0x215c41d8001074e) (w 0x176428800310aa 0x5bc29083a90e35 0x287c51d8b69027a 0x214442a88571076)) (q (w 0xc1d387830ea2 0x1f9c033884c8283 0x504407897d004a 0x1d443d683690ffa) (w 0x215442b883b074e 0x19e02e88510006 0x16bc1a883530de1 0x156c4e88a130d56))))) (q (q (q (q (w 0x320438c41418abe 0x215c41d81950282 0xa42c9885110aa 0x506429800300ce) (w 0x1f9c0d184c10569 0x164c0a0880f12fa 0xe9c3d683690ffa 0x215441d82ed00ce)) (q (w 0x50642b88510006 0x1aac1a883530b75 0x5be2c9855b097a 0x1c642b085231599) (w 0x2da45a781fb02de 0x195c41d8ddd0f2a 0x214442a8857020e 0xe9c3c187510b26))) (q (q (w 0x5042c6800300ce 0x19e0338189029e 0x3554427839b16e5 0xefc3cc810b0a2e) (w 0x17743b187130ffa 0x26b42c083691882 0x251452287ad0d4a 0x87c2f883a703de)) (q (w 0x20ec000805d0b1a 0x215442b81070cae 0x17603388510006 0x26240dc838d00c1) (w 0x2a9401f82850506 0x164c0e6836b0c4a 0x2b0c39e81ef0dfe 0x277423f879a80c3)))) (q (q (q (w 0x2ebc1ce8d551432 0x1b2c0ce84c11592 0x26403085810ec6 0x2041b48c410bba) (w 0x1eb4352873d135a 0x1e4452287510f06 0xe9c0f78ac3128a 0x19c10f805d0b26)) (q (w 0x215c42a88510be2 0x195c001883b0002 0x186505805d820e 0x28e442780e302e5) (w 0x26d450a84c5109a 0x442980610fce 0x215442b805d1076 0x1eb4008880f10b6))) (q (q (w 0x1d2c0f786a5074e 0x18600182ed1586 0x277a033ca0b101d 0x21b4262810784fa) (w 0x19e03387e7136a 0x1cf40308025109a 0x203c0f78ac30dfe 0x174176801110b6)) (q (w 0x172085c05d0d12 0x53e2d081418d12 0x1f442aa8cc90135 0x26e2f8821f0802) (w 0x6a43638ad10e11 0x26d403e837082df 0x26c3da884f02de 0x442d8d490af6))))))) (q (q (q (q (q (q (w 0x1e0c3ac814f00ba 0x26b40f789270f5a 0xe9c42a8857128a 0x42c41d82ed0006) (w 0x1a242d040018282 0x1cf437f806680fb 0x18442d8ac303de 0x42c9805d05da)) (q (w 0x174344814f02ce 0x216c32084ae8003 0xc41d82ab00bb 0x2030c0010d0e) (w 0x1cc426409b8d0e 0x184428880f01aa 0x1ce000868b1076 0x213c26680e30519))) (q (q (w 0x28e418d40d5949a 0xe9c3d6806101aa 0x2b0c3a581ef0d4a 0xc42a80731076) (w 0x1a2c0008851154e 0x18604d81350002 0x163c21285750fa1 0x1d444288aa917a6)) (q (w 0x2134033885b074e 0x184407885b004a 0x1cf40f786ff0022 0x77a012c2ed1586) (w 0xaac3208d951826 0x1bfc1d387ad0ea2 0x7bc352821f1882 0xd5c17c40619076)))) (q (q (q (w 0x1f02033c21f09e2 0x12fc3db8ae3018e 0x213c5268517098e 0x18409e8a4300ce) (w 0x2b0c3a583a70ea2 0x215442d878f1076 0x4d401280030002 0xc44083886c8007)) (q (w 0x2b0c39e81ef0dfe 0x43438002804b 0x11c437a88e68003 0x186000882a8007) (w 0x213449f85130015 0x1cb439e8393096e 0x2b0c278875107d2 0x214c21b847d12ea))) (q (q (w 0x203c4288ddd0b12 0x174c41d811110ae 0x1d44197406780c2 0x28ac1d38a1f0e56) (w 0x215c41d84f10ba6 0x184088885310a2 0x19e428817f00ce 0x287c02b818f025d)) (q (w 0x3774039cc5b101e 0x19e033885710a2 0x10bc1d881d91ab5 0x120403a85f1090e) (w 0x1cb439e89ad1626 0x1e0c4a288ab0d7e 0x25d456183e90ea2 0x215c0ba885313da))))) (q (q (q (q (w 0x4432b8ddd10aa 0x21446ee8073101e 0x19c41d806110ae 0x213409080b68023) (w 0x241c1d4826d1ab6 0x22ac21b89d10e5a 0x215c41d8ac3143e 0x19c4288ddd10aa)) (q (w 0x2132008c80f0022 0x174c24381631526 0x214c6ee88570022 0x441584b702ea) (w 0x2b0c3968a9280cf 0x1b7406f81d280e7 0x1ffc6bb88f50b2a 0x2c4c039884d1902))) (q (q (w 0x12dc033885513da 0x22ac3968769135a 0x2b0c3df8945143e 0x5d442989750ea2) (w 0x20ec42b882b1bba 0x14b2033c0110002 0x244c0f38825182a 0x19c42840738a26)) (q (w 0x377c726858e80cf 0x241c008802f1476 0x163a017c0671586 0x22ac26087e712fa) (w 0x446ee8a1f00cf 0x214442b802f109a 0xbc51c82ae805f 0x37740338904805f)))) (q (q (q (w 0xbc42680111076 0x6040d0811a8023 0x133429e87e7109e 0xbe00d8855096e) (w 0x1ca008c01110a1 0x9a42cc4067982a 0x16743c1876b0c2e 0x25d43ac85ab084e)) (q (w 0x214c42d87d11902 0x19c039c84d1076 0x4422880610b42 0x14c42d40678b42) (w 0x1d643b5806110a6 0x1144039405380ce 0x215c2d0801100a6 0x42029c0110d12))) (q (q (w 0xc005406780fa 0x29a2001c0190472 0x1dac308840d0baa 0x21543ac86a10e56) (w 0x11443e884270006 0x214c42d8c810b56 0x19c00880611472 0x44344885700a6)) (q (w 0x273404f883a8007 0xd62029c0111ae2 0x19c00180531ae2 0x6ac0c040038022) (w 0x14c45b87d080a7 0x215c429885b0b56 0x1a2403380030022 0x1840ba80038022)))))) (q (q (q (q (q (w 0x1f446ef82b880cf 0x168400880530802 0x1a84561872d0006 0x215c0338759122e) (w 0x33a2001c0110d12 0x4d4001401192fa 0x1ce041858280cf 0x1f62c98853070e)) (q (w 0x139c42c822d1775 0x2c0698c290382 0xc8c5ab818900fa 0x5f42c487590ed6) (w 0x441580670a26 0xc1a03ec00314ae 0x1f442a89e50386 0x214c1c38a570646))) (q (q (w 0xc41580670b26 0x2ffc183407d8002 0x22cc039800a8137 0x1ce52b83230136) (w 0x26c0058a3f0261 0x1cc2c38a570646 0x164c1c387590ed6 0xc000882b10a6)) (q (w 0x295c191807d1176 0x19c00080031056 0x124c246887280e7 0x1f4034804a80fb) (w 0xe1c0c481c30926 0x15a025c59310a6 0x1cc40788511bba 0xc2c98853070e)))) (q (q (q (w 0x314a039c0670d12 0x1f600180670d12 0x295c03e83f100e5 0x19c00080031056) (w 0x2a7406d815a813f 0xc8c0c48303059a 0x19c00080031056 0x2aac5ab800b00b2)) (q (w 0x1cc000882b14ae 0x166001806700fa 0x97c1fb87530169 0x7041be805f1cde) (w 0x30a404b84e710b2 0x62402c800901a6 0x3784555809f16ae 0x295c191807d00e6))) (q (q (w 0x19c00080031056 0x1fec29c82ce80b3 0x16c11983d509ce 0x22cc0e082570016) (w 0x5a42c281e1147e 0xc8c01481891606 0x295c5558b5700b2 0xc415807d00e6)) (q (w 0xc1a02cc0670002 0x20ac52b805b8646 0x17e00180670002 0x144433a863f15d5) (w 0x2dcc28585c309d6 0x1ed42ee884f077e 0x292c37489ad126a 0x87c2f8805f0386))))) (q (q (q (q (w 0xc8c41d805910aa 0x215c0398b57013e 0x44158a5700fa 0x19c344800300ce) (w 0x1642001c0030eae 0x1a2c00140598a3a 0x16602c80a880bf 0x600081751055)) (q (w 0x19e00186870b41 0x1f6c039c4250835 0x163c0b2407d9102 0x19c726809790a2) (w 0x213425b8a92813f 0x1d6455483e90e56 0x27c03387d1084a 0x4204fc05f10a2))) (q (q (w 0x460338e4d00be 0x17e02f8097013e 0x21443f382dd0fa1 0x1f1c2a887ee812f) (w 0x143c1e58ae8813f 0xc343805e816b 0x1d44726809680bf 0x17c51c884d074e)) (q (w 0x28e204bc06712fa 0x255442840b780be 0x34e3fe80c790b6 0xe9c3a880b7109a) (w 0x171c4bf4097812e 0x1094560818507d2 0x2a404287d10126 0x1cac04b885b10a2)))) (q (q (q (w 0x19c02f80610eb2 0x24e726806680c3 0x186001868b00c1 0x163c05540018002) (w 0x1f42055c85b10a2 0x24c428884f02ee 0xbc4264093812e 0x216c4288a4d0156)) (q (w 0x19c030805f1076 0x1a2c0008093012e 0x4600880018006 0x440cc8e55032d) (w 0xc345800100ce 0xcc4000c0030d0e 0x42c485148007 0x404a82768023))) (q (q (w 0x2bf443e40118022 0x275c3fe402f9106 0x10143ce8c8c80bf 0x1860008bcf069a) (w 0x2033c2b70001 0xafc0004093857a 0x25e1ad8000812b 0x2055c2310001)) (q (w 0x8dc00040b78476 0x36e32e800081ab 0x2071c34b0001 0xd3400041078692) (w 0x44600182268217 0x50a08dc0030449 0xb0c00041218006 0x4c60c68000825f)))))))) (q (q (q (q (q (q (q (w 0x209ac2350001 0xb040004141858e 0x53e1a180008287 0x20adc22f0001) (w 0x25dc000416586ba 0x5a63de800082cf 0x20b7c3c90001 0x2544000417387f2)) (q (w 0x60e61a800082ef 0x20c2c9470001 0xc62f418d880a 0x65e2108000832b) (w 0x20ccc20b0001 0x2e9c000419d8f46 0x6ae41080008353 0x20dbcd0d0001))) (q (q (w 0x27ec00041d1918a 0x756468800083a7 0x20ebc4450001 0x28f400041d99a8a) (w 0x796231800083bf 0x36fa0f3cdcd0001 0xc6e141f58006 0x7e6132800083ef)) (q (w 0x20fecbc50001 0x37dc000420b919e 0x85e24a80008423 0x210ecabb0001) (w 0x36ec000421f892e 0x89624f80008447 0x2113ce150001 0x1364000422d93fa)))) (q (q (q (w 0x8c65d98000845f 0x2119cbef0001 0x39c000423589b6 0x8de67b800081cf) (w 0x211cc9c50001 0x13b4000423b9656 0x9365658000847b 0x212bc4f30001)) (q (w 0x28c00042018402 0x97e56780008147 0x2132cc0d0001 0x2b74000426993d6) (w 0x9ce57b800084db 0xac2082c1050001 0x1454000427d8006 0xa1624480008507))) (q (q (w 0x2103c2070001 0x23f400040918122 0xa365e780008517 0x214dc5cf0001) (w 0xa44000429f8a52 0x2f605e80008523 0x20d2c1a50001 0xb8400042a38bfa)) (q (w 0xaae29b80008553 0x2158ce3d0001 0xa7400042b59726 0x9de13b8000853b) (w 0x215bc0031351 0x1564000426b84d6 0xaee2b980008573 0x215ec6510001))))) (q (q (q (q (w 0xc12442bf8d0a 0x632f80008493 0x1e2062c0030189 0x2bf442940038006) (w 0x4410a885710aa 0x30c4db862e80f3 0x182160c0f30182 0x2ca03cc01100f2)) (q (w 0x1402059c29f01b6 0x58c43b42c38526 0x58c2f88e3e82c7 0x323422383411c1e) (w 0x13c407e8b0b062a 0x7bc45e83a70ea2 0x203c3ac87790e56 0x213410a88511056))) (q (q (w 0x1e40088135168e 0x76034801c82c7 0xbf2162c0791471 0x22f407e8b0b003a) (w 0x1e5442b401d8dfe 0x20aa163c28110aa 0xa84163880f003a 0x760f7884d0216)) (q (w 0x20c440a80e510dd 0xb1442684f1003a 0x7603c801102c6 0xe1c64680fd16c5) (w 0x9c40740e5901e 0x9e00e8079028e 0x2c2e581db0425 0x17741df88b116e6)))) (q (q (q (w 0xc42f887590ef2 0x314c42b81710526 0x4d40e0814714ae 0x61442a82150262) (w 0x2cf45a9812682c7 0xc4207851101b6 0x5940e086ab064e 0x215c071810b069e)) (q (w 0x58c0a38a5718a6 0x62442a8027030a 0x442c38079003a 0xa7c02281c0803b) (w 0x98c0be8131056a 0xc60858027803a 0xc400882a100ed 0x2ffc136825c8063))) (q (q (w 0x8f41b1800b04b2 0x4bc53981d1147e 0x5f401382370062 0x74008858704c6) (w 0x59c04d829e8023 0x98c0be8323046e 0x740088a5716ae 0x207c58b887c8023)) (q (w 0x21346a18931097e 0x216c4f68bd0803b 0x32343df8793088e 0x4aa013c13501aa) (w 0x30443144031852e 0xd9400e4045936e 0x200c631844710a2 0x9e06a8587004e)))))) (q (q (q (q (q (w 0x190403bc13f10f9 0x1a7c3c9862f00f3 0x35464684470f7e 0x26e01382a1026a) (w 0x20544378b250fad 0x21341b2801d1062 0xb0c6468b47088e 0x53c04d80db043e)) (q (w 0x9e06a8135004e 0x2e2018c03110a1 0x26e1b1815902a6 0x26c3a085310509) (w 0x7042848c770406 0xa3466980cf09fe 0x26e13b822f04be 0x9c00882910216))) (q (q (w 0x76c0eb81048173 0x25427f81c118ee 0x4414880b90216 0x9c03080b9804e) (w 0xecc0a487ec8257 0x18840a9853b003a 0xdf42a0880f06ca 0x111c232867b12be)) (q (w 0x13c426850f0a16 0x80c42d800b08e6 0x38c13d84d303b6 0x50427f81c118ee) (w 0x2e4095810b012a 0x760088291004e 0x21c119809b0209 0x2d5c62984690882)))) (q (q (q (w 0x4414880d514ae 0x19046ba8c8c804f 0x26e2be87bf0f26 0x314c429846901c9) (w 0x20ac0138a5716ae 0x76008801d0b26 0x7600e86870021 0x8b412b85890555)) (q (w 0x216a013c0d50466 0xa7c21d82a10f0a 0x1a1c3df8793182a 0x9c09a8c8d088e) (w 0x2b1c00384c88173 0x2e601381350172 0x147415089671319 0x2e442d810b18ee))) (q (q (w 0x9c34387bf0f26 0x396343820a8173 0x41c70380970061 0x57414a81a90216) (w 0x9c2c380e50172 0x214c234809a8063 0x215452b8b5718a6 0x1a1c072803110b6)) (q (w 0x7400880270b0e 0x8c4e784b28023 0x760038a7b1b8a 0x1de410a8b2710a9) (w 0x1de408940238eb2 0xd3c07140278eb2 0x2e64bf8a3a8137 0x2d02072ccfd06c1))))) (q (q (q (q (w 0x21aa089c21501aa 0x1b92095c8790a8e 0x6340cb413f929e 0x108c06c8a1e8283) (w 0xe9c3a881ef117a 0x46a06ccac30e5a 0x10bc12289390dbe 0x2bf42f887950a42)) (q (w 0x21a409e8a3b00ea 0x7bc45e886b10ce 0x1cb41d387830ea2 0x4415740759586) (w 0x5ec03482768237 0x440e48852827b 0x50208dc11b1056 0x2f5c09e41418b12))) (q (q (w 0x121c26588bd082e 0x213c42d8a4d03de 0x2144008880f1056 0x41209ec11b0d0e) (w 0x314c13f8441010e 0x4406a8141027a 0x91c429413d8236 0x1a6a0acc85b1056)) (q (w 0x4a401683af055a 0x216c415884f00ba 0xe9c3a881ef117a 0x57609e8011101e) (w 0x86c01683af14d9 0x213c42a81590252 0x7bc45e885b1056 0x2b0c39e83a70ea2)))) (q (q (q (w 0x4f4008815d101e 0x57608d868710a2 0x5ac34380e910e9 0x43c396874b0abe) (w 0xe1c1e38ac30e32 0x214c427875f101e 0x5742c9882b10aa 0x3a6008811b027a)) (q (w 0x442c48485032d 0x46e07480d5045a 0x218209ecdff1475 0x1cc42e407d80fa) (w 0x11343db40738faa 0x1a6c347871b0daa 0x18141d78a4312c2 0x22f403e8073078e))) (q (q (w 0x1ce1d3875103de 0x10ec00e82950351 0x23fc18c401d840e 0x164006801d00e6) (w 0x216c02c8c530152 0x46c07480111cba 0x1ec1c58a06803b 0x164c4b083af0492)) (q (w 0x21d44b38d3700aa 0x2054437886510e2 0x1d6445e8779003a 0x28c008811b03de) (w 0x1a1c141401d81d2 0x70418e830680b3 0x1ce0be813104ea 0x10fc0b684a51185))))))) (q (q (q (q (q (q (w 0x21842118605070e 0x7bc45e887710d2 0x1d2c39e872d0ea2 0x152a03dc3a71586) (w 0x4f403a87590ef2 0xb5203ec3a70ea2 0xc8403a807d01b2 0x2584009868e80fb)) (q (w 0xebc51d8c6f06de 0x108c50f83c709f2 0x1d445e87510e5a 0xe9c561807d00f6) (w 0x4442b832103de 0x1d600e858900b2 0xf1c2be8ba50491 0x74343807480f7))) (q (q (w 0x113c1e3875c80eb 0x214c427880f070e 0x1ea03ec59310aa 0x1afc3968779075e) (w 0x34dc56189610eb2 0x2054437886510e2 0x162402c807d00ea 0x3a4051801d0022)) (q (w 0x6040a982848023 0x8bc146879d0a12 0x7606a82350466 0x151425f897d1a95) (w 0x24643a8851b10b6 0x32343df83a7088e 0x2f400e818d109a 0x1d5c42880110b12)))) (q (q (q (w 0x1464032401d8022 0x196037888080b3 0x113c03283c709f5 0x213406e860d109e) (w 0x2f40a083a70ea2 0x1a9c22787f680cb 0x21bc4328871070e 0x24643c980651062)) (q (w 0x740a0884d0f7e 0x443ab8011017a 0x4140468276803b 0x11c429640398072) (w 0xe42c386a90dee 0x293200ec01d0022 0x2f4426885b097e 0x1bba00ec011003a))) (q (q (w 0x74428406599f6 0x98a00ec0110eae 0x462018c01d0062 0x22c158407589de) (w 0x1ee13b8233011a 0x24842ca865913e1 0x28c2be876b089e 0xe1c43288710eb2)) (q (w 0x21d403d885f10de 0x4405e803100ea 0x760088757003a 0xe42c482351a39) (w 0xc6008801d01aa 0x49401a837716f5 0x88c3e481bd096e 0x2b2404f897d02e2))))) (q (q (q (q (w 0x61c28d80691056 0x323422380cf019a 0x1840c68131053e 0x1cf4396884d003a) (w 0xc400880bd1586 0x11c414f810a80eb 0x61c0458c8d01b6 0x13bc018801100ea)) (q (w 0xe2018c8510022 0x2d6433540398282 0xe4561872d003a 0x22403480bd0062) (w 0x443ab8011030e 0xe603981868063 0xe408584770561 0xc4008801d09de))) (q (q (w 0x354659829e8023 0xd3c3458366803b 0xa7c64680cf020e 0xc6008818d01aa) (w 0x8d41b1879d1419 0x18414680e30216 0xc62c480110062 0xd3c08382a10f09)) (q (w 0x1e4c42a802f06ce 0x3234223868b0f7e 0x1c12f821501aa 0xbe008818d0062) (w 0x12c2018c52b1565 0x4423582d90f4a 0xa0c31a8a0c8073 0x31dc12c84ff050a)))) (q (q (q (w 0xa340eb8105003e 0x35413b8233045e 0x4d405940738022 0x2bc40ff81c080eb) (w 0x1ee146819904f6 0xd8c60581bb03e1 0x1ec027850b0a5e 0x240203ec10b051a)) (q (w 0x4fc407408b8e56 0x2c03e8216811b 0x1cc2c3807502ee 0x18e203ac011005e) (w 0xc4083809f93ee 0xbc00880730b0e 0x2dfc32c8aea8153 0xf8c1d1850b0a22))) (q (q (w 0x177430a8613077e 0x215c42a8d430be2 0x1e0c3d6873d0ef2 0xa041d38ac30eb2) (w 0x2540e0845b0d16 0x85464684470152 0x1cc03a80050262 0x440178039109a)) (q (w 0x2a6585882a80eb 0x1d4046c0690119 0x1d60178039109a 0x213403a808d00f5) (w 0x4aa017c02f0072 0x85442a81150be2 0x1a2c0a087590ef2 0xd9a03ac011005e)))))) (q (q (q (q (q (w 0xbc0a0808d8136 0x1d6008868b00ea 0x213204dc1ab02a1 0xb415b40b3827e) (w 0x70c6e2402d81fa 0xb6585802d00d2 0xb404dc09b105d 0xa7c1398857109a)) (q (w 0x4d406a83df042a 0x27e0a7809e819b 0x116c1898021050d 0x41c150809b0022) (w 0x1c5c230809f043e 0x4d41ef821510ae 0x7bc56186bf019a 0xbc03a80d50b0e))) (q (q (w 0x2b0c35f802c819b 0x215c04d884d03de 0xf7c10a8075019a 0xb609a80d5005e) (w 0x20644098ae70e69 0x216c71588528137 0x21541d3878310ae 0xbc04d802d0502)) (q (w 0x4434580d5042a 0x203c25a80b2805b 0x182c1bb8399019b 0x31dc00f810508aa) (w 0x18d413b80690ace 0x1d4016810b0506 0x9ac04586bc81bb 0xa4c4dc884d101e)))) (q (q (q (w 0x37412c81c11056 0xa3413b82830c6a 0x1d401680e30216 0x25841228194805b) (w 0x17c41e387351992 0x214c42a83af05ae 0x1afc1d38783109e 0x203c41588571586)) (q (w 0x1a2c42d802f005a 0x80c63b402d8022 0x3f435d402f8412 0x22e640852680eb) (w 0x1624117868b0ff5 0x1ce03980d50022 0x22a06ec9a1032d 0x1a2c01487590ed6))) (q (q (w 0x216c13b80dd0af6 0x1ce039802d0022 0xa442d8c810245 0x443ac876b0d16) (w 0xf72045c073005a 0x37609a809f07ea 0x15e425b83651a85 0x38c03e83dd07de)) (q (w 0x2834285844701ba 0x62400880310a5e 0x1cc0a385870b26 0x164a03ec02d0116) (w 0xb0c0e040dd9202 0x3ba074c131053e 0x374074807b00d2 0x1cb41458a5b012a))))) (q (q (q (q (w 0x44345807d1586 0x1cc2c3802d0052 0x2f9c12e402d8116 0x1bfc37280690f9a) (w 0x1a24016407383de 0x210c41b402d8022 0x216c64089de80fb 0x26d403e808b8fce)) (q (w 0xe9c39e879f1416 0x4405e884d1586 0x1a24008868b005a 0x2ca43fe402d8022) (w 0x268203ec855109e 0x8cc11682b10b12 0x354016801904ee 0x18bc03c869e8033))) (q (q (w 0x323421d84470542 0x1efc3c98135003a 0x17203cc02d0072 0xe403c810b0542) (w 0x207410083088073 0x4c4016829f0562 0x17600c8135191a 0x1740038ac70415)) (q (w 0xe42c3802d026a 0x13c03d405d8032 0x42c0a18ae9158e 0x6401c805d045a) (w 0x8c0514039805a 0x8e00c8039005a 0xe401180270459 0x44344802d0032)))) (q (q (q (w 0x1f42008c0110d16 0x345c42a401993e6 0x44128829e8047 0x8cc06840278b16) (w 0x1be4427402d820e 0x1de4011403990aa 0x215c128857b0eb2 0xa2c2bd802280bb)) (q (w 0x1de442b805d053e 0x4411982150eb2 0x9a016c10b005a 0x323401c402781aa) (w 0x9c067805d90ae 0x3540168135042a 0x1e608f8190804f 0x36c128863500b9))) (q (q (w 0x85406a8135004e 0x213a013c02d0022 0x2cc407405d825a 0x31dc2cf80cc81a3) (w 0x9dc03481c104b2 0xa0c146879d045e 0x336008802d004e 0x33406ec2930815)) (q (w 0x63412f8007011e 0x336013801104ee 0x33606680270119 0x29413c84e91805) (w 0x32c15c8b570316 0xd3c19481c10f3a 0x8bc146825f19a6 0xb4046885b04ee))))))))) (q (q (q (q (q (q (q (q (w 0x1e2052c0cd004e 0xbc16582930196 0x2940de840b0826 0xb400880cd0312) (w 0x19fc0684079804e 0x3e40ca8038814b 0x1cc415885701e6 0xaa415080a5101e)) (q (w 0xec1218069005a 0x2c03d804f03ca 0x5dc0088c7703d2 0x1e401380e304b2) (w 0x1ce1ff880e8073 0xa4c42a801910ad 0xe40e0840b0502 0x1e401680950552))) (q (q (w 0x49a00cc011004e 0x2a1c0c880211402 0x102c209802f0526 0xa40a381650382) (w 0x38c03d80190312 0xb40138079012a 0x1d444aa40198022 0x2c2c35b87fd10a2)) (q (w 0x163c25f8a52805b 0x1494529402f90a2 0x20e43fc89311062 0xa7c2548ac68073) (w 0x3542c581350022 0x1b94204834080f3 0x207c43a80fd1122 0xe43fe802f014b)))) (q (q (q (w 0x11740e08097069e 0x213409880d50b16 0x111c03c846d0d16 0x4d400c8011191a) (w 0x25c057403981aa 0x704083834f0072 0x6406a858b08ba 0x1f201cc1310022)) (q (w 0x17640787fd00ba 0xa7a03ec3cf101d 0x11740e080930916 0x4c400880190b16) (w 0x70201cc0d50072 0x130c22e829f03b2 0x1a2c5ab8c53052e 0x354098858b0072))) (q (q (w 0x213201cc0190022 0x167c25a8b57005e 0xae417284390d16 0x97c067834f0382) (w 0x216c119822f051a 0xe4008801909c2 0x7040b280ae8197 0x1384071828d069e)) (q (w 0x32c008803900c2 0xdfc1a040398032 0x1a40b9861f074a 0xb634580fd005a) (w 0xb44988a1d1061 0x203c345829d0ffa 0x841f2402d909a 0x29441c40af8a86))))) (q (q (q (q (w 0x2bc14e802d0ffa 0x1194426829f013e 0x32345a389b1088e 0x4d400c80110d16) (w 0xb601c810701aa 0x186430e80631171 0x7a426885910b7e 0x31cc2378461053e)) (q (w 0x4c4008809705d2 0x29c43d4063826a 0x25cc304832b0c42 0x11bc63989f706f6) (w 0xa54057808f053e 0x18c0e085430b82 0x4c400c80110326 0x4d41ef8039020e))) (q (q (w 0x1824310406381aa 0xe5c1bb8a21011f 0x170414a83e5015e 0x17404b81c103ba) (w 0x44083802d00c6 0xb609880d50032 0x53c06d80af043d 0x213a031c1350022)) (q (w 0x26cc4d8857b152e 0x2154629809701d2 0x18c083802d028e 0x1a2c10a80d5026a) (w 0x2e0a016c0190072 0x16a44da87e919f6 0x111c0ab867b0772 0x143c285899b109a)))) (q (q (q (w 0x13c039832908e6 0x51c0f480db04fe 0x9840b28c770cb6 0x70427f806910b6) (w 0x38c146810b00f6 0x1a2c01684e102ee 0x6600880190072 0xb9c3fc80591061)) (q (w 0xb642688dd01fa 0x6201cc26b1055 0x312a00cc01102ea 0x102430840598ffe) (w 0x4c01e869b00b2 0x253c1a084a711ba 0x2b0c39e86bf0152 0x2052009c3a70f06))) (q (q (w 0xdf41f0801314be 0x6400885a90b86 0x19d2009c3a70f06 0x119c426801316a2) (w 0x323442b801d088e 0x67434480bb026a 0xa7c049810705d2 0x642c584990382)) (q (w 0x4e06a81310022 0x228c25b812d0531 0x26c08988ab05de 0x20c200ec0d5042a) (w 0x16641b883518fa 0xb4455812d1145 0x1e2404d8113003a 0x1a240ec87fd0026)))))) (q (q (q (q (q (w 0x70414f8093042a 0x6406a858b0932 0x21aa009c1310022 0xd0422788691b32) (w 0x26c3c183d301fa 0xa042d4837f074e 0x168c2d38079109a 0x1c0f484a90a1a)) (q (w 0x3542c582150022 0x1a240ec8b56803b 0x3542c584990382 0x4c00c81310022) (w 0x203a009c01d053e 0x323456186bf0072 0x6343ce8c3d109a 0x4c008828d0216))) (q (q (w 0xb603a826a803b 0x20bc227812d09f9 0xaec0e0402d805a 0x38a01cc2b904be) (w 0x594071406383fa 0x162c281806280e7 0x7400980110072 0x213401682fa8073)) (q (w 0x31dc0e18a0f096a 0x1ff40348c0b0f12 0x8bc150879d0d12 0x64141823304ee) (w 0xb601c801d0026 0x343c4b680d9100d 0x7041dd806902f2 0x1eb456186bf069e)))) (q (q (q (w 0x1d617d8789074e 0x162c281803901c6 0x7401680130022 0x743448018803b) (w 0x70200ec013051a 0x1c3c62982b901ba 0x18c2b7402d8d12 0x74016858b0a06)) (q (w 0x7600880190026 0x4e00e80130519 0x18fc0fb8dc710a1 0xd040aa867508f6) (w 0x1c34034803d096e 0x1afc3d6871901fa 0x2b0c1d3882b027e 0x76407834f0d12))) (q (q (w 0x19a4258402d909a 0xe600c846f18e6 0x4c41b181450059 0xa7c10b80db0072) (w 0x17140ee81350026 0x4c40e0820d06fe 0x41a016c0110032 0x764268635003a)) (q (w 0x1afc07e8a4f104d 0x2d0456180e51156 0x88a01cc7dd101e 0x323431a801d028a) (w 0xb0c1ca884d0072 0x7742e2837f005a 0x4d40e08499041a 0x6434482150262))))) (q (q (q (q (w 0x7600880130552 0x280426a8aed0805 0x171420986310cea 0x7f43038499041a) (w 0x11c02780e302ca 0x36c34480830886 0xb6008807b0216 0x12b41be863515e5)) (q (w 0xe626a801104b6 0x167c1c8864f06f9 0x4457684030072 0x1fa437e8a608073) (w 0xd9409387cb18a2 0xd40e385a90cde 0xddc02c839714ea 0x142c4cd84470a22))) (q (q (w 0x21341508a350a1e 0x31dc0e1803900ea 0xd8c60581bb04c2 0x11c221802d036a) (w 0x1a2406d8083009e 0xd3c08582a90032 0x4400e807b01c6 0x83433840358026)) (q (w 0xd40f4802118ee 0x6400e80e300f6 0x59410b401d8022 0x176c2bd8498806b) (w 0xb401a82150382 0x3a4578402d8022 0x4400381e9010e 0x17c43ac8779005a)))) (q (q (q (w 0x51c629885510ae 0xaa400c8689003a 0x215a00ec0110026 0x8e3ac87790046) (w 0x4414682150552 0x6400e81850af6 0x5d400c86870026 0x142413c40138022)) (q (w 0xd3c3ce81810ae2 0x1cc42d80e30466 0x9c34680bd0546 0x9c04680110026) (w 0x5dc073800a8033 0x9c29a8019003b 0x8a00cc0130022 0x85431c80278af6))) (q (q (w 0x25410f828d05d2 0x6f40df81a50552 0x6600980110032 0x2243ee8c9d1585) (w 0x9dc34483bf00d2 0xa8c09880e312f2 0x184157402d817a 0x4c400c802d0d12)) (q (w 0x4400980bd0546 0x8a016c0130eae 0x70424c857b042a 0x4401682a90032) (w 0x9c0c240238262 0xaa400c82150046 0x7200cc011005a 0x4400c8535051a))))))) (q (q (q (q (q (q (w 0xba00cc02d0026 0x38c15c868b069e 0x2f41518131109a 0xd3c0b28278803b) (w 0x216c00e806101c6 0x1d5c05e82a30262 0x6400980110d0e 0x28840478000803b)) (q (w 0x2bc1cb829f06ee 0x7742e0829507ca 0x3dc05e81310382 0x4c008801d0d0e) (w 0x5dc00540018032 0x4c07380010a6a 0x31a000c01d0022 0x1ff43458ac3120e))) (q (q (w 0x21340de821f012e 0x743438001017a 0x25c17880190026 0x4c00e868b043e) (w 0x600081bd0032 0x2009c9971585 0xe12000c01102ea 0x216c41584bf01fa)) (q (w 0x3140bc4011909a 0x316c429882b0033 0x1afc40785d315c2 0x8e000801d9586) (w 0xb4a00cc0190dc9 0x1a6c2a582a50e66 0xb0407c80fd1316 0x2bf42d78221062e)))) (q (q (q (w 0x21541d689ed039a 0x20ac3ac876b10a6 0x203c4a28993135a 0x760008857003a) (w 0x20b408b8da11c41 0x7343ac891706d6 0xb610a810a804f 0xa8415682a5004e)) (q (w 0x214c0e68d3d05fa 0x164c07e87bf0df6 0x215c40780011056 0x1afc00c401d803a) (w 0xc3417b40199586 0x2ddc0dc4027854a 0x88410c857d0d32 0xdac00c82c101f2))) (q (q (w 0x1e4c3ac876b0dca 0x1efc37d81cd004e 0x16f2017c00100fe 0x3e40fd82210d36) (w 0x1b94492836b0582 0x7342cb87bf0f26 0x220403f87590ed6 0x4306802f00ee)) (q (w 0x1cc45e58458805f 0xea42dc876d0ee2 0x1c14331869f08f6 0x1e7c0e282f305ea) (w 0xd607c8641074e 0x262c18781fb0cc5 0xd4013826f04e2 0x5e416080f90073))))) (q (q (q (q (w 0x2b0c35f86e51616 0x1d6448b83a70f3e 0x21dc3df87930df6 0xbc43e807f0c82) (w 0x2622017c60d0002 0x1dd406f85f5007e 0x262a01ec36b015a 0x9c156803d0716)) (q (w 0x7345bb899d0c56 0x264440f881912ca 0x1d643b5802f102e 0x43df87930df6) (w 0x19f41f68bac804f 0x32413e82d10f5e 0x73c00b89e4805f 0x1b940bc80e1005e))) (q (q (w 0x18ac3d68ac30d7e 0x1dac02487bf0f26 0xbe1d3879f0eb2 0x20e460888351ba6) (w 0x20cc4058045136e 0x8c3df8793004e 0x1eea011c01d0002 0x1a1c0114027882a)) (q (w 0x111c4f8401d803a 0x1fc016836a8047 0x1efc37d82fd0542 0x20ac07e8001039a) (w 0x203c429801d0b26 0x10462e8110803b 0xf611484aa805b 0xfe1eb80b70bd5)))) (q (q (q (w 0x142c60f80b715a9 0x3c1e881e70016 0x1f9c2718af50512 0x1b92007c6e501d6) (w 0x3c020c84d01fa 0x3c34482ae801f 0x11602f8850801f 0xddc1e88b2f16e6)) (q (w 0x3ac42b87e70512 0x10600e80410dca 0x1d8c258857f0045 0xabc3208bcb09ba) (w 0x213442d87e7109e 0x3ac07e80f902f2 0x1040f786e5117a 0x7400785d30b1a))) (q (q (w 0x914016400f901e 0xd4493826f04e2 0x7bc05f80fd01f2 0x442d876715c2) (w 0x1a1c30685d30b1a 0x1fc407801d001e 0x3452007c80f0002 0x12cc1bf80570846)) (q (w 0x442b87e709c6 0x2b0c35f8b0b109a 0x403f86e501d6 0x58426780e28047) (w 0x5343fe81ad005b 0xd9c58d834f0a22 0x215442b87e7162a 0x1eb43c1803590b6)))))) (q (q (q (q (q (w 0x5e437280eb074e 0x1fc0008ac30d7e 0x8e00780010046 0x216c42a86410071) (w 0x249c1d3879f0dfe 0x163407c80f303de 0x40bc86870c1a 0x2b0c35f8b0b0dca)) (q (w 0x400e802300fe 0x3e415880f001e 0x24c420d814b17a5 0x304441c884d1062) (w 0x2bd418281388047 0xe60a182b103d6 0x108c50f8c3900ad 0x38c1308c1e8083))) (q (q (w 0xfe58280b7007e 0x11e0f58cef0271 0x402385630015 0x403f818e808f) (w 0x11c426885710a2 0xabc007868d007e 0x2c0f58308808f 0x1a2400080390ac6)) (q (w 0x2bbc085403f807e 0x2d6c0e080ab0306 0x1f9c27281b304d2 0x19043df80ed0f26) (w 0x316c42d8abd077a 0x2cbc344884d0002 0xfe023800f007e 0x6740f080ab0381)))) (q (q (q (w 0x12618183090216 0xe4315857b057d 0x1efc3c980490542 0x11c344885b0c82) (w 0x154c3b24039801e 0x213c22483af0afe 0x2b0c35f8c5b10b6 0x1a2401f8039109a)) (q (w 0x16342e98001008e 0x1044284039901e 0x49a01fc00110ae 0xc1c3f384930366) (w 0x321c25b830b0212 0x2b8432083bd113a 0x214c42b8c5b10b6 0xfc34483a70f3e))) (q (q (w 0xfe01c8001001e 0x316c428818f1099 0x166000804790ae 0x6dc183405f807e) (w 0x17e344805e80c3 0x1d9c02a80f50099 0x216c4268ae11902 0x2b0c396885318b6)) (q (w 0x401f805f009b 0xe640780390ba6 0x44288041008d 0x106344803f90ae) (w 0x5343fe81b10059 0xd9c58d834f0a22 0x1d9c1de83a70f5a 0x462d885510b6))))) (q (q (q (q (w 0xb6020803f0072 0x215a017c02f13e1 0x1a1c016c80f005a 0x1e142238c3c8073) (w 0x2f4a01fc0490542 0xfc42684bf041e 0x1e7c3c9884f1486 0xe9c3df806f120e)) (q (w 0x214442d86411586 0xfe30685d30b1a 0x29341e385171505 0x175c1384041909e) (w 0x5c00a899f13c6 0x2c01d869b0242 0x2f7402084f10472 0xe9c3d68ac30e5a))) (q (q (w 0x249c55e8767017e 0x1ad442a807f03de 0x8e401d8ac6802b 0x54426807d0aa6) (w 0x214442d81290c82 0x2b0c48386bf0b16 0xb401c803f00fe 0xb43458001001e)) (q (w 0x304061869e802b 0x1fcc2668100802f 0x184094830b0d5a 0x1a2c2648851001a) (w 0x174c132804d0936 0x190400b858905da 0x2b0c4838abd10b6 0x21544f6802e801b)))) (q (q (q (w 0x214c42d8641001a 0xb400782ed18b6 0x203c01c80150002 0x3e129885a801b) (w 0x7d200aca9d0445 0x10c1c48ae90176 0x108c5bc8057077e 0xa45ab8851028a)) (q (w 0x1a2400bc4f10b26 0x44698ac30e5a 0xb6006859301fa 0x18a4241841f1151) (w 0x1a6434d87630afe 0x4ec3c983410712 0x1efc2278241026e 0x316c016884f11a6))) (q (q (w 0x342c980fd0002 0x163441588570ba6 0x215c00b8b18805b 0x2b0c39686bf18b6) (w 0x164c41580fd002f 0x142a017c001001a 0x13942978579004e 0xe7c14787e70ffa)) (q (w 0x462d885b1632 0x1cb435f80fd0312 0x164c1d387ad1586 0x20ac0178b2f001a) (w 0x444284027805a 0x106455140118052 0x129409d88a90682 0x213c58c84bb089e)))))))) (q (q (q (q (w 0x316c42d8857070a 0x1d2c39e86bf01fa 0xa401387bf1586 0x400685931056) (w 0x1a2400b4027805a 0x20ac07e8001001a 0xd2016c00d0b26 0x3f442d8b19073e)) (q (w 0x1e0c56186bf1056 0x342c983a70f5a 0xb6013802d0002 0x34013807d0b25) (w 0x105c5484027805a 0x14243b785110da2 0xc3c223844b0b72 0x1c14628800f0742))) (q (q (w 0x1a2c42884bf0e32 0x1cf43cf868710b6 0x342c98ac3074e 0x42007c60d0b1a) (w 0x3c3df86870d16 0x74006882b004e 0x128401b850a801f 0x37745bc8057077e)) (q (w 0x215c62d801710a2 0x462c98ac30e5a 0x50c3c2837315d1 0x2b0c01482230542) (w 0x9a42c987bf0f26 0x1ff4344885b051e 0x341d387ad0316 0xdfc47081fc802f)))) (q (q (q (w 0xefc15089e3020e 0x216c223850b0f0a 0x5c3448a0d0a5e 0x1efc39687930022) (w 0x40068c5b1586 0x12e43604011801e 0x164c6ee815f0b6a 0x3ec120401790ae)) (q (w 0x115c3b186990e9e 0xf3432084490afe 0x5c428868910b6 0x213c22784a508f2) (w 0x1afc2c68c5b10ae 0x2b0c3a5873d0e5a 0x3400885930002 0x2ac0ad8ac68023))) (q (q (w 0x8dc08381430352 0x2d5c52b8b1d03fa 0x70200bc0290d16 0xf3442a81f904d2) (w 0x213c5ab8a57163a 0x1a2c5c080170b26 0x46007800d0022 0x1fc08783bf0169)) (q (w 0x3c2c9802910a6 0x5e0008011001a 0xc8c02d8493024d 0x154490885b096e) (w 0x6244298a57109e 0x1d8b26 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,1072090532207275337998464704534),(6,10604142624),(7,100066162270239),(8,127004197150751),(9,9150287701273154871328),(10,103916131205276),(11,120407127384095),(12,32040334496790677473714190),(13,129208120172658),(14,4665508871870693436831256518336543),(17,511843170911498228874783774791132619653152),(18,8522940745993075220505),(20,1761313),(21,131952066838671),(24,123709756711026),(30,7261949482789720653145746348302358),(34,123155772219424),(36,129208119910578),(37,4665508856455966841008003641368609),(40,7140022247410004531079960672788512),(41,15100797073),(42,4464630036425815547935),(43,43985163116575),(44,8855446079355463401503),(46,128657491476636),(50,74961665921305920362217504),(51,12282405043),(53,100617461899378),(54,4169428061659701960721),(55,36574249298940924623806496),(56,4169428079252425007121),(64,13577884581332817551407),(66,10671497351),(69,103372308198056926615625783),(72,14429905055),(74,12148170866),(78,11142198237931459846161),(80,101716906573991),(81,1499250),(85,15772000427),(88,1396214294466838550),(89,963870377963151374),(91,15771984011),(92,12987489698379782168608),(105,12987624843754884227104),(107,409845160357314579),(120,9150269673679834505239),(127,129207314407538),(134,1589889430146646030),(135,56630687907854),(142,79171347513376),(151,12282388594),(153,127008291610771),(163,86871888511009),(164,74961370629293803499102344),(172,103372308198039330738593823),(180,12282282098),(183,128657021624367),(191,131956025860128),(193,131957167767722),(194,136904365744242),(201,121510666362994),(205,995374690136760351),(209,100065759387671),(233,101167352037490),(234,9150639004040094359666),(235,129208053096587),(239,124259511984242),(246,10662731543242737508390),(247,432),(249,986350994248163351),(254,12684951709),(258,1058472921126355058),(264,103366375063686),(270,12617965682),(274,128654806958127),(275,129207784521867),(277,11476918411),(278,12282314866),(280,15772041355),(283,100616723824797),(284,128657558495279),(285,15772123275),(287,1053936882281431087),(293,120410952581213),(294,1121523313090568306),(295,1058466323317743731),(298,74962071826276326110314610),(303,100066967830643),(306,132506923581613),(307,71032952232041246001872943),(312,1360112928808026126),(325,136354609651826),(333,12617769099),(339,2292152473086532611699218925740046),(344,100617327558790),(345,1117024664017354784),(350,1080993118688469106),(357,819754100241612915),(364,120960977657970),(365,8080187344882027986975),(367,71032915316054891789631602),(382,1396146124410372118),(383,544988887333396560),(384,48384350765078),(409,103669853607938883508887577),(418,119302850756630),(419,8302021240248908120221),(431,109420847483400613782143067),(437,463901001343385614),(442,66192894918446201316835342),(467,413),(482,12323136689149311533103),(493,116005658132571),(500,53332220182560),(501,1630361895557537869),(505,127008023060646),(509,391843407305375775),(510,225331384349017657608155389958),(512,131951059410991),(520,7139707791294703826635941063417879),(562,120410819158130),(579,53332421509152),(615,8633846428353745231919),(619,1035946124077326383),(623,13355966599),(626,123709622419609),(669,12618117929806504124441),(671,1080943082385825830),(674,106394622413788640529014816),(679,1504255606821888014),(682,13577884581332817412143),(686,299610809315891467297868750874),(690,1585320401323032608),(693,87421711704111),(706,129208120270962),(708,15436898419),(711,10469777501),(713,704545),(785,75264155662188648540119154),(852,124259512524914),(860,8855495625552462184620),(873,3187043),(882,17594266599438),(887,53332488683552),(891,1117016966630621298),(893,3449143),(895,3547447),(898,66528171720760),(908,396364600662482975),(909,224306009833544),(917,3481935),(918,3514703),(926,3514711),(929,1630365194696540234),(930,27506272503542194532073478),(938,981902929555505267),(939,1302561),(940,424),(948,3449191),(949,3481959),(954,58830449360938),(960,63473070155292609173970966),(962,1666398390298755122),(964,123159933321309),(969,3449203),(970,62129588412464),(991,420),(996,702640713217277984),(1009,74961444416261848979669079),(1012,963870386419859479),(1016,544988887400054809),(1023,1837521980254511180),(1094,11142342353119804121105),(1095,1058473471284658290),(1100,1657386792527921249),(1104,34155733486820580227538966),(1109,53332488618016),(1124,53332421574688),(1132,115456841883737),(1134,17594266632214),(1145,83566574952471),(1155,3514721),(1156,31133049948863736691679246),(1163,3481903),(1164,3449175),(1171,3547439),(1186,416),(1208,118761685950611),(1212,129206173802669),(1214,10671595673),(1217,995399433578709153),(1238,3416427),(1242,136351656902713),(1244,126458267320463),(1251,8671014676764995158130),(1276,87971601719435),(1279,123705729622155),(1281,129207382008013),(1285,15100797081),(1286,123709756686493),(1295,62128917250080),(1308,14698602610),(1318,119853277708320),(1320,100616656593031),(1323,123155906756641),(1324,129204025581643),(1325,8338910223695174844530),(1329,8080110801832988901398),(1336,986405975736017011),(1352,544988887400505424),(1371,106394622693016218626695200),(1372,14765744211),(1374,25840670990358),(1377,428),(1379,8634062632472007491699),(1384,87421443252359),(1391,118211594018951),(1392,86864572973078),(1394,931039717331005828323848421448),(1396,986405979695497331),(1402,127008090284167),(1410,129207382007947),(1412,1085496717980950733),(1418,1657456613932228655),(1424,127008761258150),(1441,121510733349021),(1447,1585320400987529296),(1454,120960977658003),(1455,15089648338520537948170),(1459,1013430876934242385),(1465,120410080870557),(1468,1504264404458881038),(1483,53331481591822),(1484,614089292400828640247793467506),(1485,13577920662914648899632),(1498,648596970684858415),(1531,118761685377159),(1533,13023865240132715405329),(1540,103915862720668),(1561,1080993118353580234),(1565,127008760782983),(1570,86871082655759),(1576,12617969311018801094687),(1577,123155906691105),(1581,10603585551),(1585,124258908258418),(1591,1504261105521393678),(1600,15436791879),(1630,123709286916241),(1651,1058466322579603590),(1661,1117015867252736089),(1673,83571004678233),(1693,12322888959833321889823),(1701,103371643899063401802555474),(1717,1842038771873669164),(1720,15100797085),(1723,12322934004627232448526),(1764,13208332681419566800943),(1770,87421711687819),(1771,1040455772226789511),(1774,16106922065),(1780,297137952068374072137322389544),(1830,10671595665),(1834,10671562897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x213c429805510b5 0x5c2c9801d0d12 0x4006800f0022 0x2e4428400d901e) (w 0x465da8186801f 0x8fa007c00f10ad 0x89412f82cb037e 0x215c2b58044802f)) (q (w 0x740158186803b 0x3200ec00d0002 0x97a00ec01d0eae 0x9e006800b0456) (w 0x216c50f897d1a25 0x3e42b8851001e 0xb60048e550021 0x1f9a017c6870039))) (q (q (w 0x39343c4885b0fe2 0xd65618907156e 0x25c201bc8510266 0x2d7458485410922) (w 0x5bc4dc4035806a 0x393401b8589006a 0x21440168009176a 0x68c5314035830e)) (q (w 0x7401a8cfb109a 0x34013802d005e 0x33ec42687e30002 0xb4017801d006a) (w 0xde000800d004e 0x1cf42888ab91a95 0xe63f18ac30dde 0x33ec01b870510e9)))) (q (q (q (w 0x9c01689b5006a 0x740068001005e 0x17945b987c8804f 0x2bd41f98c3b096e) (w 0xdac429402d803e 0x61c034802d1056 0x97c10a8001010a 0x3c2016c00d000e)) (q (w 0x26d467d8a630e0a 0x1e7c2a280230342 0x60456183a7120e 0xe2011c84d010a) (w 0x4a01ac84d19f6 0x60401a8ad10342 0xb442680230b1a 0x74013860d001a))) (q (q (w 0x137c3aa4013805e 0x33ec3f14023800e 0x1440c0402d909a 0x21340168ad1006b) (w 0x4c56189070046 0x5c013800d005e 0x9c00380050002 0x25e44c1400590a2)) (q (w 0x19c14d83d7160a 0x60409980490016 0x135c0eb800a8027 0x1f7a009c0010026) (w 0xfa43c984250f0a 0x111c25b82a10f7e 0x7c56f8bf70612 0x1a1c0c38013010a))))) (q (q (q (q (w 0x4e002801d001a 0xac4108856b0029 0x151200bc0010016 0x21342f285c1046e) (w 0x7c0108c3b0b4a 0x1f4c08787d8803f 0x1cb4483801f0a9e 0x61c1df80691586)) (q (w 0x5c003808515d2 0x343438013049e 0x32009c005003a 0x1e2403240178122) (w 0x7e6ea89f9034e 0x842011c035156d 0x393400f82b1002a 0x213456189070046))) (q (q (w 0x740068687002e 0x218a00ac013000a 0x241c011885d00de 0x61c01087551586) (w 0x4c00a8007010a 0x3434385d30c1a 0x61a009c851003a 0x8e40488ac714e2)) (q (w 0x4c002800d0002 0x1600b80048027 0x241c42880231099 0x19442840159586) (w 0x5472681a70f12 0x34002802f0302 0x1600687570026 0x4e0c380531769)))) (q (q (q (w 0x5600680530009 0x4e00280130001 0x9842f5804f030d 0x2dc118823b1812) (w 0x4200bc00d0016 0x400a80170012 0x1a2c0154011801a 0x346b88010802b)) (q (w 0x27fc0054011800a 0x215200bc005001a 0xe9c3c1868b162a 0x40088005002e) (w 0x4400480128023 0x1c00a4009801a 0x340028009030e 0x1f440388856800b))) (q (q (w 0x1e426882b10a6 0x2004c0050145 0xccc045400d957a 0x32008c7e710a6) (w 0x1f9c415880f01d6 0x23cc55e400d94ae 0x14ea009c0011056 0x2b0c3c0873d088e)) (q (w 0x216c00287e7098a 0x20ac3f48689136a 0x3400980290b26 0x6a006c009101e) (w 0x92c4554013800a 0x146ee802902fe 0x1bba00bc687002b 0xa40028a4d0496)))))) (q (q (q (q (q (w 0x5c42d84cd003b 0xfa200bc8510fce 0x7e3f388510982 0x1d5c00f86871bb9) (w 0x214400b884d001a 0x216c0128010803f 0x5c42684c1003e 0x20ac3f3800110a2)) (q (w 0x14fa00fc689002f 0x214c0e685ab00a6 0x140008a39040a 0x3fc102402190ae) (w 0x4010884d0022 0x5c415800d000a 0x5c345801f10b6 0x1e0c0298b148023))) (q (q (w 0x3442a8001074e 0x5c3458011002e 0x375c0e0400d8012 0xf44055800b06fa) (w 0x60c0c281df0d52 0x142c282bd1866 0xddc2e289c68023 0x61405586b90382)) (q (w 0x161415e82df0b0a 0x2c6738226802f 0x16fc590826703c6 0x43548b0906fa) (w 0x2e00285850516 0x7042e08b99138d 0xa2c0058a5b012a 0x2e002858504ca)))) (q (q (q (w 0x1042001c00303dd 0xc000401f972e 0x163c4504003800a 0x8e2998a028043) (w 0x2d7a012c0051471 0x1b9421487ff0276 0x121c46488dd01ae 0x214442b884f01fa)) (q (w 0x316c00c40279056 0x213200cc82b10a6 0x20ac000801307f6 0x174c00c80008057) (w 0x66004880f0056 0x164c6ee8c5b054d 0x215c008884f10a2 0x1a1c00c882b0002))) (q (q (w 0x2c8401981488057 0x3401186a906fa 0x161462981470312 0x1400c802904aa) (w 0x10741c483fc805b 0xbfc38c8301082e 0x164c25f80fd0aba 0x216c016802f909e)) (q (w 0x214400c882b0056 0x24643b4803c8057 0x35dc39787290dfe 0xa40008c5b1902) (w 0x3f442988510b26 0x64415802b0b26 0xb43438856805b 0x372410a8a58805b))))) (q (q (q (q (w 0x1cac3b582711a76 0x316c39f873b124e 0x20ac0e6859302b2 0x214c01680010032) (w 0xae40788510056 0x5a4181806b0141 0x14097822d0156 0x1a24015402d801a)) (q (w 0x24244294033805a 0x32f44478c450802 0xd1c1da83ab082a 0x8c01884e506fa) (w 0x20ac2c981890002 0x34016802b0d16 0x8e0028019028e 0x7342d581ed033d))) (q (q (w 0x215c429885b00da 0x3408180050002 0x1a2c0198023040a 0xb4415802b0aae) (w 0x640028147028a 0xdd200cc80f0ba6 0x846ee8c5b01fa 0x1a1c42b8001000a)) (q (w 0x1431182d88043 0x2144010868700b2 0x214c0f980028043 0xe41580050042) (w 0x377462d810d0ac9 0x86000800d09c6 0x145c01080271099 0xc0008851109e)))) (q (q (q (w 0x2b82001c80f0d0e 0xe9c3a88c5b003e 0x7cc570401f909e 0xb6a010c001000a) (w 0x8e4158001000a 0x4428801f10b5 0x203c41580230006 0x7ec6f440038012)) (q (w 0x1e545bc8057169e 0x164c62d8ddd1132 0xe9c3c1875110a2 0x215434388570be2) (w 0xc3ac872b0cae 0x7e40780190002 0x1dcc38d864915c9 0x1d0c1f582191ad6))) (q (q (w 0x1e0437b857b0eea 0x1e7c00280010b1a 0x7340584023874e 0x8c2c3885318c6) (w 0x2d0c1df8a910736 0x142428785110a62 0x214425f8c51088e 0x3f400f885b10aa)) (q (w 0x246437d8945135a 0x20ac00c80010f7e 0xc00281470b26 0x7c42d8851005e) (w 0x7e40780031056 0x14126831f03a9 0x1410e4023801a 0x8c02581d2804f))))))) (q (q (q (q (q (w 0x133c0068a51063e 0x64000801f045a 0xc6298005028e 0x8c0fe80268047) (w 0x140018147003e 0x20aa00fc6890007 0x6bc5b340218042 0x316c0c9805d18de)) (q (w 0xc006800509ba 0x21543ac872b109e 0x2ca011c0010032 0x84000802318b6) (w 0x32f41e24021901e 0x1cac25b8347082a 0x11941df87590602 0x14bc506850b088e))) (q (q (w 0x840a381890b26 0x8e0008003000a 0x67c36186d306bd 0x155c08180050132) (w 0x1a2c42b858d028a 0x1d141a24027801a 0x10b411085790396 0x223420a809d0862)) (q (w 0x9c0cd87d10aaa 0x26b442a884f10ae 0x245c1d38783128a 0x62407e80230eb2) (w 0x1a2c41585930032 0xc0028021028e 0x10045cd40238002 0x12dc1a38415197a)))) (q (q (q (w 0x283422384650602 0xe9c3c180fd0312 0x1a2c4158023003e 0x164c0018005028e) (w 0x214a001c0010042 0x1efc37d82fd039a 0xa841458a5a804f 0x161c00f8003004e)) (q (w 0x164c01480fd0046 0x400280211056 0xe004880f0032 0x2a004c6870021) (w 0x2e002868d0036 0x140098009002d 0x1e0c72a80808013 0x344288855074e))) (q (q (w 0x2600480010006 0x4600480250565 0xe9c3a8800f0005 0x2362004c0110012) (w 0x743c4884f07b6 0x2144006897d004a 0x1a1c005885510b6 0x25f4069400b8006)) (q (w 0xe9c3a8800b109a 0x240018687001a 0x6240c080028013 0x395400640098012) (w 0x54003400b8006 0x24005800110a2 0x1e2408e8850800f 0x14006897d1472))))) (q (w 0x34a007c00b0006 0x214442987d117f6 0x1a1c007884d12fa 0x2c0038003001a) (w 0xc3ab80090002 0x4505800c8003 0x280a30006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h39 h55 h59 h61 h75 h77 h95 h96 h126 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3951,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z998 82),(R u98 Z1950 98),Z2783⟩,⟨⟨Z328,Z4160,Z328,Z328⟩,Z1182,(R u34 Z2128 34),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z536,(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3582⟩,⟨(R (R (R (R Z773 u75 75) u77 77) u95 95) u111 111),(R u39 Z1751 39),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,(R u39 Z2018 39),(R Z2908 u119 119)⟩,⟨Z375,Z1235,Z2179,Z3335⟩,⟨(R Z613 u75 75),Z1429,(R u62 Z2341 62),Z3665⟩,⟨Z804,(R u34 Z1802 34),(R (R Z2641 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4056,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1074 u81 81),(R Z2060 u103 103),(R u62 Z2966 62)⟩,⟨(R u1 Z420 1),Z1273,Z2230,Z3467⟩,⟨Z640,(R Z1473 u61 61),(R Z2381 u126 126),Z3726⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1854 39),Z2680,Z3884⟩⟩,⟨⟨⟨Z288,Z4119,Z288,Z288⟩,(R u82 Z1120 82),Z2093,(R (R Z3092 u59 59) u64 64)⟩,⟨(R Z510 u66 66),(R u82 Z1325 82),Z2258,Z3521⟩,⟨(R Z721 u77 77),(R (R Z1549 u96 96) u126 126),(R Z2456 u64 64),Z3771⟩,⟨Z952,Z1905,Z2733,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),(R u39 Z1965 39),(R (R Z2804 u114 114) u126 126)⟩,⟨Z334,Z1198,(R u98 Z2145 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z575,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3595⟩,⟨Z777,(R u39 Z1764 39),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3829⟩⟩,⟨⟨⟨Z173,Z4031,Z173,Z173⟩,Z1051,Z2025,(R (R Z2933 u59 59) u61 61)⟩,⟨Z391,Z1247,(R Z2195 u59 59),Z3393⟩,⟨Z617,(R Z1442 u96 96),Z2351,Z3683⟩,⟨Z810,(R u34 Z1813 34),Z2647,Z3866⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4062,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1083 18),Z2065,(R u62 Z2977 62)⟩,⟨(R u1 Z426 1),(R Z1282 u81 81),Z2239,Z3472⟩,⟨Z675,(R (R (R Z1496 u77 77) u95 95) u125 125),(R u63 Z2392 63),Z3738⟩,⟨Z926,(R u39 Z1867 39),Z2692,Z3896⟩⟩,⟨⟨⟨Z300,Z4128,Z300,Z300⟩,Z1135,Z2100,(R u128 Z3109 128)⟩,⟨Z517,(R u82 Z1332 82),Z2267,Z3538⟩,⟨Z725,(R u63 Z1569 63),(R Z2461 u64 64),Z3787⟩,⟨Z962,(R u34 Z1916 34),(R (R Z2748 u119 119) u125 125),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3970,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R (R u39 Z1983 39) u55 55),(R (R Z2880 u55 55) u64 64)⟩,⟨(R Z349 u103 103),Z1212,(R u98 Z2154 98),Z3318⟩,⟨Z590,Z1404,Z2329,Z3632⟩,⟨Z782,Z1780,Z2598,Z3835⟩⟩,⟨⟨⟨Z184,Z4041,Z184,Z184⟩,Z1058,Z2030,Z2947⟩,⟨Z401,(R Z1256 u17 17),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3445⟩,⟨Z625,Z1447,Z2362,Z3697⟩,⟨Z818,(R u98 Z1829 98),Z2655,Z3875⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4070 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1103 82),Z2077,Z2995⟩,⟨(R (R Z455 u75 75) u77 77),(R u18 Z1293 18),Z2247,Z3491⟩,⟨Z709,(R u62 Z1507 62),(R u63 (R u39 Z2399 39) 63),Z3758⟩,⟨Z937,Z1886,(R Z2699 u114 114),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4136,(R u39 Z310 39),(R u39 Z310 39)⟩,(R Z1155 u55 55),Z2109,(R u128 Z3116 128)⟩,⟨Z522,Z1344,Z2276,Z3546⟩,⟨Z736,(R u34 Z1719 34),(R u128 Z2477 128),Z3799⟩,⟨(R Z967 u81 81),(R u98 Z1936 98),(R u62 Z2755 62),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3976,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1027,(R u39 Z2014 39),(R u128 Z2896 128)⟩,⟨Z353,Z1224,(R u98 Z2161 98),Z3325⟩,⟨Z607,(R Z1420 u32 32),Z2333,Z3639⟩,⟨Z792,(R (R Z1795 u97 97) u103 103),(R (R Z2619 u55 55) u59 59),Z3847⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4048,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1065,Z2055,(R (R Z2960 u123 123) u125 125)⟩,⟨Z405,Z1264,Z2224,Z3462⟩,⟨Z632,Z1464,(R Z2376 u126 126),Z3719⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1840 98),(R Z2670 u50 50),Z3880⟩⟩,⟨⟨⟨Z275,(R (R Z4076 u32 32) u96 96),Z275,Z275⟩,(R u82 Z1113 82),(R Z2086 u33 33),Z3085⟩,⟨Z495,(R u82 Z1316 82),Z2254,Z3500⟩,⟨Z717,(R u62 Z1520 62),Z2446,Z3763⟩,⟨Z948,(R (R Z1899 u97 97) u103 103),(R (R Z2721 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨Z317,Z4154,Z317,Z317⟩,(R (R Z1177 u95 95) u119 119),Z2117,(R u62 Z3196 62)⟩,⟨Z529,(R Z1364 u59 59),Z2294,Z3560⟩,⟨Z748,(R u98 Z1736 98),(R Z2483 u111 111),Z3806⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R u62 Z2768 62),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3952,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z999 82),Z1955,Z2789⟩,⟨⟨Z329,Z4163,Z329,Z329⟩,Z1186,(R u34 Z2131 34),(R u63 Z3246 63)⟩,⟨Z565,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2307,Z3585⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R u39 Z1752 39),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4019 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1043,(R u39 Z2019 39),Z2912⟩,⟨Z378,Z1236,Z2185,Z3337⟩,⟨(R Z614 u75 75),Z1430,(R u62 Z2343 62),Z3670⟩,⟨Z805,(R u34 Z1810 34),(R (R Z2642 u119 119) u123 123),Z3860⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1076,(R Z2061 u103 103),Z2968⟩,⟨(R u1 Z421 1),Z1274,Z2231,Z3469⟩,⟨Z643,Z1478,(R u63 Z2385 63),Z3733⟩,⟨Z917,(R u39 Z1855 39),Z2681,Z3885⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4122,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1121 82),Z2094,(R (R Z3093 u59 59) u64 64)⟩,⟨(R Z511 u66 66),(R u82 Z1328 82),Z2259,Z3524⟩,⟨(R Z722 u77 77),(R (R Z1552 u96 96) u126 126),(R Z2458 u64 64),Z3773⟩,⟨Z953,(R u34 Z1906 34),Z2736,Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3964,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1009 82),(R u39 Z1971 39),(R (R Z2805 u114 114) u126 126)⟩,⟨Z340,Z1201,(R u98 Z2148 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z584,Z1394,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3596⟩,⟨Z778,(R u39 Z1765 39),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830⟩⟩,⟨⟨⟨Z174,(R (R Z4035 u32 32) u96 96),Z174,Z174⟩,Z1052,Z2026,(R (R Z2934 u59 59) u61 61)⟩,⟨Z392,Z1248,(R Z2196 u59 59),Z3399⟩,⟨Z621,(R Z1443 u96 96),Z2356,Z3684⟩,⟨Z812,(R u98 Z1826 98),Z2652,Z3868⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4063,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),Z2067,(R u62 Z2978 62)⟩,⟨(R u65 Z440 65),(R Z1285 u81 81),Z2240,Z3473⟩,⟨Z677,(R (R (R Z1497 u77 77) u95 95) u125 125),(R u63 Z2394 63),Z3739⟩,⟨Z934,(R u39 Z1868 39),Z2693,Z3897⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4129,(R u39 Z307 39),(R u39 Z307 39)⟩,(R Z1151 u55 55),Z2102,Z3113⟩,⟨Z518,(R u82 Z1334 82),Z2269,Z3540⟩,⟨Z726,(R u63 Z1571 63),(R u128 Z2473 128),Z3789⟩,⟨Z963,(R u34 Z1917 34),(R (R Z2750 u119 119) u125 125),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3971,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,(R (R u39 Z1984 39) u55 55),(R (R Z2881 u55 55) u64 64)⟩,⟨(R Z350 u103 103),Z1214,(R u98 Z2157 98),Z3319⟩,⟨Z603,Z1410,Z2330,Z3633⟩,⟨Z784,Z1781,Z2604,Z3837⟩⟩,⟨⟨⟨Z185,Z4044,Z185,Z185⟩,Z1059,Z2031,Z2948⟩,⟨Z402,(R Z1259 u17 17),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3446⟩,⟨Z628,Z1452,Z2364,Z3706⟩,⟨Z821,(R u98 Z1836 98),Z2656,Z3876⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z4073 u32 32) u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u82 Z1107 82),Z2080,(R (R Z3016 u114 114) u126 126)⟩,⟨Z486,(R u18 Z1299 18),Z2250,Z3495⟩,⟨Z713,(R u62 Z1509 62),(R u63 Z2401 63),Z3759⟩,⟨(R Z938 u17 17),Z1887,Z2700,Z3907⟩⟩,⟨⟨⟨Z314,Z4137,Z314,Z314⟩,Z1161,(R Z2112 u97 97),Z3117⟩,⟨Z524,Z1349,Z2281,Z3547⟩,⟨Z738,(R u34 Z1723 34),(R u128 Z2478 128),Z3800⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),(R u62 Z2761 62),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3977,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,(R u39 Z2015 39),(R u128 Z2900 128)⟩,⟨Z357,Z1227,Z2170,Z3327⟩,⟨Z609,Z1423,(R u62 Z2335 62),Z3641⟩,⟨Z795,Z1799,(R (R Z2620 u55 55) u59 59),Z3848⟩⟩,⟨⟨⟨Z194,(R (R Z4050 u32 32) u96 96),Z194,Z194⟩,Z1069,Z2056,(R (R Z2961 u123 123) u125 125)⟩,⟨Z406,Z1265,Z2226,Z3463⟩,⟨Z633,(R Z1469 u61 61),(R Z2378 u126 126),Z3721⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),(R Z2671 u50 50),Z3881⟩⟩,⟨⟨⟨Z276,(R (R Z4077 u32 32) u96 96),Z276,Z276⟩,(R u82 Z1114 82),(R Z2088 u33 33),Z3086⟩,⟨Z497,(R u82 Z1319 82),Z2255,Z3505⟩,⟨(R Z718 u77 77),Z1532,Z2448,Z3764⟩,⟨Z949,(R (R Z1900 u97 97) u103 103),(R (R Z2722 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4155,(R u39 Z318 39),(R u39 Z318 39)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z530,(R Z1366 u59 59),(R Z2297 u61 61),Z3575⟩,⟨Z749,(R u98 Z1739 98),Z2488,Z3808⟩,⟨(R u18 Z983 18),(R u98 Z1944 98),(R u62 Z2773 62),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3956,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),(R u39 Z1959 39),Z2795⟩,⟨Z331,Z1189,(R u34 Z2134 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z571,(R (R Z1391 u75 75) u123 123),(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1754,Z2525,Z3827⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4024,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1044 u17 17),(R u39 Z2020 39),Z2922⟩,⟨Z384,Z1239,(R Z2191 u59 59),Z3339⟩,⟨(R Z615 u75 75),Z1436,(R u62 Z2345 62),Z3680⟩,⟨Z807,(R u34 Z1811 34),(R (R Z2645 u119 119) u123 123),Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4060,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1077 18),(R Z2062 u103 103),(R u62 Z2971 62)⟩,⟨(R u1 Z423 1),Z1277,Z2233,Z3470⟩,⟨Z671,(R (R Z1494 u77 77) u95 95),(R u63 Z2388 63),Z3735⟩,⟨Z922,Z1860,Z2682,Z3886⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4124,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1126,Z2096,(R (R Z3094 u59 59) u64 64)⟩,⟨Z513,(R u82 Z1329 82),Z2262,Z3531⟩,⟨Z723,(R u63 Z1566 63),(R Z2459 u64 64),Z3774⟩,⟨Z960,(R u34 Z1910 34),Z2745,Z3924⟩⟩⟩,⟨⟨⟨⟨Z88,Z3965,Z88,Z88⟩,(R u82 Z1010 82),(R (R u39 Z1979 39) u55 55),Z2859⟩,⟨Z343,(R Z1203 u32 32),(R u98 Z2151 98),(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨Z585,Z1398,(R (R Z2327 u77 77) u125 125),Z3613⟩,⟨Z779,Z1766,Z2594,Z3832⟩⟩,⟨⟨⟨Z175,Z4039,Z175,Z175⟩,Z1053,Z2027,(R (R Z2935 u59 59) u61 61)⟩,⟨Z396,Z1251,(R (R Z2217 u111 111) u123 123),Z3430⟩,⟨Z622,(R Z1445 u96 96),Z2357,Z3686⟩,⟨Z814,(R u98 Z1827 98),Z2653,Z3873⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4068 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),Z2070,(R Z2989 u50 50)⟩,⟨(R u65 Z441 65),(R Z1286 u81 81),Z2242,Z3488⟩,⟨Z681,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u63 (R u39 Z2396 39) 63),Z3749⟩,⟨Z935,Z1872,(R Z2696 u114 114),Z3901⟩⟩,⟨⟨⟨Z308,Z4131,Z308,Z308⟩,(R Z1153 u55 55),Z2103,(R u128 Z3114 128)⟩,⟨Z519,Z1341,Z2270,Z3542⟩,⟨Z729,(R u63 Z1572 63),Z2474,Z3793⟩,⟨(R Z964 u81 81),(R u34 Z1922 34),(R (R Z2752 u119 119) u125 125),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3972,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z2011,(R (R Z2883 u55 55) u64 64)⟩,⟨(R Z351 u103 103),Z1215,(R u98 Z2158 98),Z3321⟩,⟨Z604,Z1414,Z2331,Z3635⟩,⟨Z786,Z1792,(R (R Z2615 u55 55) u59 59),Z3839⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4045,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1063,Z2052,Z2958⟩,⟨Z403,(R Z1260 u17 17),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3449⟩,⟨Z630,Z1453,Z2368,Z3716⟩,⟨(R Z827 u96 96),(R u98 Z1837 98),Z2664,Z3877⟩⟩,⟨⟨⟨Z249,(R (R Z4074 u32 32) u96 96),Z249,Z249⟩,(R u82 Z1108 82),Z2083,(R (R Z3017 u114 114) u126 126)⟩,⟨Z488,(R u18 Z1303 18),Z2252,Z3496⟩,⟨Z715,(R u62 Z1510 62),(R u63 (R u39 Z2402 39) 63),Z3760⟩,⟨(R Z940 u17 17),Z1888,Z2706,Z3908⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4139,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1167,(R Z2114 u97 97),(R Z3121 u123 123)⟩,⟨Z525,Z1355,Z2283,Z3553⟩,⟨Z741,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2479,Z3801⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),(R u62 Z2762 62),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3978,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,(R u39 Z2016 39),(R u128 Z2902 128)⟩,⟨Z362,(R Z1230 u96 96),Z2172,Z3328⟩,⟨Z610,Z1424,(R u62 Z2337 62),Z3651⟩,⟨(R Z798 u32 32),(R u34 Z1800 34),Z2630,Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1070 u81 81),Z2057,(R (R Z2964 u123 123) u125 125)⟩,⟨(R u1 Z411 1),Z1267,Z2228,Z3464⟩,⟨Z634,(R Z1470 u61 61),(R Z2379 u126 126),Z3722⟩,⟨(R u82 Z907 82),Z1850,(R Z2673 u50 50),Z3882⟩⟩,⟨⟨⟨Z283,Z4114,Z283,Z283⟩,(R u82 Z1115 82),(R Z2089 u33 33),Z3087⟩,⟨Z498,(R u82 Z1322 82),Z2256,Z3506⟩,⟨(R Z719 u77 77),Z1534,Z2450,Z3765⟩,⟨Z950,(R (R Z1901 u97 97) u103 103),(R (R Z2724 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4156,(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z531,(R Z1367 u59 59),(R Z2299 u61 61),Z3578⟩,⟨Z750,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2499,Z3813⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),(R Z2776 u50 50),(R (R Z3946 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1007 82),(R u39 Z1962 39),(R (R Z2801 u114 114) u126 126)⟩,⟨Z332,Z1192,(R u34 Z2135 34),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z573,(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2324 u77 77) u111 111),Z3591⟩,⟨(R (R (R (R Z776 u75 75) u77 77) u95 95) u111 111),(R u39 Z1763 39),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3828⟩⟩,⟨⟨⟨Z172,Z4028,Z172,Z172⟩,(R Z1048 u17 17),(R u39 Z2021 39),Z2932⟩,⟨Z386,Z1242,(R Z2193 u59 59),Z3341⟩,⟨(R Z616 u75 75),Z1440,(R u62 Z2348 62),Z3682⟩,⟨Z808,(R u34 Z1812 34),(R (R Z2646 u119 119) u123 123),Z3864⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4061,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1081 18),Z2064,(R u62 Z2972 62)⟩,⟨(R u1 Z424 1),Z1280,Z2235,Z3471⟩,⟨Z674,(R (R Z1495 u95 95) u125 125),(R u63 (R u39 Z2390 39) 63),Z3737⟩,⟨Z924,(R u39 Z1866 39),Z2683,Z3895⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4127,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,Z2097,(R (R Z3096 u59 59) u64 64)⟩,⟨Z516,(R u82 Z1331 82),Z2265,Z3536⟩,⟨Z724,(R u63 Z1568 63),(R Z2460 u64 64),Z3786⟩,⟨Z961,(R u34 Z1911 34),(R (R Z2747 u119 119) u125 125),(R (R Z3925 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3966 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R (R u39 Z1982 39) u55 55),Z2872⟩,⟨(R Z348 u103 103),Z1211,(R u98 Z2152 98),Z3317⟩,⟨Z588,Z1403,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3620⟩,⟨Z781,(R Z1770 u33 33),Z2597,Z3833⟩⟩,⟨⟨⟨Z176,Z4040,Z176,Z176⟩,Z1057,Z2028,(R (R Z2938 u59 59) u61 61)⟩,⟨Z400,Z1254,(R (R Z2218 u75 75) u111 111),Z3439⟩,⟨Z624,(R Z1446 u96 96),Z2359,Z3688⟩,⟨Z816,(R u98 Z1828 98),Z2654,Z3874⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4069 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1100,Z2076,Z2994⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),Z2243,Z3489⟩,⟨Z687,Z1500,(R u63 Z2398 63),Z3756⟩,⟨Z936,(R Z1877 u33 33),(R Z2697 u114 114),Z3902⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4135,(R u39 Z309 39),(R u39 Z309 39)⟩,(R Z1154 u55 55),Z2106,(R u128 Z3115 128)⟩,⟨Z521,Z1343,Z2275,Z3543⟩,⟨Z735,(R u63 Z1573 63),Z2476,Z3794⟩,⟨(R Z966 u81 81),(R u98 Z1932 98),Z2753,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3975,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R u39 Z2013 39),(R (R Z2884 u55 55) u64 64)⟩,⟨(R Z352 u103 103),Z1218,(R u98 Z2160 98),Z3323⟩,⟨Z606,(R Z1415 u32 32),(R u62 Z2332 62),Z3637⟩,⟨Z790,(R (R Z1794 u97 97) u103 103),(R (R Z2616 u55 55) u59 59),Z3840⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4046,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1064,Z2053,(R (R Z2959 u123 123) u125 125)⟩,⟨Z404,Z1262,Z2223,Z3460⟩,⟨Z631,Z1455,Z2370,Z3718⟩,⟨(R Z829 u96 96),(R u98 Z1839 98),Z2665,Z3878⟩⟩,⟨⟨⟨Z261,(R (R Z4075 u32 32) u96 96),Z261,Z261⟩,(R u82 Z1109 82),(R Z2085 u33 33),Z3071⟩,⟨Z489,(R u18 Z1306 18),Z2253,Z3498⟩,⟨Z716,(R u62 Z1519 62),Z2435,Z3762⟩,⟨(R Z941 u17 17),Z1898,Z2710,Z3909⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4153,(R u39 Z316 39),(R u39 Z316 39)⟩,(R Z1176 u95 95),(R Z2115 u97 97),(R u62 Z3195 62)⟩,⟨Z528,(R Z1363 u59 59),Z2285,Z3559⟩,⟨Z747,(R u98 Z1735 98),(R u128 Z2480 128),Z3803⟩,⟨(R u18 Z974 18),(R u98 Z1942 98),(R u62 Z2767 62),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3979,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u39 Z2017 39),(R u128 Z2903 128)⟩,⟨Z373,(R Z1234 u96 96),Z2174,Z3333⟩,⟨(R Z612 u75 75),Z1428,(R u62 Z2339 62),Z3661⟩,⟨(R Z803 u32 32),(R u34 Z1801 34),Z2636,Z3858⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4055,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1072 u81 81),(R Z2059 u103 103),Z2965⟩,⟨(R u1 Z417 1),Z1268,Z2229,Z3465⟩,⟨Z639,(R Z1471 u61 61),(R Z2380 u126 126),Z3724⟩,⟨(R u82 Z910 82),Z1852,Z2679,Z3883⟩⟩,⟨⟨⟨Z287,Z4115,Z287,Z287⟩,(R u82 Z1119 82),Z2091,Z3091⟩,⟨(R Z509 u66 66),(R u82 Z1323 82),Z2257,Z3517⟩,⟨(R Z720 u77 77),(R (R Z1548 u96 96) u126 126),Z2453,Z3769⟩,⟨Z951,(R (R Z1904 u97 97) u103 103),(R (R Z2726 u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4158,(R u39 Z320 39),(R u39 Z320 39)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z532,Z1369,(R Z2300 u61 61),Z3579⟩,⟨(R (R (R Z772 u75 75) u77 77) u111 111),Z1746,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3816⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z2782,Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
