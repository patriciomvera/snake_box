import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2084754 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 100617327796375) (lf 68725987057749) (lf 3408215)) (node (lf 118209782145171) (lf 68723570810909) (lf 132506789404841) (lf 126454038577176)) (node (lf 56628540203047) (lf 129206509478091) (lf 134156727894194) (lf 123158187999296)) (node (lf 97318524510351) (lf 48934106587207) (lf 8658034753) (lf 97318524510351))) (node (node (lf 5033385995) (lf 66524816023593) (lf 139103322218653) (lf 3490145)) (node (lf 972878685320454292) (lf 139100905971869) (lf 1630362445917274154) (lf 133051376877596)) (node (lf 1384489) (lf 15906480331) (lf 139104664576181) (lf 119861129461846)) (node (lf 1080969475564880044) (lf 53332287348821) (lf 3162395) (lf 1080969475564880044))) (node (node (lf 95667109314694) (lf 136902151184553) (lf 15101304993) (lf 3482023)) (node (lf 981886983818403986) (lf 106115489988768) (lf 132507057873101) (lf 113261375242286)) (node (lf 58827831861259) (lf 7584096333) (lf 13872528070709319761976) (lf 128657893703776)) (node (lf 133603213631667) (lf 136904298930377) (lf 3359031) (lf 133603213631667))) (node (node (lf 1220629) (lf 846779546229620890) (lf 1612345848116297766) (lf 3359103)) (node (lf 106113677893785) (lf 127007486173319) (lf 132506990739632) (lf 131953610063926)) (node (lf 11879686315) (lf 1089988771796639890) (lf 139104664527069) (lf 138554572243056)) (node (lf 12416622741) (lf 14832853147) (lf 3473729) (lf 12416622741)))) (node (node (node (lf 9799024774) (lf 100617260679318) (lf 68725987057693) (lf 3539287)) (node (lf 963870386017198214) (lf 106115557187741) (lf 136905372803241) (lf 136349643374616)) (node (lf 127005338443943) (lf 129206509461643) (lf 2007157) (lf 133053792796736)) (node (lf 96768768688294) (lf 1540279456911474710) (lf 3162371) (lf 96768768688294))) (node (node (lf 13624254603) (lf 101717107974297) (lf 8265136760400524181660) (lf 3309923)) (node (lf 50031738707987) (lf 9298023808193998979228) (lf 129207851638955) (lf 1523770)) (node (lf 15637749927) (lf 1062970472097464460) (lf 136905641074869) (lf 131955757547606)) (node (lf 32439284441139) (lf 53332287348761) (lf 3490077) (lf 32439284441139))) (node (node (lf 5570224147) (lf 9150449853405433594024) (lf 1859683) (lf 3539315)) (node (lf 10478164998020038606868) (lf 1745097) (lf 130307900154029) (lf 126455514972206)) (node (lf 102815948431499) (lf 50033618231379) (lf 136904835801273) (lf 138553498501216)) (node (lf 1089973376620331187) (lf 9150593986187843240136) (lf 3506487) (lf 1089973376620331187))) (node (node (lf 117108525703317) (lf 846779546229620890) (lf 128108608643239) (lf 3473791)) (node (lf 105563922071704) (lf 1035945575462789254) (lf 132506990739632) (lf 113262180548666)) (node (lf 12685025453) (lf 7852499029) (lf 139104597410012) (lf 12685025453)) (node (lf 16443154581) (lf 14698569931) (lf 3178821) (lf 16443154581)))) (node (node (node (lf 13355835527) (lf 35737953558569) (lf 139103322218715) (lf 3490139)) (node (lf 119307817394327) (lf 103916399599773) (lf 1080992019110232232) (lf 102265050841116)) (node (lf 100617059360903) (lf 1053955576194228362) (lf 68727329415221) (lf 119860592590926)) (node (lf 106114751783085) (lf 119311441748167) (lf 3326211) (lf 106114751783085))) (node (node (lf 11476885643) (lf 136902151184567) (lf 1843407) (lf 3342697)) (node (lf 102814874558611) (lf 175930450911292) (lf 1062978719843958954) (lf 1785946)) (node (lf 1044936280432255142) (lf 113813078204559) (lf 1135041812513849524) (lf 123159932829786)) (node (lf 11289920813158069854226) (lf 136903762043093) (lf 3326245) (lf 11289920813158069854226))) (node (node (lf 12013707411) (lf 33539064487963) (lf 133606435250403) (lf 3375481)) (node (lf 121506840682645) (lf 56630687948871) (lf 139104127393965) (lf 138550143057966)) (node (lf 129205167055019) (lf 12470512453668838203410) (lf 136904768684216) (lf 136354877866086)) (node (lf 7852171315) (lf 1794139) (lf 3440955) (lf 7852171315))) (node (node (lf 47830433718291) (lf 35738222026797) (lf 127558852591782) (lf 1245208)) (node (lf 160532187676712) (lf 15638143177) (lf 1666395641519816786) (lf 126456320278586)) (node (lf 15906218125) (lf 14295916693) (lf 1139544861982818492) (lf 15906218125)) (node (lf 31339772796951) (lf 1810525) (lf 3162439) (lf 31339772796951)))) (node (node (node (lf 891803995751956615) (lf 66524279136281) (lf 139103322218709) (lf 3375457)) (node (lf 972865490711134356) (lf 139101174472885) (lf 59930565173323) (lf 119857237147676)) (node (lf 819750800968704134) (lf 630859) (lf 139104933028083) (lf 131955220676686)) (node (lf 132504104607919) (lf 14430134423) (lf 3482023) (lf 132504104607919))) (node (node (lf 112710479093899) (lf 106115288703129) (lf 123159933796558) (lf 3285391)) (node (lf 120409073885339) (lf 106115557105825) (lf 68727060930637) (lf 1966192)) (node (lf 58827831877675) (lf 7583948877) (lf 66528305946681) (lf 133055537627226)) (node (lf 102816485367955) (lf 136903762043033) (lf 3457327) (lf 102816485367955))) (node (node (lf 14161207443) (lf 1414162721943142426) (lf 1892455) (lf 3187075)) (node (lf 8117414157133615939732) (lf 113812943986823) (lf 1974385) (lf 119858981978166)) (node (lf 1053937981860438154) (lf 133605361377491) (lf 14020102025498824900700) (lf 136355146301546)) (node (lf 12685058227) (lf 1558296054712582170) (lf 3350935) (lf 12685058227))) (node (node (lf 47832446984199) (lf 68723839311925) (lf 66528037642281) (lf 113259898847256)) (node (lf 12081004712) (lf 58829979639883) (lf 134706483716275) (lf 138550948364346)) (node (lf 20267261994) (lf 16443482325) (lf 8658067553) (lf 20267261994)) (node (lf 1396146674501730326) (lf 53332555816989) (lf 3490127) (lf 1396146674501730326))))) (node (node (node (node (lf 1138823) (lf 101167352135846) (lf 53332555767837) (lf 3424599)) (node (lf 118209782145159) (lf 68723570745373) (lf 136904835915977) (lf 128653061865496)) (node (lf 56628003266567) (lf 113813212455051) (lf 134156727763122) (lf 126456722931776)) (node (lf 97318524477583) (lf 48934106587159) (lf 8657969249) (lf 97318524477583))) (node (node (lf 9597722763) (lf 66524816023577) (lf 139103053717661) (lf 3514795)) (node (lf 1269787) (lf 139100905906333) (lf 1630361895557480490) (lf 138548935098396)) (node (lf 7046897705) (lf 13758980237) (lf 134706483601589) (lf 123159664394326)) (node (lf 1080969475564880040) (lf 66526426882133) (lf 3244315) (lf 1080969475564880040))) (node (node (lf 113259295359110) (lf 136902151184537) (lf 15101272225) (lf 3391859)) (node (lf 981886983818403978) (lf 106115221553312) (lf 132507057873069) (lf 117659421818926)) (node (lf 102816082665643) (lf 794701) (lf 136905641238745) (lf 131956428636256)) (node (lf 133602945163411) (lf 123709622395033) (lf 3408183) (lf 133602945163411))) (node (node (lf 86321931657363) (lf 103366643826858) (lf 1612345848116068390) (lf 3383707)) (node (lf 123705863938201) (lf 127008023044231) (lf 132506990739632) (lf 136351656640566)) (node (lf 12684992683) (lf 1089990970954113170) (lf 139104664527037) (lf 138555109113976)) (node (lf 16443187381) (lf 121510733439179) (lf 3506497) (lf 16443187381)))) (node (node (node (lf 4764917767) (lf 1515577) (lf 105181121531399715324264476) (lf 3359067)) (node (lf 963870385950048390) (lf 139101174472891) (lf 132506789159081) (lf 138548666662936)) (node (lf 100616656707719) (lf 129207314768011) (lf 68727597867123) (lf 136352327729216)) (node (lf 96768768688270) (lf 1540279456911376406) (lf 3187075) (lf 96768768688270))) (node (node (lf 10403045515) (lf 136901614297269) (lf 9298154428528259072156) (lf 3424615)) (node (lf 50031738707979) (lf 1581121) (lf 129758144512202) (lf 1572928)) (node (lf 12416589993) (lf 1695823) (lf 139104664330421) (lf 133055269191766)) (node (lf 32439284424723) (lf 66526426882073) (lf 3522845) (lf 32439284424723))) (node (node (lf 5570256915) (lf 9150418326558640242840) (lf 63229100089443) (lf 3277173)) (node (lf 1279072875734867994) (lf 1745101) (lf 139104396091597) (lf 131953073193006)) (node (lf 129205167038635) (lf 63228026216531) (lf 136905574121688) (lf 128658296356966)) (node (lf 1089971177462849682) (lf 8265118743802991411352) (lf 3522871) (lf 1089971177462849682))) (node (node (lf 954862087250813074) (lf 102816283967642) (lf 128108608413863) (lf 3506559)) (node (lf 123156108116120) (lf 1035945575865442438) (lf 1990771) (lf 117660227125306)) (node (lf 11879686285) (lf 14564368595) (lf 139104597409980) (lf 11879686285)) (node (lf 9002857885867424759956) (lf 14698569883) (lf 3260741) (lf 9002857885867424759956)))) (node (node (node (lf 11208417415) (lf 35737953558553) (lf 139103053766869) (lf 3539291)) (node (lf 119307817394325) (lf 139100906021037) (lf 1117020816129196200) (lf 105563585773596)) (node (lf 127005875364007) (lf 1053962173263995018) (lf 13724918087124272185396) (lf 123159127523406)) (node (lf 132503030849709) (lf 14564384919) (lf 3350935) (lf 132503030849709))) (node (node (lf 13624369291) (lf 101717107875993) (lf 1794263) (lf 3391851)) (node (lf 120407060603027) (lf 175930450911288) (lf 129207784521898) (lf 1835104)) (node (lf 1400875) (lf 13893197967) (lf 1135043461982617780) (lf 126458467762266)) (node (lf 102816619602099) (lf 136904298930391) (lf 3359023) (lf 102816619602099))) (node (node (lf 14161191059) (lf 1414163272303001642) (lf 15705358563) (lf 3408249)) (node (lf 121508719763613) (lf 47834057990151) (lf 1080994218401956012) (lf 102266795671606)) (node (lf 129204361715851) (lf 133605092925651) (lf 1121530463204868280) (lf 138553901154406)) (node (lf 7852204085) (lf 51133398212635) (lf 3473723) (lf 7852204085))) (node (node (lf 47830433718279) (lf 35738222026781) (lf 127008761233574) (lf 100065759117336)) (node (lf 1417385) (lf 127557845983430) (lf 1666395641519816754) (lf 128655343566906)) (node (lf 8707709976289488486540) (lf 14832836821) (lf 3129472) (lf 8707709976289488486540)) (node (lf 30239992635415) (lf 53332555817045) (lf 3162443) (lf 30239992635415)))) (node (node (node (lf 204807) (lf 35737953542169) (lf 123709890928797) (lf 3408225)) (node (lf 7969822190145161576596) (lf 106115557073053) (lf 59930564976683) (lf 123155772080156)) (node (lf 1035927981531660455) (lf 7315497035) (lf 136905641320661) (lf 133054732320846)) (node (lf 132504104607917) (lf 14430036119) (lf 3514795) (lf 132504104607917))) (node (node (lf 112161729912970) (lf 136902151184565) (lf 1843297) (lf 3375473)) (node (lf 120409073868947) (lf 106115288670369) (lf 68727060930605) (lf 1982578)) (node (lf 32438747488267) (lf 7584096335) (lf 13872528070710125199448) (lf 136354072559706)) (node (lf 133603213615283) (lf 136904298930389) (lf 3506479) (lf 133603213615283))) (node (node (lf 12013756563) (lf 103916399648939) (lf 57731273252903) (lf 3375485)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 1657395039200706664) (lf 123157516910646)) (node (lf 1053944578930204810) (lf 133605092909203) (lf 14020102025498824900668) (lf 138554169589866)) (node (lf 12148170901) (lf 1558295504352788506) (lf 3375425) (lf 12148170901))) (node (node (lf 100615582834835) (lf 35738221912093) (lf 1621361844068098088) (lf 117657945423896)) (node (lf 1368103) (lf 50033081278475) (lf 134706483585203) (lf 113262583201856)) (node (lf 20267261990) (lf 14832803989) (lf 8658067521) (lf 20267261990)) (node (lf 1396146124410372118) (lf 68725718605909) (lf 3539279) (lf 1396146124410372118))))) (node (node (node (node (lf 1204359) (lf 101167352135830) (lf 68725987057741) (lf 3473751)) (node (lf 963853893275631750) (lf 106115557187765) (lf 136904835915945) (lf 131951596797976)) (node (lf 100617059377319) (lf 129207314784459) (lf 1099011914909499570) (lf 128655746220096)) (node (lf 96218744414351) (lf 47834326425623) (lf 8657969217) (lf 96218744414351))) (node (node (lf 10403029131) (lf 66524279021593) (lf 139103053652125) (lf 3539297)) (node (lf 50029725442059) (lf 9298023808194401697964) (lf 130307900334251) (lf 1425454)) (node (lf 11879653543) (lf 15906611405) (lf 139104933028053) (lf 126458199326806)) (node (lf 1080969475564863656) (lf 48934106603545) (lf 3375389) (lf 1080969475564863656))) (node (node (lf 113261375774858) (lf 136901614182553) (lf 123709890961569) (lf 3424627)) (node (lf 981886983751221386) (lf 21743960140) (lf 139104127639757) (lf 119858445107246)) (node (lf 96218878664843) (lf 925793) (lf 136905641238713) (lf 133055940280416)) (node (lf 133603213598867) (lf 136904298930329) (lf 3424567) (lf 133603213598867))) (node (node (lf 99516071190675) (lf 103366643826842) (lf 1612345298024710182) (lf 3408255)) (node (lf 123708011454621) (lf 1035945575865450695) (lf 16175169712) (lf 138550679928886)) (node (lf 11611234445) (lf 1744981) (lf 139104664395965) (lf 11611234445)) (node (lf 12685058197) (lf 121510733439131) (lf 3522881) (lf 12685058197)))) (node (node (node (lf 10134610055) (lf 35737953558581) (lf 123709890978005) (lf 3391835)) (node (lf 88520954929301) (lf 103916399665309) (lf 136904835670185) (lf 1277980)) (node (lf 127005875314855) (lf 1053962173398221003) (lf 66528306159701) (lf 138551351017536)) (node (lf 96768768655502) (lf 1540278906820018198) (lf 3227907) (lf 96768768655502))) (node (node (lf 11476787339) (lf 106115288719529) (lf 1843419) (lf 3457383)) (node (lf 10404224881745549475850) (lf 1441222253865304120) (lf 129758144512170) (lf 1687630)) (node (lf 15637815465) (lf 5302214727) (lf 1135043461982863540) (lf 136353804124246)) (node (lf 63225878470707) (lf 53332287332377) (lf 3178789) (lf 63225878470707))) (node (node (lf 10134659219) (lf 9150449853405299277976) (lf 194620672491619) (lf 3309941)) (node (lf 121506840682651) (lf 14228750536) (lf 139104396091565) (lf 133052584837166)) (node (lf 129204227498123) (lf 50033618214931) (lf 136905574121656) (lf 131956831289446)) (node (lf 1089973376486105234) (lf 9150593986187843240088) (lf 3359035) (lf 1089973376486105234))) (node (node (lf 954862087519248530) (lf 1548349) (lf 127558852821190) (lf 3539327)) (node (lf 123158188531868) (lf 14564270279) (lf 64329148424243) (lf 119859250413626)) (node (lf 15906250925) (lf 14832804051) (lf 139104597278908) (lf 15906250925)) (node (lf 1499191) (lf 14698504347) (lf 3293509) (lf 1499191)))) (node (node (node (lf 13355901063) (lf 66524816023607) (lf 139103053766861) (lf 3178845)) (node (lf 119309428007061) (lf 139100906021021) (lf 1117024664621220008) (lf 113260167282716)) (node (lf 127005338427527) (lf 1053962173398212746) (lf 13724936101522781667380) (lf 126457662455886)) (node (lf 106114751783081) (lf 119311441649815) (lf 3416479) (lf 106114751783081))) (node (node (lf 13624500363) (lf 136901614297257) (lf 1794255) (lf 3457387)) (node (lf 102814874558603) (lf 106115557171377) (lf 1941613) (lf 1884262)) (node (lf 32438747504683) (lf 13893165199) (lf 2039929) (lf 128657491050586)) (node (lf 100617462112403) (lf 123709622509721) (lf 3408175) (lf 100617462112403))) (node (node (lf 10403111059) (lf 1414163272303001626) (lf 16242229475) (lf 3424633)) (node (lf 6936696433977169445004) (lf 1468229558850871302) (lf 1135037413930401964) (lf 105565330604086)) (node (lf 129205167022219) (lf 133605361361107) (lf 2072701) (lf 131957099724906)) (node (lf 7852236853) (lf 1558296054712647754) (lf 3506491) (lf 7852236853))) (node (node (lf 47832447000599) (lf 68723839311931) (lf 1908841) (lf 102264782405656)) (node (lf 1482921) (lf 1663051) (lf 1666395641519685682) (lf 131953878499386)) (node (lf 1433647) (lf 16443449557) (lf 8658067577) (lf 1433647)) (node (lf 1396146674501828646) (lf 53332555817037) (lf 3440975) (lf 1396146674501828646)))) (node (node (node (lf 1138699) (lf 66524816023605) (lf 139103322218701) (lf 3440993)) (node (lf 972878684850667668) (lf 139101174472877) (lf 1630362445917470794) (lf 126454307012636)) (node (lf 1035923583082487942) (lf 761933) (lf 136905641320629) (lf 136353267253326)) (node (lf 132504104607913) (lf 972895731106496662) (lf 3547567) (lf 132504104607913))) (node (node (lf 113811198697611) (lf 136901614280857) (lf 1585337444088905816) (lf 3441009)) (node (lf 120409073868939) (lf 106115490054320) (lf 13429788193594314162220) (lf 2031736)) (node (lf 58827831894059) (lf 794703) (lf 13872528070710125199416) (lf 138553095848026)) (node (lf 133602810945683) (lf 123709622493337) (lf 3522863) (lf 133602810945683))) (node (node (lf 14161240211) (lf 103916399648923) (lf 56631493189671) (lf 3391869)) (node (lf 8117414155484147122316) (lf 127007083520135) (lf 132507057856689) (lf 126456051843126)) (node (lf 1053944579064422538) (lf 133605361344659) (lf 14020102025498824769596) (lf 133057014022256)) (node (lf 16443154611) (lf 14832853203) (lf 3408193) (lf 16443154611))) (node (node (lf 100615582834823) (lf 68723839311917) (lf 136905372803303) (lf 119856968712216)) (node (lf 56628003282983) (lf 12175328513094859710474) (lf 133605898215603) (lf 117660629778496)) (node (lf 166029410254886) (lf 16443416725) (lf 8658034801) (lf 166029410254886)) (node (lf 101717107957927) (lf 68725718605901) (lf 3162451) (lf 101717107957927))))) (node (node (node (node (lf 1204363) (lf 101167352037526) (lf 53332555702301) (lf 3490135)) (node (lf 963870386017198226) (lf 106115557187757) (lf 136905372803273) (lf 133051108442136)) (node (lf 96218610196615) (lf 129206375243915) (lf 133605831098546) (lf 131954281152576)) (node (lf 792729753094504590) (lf 1540279456911474758) (lf 8657838145) (lf 792729753094504590))) (node (node (lf 11476770955) (lf 106115288719541) (lf 9298167940976811344076) (lf 3162467)) (node (lf 50031738724379) (lf 9298010295745849426076) (lf 130307900137643) (lf 1490998)) (node (lf 12416524455) (lf 15906480269) (lf 139104933028021) (lf 128657222615126)) (node (lf 1466419) (lf 66526963769431) (lf 3391773) (lf 1466419))) (node (node (lf 113261375774854) (lf 7084382990303170461848) (lf 123709823844512) (lf 3506547)) (node (lf 1286173) (lf 1679561) (lf 139104127639725) (lf 123156980039726)) (node (lf 129204361732267) (lf 1728595) (lf 136905641107641) (lf 136354475212896)) (node (lf 837769598330101906) (lf 136903761928345) (lf 3473719) (lf 837769598330101906))) (node (node (lf 99516339658901) (lf 103366643761306) (lf 128108608643271) (lf 3441023)) (node (lf 123708011454617) (lf 963883583378350214) (lf 16175136944) (lf 105565599039546)) (node (lf 15906218155) (lf 7852466261) (lf 139104127525053) (lf 15906218155)) (node (lf 16443220149) (lf 121510733373595) (lf 3547567) (lf 16443220149)))) (node (node (node (lf 11208351879) (lf 31339772813337) (lf 123709890977997) (lf 3440987)) (node (lf 119307280507029) (lf 139100906021045) (lf 1117024664621465768) (lf 100066027552796)) (node (lf 127004935774343) (lf 981897982156300426) (lf 68727329415253) (lf 117661569302606)) (node (lf 96218677297294) (lf 14564384979) (lf 3293443) (lf 96218677297294))) (node (node (lf 13624270987) (lf 106115288719513) (lf 1843415) (lf 3506535)) (node (lf 10404368996933625331722) (lf 1441222253865304120) (lf 129758144315562) (lf 1753174)) (node (lf 15637881001) (lf 183623744045126) (lf 1117027414004367540) (lf 138552827412566)) (node (lf 63225610002451) (lf 66526963769369) (lf 3309861) (lf 63225610002451))) (node (node (lf 10403094675) (lf 1531963) (lf 194621209362531) (lf 3252619)) (node (lf 121506572230805) (lf 1630279) (lf 132507057627309) (lf 136351119769646)) (node (lf 102816082649227) (lf 63227757748243) (lf 136905573990584) (lf 133056342933606)) (node (lf 1482805) (lf 9150593986187843141784) (lf 3391803) (lf 1482805))) (node (node (lf 1237015) (lf 35738222026805) (lf 127558852821158) (lf 85772107743256)) (node (lf 123158188531864) (lf 15638012103) (lf 63228563054643) (lf 123157785346106)) (node (lf 15906349229) (lf 16443416787) (lf 139104060407996) (lf 15906349229)) (node (lf 31339772796967) (lf 990912328639266970) (lf 3342661) (lf 31339772796967)))) (node (node (node (lf 13356032135) (lf 31339772715033) (lf 139103053766813) (lf 3318163)) (node (lf 828750302635278484) (lf 106115557138589) (lf 1925227) (lf 117658213859356)) (node (lf 127005875298439) (lf 1679437) (lf 13724936103172250435636) (lf 128656685744206)) (node (lf 132503030849705) (lf 14430134471) (lf 3449251) (lf 132503030849705))) (node (node (lf 95118293049483) (lf 136901614297241) (lf 1761487) (lf 3342701)) (node (lf 120407060603019) (lf 106115557171361) (lf 68727060930667) (lf 1917034)) (node (lf 58827026571307) (lf 113813011087502) (lf 66528306077753) (lf 131956025983066)) (node (lf 133602945179827) (lf 136903762043081) (lf 3440943) (lf 133602945179827))) (node (node (lf 12013723795) (lf 1414163272302936090) (lf 16242262243) (lf 3449251)) (node (lf 8117288054694580748428) (lf 127007486189767) (lf 1135039063399170220) (lf 113261912113206)) (node (lf 837765199746654346) (lf 133604958691475) (lf 68727329366109) (lf 133056611369066)) (node (lf 12416622771) (lf 1558296054712647706) (lf 3522875) (lf 12416622771))) (node (node (lf 47832446984211) (lf 68723570860061) (lf 66528037642343) (lf 105563317338136)) (node (lf 1482925) (lf 50033081294923) (lf 1666395090623021106) (lf 136351925076026)) (node (lf 166029410254886) (lf 14564368533) (lf 8658067569) (lf 166029410254886)) (node (lf 1396146674501828630) (lf 68725987057755) (lf 3457359) (lf 1396146674501828630)))) (node (node (node (lf 2885902347) (lf 35737953443865) (lf 123709890863261) (lf 3473761)) (node (lf 972878685320454294) (lf 139101174472861) (lf 1630362445917470762) (lf 131951865233436)) (node (lf 1035927981128999046) (lf 14832738507) (lf 139104664576213) (lf 138552290541646)) (node (lf 1080961229026328744) (lf 1777753) (lf 3383707) (lf 1080961229026328744))) (node (node (lf 113811198697607) (lf 106115288604825) (lf 15101305049) (lf 3457393)) (node (lf 981870491076804746) (lf 106115490054304) (lf 139104396091627) (lf 2064508)) (node (lf 58827026554891) (lf 925775) (lf 13872528070710125068344) (lf 126458870415456)) (node (lf 102816619585683) (lf 136903762026649) (lf 3162419) (lf 102816619585683))) (node (node (lf 14161436819) (lf 102816351084699) (lf 1612345848116297798) (lf 3416479)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 16175169768) (lf 128655075131446)) (node (lf 1417261) (lf 981902380739747986) (lf 14020102025498287898684) (lf 136355548954736)) (node (lf 12685090997) (lf 14832853195) (lf 3440961) (lf 12685090997))) (node (node (lf 118209782161559) (lf 68723839311901) (lf 132506789404873) (lf 123155503644696)) (node (lf 30239724199943) (lf 120410416455883) (lf 134156727894226) (lf 119859653066816)) (node (lf 97318524510375) (lf 1761367) (lf 8658034785) (lf 97318524510375)) (node (lf 101717107957911) (lf 68725718605853) (lf 3359063) (lf 101717107957911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18ac3b2c6570b6d 0x1da633185da8ecf 0x17923b5c02d0081 0x1db615985e58b3a) (w 0x177c3b7c6570ca9 0x195432b863c8ee3 0x1dce228846c8c7b 0x18723bac6630b65)) (q (w 0x195632a87778cae 0x15ca3bcc4770a75 0x19423bdc59f0cc2 0x198c330477d8cc6) (w 0x1e062b986190eff 0x1ae22e6c6630b99 0x16643164783868a 0x8123c3c4650f0b))) (q (q (w 0x1e2e1048789824e 0x19423c6c1c30011 0x1e3e2b9877f8efe 0x1da42d947918ef2) (w 0x1df63be85c08b67 0x63a3c9c1290929 0x4040bb479582a2 0x1f408882068f2f)) (q (w 0x1e6e3ba863a8f33 0x1a7a3cec1c104c5 0x1e7e1a2873707f2 0x1aa23d0c66b0ae5) (w 0x8123d1c6a502a2 0x4f40bc47a580de 0x1a943d4c6a90f4f 0x1eb60e280088f57)))) (q (q (q (w 0x6c42d686590b7d 0x8540fa41b181e2 0x1ebe13a82ac8b7f 0x136a3d8c1e30a65) (w 0xbc257447988f2 0x75c0e347b38316 0x58c0b3856a8f6b 0x16de2db817a8f6f)) (q (w 0x15423dcc4bf09bd 0x146428147bb8772 0x1efe11c80f88f7b 0x1f0632e865f0c35) (w 0x1aca3e1c4870a95 0x82c05047c581c6 0x188631186208f8f 0x19042fb47c98bc6))) (q (q (w 0x1f360ce82c28f97 0x1f3e35985870d55 0x17e23e8c0e301c2 0x16ee2dd85f98c46) (w 0x17722cbc5970b89 0xac43e9c65d0cbe 0x2cc05b80088fab 0x2de331860a8167)) (q (w 0x166c2ea460b8c32 0x1f6632f85ce8faf 0x1d223ebc7d70c21 0x2d400447db8af6) (w 0x2dc32d47dd8162 0xb0c0b482a68fbf 0x164c2f747e1857e 0x15ca3f1c5b1058a))))) (q (q (q (q (w 0x106416646678cce 0x5b416047e5883a 0x1efa3f3c29d0ade 0x6b435347bf847e) (w 0x1fae2cc85b88fd3 0x82c0fc47ed82f6 0x30c00380c08fdf 0x30e33185c08183)) (q (w 0x180a2cdc59b0b91 0x198c2ff47f18cae 0x19a23f9c6510bff 0x16e62b985b90c82) (w 0x16742de47f582f6 0xb023fbc17b0b7b 0x1fee14e87f98322 0x1af220ac4150599))) (q (q (w 0x1ffe35987fd874e 0x3e2400c65f0cb9 0x64407c48038252 0x201e2f482c4900b) (w 0x16c2404c23f01f1 0x63a2c9c0f10b26 0x14642a745b18056 0x203605e82669017)) (q (w 0x98a407c1951009 0x204614382bd02c2 0x153c2a8851d1005 0x204e14582649007) (w 0x2056132803104c5 0x62240bc7c90561 0x544257481982a2 0x20760cc82bc9037)))) (q (q (q (w 0x183240fc4510959 0x208e30088218cbe 0x1af2412c5750d7d 0x20a635588278b02) (w 0x1b4636881990ec1 0x1d1a415c5190a95 0x1af2416c5790aea 0x1d1a417c6b30afe)) (q (w 0x1c2a418c57d0b06 0x1d1a419c7010afe 0x20ce41985870b02 0x20d6084848108e1) (w 0x171241bc7850c09 0x7e40bd85c58eca 0x79c09680f88ecb 0x20e60b4854f0aa2))) (q (q (w 0xa7441dc19b0581 0xb0c1e28838907b 0x20e611780e7057e 0x17d241fc1d90405) (w 0x20fc40745f58cae 0x44c238483f8226 0x1d3c1a587329083 0x9d413986a28e9f)) (q (w 0xac43b486609087 0x211613f87698ae6 0x99a423c47708c5 0x1b22d8c14f0b62) (w 0x33e027837b019e 0x1aec424c44b0d6d 0x213622587409097 0x632427c1db00d9)))))) (q (q (q (q (q (w 0x19aa428c105032a 0x15fc3af466b8c46 0x98a418c8310e86 0x812429c2850366) (w 0x139a42ac07b037e 0x166431f485785e2 0x1b0c1d386ce90b3 0x1d241ff873090b7)) (q (w 0x5bc257469b8d36 0x4f412b485d82c6 0x3dc125485f84ee 0x176c159486181e6) (w 0x1e6c26d459f8b3e 0x191632b86448f37 0x4bc27348638ba2 0x15743e982ae90cb))) (q (q (w 0x1b6408087328fa7 0x170e32f85c290cf 0x69c13148698c86 0x21b6328854090d7) (w 0x1942437c3450e51 0x77c13248718b9a 0x2004329487383ae 0x3e2329c53d0ab2)) (q (w 0x17140fa487582c2 0x58c0ac45c582fa 0x162243bc26504d6 0x42d688798cb2) (w 0x4dc09f887b81e2 0x21f628586bc826f 0x7da321c65f0c85 0xddc036486990d2)))) (q (q (q (w 0x22062ed82b090ff 0xac243ec87d0d7d 0x1624000488384fe 0x66427345898b16) (w 0x2216284855a8b17 0x1502443c50b09e9 0x56a3bec1f90efa 0x197c2da488982c2)) (q (w 0x223613a82b09117 0x17023eac7d50ab9 0x854344459f8b3e 0xa9c15e45c18426) (w 0x4f4367488f833a 0x86433848918dee 0x16762ce85d69127 0x11922ebc50b0ab9))) (q (q (w 0x173432d44658202 0x225e2cc85c6912b 0x226601880330965 0x12ca44dc4b50ab5) (w 0xaca44ec02d005e 0x11dc436489f842a 0x228623b854090db 0x1782451c4bf0959)) (q (w 0x1666159863f0b32 0x18fe284826d0ad9 0x1aaa452c4bf0ad1 0x6b427b48a7842a) (w 0x104e20984149153 0x15b220ac79b02f1 0x14242b648ab83ba 0x18d2457c3f1115b))))) (q (q (q (q (w 0x22c62e986358c82 0x22ce2b781e70ad1 0x22d60b181690315 0x18b245bc1250315) (w 0x79c297462d912e 0x95244bc56f0ad2 0x4f425048b9835a 0x128445882569177)) (q (w 0x22f632f86329163 0xd8245fc5090ad5 0x8b415e48c186de 0x23162ce82529187) (w 0x1d72319c88b0c65 0xde42b7488b868a 0x17a432c85fc918f 0x16542da81788bfb))) (q (q (w 0x17ce32c85f28b2b 0x15b2464c50b0e3d 0x139c35c48cb8516 0x22861d588a0919b) (w 0x1c2a467c4b70abd 0x195c31548d18432 0x1e6e3cd817a8caf 0xb323c4c7890239)) (q (w 0xdcc166440f881e 0x1394096849291a7 0xf0416648d589be 0x170e2e1860c91af) (w 0x14c22cac5950b9d 0x173e2a5855103c6 0x14fa206c40d081d 0x3cc0d0440f8756)))) (q (q (q (w 0x195c2db41a18346 0x7e20d1c10108c2 0x15422dbc4630c5a 0x75c123460d88ea) (w 0x153c09784908c5b 0x4b42a848d98a96 0x23760a9818e91b7 0x82246fc6350941)) (q (w 0x77c16047898f12 0x3dc0cf88e18586 0x21e42f448e381ea 0x21ea2f4c2c50002) (w 0x10aa0d5c1a90356 0x92a43cc28b0512 0x239616082bf0256 0x822473c33f0e6d))) (q (q (w 0x70413548e98382 0x23b6143826691d7 0xafa3f1c7e301e1 0x95a477c2c302d2) (w 0x15a22cac13d0b2a 0x161c38648f186ea 0xbb417348f38af2 0x205e40b843c91eb)) (q (w 0x15b247bc37909fd 0x4bc2a748f98822 0x20c00448fb8a96 0x70428340818102) (w 0x23fe0da820491fb 0x1dfe2b9877f0a7d 0x1e0421e49018a16 0x240e41086648f03))))))) (q (q (q (q (q (q (w 0x7da482c57307aa 0xd2c0d683d70b86 0xbdc17d85e88b87 0x241e22884fe8bd3) (w 0xaba484c16f01f1 0x14ba485c57b04fe 0x1352486c1dd09f6 0x674270490f864a)) (q (w 0x244e25b849c9223 0xafa48ac47d09cd 0xef4166491781c2 0x88c15949198786) (w 0x235e1dd88d69237 0x139c26f816d121d 0x198c31d84da923b 0x240a280f88cc7))) (q (q (w 0xb3248fc1150212 0x248642b84e1099e 0x248e0ee81e704c5 0x63a492c3f707b1) (w 0x182c21e48b7916e 0x704280460b87ae 0x3e42638532924f 0x166e2cd86069253)) (q (w 0x180e30187770879 0xba621b82e9066d 0x4343bbc48108dd 0x17be2f782c49257) (w 0x472496c3f10f01 0x19942b9492f824a 0x24ce32e865f1263 0x19ae2b9866b0c0d)))) (q (q (q (w 0x197432f861b0879 0x24de0b38156926b 0x24e60858233040d 0x245a49dc3f70f01) (w 0x197c332493d8512 0x24cc2ac465d8cba 0x24fe14f89168ccb 0x3e426b810f0eed)) (q (w 0x181e3118606821f 0x19762b9865d0abd 0x55a3bbc1550f59 0x16743364941800e) (w 0x25162b982591287 0x19a432085f7065d 0x172e2f385ca8bef 0x19062b981f70cda))) (q (q (w 0x153a4a3c0750432 0x198c3304949846e 0x9dc12a46618ae6 0x67443282bc8cc7) (w 0x253607382be9297 0x15ca4a7c7e50ad9 0x67415e45f78bee 0x254e3bb815692a3)) (q (w 0x4724aac3b311b1 0x255e10182050026 0x1b1a334c6690ae5 0x117a4acc6cb068a) (w 0x4ac103495b88ee 0x257e1d4878092bb 0x111a4b0c66b070d 0x164102496381ce))))) (q (q (q (q (w 0x259e17a84b292cb 0x121423781270aa1 0x1214086846e92d3 0x11bc00b82e692d7) (w 0x11ca4b7c46d12db 0x1e4c239497185c2 0x79c132479388da 0x25d612d81c692e7)) (q (w 0x15a24bbc47d0a95 0x4a424849798a32 0x25f6284855c92f7 0x25fe28e81b70a05) (w 0x13fa2f6c5ed0589 0x77429949818892 0x3e24c1c4ff0a0e 0x110c15f49858912))) (q (q (w 0x17f62fe82c4930f 0x15ca308c6230c21 0xe7c3c049439286 0x12ac01a830e9313) (w 0x250c12a498b895a 0x17d62fa862a9287 0x147c315c4190ad1 0x263e0cd80f8931b)) (q (w 0xf5a4c8c0a307ad 0x15a2481c5731206 0x58c0ab49938fca 0x11d429d499584b6) (w 0x266623e84de932f 0x266e10280130405 0x213a4cec2310a9d 0x15f43bc484f80a2)))) (q (q (q (w 0x24e603e89388ef3 0x20fa23cc57d08f1 0x161c40b483f856a 0x267e2bd8844902f) (w 0x22c7c58f0001 0x163400045918b22 0x16362d680f08003 0xb12078c5af01e1)) (q (w 0x19b42b942c58bd6 0x169e32f85a68ae7 0x16aa2d4c6230b51 0x196431345ab8bce) (w 0x16be32c85f08b5b 0x22d0c6590b41 0x18e416240018c9e 0x163e30b858e858b))) (q (q (w 0x16422f3c6170bd9 0xdbc48645918bb2 0x17ae2bd87ae8bb3 0x117a2f6c5791275) (w 0x45c0e345f1906e 0x24171835e8c2f 0x58c07c462380be 0x18e605386628c4f)) (q (w 0x1402327c85909b5 0x196627f835f00be 0x241232fc273055d 0xc94272466385f2) (w 0x20de26589928cdb 0x5622d5c5ab0195 0x17443b490d8062 0x1dec2ed4877800e)))))) (q (q (q (q (q (w 0x26860ce80f89277 0x1fce29f87f30711 0x23524d0c19b1341 0xdb447b49a38996) (w 0x14041b7850691ef 0x139c0b684d4934b 0x5bc26949a789be 0x18ae31589a98ada)) (q (w 0xf6213ec27d0b25 0xffc053855f0fbe 0x146c4bb47df84ee 0x26061a389809357) (w 0xaca4d6c05906bd 0x1dc42a049af9276 0x137c23a87718566 0x26ce1a385029363))) (q (q (w 0x11f448e49b5834e 0x26de145856e923b 0x26aa4dcc1250405 0x24cc2ae49ab8776) (w 0x1fce03a87f29377 0x26f611d824101f1 0xf5a4dfc93b055d 0x13b62ae863909da)) (q (w 0x13d24e0c4c309c9 0x9fc3ea49c3834e 0x135a3eac50b07fe 0x271e25989c582ce) (w 0x1fca4e4c00f0011 0x142427847f38432 0xabc31f853e9397 0x18242ff85e50ca2)))) (q (q (q (w 0x12ec25c87e2939b 0xafc0b4819e8977 0xa1c16049cf8586 0x26a42b449d18336) (w 0x153a4e9c5251353 0x29c27649d58a12 0x79c2b744ed87fe 0x28c0d3826493af)) (q (w 0x276e322860e93b3 0x37c06d804f00d5 0x108c21282cc93bb 0x18de2c986368847) (w 0x260a478c37311e1 0xb4c19749df88a2 0x278e22884aa93c3 0x27962a081d30a29))) (q (q (w 0x279e28f835309fd 0x14024f2c9e50a75 0x1241a849e98a42 0xc42024c3870716) (w 0xc1425543118642 0x180c1c343518982 0x24d649a855c93d7 0x27b615787c90879)) (q (w 0x27be23982ef08dd 0x99a4f8c0f30231 0x9cc40b49f38516 0x27de204843c93eb) (w 0x11444f1831f1315 0x99c0ec81ca93f3 0xbc43dc49fb84d6 0x27fe05a826693fb))))) (q (q (q (q (w 0x9d43b44a0182aa 0xc3c003835e9407 0x281e1688386940b 0x135a43bc05f10ed) (w 0x282625984ab0296 0x225a505c14b04cd 0x7041014a0d8996 0x284026806c941f)) (q (w 0x18fc1574a11813e 0x82c157463f8efe 0x12cc19289c49427 0x8c415e49c58956) (w 0x11b400b8118942b 0x75c0e64a1788de 0x153a50cc209040e 0x1e0450dc20b073e))) (q (q (w 0x82c1594a1d855e 0x288626084aa943f 0xb32511c4870599 0x11b21d8c3b70762) (w 0xbb44b743b78906 0xefc1664a2588da 0xde42e74a27878e 0x173a514c47d12ee)) (q (w 0x137a515c2c9090e 0x21742b74a2d8982 0x13141664a2f898e 0x28ce12185509463) (w 0x28d6293822b0a99 0x28de26382930add 0x28e6293828f0ad9 0x28ee133805b0395)))) (q (q (q (w 0x19142784a3d84c6 0x4ac2734a3f8cce 0x290e115854e9483 0x3e2522c1e70a61) (w 0xa8c2b74a4792d2 0x8d42a84a49898e 0x138409585509497 0x3e2526c4bf0912)) (q (w 0x3d42984a4f8a4e 0x11242564a518922 0x295624680f894a7 0x23d252bc275102d) (w 0xd2c5034a59802a 0x1914333466b8cd6 0x290e28e8a42940f 0x81252dc969142d))) (q (q (w 0x5bc2b64a5d9426 0x10f43b6862494bf 0x29860e082648edb 0x298e28e81bb0a05) (w 0x15aa532c78508bd 0x132c4bc4a67899a 0xa1c15e4a69859a 0x29b61cf85ec94d7)) (q (w 0x1242276c27709d9 0x14242a64a6f825a 0x29ce18082cc94e3 0xbf253ac5290a9d) (w 0x145a17ec8070be6 0x74627884f703a2 0xb322f9c5250599 0x8417e49d393a6)))))))) (q (q (q (q (q (q (q (w 0x25ce0ee897294ef 0xe241c3800b05a9 0xb3426288968017 0x225e1808a2085ab) (w 0x3e232ac6550879 0x10a2510c29d0532 0xd5c1664a798592 0x153423a84da94f7)) (q (w 0x29fe11882be94fb 0x144e2f3864d0a25 0xf62469c31f11a5 0x144a540c7a10c22) (w 0x13fa289c1d506ce 0x144c2ac4a838a36 0x23c416645138abe 0xf224fec4bf13fa))) (q (q (w 0x71a542c2c70596 0x79c15f4a8783b2 0xb02544c5330f62 0x2a2e0cd84e502de) (w 0x9aa488c4811221 0x179c3264a8d838a 0x2a463038646951f 0x3e2506c2cb1419)) (q (w 0x9142a84a93899a 0xb2c2694a95890a 0x2a661a58388952f 0x99254dc34b070d) (w 0x1dec4364a9d8f5a 0x2a7e3eb825690db 0x80a16ac7e505a9 0x1e3c2a04aa1834e)))) (q (q (q (w 0x2a8e2b086588a83 0x15b2552c5270a9d 0xc942b54aa78a4e 0x2aae26285689553) (w 0x95a556c5210ad9 0xc9426f4aaf8b3a 0xaec2a84ab1859a 0x2ad612085509567)) (q (w 0x132c2b4854309bd 0x2ae60b6856a956f 0x153c15f83791489 0x2aee1ba8530948b) (w 0x102449a4abd8a9a 0x3d407b819e957f 0x2b0e191803a9583 0x1e4a562c0a707ad))) (q (q (w 0x1640044ac788a2 0xfdc52b4ac98026 0x2b2e0a984ae94af 0x1b824fac3f913e9) (w 0x4cc0bc4acd867e 0x2b4619f86d6959f 0x2b4e13f8409102d 0x9aa56ac2230dc5)) (q (w 0x11442594ad782a2 0x2b6e49d85ea95b3 0x27b256ec2770abd 0x15724f6c3af0446) (w 0x74e13c82af03a6 0x106e20f841b0599 0x2b7e137821b055d 0x2b8613381d904d5))))) (q (q (q (q (w 0x99a440c2731101 0xfe43054ae38172 0xdd41b584fe95cb 0x25a574c45115cf) (w 0x64c0c54aeb81da 0x2bbe1b5835e95db 0x2bc645b811f031d 0x2bce0c68889031d)) (q (w 0x235a57ac2a10ad9 0x4242374af7945a 0x2bee0dd826295f3 0x12cc2568321061d) (w 0xf3416483ce95fb 0xf3e54789e4879b 0xa5c4f2c239057d 0x2bfe0e28264951f))) (q (q (w 0x3e2580c297057d 0x1dc2581c29b052e 0x13c06f477188ee 0x5b42b74b0581b6) (w 0x4a408f4b0782d2 0x278c22889c69613 0x2c2e17882cc938f 0x2c360dd851d0a01)) (q (w 0x3e2587c1090311 0x2c4e1438b11850a 0x2c56133805b04c5 0x217a58bc5bd02f1) (w 0xd14359485f814e 0x9dc3464b198d72 0x2c7607d817a9637 0x23662e78a5111b1)))) (q (q (q (w 0x1df2528c1dd0395 0x11b4239847501f6 0x2c860c984e4963f 0x71a591c0570011) (w 0x2c9628384ff03ba 0x81a2c5c47d0b15 0x4a408c4b278226 0x1d02594c46d08e6)) (q (w 0xea595c6ef027a 0x24dc2554b2d82e2 0x18cc25049378966 0x2cbe17884708c67) (w 0x21ea554caa90ad9 0x13d2081c10301fa 0x7742b5487b835a 0x16ce2d981769663))) (q (q (w 0x91a599c19b14d5 0x153c47d81df056e 0x3c0088472966b 0x2ce628c84fe966f) (w 0x15ba550c0fb1541 0x112c24f4b3b89a2 0x112c2794b3d827a 0x2d0624384de967f)) (q (w 0x2d0e3da8b0b0a99 0xc7c0ec89750961 0x25d626285690ad6 0x12cc12d83dd0ad9) (w 0x19642a687b507d2 0x25d416683b105e2 0x146428084ff00be 0xa4c2b5497595ce)))))) (q (q (q (q (q (w 0x1ed40eb80f9098e 0x17c4ba854f11f6 0x25d628c850109fe 0x2d1625683210965) (w 0xc145a3c38f0cb1 0x10525a4cae709fe 0xcec37d44158b0a 0x1d0a20ac4150e02)) (q (w 0x10545a5c719067a 0x1a9432c842d086a 0x11d4255838f096a 0x5da20ac4ff15ce) (w 0x2d2420a4b4d8b72 0x4cc0a8825b057a 0x4b457382cd0a92 0xbc424880f5038e))) (q (q (w 0x105628084ff00be 0x1fd22a4c33b0d65 0x2d141664b498202 0x1ab25a7cae705e2) (w 0x1acc5a58b518676 0x105620a8b4e9697 0x3e4264814b0961 0xb1c18283cb048a)) (q (w 0xfa450444b183ae 0x25d41ac842d0962 0x10542a687b515ce 0x2d1c28084ff00be) (w 0x187a20acae709fe 0x152435c44b18c9e 0x1a5425889f68c3f 0x1ae419d85830e3e)))) (q (q (q (w 0x76c06e84750d66 0x132424280f903b2 0x271c51284b5064e 0xf74216843513c6) (w 0xe3c32c83e907d6 0xe7c28084ff12ea 0x153220ac41515ce 0xb3424688570256)) (q (w 0x12cc586814b01f2 0x19641a883e91686 0x17c5738415071e 0x12b21c7c50109fe) (w 0x136c35c44158986 0x193e2188b188963 0x12cc1338033061e 0xd5420a84ad02de))) (q (q (w 0x3e40a58b45059a 0x153c3da88fb03ae 0x13fc1c7850100be 0xc1738b2893ef) (w 0xfa432c4a25861e 0xcc1874b4389fe 0x2d0c1ac8267086e 0x12b40b789f70592)) (q (w 0x1ed40a58b450966 0x23ec2a781d701f2 0x140427f805f071e 0xe3e5a886b886b3) (w 0x242e355890b0d19 0x15ca4fbc33b0d71 0x2722462c275118a 0x27260c581890056))))) (q (q (q (q (w 0x50c5a1c267162a 0x1ab25a7c0f9168f 0xde42974b51867e 0x1ae25a9c56f0ad6) (w 0x64c4e44b5196a2 0x44403e820896ab 0x14044d287b096af 0x2d6e0b384e496b3)) (q (w 0x99232ac6550a7d 0xb9a5aec26b02c6 0x11442394b5f93de 0x1c0c16886fc96c3) (w 0x2d960ef826296c7 0x6225b3c05d0a05 0x11ca5b4c12b024e 0xa4c51e4b6b859e))) (q (q (w 0x2dbe1b6835e96db 0x15a2463c8c70a5d 0x51c5794a5f94be 0xcf438f4b71831e) (w 0x2dd62668b2096e7 0x51c5bbc4c70959 0x50c45a826696f3 0x2df6193803a96f7)) (q (w 0x14b25b2c1d716c9 0xd1434f452d918e 0xfdc1fc86a28d3f 0x1cec1d7867c8d47) (w 0x2dfe0eb8208918f 0x2e0637783f90d21 0x1c425c1c54509d1 0x5241334b85867a)))) (q (q (q (w 0x1a64204873c970f 0x232438d4b898d46 0x2e2e28c856a9193 0x1b72301c6031531) (w 0x21fc04b4b8d8896 0xa1415f487f813e 0x2e4619284d2971f 0x2e4e2b6856b02a2)) (q (w 0x2bf25cac1270319 0x2d9415f4b9782a2 0x5442594b99850a 0x26ce28489b29737) (w 0x2e7639b833f0e21 0x2e7e16382c90855 0xb0a34dcb890d35 0x2d9c57f4ba18482))) (q (q (w 0x2e8e25b86b696cf 0x2e462b58b910ad9 0xf945b74ba583c6 0x10b4217835e974f) (w 0x2eae204868c9753 0x6325d6c1150319 0x3e25d7c00d0026 0x2ebc5914bb182ce)) (q (w 0x2ed610382031767 0x65c5dbc19301f1 0x5bc0b68b469773 0x2ef60a384149777) (w 0x15342a782f112f5 0xb244bd8550977f 0x25ee5df853106ea 0x79c491803104c9))))))) (q (q (q (q (q (q (w 0x5b40c44bc183ba 0xb40ad4bc382ce 0x3cc5b48bc5831a 0x136a5e3c12b024e) (w 0xa545714bc988ee 0x2f2e14582bc95c7 0x139c266812501f1 0x275c4524bcd89be)) (q (w 0xa3c2b549d7897e 0x161c4d74bcf8a4e 0x82c11d86ab17a3 0xf4421483730a9e) (w 0x1aca5e9c0c70876 0x1ac43468bd30fca 0x139c24384130846 0x2f3c51c83250a4e))) (q (q (w 0x2f562c3878097a7 0x1aac3b6c5870ed9 0x15341cf820b0476 0x2f5e1f885270a96) (w 0x1acc3f283c10a95 0x2f3c5e984dd17ae 0x29025e9c5271472 0xcf43564bd98912)) (q (w 0x2f762b084de97b7 0x2f7e2448bd90a9a 0x139a5f0c2411795 0x161c4df4be38912) (w 0x1224520854c97cb 0x2fa610989ae97cf 0x161c2658a270ce2 0x9b43b44beb8d4e)))) (q (q (q (w 0x2fac5f7c56f17db 0x215c1664beb8b0e 0x2fc650384f290af 0x1ad40d38bf39096) (w 0x215c092846f0406 0x122425f84cb08ae 0x151c2848bef0d76 0x14642928beb0b0e)) (q (w 0x139a42bcbdf17ce 0x6745e54beb832e 0x2f9c2a388570d56 0x2fd655b88d690af) (w 0x215e5ef88570d66 0x215c5fbca410aa1 0x215e5e980f90912 0x2fda5e9cbf30d75))) (q (q (w 0x149c2a54bf38912 0x17742d380ca97ef 0x1a3413980a7055e 0xfc420984230d62) (w 0x253c35985870ada 0x82c0ef823b0d56 0x2fdc2a784870a4e 0x1aa45f980f90a4e)) (q (w 0x20dc46b494f90ae 0x4e410f87e2906f 0x22f42ed849f055e 0x24c43bd8781063a) (w 0xa6442586ab0b0e 0xd942b68ae704da 0x132c51382cd0ce2 0x73c1cf8569096a))))) (q (q (q (q (w 0x114c24388370d66 0x1ad42a188a50d6e 0x27d435541cf88fa 0xb34265856b0532) (w 0x108c1b986b10d1a 0x20dc35981cf0826 0x1224243854301f2 0x253c1cf88570d52)) (q (w 0x20de0ef854c839f 0x2f5c35949f58a4e 0x27d42b584cb11ae 0x2f7c07c49f58a4e) (w 0x27d60e7894f13ea 0x82c1208be50d55 0x132c46b86b30a9a 0x2f5e2b6856904da))) (q (q (w 0x4f449888bd093d 0x1a94355884b0b0e 0x2ee40ce86b50d66 0x2f3423788d7096a) (w 0x115c55b84df09ce 0x1ee435b8bd70a32 0x253c42b80f90d52 0x15b242bc9f5039e)) (q (w 0x27d442b8527106e 0x2d9c05f41cf839e 0x20de13182650062 0x1ad242bc2f90d61) (w 0xbe41ec494f9096 0x17d62fa845e93eb 0x125255bc3b115dd 0x4f424f4bcd85e2)))) (q (q (q (w 0x2f7e1fb86b097af 0x2f9617882ed0ee5 0xcec33883b50d65 0x70c353877f0432) (w 0x13144f183070012 0xe7c35e89830afa 0x141c27f850915d2 0x1c49b43b588a2)) (q (w 0x2fde0868109038e 0x141c28e877701f2 0x2bba5fcc45109fe 0x25825fdc05f086a) (w 0x2d141cf8bf9068e 0x15dc26486af08a2 0xc044f184c50d7e 0x258635c8ae9059a))) (q (q (w 0x2fee27f8bfb0a01 0x2fec2a1896108dd 0x114457482cd112e 0xb5c17082df059e) (w 0x114428e8a4692c3 0xb2c21a865897f7 0x25ac07c4bfd88a2 0x2ff44e38975036e)) (q (w 0x25dc02f80090612 0x11444b08bfb0a02 0x29ea4b0c2e105be 0x5344f180090602) (w 0xb5c170896102ce 0xb341ab800892c3 0x25842598b450612 0x258616b82e108a2)))))) (q (q (q (q (q (w 0x2fe407c848508dd 0x2d1418089e30992 0x13fc28d851d059a 0xb5c170845112c2) (w 0xf5c1d18a7692c3 0x17fc05b838707aa 0x1a341ff85590cb6 0xd7402e86b101ba)) (q (w 0xd7a53bc3470d5e 0x79c53b4a7b886a 0x14c32c85090a66 0x1afc4c18a7b06ba) (w 0x12d41928327098a 0xc0435c89e30afa 0x125c1658317112e 0x29de35e832b08a2))) (q (q (w 0x1acc1fb83a713d5 0x27ae35f85750862 0x29ee346826d01b9 0x25143ec80a704a6) (w 0x12fc35c857d1262 0xc401386a913d6 0x278c25981330eee 0xd5c35880090612)) (q (w 0x1abc1a3835506e2 0x11444d281a711ee 0x12045fb846e93d7 0x271c0b3877701f2) (w 0x2fde22889e30966 0x11d431c88710a75 0x59406e8a170d1a 0x69c0ab899501e6)))) (q (q (q (w 0x138a438c6a90aea 0x2ef45dc80f90902 0x139a271c4a710e2 0x3e4240846f024a) (w 0x1acc1d384e3082a 0x1a32271c3090862 0x1f7c0b8816f01ba 0x21c635f84b509ae)) (q (w 0x3cc0a38495142d 0x11bc096818c932b 0x3e40ab810917f7 0x138c438881f132a) (w 0x1eb40e1805b0d52 0xbd419883090012 0x1ac435f857517ee 0x1424291837d0a3e))) (q (q (w 0x26944f584ff086a 0x1af453b82cd11ee 0xb8416b86af12c2 0xb7e167845105be) (w 0x194404e88930a79 0xf44187877b076a 0x13fc28482df0d5a 0xcc635e857d08a2)) (q (w 0x1ae419884330d61 0x11d4240812f05ce 0x55c084846f13de 0xd416f845101f2) (w 0x15bc16589828663 0xb9c21989f9061e 0x58c0a38a1705de 0x15c353833101e6))))) (q (q (q (q (w 0x17c0de81c300a2 0x129c16f8451000a 0x5a407c4331806a 0xed6240856f09ca) (w 0x1254271c12f040d 0x196429081c7076a 0xc3c16586231306 0x5400b84a713f2)) (q (w 0x2416e82e312de 0x114416f80350662 0x224e06e8b1a876b 0x25143ec80a304a6) (w 0x3e40b281631262 0x71c35f857509c6 0x13fc291837d0a3e 0xc1416688f706aa))) (q (q (w 0x5c00a896f076a 0xcc400482e305ba 0x1af416f84510d52 0xcc60d380350266) (w 0xb7c356842d0a91 0x188c2b78982876b 0xed44fc830f0596 0x3e44b784810d72)) (q (w 0x1eb40a582e305ba 0x114419881bb04b6 0xcc601a84a705be 0xed6173800506bd) (w 0x138e171835b0011 0xc1616683050769 0xb744c5835d0011 0x26942718305058e)))) (q (q (q (w 0x129c01a83310a0e 0x22198c2df08a2 0x2814311c35d0616 0xcbc2dd817a928b) (w 0x3e408486a505ea 0x141c4c181dd098e 0x27bc07d894509fe 0xb3c16482db05ba)) (q (w 0x2d1425682df0d5a 0xb9a2ddc4510662 0x12524b0c0050866 0x43c4b780f3082a) (w 0x147c4b0800905c6 0xc2c1aa84ff0a46 0x16ec16684ad05be 0x25862288331168a))) (q (q (w 0x15642ad83ff14f5 0xdf42ba877b0cb6 0x279c27f86bf0a12 0xa401982e706a6) (w 0x2584358830f0006 0x12d42dd82cd11ee 0x114419884ad168a 0x2fda198c6bd05be)) (q (w 0xd4c4f384ff0a46 0x16ee22882cb134a 0xb3426283971305 0xb7c00182e70b76) (w 0x2586228833113c6 0x138c2dd8a311305 0xcc44f1845105c6 0xed426289828b77))))))))) (q (q (q (q (q (q (q (q (w 0x55a4cac451059a 0x43c26e81bb031a 0x12cc4f18167138e 0x11444d282cb166e) (w 0x194419c83ce93cf 0x19c41d583870bfe 0x4bc1a38371013a 0x1ae424a84ff0afa)) (q (w 0x279c2aa84bf0a3e 0x544ca836515d2 0x25bc173847508d6 0x13ac4b085bb0d5e) (w 0xb7c35682cf08a2 0xce619889e30d7a 0x13fc291851f021d 0x1ae22ddc2cb06aa))) (q (q (w 0xb341a88961867e 0xb7c35682e70b76 0xcc425989e302ce 0xce4219833908a2) (w 0xd4619f88cc8673 0x148435f85750cd1 0x3e450b81b70a02 0x5f43f58351024a)) (q (w 0x1af435681530d4a 0x12cc09989e302ce 0x3ec16f82ef0662 0x5f6228833913de) (w 0x260c02d856107dd 0xd761ae84ff0a0e 0x19c42ddc3ab0fe5 0xd1c5648053013a)))) (q (q (q (w 0x1a9c49b81c50a0e 0x15f4093810d0212 0x12fc29086b901f2 0x114425989e302ce) (w 0x81435348cd8a12 0x27433883ab0fe6 0xd1c02f8ac900a6 0x1afc4c187b10aea)) (q (w 0xd7432c8509119a 0x27bc357817d0012 0xb2417682db05ba 0x1af419889e30672) (w 0x59c523417d88a2 0xb744a289e30966 0xb7c22882c705da 0xcc60be851d0a36))) (q (q (w 0x2d144f184851761 0xcc4166830512de 0x146c16f845109c6 0x2fe2198c17d0a3a) (w 0x3e4242846f002e 0x5f422889e302ce 0x5c08489528673 0x114407c848508de)) (q (w 0x5c3c6435d82fa 0x15223c6c46f142e 0x152635682e7085e 0x543d8c207038d) (w 0x11ac2a28549000a 0x3cc0a581470f1a 0xc844cc86b906ba 0xb7c1668b450672))))) (q (q (q (q (w 0x141c0be851d0a36 0xfc4449433988a2 0x5bc32d85590ab6 0x15dc3bd84b502e2) (w 0x2ef40a386b9095a 0x291c22880f30f1a 0x1eb402d80510d52 0xbb424182dd0012)) (q (w 0x147419885070672 0x1afc0be84510a12 0x14040db83588663 0xc3a1aec4510673) (w 0x24dc18283e90596 0xc1622884ff16e2 0x3e418281c106b1 0x5c4b7848506ba))) (q (q (w 0x17c00482dd166e 0xcc427f850109c6 0xb760be82df08a2 0x3e426387b7103d) (w 0x25d428081b712d6 0xb9a182c4510a32 0x2adc2a583970906 0x2d14003800309fe)) (q (w 0xb740a684b30616 0xb7c228817d060a 0x27bc0fe85508663 0xb34176835d8906) (w 0x5345a283310a36 0xb740db896b01f2 0xcc6228817d060a 0x25a452d8bbb01f1)))) (q (q (q (w 0x2d1416682ed0906 0x14740e38777095a 0x1c00184510a36 0xcc40be830505ba) (w 0x5f4228833106b2 0x3e409283508663 0x25121a8c6ad02ce 0x12cc5a282cd05b6)) (q (w 0xc1416e800305be 0xcc44d2850702fa 0xb7c1a8439788a2 0x1214237803513c6) (w 0xb741cb814d01f2 0xcc4280851d060a 0xb320bec45102fa 0x271a16ec4c108fe))) (q (q (w 0x148416e8495058e 0x14044d2851d05bf 0x278c59480f9036e 0xc01a8153029a) (w 0x1dcc22884730252 0x454004414d82fa 0x13fc280815700be 0x55a198c51d161a)) (q (w 0x17c0dd8009022a 0xb7a1a8c4ff0a02 0x3e419883510a46 0x11cc0948167094e) (w 0x5340be877308a2 0x3ec5a686a485bf 0x1afc2ba8133072f 0xcc41a885210d7a)))))) (q (q (q (q (q (w 0x5f4239814d01ee 0x1f1406c43e988a2 0x29c1f883f70d1a 0x1aaa271c3db07aa) (w 0x85404d86b301ce 0x14ec29e839f074e 0x19c4271860f0ede 0x17435886af0b76)) (q (w 0x1e8c004862306b6 0x1a9c1f48175022a 0xd1c5648575040a 0x7a429089830d7e) (w 0x148c0ee81e703c6 0xcc41a886bd0a12 0x11d4228847301ee 0xbd40a6817d0ee6))) (q (q (w 0x2204dc2df13c6 0x70c594414d8c2e 0x536239814d000a 0xd1435684310d65) (w 0x58427286b9067e 0x4a416f809b01f2 0x5f43b9845108e6 0x1ae42be86608137)) (q (w 0x11d418284bf0d7a 0x12b425a817d0ee6 0x71a16fc4510136 0xc1607b81131776) (w 0x3ec3b984750f35 0x12b425a817d08e6 0xc1435284510136 0x125416485330a02)))) (q (q (q (w 0x5f43b984730252 0x3dc35f86b90aee 0x12b416f8b4509ae 0xd62198c4510136) (w 0x1dcc24182cd0a36 0x114404d8b4502fa 0x534019887086a3 0x1ac41a881c10d52)) (q (w 0x13fc182835506e2 0xb3428d88f7134a 0x15dc07b83310906 0x11cc3b986b909ae) (w 0xbd45a284ad02fa 0x1afc228809b0966 0x1d458f414d85be 0x1acc33883a70432))) (q (q (w 0x28940098431013a 0x1abc35384731652 0xa401980dc860b 0x1a3418281150012) (w 0xd4c1aa86b10fbe 0x75c0ed84ff0d52 0x15d40db81bb03b2 0x23dc57489a50a46)) (q (w 0x105416e86bd01f2 0x1afc0a6847d08fe 0x1dcc239812905be 0x12cc17a8b4502fa) (w 0x114404d84ad096a 0x3e40de89a4829b 0x11cc094841505ba 0x26c256817d0ee6))))) (q (q (q (q (w 0x2b1a16fc14d08a2 0xb32182c2c90a36 0xc144c183318906 0x6f427f80f9098e) (w 0x1dcc239812900be 0x26c5a284ad02fa 0x53616f814d08a2 0x24a407b852109ad)) (q (w 0x14044d282cd0906 0x12b45a282df029a 0x1dcc23981290136 0x31204dc45102fa) (w 0x8c4535414d8066 0x1d242bf876282fb 0x1f6c38042df905a 0xa8c2b8430591e6))) (q (q (w 0x8c410143518846 0x11fe2c38be887d3 0x138e22587870cd1 0x1b1a2a4c0a71501) (w 0x5bc272455b90b6 0x185e11885508ae3 0x188e1d383ab0cfd 0x188c34483a90e8d)) (q (w 0x1c8c1d7867a8cc3 0x1986330872d0cf7 0x1cb633c83a90e1d 0x1d123bbc1dd0405) (w 0xaf23c3c6870752 0x1e0a3c6c191053a 0xb40c4479b903a 0x80c02b81cc8f8b)))) (q (q (q (w 0x54c3d947db840e 0x1f163e2818c8f67 0x37c2b7802516f9 0x8ec07c47df81b2) (w 0x20b604d86ba8fe7 0xd2c54c8a9109ed 0x21c6121894c90b7 0x19820dcc1b904c9)) (q (w 0x3e2449c39f0aa2 0x23ce22988cd8212 0x7aa494c1511245 0x157403081a70a12) (w 0x1f6440080c904aa 0xea4a2c2770b4e 0x254e06c80df004a 0xf2a295c52b0599))) (q (q (w 0x2b0a4cac2c70596 0x38454749e78052 0x188e311867a93d7 0x175a33dc57b1119) (w 0x15dc46745d78aea 0x233e2be8bc8911b 0x24023c8c57d0f21 0x15d43ea49018aea)) (q (w 0x1f4e2bd87d28fab 0x74a4f6c57f13d9 0x15e455f41d38af6 0x26c62c089b0940b) (w 0x246a4e6c5811399 0xc023491b8b02 0x140444045808a 0x7145b34047810e))))))) (q (q (q (q (q (q (w 0x2262bd8a02810f 0x1dc2462c57b1189 0x9cc3b447718b0a 0x28960b384d29407) (w 0x28c601983e70625 0x291e4d285330a01 0x1f4a50cc1111431 0x11444b647d384fe)) (q (w 0x112c230496d8ee6 0x218643082bc94b7 0x11ae00b846b1611 0xaf2484c90909c9) (w 0x56a53bc2270532 0x129c01a8a7b82ce 0x6243e28a7a9503 0x2a3e11382bc94f7))) (q (q (w 0x2afe116822701f1 0x118a26ac2c709a9 0x2d6c0c54ac385a2 0x1c7c16887529593) (w 0x2c6e0068206961b 0x2efa249c4d50925 0x2c7e10384d58226 0x12524e4c0311391)) (q (w 0x19625b3c46f13de 0x10d43584bc991ee 0x12ac01a815697d3 0xdf40354bf7895a) (w 0x2ff622b846c97f3 0x225ffc1e70a99 0x7741024c01807a 0x9dc2eb4c038a9a)))) (q (q (q (w 0x301e0db8202980b 0x30262568b4509ad 0x1c8a5afcb5f08e5 0x302e3a287311532) (w 0x269e26f8327134d 0x1392606c8650495 0x15405f4c0f899a 0x304e06680ea9823)) (q (w 0x242260ac02b04cd 0x59c5904c17850a 0x5f60cd817c9833 0x99260dc05504c9) (w 0x3dc4298c1d921a 0x2f6c3594c1f850a 0x230e0ce88c29843 0x15ba611c07f0409))) (q (q (w 0x4342294c25899a 0x309e0e08a0f148e 0x299a614c48b09cd 0x98a296c4cd0a5a) (w 0x12ec26d4c2b82ce 0x1d7419f871a8977 0x30be0d980f8985b 0x1d72618c19114d5)) (q (w 0xaf2619c7610a16 0x30de1208c35832a 0x2c541338033017d 0x30ee23b853c9873) (w 0x141a61ec1511685 0x840654c3f80ba 0x31063cc80088043 0x9ac1338291185d))))) (q (q (q (q (w 0x311617a84ae9887 0x812623c015040d 0x31260e08a0f0026 0x4c0858c2f0409) (w 0x313619e86b29897 0x2a625d2c0f71749 0xa4c07c4c4f8756 0xd7a629c1df18a3)) (q (w 0x2a5c2974c5587ca 0x30e254bcb9116a6 0xdcc2a743e787ce 0x253c2794c578a4a) (w 0x2c6e0078b1a929f 0x14c216cc2d9066d 0x22d2298c1c10366 0x63a62cc26b0056))) (q (q (w 0x31641314c5b8222 0x31760b487c498b3 0x6fc102805504d5 0x318602a820498bf) (w 0x12b2631c89d0f29 0x139a632cc0902da 0x10b435844938926 0x31a6089820298cf)) (q (w 0x814103810d185d 0x31b612d82bc98d7 0x1aca637c10d16bd 0x31c620483ff18ce) (w 0x24ce2ba89330bad 0x31ce1eb89b30ab9 0x1e843bd86110cb6 0x10f43e085d698eb)))) (q (q (q (w 0x12b432d889a8baf 0x185a44dcbd30ef6 0x31de2448bd3957a 0x1e0263cc2d10d59) (w 0x12d432e4c7b874e 0x10242bc826d09ca 0xa24346828b0d7e 0xa1c14280f9033a)) (q (w 0x1ada63ecb190d66 0x320635d8c7f8136 0x320e2a68abb0aa1 0xb0a642c241090a) (w 0x322611f8c8781ce 0x8641d580750ef9 0x322e120854c8efb 0x1fca646c1ad03ed))) (q (q (w 0x3e23f9c54d1916 0x992645c22b046a 0x21dc2814c8f851e 0x8cc082820690ef) (w 0x324e0a18b149923 0x1c4264ac22d01f1 0x1b5a64bc433086e 0x153264cc7150202)) (q (w 0x1e9a64dc56b09ba 0x6d41014c9d8b7a 0x4f431987a6993f 0x293c64d82bc8c67) (w 0x254615e819b12a2 0x2542538c47514e1 0x158c2744c9b9442 0x6744a884890a9a)))))) (q (q (q (q (q (w 0x14642a649519936 0x22c609e88b09937 0x2a4a650c5450ad5 0x328e4a882410476) (w 0x285a652c9bd12a1 0x2e0c2b54ca788fa 0x329414e819b12a2 0x4042db4b839946)) (q (w 0x1b4c09e86de8b6f 0x3c0ad818a9947 0x29c3464ca58006 0x32ae14c82be9953) (w 0x32762bf8c9d0ae5 0x1cea656c1011699 0x1bb639a86ed193a 0x233a64ec5770cd1))) (q (q (w 0x69c2df45998b32 0x27a60dd89e88b7f 0x1e725bbc14b16ed 0x84c1574caf8296) (w 0x32ce19384d69963 0x79c5e08c1b0011 0x78c10182050026 0xd2c43d4cb583ba)) (q (w 0x1b7c080874a90f7 0x2b6a3d3c17b0f4e 0x1c0e34adb8af6 0x32e610a89ae996f) (w 0x32ee13181fd0311 0x32f611e824501f1 0xf6265fc1c10a05 0x44c5e14a9f953e)))) (q (q (q (w 0x41e083818c9983 0x17ba13cc27904f9 0x12ca13ec4050802 0x1f4103430b8616) (w 0x330e27587da880b 0x3e2662c11512e1 0x53c62c4cc7820a 0x3326058800898b3)) (q (w 0x1182665c3550599 0x2c5c2b94ccd8202 0xa4c14780f8999f 0x20360aa880c99a3) (w 0x62a669c635093d 0x2cdc5af4cd5807a 0x1026204869699af 0x153a34bc47d0a99))) (q (q (w 0xb742724cd9878a 0x12dc6698c9c85bb 0x2abe5578572993b 0x334e2608301095d) (w 0xd7a66dc4c31641 0xf6266ec507134a 0x31ca24dc55f0936 0x3e2639c8011042)) (q (w 0xa6c4044cdf8536 0x3844f582c10586 0x338e5e28b0e99c3 0x203a672c1e112a5) (w 0x153a670cce113d6 0x2072673c51d0476 0x11ca674c1d903ae 0x139a675c18d066a))))) (q (q (q (q (w 0x24642234ced9612 0x33c62c08cb899df 0x2c22679c5871405 0x30a41664b09801e) (w 0x2b1267ac4cb1853 0x161c3b44cf787f2 0x33ee1e2844699f3 0x122467eca270aa1)) (q (w 0x22aa67fc2450996 0x121c27348ab83b2 0x246e2ed891a9a03 0x250a681c5190ad9) (w 0x8e44a64d05835a 0xd6425a88849a0f 0x179450e4885903e 0x11ec2304a1d8ae6))) (q (q (w 0x2b6c0f7817688f7 0x23142bd85730b7a 0x2216228888483df 0xafa462c19b1381) (w 0x2492684c0f90476 0x1bc3f74d0b816e 0x343622889748fdf 0x71a687c4850fe5)) (q (w 0x119c19b4d1180be 0x1392016c157005a 0x8fc4c74157897e 0xafc68384678582) (w 0x90c66c4d1381ce 0x345e2288b5e9a2b 0x12ba58ecb1d040d 0x288a68cc16102da)))) (q (q (q (w 0x288e27284e7099e 0x25f62c3897d1439 0x2c9c10187c51765 0x196c4be4a1d8226) (w 0x7744bd497d8ef6 0x77c2b54bb3977e 0xdb44d64d1b83c6 0x1484281820507ba)) (q (w 0x1f145da49ad836e 0x347622584f6976b 0x29ba68fc07b0011 0x29be4058c9b05e2) (w 0x326c68182f10845 0xbc42a74d219016 0x28d651a85270922 0x118a691c12d0f71))) (q (q (w 0x18dc25e4d2581f6 0x120c1e38550897b 0x77c1014637846e 0x122c1664d2783b2) (w 0x22ee17c88ba8917 0x1f6a694c1050fb5 0x16143b44d2b81f6 0x11f40cc89569a5b)) (q (w 0x17b437f4d2f8462 0xd2c4434d318e1a 0x1d8c1fb873a910f 0x2df65be80dc9a67) (w 0x13d269ac43517b5 0x17b43584d378696 0x2ed269dcd351a73 0x34ec35f4d3d8222)))))))) (q (q (q (q (q (q (q (w 0x27fe0a789fe9a77 0x34ea69fc0b51885 0x59406e4d3b8ffa 0x17b2621c2911886) (w 0x59c1334d41874e 0x6326a2c16f1a87 0x34ec3594d47807e 0x3e424486e09a93)) (q (w 0x35361b083ee9a97 0xcda5d6c03f1759 0x8441594d4f859e 0x17bc13c82b09aa3) (w 0x176c1d083431aa2 0x2726a8c77b0bda 0x34d43584d53873e 0x355e1828d511aab))) (q (q (w 0x2dca6acc6bf0d4e 0xf445b4d5b886a 0x4a46218c2e916f 0x15340488093040e) (w 0x3e26aec2370a9e 0x372621c9391886 0x35861338d5f804e 0x1aec6b1c34b1205)) (q (w 0x243588c4907ee 0x215405180b50172 0x1ad422a889a9acb 0xa4412d80f9090a) (w 0x310c0048d6104da 0x14c455d80690aa2 0x7040d98d5d0a12 0x226e11b8855034e)))) (q (q (q (w 0x24407c81290aa1 0x814101828d0522 0xc146b2889b04ca 0x1afc6a48d59046e) (w 0x310e26484ae9137 0xd62232c2d108c9 0x3b227dc4fb09fa 0xe7c502489b9136)) (q (w 0x28162a685510a12 0x3526166848d0aa1 0x63a44dc89b0d55 0x226c3594d59807e) (w 0x3576589881c9137 0x153c0ee89a10f05 0x31f43c082bd073e 0x90c35f8bab0af2))) (q (q (w 0x2eac63d4d6181c2 0x359e16f86bf0d7a 0x2f8a6b0c0e11ac2 0x13c04e4d69833a) (w 0x34e405f839f00aa 0x99413180311a6a 0x38412186bf18fa 0x34d60708d671ac2)) (q (w 0x3586535816111d9 0x81a5e0cbc101f1 0x34d444d4d678252 0x4cc667489b8d66) (w 0x35b624284709ad7 0x1a9c3558d570d7d 0x34c06682649aaf 0x14c26b7c0ed01a7))))) (q (q (q (q (w 0x26242a74d7186f2 0x35c418283f1046e 0x35bc69d889b1aae 0x1d0a182cd351136) (w 0xc14359489b8aee 0x10f41fb8b84860b 0xdcc17883ca9313 0x26ea5c2c54f0a9a)) (q (w 0x2b543394d3b87ee 0x234433b46738b82 0x1d433845c18b82 0x281e50384f491a3) (w 0x63256ac14b0829 0x72a6abc10512ba 0x2c40668a391a06 0x35ac3524d6f852a))) (q (q (w 0x149c11e854e9ae3 0xa546b882669ae7 0x35be18280ed1ade 0x15ba6b8c5190cb1) (w 0x9146a4492d925a 0x56407c84c5144e 0x15bc2b681670a4a 0x34c13188151472)) (q (w 0x23ec07c4d49852a 0x12aa6bbc5191aeb 0x35240764d7994e6 0x281a6a4c3051ade) (w 0x1ac435d8d6f8696 0x35f62a785091af7 0x108c2b784cb0f05 0x1acc6be83c7144e)))) (q (q (q (w 0x8dc21a81a70382 0x35fe18282951a92 0x266c6c0c8150011 0xc1414a8d7f1b07) (w 0x3b46a4823710aa 0x314662888149a93 0x1abc6a487d101d9 0x22bc21e47d1886e)) (q (w 0x178c3b786210a7e 0x85444f853f8bbe 0x1aac35386bd074e 0x1f444198305052a) (w 0x22b427a45df81da 0x199c3c0864507e2 0x1ac435d83a70696 0x2a6a456c2950d7a))) (q (q (w 0x22b40764d49859e 0x10d40d385df0382 0x22b618287d11066 0x35fe119822901f1) (w 0x2a62615c2931855 0x1dfc303820b0f4a 0x1af41d3888b0f42 0x56425f84a519ba)) (q (w 0x15bc28480b102ce 0x15b41328263102a 0x15aa3d2c0d3052a 0x812445c28f196a) (w 0x1e940764d7f9afe 0x10dc45685df17d2 0xc143e88833086a 0x177e21b86af0d66)))))) (q (q (q (q (q (w 0x59c52f83e104cd 0x59c51d47a58526 0x307413147d181ee 0x22b61498a0a9067) (w 0x30ac505c1cf13ed 0x30761498d429477 0x114c6a1c4c5144d 0x326c1df84850cb2)) (q (w 0x6ec07c824511f6 0x13941c74d858a32 0x5842928a229b0f 0x3626149826714ce) (w 0x30926c5c48909bd 0x36241f08d8d8526 0x35cc1e384129b13 0x129c0ac4d8f9472))) (q (q (w 0x176460e83ef006a 0x2e42b682650ade 0x17665718417052a 0x36463bf88af0f01) (w 0xfbc01a84a70621 0x15b4681856f1182 0x2b8c20b82950172 0x70460e8b528623)) (q (w 0x3e4149826501f2 0x213a460c2330452 0x2f7c35f4ae386fa 0x307601580be97bf) (w 0x17ba2efc5df1841 0x100e2c984070806 0x35fa203cc2b1afd 0x161c4be4d93985e)))) (q (q (q (w 0x1afc1d38d389b2b 0x366621a8d978d7a 0x1f8a6cdccb90d79 0x9c411083f507e6) (w 0xac4159843d04de 0x1aa26cec5db0c32 0xe842f74d9f8bbe 0x368e0d389429b43)) (q (w 0x1afc5ef827512f9 0x2d04211497d886a 0x73c15184cd0ade 0x25f407683450d72) (w 0x369604486be92fb 0x1ae40e782a31849 0x10e40768417068a 0x1c440538694984b))) (q (q (w 0x25f46128da49b4f 0x36724bec6b31b3e 0x1af435483a70ef6 0x177c35784350d62) (w 0x177e3598bdb12fa 0x1aac2ef85870d65 0x3ec10582068bbf 0x2f6a4bec17b0566)) (q (w 0x10dc6104c25886e 0x8544df45df8bbe 0x15426cec6bd0d4e 0x2b3c1334d9f88fa) (w 0x36ae61580f89b53 0x1f466d587d101f1 0x343407c814b1479 0x340c3e8856e9b57))))) (q (q (q (q (w 0x2a546b98daa8fa3 0x36b60dd88329b57 0x24c4410831907b1 0x3124004431987ea) (w 0xc00280be9b5f 0x25c1bb884e9b63 0x30bc6474db3813e 0x2ec0044db581f2)) (q (w 0x2e1e1488b869b6f 0x1f4213ec27904f9 0x77407c47d19472 0x1f46d9899a9b73) (w 0xc00280c49b67 0xb3424385509b77 0x12242a84dbd944e 0x370601582e89b7f))) (q (q (w 0x10d46dd80c5029a 0x370e0338096829b 0x18dc4ab8201013d 0x289c2a78525059a) (w 0x109459d4dc5846e 0x29542f94b3b8546 0x289c6b985510a9e 0x4a43ed45f3846e)) (q (w 0x1f7a52ac5511016 0x3e26e3c0670542 0x4a464d4a5594aa 0x23c1028207039a) (w 0x24e4004803901ae 0x109411b8a5501f2 0x18c03d80968073 0x34843ed40398072)))) (q (q (q (w 0x3cc1518b3b1b8a 0x3e206bc23701ee 0x295603e89391b86 0x371c01cc2370071) (w 0x35c2f98a550166 0xaca059c417046e 0x1d6229fc5870a7e 0x120427348919122)) (q (w 0x370e1498cae94ab 0x371626382a31715 0x536582810d0299 0x2c16102807b19b9) (w 0x16745a68aa104b1 0x22bc1eb4aa18ae6 0x31ba457c34b09ea 0x14c42a74c6f88a2))) (q (q (w 0x37265f486ac9b8f 0x8441068077026d 0x35462c38d509b97 0x7ec0fa80791b95) (w 0x2d340998263034e 0x21126e5c5730b96 0x168c0564dcd8b0e 0x1844492804b0002)) (q (w 0x161c3d08dcd0cc6 0x1a9a000c2f907ee 0x2b66aa86af1aa2 0x1afa2d1c5871971) (w 0x4fc00040ad815a 0x15bc0e58a3a8003 0x2ee1f080bb1a06 0x1e945c88cff01f1))))))) (q (q (q (q (q (q (w 0x4fe6c785191716 0x115c0e5800516bd 0x363c05d8265027e 0x3ec3588dc917d2) (w 0x372c6cd81010d6a 0x4fe35b86af0b0e 0xe9c29fc2150a7d 0x22b450547a58d7a)) (q (w 0x4fc3d28d8f0176 0x1a9c6e486af0d62 0x12946c282628177 0x4fe5c58975098e) (w 0x28ee5e78d431ae5 0xf5205dc0bb0d49 0xfc426d84f70932 0xe343e886b903e6))) (q (q (w 0xb3c23a848508fa 0x115c1a5847308de 0x126607d86b70d76 0x152c4bb84750961) (w 0x340c25a8325144e 0x1ad424c85191716 0x184431d86450202 0x1dec3338dcb0c0e)) (q (w 0x11c224cc6b70f42 0x36ac242839f1a92 0x3e407d81010d6a 0x28f4099814b169a) (w 0x28ec35d87a10c0e 0x1abc1e88499027e 0x4fe2c386af0f4a 0x15ac2b684a51791)))) (q (q (q (w 0x12c65988b528933 0x1a9c05d813f0d49 0x12744c086628177 0x2e2c68184b507e2) (w 0x35d209fc2f90a32 0x131c2628a271ae6 0x1aa23d2c5191716 0x36a2056c0ad0176)) (q (w 0x15cc34685bd1aca 0x161c35786bf1b9a 0x365c35740bb846e 0x1f4405c8da88fa3) (w 0x1a342c385730b7a 0x2ec35e83a715a6 0x2aa205cc6bf0d5e 0xd2c51384f50a12))) (q (q (w 0x1aec0d386b11afa 0x8dc42a8d830382 0x27dc6c481ce8177 0x191405d83d11b92) (w 0x1f4635785870cce 0x7044198c2b1259 0x101c2b7492d8b0e 0x22bc1eb81a707e2)) (q (w 0x3ec5a644078696 0x99c4608133040e 0x2a6403784070146 0x19143d086110c0e) (w 0x9ec20144078cce 0x1da43c0821d0442 0x1ac42ec868d1b22 0xe9c49686bb080e))))) (q (q (q (q (w 0x1abc2c387d10d7a 0x199c32280ba843b 0x36cc40680088177 0x215405d84350622) (w 0x347a05dc6af046e 0x5546bf822180fa 0x9ee3ce8caf0382 0x3722188c88b16a5)) (q (w 0x12fc35c84070676 0xe9c13d86bb0622 0x1abc10e80bb0d7a 0x177c35280b90b0e) (w 0x2ee2c387f48173 0x25f2000c00102f1 0x15cc10ec5e50b7a 0x1aa2188c58704f7))) (q (q (w 0x2056c0ad0172 0x2ec2b980ff0b7a 0x10dc35686bf0b0e 0x635384330d62) (w 0x4fc6b98acf1479 0x18d42b985bd0772 0x1adc21b86ad0cd2 0x161c6cd84330d62)) (q (w 0x1adc00086a70d52 0x11840998a528003 0x19a43c28101169a 0x1ad423e89f68173) (w 0x142433284b50172 0x2f7c3dd854f08ea 0x10dc35684330d7e 0x40435a40b98772)))) (q (q (q (w 0x28f40d3809b03ea 0x91407c814b04c6 0x1a9c05c820b047a 0x161c6cd85730b96) (w 0x4cc65640b98d4e 0x36ac51e86b50177 0x1a9c1dc87a51476 0x3fc2d186bc81ff)) (q (w 0x161c35380010172 0x1fc18840018d52 0x635280ad0002 0x153a056c2451b7d) (w 0x3fe11e80b98a3a 0x33e209fc1011585 0x2b407c431184da 0x100e14680f88773))) (q (q (w 0xc4400044078522 0x1e960b485708003 0x2d223ddc9f71b91 0xd2c05747d18b0e) (w 0x6b468284f70096 0x16b42d086bb089a 0x1ad435b858d110a 0x4ec09e8211041a)) (q (w 0x7bc56d87d10266 0x1dec32d82750d4e 0x4d42c386670c8a 0x1afc06386a703de) (w 0x85456d404b8d5e 0x1afc353804b0d7a 0x2eac6ca8d9c8097 0x161c35f82750096)))))) (q (q (q (q (q (w 0x36f41e887ba8097 0x142429281ad1af6 0x289c690854f0d76 0x2bc1058bd0815f) (w 0x4d635385871676 0x191419d887b1b91 0x10942b686670a12 0x161c69080af0d76)) (q (w 0x4d40e786b9197a 0x280c34640af8d4e 0x1a9a057c587015e 0x1af435783a70a7e) (w 0x1abc352804b015e 0xd2c27b404b8002 0x369400040af835a 0xe40a687da826b))) (q (q (w 0x15bc293832701f2 0x10e416384250ada 0x35c0598d210be6 0x33cc3464039846e) (w 0x31ea01cc24f0072 0x11e43f140b38b0e 0xfd41f9856f096a 0x1dec31d80b307e2)) (q (w 0xf4c55040b38b0e 0x1adc105813d0942 0x142425a84bf0efe 0x2f541f8856d0ade) (w 0xe9c5f480b30d72 0x9c42c386690c6a 0x1eac35b40b384de 0x1ae42b784bf01af)))) (q (q (q (w 0x1ab421c833b082e 0xe435e824f0166 0x1a342c385730b7a 0x1a942c3876919e6) (w 0x12c00086af0bbe 0x1cd2000c311026a 0x303a01cc75b07ee 0x58c5fb404b82d2)) (q (w 0x17c3da40b3895a 0x140209ac4ff0a02 0x31ba09dc4ff1a22 0x3094000414d9272) (w 0x7be28e86968003 0x15aa106c0ab0b1d 0x4cc25a826309f2 0x112422b84a3093a))) (q (q (w 0x600086b28423 0x35e2054c0a90419 0x1aaa106c2cd098a 0x14742a640018002) (w 0x9c61638ac684df 0x15ba188c0fb16d5 0x218c12c433b87be 0x4b443a43d389ee)) (q (w 0x11e60808a5a87bf 0x1afa250c29d0a59 0x14fe359852d8af2 0x1a3435483f90a91) (w 0x161e3d486b68a93 0x24fa2d0c1331479 0x27ac070829f08ce 0x16b641d80f888cf))))) (q (q (q (q (w 0xb0c096812508dd 0xa645c845df847e 0x79c28045f381ee 0x15e43b047a983b2) (w 0x4f43aa47ab8b06 0xa144f247b58dea 0x14844d6856c8f77 0x6740cd8b108fa3)) (q (w 0x8144cd8d1e8fc7 0x203631c86a88feb 0x153c1cf852d0f01 0x21566cc82a703ce) (w 0x38434d84370d5e 0x15c461084350002 0x3662431c0010586 0x1abc43188858486))) (q (q (w 0x461084371442 0x1a6c42a48638d66 0x10d451086af1606 0x5a415a8c21086e) (w 0x2c64359800110c6 0x218e60780f890ab 0x1a72445c2bd0472 0x2e0435d83f9167a)) (q (w 0x115c3768a170d6e 0x15b425a84dd0a42 0x1e041f880f90ade 0x19a431a86bd074e) (w 0x10d421b86af0d4a 0x222c0cd8467105e 0x30840008b8310aa 0x3842d644678d66)))) (q (q (q (w 0x221415e45ad93d6 0x24c2376c4370d5e 0x1a3435f8ca9128a 0x8e45f486a901f2) (w 0x1bb40cd852d01f2 0x10d42d686ed8d36 0x308400084670d66 0x160c35c446790aa)) (q (w 0x1acc233878290ab 0xc040168cd288cf 0x27ac290842908aa 0x1ee40cd8bf701f2) (w 0x15bc2b5837902ae 0xb621a84bf1442 0xbf2214c9eb19bd 0x15241a183a10042))) (q (q (w 0xcac3c08be90d1a 0x14b424b87a10b52 0x10dc35784290d36 0x119c016843504da) (w 0x8635980011842 0xbf601085ad0001 0x119c01684350dd9 0xbf40108c210002)) (q (w 0x1efa010cb190d66 0xb6070893d13a2 0x1a3435e83f918f5 0xd0e5c182fd97d2) (w 0x40108c21005a 0x1abc0008b83105e 0x1e0c3598c21086e 0x3dc2908b90805b)))))))))) (q (q (q (q (q (w 0xb601686b28853 0x1eec233c9a10581 0x840168c7d1a6a 0x308421b86af0002) (w 0x274407c40218f06 0x1aca2a4c7bb005b 0x2e0c3c140218042 0xfe434645a98002)) (q (w 0xbf435745ad97d2 0x8fc49f882f086e 0x16a461080010042 0x16a60ce878285fb) (w 0xa9a17ec2fd0d65 0xb0c15e80e118fa 0x8fc07980f5033a 0xbf400080210f06))) (q (q (w 0x38418282a68043 0x1aca17ec2c3057a 0x24fc1a140218042 0x46108021045e) (w 0x1abc0008b83105e 0x2fa1a1cc21086e 0x1e0a376c265102a 0x245a1a1c6b30686)) (q (w 0x368c4ab48859606 0x32a413b8a0508fa 0xc142a4488b8d1a 0x10dc6cc86ae860b) (w 0xc14354888b0a93 0x1afc5f484370d5e 0x8411788850686 0xc163c18c210002)))) (q (q (q (w 0x8bc07085a90585 0x9b404882be8b53 0x4945028617040e 0x152434682fd025a) (w 0x8bc21b86af0d7e 0xc142d480f301ea 0x30841a180010042 0x860cd82bc8003)) (q (w 0x1acc1a1852d0001 0x8c44a887828003 0xaf43e889a085fb 0x8b44d08862860b) (w 0xa7c3c18305044e 0x270c1024305886e 0xe242b6806f0a12 0x181c1f886430416))) (q (q (w 0x1e843c089311b22 0x1af418286bb0696 0x1abc33883a905fa 0x10ec0ba80010d62) (w 0xbf614f8437086a 0x4342428c9b0fb5 0x19c42d6895e860b 0x10dc0ba80010d5e)) (q (w 0xbf6355843b05fa 0x1c721a1c2d10e99 0x16a619e8679075e 0x10f22d6c0cd0add) (w 0xbf45ed47d18b52 0x218e1158aa485fb 0x221634583af0ec5 0x1c3a2d4c4370b51))))) (q (q (q (w 0x231a19ec33d192e 0x222e21d86610866 0x1a6c21984090e5d 0xea469c44098876) (w 0x10dc35786bf0ce2 0x5d400088af97b6 0x2dca460c3d10876 0x355248bc43d07ee)) (q (w 0xc4c16c48c19182 0x1f441fb8884925b 0x1a2c1d4872e8fa3 0x1f463e88916910b) (w 0x4940968a0f17a5 0x1f3248bc22d01ea 0x351427247cd845a 0xbf617e88c09273))) (w 0x1aa460c3a90bd9 0xdee06a80db06f6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033811097),(5,103375185313602399407587406),(16,1085473625686343853),(22,8892199941072504553632),(28,9298212975316300472413),(34,13825851535),(35,117659959230615),(36,846853145309220565352855535686),(37,139104395698349),(64,118209782145162),(67,1099011912359174291),(68,8389140539),(77,16309379303),(84,1824007880823758854),(86,1121528812863299737),(87,111829881506892948957519927),(89,8707921672960839467182),(91,3383643),(92,1121529912375050421),(93,770185911937196079),(96,119859250954395),(97,3383607),(103,121508115734677),(105,995398333932773533),(107,166041960792238),(120,222104838832168),(127,1121529912375025817),(129,31131758528153741401669642),(131,792729753027199111),(135,623993417178057513059625566343),(154,9003105606937009922230),(155,32340684347767820887670790),(157,9003105606937009897652),(159,108202698242195238399959087),(166,601709892007956818701038461081),(171,139104396075184),(190,9187564022332975931565),(208,131954281685166),(209,468430992672481327),(213,17833685210871661313736710),(216,34456378341592113233592338),(220,846779546430816403),(231,139104932995244),(232,921139219441970303187357958226),(233,14020966716625669070901),(247,9187573055923462537397),(262,9335110971468507898056),(264,896345061634804591300392607818),(270,15975704609036243050543),(272,100615582834826),(311,1121529913448792245),(312,74962367014719950362878150),(316,1842040971433844776),(317,824241203771351087),(318,4612122918722896109608),(354,26911342668),(362,76473708765686172778922184),(364,932356187030143111),(366,8892389117549044465840),(367,138555109933185),(372,8486434630093356777606),(382,824229107063062575),(386,626472924033906962516938227881),(389,1058470171944239243),(392,127008760193063),(396,576514084724908058),(408,1121524415823773900),(412,9187577560622870315189),(413,1139540462795317436),(414,113256207958102),(417,8855473044873370263623),(424,9335151509361906786461),(428,9187577560622870315190),(430,75264155684704996470218931),(445,465519862336850895076083253388),(455,16107815009),(459,95668719845418),(472,136903762043084),(474,65894353330339971014918343),(475,1121523315976511686),(476,9187564034976889798809),(486,1117015867454570648),(487,7626502961104250170341420817875020),(489,34760233245086644238106650),(495,128105185681579),(499,66800641758581733673107611),(500,1121502422369714342),(513,851283145454321821),(514,828762947891437703),(515,103916399558813),(516,1134992874514653270),(518,123709890977992),(519,113643749955257344492765209),(521,139103053766856),(522,1085496717980573866),(525,123709890822301),(529,139103053611165),(532,9335147007963584495797),(562,108202661326189092844003375),(563,1085473625686311072),(565,128106460790951),(572,108203104088588605979025455),(573,891425031574052344718489354278),(575,53330676473881),(581,1085495617529675945),(585,5111781311226231937892171847663784),(588,626471413319574997075018350763),(589,63145347830456800377835441619514777626),(592,76473708765689469166059693),(600,9335169527061367193779),(605,911162559152462532824869011496),(606,37480832969660159670714408),(618,75264635363083714307678375),(625,4722884455657577693222),(630,7708172398800220013494626989596701),(637,9187573052623585460403),(649,7707632599821051413454918989324364),(661,1139545409590984885),(662,16912490593),(664,9298262511619103187123),(671,16913268865),(672,576527279736946744),(676,138555109793889),(685,9150593984535890436142),(696,132503836164269),(697,3539072),(707,166041960792111),(708,213856219643910),(709,1121528813870129327),(710,213308745809960),(711,222652312666118),(712,224851335921670),(713,224853617901608),(714,481918149437284378),(715,3449143),(716,38690090848700109735600184),(717,2810167),(718,3547451),(719,170982648586296),(720,8929070911221921120299),(721,66526963572791),(723,3416349),(724,1117010915289210969),(725,1950109220213071898),(726,9335115454173991379099),(727,3187015),(728,846779546028261515),(729,176474770718758),(731,31435871654542306642878486),(732,2482304),(733,38690090862199362336251929),(734,3547439),(735,11437787536558037327910),(736,1116998270905163831),(737,2332704912893443004169322554933270),(738,2066283061725920313382),(741,3547447),(742,3383611),(743,9298280542513307254996),(747,316950433453550340663233151036),(748,9335169514413695025309),(751,8523413681683813367961),(754,3547457),(755,27179778124),(756,3357685767219580125190),(757,1441220604597854264),(758,68725987041368),(759,27381104716),(760,1544791853705740358),(761,9335151511563211907253),(762,1508763056686776390),(763,70374046384198),(764,3514703),(766,22750593100),(767,3383639),(769,316947410253454002462005059606),(771,3514711),(773,38689205310399632647012378),(774,136903694680169),(776,3514715),(779,1121523865061171383),(783,16107962447),(784,3514721),(785,1008923974476701785),(787,103915929821352),(789,626471413208890032881827225804),(790,7084382990303103352984),(793,486447588594638895),(794,3481963),(795,1121523314298642585),(796,11585118278274758623261),(798,3088753),(799,792358097817877920941605396536),(800,576491542320398358),(801,3416435),(802,3449203),(807,1966287),(809,316950433453554850310979813432),(810,38690090862204860565749816),(811,3449191),(812,9003105606939157643476),(814,576529479028670524),(815,11806492703664504242205),(816,1117015867252736089),(817,4722848418613416312911),(818,576529479565672540),(819,3440768),(820,3473536),(821,38689869442725882091987023),(822,132505983885488),(825,1116992773347090489),(829,175930249584699),(843,1121530463808970936),(845,1135030266030686301),(847,131951865110556),(849,1134992874514653275),(872,9298028305192797995054),(886,8043627195683594010770),(918,7896134288640320413774),(935,8929260079443331440723),(946,252231818856939542),(947,2941231),(948,8590467132),(949,95668988403846),(950,436899747295928376),(951,3449209),(952,4464621029226359300152),(953,1094503917638443206),(954,3383599),(955,1103483076057931942),(956,13872496542763753201752),(957,3383424),(958,38690090808156164995727385),(959,576527280542253112),(960,70375254491224),(961,1966177),(962,3481959),(963,8929233021562488823895),(964,8486326530506415587462),(965,100617260703894),(966,1139516820946280621),(967,3088512),(968,544999334170386520),(969,9150666051479267770566),(970,1058448728514674830),(971,1360143716006092842),(972,828762948495417479),(973,869298094524981345),(974,1094478076094898346),(975,1080983767806124125),(976,3506304),(977,129204092354606),(978,16174784685),(979,11142887389289425362991),(980,133605830926517),(981,138554572284001),(982,1094477525801844870),(983,11806492736650255753272),(984,56221839824645732097507474),(985,1062978716488294539),(986,8855491099955487432747),(987,139104596893867),(988,139104396075240),(989,869297544567718041),(990,1139547611231568050),(991,106115288629401),(992,3121505),(993,1121530463808848073),(994,96768768655499),(995,972865490711117881),(996,2892097),(997,3481935),(998,1085473625350676640),(999,15033958529),(1000,871585959134056320821640306779),(1001,4612208486566060294173),(1002,4612231017210325770269),(1003,2842939),(1004,3416379),(1005,8929061902373466046630),(1006,102814874558598),(1007,76472675504789026187223188),(1008,76169447916704787734986908),(1009,1085473625753477297),(1010,139103322218696),(1011,1139531664957218976),(1012,100063276130355),(1013,3481903),(1014,28521652262),(1015,1396217599444312102),(1016,3449175),(1017,1121530463204679852),(1018,828762948696744074),(1019,29058523174),(1020,869298093920985248),(1021,1139516820342284448),(1022,136345952133207),(1023,136354474958935),(1024,3416445),(1025,9187573042176412975271),(1026,869293696008708264),(1027,26038927436),(1028,869296444989079705),(1029,1139547611231617208),(1030,11585393016545873379357),(1031,106114953126063),(1032,869297544769192109),(1033,1139516821147631770),(1034,103366643826827),(1035,436899747295928380),(1036,1058448728581857446),(1037,1062978718233223343),(1038,1085473625686343855),(1039,1094504467595583658),(1040,3416411),(1041,2842967),(1042,16912490617),(1043,16644055105),(1044,16644571265),(1045,1139547611231748312),(1046,15772475506),(1047,16644833409),(1048,136355549806721),(1049,8633923006042299809964),(1050,1085494517078286505),(1051,73753441096000287909757084),(1052,1121520015226888345),(1053,1085473625686253728),(1054,1139543209829310624),(1055,8523265060698026549423),(1056,1044962120432017583),(1057,1134992872366907451),(1058,70377133318173),(1059,13208413754460270542886),(1060,128650578813027),(1061,133056611278947),(1062,8634085096041432768608),(1063,116560246309013),(1064,869295345141883022),(1065,869297544702107818),(1066,16107184225),(1067,119853948723275),(1068,3481969),(1069,34760233285634986286137366),(1070,129206173802669),(1071,94905289007702009469853725),(1072,74960522106096258035064984),(1073,1139547609419407541),(1074,132503567728809),(1075,8486484158686758821927),(1076,1670866251771428886),(1077,103366643761203),(1078,4722911480553876947000),(1079,131955757424726),(1080,1121520015226929305),(1081,102816753819802),(1082,98967926169768),(1083,73753441168057331587858579),(1084,66801195268999683409158331),(1085,111829918476942290041921591),(1086,138555109056627),(1087,55617229250801190030196882),(1088,1855553419583381533),(1089,1441222257891876893),(1090,9298122867041077305433),(1091,111830250545370408986271794),(1092,1053944579265749130),(1093,1116976276981891161),(1094,14020088508102268911676),(1095,5111763965556690314089785361506460),(1096,9150639005139001606187),(1097,8560298174177856389209),(1098,3121467),(1099,1085496717980852429),(1100,129207784136843),(1101,1080987064529297504),(1102,129207784038539),(1103,1441222257623441463),(1104,930969599633454664084024131609),(1105,1139543212648317098),(1106,1139544862318485724),(1107,105561236906039),(1108,13651108582383788974135),(1109,139102986346675),(1110,1139539910891774106),(1111,138553096077409),(1112,32644945066126123295170586),(1113,139104060407989),(1114,103915594293390),(1115,932341341543014539),(1116,11585073225236054728730),(1117,109411771653779054783848495),(1118,3416427),(1119,139104060145781),(1120,563003285842878489),(1121,1085473625686335657),(1122,132506923311277),(1123,9150566928848098377817),(1124,9298248997517256466510),(1125,1139544860908855483),(1126,1040430481714544807),(1127,1657391190910009447),(1128,83568722632727),(1129,121510599155912),(1130,1117025214578606280),(1131,136904298930380),(1132,623997044361407791259610415304),(1133,1121515066820534441),(1134,1058442130840731787),(1135,1914089222441615402),(1136,106115020226720),(1137,1080970025589129376),(1138,74960522106096258303393944),(1139,131956025802831),(1140,1094477526070509718),(1141,1094477526070542490),(1142,869297544030929050),(1143,106115221528736),(1144,139104060383445),(1145,8634098642579275219111),(1146,977398780709625990),(1147,133605831188693),(1148,1139544861244612796),(1149,136905573990569),(1150,1094498968359362743),(1151,828762948898046099),(1152,563016481593032760),(1153,576511335945879578),(1154,576511335945879626),(1155,1099011915513651410),(1156,1085471426126151848),(1157,1441257444344832056),(1158,1053937981860438171),(1159,1135037413930541228),(1160,1085497268072095913),(1161,13356005721448725102666),(1162,136905372786864),(1163,76171513983567890065268905),(1164,123709622419609),(1165,226507516026905),(1166,9298280541963685781725),(1167,8523206506205483950226),(1168,8892375597952793968813),(1169,134702725243050),(1170,12765709902292852490266),(1171,1099011914909311159),(1172,1103511113872875695),(1173,1085494518957400233),(1174,579421832480597857292998754439),(1175,1035925232752582790),(1176,3408000),(1177,563016481593065532),(1178,38690238436157450242162748),(1179,8670987639222433071242),(1180,1085470326346064026),(1181,2629760),(1182,869297544769020057),(1183,1139516820946133145),(1184,837765199746654355),(1185,576493741612089370),(1187,4722911466257004249113),(1188,1121530462130856089),(1189,132504104698025),(1190,1013416031648415897),(1191,111834567592453638510764082),(1193,66498447197157976790245524),(1194,75264635363109005894017224),(1195,8486331036855090659496),(1196,131956429144110),(1197,13208413754460270772294),(1198,824256049930616982),(1199,576514084792098841),(1200,1966159),(1201,1013430876934512793),(1202,950360688727310483),(1203,129207784259659),(1204,1121523315976634537),(1205,1121523315976364201),(1206,73450914556265487358607560),(1207,8560329705974331457736),(1208,1040455772629418119),(1209,134702725243034),(1210,9335174031210683580598),(1211,1121530463808970968),(1212,1139547611231781084),(1213,623997044361407791257462669479),(1215,1121529911972389045),(1217,9298276039463033012434),(1218,1121528814004240556),(1219,1013429226123526328),(1220,106393515834315405110550616),(1221,8707921672962785788108),(1222,1139544312227045589),(1223,1085473625149415592),(1224,1558330689396105298),(1225,1139544861982859464),(1226,1008925627905581208),(1227,13873000952519625441368),(1228,136905372827879),(1229,101167352135815),(1230,1121530462130938039),(1231,8389140509),(1232,132504104632497),(1233,9335169526511208865992),(1234,133605831123122),(1235,1135039612953886861),(1236,9335151511563212128460),(1237,9187573055923462873301),(1239,8590467128),(1240,8892393559566422908984),(1241,133602609111123),(1242,134156726722611),(1243,1139540462862344379),(1244,828762948696940713),(1245,576529479565541436),(1246,136902151184556),(1247,70373106745400),(1248,132506923172013),(1250,9298240006267967611082),(1251,76171292834334579537576138),(1252,792729752087707787),(1253,1666466560019808338),(1254,103674724075314193145274424),(1255,8855306451275415355552),(1256,1085473625619144864),(1257,76473745650166570851860680),(1258,136903694680181),(1259,1139543212648267957),(1260,103366642786331),(1261,3039579),(1262,544757697290793403921059741836),(1263,76171477315286115515269330),(1264,1504250109599760391),(1265,1094504467595583690),(1267,13624508557),(1268,1139544311555645621),(1269,106115020071065),(1270,4464548965583463874585),(1271,127008761258150),(1272,819750801304248454),(1273,1139516821147566234),(1274,12765628834750780792858),(1276,73450951463264434129682638),(1277,8929066404872709161106),(1278,1139543212648243404),(1279,846779546028187787),(1280,1058449279075721355),(1283,576524531696025650),(1284,76171182131347189529133243),(1285,1139547606465912911),(1286,9335169527061703000269),(1287,1094477526137757862),(1288,65289816507438526505386137),(1289,1441253594174595132),(1290,1121502422705299632),(1291,8560329705972183711912),(1292,73146875099735434166681735),(1293,136905572950073),(1294,1040432681274704047),(1295,175934276632641),(1297,1121528812594921645),(1298,1080994218401956011),(1299,136903761952921),(1300,76171514204273961841959128),(1301,9298280542513911234761),(1302,132506923630797),(1303,1139539913106604205),(1304,1053963822531436699),(1305,1121523865061171353),(1306,626472924366146514227314466984),(1307,1139539913106481325),(1308,1139547609687875765),(1310,8929070911221921120426),(1311,576524531696156754),(1312,132506721919145),(1313,1121529912375042229),(1314,623997044361322215168565248160),(1315,9298276039463032750258),(1316,1139539913106366621),(1317,1121523865061089449),(1318,9335174030111171870889),(1319,1139547611365474472),(1320,1103514961828012178),(1322,132506654736553),(1323,4612122917624928018491),(1324,977398780709626007),(1325,13208386729564038815782),(1326,96720817879224517306884156),(1327,139104597278893),(1328,1094478076094898330),(1329,1121529911972421813),(1330,1914087023150121030),(1331,1139544862318100653),(1332,76473745663681218024734920),(1333,869297544769175725),(1334,119305401016411),(1335,76473745663680668939780273),(1336,136901546647657),(1337,1058462474557808840),(1338,1121515068766748853),(1339,1139516820879220912),(1340,8265136760399987286172),(1341,8744810635517526139046),(1342,111230362982074064168689772),(1343,1121502422705299616),(1344,130305752514731),(1345,1121529913046376658),(1346,1117015867454570701),(1347,851282596369686674),(1348,9298276040561604960416),(1349,132504104575136),(1350,1094477525197996179),(1351,869298094457921712),(1352,3039575),(1353,1139543212782157992),(1354,1121523315305160857),(1355,626472622208523650349258932396),(1356,12618090910408166268950),(1357,12618090910408166268998),(1358,8965964399367460831366),(1359,27808651491857247890653210),(1361,626471110866718633786099810516),(1362,1139547609419415733),(1363,1139547609687883957),(1365,1139544861915709645),(1366,1139544311153000629),(1367,576493741612023834),(1368,1085495068377907400),(1369,9187523502581115920545),(1370,1121523865061171369),(1371,9187460452737296728210),(1372,1139544858761240749),(1373,1135041812513890484),(1374,76171514204269013099806900),(1375,106115288719532),(1376,131953543487662),(1378,12765561280206010277917),(1379,74962367014719950362837190),(1380,1085464278965002382),(1381,1062978718233125003),(1382,131953609793590),(1384,113261912399926),(1386,1085496717980688557),(1387,1058448728716075162),(1388,1094503917571096746),(1390,114852675792881974466011165),(1391,11806492703664504217625),(1392,102816485294234),(1393,134702188167317),(1394,38689205305894383349112858),(1395,133605831155925),(1396,1094503917571219669),(1397,67706930276891641863389332),(1398,1085463729074946190),(1399,981904030141407378),(1400,8486322025257252274310),(1401,8633913992245169733770),(1402,1139544860908757149),(1403,9187564045425740357849),(1404,1044962122311000233),(1405,1094478076094881962),(1406,8670987648019868237962),(1407,1094478076094660755),(1408,869295895300276381),(1410,601707171445247327774319198361),(1411,139102986313901),(1412,1049465169229701263),(1413,128107668996300),(1414,9298194954321929101383),(1415,1040428282691272873),(1417,106115557187752),(1418,103366643761299),(1419,29058523178),(1420,1966304),(1421,101167351849095),(1422,1360188254817796143),(1423,75264635363083714307678358),(1424,132506990272685),(1425,98416425255046),(1426,8966135548799832473746),(1427,1040432681274695830),(1428,8523413684433464967302),(1429,8634085135073625366571),(1430,130305819254922),(1431,1040450824424702118),(1433,1085473625619234989),(1434,75264635255000071962632344),(1435,127008760782983),(1436,1139547611231699154),(1437,139101979648157),(1439,13651113095330943262770),(1440,136905372827849),(1441,846779546095444138),(1442,129207784546474),(1443,846779546095444141),(1444,70375656841263),(1445,16107962574),(1446,70371898638374),(1447,6936818043812968784040),(1448,1966286),(1449,9335169527061367193780),(1450,8892118868581959295122),(1451,824256600088977543),(1452,9298276039463032791218),(1453,132502963724459),(1454,102816283992218),(1455,8523413693231168536710),(1456,1094503917571063974),(1457,8486466149785069477952),(1458,102816753819818),(1459,9150666051479267508390),(1460,101716571013289),(1462,76473487157030168680571050),(1463,995415378779332754),(1464,6862977020473640075402),(1466,139104395583661),(1467,1139539913509134509),(1468,1139539913509036205),(1469,842269349196808334),(1470,586850076478099532079491612810),(1471,833266548525547670),(1473,139104932995265),(1474,75264635291046463315312792),(1475,842268248611438731),(1476,1135026963334570077),(1477,1139547611231781052),(1478,8486321992267675230262),(1479,869297544769216672),(1480,9335151511563211866284),(1481,626471413208682846405227020459),(1482,833262699832221838),(1483,71032730812578761746538634),(1484,869297544567799968),(1485,1058470170803527855),(1486,131956026753114),(1487,1135028616763613340),(1488,1121502421899878560),(1489,128651249983597),(1490,9335133493863080468661),(1491,995413179554291858),(1492,123709286932626),(1494,1040445325188653191),(1495,96768768532615),(1496,130304208887976),(1497,623997044361407791257462661287),(1498,828762948562706598),(1499,1085466478122492072),(1500,132503232192687),(1501,130304678682797),(1502,1085496717980590253),(1503,9187577558973266985127),(1504,1103484724587069579),(1505,130303873360038),(1506,70729023428980979902275750),(1507,1053944579802652841),(1509,1139516821147680944),(1510,1117024664621359272),(1512,6510092344),(1513,623997044361371742119478616244),(1514,53332488683585),(1515,13355929156955920621615),(1516,136905372410025),(1518,1139545412074275037),(1519,138553095626845),(1520,9335174003719671251113),(1521,136905372336297),(1522,1094503917571219657),(1523,136905574195369),(1524,1695834),(1525,132506721837225),(1526,12684623937),(1527,1139540462861811777),(1528,576524531696156722),(1529,136905372663977),(1530,9335174030110500815065),(1531,8707921672960638042284),(1532,1103480874954039442),(1533,8523413671788208767118),(1534,1089999768255258822),(1535,1121523863249158325),(1536,932341339932188806),(1537,9187523484988258820246),(1538,114852565094406981989916701),(1539,1094475876803190950),(1540,9298240006267967209642),(1541,846824135148410040490903928854),(1542,74962292980016535538368664),(1543,139104395591853),(1544,981870491076845706),(1545,1008927823371657368),(1546,846779545692528779),(1547,8892199942172486009000),(1548,132502896615595),(1549,846779546229465235),(1550,981870491076804751),(1551,70729281732942006387622062),(1552,1835214),(1553,968375087236792473),(1555,5111781311830583955540573393682601),(1556,1085484072120484009),(1558,133057014775922),(1559,842273747646120104),(1560,869297544769167533),(1561,9298249016208954138736),(1562,869298094524981417),(1563,1121502422705234089),(1564,8043694750228364476572),(1565,113643749955257346237980728),(1566,1058449279075877039),(1567,1094498966211616915),(1568,6789226074074460078218),(1569,1058458625931321514),(1570,129758144053323),(1571,896317493198766215),(1572,1094477526137757831),(1573,6899911046515666509959),(1574,1835087),(1575,103367622207080622914215958),(1576,9334894773395344654475),(1577,1139514622124433576),(1578,8154424767462272884882),(1579,1139547609755197624),(1580,842270998598623371),(1581,824254950485901447),(1582,851276548451647627),(1583,842274297670353043),(1584,828762948696760467),(1585,8670987630975357599883),(1586,9298240006267967250602),(1587,1843290),(1588,1040432681274720431),(1589,8523238036351483216022),(1590,7121285486749288890539),(1592,8389369885),(1593,8458366497383761163934009743867930),(1594,601692661014597148005957599258),(1595,5111783787408689352836095596200105),(1596,113256610586695),(1597,576527279267217495),(1598,123158255870139),(1599,16309346410),(1600,15503081578),(1601,9298280542513306992820),(1602,76171514204268461733347497),(1603,1013416031379914905),(1604,1013416030842986649),(1605,136901614297260),(1606,11437499272096421175318),(1607,1139513522210095258),(1608,824254950418882710),(1609,846779546028318867),(1610,869296445190471852),(1611,14429143118),(1612,8486430115490425069607),(1613,1139547611231748280),(1614,563012083009732650),(1615,828762948898177171),(1616,9335174027362258354361),(1617,8633913996085943459883),(1618,70729023428980979902242951),(1619,75264524642109965081100456),(1620,85768014356507),(1621,1139516820946329760),(1623,8966176069101918019757),(1624,11806492703664571342873),(1625,1135039063398908045),(1626,134702725259445),(1627,837769598330101899),(1629,56826413437437686773571754),(1630,136901614207129),(1631,1099011913835569335),(1632,1067480117562171565),(1633,6863017558368784269427),(1634,1040455772629491847),(1635,824257699600760999),(1636,842259452384067718),(1637,1094495120135913672),(1638,13208337187768711438383),(1639,8590319658),(1640,139100906021032),(1642,932341891634380939),(1643,8523413693231168536719),(1644,1121530462734844057),(1645,132506923163821),(1646,8966135553199758000274),(1648,106114617417881),(1649,579425760714622238660811366566),(1650,544755279439176704206725972125),(1651,1121529912375124149),(1652,1085473625216540847),(1653,8523413689380864647334),(1654,8892366571509669748870),(1655,1013430876128936089),(1656,8120705079),(1657,53330676506653),(1658,9335137999113585819817),(1659,12765583798204147130397),(1661,1121520017038639257),(1662,1121523864255791257),(1664,136905372541104),(1665,1139547611231649980),(1667,1013416031648391321),(1668,9187347846801076322464),(1669,15237573608169932406810),(1670,9335174031210683621558),(1671,9187577554022981533865),(1673,1085491218207965337),(1674,1121530462734917785),(1675,73450914551752541345202310),(1676,129206173704365),(1677,139104060121269),(1678,13651108587333000773682),(1681,1139543212647915689),(1682,1612380482799722566),(1683,103916131229862),(1684,73146875104243433854066857),(1685,8929061902373466046503),(1686,7583834172),(1687,616566985941803192001534238888),(1688,9298140903428007329856),(1689,9298276025712023183453),(1691,13651113095329869389874),(1693,4722929496601251242044),(1694,828762948562706567),(1695,6899906535768945041547),(1696,563016480385097815),(1698,130304678666394),(1699,932341891634348167),(1701,75264229273503114548084790),(1702,599229478014840648822615654546),(1703,113813010628679),(1705,828746454143238233),(1707,824254950418858126),(1708,932341341542989959),(1709,138553162956897),(1710,8892199941072773046440),(1711,66497856824778177679360139),(1712,869297544769151130),(1713,4722884447410435317786),(1715,1049439880529387670),(1716,136905372475561),(1717,11476664367),(1718,1121523314097201318),(1719,4722888963654446407730),(1720,76473745663672971553325268),(1721,1139547609419391129),(1722,1121530462130831532),(1723,9335174031209408135340),(1728,846779546229424262),(1731,129756197945441),(1733,136905372827817),(1734,1139543211641364653),(1737,6899906536868456636566),(1741,136348032311351),(1742,1116992771736477756),(1743,1121528813870317752),(1744,1837521980254511180),(1745,806214706070511642),(1746,16911966267),(1747,8043708243427744768027),(1748,1360190454109519919),(1750,73450877464594764864536748),(1751,8965959894120512241802),(1752,119857237680263),(1754,9334894775044209442970),(1755,986391133134340230),(1756,134702188298408),(1757,119859250946183),(1760,69520872489724779594604678),(1761,9335147005211651268781),(1762,9335174031210683146397),(1763,623997043402050974995499638963),(1764,737358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084754,get4 s2084754 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084754 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202c573848d0795 0xda41e749459936 0x11dc3c8831d0ede 0x12821e7c7810cce) (w 0x3447444a181ee 0x25f614480ea92a3 0x260615e829b01d5 0x1f4439e88c71311)) (q (w 0xa6c01b80dc8fa3 0x231e15582fc806f 0x262637c813d0eb5 0x31da4d6c1b3183d) (w 0x824e1c22d01ea 0x2ae45c84021853a 0x27de28c8bbe93cb 0x80c4ab81250579))) (q (q (w 0x28160ee81cc9407 0x8141038125185d 0x67452a4a219796 0x541ca88f49477) (w 0x67e0b6819e872b 0x185a47fc07b11fd 0x30cc59f4a5388fa 0x19923aac75d0eaa)) (q (w 0x4b42374aa1896e 0x2445104aa9821a 0x8bc14582bf0c2e 0x6e00d81369573) (w 0x1ca209bc0f3111d 0x1baa394c6850752 0x20ea375c6750752 0xc7c518483b8536)))) (q (q (q (w 0x28c60b88cb2911f 0x2e92561c0b5170d 0x2e0c2504acf83be 0x2b4e1158c028943) (w 0x321202bc0571835 0x16141594adb81ea 0x2c462448d2e9607 0x18aa4e1cb831385)) (q (w 0x71443b462b8832 0xc1611a830490ef 0x34ea2ccc5850b31 0x8c45e94b318af2) (w 0xf9e1f38266967b 0x8425b5c0f5184d 0x147c3154211892e 0x227e2c0889e8c57))) (q (q (w 0x1d32182c0f50609 0x1d561a2875f0eaa 0x2a3a572c0a715c9 0x5625b9c2991582) (w 0x89c6554b8182c2 0x2e961d58670970f 0x26842734bab8d5e 0x2f3e63c86b49793)) (q (w 0x9825e9caf714a5 0x3e2130c0a3034e 0x245e0b48285122e 0x2cf607a812d1679) (w 0x7640f38b110a99 0x5bc6044bdb8462 0x1a7405387329807 0x233c31e87789837))))) (q (q (q (q (w 0x1de608288188c7b 0x2d9a40cc1bf0011 0xeac34048cf8226 0x124c27247258e4a) (w 0x66447080f88927 0x1fe260fc7cd0d4a 0xd143a447f98536 0x309e07a8d28984b)) (q (w 0x30ae14d81910579 0x3012580c2271601 0x8b409b4c0587fe 0x308c075413781ea) (w 0x26e64dc89569867 0x1af25e2cbc50311 0x2e9435e4bab9756 0x31be0ca82c2974b))) (q (q (w 0x296a63bc78d01f1 0x32a43584c7981f6 0x32ae5c380f8990b 0x32b6101817f04c5) (w 0x32b2659c14301f1 0x88c3b84cad985e 0x99c1498db48ee3 0x32e40a48db49973)) (q (w 0x16ce2d982b09973 0x9aa185c1530615 0x284a669c151037e 0xd2c68e4a1384da) (w 0x334e669800899bf 0x1afa67cc0ef01b1 0x268c1664cff8bda 0x341608281889347)))) (q (q (q (w 0x176c31f4d11832e 0x17c4b2463f8ef6 0x347645581cc92cb 0x254a68fcb630df5) (w 0x16c61f495381de 0x1adc4fa86ac987f 0x25c608b89709a43 0x444579c03f15e5)) (q (w 0x1ae43b886709a53 0x63c0958cb28ee3 0x133c07c4d2f831a 0xb1c26289929a6b) (w 0x9ae0a7826a9327 0x165269cc48d1495 0x1ac435b86a91952 0x350e46886ae9a77))) (q (q (w 0x1d32568cad10dc1 0x9fc446474d867e 0x23ec31685009a93 0x4945f14d518a9e) (w 0x3556653847d08de 0x2cd628c8b351a05 0x14161b683790a09 0x1b26b2c14f15e1)) (q (w 0x35e604c809f03c2 0x1d826bdc5c10da9 0xc326bec57d0aea 0x16ac309430d863e) (w 0x15d42bb875e8b57 0x1ab433186b69aff 0x19ec3554d838d62 0x29c13b8a9e9b0b)))))) (q (q (q (q (q (w 0x368c63a4a9f85f2 0xb1c164842698eb 0x363e28e89769b13 0x30826c8c19d1741) (w 0xc9446a4d95885e 0xc7c68c866c9b2f 0xaec05c80f89b33 0x122452540b98336)) (q (w 0x9dc0538c749b47 0x153c10587ae98eb 0x1ae23d7c55d0a12 0x231c3534ba39746) (w 0x36ae35a86b31692 0x236e12088db1741 0x22ea6becd7d0ec5 0x8fc6374db3896e))) (q (q (w 0x244e17c891298df 0x1ae253cc2c714f1 0x1d026dac6bd0afa 0x1a9409e88910afe) (w 0x15842814741849e 0x36fe65482549b7b 0x372e15582fd0d65 0x343e07c8d0f08a5)) (q (w 0x1d64382889f0dbd 0x13fc2248912913f 0x35fc6be4dcd868e 0x1afc2bd86aa9afb) (w 0x1cf42bd86fe9aff 0x37462bb86b89b9f 0x2a72659c1bb1965 0x16e46d44a9d93fe)))) (q (q (q (w 0x1c7467886d68b73 0x99c65982649b53 0x29840188cc89967 0x20844c84dd38f3a) (w 0x332454e499184ca 0x244c35c4a9d93fe 0x11c2664c6bf0d6e 0x2b0c07c4dd5824e)) (q (w 0x1c1c67886e09587 0x17b436d46e18ebe 0xde465f4dd78dca 0x1e043594dd986da) (w 0x1eac44d87489bb7 0x20a46cd86aa8f57 0x226e67886bc9053 0x2392414c8290d4d))) (q (q (w 0x36c413248e391c6 0x215e42b86b699e3 0x29ba6cdc1991b59 0xc43ce4a6f8256) (w 0x8cc07c4dad94c2 0x1c76464871c9bbb 0x225660288950c71 0x3e46178b650409)) (q (w 0x4145b482069193 0x3462d4b699192 0x316e62e85b0980b 0x2ad262ec12b01f1) (w 0x8ec53a4ab58912 0x90455e8ab494eb 0x2af65c180f50912 0x1652519c3c51465))))) (q (q (q (q (w 0x4ac3164ddf814e 0x1a5c27387f31916 0x133c260845308fa 0xf045348d7e8c5b) (w 0x378e303838a9bc3 0x12ba6f2c57b0d7d 0x241838329004e 0x46c02280470032)) (q (w 0x66c07c81b7037a 0x10c41728de10332 0x266426f84530912 0x13fc46b862d09ca) (w 0xf141e083b30a06 0x1166a186a68033 0xbd419782d10d69 0x5ec0998c99095e))) (q (q (w 0x18142de87cb02f2 0x11435783890c12 0xe7c0cc8b110d4a 0x1bf208dc3c50766) (w 0xe1a172c72f0af6 0x2c343a983078be2 0x347c1838702870f 0x46c17283870af6)) (q (w 0x10c4260847509ca 0xecc1cf845315ee 0x373a08dc8d70892 0x18d424e82f9085a) (w 0xc1e03a83890c0a 0x19dc38286fb0daa 0x1b94183871e870f 0xe1c2bd875b0d16)))) (q (q (q (w 0x1fcc64582e50862 0x1a5c22884b5099e 0x235c08d899908fa 0xecc1cf844909fa) (w 0xd1c1e08a69078a 0x10b432c40198032 0x1b5200cc3b30032 0x1c0a08dc6e50af6)) (q (w 0x311a183c7530af6 0x6743554387802e 0x137c2678de501f2 0xf0453488d709ce) (w 0x6600c85430a3a 0x13f668084871565 0xb3426080b909c9 0x2e655a844709fa))) (q (q (w 0x3e227ec19b1445 0x3e22f8c6590a3a 0x17c422986059b1e 0x2ad4217842d09fa) (w 0x29a205cc0190172 0x317227ec5190f86 0x5b42a585510a3a 0x18b66808b41090e)) (q (w 0x154426f812b1a69 0x1d6e31682cd09ce 0x1a944dc81a30235 0x3e427c8a230326) (w 0x46e183851d0892 0x68e35f8d850d51 0x99c06b87750bb6 0x2d1419483150066))))))) (q (q (q (q (q (q (w 0x5840b4819302d6 0x46c2f884cf1446 0x11d4244847d0a8a 0x13f4218851d0eb6) (w 0x10bc216862d059a 0xcba06bc0190172 0x1bea08dc2d10bea 0xe32267c71f0af6)) (q (w 0x8f42818045068e 0x17c607c8c8b03ae 0x17c468c82f50235 0xb4422f862f0c0e) (w 0x112422984c109ca 0x153c32c830708ea 0x35c4bb854b11f6 0xb94216862d059a))) (q (q (w 0x2e427e84cf085e 0x35da00cc0190862 0x340c26680b983be 0x16dc35340d792f2) (w 0x1a9435786b5179e 0x130c22981351686 0x1142728bb101f2 0x34544ce82bb056e)) (q (w 0x111c06b8d7f14ea 0x152c23a88fb1356 0x10bc28d854f0416 0x1aec00c83bb0862) (w 0x1f9446b862c8033 0x121c3f240d7883a 0x39441d411b8a96 0x23dc4e0845285cb)))) (q (q (q (w 0x339c07c819b1356 0x1aec06b8d7f156a 0x20ec21543078032 0x66c3368441060e) (w 0x35fc6738ab501f2 0x10b435d801901ae 0x47a00cc019087e 0x26f46ae40d7801e)) (q (w 0x3c0c58b5b194a 0x47e5f18915023e 0x3e40ad823b1ab9 0x47c3e2818916b6) (w 0x1f5c562411f97c6 0x133e221854e860f 0x39415384fd83ce 0x5445c1881d0586))) (q (q (w 0x3c67645b7823e 0x16dc2f8c1890316 0x62a2dbc915137a 0x13842fac1891612) (w 0x47c2db84c3028e 0x16ac562411f922a 0xd2c65483ff04ee 0x1ac434686bf0d52)) (q (w 0x10b400c80e51706 0x1aba270c42f0d5e 0xa1402b45ab885e 0xfa4625808501f2) (w 0x5f44e18c2f040a 0x56449145b78462 0x1abc5e7832e8c5b 0xbd40998b170bf6))))) (q (q (q (q (w 0x1ab431684ab04c6 0x10c427584550d4a 0x10bc2a8854f09ba 0x13ac55e80f9057a) (w 0x1c2708b330032 0x2bdc22b432f8886 0xcbc23e8ca70aa2 0x39c270842f0b6e)) (q (w 0x360400c84eb157a 0x10b40728cf109c2 0x774267432f89c2 0x1384599832f01f2) (w 0x2c4c00c84eb157a 0x138400c84eb157a 0x17ee5d884e4865f 0x8ec15d82b7147a))) (q (q (w 0x10bc2db832f0482 0x39c00c84eb09c2 0xcbc0cc811e865f 0x13ac270842f0b6e) (w 0x1afa08fc0e70032 0x8ec51e432f9ba2 0x2f2a270cbcb0516 0x3ec23d462d937a)) (q (w 0x13840a1862c88f7 0x117622e838c89c3 0x18b60a88c390965 0x91a1d6c3ad0bdd) (w 0xcfc3ae462f83c6 0x2e0c52082468cdb 0x1ddc2a7471f83c6 0x12a419b475b8456)))) (q (q (q (w 0x309a3aec47308ae 0x1ddc34b47758256 0x1c04247778456 0x5b448a47c38006) (w 0x1c4e447f39332 0x76c049806a9247 0x9c06e80db06ee 0x2d4003826704ca)) (q (w 0x2d62f687388127 0x1d7231fc5810c7d 0xcea3aec18102fe 0xcee2638d1902d2) (w 0x270621f8d390fc9 0x1e521f3c3e7095d 0x78c69749c38222 0x290654c86fe9393))) (q (q (w 0x3002534c0431169 0x30140424a759ab2 0x316c0fe8c589567 0x8140888818956b) (w 0x8d41024b09840e 0x30e617e8700961b 0x18b2623c2290409 0x10c42168b9713fe)) (q (w 0x7ec188838c994b 0x2b2188c5970fe2 0x1c7c2a84ca7944e 0x1c7e2448a4b0a96) (w 0x1c7e38f843f17e9 0xb2c51684811345 0x122c3dc49a3858e 0x1ee61a583da8917)))))) (q (q (q (q (q (w 0x153c5fac1df0ad9 0x346c2a74ced8a4e 0x1fc41c44cf18a4e 0x2a441c64d018c1e) (w 0x11c422482cf09e2 0x2a462a8812712d2 0x2b268fc1cf0d79 0x139238fc71f078a)) (q (w 0x33b269ac4df025a 0x347a676c0f911ae 0x1606355858102de 0x3e269cc8b301f1) (w 0x12c69c843f19e2 0x1f3c35588271b16 0x2d043f245818b02 0x158408d4cf18ade))) (q (q (w 0x133438f88d719da 0x209c2c08cf10996 0x161435c86ab0f9e 0x1aac2bd86bf0d56) (w 0x15ee18f830e8237 0x2bb22c0c17b0d49 0x189a3e7c0f9028e 0x189e2a781df11f6)) (q (w 0x28f2413c23d01f1 0x276c5624ced96ca 0x3d40d24cf190f6 0x350e45886a49a73) (w 0x357633b80750da9 0x1f6a339c6731af5 0x114c32c4d7b8a8a 0x25a452684569aff)))) (q (q (q (w 0x3e2526c4891056 0x149c5268d818fe6 0x2f645274a4d92ee 0x137c2a8854b099a) (w 0x2f6610589ae949f 0x2a4e52784891525 0x299a6c2c985149d 0x1fac2c34d8f8a8a)) (q (w 0x99c0e6866904d2 0x149416683031b82 0x153a134cb8b0236 0x64c35282691b1e) (w 0x5845c584551146 0x3614025800909ca 0x9a652784871526 0x2c545c58d7b0ad5))) (q (q (w 0x1b4a181c4e5125e 0x1fac3d386f11692 0x1a9408d85878cd2 0x64c52782690606) (w 0x12c5c584551146 0x2a4c2728d8502c2 0x293c134830316da 0x2e2c272819302c2)) (q (w 0x9a65498d850096 0x46c3528a3d0b0d 0x58422a88a30326 0x36140258b8b09ca) (w 0x32844cd43039526 0x108c6d845878096 0x734133856f07c2 0x9a400283030b0e))))) (q (q (q (q (w 0x361402581611716 0x293c2438a9309ca 0x9a61a583d68097 0x12e02580f7039d) (w 0x12a181c34b0719 0xd2c51f404b949a 0x1e9e50f854e8b0f 0x1a541e88da70195)) (q (w 0x10f43968c970dd2 0x17742f185a70c42 0xfc43f28713055e 0x299c2b4826d0526) (w 0x121c105823706a2 0x3e4266854b0a9e 0x2d32065cda310c6 0x128c18d84bd01fa))) (q (q (w 0x24c445e813d17ae 0xc6e0c98b4681fb 0x228c6cc81630add 0xeb45ea4351899a) (w 0x15bc1f887e50e26 0x86c10f8593099a 0x368c43180f902be 0x121c29282cd062e)) (q (w 0x32c4d7820b0aa2 0xeb6025811b0df6 0x1b0432b847b1769 0xa4c37480fd0cce) (w 0x1c5c22583ad02d2 0x121c31882cd06a2 0x87c10d85510b26 0x155429a89af0416)))) (q (q (q (w 0x14940af871509b2 0x32c28c84550e36 0x218c07c811b0df6 0x3f6526804b1b46) (w 0x199c32b8d2b08c1 0x2fc21d6c71b0896 0xa4c18d8957034e 0xd4438b844b075a)) (q (w 0x154423a8487059a 0x1c5407e8679046e 0x14246d1886301f2 0x146438d84550a4a) (w 0x46c52686fb0196 0xe7438740cb8096 0x1904167806f070a 0x153c23a820b08be))) (q (q (w 0xd1c33386570a96 0x6b427984f70a12 0x1b5c33386450e2a 0x46c0258a4d0196) (w 0x121c5ec855281fb 0x12c37d811b0826 0x158c2d0849e86a3 0x24c445e8bef096a)) (q (w 0x46c29380fd0dd2 0x12c38d86fb0196 0x3e42448bdc875b 0x11ee2b285270636) (w 0xb3c2a887ef0739 0x326423084e308ea 0x1c54387847b0d82 0x1ba433386570b2e)))))))) (q (q (q (q (q (q (q (w 0x142451f834701fa 0x32c36b8a4d0236 0x3f61d6804b0e36 0xd2c3888b410825) (w 0x46c2848a3f01fa 0xeb42b0804b0e36 0x1bec3bd85db0f4e 0x71a07ec11b0096)) (q (w 0x32f402f8a670526 0x354427f85011ae6 0x32e065880b0a32 0x32c38d844b01f9) (w 0x12c38a849708a6 0xd442bd40cb949a 0x12fc2558035114a 0x12c06587171146))) (q (q (w 0xc7c5a082cc81fb 0x58c6c580f886a3 0x149c29283510ade 0x12fc45184ab01fa) (w 0x3f602580cb0e2e 0x11544058a131715 0x32c38b84bf01fa 0x12c37d877b0bb6)) (q (w 0x153a065c11b149a 0x26bc35540fd96ca 0xe760828bb486a3 0x106455143ad846a) (w 0x10bc216843113f2 0xcc2bd447b88a2 0x12f668c8a37115a 0x1ab226cc3ff18e9)))) (q (q (q (w 0x1ea446644e38862 0x32940178c63116a 0x10c42288ad915fa 0x2fea280c151085a) (w 0x31ca2a9cb6719ae 0x203c0c6459787fe 0x169e4c385508b43 0x235a2f1c6070719)) (q (w 0x18c62a7843f1556 0x36ba33cc26d1a59 0x1bfa360c1c118c2 0x3ec3fb46fb935e) (w 0x3943f347138ae6 0x10c45a8472d8842 0x79c0ec85028f4f 0x228e1168c348fdf))) (q (q (w 0x30c44518cad0579 0x4143e28042919b 0xa14466485190a2 0x27e60728b00925f) (w 0x1542509c11b0ed1 0xaca50fc20714b2 0x19a2526c2ab0236 0x9b440b48df91be)) (q (w 0x29661fb843c949f 0x2ffa49ec23f1279 0x6445a14a9383be 0x9ba551c143050e) (w 0x18bc2a8426f8476 0x39c000462f8a96 0x1741f5835e9557 0x1ea41328507134a))))) (q (q (q (q (w 0x35c0c443eb8376 0x289c40540d78316 0x5b45c58cec9603 0x46c5ec4bd582c2) (w 0x2f7608a8d5897af 0x7ea5f7c26d10e1 0x149c5c849d993b2 0x40754bf181ee)) (q (w 0x2ffe10c877e97f7 0x367a488c91101f1 0x239261ac6971576 0x39417282bf19ca) (w 0x2c4c68442898512 0x2432172c9d11b22 0x346c5b28873097e 0x32cc5d38502921b))) (q (q (w 0x2e9e04380f50376 0x315246fc2f911bd 0x31561328507187e 0xdb41f2805d06bd) (w 0x98c0a8845287cb 0x209641286bc98c3 0x1aec1a582f907b5 0x318e35686b10d6e)) (q (w 0xafc63ac12b10e9 0x11141794c978582 0x9cc50944458fca 0x378c3d04a138556) (w 0x1992650c2d11933 0x23bc08d450b8a16 0x32962288afc91df 0xa0614082830b19)))) (q (q (q (w 0x35f2141c3ab0efd 0x26ba2c6c11b0462 0x2b3c54b4cad8236 0x2fb608d8bec959f) (w 0x195c1cf860d08bd 0xb4422586671942 0x183608d893088bf 0xd4265eca9b0d61)) (q (w 0xa146834cd78236 0x12844184ce581f2 0x3aa684c11b05be 0x159c2b0841711f2) (w 0x29fc48b82c2882f 0x15dc3d048f98462 0x24be113892e922f 0x6440a182871975))) (q (q (w 0x166c6464cbb9862 0x166e1d580750716 0x1a92065c9fd0195 0x54c2594b499692) (w 0xdc406e4c8d8612 0x348e69181569a57 0x5440c581250f29 0x35ee13682b09aa3)) (q (w 0x36164eb8d2301f1 0xb5202dc05b1839 0x1d8216ac3bd0786 0x336404243bd984a) (w 0x10bc04247618766 0x31f400680e7183b 0x6fc46d812d057a 0x102612c61703fe)))))) (q (q (q (q (q (w 0x30c41438161182a 0x309460ac0f914d6 0x30960ff800d0366 0x7fc00681b31829) (w 0x10401589f2982b 0x1d8463e40418ed6 0x10459e8abb057a 0x309460a81ff0366)) (q (w 0x1060e081bf001a 0x65461b825b0311 0x1061008c150082 0x704641812d0759) (w 0x1aaa3b0c1ff0366 0xbc46e3476b8ed2 0x70464184910592 0x2edc0c44abb8366))) (q (q (w 0x3e259ec1b31a22 0x1d8410081b318b6 0xf2c19f84e28ec3 0xfc408d8dda976f) (w 0xb1c1e08a250ade 0x1ae41cf8375176e 0x65c2a8854d1906 0x301443a825b025a)) (q (w 0x7043ca8d3d0b42 0x1f458d82010366 0xdd60ff88190106 0x168629a8d1f0341) (w 0x289635c85830d65 0x2ede5c186a51b56 0xbc407981310b42 0x67c2d680ea8263)))) (q (q (q (w 0x2e0c6b08bcb139e 0x2d040d045a18526 0xb6421c41a182da 0x16e41f0888f05b3) (w 0x1834321894e8b5b 0x2fc21a8c2d0b73 0x15bc0b88d4501be 0x68451185ad8b5a)) (q (w 0x168408d80ef0d4a 0x4c407c8b770526 0x153464184550a12 0x7040d382f108e2) (w 0x540418b1b0402 0xb2403581ff06ea 0x6cc0df881900fa 0x3bc2d686a48263))) (q (q (w 0x2ddc14985a10236 0x121c24180f908aa 0x15442848531091a 0x7040d381310a9e) (w 0x7fc1ba80831636 0x206403e82c900d6 0x1e9a098c1b3037e 0x4c446b8551090e)) (q (w 0x1e9a098c1ff058e 0x117c35b41a19b1a 0x46c35d86af0d6a 0x2f2c09685a688bf) (w 0x25ac22f45a78516 0x35b422a45ad88ae 0x13142b7825b095a 0x16b43188525059a))))) (q (q (q (q (w 0x68407c84e30b4e 0x80403781b30fca 0x7040ff80150106 0x11546b58afc8b5b) (w 0x320c2168431090a 0x1a9408d81b30382 0x115461a87a6911f 0x223c07c814b15fa)) (q (w 0x4c42d6842d0862 0x7fc0e0881906ea 0x1154504488f8366 0xb2c07c830f090a) (w 0x133c05f85311ac2 0x223c2db88f901ca 0x10b4041807d037e 0x4c42d68c830862))) (q (q (w 0x6cc0ff81c11032 0x16b62db87a6899f 0x1c5c38a8cdf0e1d 0x190c22f87110e36) (w 0x115c23985ad0c1a 0x69c2168431099e 0x1f4100806f0382 0x7fc40c80150106)) (q (w 0x133e3d58dca88bf 0x46c2c185b70d71 0x19c435983a91942 0x704041807d00de) (w 0x117c04186b50d5e 0xf446e445ad9032 0x35ec2b7488f8b5a 0xb2c1e5854f0a62)))) (q (q (q (w 0xfc419b83130642 0x1bc605878105fa 0x1f409880151636 0x1fc422f843903fe) (w 0x20c2b985e50cce 0x16e2298c1c11032 0x213439f494f918e 0x1424279894f109b)) (q (w 0x1914298839f0a9e 0x7fc22f81a70cce 0x1eaa298c88f0382 0x1f408d85b7176e) (w 0x117c1ba88190106 0x14c435d45b78382 0x2d2298c1c10b6e 0x1d143958787086a))) (q (q (w 0xc4c19b40b58e36 0x1cdc33c86fe8b6f 0x149445288cb0ada 0x19e639e820d18ae) (w 0x302c21e83f90d3d 0x199c3d087f10c42 0x15b41cf811b052a 0x14942a788a51196)) (q (w 0x10e422a820d18ae 0x4c403786790d7e 0x704298845503fe 0x2064041888f0872) (w 0x2b5407c420d88be 0x12ec39446798912 0xfdc17e85ed03a6 0x19a442c85730bca))))))) (q (q (q (q (q (q (w 0x23620e9c77b0cb6 0x17b40e9839f06ca 0x117427b41d38aaa 0x74c391834b02ee) (w 0x302409986b50d62 0x4843f886450b7a 0x2aec333857301e6 0x11d405a86790f56)) (q (w 0x223c10685551906 0x1bc0d981a70a62 0x7fc03e845f0262 0x70440c808308aa) (w 0x2d61ba86a50b5a 0x22b42098423017d 0x216c39841d3946e 0x1aea106c7450e46))) (q (q (w 0x7040d386af10b6 0x99c1368b3085fb 0x208430643658146 0xd9419b82f5124a) (w 0x1c8a1b2c885118e 0x14241b287450b0e 0x1ac417e839f0a9e 0x2c6c03781c10872)) (q (w 0x1f44ac80150106 0x2d2a17ec7ab03fe 0x52c0e982fd086a 0x112422b80f908fa) (w 0x2d42398471090a 0x7041ba813108be 0x5410081b3037e 0x16e435d40b59032)))) (q (q (q (w 0x203c63681868263 0x74e42a88c6830f 0x1bf217ec2d10605 0x1aba1b2c7091482) (w 0x40c2a7834f0726 0x13dc23085090a22 0x1aec20a884b09e6 0x19a4321878502be)) (q (w 0x2cf408d86a50c1a 0x1ad407c81491666 0x1afc23a848908aa 0x6cc0d38c83186a) (w 0x7fc05a801d0402 0x12bc2dc401d8382 0x26642b580330a12 0x133414981491972))) (q (q (w 0x745c181cf01e6 0x2d40e081a70d76 0xec45138084803b 0x1ce459f87348067) (w 0x32843a783888207 0x1d14426820c8293 0xd3e3948742841b 0x40e27a834b0205)) (q (w 0x2d21bac01d1695 0x109404943b18ec2 0xf9e0aa83e68127 0xdd2209c11b199d) (w 0x1aca00ec01d0f4e 0x2aac042437597be 0x7400188f9086e 0x80405a8041030e))))) (q (q (q (q (w 0x10960df81b303fe 0x21d469f8aab01d5 0x117614582bf1796 0x2ae4019809301d5) (w 0x1174079812d0c2e 0xa2c15f8bcb0006 0x1040c384250862 0x2d410081b3037e)) (q (w 0x212020c1ff003a 0x16c4049c001086e 0x7421882010006 0x24a0c3c1bf016a) (w 0x96c12e8cb9116e 0x742188003030e 0x1daa0c3c1bf016a 0x138c049425d84da))) (q (q (w 0x7419581870762 0x760df80b50006 0x24e1038c350239 0x47611a84891905) (w 0x24c105823119ad 0x6cc08e8003003a 0x64c49c40938382 0x24c0a78b6916aa)) (q (w 0x25ea049c01d037e 0x2da462d8ab50226 0x740d981c1029e 0x6fe6358bb2830f) (w 0x15ca10ec11b0439 0x1a943fb86bf1ba2 0x61e049818701f6 0x8c42c6820b06a1)))) (q (q (q (w 0x740498187040e 0x4740df82068127 0x6cc0e080f9046a 0x45c004411d803a) (w 0x6fe6e58958830f 0x34241a8cdcb0d49 0xec60e08cbb0462 0x29ac0b685a116a5)) (q (w 0x3cc0d981c10762 0xec665d8001050e 0x32ec59987ab037d 0xb7c65d8350884b) (w 0xec61d884250462 0x1b3c365863d0d91 0x5444984711b56 0x42848b230106))) (q (q (w 0x156c30144259062 0x1b3404086c50d86 0x12945548dab0d8e 0x232c1f880cd13e6) (w 0x176425a8a01084a 0x3ac2588a971062 0x494096806f0082 0x415f82bd1442)) (q (w 0x3e4451822d1186 0xec40d981c10516 0x10416f8dca8083 0x20446689588103) (w 0x33446180f8819b 0x1a92066c3b10366 0x344460b40818102 0x20612d80810332)))))) (q (q (q (q (q (w 0x6cc07c81951a09 0x33412d8081037e 0x20602082df0762 0x202066c1510959) (w 0x4741d881b3192a 0x331a020c3b10082 0x15c0044081925e 0xa144d68155037f)) (q (w 0xec604080f910a6 0xec4086897d1405 0x4102899b11f2 0x1041f488110102) (w 0x20540df40818462 0x266c040828b037f 0x2060208231040a 0x1044cd81bf0409))) (q (q (w 0x32ec07c41bf98fa 0x3aa1d8c22d044e 0x8bc0b3856f01a6 0xa1c1318227192e) (w 0xb7c0df8041157e 0xec435280811b96 0x10dc4374041837e 0x2063c0838f074e)) (q (w 0xfc42bf8d1b103a 0x10dc6ca40d38ade 0xec62bf8654837f 0x198463b820b0a12) (w 0x34c63b822f037e 0x228c2b5856f07e2 0x13fc1ee865881a7 0x8b45da43dd91ee)))) (q (q (q (w 0x3e41f4c195020a 0x117614e8299084b 0xb6421140d381a6 0x2c6c0758417094e) (w 0x81c03e8083180a 0x20740ee85f3170e 0x80c45580d308ba 0xf41c742d9844e)) (q (w 0xb6400488dd082f 0x20740ee85f3193e 0xb66113820308ba 0x1340f5856116f9) (w 0x23fc10280eb00aa 0xe3a026c009036a 0x444163832105d2 0x29dc16c81830226))) (q (q (w 0x228c07c8227103a 0x30ca0c1c0d308ba 0x323421c802901ba 0x115418584b31132) (w 0x6d62b6852103d2 0x7ac068808d01d5 0x23610281b50ac2 0x6dc22a8c8d071d)) (q (w 0x44c0c184d3011a 0x44440e817f009a 0x2e1c1138a7705b2 0x34c22e88a301f2) (w 0x62c2668416809b 0x1dfa046c19102ce 0xbcc211856d0a12 0x10dc19a83cd0cc2))))) (q (q (q (q (w 0x15fc075808d0086 0x1334247878d0416 0x1fec0c881670316 0x2f0c660822f0222) (w 0x1174451804d0f1a 0xe3a026c6bd01a6 0x89c611843719d2 0x6dc31c86a0811b)) (q (w 0x9dc63940d1834e 0x1674068868d0d76 0x182c312861b0696 0x32a435783a7087a) (w 0x34e0db8c4681a3 0x27ac04680d10d7d 0x23602686bd05be 0xb7c3c085a90c45))) (q (q (w 0x1094046804d0d7a 0xd14368408d8d4a 0xfdc34d8297057a 0x109411383d1011a) (w 0x10435486a5009a 0x5bc11782bc811b 0x1e041d784e50ce2 0x13435e82df0102)) (q (w 0x330427240818322 0x2041fb86be81a3 0x206352808d009a 0x13416f8c7b0d79) (w 0x2363588435067a 0x60e0c88cc11b0d 0x13942248c9d0e6d 0x10d4675873d0072)))) (q (q (q (w 0x51c0998cc10306 0x60e08981910312 0xbcc2648ccb07dd 0x10c49187b3005e) (w 0x123c22a83f1079a 0x44417583e919b6 0x64422981470312 0x13404681830866)) (q (w 0x5bc3d98042836b 0x4440da822f057a 0x64422981470312 0x60e026808d0306) (w 0x8bc15e816f1b0d 0xdc41b041b58322 0x7f40758a47006e 0x361c0b782bd0582))) (q (q (w 0x1f14491802f07de 0xfc40c880f7000e 0xde02681b50866 0x10c0888bc31b0d) (w 0x2340c18191006e 0x13416f87a0806f 0x5bc0c88d868307 0x213c1008d52836b)) (q (w 0x142428d8b05126a 0x217426a897b08a6 0xccc34d80eb09ca 0x15e40da8435086e) (w 0x22d40c481130d7e 0xb0c136816302de 0x8c450a878d1856 0x6d20f5c19101ee))))))))) (q (q (q (q (q (q (q (q (w 0x30ac15e8b89086a 0xb7c3e841b58322 0xdc564838e85b3 0x6d411782d90322) (w 0x20404681830c42 0x2fa40f5804d02ea 0x1acc0f581750102 0x6dc22b88ce806f)) (q (w 0x44c634875b11ba 0x19143aa408d844e 0x20c40bf8c090cce 0x2c7c5478455009a) (w 0x33a40ee81d9036e 0x81c1028b27034e 0x60e11386b3006e 0x37220dac1991631))) (q (q (w 0xb7c35783a71942 0x1acc0ba86bd0102 0x1bc0da8a770d6a 0x24407541eb8306) (w 0xa5c0c181eb133a 0x89c0da82bd03ce 0x1ce444585d683d7 0x1af404082df0e7a)) (q (w 0x1fc20487ef133a 0xdfc21983990726 0x9b414b81e703d6 0x5d40da8a77057a) (w 0x2060c182270d66 0x135c16583251a99 0xbc22b8439095e 0x1344678181007a)))) (q (q (q (w 0x243ad808d0056 0xdc3cc807f0122 0x327c0c180f50d66 0x6dc0898a1d0332) (w 0xbe113808118d2 0x2acc00a875d071d 0x66464f86b3010a 0x60c0178c69036e)) (q (w 0x89c0408113143a 0x362401180dc80ff 0x13424a808d0056 0x20c420875b0012) (w 0x1fc219839b0726 0x6640ed802f01d6 0x2874634883f193e 0x1acc0c180810226))) (q (q (w 0xb0a011c22701ea 0x8e1138023036a 0x8e01180370849 0x3e43528d69099d) (w 0x29bc3ed402b8046 0x2fea017c305024a 0xaf414f82c30046 0x10407c8b83005e)) (q (w 0x2602015c02b0462 0x231c47780010336 0x8c401186a50d66 0x74c352402b8056) (w 0xae359802b0046 0xbe359882f118d 0xae01186a50056 0xbe3528b83005d))))) (q (q (q (q (w 0x8c352852d118d 0xbe011802f0d66 0x1bba01bc45517ed 0x10644887410afe) (w 0xac0118b730f55 0x21cc07c402b805e 0x8ac0f7404d824e 0x20603a838a80ff)) (q (w 0x2f12041c8d70aa1 0x2792046c0f9020a 0x149c2f940918a32 0x60e16383128303) (w 0x74e1138d27057d 0x29fc1618bdb131d 0x275a0f5c2310f9a 0x7be0178b870882))) (q (q (w 0x89e011802b06a1 0x74103422f89c6 0xbae007895085b3 0x132179c3ab0715) (w 0x1afa19ec8eb02c6 0x1774358868d0b2e 0xd8415786aa86c3 0xcf453043618236)) (q (w 0xcf60e082050412 0x1bf43848cdf0dfd 0x2faa1bfc7050e06 0x65c52a43938912) (w 0xe6e07b8b6c8733 0x80a1d7c3a70879 0x42c11a82d985b2 0xfbe0f188e4879b)))) (q (q (q (w 0x46a015c02b0235 0x6fc1ee411f823e 0x1026165862a87bb 0xac220bc22911fd) (w 0x15e452c44258b0a 0xae0158c388867 0x220a22ec3ff153d 0xcec25e445f8b0a)) (q (w 0x11865dd80cc8677 0x2432247c2c71b2d 0x8642cd44bb81ee 0x32e5c180ca897b) (w 0xb52264c16917a9 0x15dc55042d5878a 0x13562828c54899f 0x2a421f3ca0107cd))) (q (q (w 0x46c15844f3890a 0x2c4c08d42b18556 0x14462be886c8a0b 0x28d2285c5750a15) (w 0x654428452d8456 0x156e1d285ee8a63 0x41a2b0c2cf0719 0x12142294107807e)) (q (w 0x15fe4e683888afb 0x161608084770ef9 0x99446583e50a05 0xe9c1d843e58516) (w 0x2f605e826a8763 0xb342b683251715 0x1464242848319a2 0x163645386a684d7)))))) (q (q (q (q (q (w 0x1acc15787c9075d 0x33442b643af8d56 0x166e28488ca8b2f 0xd422d0cdd51935) (w 0x8e01788310046 0x26840ab402f885a 0x20320f7c1ef02af 0x4cc1018853034e)) (q (w 0x16740bd817901f6 0x268435285730b7a 0x197215dc2bb0332 0xd461ff8a8f04da) (w 0x4a4507850b0d75 0xd4407c822d026e 0x139427384b50986 0x209435f83ff0576))) (q (q (w 0x1a3401786b103de 0x4de01186bd01ca 0x157c2c482250501 0x11d425a80a50a82) (w 0x13944fa89e1069a 0x20043e58d8309ce 0x19a41ff82bb1042 0x1a3441286bf1262)) (q (w 0x10bc35783ab01ca 0xcac07386710d7a 0x1ac409b86b705f2 0x2961178023005e) (w 0x1a9435480a71161 0x230c1f48bcb04da 0x139407c84b5045a 0x8bc17c8a77181e)))) (q (q (q (w 0x12d431986a883df 0x26842b786a5135a 0x2940f782b90332 0x8bc09b86b705f2) (w 0x394346802f0d62 0x258401184410046 0xa64556402f845e 0x1ad45e78846814b)) (q (w 0x4de35786bd0d72 0x7be37b85750df1 0x74a112c02f1515 0x89460f82a70e26) (w 0x2afc15f41d3805e 0xbc11281d3045b 0x894017822c83a7 0xbc3e681d31626))) (q (q (w 0x8943e68cab104a 0x27e407c41d3805e 0xbc3e6802303a6 0x221c35e4023844a) (w 0x2584117402f8d62 0x259a011c02303a7 0x41435242258266 0x3284357422d82f6)) (q (w 0x52c57e42818d6a 0x1fc1ca8bfc8573 0x8144dc8b1114a6 0x8c118822f0656) (w 0x74c0cd819d01f2 0x207467489088577 0x8c11881d30332 0xd3460e8204869b))))) (q (q (q (q (w 0xcac2988043000e 0x2c6c1138839045e 0x8a1a6c0230462 0xaea0f5c1d303d6) (w 0x8c44dc8b1117a6 0x74c0cc82270046 0xe7c1d982808577 0x1bc10087770eb6)) (q (w 0x3e4011811f045e 0x89c0f5819d0336 0x81a100c2bb03a6 0x66435282010e26) (w 0x7ac011811f0462 0x2bb2100c1d3044e 0x28540b181d3069a 0x472117c0230402))) (q (q (w 0x8c0e98b8302fa 0x4742b882a6823b 0x28545c181d901ca 0x74c11381eb0402) (w 0x139c0e9411d8046 0x13f407c417d8402 0x7ac0e9817d0912 0x8c41008a15044e)) (q (w 0x8bc4ab417d8046 0x47448a817d01e6 0x8c11881d30402 0x47633d86be8047) (w 0x281c32181030e9d 0x5f601186a68207 0x3e20f5c89d1aa1 0x7ac5cb42019156)))) (q (q (q (w 0x3e42408af883d7 0x32dc5234227977a 0x51c2308b79194a 0x114411380f9119e) (w 0x8be26b898a844f 0x8c644e8c650315 0x130427283df09bd 0x22641334281968a)) (q (w 0x9406f42a795fa 0x1fe2060c0c50182 0xa5454e40e181c2 0x2be40968b0e8577) (w 0xd4607780de869b 0x12aa1cac1471949 0x3e21d9c3270646 0x226406243df879a))) (q (q (w 0x8c61188afc818b 0x10a1f4c12512b9 0x1af2260c005000e 0x30ec35e44fd8b1a) (w 0x32a455745318d6a 0x14c63c785308ae3 0x1ada2d4c6b909fa 0x16b635686b111be)) (q (w 0xc3a1a8c06b06a1 0x5c401284af0646 0xc8e3f9838e804b 0x16c6681816f12f1) (w 0x17d22dcc4b51b0d 0x175e27284e7094a 0x4143bc812b141d 0x17ce076887e8bbb))))))) (q (q (q (q (q (q (w 0x3cc22988f319c5 0xa1441b45f5832a 0x77c41b460b8376 0x1aa230bc1bb03c6) (w 0x188e35f861b8112 0x210c348827f0df1 0x18ce2908af48c57 0x63a060c0c101b1)) (q (w 0x2ec35240d994ea 0x12ca05dcb9b0966 0x310231ec4ab1762 0x1c6232ac229082e) (w 0xdcc55843438686 0xce628e83388cbb 0x1af233cc4751a49 0x308c33dc6710446))) (q (q (w 0x9cc6df46918416 0x5643ce469f8d1a 0x31246e946a19b5a 0x65c1ce46c3852a) (w 0x1141d58ca0873b 0x2092362c6710d5e 0x1f4c35546c78032 0x3524400860c8d93)) (q (w 0x1f9435f83f10d72 0x1b2e355841b0d1a 0x1fcc32e8a4b01f1 0x31fc365807f08fa) (w 0x1974514407f8046 0x176c212465d88fa 0x1aac13f811b0ef6 0x197435c868d0046)))) (q (q (q (w 0x1f9435f841b00fe 0x8c3ea86aa80ff 0x1a3435e86b10d9b 0x6dc5dc46cf8d7e) (w 0xd7a368ca1d18d2 0x32fc6ec81c10d22 0x217c28486a910ee 0x183432d87d90aba)) (q (w 0x82c36886a50ef6 0x1aac13f811b0d62 0x1b2c04d86bf0d1a 0x1fc36786bb18fe) (w 0xfc420687e50836 0x46c4df407f8046 0x1fc49d890a8d23 0x1f9435f80230236))) (q (q (w 0x9fc348407f8836 0x1f9435f82ab0d1a 0x26c48e84fd0836 0x31fc15586cb0fca) (w 0xa146cd469180fe 0x274448780f909ca 0x208424d46cb8882 0x1dec49885710cb6)) (q (w 0x1b2c35482771952 0x1ac41f886c71476 0x1a343f286bf081a 0x26c63f84eb0836) (w 0x360a24dc6910d56 0x22f421886ad1b9a 0x15dc26789310a12 0x31fc04d849b0d72))))) (q (q (q (q (w 0x1afc20686b107e2 0x4cc46f449b8fca 0x29f42188ced0d5a 0x13b444686a904da) (w 0x18ec32d859d1042 0x15cc498850910fa 0x1adc5d184cf0ef6 0x1a3420686b107e2)) (q (w 0x1fc24d86bb0836 0x1f9435f86b90aee 0x170e65485c28ae3 0x32a456287d71171) (w 0x6b444a427784ee 0x1b2e1a585aa8d23 0x15ec4e2844909e2 0x142c13684b507ce))) (q (q (w 0xfc435e887d1266 0x208427686a90c86 0x1dec32d86bb1262 0x15cc2ce840d0d62) (w 0x1afc35c85770862 0x106c346849b0fca 0xcb41ea43e78ae2 0x1abc022834b071a)) (q (w 0x9fc355842f10e2 0x10c435683f104da 0x24c441087a10c0e 0x15dc20686b10d76) (w 0x1fc24d87e50d7e 0x189a196c41b0d1a 0x13dc0d38265087e 0xbd44e284af0892)))) (q (q (q (w 0x190c48183d50146 0x24c441084ed0d52 0x15cc2ce840d0d62 0x1574284841b0d1a) (w 0xcb42af84b50d76 0x15c43bd865b07ce 0x1afc35c85770936 0x1ac436583f10fca)) (q (w 0xcb624d86bb081a 0x1af41f889330d75 0x1afc196849b0cba 0x1f8c15f43e78fca) (w 0x86433880e70586 0x1af4353820b09fa 0x24041d585aa8ae3 0xb044d082390ce2))) (q (q (w 0x8e62b886bd057e 0x139423a84b50ca5 0xd2c2dd462789ce 0x39c33885ab0b77) (w 0x9b413f86ab0472 0x21f434886a907ce 0xcb432e86bd104a 0x1fc353849b0d76)) (q (w 0x1f9435f840d0d62 0x2d2203fc41b0d1a 0x1afc1f886270332 0x209435e807f0d6a) (w 0x86435d87e510fa 0x8e635386bd0ce2 0x1ae2196c6c90d19 0x86419682390a62)))))) (q (q (q (q (q (w 0x1afc20d83f10ce2 0x21f441286bd00fe 0x8e635386bb0fca 0x14f4355820b1299) (w 0x24cc328826d04fe 0xcb635d84770ef6 0xa144d08c8901f1 0x1b2407389d11a26)) (q (w 0x8e419686b90ae2 0xfc435386910d52 0x1a3435f840d0d62 0x1af403f86b50836) (w 0x1aec3f2887d104a 0x103435886bd0d9a 0x106c34687e50d7e 0x14244dd42398d76))) (q (q (w 0x1aac13f811b07e2 0x1f9435f841b0d1a 0xf9e11b8cd8865b 0x10fc2a7820b137d) (w 0x9fc08d8239065a 0x106c34680230d56 0x3112196c7e50d7e 0xd2c3cb83d50266)) (q (w 0x255406686af0d4a 0x157c35b8509096a 0x115413f8d490aba 0x184427686a90b7a) (w 0x1dec32d86bb122e 0x1ae42bb85730b3a 0xbd425540cd8d6a 0x2554357834b07aa)))) (q (q (q (w 0x157c35b8509096a 0x245c308888d0aba 0x1ae42bb877b0cb6 0x1144ec8d6288ef) (w 0x40421786a70d5e 0x21c42e5862d0d4a 0x1aac22a847704da 0x8e419686a7019a)) (q (w 0x184427686a907e2 0x1dec32d86bb122e 0x15cc2ce840d0d62 0x1f9435f86b90aee) (w 0x106c346807f0d6a 0x358c1308cde819b 0x142409989550d5e 0x2e8c42584cf093e))) (q (q (w 0x11dc13680cd0d6e 0x22f432184ed0d52 0x24c4308865b0b3a 0x15dc48b877b0ae6) (w 0x103435883f10d72 0x106c34687e50d7e 0x1fc35a84550d76 0x10c46c140cd8472)) (q (w 0x10bc35886af0696 0x98635d840d07e2 0x241205dc0bb0d69 0xd2c1f880bb05ea) (w 0x103421786b10d5e 0x1a9c03f84550d76 0x9da05dc261065a 0xfc405d86a90d96))))) (q (q (q (q (w 0x1f9435f840d0d62 0x1a9c35d841b0d1a 0xb9435440bb865a 0x10bc357834b04ee) (w 0x1ac41f880bb023e 0x1a343f286bf081a 0x1a9c11c86bb0836 0x1aaa05dc0cd065a)) (q (w 0x1f9435f80bb133e 0x19a205dc41b0d1a 0x2f3c066c44914ca 0x28b421884ab08ea) (w 0xb2c192831f1afe 0x1f9436386b5081a 0x10bc35780bb09d6 0x11d4066423980fe))) (q (q (w 0x10c42a58bcf07ba 0x1b1c35a823911ae 0x1abc05d84eb0fca 0x1aaa066c07f085e) (w 0x8e6136827f08ce 0x334284851d1376 0x1a3435f83f10882 0x13ac3f286c70836)) (q (w 0x6ec11c40cd8176 0x2b742af85030d52 0x235416684b506da 0x1dec32d868d091e) (w 0x2ec27586c7019a 0x106c3f286bf00fe 0xb3205dc44107e2 0x33405d83791b2e)))) (q (q (q (w 0x35c203fc7a700fe 0x2a6c26286bb08a6 0x1ac41cf83bb11ae 0xaac65640bb8d5e) (w 0x36d436286bc819b 0x98614c8d068473 0x3d411f89191421 0x8fe20e84190842)) (q (w 0x9de20e84190661 0x22fc51f42ab960e 0x1fa41e9431f8696 0xe6c3548ca9027a) (w 0x46c0e981910d4a 0x5840b4816d063e 0x112c35a41d38696 0x121c583842103a6))) (q (q (w 0x2e2c58382ab0fca 0x1ac435b816902da 0x1aea0e9cb070822 0xaae0b4816d1716) (w 0x33c20e9c5ab03a6 0x1ba434a86d70696 0x1154256431f8e22 0x5840e987e50906)) (q (w 0x2c1c0b4816d1716 0x6b4434887a83a7 0x19bc34c868f00ea 0x191443d8acc864b) (w 0x239c1a58ac50c1e 0x14241928431063e 0x82c121824f0a96 0x2c1c208842107e2)))))))) (q (q (q (q (q (q (w 0xc7e5c1802303a6 0x1542192c8230719 0xc7e15581d3063e 0x2c1c21089af0d25) (w 0x74c2a8820b0236 0xfc40538d62865b 0x1544105832d0df6 0xaac0e9831f0236)) (q (w 0x1ac218fcb070822 0x1aa2196cb070822 0x1b9a198c0a304ce 0x19141598d3710d6) (w 0xf5c309860f0bca 0x584196834b0662 0x2c1c2b5850907e2 0x8c08d816902da))) (q (q (w 0x74e0e985510416 0x5b45c581610735 0xc7c0e986a902d2 0x74e21786af0556) (w 0xaae168844b12b5 0x2e72159ca5f1ae9 0x2c1c511431f8862 0xacc292871f01f2)) (q (w 0xcb607387e68567 0xace6b982b3063d 0x6ec214849904c5 0x194376431f851e) (w 0xcc650880a1109e 0x78604f81e10131 0x1aec0998dbd095d 0x348412b81a705ea)))) (q (q (q (w 0x1a7c1ec83470696 0x1aac56280a704e6 0x17341f8868d0d52 0x15c3764257816e) (w 0x99c02d826280af 0x1aa412b888080b7 0xde6355868d0236 0x28450881e50661)) (q (w 0x3e4264824883cb 0x15c09581d703fe 0x2c52124c12b18a6 0x9240f08d7910ea) (w 0xde40f2812b18a6 0x10b421784310d5e 0x10fc22084190842 0x33c132424998ce))) (q (q (w 0x33e04c81e1109e 0x7fc353859f03ed 0x33c0378057034e 0x79410586ab0236) (w 0x159c2728960819f 0x1f1a067c6ad019e 0x169406482af00c2 0x95c05382730bb6)) (q (w 0x1a3435580cf0d52 0x10b421784310d5e 0x10fc220841907e2 0x9242108c670236) (w 0x95c2ed865e80c3 0x46c34686ab0d52 0x3e441e89608193 0x18413086ad047e))))) (q (q (q (q (w 0x2392030c4410862 0x3dc14e82c103a6 0x26d435d40cf8046 0x32a42e189431206) (w 0x21e469a86a91b6a 0x86413685650ace 0x3e446d86bd11ca 0x1a9c33886b107e2)) (q (w 0x340456241d38046 0x140c1f283470d52 0x264430041e18d5e 0xd2c2e18a990d52) (w 0x1af41d581e10d76 0x82c11d81d703c6 0x1a9c0e98299057e 0xfc4358868d0ce2))) (q (q (w 0x33c01180450d5e 0x1064210842d085e 0x18421f8441083a 0x29c45686a8819f) (w 0xd2c6c18d630146 0x1abc34680f90d76 0xfc4216842f0862 0x1ac4067811b0842)) (q (w 0x270435340a7885a 0x33411182130d7a 0x33c05386710d56 0x1dc435a40a780c2) (w 0x107420c848b08f6 0x1aac4e086bd0756 0x10bc35780610ce2 0x26cc3bf41d3819e)))) (q (q (q (w 0x3240e081d31b06 0x270435e83ab0446 0x1ac4210811b07e2 0x19c421786af085a) (w 0x10c406786ab00c2 0x140c2b2821083a7 0xd1c45e81a70a0e 0x360c17c89310c82)) (q (w 0x1ab435883f10d6e 0x796246882a83c3 0x78423d86c50d69 0x163402286a70192) (w 0x10fc0f286bd03a6 0x108403080cf0236 0x10bc357842d0d62 0x74e03f84310d5a))) (q (q (w 0x52c19d802502e5 0x10b421884c7115a 0x84432c40258526 0x24c43bf88bd0a12) (w 0xa4c01286b705f2 0x10641d582230192 0x10b435884210236 0x19c4356842f0d5e)) (q (w 0x10c406786ab00c2 0x114c6e180c8804b 0x35c4241820b048e 0x9435e882b1016) (w 0x1abc03f81d301f2 0x106421684310d62 0x108403080cf087e 0x23ea012c42f014e)))))) (q (q (q (q (q (w 0x84c06640a78a32 0x19c435586a702e7 0xe5a0e9c061019e 0x98c104813302a2) (w 0x10b40e981b300ae 0xa3c067811b0842 0x184463141d3804a 0x237c36f41e18f42)) (q (w 0x7dc25a86d90dae 0x69c08d86730962 0x7944398aa483cb 0x28c64782670266) (w 0x46c2b985cb03c2 0x7963578045051e 0x323c05181e10d5d 0x10bc21881e50366))) (q (q (w 0x33c08d843f085a 0x7960e9802500c2 0x14840dd8ba71065 0x10bc14781d303ca) (w 0x1ac20e9c02501ee 0x2a9410580c98192 0x33c21f842d0862 0x74c35780250842)) (q (w 0x88c0644025885e 0x9433886ab0d7a 0x18406781d30d5e 0x10b421784310842) (w 0x1861e28d9e804b 0x1a343558a130d51 0x12fc4eb89108193 0x9541368d12819f)))) (q (q (q (w 0x183c188859d008a 0x33c63184570c26 0xd2c01284310942 0x10bc357842d0d62) (w 0x1a9c35486bb035a 0x2fbc6da40cf8046 0x1674498804504aa 0x184c30788210622)) (q (w 0xd2c2188c6308ae 0x10bc357842d0d62 0x1a9c35486bb035a 0x177c07c41d38046) (w 0x940738261065a 0x96411283da83cb 0x11418885d10c1e 0x1abc1a5802303ca))) (q (q (w 0x3e20f2c1ad085e 0x142429388d709e6 0x15b45178045098a 0x9b417a88710ade) (w 0x24c412a83db1b6a 0x191c321859d0c22 0x79422480af0c92 0xd2c01280cf03a6)) (q (w 0x10bc357842d0d62 0x1a9c35486bb035a 0x142431840cf8046 0x190c0fb887b0416) (w 0x1af430486010b96 0x19c402284bd071a 0x1abc21686b10696 0x1a9c35481ad085e))))) (q (q (q (q (w 0x74c16a896283a7 0x2f3c35d8023004a 0x1ac43548ca9019e 0x10bc35780c9085a) (w 0x276c66f41d38862 0x1aec35886b718c6 0x6b406786b503a6 0x10bc35784310d76)) (q (w 0x32a406480230d4e 0x33e21686b10d52 0x55e01289d702ad 0x1af44c985090f21) (w 0x111c1cf83c51232 0x26c35a802501ce 0x2e820e9c1570d72 0x1f9c6da80f914de))) (q (q (w 0x941cf84431942 0x11421886ad0d5e 0x26c35a815703a6 0x8e20f2c42f0046) (w 0x74c0f28447166a 0x1ab40118025085e 0x55c04d86b50862 0x9b42fa8d4282af)) (q (w 0x15b409d84b501f2 0x1aa4011856914be 0x6aa0e9c6b7014a 0x17e40a0813913c2) (w 0x36d43d08943155e 0x158c07c81211a6a 0x1aa4357826d053a 0xbe401186a7085e)))) (w 0x1ab421686b10d6e 0x2f1c15e41398862 0x141832a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033811097),(5,103375185313602399407587406),(12,1121528813466951794),(13,32340684347767820887728146),(14,1121499123834839191),(16,1139543209829400749),(17,1581239),(18,16980386013),(21,1008911881928704047),(22,8892199941072504553632),(23,111834788881267204559659058),(25,9187455941986816770182),(27,73148720008360224731021484),(28,9298212975316300472413),(32,74962034901242087692312619),(34,117659959230487),(35,117659959230615),(36,846853145309220565352855535686),(37,9335174030109896728768),(38,842274846687944858),(43,8043627195683594010775),(45,8043627195683057139855),(48,9187564043226247004313),(63,15101305032),(64,12617969311017995788313),(65,1121523865665241272),(67,1099011912359174291),(68,8389140539),(70,70729023460508926341406892),(72,76473745663680669208248497),(73,9298280512273448853643),(77,16309379303),(82,1139544311153041589),(83,1139547611231617193),(84,1824007880823758854),(86,1121528812863299737),(87,111829881506892948957519927),(89,8707921672960839467182),(90,9187320822455002652810),(91,3383643),(92,76473745663667472048791724),(93,56829628886000654344702257843809206342),(94,986391134678147211),(96,544759510679549847462585991314),(97,3383607),(98,8670987648018525937810),(100,12886425756),(101,9335174030111171772494),(102,532536),(103,1139543761732714652),(104,8892371075659052998829),(105,1094475326912929942),(107,8486322025807343861928),(108,932341341542989970),(112,869290946961055897),(120,222104838832168),(126,9187577545776241746090),(127,1121529912375025817),(129,69290918202838283242896288751320490034),(131,932341891634372743),(135,623993417178057513059625566343),(141,1572993),(142,175938772410427),(143,1121528813467213953),(152,8929278100444950724658),(154,9003105606937009922230),(155,108208011521560239842902054),(156,42041866010941019807035959520689291290),(157,9003105606937009897652),(159,108202698242195238399959087),(160,8633945524590729355433),(164,6937183316949163393809462680215574),(166,601709892007956818701038461081),(171,9335147005214201487540),(185,4362526745),(190,1581110),(192,9335174029561348759733),(193,1053962173196869770),(195,1040432130444902538),(207,1080994214576505000),(208,1139534415548342445),(209,175938773450938),(216,34456378341592113233592338),(218,123158255771823),(220,846779546430816403),(223,215),(231,139104932995244),(232,921139219441970303187357958226),(233,5132053817913921491546057157984282),(240,73148646144809538194956314),(245,71032730812578761746538665),(247,1135043458022514746),(256,1139531664017686696),(262,40213893525861085607136952157747953686),(270,15975745159576307638319),(272,100615582834826),(275,5030639291597622239972017665597608),(278,1360187704122597414),(279,623994324019996184319509495980),(280,623994324019996184319509258410),(302,12886450304),(304,1139534413736353945),(308,12765664863547799822362),(309,76473745663676820716421307),(311,1121529913448865973),(312,74962367014719950362878150),(315,9335174025712856998109),(316,1842040971433844776),(317,824241203771351087),(318,4612122918722896109608),(320,1085496717980836020),(321,4722911482202070384665),(324,41210956487186388238230998083597213848),(339,71032730812578761813745834),(341,886401642377635721902182555727),(344,21475369020),(345,626472923812699174713666248794),(348,71032730812578761746522250),(349,9335146978822566682758),(354,26911342668),(364,1121499123901980838),(366,8892389117549044465840),(367,138555109933185),(370,1121528811319943328),(372,8486434630093356777606),(373,1094477526070321287),(377,12618117929805698768918),(382,103367400792108542871592982),(385,12618090910408099020822),(386,9335174024610325127337),(387,11621863147636018077725),(389,1058470171944280203),(390,1053963823470985419),(396,576514084724908058),(397,1085470876840091821),(399,626471413319597515073155195061),(401,1121523314634104929),(402,1562796904956870678),(406,9335065932172423962777),(407,16913399937),(412,1121529913650462901),(414,1094477526070411414),(417,8855473096552094556231),(422,1040455770481967273),(423,8855446079355061403737),(424,37222846537035059841929110810329759884),(428,9187577560622870315190),(430,75264155684704996470218931),(432,5111768924872855162096402393661466),(434,846824134927031085112714854422),(442,138553499271261),(445,465519862336850895076083253388),(447,7505090787060779112545626662371378),(451,109413756493959),(455,16107815009),(457,136905372328105),(458,601709892007974833099011104906),(460,132506654728361),(461,9335142475223409205418),(462,1085468677548400809),(470,1121496924341788841),(471,554655170762103334363124432952),(472,4464634536726975143992),(473,129207784546445),(474,65894353330339971014918343),(475,1121523315976511686),(476,9187564034976889798809),(478,138554573062268),(486,1121499123834757255),(487,316950131222090942203143397464),(494,134156727894237),(495,9187320822455069933703),(498,76473561196225635710099634),(499,1121530462734835865),(500,100617193595030),(501,1094498968627798197),(503,614092313313290003285789638808),(513,851283145454321821),(514,828762947891437703),(515,103916399558813),(516,9335147007963584798933),(519,113643749955257344492765209),(521,12885286954),(522,1085496717980573866),(523,100617461899411),(525,123709890822301),(529,139103053611165),(530,175929444278332),(537,1585335794821455960),(546,9335097460120473878689),(558,37782879876059936313393181),(559,1441220607819128861),(560,1058470169796796589),(562,108202661326189092844003375),(565,128106460790951),(572,108203104088588605979025455),(575,53330676473881),(581,9335137998014074421417),(585,623996742093032377854448730280),(592,1139543762806513837),(605,9335137971623983227054),(608,13825630351),(612,76473745411448850015985837),(615,563013732679901276),(618,73450582465323217091780786),(620,8965694149300729634845),(624,626472924439766858985140256943),(625,1843278),(637,9187573052623585460403),(638,136352328237113),(640,8966176092743968186543),(642,103916399558785),(645,563016481593196636),(648,544997684231733304),(649,7707632599821051413454918989324364),(661,1139545409590984885),(662,76473745650164369345388712),(671,16913268865),(672,576527279736946744),(676,138555109793889),(681,614090803558139187331616596134),(685,1837517582073692185),(688,1540340479806816278),(697,3539072),(701,995415378242396298),(702,1121524965713928361),(703,5131994359914411246737367526473750),(704,20268302374),(706,316949224232528772159135670297),(707,4722888963654916202583),(708,213856219643910),(709,1121528813870129327),(710,105565331071033),(711,222652312666118),(712,224851335921670),(713,224853617901608),(714,481918149437284378),(715,1139544860908806312),(716,4464621031976145002552),(717,1139531664957333621),(720,76473745663676270960492713),(721,66526963572791),(723,76473745582590034238177449),(724,74962256289195869042901108),(725,1843286),(726,8634058124473125404714),(727,3187015),(728,1139547611231649965),(729,4722659249833927589926),(731,70730204160229230425260170),(732,113261509714017),(733,316949224343263281998092230681),(734,3547439),(735,11437787536558037327910),(736,1116998270905163831),(738,2066283061725920313382),(741,3547447),(743,9298280542513307254996),(747,72846451637448772345528495),(748,9335169514413695025309),(750,8966176068551893704873),(751,8523413681683813367961),(753,1932092074401251350),(754,3547457),(755,27179778124),(756,3357685767219580125190),(757,1441220604597854264),(758,68725987041368),(759,27381104716),(760,8892366571509669814442),(761,554655172828404418185411084434),(763,70374046384198),(765,1085466478055350440),(766,22750593100),(767,3383639),(769,316947410253454002462005059606),(770,75264598474125007253766312),(771,3514711),(773,73753441096003036688851100),(774,3408064),(776,3514715),(779,8966099507358362673308),(781,12483272769),(783,16107962447),(784,3514721),(785,16912957505),(789,1135009371148263485),(791,75264192533143952200892568),(792,9335174031760439386296),(793,1139544311152943261),(794,3481963),(795,1121523314298642585),(796,11585118278274758623261),(798,1058470170803470504),(799,9335043359741414219832),(800,576491542320398358),(801,3416435),(802,3449203),(807,1966287),(810,824258249356419210),(811,3449191),(812,9003105606939157643476),(816,1117015867252736089),(817,4722848418613416312911),(818,576529479565672540),(819,3440768),(820,3473536),(821,38689869442725882091987023),(822,133057014022223),(828,1612416770911297606),(829,136349642924089),(843,1121530463808970936),(845,1135030266030686301),(848,73450877464594764998754476),(849,1134992874514653275),(864,8965959894120512315530),(865,9335146978823170875549),(872,8966203114338980913327),(880,1117024661869609072),(885,7896044216647773003834),(886,8043627195683594010770),(910,9298276038911934242894),(914,8486466127797655748697),(918,1139534413736288413),(934,131956831207503),(941,1121515066753458342),(946,252231818856939542),(947,2941231),(948,8590467132),(950,436899747295928376),(951,3449209),(953,1094503917638443206),(954,8929061901823307538601),(955,9187564043223428407462),(957,3383424),(959,576527280542253112),(960,70375254491224),(961,1966177),(962,3481959),(964,8486326530506415587462),(965,100617260703894),(969,9150666051479267770566),(970,1058448728514674830),(971,1360143716006092842),(973,869298094524981345),(974,1094478076094898346),(975,1080983767806124125),(976,3506304),(977,129204092354606),(978,16174784685),(979,1966305),(980,133605830926517),(981,138554573062273),(982,1094477525801844870),(983,63144820787416098778774548763889860667),(984,56221839824645732097507474),(986,8855491099955487432747),(987,139104596893867),(988,12765664862997775466522),(989,869297544567718041),(990,1139547611231568050),(991,106115288629401),(992,3121505),(993,117657945956491),(996,2892097),(999,8892389088408227872910),(1004,3416379),(1006,102814874558598),(1007,76472675504789026187223188),(1008,76169447916704787734986908),(1013,3481903),(1014,28521652262),(1015,133604757184693),(1016,3449175),(1017,136905372786861),(1018,828762948696744074),(1020,869290946961080477),(1022,136345952133207),(1023,136354474958935),(1025,9187573042176412975271),(1026,869293696008708264),(1027,26038927436),(1028,869296444989079705),(1029,1139547611231617208),(1033,1139516821147631770),(1035,436899747295928380),(1036,842273747645841542),(1037,1062978718233223343),(1038,1085473625686343855),(1039,1094504467595583658),(1040,3416411),(1042,16913465473),(1043,1121498023584923801),(1044,16644571318),(1045,1139547611231748312),(1046,15772475506),(1047,16644833409),(1048,136355549806721),(1049,8633923006042299809964),(1050,1085494517078286505),(1053,1085473624679514269),(1058,70377133318173),(1060,128650578813027),(1067,128657490829387),(1068,3481969),(1070,129206173802669),(1072,74960522106096258035064984),(1073,1139547609419407541),(1074,132503567728809),(1075,8486484158686758821927),(1081,102816753819802),(1082,98967926169768),(1085,111829918476942290041921591),(1086,138555109056627),(1092,1053944579265749130),(1094,14020088508102268911676),(1096,9150639005139001606187),(1099,1085496717980852429),(1100,129207784136843),(1101,16643530807),(1102,129207784038539),(1103,11807033228537447759978),(1104,930969599633454664084024131609),(1106,1139544862318485724),(1108,13651108582383788974135),(1109,139102986346675),(1111,138553096077409),(1113,139104060407989),(1114,103915594293390),(1116,11585073225236054728730),(1117,109411771653779054783848495),(1118,3416427),(1120,563003285842878489),(1122,132506923311277),(1124,6899906536868590977174),(1128,83568722632727),(1129,121510599155912),(1130,1117025214578606280),(1131,136904298930380),(1135,4722852930459380867114),(1136,106115020226720),(1137,614090802156015483349516943512),(1138,74960522106096258303393944),(1140,1094477526070509718),(1141,1094477526070542490),(1142,869297544030929050),(1144,139104060383445),(1146,977398780709625990),(1147,133605831188693),(1149,136905573990569),(1150,1094498968359362743),(1153,576511335945879578),(1155,1099011915513651410),(1156,1085471426126151848),(1161,109412398870107956041179215),(1162,136905372786864),(1164,123709622419609),(1165,226507516026905),(1167,8523206506205483950226),(1168,8892375597952793968813),(1171,1099011914909311159),(1172,1103511113872875695),(1173,1085494518957400233),(1174,579421832480597857292998754439),(1176,3408000),(1179,8670987639222433071242),(1182,869297543762387097),(1183,1139516820946133145),(1184,837765199746654355),(1186,5132066197314019215469570044534936),(1187,4722911466257004249113),(1188,1121530462130856089),(1189,132504104698025),(1193,4543804506497560939126830763540628),(1197,13208413754460270772294),(1199,576514084792098841),(1200,1966159),(1202,116010826260627),(1204,1121523315976634537),(1206,73450914556265487358607560),(1207,8560329705974331457736),(1208,1040455772629557383),(1209,134702725243034),(1210,9335174031210683580598),(1211,1121530463808970968),(1212,1139547611231781084),(1213,623997044361407791257462669479),(1215,1121529911972389045),(1217,9298276039463033012434),(1218,1121528814004240556),(1219,1013429226123526328),(1220,9298212957725321977899),(1221,8707921672962785788108),(1222,1139544312227045589),(1225,1139544861915750605),(1226,1008925627905581208),(1227,13873000952519625441368),(1228,136905372827879),(1229,101167352135815),(1231,8389140509),(1232,132504104632497),(1233,9335169526511544410281),(1234,133605831123122),(1235,1135039612953886861),(1236,9335151511563212128460),(1237,9187573055923462873301),(1239,8590467128),(1240,8892393559566422908984),(1243,1139540462862344379),(1246,136902151184556),(1247,70373106745400),(1249,8670811988390866698375),(1251,76171292834334579537576138),(1252,9039746870964569555086),(1253,1666466560019808338),(1256,1085473625619144864),(1257,76473745650166570851860680),(1258,136903694680181),(1259,1139543212648267957),(1262,544757697290793403921059741836),(1263,76171477315286115515269330),(1265,1094504467595583690),(1266,9335151511563211866289),(1267,13624508557),(1268,1139544311555645621),(1269,106115020071065),(1270,4464548965583463874585),(1271,127008761258150),(1272,819750801304248454),(1275,76473745663680668939780263),(1277,8929066404872709161106),(1278,1139543212648243404),(1279,846779546028187787),(1280,1058449279075721355),(1282,1103514962096447634),(1283,576524531696025650),(1285,1139547606465912911),(1286,9335169527061703000269),(1287,1094477526137757862),(1291,8560329705972183711912),(1292,73146875099735434166681735),(1293,136905572950073),(1295,616564265157791339876579729574),(1298,16107962497),(1299,136903761952921),(1301,9298280542513911234761),(1304,138554573168781),(1305,1121523865665151129),(1308,1139547609687875765),(1309,132506654875817),(1310,8929070911221921120426),(1311,576524531696156754),(1313,1121529912375042229),(1314,623997044361322215168565248160),(1315,9298276039463032750258),(1316,1139539913106366621),(1317,1121523865061089449),(1318,21475369016),(1319,851233662061707329),(1320,1103514961828012178),(1323,4612122917624928018491),(1325,13208386729564038815782),(1326,96720817879224517306884156),(1327,139104597278893),(1328,1094478076094898330),(1329,1121529911972421813),(1331,1139544862318100653),(1332,7600909834916786684038),(1334,119305401016411),(1335,76473745663680668939722921),(1336,136901546647657),(1337,1058462474557808840),(1340,1008927827197239452),(1341,8744810635517526139046),(1344,130305752514731),(1345,1121529913046376658),(1346,1117015867454570701),(1347,851282596369686674),(1348,9298276040561604960416),(1349,132504104575136),(1350,1094477525197996179),(1353,136904768463029),(1354,1121523315305160857),(1356,12618090910408166268950),(1358,8965964399368870273158),(1361,106115422871725),(1363,1139547609687883957),(1365,106114550341785),(1371,9187460452737296728210),(1374,1121529364297031849),(1376,131953543487662),(1377,842272097640358027),(1379,74962367014719950362837190),(1381,1062978718233125003),(1382,131953609793590),(1383,626472622208523650349258973356),(1384,131955221250102),(1385,1121523862846480534),(1386,1085496717980688557),(1387,1058448728716075162),(1388,1094503917571096746),(1389,9298280542513239957673),(1391,11806492703664504217625),(1392,102816485294234),(1393,134702188167317),(1394,38689205305894383349358621),(1395,133605831155925),(1396,1094503917571219669),(1397,67706930276891641863389332),(1399,981904030141407378),(1400,8486322025257252274310),(1401,70729798237268071574225031),(1403,9187564045425740357849),(1405,1094478076094881962),(1406,8670987648019868237962),(1407,1094478076094660755),(1408,9335174031208602861721),(1409,175929444278328),(1412,6899911046515867697290),(1413,128107668996300),(1414,1121496924475957398),(1417,106115557187752),(1419,29058523178),(1420,1966304),(1421,101167351849095),(1422,1360188254817796143),(1424,132506990272685),(1426,8966135548799832473746),(1427,1040432681274695830),(1428,8523413684433464967302),(1429,8634085135073625366571),(1430,130305819254922),(1431,1040450824424702118),(1432,563013731606028348),(1435,127008760782983),(1436,1139547611231699154),(1437,139101979648157),(1441,846779546095444138),(1442,129207784546474),(1443,846779546095444141),(1445,16107962574),(1446,70371898638374),(1447,6936818043812968784040),(1448,1966286),(1449,9335169527061367193780),(1451,824256600088977543),(1452,9298276039463032791218),(1453,132502963724459),(1454,102816283992218),(1455,8523413693231168536710),(1456,1094503917571063974),(1457,8486466149785069477952),(1458,102816753819818),(1459,9150666051479267508390),(1461,623996742166819330510323900585),(1463,995415378779332754),(1464,6862977020473640075402),(1466,139104395583661),(1467,1139539913509134509),(1468,1139539913509036205),(1469,842269349196808334),(1470,586850076478099532079491612810),(1471,833266548525547670),(1472,1053939631262097546),(1473,139104932995265),(1474,75264635291046463315312792),(1477,1139547611231781052),(1478,8486321992267675230262),(1479,869297544769216672),(1480,9335151511563211866284),(1481,626471413208682846405227020459),(1482,833262699832221838),(1483,71032730812578761746538634),(1484,869297544567799968),(1485,1058470170803527855),(1487,1135028616763613340),(1488,1121502421899878560),(1489,131957099831405),(1490,136349643120727),(1491,604188189569231917139658973359),(1492,123709286932626),(1493,136353804386393),(1494,1040445325188653191),(1495,96768768532615),(1500,132503232192687),(1502,1085496717980590253),(1503,9187577558973266985127),(1504,1103484724587069579),(1505,130303873360038),(1506,8633913992795529773222),(1508,132506721984692),(1509,1139516821147680944),(1510,1117024664621359272),(1511,126457662332999),(1512,6510092344),(1515,12886417473),(1516,12416188481),(1518,1040445325121503367),(1519,138553095626845),(1520,9335174003719671251113),(1521,136905372336297),(1522,1094503917571219657),(1523,136905574195369),(1524,1695834),(1526,12886450241),(1528,9335174029561348718773),(1529,136905372663977),(1530,1139544860908789941),(1531,8707921672960638042284),(1532,1103480874954039442),(1535,4722911482202137485337),(1536,932341339932188806),(1537,76171182140359338062487722),(1538,824254950485975175),(1539,1094475876803190950),(1542,74962292980016535538368664),(1544,981870491076845706),(1545,1008927823371657368),(1548,132502896615595),(1549,8486484144393913065499),(1552,1835214),(1555,8929061902373466005673),(1556,1085484072120484009),(1559,842273747646120104),(1565,113643749955257346237980728),(1566,1058449279075877039),(1567,133605830647955),(1569,1058458625931321514),(1571,824258249557745814),(1572,1094477526137757831),(1573,6899911046515666509959),(1574,1835087),(1575,103367622207080622914215958),(1576,9334894773395344654475),(1580,842270998598623371),(1581,842269349196906635),(1582,101716906614956),(1583,842274297670353043),(1584,8486524694388450672815),(1585,104581012674759272432328730),(1586,9298240006267967250602),(1588,1040432681274720431),(1589,8523238036351483216022),(1591,869290946692645017),(1592,8389369885),(1594,101716906614955),(1596,13208620921142909927527),(1598,123158255870139),(1599,16309346410),(1600,15503081578),(1602,119857236893723),(1603,1013416031379914905),(1604,1013416030842986649),(1605,136901614297260),(1606,1058470171138973835),(1608,824254950418882710),(1609,846779546028318867),(1611,869298094256513184),(1612,576509136654090262),(1613,1139547611231748280),(1615,828762948898177171),(1616,4722830402015615115286),(1617,8633913996085943459883),(1619,1121528812057993369),(1620,85768014356507),(1622,12885434424),(1623,8966176069101918019757),(1624,11806492703664571342873),(1625,8965964399368870363290),(1626,134702725259445),(1630,12618554794363924963398),(1631,1099011913835569335),(1633,6863017558368784269427),(1634,1040455772629491847),(1636,109417084915129649931706447),(1638,13208337187768711438383),(1640,139100906021032),(1641,71031291808897980798419078),(1642,932341891634380939),(1643,1572920),(1645,132506923163821),(1646,8966135553199758000274),(1647,111829881547431942942285874),(1648,106114617417881),(1650,8301904130713262031001),(1651,1121529912375124149),(1654,8929070911222122463402),(1655,1013430876128936089),(1657,53330676506653),(1658,9335137999113585819817),(1659,12765583798204147130397),(1660,554663635604325655115828756628),(1661,1121520017038639257),(1662,1121523864255791257),(1663,138544975405144),(1665,1139547611231649980),(1669,15237573608169932406810),(1670,9335174031210683621558),(1671,75264635336085756714582188),(1674,1121530462734917785),(1675,73450914551752541345202310),(1676,129206173704365),(1677,139104060121269),(1678,9335142493365619548306),(1679,139104395559032),(1680,12766200854575686836250),(1681,139104396075177),(1683,103916131229862),(1684,70729798237272470224715911),(1685,66498779342142890883367052),(1686,7583834172),(1687,6899915548466227757198),(1688,9298140903428007329856),(1689,9298276025712023183453),(1690,16175169705),(1692,1080969475833340076),(1693,8634058113479887781935),(1696,563016480385097815),(1698,130304678666394),(1699,932341891634348167),(1701,75264229273503114548084790),(1703,113813010628679),(1704,1058448728514699406),(1706,9187564043226314096814),(1707,824254950418858126),(1708,932341341542989959),(1709,138553162956897),(1710,7084369463005371957271),(1711,66497856824778177679360139),(1712,869297544769151130),(1713,4722884447410435317786),(1714,69520134529876093897367686),(1715,1049439880529387670),(1716,136905372475561),(1719,4722888963654446407730),(1720,76473745663672971553325268),(1721,1139547609419391129),(1723,9335174031209408135340),(1724,65289816399338940839149714),(1726,138555110064257),(1728,1121528813870022824),(1729,8634058124473125273682),(1730,1139543212648267948),(1734,1139543211641364653),(1736,1121528811319795872),(1737,6899906536868456636566),(1742,1116992771736477756),(1743,1121528813870317752),(1744,1837521980254511180),(1745,1121528812863414441),(1746,16911966267),(1748,1117005969499996225),(1752,119857237680263),(1753,896306371543924372040243961903),(1754,16644964481),(1755,986391133134340230),(1756,134702188298408),(1757,119859250946183),(1762,9335174031210683146397),(1764,737358),(1769,8965964399369407144070),(1771,9298167919527810760758),(1774,833266548458487961),(1775,3948013092329243402269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084754 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237c6da89a119e9 0x1ac40a086a5027a 0x10b435484310d5a 0x942b784b50d6e) (w 0xcb40b688608283 0x4e42b7814101f2 0xbe40e985190a3e 0x33c05281570d6e)) (q (w 0x1ac435686a91952 0x8c012842d0862 0x4242a940c98192 0x29a067c45117ee) (w 0x113451f413991ae 0xda41d2866b0283 0x163c30a86290816 0xf5c17b82fb0b12))) (q (q (w 0x1cc038834b07b6 0x77c18280f882af 0x69c2b686bd040a 0x13dc2f785090a1a) (w 0x19ac35a844d09e2 0x156c011811b0696 0xbdc18e83d48357 0x2a42c886290356)) (q (w 0x1adc52481570156 0x31c012843b0aaa 0xd2c21886ad0192 0x1bc08d842d0d62) (w 0x1abc338807300e2 0x18343218611085e 0x94452e41578046 0x102c1b48a07034e)))) (q (q (q (w 0x2ac2c48615063a 0x55c24b866318c6 0x10ec2aa85730bca 0x10c435680c9018e) (w 0x1aec21686b10696 0x1bc01186ab0236 0x1abc338807300e2 0xeda055c611085e)) (q (w 0x292429282cd08ae 0x218c07c8a5f1676 0xe7c1678bcf060a 0x313c54c838d0d7a) (w 0x46c3d080ab0c0e 0x19c435d834b0046 0x10b421886b10d4e 0x32421786af004a))) (q (q (w 0x1af411182828157 0x297c2d88509018f 0x142428c80c682af 0x24ac5e7838c818f) (w 0x196427f8409068e 0x1124216842f0862 0x1ac435b82f9093a 0x183445e86ad085a)) (q (w 0x15a425a80230862 0xbcc35e41ab804a 0x264c04d8139179e 0x22820d5c4310356) (w 0x1ae409c86bd0446 0x26c45289930d6a 0x22ec35241d3804a 0xfa40e986b7011a))))) (q (q (q (q (w 0x15a425a81ab00de 0x1dbc0ab80f9018e 0x22f43d086670c0e 0x8c306811b0d56) (w 0x1ac435686a70ce2 0x10bc357842d0862 0x9406480ab0c66 0x8c14f88e4811b)) (q (w 0x18cc14f80e51a06 0x103c3ac40ab804a 0x103c39d40c78d06 0x1a9406388bb0cfa) (w 0x1dbc0fc80fb1786 0x199c25a88bd0b96 0x138c2b7860d0ae6 0x292415185090b82))) (q (q (w 0x942168a5f0b62 0x10bc357808d11a2 0x31e06480ab0236 0x1dbc338840f0d79) (w 0x55e08d85c10cce 0x192c4d483170589 0xd9c23885150902 0xd1c1c68389059e)) (q (w 0x142409d850308a6 0x69c0d480fb02ae 0x15542e0864103f2 0x15cc2e584eb03da) (w 0x234408d87a10c0e 0x121416785a082af 0x4ec1cf84530716 0x181c0ab851911f6)))) (q (q (q (w 0x46c46881ed0f42 0x25e4262813882af 0x1dfc3a84139804a 0x32c434441a99942) (w 0x1a120d5c11b0e16 0x6ac1d587251876 0x199c2f2876f0352 0x9b42e0811b0ae6)) (q (w 0x138c284856f019e 0x10c44d18993098a 0x3e409c86af11a2 0x2ac0128633085e) (w 0x46c2d440cf8192 0x12fc4c6848a8353 0x1c1c28887028357 0x256a0e9c3ab0c7e))) (q (q (w 0x1a0433382d10cae 0x4ec22481d30d0a 0x170408d81a90a12 0x1af406781ab09c6) (w 0x3e40f681570272 0x2ac0128633018e 0x10bc357808d0192 0x31c07c81570136)) (q (w 0x32401286330156 0x26e21786af011a 0x46c32081ad0d75 0x23446885c10157) (w 0x31e04d842f0d5e 0x39415f83ef0ad9 0x32401280c7053e 0x111a063c08d03da)))))) (q (q (q (q (q (w 0x39415f856d0a8e 0x2aa067c025053e 0x4e635788d10416 0x1bfa09dc2130d0d) (w 0x1aea0abc67d0426 0x2ac321815710f6 0x1abc21688d10c1a 0x33c04d808d085e)) (q (w 0x6a628480c9018e 0x55c1b28a990275 0xe7c3d080ab0c0e 0x46c0d481390a9e) (w 0x234404d80c7019e 0x10bc357842d011a 0x2022046c6a90192 0x23449f872d04c2))) (q (q (w 0x1c596409b8192 0xb2c03480c101be 0x943ef40698a5e 0x2ae064808d01c6) (w 0x2ac04ac095088d 0x32404680e301e6 0x25406f40c7804a 0x15bc06380f902e2)) (q (w 0x94064808d01c6 0x38c59d8cee812b 0x31e01280c9011a 0x3ec448899708e1) (w 0x16f43b7817b02f2 0x36ec17385730cce 0xc9c22380db073e 0x10b421784d3058e)))) (q (q (q (w 0x5d4284811b01c6 0x132c67740df8862 0x15b42b7809b01be 0x324012808d01c6) (w 0xc9c6dd80da81bf 0x11c426983c305ce 0x29ec0968197088e 0x10c406f86a50212)) (q (w 0x234071842d085e 0x37e012856f0192 0x37c228814d1649 0x18c5d4842f0862) (w 0x32404680e30fbe 0x37e012856d0a3e 0x4e6648808f088d 0x111c046808f1639))) (q (q (w 0x114c59281390d4a 0x147c3ef80631752 0x46c06f85730b7a 0x25406380f90136) (w 0x38c2b7856d00d2 0x10b401280c9011a 0xec01384b2811f 0x37e06280db13ce)) (q (w 0x4e610180fb0459 0xc6dd803b01b5 0x246409c809f0116 0x23c26280df09f2) (w 0x26c08d85730b7a 0x31c07c87df00c6 0x15bc2b68069012a 0x94064808d01c6))))) (q (q (q (q (w 0x246201dc42f085a 0x942238d350996 0x1e9c064808d01c6 0x32401d82a301f2) (w 0xa8403380aa8077 0x1a6064808d01ee 0x940348cfb0075 0xee064808d01c6)) (q (w 0x1ad2034c33f0685 0x281c1c681f308c6 0x2b44034866d0696 0xb6430386570d5e) (w 0x11d409487a10cce 0x154427185090236 0x2a5405688fb0b4e 0xec2178431048a))) (q (q (w 0x1a621680250566 0x7411a8d670aa1 0x2d42046c263147a 0x2df2047c5510912) (w 0x8d40e5800700a2 0x782047c25f011e 0x10c420986a502a2 0x4cc08d803b085a)) (q (w 0x23c13280a30d5e 0x10bc067856f011a 0x3e46bb82950862 0x236012803b1472) (w 0x1ac435d8bcf0605 0x1a40748446811f 0xec51c8d7701f2 0x169a034c08d004a)))) (q (q (q (w 0x82c66b408d8482 0x26e01d808d012b 0x326c318826b08a5 0x10b421785191ae2) (w 0x181c0a4409f8076 0xb643d086af008a 0x1aba055c4850252 0x2f3c05d40c78292)) (q (w 0x10c43d086070d5e 0x10b401d808d0236 0x131422b40bb885e 0x10c405d896f11ae) (w 0xeec04f80ab0782 0x46c1cf83c50136 0x10bc216803b011a 0x1ac42c386ba8177))) (q (q (w 0xf044b784490d5e 0x3261cf83c50156 0x69c12d84ad0261 0x31c0378045161a) (w 0x32422a87a10c0e 0x153428480bb0ade 0x9421784310156 0xe7c01d808d0236)) (q (w 0xeec04d809f078a 0x23403484e3085a 0xec0128a3901f2 0x78c5ca824a80d3) (w 0x1bb440e81990982 0x8c21684311066 0x944a58200811b 0x8c144808c8137))))))) (q (q (q (q (q (q (w 0x26c419881d0f7e 0x1a43d38a0d0076 0x1aba046c0250ada 0x10c413280a318c6) (w 0x23430688210076 0x1d5a04dc42f085a 0x1ac446f87271ade 0x35bc38d409f8236)) (q (w 0x4c2055c70f0e22 0x27c0998a3d1256 0x69c10088ab0156 0x115c01d84310136) (w 0x15b4284856f096a 0x10b4046811b004a 0x972046c42f0f4e 0x234145809b8236))) (q (q (w 0x943d38d850076 0xec1458bec811b 0x27e01d828b0d56 0x2ae265819d1851) (w 0xeac2738db517fd 0x322415e8671025e 0x6745a840bb8d7a 0x142403484310176)) (q (w 0x148407c842f0d5e 0x94046809f0ada 0x2ec0558acc8177 0x3e4011851f0ade) (w 0x23404f856d0a42 0x2982055c4e3004a 0x166410584fd0d82 0x1af463f86b90d6a)))) (q (q (q (w 0x70402b878a8177 0x12fc0aa80ba80af 0x12d405586ab092e 0x1a4046809f0ade) (w 0xa9a05dc0250076 0x2ec063c26309f2 0x15b401d842d0862 0x2ee0468025013e)) (q (w 0x1904410838307b5 0x1a9c17c860d0efe 0x46c35886bd0b1a 0x28c6d486b70d5e) (w 0x14241318267034e 0x9404f856d0d56 0x1a405580bb0862 0x1a6217842d0076))) (q (q (w 0x1a4099811b0b59 0x9404f856f096a 0x10b405580bb0862 0x374c0958bae80d3) (w 0x1e2c35080570d86 0x3e405d80690382 0x23404f856d0a42 0x68401d8025085a)) (q (w 0x872012c0250076 0xaac399403b8046 0x15e39d87350e42 0x364a034c1e317e9) (w 0x13ac515408d9922 0x340c05c880a813f 0x2e609a854e8157 0x1bc205dc5790cc9))))) (q (q (q (q (w 0x1b7a064c6f30896 0x35c00040cf971a 0x46c5b185f681bf 0x4c63d68ad681d3) (w 0x3a2055c5b10155 0x3a637f870505f2 0x2f8209cc28515f5 0x4ee09c80f914de)) (q (w 0x2c0440588d71709 0x8dc20241498a32 0x2ba45f282cc829b 0x80c5c28d1c82af) (w 0x8c355417185b2 0x5ee01f89c282f3 0x185c69382cb12a5 0x34bc1af836d06e2))) (q (q (w 0x70465f8b570862 0x50c01f80231892 0x31244e481111ab2 0x2f5a0d0c111007e) (w 0x6cc12641a98046 0x2661b580988357 0x82c0bc80231959 0x74e01786be8397)) (q (w 0x1ada081c1031261 0x1ad435881e199be 0x46c5ec820683cb 0x7fe0bc81f38046) (w 0x1a94011811b04f5 0x5e40ff81110423 0x98c5c08b5a83ff 0x34bc5ae8c110522)))) (q (q (q (w 0x2d416c822b01f2 0xc0ff800d0026 0xb6205ac3cd086a 0x8444d780130416) (w 0x6920ffc0230236 0x4446ac818d0286 0x2d40ff8023007e 0x26ba05ac179079a)) (q (w 0x46c00081a58cf6 0x10c40ffc1790046 0x2ee435c4211816a 0x69c10681b3068a) (w 0x1bc3308c491336 0x836011811b17b2 0x355c58481ab0411 0x6340018023041a))) (q (q (w 0x1f404641ab8222 0x115a0d5c1430356 0x35640d589710342 0x2d4108803f0222) (w 0x10c421a800502f2 0x8c08d81a4816b 0x10c40bd81fe8343 0x2f6416c41a5816a)) (q (w 0x46c08b81a50357 0x6aa0d2c1790046 0x32ba0d5c0230236 0x8ac05f80f90522) (w 0x140018c49067a 0x25ea0ffc013079a 0x312c0d98b7715aa 0x7fc22a81a91336)))))) (q (q (q (q (q (w 0x40d281a10356 0x5e421880b502f6 0x2dc407c40b5886a 0xfc0888003016a) (w 0x18ac40b86b282f7 0xd141a741a18d36 0xcda0d2c1a10d66 0x36ec0d2837b13ce)) (q (w 0x326c0778435054a 0x4ac0cb8775070e 0x5e4011817b025a 0xc05a8b71000a) (w 0x3be01f8111031a 0x349c0118b8519f1 0x36ec10181db03ba 0x3bc1158111086a))) (q (q (w 0xea4338417b816a 0x5e40bd81a10d66 0x5c405a84350d5e 0x8ac10181b703ba) (w 0x534088800501de 0x2243a440ef8222 0x3bc000414d8dde 0x1afc13a86a881df)) (q (w 0x5e4011811b0ed2 0x6960028a1882f7 0x2e2a0bdc0b502f5 0x3e43d2817b099a) (w 0x188a0bdc99b036e 0x28140e68b851156 0x140bc810b02f6 0x266c21880ef016a)))) (q (q (q (w 0x28140b886228353 0x3bc05a800502f2 0x6820b8c99b0862 0xc84152842706a2) (w 0x279c1cf8c9b0a36 0x368c2448be71a6a 0x5c4603817b01e6 0xe1c58d83370352)) (q (w 0x140bc80b50046 0x72c21a843101de 0x262077c64f086e 0xc694409986e2) (w 0x17402c833c82e3 0x5ee0e088fd19ba 0x35920d0c3091595 0x6920d4c003007a))) (q (q (w 0x300c25641a580fa 0x7363e485ea8397 0x17a4314850f0281 0x50617d82f90b1e) (w 0x198a0edc1b719b9 0x30f20ffc3fb0692 0x8360a881cb18ca 0x846009800d0f29)) (q (w 0x33f210ec21903f1 0xeac0404223847a 0x3cc0948bc48103 0x8b61f8863e844b) (w 0x8e60c583330965 0x8fe096812508e1 0x92611d8a93057d 0x20aa112c22509cd))))) (q (q (q (q (w 0x1eba055c0ab04ee 0x112c489424d84ea 0x95e08982d884a3 0x201a12ecb610d75) (w 0x3032130c3f307ea 0x8c0df83e503c6 0x97c15e8aa3137a 0xa0a135c28b1686)) (q (w 0x82c35786bd1b6a 0x2e4428482bd137a 0xa2c5518c3d04d6 0x2f3a135c1bf0ce2) (w 0x1724303838b08e2 0x1af435383ab03ee 0x4bc6a380110ce2 0x204c65981a70f5a))) (q (q (w 0x53c105818504d6 0x2a8c4de86af1686 0x8c022828b057a 0x14841f24011837e) (w 0x134093825f01f2 0x134008818c809b 0xaf45518b43037e 0xaf455187bf0516)) (q (w 0x14845c940118516 0x6540c880f90272 0x4614580110332 0x664026c0251631) (w 0x21cc6098068825f 0x1efc160886501f2 0x544567828b057a 0xaf401184e119da)))) (q (q (q (w 0x10c41458011025e 0x1a41f084388273 0x3e2034c02510e6 0x2b3c09c806910ca) (w 0xaf42708ced02a2 0x441458023025e 0x1a40a1839a80d3 0x1aca008c0230022)) (q (w 0x1abc512867112be 0x90c4db83f10942 0xaf407b816716a6 0xa2c011839b02c2) (w 0xb3c19283d680d3 0x4be1f880a3088a 0x191c22286070ac1 0x4bc40981a709ea))) (q (q (w 0x104402286b10696 0xaf42a2824300d2 0x58428489b716a6 0xe6c3db8167192e) (w 0xa2c01186af0d76 0x1464430406981ee 0xa2c01187b702c2 0xb0426488e4825f)) (q (w 0x3dc1458023057e 0x340c0cf88608273 0x3cc1458023136e 0x1acc1d886bc829f) (w 0xfc46c687828323 0x9435786b30322 0x2c620c8c2430416 0xa2c0c8850914ce)))))))) (q (q (q (q (q (q (q (w 0x8458c4191804a 0x19fa0c8c0250322 0x6563c086db128e 0x20c40ca87810e8d) (w 0x53c5c583f10cc2 0x1abc5e5802102da 0x69c01280110046 0x1a40c8812f04c6)) (q (w 0x304c68140218516 0x23b407980f70496 0x4bc09c8021004a 0x8c14580690322) (w 0x25d4252813a8043 0x14645c58b911a1a 0x2e0c010828b0046 0x4be5c1804c80d3))) (q (q (w 0x1ad209cc02311c5 0x1ae435e8db50b0a 0x1abc35286710d4e 0x4ee011812f0022) (w 0x53e29081bb07c9 0x1d920c8c0230089 0x1ad40808d1f0432 0x4409d86a50042)) (q (w 0xfc42cd413b8322 0x5f409d86708323 0x4e625d81388277 0x1ac42dd81910c05) (w 0x19c44178d1f0d66 0x4435780eb0bb2 0x4bc330817d0042 0x3e2075c14f0d76)))) (q (q (q (w 0x4ec01080eb1476 0x1340128023008a 0x23940088138809b 0x13415f812f0046) (w 0x2aac15f404d8516 0x44010804d0f7e 0x160c59540118516 0x1a940208b830f6a)) (q (w 0x1bbc2bc89888043 0x4f40ba811b0042 0x4f435440218d6e 0x10bc00840418d6e) (w 0x10608d8041009b 0x2192075cb990235 0x35f44e880f9033a 0xb408d412f8236))) (q (q (w 0x3ac09782410f4e 0xb609980410236 0x4cc07589a10f4d 0xb608d802d0586) (w 0x3ae2238a450235 0x1e1423284310dd1 0x6bc00d412f8b8e 0x7e40fd820f042e)) (q (w 0x40409e8075025e 0x90c1e280ea8037 0x13ac08d801b0cea 0x4f437881ef0032) (w 0x115c6aa80c90b56 0x15dc37a801909d6 0xb4651898903de 0x5d408d80230082))))) (q (q (q (q (w 0x46a00dc6b7027a 0x2d9462e402d85ca 0xb7c14582bf0582 0xb608d89d1005a) (w 0x2fc416080911479 0xb43d588310516 0x46c011801b0042 0x6fc008401b8266)) (q (w 0xcba010c11b0f56 0x1aa4010802d804a 0x1d4a010c6b7027a 0x2092020c73f0af2) (w 0x46c08f86a9009a 0x1adc09e801b0042 0x14fa026c82f0037 0x840268b830036))) (q (q (w 0x1d9c23c401b8236 0x15e437240218f2e 0x13608d80230db6 0x46c064cb83105d) (w 0x94097c53f01d7 0x46c0eb89a08273 0x1b942ba86e28277 0x53e08f8824827b)) (q (w 0x4bc09c813b057e 0x4e6197812f8236 0x4e209dcac10391 0x1c5c0417d804a) (w 0x27945f88a3d14a2 0x4ec048811b0046 0x8c0be88310122 0x4e409781750236)))) (q (q (q (w 0x940758a248123 0x209408f832e825f 0x4043f980408273 0x13412080f90b8a) (w 0x75c09c87ab05be 0x46c16082bd0416 0x4bc04881a70036 0x326c2be8b388083)) (q (w 0x72415b804d9b6a 0xa2c543805f03b2 0x24608d80230082 0x3e40488ba11b69) (w 0x76408d832f053a 0x13407c40918082 0xa2c54381c900be 0x46c15a81d90046))) (q (q (w 0xcbc020809102d2 0x7246c88b12809b 0x8c08f801909d6 0x13402081d90236) (w 0x8c09e404d904a 0x9b469d40918236 0x104145842d053e 0x3ac026c04d0236)) (q (w 0x2ce2075c04d0a7e 0x72402f85191a1e 0x1eac145829d150e 0x76408d80231062) (w 0x106020804d01d6 0x94c2e987eb0f2d 0x2d6435d404d835a 0x10400d8091009a)))))) (q (q (q (q (q (w 0x2422020c45908a6 0x46c13680410482 0x46c16186a903be 0x2c4a020c53f029e) (w 0x53c02082c30482 0x106412811b0a7e 0x28ec3a985750ea1 0x3e2026c11b0a0a)) (q (w 0xa14026811f1b22 0x46a026c11b050e 0x13a202fc11f11c2 0x1a7425a829b130a) (w 0x10c438a845d1176 0x94c2e9863500be 0x1d2c21681ad0e66 0x35543a986f10dba))) (q (q (w 0x8c00c84eb08ae 0x134136801b0236 0x20940ba853f0082 0x46c0a782c08083) (w 0x1652020c0410a7e 0xafc13682971836 0x3e411d874b0de2 0x53c216819b033a)) (q (w 0x13ac22b8d550082 0x46c011853f0032 0x8ec5c7805f82ea 0x53c0cd819d01f2) (w 0x24608d80410a7e 0xa5c3698ddf0d1d 0x219c15f826d050a 0x1b7c4d0842d0476)))) (q (q (q (w 0x1040a780910202 0x6427584571aaa 0x5d408d80230a7e 0xbe421886d68123) (w 0x33c21684a30db2 0x6408d80230dbe 0x3e4124811a819f 0x8600c802108ea)) (q (w 0x8ec02f804d057d 0x33c35b802101f2 0x2440bb85b5117a 0x6427584571aaa) (w 0x66c0ce81750046 0x46c020853f029e 0x141c35d401b8036 0x6e00d88248043))) (q (q (w 0x32400d4041804a 0x8200dc0410236 0x1061a3844909de 0xcbc00d80251449) (w 0x137401b401b8036 0xafc1428a9308fa 0x231407c823b11c2 0x46c6c8801b02ea)) (q (w 0x66016801909d6 0x6600c811f0059 0x6600c80251049 0x1aea00dc19d1911) (w 0x6429f402d8f7a 0x64512811b1706 0x1aea00cc019105e 0x4bc4124037948e))))) (q (q (q (q (w 0x1a940cc832e809b 0x17e097811b0032 0x132048c12f065d 0x17c04885f1122a) (w 0x46c00c86a50046 0xb040b189bc80bf 0x66402f804d0586 0x6600c86a50236)) (q (w 0x14fa02fc0b90d75 0x1340978019023e 0x1363b480198122 0x12743318557147d) (w 0x6417c86690c6a 0x2e654686ba8123 0x1afa064c7f30c09 0x94355868d108a))) (q (q (w 0x13740c540cf8032 0x54c44e87931316 0x196400482c90596 0x114411381dd037a) (w 0x6fc68b846b0212 0x46e0a3823081d7 0x47e2288271045d 0xfac56a848101f1)) (q (w 0x91a097c451037e 0x13445a381490002 0x33442cb856b02da 0x940df806901f2) (w 0x4e600c82ac80d3 0x4ee1488287019d 0x10b4218814b018e 0xa9403580c0818f)))) (q (q (q (w 0xff425c866480d7 0x148c48340c18032 0x8cc1ce413d93be 0x5b640f86ba829f) (w 0x1aea0bbc4510671 0x6ec35d417d836e 0x6560de86ba8323 0x1aea0cdc51d0d75)) (q (w 0x13fc35d419d8a42 0x6de28186ba833f 0x1aea0ddc4510d75 0x13ac22b41bd8f5a) (w 0x75e27c86ba8393 0x1aea0ecc0190879 0x6429d41df8a32 0x83e1a986ba83df))) (q (q (w 0x1aea10bc3550d75 0x13ac1b1422786ae 0x9061ad86ba845f 0x136a123c0190ab1) (w 0x70435d42498032 0x92e28d86ba8383 0x1aea0e2c1c50d75 0x200c35d41c38386)) (q (w 0x9c6275845484d7 0x1e0213bc4eb0b9d 0x260c35d427b8032 0xa1600c86408507) (w 0x1aea143c8e90d75 0x277c35d428992fe 0xa564d586ba8517 0x1dea14bc7730d75))))))) (q (q (q (q (q (q (w 0x642b942998032 0xa7600c86668537 0x1e8214fc0191261 0x6433442a38032) (w 0xaae47b86ba854f 0x1aea156c9a50d75 0x6428942af93c6 0xad632c86ba8567)) (q (w 0x19aa15bca430d75 0x2b1c35d42c18032 0xb1657386ba8587 0x1aea168c01915bd) (w 0x271c35d42d586b2 0xb9657f86ba85bf 0x1aea043c0870d75 0x312435d42f392da))) (q (q (w 0xbe649386ba85ef 0x1aea17dc79d0d75 0x2dac35d4303941e 0xc462758ada860b) (w 0x1aea18bcc9b0d75 0x2c9435d432594c6 0xcb64f486ba864f 0x1aea197c0190bed)) (q (w 0x202c35d43319a06 0xcf666e86ba8677 0x2d3219fcad90d75 0x646ce43438032) (w 0xc6600c83188693 0x1aea1a7c4eb1479 0x1ea435d4135826a 0xd4e00c83ce86a3)))) (q (q (q (w 0x1aea1aac01915c9 0x27dc35d4357928a 0xd6e00c854086b3 0x16ca1b1c4eb184d) (w 0x30fc35d43658032 0xda654e86ba86cf 0x1aea1b6cdd30d75 0x371435d43799966)) (q (w 0xe1e00c89028707 0x13621c6c0191b05 0x1aea1cbc6bb0032 0x13ac38e439d89f6) (w 0xec653786ba8757 0x358a1dbc4eb1579 0x23ac35d43c38032 0xf3e6b886ba879b))) (q (q (w 0x1aea1e9cce70d75 0x140435d43d587d6 0xf8600c8ca087af 0x1aea137c26f0d75) (w 0x135435d43e5974e 0xfae00c88de87d3 0x318a1f7c7ef0d75 0x6464c43fb89d6)) (q (w 0xdfe275837e880b 0xeba1eec3dd0d75 0x13ac4fd43af8032 0x102e00c8a068813) (w 0x1aea1b0c3610d75 0x13ac1cd42eb85d6 0x103654186ba8737 0x1aea207c5b10d75))))) (q (q (q (q (w 0xe5435d431f863e 0xaee15d86ba872b 0x1aea052c0a50d75 0xce435d44118c66) (w 0x104e00c89be8673 0x1aea20cc60b0d75 0x13ac04740a7814e 0x10762ee86ba811f)) (q (w 0x1aea0a4c1490d75 0x55c35d41db83b6 0x13ac00c810282af 0x69627581a48207) (w 0x502098c1310d75 0x13ac50241418032 0x5ee0bd86ba8843 0x1aea0ffc01903fd))) (q (q (w 0x2ac35d44278da2 0x6600c824c8157 0x1aea064c0c90d75 0x34c35d40ff81fe) (w 0x3ae07586ba81a7 0x1aea08fc11f0d75 0x1a435d412f825e 0x31e06386ba80d3)) (q (w 0x1aea09ec13d0d75 0x208414f417782ee 0xf6e1a383db049b 0x18e2214c2130825) (w 0xc46af4307860e 0x15b4265852a8877 0xe9c39d443d8ade 0x3d429644458e62)))) (q (q (q (w 0x11561f8827a88a3 0x11222bc3f904f5 0x1fc414e445d81ce 0x18ba233ca9908c7) (w 0x83450b446b8ff2 0x11e60dd820c88ef 0x2ec13d85390565 0x9f205dc2990cb6)) (q (w 0xd0412480bb0246 0xa6431d804d019a 0x19fc0b987008177 0xace3c282a68247) (w 0xd061a583a706a9 0x335223dcb170535 0x50c06b4145828a 0x4cc1a1448181e6))) (q (q (w 0xbb61768b2e8687 0x1b4245c0530041 0x1b61be81e915c6 0x10942f088590491) (w 0x2e1a5800a83d3 0x1b6a124c1510391 0x3e21bec70102e6 0x64c6cf897703c6)) (q (w 0x3346ae41e3832e 0x34cc3a3448f850a 0x2f741248cc48933 0x126e1a5840a8493) (w 0x127615f81e70fc1 0x2e92134c3ff04d1 0xffe004822101de 0x27b2231c4630711)))))) (q (q (q (q (q (w 0x15fc35f837504ea 0x2d435e867b0d52 0x21433883ff01de 0x1aac1a3806f0f86) (w 0x10c435986af0046 0xffe02c843516de 0x1abc35e83a708c5 0xffc4a486b308c7)) (q (w 0x10d4577835f06de 0x1641a3806f0862 0x178c15143ff886e 0x1acc5d180ba893f) (w 0x128635586b90d7e 0x12a4540805f11a9 0x4c12e800d066e 0x8440098d59002a))) (q (q (w 0x10c416480470002 0xd7c1b7864f15de 0x1640458435045e 0xc2db401387fe) (w 0x22c009800d002a 0x10d41af82cb07fe 0x133c35f401380b2 0x10dc009404797be)) (q (w 0x1661f18b6e8027 0x17e16582ff06bd 0x124a03ac0750439 0x114c09a421190ca) (w 0x11d423886b4826b 0xd6c07d82cf08b6 0x19c410c80750102 0xa8c303829b0b96)))) (q (q (q (w 0x1d629a86af174a 0x1acc55189bd0f35 0x2d3a040c6a918fa 0x31346e44219880e) (w 0x8be1e8842d043b 0xf0c1c383470649 0xd6e05183da85ff 0xd6c192824d07f5)) (q (w 0x28c21886ad10ae 0x28e41ba424d87a2 0x28c17f824d07e2 0x312c16c42ff87a2) (w 0x3e21adc0f70456 0x5441968b77069a 0x632196c1bb08f2 0xb1415a434d832e))) (q (q (w 0x78e0f1891486df 0x4441858db719a5 0xd6e1ad83de87b7 0x7746dc80c7038d) (w 0xc3c0978936838f 0xad416482cb0586 0x10c40df833d038e 0x45c14b81290376)) (q (w 0xc002825d022a 0x10bc0e3833c8587 0x4a40dd82c305aa 0x97408b8005052e) (w 0xcf41ce80ea838f 0x47a075c1bb064e 0x6540bb82ad05ba 0xe5457e80f902fe))))) (q (q (q (q (w 0x941eb80eb000e 0x6ec59481bf0862 0x71c12e82970252 0xd9c24580dc81d7) (w 0x241d980b30386 0x2bf4187857b094e 0x2ce0df817b126e 0x1665d480591a55)) (q (w 0x36c06e80e317f1 0x106c241853281b7 0x1640cf80db0556 0xa401a84150396) (w 0x22640ed863d01f2 0x9406780b3000e 0x4a40dd81bf0862 0x44c01181c7052e))) (q (q (w 0xa2a014c25d01d6 0x7f46dc8083098e 0xb344f7816d021a 0x11da02cc1bb168a) (w 0x9414589690192 0xcf41af8059064e 0xb6c18782b5000e 0xcfc16682d705de)) (q (w 0xa40dd8b4502ae 0x31406e80ce80b3 0xdc417c8a310046 0x2ac0e58227073a) (w 0x5b414a840d0496 0xaac1568b4502ae 0xbca041c1bb00b2 0x125400b80090612)))) (q (q (q (w 0x6ec26b80f316ce 0xc3c00182e68157 0x2d1419f820f0862 0x6ec02c82c90052) (w 0x43c21782e68167 0x2d140b684150862 0x6ec02c82c90052 0x2ce04180b3027a)) (q (w 0x5b405981bf0155 0xb240148b45067e 0x16604181bb00b2 0x1640038431061d) (w 0x940dd8b45067e 0x20e1c883b480b3 0xa92055c2d714e5 0xbca059c1e702c6))) (q (q (w 0x67c145842f0a86 0x9401481bb0106 0x542a287b08107 0x31c0108005002e) (w 0xad41da82e705e6 0xce44b4842f01f2 0x5604180290376 0xed417182410011)) (q (w 0x262c16380150516 0x9401481bb0156 0x20e02c82af006a 0x20c16584311315) (w 0x63449b40838376 0x2cdc00b84dd025e 0x6fc17382f30006 0xb7c21882c90052))))))))) (q (q (q (q (q (q (q (q (w 0x20c25380250596 0xed2055c1bb00b2 0xa400a828b085e 0x250200ac0ab004a) (w 0x36e450b833d02f6 0x139c15a812502fe 0x27bc17782db05be 0x9401481bb058e)) (q (w 0x1640418167094e 0x10c400a40298156 0x5ec4f840158052 0x25a2014c15d02b2) (w 0x166594811911ea 0x110420d863706f5 0x5ec05980cf01b6 0xa0c48f80590046))) (q (q (w 0x9c19e835f03ba 0xad400180070062 0x44c0ae40278862 0x106c067403182f6) (w 0xb346b083290107 0x59450b84830a8a 0xad40ac80f302ce 0xde2055c0150062)) (q (w 0x97c12d80ab0212 0xcf41af8283064e 0x9c0188431062a 0x2d7407c40ab802a) (w 0x2ce1b383d5038a 0x151420d82bd019d 0x316166896f0652 0x31e22080d50855)))) (q (q (q (w 0x374067845d093d 0xd1c02980c7088e 0x11741428acc80a7 0x31c22380dd019e) (w 0x14c01081a700a2 0x11b42a882cf0416 0x31416383c10906 0x22d4299899909c6)) (q (w 0x56c07b816702ca 0x4240bf81850166 0x2ac00283670052 0x10c401383150062) (w 0x9e15a86af002a 0xc9a014c367017d 0x13040c54031830e 0x10c403180c702d6))) (q (q (w 0xb34241846b083e 0xc400281c30232 0x8414189691b72 0x99c20f843f0882) (w 0x1461f8838c8063 0x1274544854512dd 0x10b40df80cf173e 0x14e1ee84410862)) (q (w 0x54218834700a1 0x29a40184051885a 0x2d7c02c8053004e 0x1c1b381c3038a) (w 0x10c421681bf000a 0xf7401081dd01f2 0xaac028828312d2 0x27bc0624007887e))))) (q (q (q (q (w 0x3514013887502ca 0x10c421681bf04ce 0x36c2013c0f90276 0xc64f78b5f0836) (w 0x106c2a282bf019d 0x110421881bf12de 0x5c0de405387ba 0x2e7c2418ac308da)) (q (w 0x10b40df803100a6 0x77407c813b0862 0x9c21f896907ba 0x774218830d064e) (w 0x10fc4b483dd0042 0x5415580510506 0x20a003c007085a 0xa0c003802306ba))) (q (q (w 0xaac21f80510042 0x8614681b8800f 0xa1423385091435 0x4241a640278816) (w 0x14620183788063 0x5e2029c1bf0871 0x1f7417b820b0826 0xb3202cc2fb04da)) (q (w 0x2b8407c40638a52 0x20e0a88d5116f6 0x2ae2448af717e5 0x1544223848d0835) (w 0x2ce12280cf078a 0x31600083931631 0x321c06780e30165 0x3141e28551025a)))) (q (q (q (w 0x81c02240b3848a 0x5ec03540c580de 0x1bc022878b0386 0x9407980f5037e) (w 0x22f4664406b819e 0x287c23840c7853e 0x3562428235021a 0x1e9a06dc449018d)) (q (w 0xf843a640dd97c6 0x2cc09280c50d5e 0x4b42a8839f037e 0x3ae27180dd0256) (w 0x138c07580db08dd 0x4b409280250d62 0x26c4ee40db81ba 0x36c6c889a7019e))) (q (q (w 0x1544221843f0776 0x3d406e812b025a 0x154204dc0250166 0x111c20d848d012a) (w 0xe7c5e7838a81b7 0xa743f8843101b6 0xeec0eb806a81b7 0x4a4135854d087e)) (q (w 0x1145868235018a 0x2cc07980db00de 0x6fc04d8015019e 0x110c5f987a680d7) (w 0x1ae0df86af00d6 0x1ae0358d690f4d 0x26e0358d691631 0x3161ab857d062d)))))) (q (q (q (q (q (w 0xf2c1b98be713a5 0x77c053899505da 0x2cc03580c5024e 0xb141e740c5837e) (w 0x31422940db837e 0x1b52062c0a701b6 0x1abc06ec413091e 0x2cc04d820b046a)) (q (w 0xdcc198826d037e 0x29c1b5802d034e 0x1c0c66686d481d7 0x1a141098d4a8213) (w 0xa7432b81091a5a 0x3cc07a86af01ba 0x7a435c40dd88ea 0x62435280dd0056))) (q (q (w 0x3ac18b835908ea 0x12d4252826d034e 0xdac4788331005a 0x36c224809b06e6) (w 0x3144fe81570762 0x6fc059806b132a 0x69c01640db814e 0x30c1c481f7068e)) (q (w 0x6fc35780450bfe 0x1aac58185db0d4e 0xc5c10582350d72 0x27f406d83cb05e2) (w 0x29c1cf8995018a 0x26c03580b3037e 0x29e0df836e805b 0x1ac2061c39f1bad)))) (q (q (q (w 0x26c061812314da 0x1ac4059806b005a 0x1c340b9868a818b 0xb404d80c3018a) (w 0x30e35880b300d6 0x532062c02d0d7d 0x1a9401580db8bda 0x214103810501bb)) (q (w 0xb404d81c10386 0x1ac40628235073e 0x14c07781bf0166 0xd92042c0c300d6) (w 0x99462f826d0266 0x1a9402a802b01b6 0x1e2c07d81050066 0x14c07780850406))) (q (q (w 0xe7c016809b0d62 0x265406180c5046a 0xce0df80b300d6 0x3740a680890dd5) (w 0xeb41de86a50056 0x1544135812d0606 0x3cc0df82351b46 0x26c03580b30d62)) (q (w 0x91a015c033005a 0xb61fb84330f82 0x1560df88c10d5d 0x2cc413c80c11b41) (w 0x15433b868504f6 0x1abc47d85090242 0xcc5f983f7037e 0x1ac406280b30136))))) (q (q (q (q (w 0xcc1be867e8067 0x2cc035809b0056 0x1d245e8870c8067 0x34c42198dd7042a) (w 0xa8c31086af074e 0x1d7c25b80ba80ab 0x1d8c3a387590e16 0x1560df8054810b)) (q (w 0x3e46a8833303d5 0x6fc1ea8b9b08c2 0xbc44698c428137 0xcec3db814908a6) (w 0x77c20783dd062e 0xe8c2f4832e8167 0x306203836c8177 0x8d4525812905b1))) (q (q (w 0x31664f8cc28187 0xf3206dc20b0199 0x3c19b405980b2 0x6fc1ea400f802e) (w 0x3765c18180802f 0x114a075c19d063d 0x82c52640ef8bae 0x13f41d786bc8213)) (q (w 0x1afc22f868c821b 0x11d463c410f8d56 0x1d22062c551018a 0xc6a08cc42d1ab6) (w 0x2bba08fcb2102de 0xa24115812392ca 0x44c3bb4125856e 0x4a61598a5a824f)))) (q (q (q (w 0x3692096c7ed054d 0x4be35586a9004a 0x21f424d413d8046 0x45c06d82028293) (w 0x6ac0a4414d82f2 0x45c09e814d034e 0x10bc357802502f2 0xc0a0a4c42d0d62)) (q (w 0x45c0bc814901b6 0x23c3574117827a 0x1bc15186070293 0x55e099847a829b) (w 0x8c0a680cf00b2 0x45c09e842f085a 0x3ec1a1414d8862 0x8c14380cf00b2))) (q (q (w 0x2bf20adc14d027a 0x56c138800302ae 0x55e2188117085a 0x69c1058a4d06fd) (w 0x2324085878b040e 0xc011815702b2 0x176c0a68175027a 0x10bc14e86450532)) (q (w 0x42e216815b022e 0x8240d381f306fd 0xa743228023029a 0x45c216815b085e) (w 0x53407d812c829b 0x10b4001810b0572 0x56c138813d0862 0x424074410b822e))))))) (q (q (q (q (q (q (w 0x50c271818f1636 0x42c35281110046 0x10bc09e82990bb6 0x782074c42d022e) (w 0xbf40378209034e 0x94439341098222 0x1ae402b81090e5e 0x1ad408586a509c6)) (q (w 0x18d43c282a30c0e 0x5ec14e8645054e 0x10b408b842f08a6 0x4f4074835b004a) (w 0x824037814880af 0x181c0c68197185e 0x2ee2084c1110546 0x2c6c10482110366))) (q (q (w 0xd6c02b8109001a 0x94229817b01d2 0x4f42178431085a 0x42c3528111022e) (w 0x1e5413882ea801b 0x1a94088800d172e 0x10c409e81170216 0x952006c003085a)) (q (w 0xe3a00fc253003e 0x16e42854057839e 0x5840b4826681d3 0x82c07d81f48213) (w 0x9b409982bd0312 0x17242ea88b904b2 0x108c21e410b835a 0x2de408d41118542)))) (q (q (q (w 0x46e0518b5c822f 0x4e2096cb7f040d 0x4e628b821b03aa 0x5260ca819b036d) (w 0x63a0a6c0fb03f5 0x5c20abc18d18ea 0x14a413b4159816a 0x32d42a7415b8a96)) (q (w 0x6fc357415d8456 0x24e049881882c3 0x6fc33883a90d5d 0xff42f741638d66) (w 0x87c10d80190b26 0xa6420985db0cb6 0x5960df8baa8033 0x11f413a84250d71))) (q (q (w 0x1afc355808f0d52 0x36e4102806f02ba 0x3dc0ad822b0a9e 0x10c4012839f01ea) (w 0xa8c303802302ca 0x58c21682990bb6 0x4f40b1415b82c2 0x1a342038262827b)) (q (w 0x28c1fd82690296 0x1afc07c809316ba 0x56c09e80c30d62 0x5942188025073e) (w 0x5841518611001a 0x9a061c163085a 0x1aa4353834b035a 0x10b402281650d62))))) (q (q (q (q (w 0x6fc06186af02c6 0x21cc4b9854e827b 0xb4c0d785e88297 0xd2c3dc849f004e) (w 0x10c435886a70d5a 0x1abc21682a30c22 0x10a4355415b837e 0x99407c826d0622)) (q (w 0xd2c01381a716ba 0x52c35886a7011e 0xe9409e815b0146 0x5942188025073e) (w 0x1abc1518607008a 0x58c21681bf0186 0x24a407e40c38ce2 0x57c00c40fd82a2))) (q (q (w 0xadc35580f904ea 0x10b4358806b0046 0x6635480250d7e 0x258209ec2750851) (w 0xf4c07280f91076 0xe5c346813d0d56 0x1ab435480190d4e 0x941cf86b10d7e)) (q (w 0x1ac0b083a50862 0x58c061842d02ca 0x3e43ee8b5c8033 0x3415b81c1019e) (w 0x396216806b0046 0xff413380a31a41 0x18a407c85e70276 0x11242278133002e)))) (q (q (q (w 0x32045d18cc907d6 0x1ac22c80c9002a 0x9435f842d0d62 0x102064c4310d5a) (w 0x11940fd8041834e 0xc6c4b0415b8202 0x3e409d815b0d4a 0x2f3c24f8347064a)) (q (w 0x172c32b80c90d6a 0xa6c14e8611117a 0x1a9c35682a3053e 0xe9400c80e5008a) (w 0x6fc0b2806b02c2 0x58c218842d073e 0x9ea00cc6710186 0x246c35540c3845a))) (q (q (w 0x10ca072c2990d7a 0x29407c413b839a 0x1441488378814b 0x9b41b686a880a3) (w 0x176c02284130bd6 0x1d4353415b8532 0x1af40728023037e 0x259455b40758ce2)) (q (w 0xadc144822b132a 0xa22072c075037e 0x3e464582b70246 0x2c2a015c02b037e) (w 0x8ac4ca854d042e 0x3e415b819b0512 0x48e2168075037e 0x3e2092c1bf0249)))))) (q (q (q (q (q (w 0x5765cd83331aa2 0x6240de816904c5 0x186a0b1c14318b6 0x11435f8c8b18d6) (w 0x10e4233802500de 0x1abc03a80190d62 0x30820b2c0f7037e 0x5960b28167885a)) (q (w 0x10e42ed80250239 0x6fc35481670532 0x3e408d87b8823b 0x3406a81410126) (w 0x1c402280730d7e 0xd2c23380250c22 0x6435884390546 0x6fc357845900ea))) (q (q (w 0xc8c03a40938d5a 0x50621686b30237 0x59e13d827d0851 0x1a9c0b380570231) (w 0x50407c812101aa 0x474049842d0d66 0x5940df80750032 0x2c2d7826080af)) (q (w 0x2e151827b0c0e 0x10c4049cbe90d66 0x1abc35580570656 0x15e00c81bf08b2) (w 0x1ad435682c10d61 0x6402b811d8d5e 0x3e2090c22f037e 0x69c0e78b0d08a2)))) (q (q (q (w 0x4e4424849b1492 0x1a342f3864d03a2 0xfc41f983f507f2 0x11435f85db0c86) (w 0xa6414f827b00de 0x14d400c84670bda 0x1abc1a586b500ea 0x2fa435986ab037e)) (q (w 0x15e02b81210862 0x1aa40d3824d04c9 0x10a409e828504da 0x49435380450426) (w 0x1ac40df86af00ea 0xa12090c0250d7e 0x1a9c02281a70426 0x4cc35482fb04c6))) (q (q (w 0x1341f5826d04ea 0x48407c87f31746 0x1ac421c80250d7e 0x20b464086ab0d5a) (w 0x1d402b8033037e 0x35408d81228243 0x1d40df842d0d66 0x35423f86a681ab)) (q (w 0x48421686b30d56 0x7c2c740d580ae 0xb4410f80f10362 0x56c2ed87d904ea) (w 0xa7c354807100e6 0x1afc06083e10532 0x10e401280cf001a 0x1abc35586b50d5a))))) (q (q (q (q (w 0x57c0f680d50032 0xcc0df812501f2 0x103a00fc05700ea 0x1c603a801908aa) (w 0xc7420085fd0091 0x12614e827b0fe2 0xf446e48a0b00e9 0x1afa039c42d0d66)) (q (w 0x6403980f18092 0x2f3c21686b307a2 0x3c2039c1bf0d5e 0x1abc5e7807300e2) (w 0x7c1e8842d0d66 0x35402b8019037e 0x1ab402283e0803f 0x6fc35780190d6a))) (q (q (w 0x9b4214868e80e7 0xfc41fc8aa70822 0x3c603a801904f6 0x7e00f80d500e5) (w 0x3942f680f10d7d 0x1c407c86b30032 0x2fa400c85ed0d7e 0x10d401984310d66)) (q (w 0x7c355807500ae 0x15e2338be8803f 0x2222038c69b04f5 0x1c456080d90876) (w 0xfbc0a482bd0d66 0xf2c1b58377064a 0x11f42348b8501ba 0x8ec0bb80a70906)))) (q (q (q (w 0x1d41e9819b04de 0x1abc022843900ae 0x1c600c81bf0046 0x103c1f8827b0d65) (w 0x35467f8be881ab 0x15c019807101f2 0x8c35780450872 0x6fc00c8075003e)) (q (w 0xf4410e40718d66 0x15c21c407180e2 0x2f3c2024057837e 0x6402b843501ab) (w 0x8c0df80450d5e 0xfc420780a481bb 0xcc00c86b304f6 0x1c4457807501ba))) (q (q (w 0x3722052c6b3003e 0x39603a8b830c3e 0x1abc06e8bcf0091 0x39408c8019037e) (w 0x7c03883d1086a 0x1ac2024c6b3014a 0x10b4357801908ce 0x8c0df8049008a)) (q (w 0xfbc4c34071803e 0x11ca052c3d30476 0x1062248041029a 0x1a9c02080c70d61) (w 0x29407c87f309c6 0xe2c1c482cf068e 0xa6c14e85cb0fe2 0x943578019002a)))))))) (q (q (q (q (q (q (w 0x7c01181bf008a 0x124216807100d6 0x7c011807300ea 0x6633880490862) (w 0x2c9a00fc7ff02c1 0x64000817901b6 0x308419580928083 0x7e00f845902c2)) (q (w 0x31a416c807b0841 0x8dc08980411292 0xf0a020c0190002 0x28c20382930d46) (w 0x3f456b826301f2 0x6fc35781750f46 0xa4c64940458d52 0x35cc62880f90012))) (q (q (w 0x82c2a78509008e 0x3ec23e81f90d72 0x72435b847308da 0x6b43548249008a) (w 0x127c01382cf034e 0xd2c21a829b0b96 0x2a540df86af17d2 0x2a418c40278032)) (q (w 0x2bc22686290bce 0x126a023c29f0c86 0x29340d3820b13aa 0x116424b8047008a) (w 0x6fc14c85db0d5e 0x153a022c019152a 0x1aa443d8509012a 0x6fc14f86430d5e)))) (q (q (q (w 0xbfc0a5404797d2 0x1afa024c1bf0d5e 0xe6c1368375111a 0x12407c8143069e) (w 0x1adc02381e30d72 0x1a9c0138079008a 0xe7c1d08a950082 0xcac21a8be90016)) (q (w 0x1abc14c865b1842 0x40df86ab0d66 0x2e00f84590032 0x7e04184c10811) (w 0x9e00c8ddd1985 0x1065bc8c650471 0x11642e83331169 0x95a010c0b10041))) (q (q (w 0x4140134047846e 0x10c3ca402781f2 0x5441ed808d180a 0xc2c00c8655004e) (w 0x2e6c1f6801e80d7 0x1ec648401f82a2 0x6432a80090f9e 0xc2c00c81a50086)) (q (w 0x7e035801e8087 0x6432a814f01f1 0x153c243806280d7 0x289c07c823d0446) (w 0x14a031c019194e 0x9c400c80010086 0x462021c8290016 0x1aac35481cf0112))))) (q (q (q (q (w 0x9c45de804300a6 0x10e00c80010016 0x2ef4021801f00a5 0x2c13880190002) (w 0x275c07c401f9696 0x1c632a80268087 0x2ef400f8c8d00d5 0x64000800b04e2)) (q (w 0x1ce1a5846280d7 0x1cec36c82151361 0x1bc03986ff088a 0x29e468d8067013a) (w 0x348c46a804301f2 0x6fc25f89fd0196 0x58444b84350656 0x2c138801f177a))) (q (q (w 0x10e03580190002 0x7a033c7fd19fd 0x225c03180430a92 0x2c1388bbd003e) (w 0x10e35980190002 0x18e00c823306c5 0x9a020c1470081 0x323400c865502ba)) (q (w 0x1aac27e8bd0804f 0x1ce2d186d880d7 0x10c020802700d5 0x40058271003e) (w 0x23ec41340758032 0x6b420585090a9e 0x5841a580270d4e 0x9c400f80430082)))) (q (q (q (w 0x9e00c80010016 0x12ac2628da50d55 0x1aa40138a270602 0x640058271003e) (w 0x7c21a86b100ea 0x34e411c40278d66 0x104013815102ba 0x64000801f0086)) (q (w 0x1d6a00fc00b04e2 0x6411b85510cf2 0xe044e58948804f 0x1aba020c019073e) (w 0x1d60df80438ffa 0x40c52d85370199 0x3ec24c8d310072 0x311c0968201034e))) (q (q (w 0x15c037829d0cae 0x1d413d83f10d5e 0x6400080630d6a 0x6fc0058c21086a) (w 0x21240204083803e 0x190c357839f004e 0x6fc14e8657053e 0x11d452d80388083)) (q (w 0x2b4c10080fb0073 0x1bc1f88c47025a 0x20c020805704f6 0x1abc14e865701f2) (w 0x308421a86b5037e 0x7c00c800100c6 0x2c35a40418016 0x1cd46a0875880c7)))))) (q (q (q (q (w 0x1afc27384750252 0x2dd45908bc301f6 0x40c984350d5e 0x20e00f81bf0032) (w 0x112c52d8a7109e1 0x6fc357834b0d6e 0xa7432b829f0c86 0x6411b8cc301f6)) (q (w 0xefc490409381ee 0x2452d80c508ea 0x330c07d80930e6a 0xa7432b8083046e) (w 0x3dc21a81a5003e 0x30840208193028a 0x1acc03180190002 0x7405e80088083))) (q (q (w 0x35421c83a70d7a 0x234037807b00fa 0x47c0df80190002 0x7600c800102c2) (w 0x2b44a48bc10011 0x1ec1cf83a70d7a 0x1bc02b8019011a 0x5840ac8435011a)) (q (w 0x6400081bf003a 0x1acc00c8001023e 0x7600f800b0082 0xba2020c1970449) (w 0xe7c03a804b013e 0x2c01e8af1006a 0x308400180190002 0x353c65e404b803a)))) (w 0xf457880350096 0x1abc00c80010006 0x2c1518607003a 0xe6108435037e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033811097),(1,8892339555406980210785),(3,9298199468923451842674),(5,127008626966643),(6,15100993671),(7,113813010833543),(8,139102583791803),(9,14161666199),(10,1058472921126355058),(11,124257364779122),(12,152),(13,1085491218207809689),(14,1085490668385001587),(15,129207650222195),(16,102816485187731),(17,1581239),(18,2072801),(19,108208048306936155466424390),(20,8338910191807794069618),(21,1121516166265012338),(22,4612208495364301086808),(23,111834788881267204559659058),(24,1085494515534733454),(25,136903828775026),(27,9298276030114096889970),(28,59488064558021471891241108182957531174),(29,1950159254032228399),(32,1085496165540421801),(33,136353803935833),(34,1058459724570550445),(35,9187518983037898842265),(36,9187532509779968041051),(38,532540),(40,6899870505871676227698),(41,15034171598),(42,623989487689375285112440889435),(43,8265123192968470781974),(44,842273747042017394),(45,8043627195683057139855),(47,7896156836882275721362),(48,9187564043226247004313),(51,1135043452049514583),(52,626472924513526810933300887666),(53,136352328237153),(54,1103506163989913714),(56,56221802908635737378340979),(57,8043600137796509712449),(58,16643792985),(63,15101305032),(64,1121519465471008826),(66,623996742056138886409568059506),(67,1098981675721973874),(68,8389140539),(71,103371644061222677013782550),(72,37783175096033157212422223),(74,1573049),(76,959382729845317782),(77,8670987648018593210482),(79,9298280541962477576307),(83,1099002568523849842),(85,1121528814138826921),(86,1121528812863299737),(89,76473745605119577045704818),(90,963884132261617799),(91,3383643),(92,842266599142613106),(93,299608995853370561062601113606),(96,6899906534668695027826),(97,9334597490184165007416),(100,7343089006293245856820531062259796),(103,15101067420),(104,8892371075659052998829),(105,824258247879999602),(107,8486322025807343861928),(108,932341341542989970),(111,69521499588938100039286937),(112,869290946961055897),(116,62266173527083829852643420),(117,76473413509683054946721906),(119,8892366596249084100783),(127,1121515066619011186),(131,932341891634372743),(132,102816216883354),(133,1059735010793124028277760385050),(134,74961665822243220898897980),(135,1441290432109838449),(136,1139543210299138205),(139,72544220164525770350649517),(140,16913227900),(142,8486484176286730051672),(147,9187564043223428407471),(151,15101067450),(152,71031291772857637833588850),(154,73753109108649057020461170),(155,108208011521560239842902054),(157,37782510941183410327478328),(159,108202698242195238399959087),(162,932341891634405515),(167,1085468127255666841),(171,833264898855452814),(176,86),(177,6899870508621059113074),(184,8634008573885799587975),(189,8338910223695779127410),(190,100617462112370),(193,1053962173196869770),(200,102816485367922),(205,136905640812658),(206,139104664068210),(207,134155586912370),(208,1062978718568669323),(209,175938773450938),(212,8486434621845811880075),(218,123158255771823),(219,134154512908402),(221,129208120270962),(222,842271545871089778),(223,215),(224,102816619585650),(225,100617327632498),(226,102816350888050),(228,15705333875),(233,111834936590378910347878450),(235,134705409581170),(236,193520556802136),(237,68312352552513623454531698),(239,139104933027954),(242,111834272426527463511351346),(247,1693419988130267224),(255,4612167953621134778447),(262,9298240006267967332527),(268,6899893028269067665565),(272,100615582834826),(279,219),(280,623994324019996184319509258410),(287,127006882013353),(312,15436898419),(317,6510313560),(320,1085496717980836020),(323,842273746773524594),(332,413),(333,432),(334,420),(335,416),(337,428),(344,21475369020),(349,9334894770645156020338),(354,124259378307186),(370,846779544618819698),(381,846779546565165170),(385,842274297670320242),(386,623996741834566266351730892914),(387,37782326473739374294351901),(397,1085470876840091821),(402,1121511768487010418),(406,8855495628299160641650),(416,36574249231378683204689949),(420,136351656190012),(424,124257498996850),(425,37481165033591828967596120),(426,3579078226249758760989),(432,5111707020012356457651222388080666),(435,124255217016946),(436,6936818041062914310258),(442,138553499271261),(444,6936818041063652671602),(449,9335174026808475754610),(451,50583642456090),(459,563012631691485213),(460,132506654728361),(469,9298276019114752237646),(475,1121528811319795827),(476,9187564034976889798809),(498,604181540218852525506794217586),(499,1121530462734835865),(500,68312463232980814893826162),(515,103916399558813),(518,1121520566325100658),(520,1139531664151781490),(523,100617461899411),(524,73752518646206061589266546),(526,8670811988390866919538),(531,8892371076209278574706),(555,53332421574685),(562,108202661326189092844003375),(576,8486344547104082747565),(588,9298276029017134923869),(589,522480784801194034),(592,9298240005718077341810),(638,136352328237113),(701,995415378242396298),(704,20268302374),(709,1121528813870129327),(715,1139544860908806312),(734,3547439),(735,11437787536558037327910),(741,3547447),(751,8523413681683813367961),(754,3547457),(758,68725987041368),(761,554655172828404418185411084434),(765,1085466478055350440),(771,3514711),(774,3408064),(776,3514715),(799,9335043359741414219832),(801,3416435),(810,824258249356419210),(811,3449191),(843,1121530463808970936),(845,1135030266030686301),(880,1117024661869609072),(950,436899747295928376),(951,3449209),(961,1966177),(964,8486326530506415587462),(965,100617260703894),(975,1080983767806124125),(979,1966305),(989,869297544567718041),(1006,102814874558598),(1018,828762948696744074),(1022,136345952133207),(1026,869293696008708264),(1036,842273747645841542),(1037,1062978718233223343),(1038,1085473625686343855),(1040,3416411),(1044,16644571318),(1050,1085494517078286505),(1060,128650578813027),(1085,111829918476942290041921591),(1086,138555109056627),(1101,16643530807),(1103,11807033228537447759978),(1108,13651108582383788974135),(1113,139104060407989),(1118,3416427),(1172,1103511113872875695),(1174,579421832480597857292998754439),(1182,869297543762387097),(1200,1966159),(1221,8707921672962785788108),(1231,8389140509),(1240,8892393559566422908984),(1269,106115020071065),(1279,846779546028187787),(1280,1058449279075721355),(1291,8560329705972183711912),(1305,1121523865665151129),(1318,21475369016),(1319,851233662061707329),(1323,4612122917624928018491),(1346,1117015867454570701),(1349,132504104575136),(1354,1121523315305160857),(1361,106115422871725),(1377,842272097640358027),(1387,1058448728716075162),(1397,67706930276891641863389332),(1399,981904030141407378),(1401,70729798237268071574225031),(1445,16107962574),(1454,102816283992218),(1455,8523413693231168536710),(1466,139104395583661),(1494,1040445325188653191),(1503,9187577558973266985127),(1508,132506721984692),(1510,1117024664621359272),(1511,126457662332999),(1518,1040445325121503367),(1524,1695834),(1536,932341339932188806),(1544,981870491076845706),(1548,132502896615595),(1552,1835214),(1571,824258249557745814),(1580,842270998598623371),(1584,8486524694388450672815),(1588,1040432681274720431),(1591,869290946692645017),(1592,8389369885),(1600,15503081578),(1602,119857236893723),(1609,846779546028318867),(1630,12618554794363924963398),(1636,109417084915129649931706447),(1645,132506923163821),(1648,106114617417881),(1650,8301904130713262031001),(1657,53330676506653),(1659,12765583798204147130397),(1669,15237573608169932406810),(1674,1121530462734917785),(1676,129206173704365),(1679,139104395559032),(1680,12766200854575686836250),(1686,7583834172),(1704,1058448728514699406),(1721,1139547609419391129),(1724,65289816399338940839149714),(1728,1121528813870022824),(1737,6899906536868456636566),(1746,16911966267),(1753,896306371543924372040243961903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084754 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2fa4354887b0d4d 0x3e411e854f0a12 0xa7c32186af0032 0x1d40568035837e) (w 0x308400e8019073e 0x112c45486a6807b 0x12e00f86a9113e 0xdd201ac01d0069)) (q (w 0x3b401a83c70222 0x194025823d012e 0xa642ed80f90012 0x1ad4037829f0c86) (w 0x181c65e838504f6 0x10d435780570546 0x6fc01e80411842 0x7c001800b003a))) (q (q (w 0x137a01ac0190002 0xc4c19088b30072 0x2bcc07c80fb001e 0x1ad41f88041006a) (w 0x10d4001803d04f6 0x414e86571842 0xe00f800b0032 0x3cc0c98c1901bd)) (q (w 0x2c00c80010006 0x1202001c6b3003a 0x1241dc400f8326 0xe7c1d38be90d7a) (w 0xd60df86af0032 0xdd40f8863f1a3d 0xfc435586a703ca 0x10d401a805704f6)))) (q (q (q (w 0x400786af1842 0x190c001801d0032 0x7c0df800b053e 0xe35987830d66) (w 0x5840d3864303a5 0x49c1148c69053e 0x641cc8cdb01f2 0x1e9c001842d004a)) (q (w 0x2804110400b8006 0x267c01d826d0d1a 0x68c35586bf009a 0x176c14d80250032) (w 0xc00586a50532 0x760d3802e8017 0x190c00c8c47004e 0x10b414e8657053e))) (q (q (w 0x9435f81bf0d5e 0x2ac00e878a803f 0xa044c584c301f2 0x1afc037839f003e) (w 0x1abc5e7808f023a 0x9c421880250d6a 0xa7c32182a30c0e 0xc21681bf0016)) (q (w 0x45c0a98070803b 0x10b400c8231041a 0x206200fc431004a 0x9b435487891402) (w 0x34b4044806f021e 0x1abc04786bf0d72 0x181c00e801f0d56 0x9c414c82a30bb6))))) (q (q (q (q (w 0x10c401281bf0016 0x2e001800d085a 0x44c14d85bd0b01 0x10c40df8b5f01f6) (w 0x2c0e48003001a 0x14241f383aa803b 0x1c5c1a5844b09e2 0x640df870f0e22)) (q (w 0x7e2168431004a 0x1afc35b834b0121 0x7c35788490d62 0x7435a829f0c86) (w 0xc2168025037e 0x18427e400b8016 0x643558a4d0416 0x2c00182990bb6))) (q (q (w 0x1a3413f82b0803b 0x27c03f844701c6 0x1e41cf80bb0d7a 0x47435686bf00ee) (w 0x1a9c5e786b1011e 0x9400c801d0d56 0x181c14c85db0862 0x1abc001842d0546)) (q (w 0xc3d381bf0016 0x6c54580f88007 0x37a00dc0190017 0x40cc80230bf6) (w 0x39c005401d8032 0x7e001800b8032 0xe7c1d38d730d79 0xfe418383550d7e)))) (q (q (q (w 0x1aa4346834b035a 0x1abc35986b10d4e 0xc4f581bf0046 0x2a5440240278032) (w 0xe9c30886bd0216 0x32141aa8cf7073e 0x3384354868d0696 0x1abc35986b10d4e)) (q (w 0x40df80030046 0x1af2017c0270032 0x1ac4354868d0682 0x1abc00e83b70d66) (w 0xbc01381bf0006 0xfe41c340279696 0x1aa4346834b190a 0x1abc0138be90d66))) (q (q (w 0x40018ce1037e 0x19a013c22f0032 0x1abc35986b10102 0x4412780190002) (w 0xbe0df8003004e 0x6d463880e90d79 0x1acc670868d0102 0x4401784350232)) (q (w 0x6fc0008027049e 0x21f2013c0030032 0xc00c85091a2a 0x126a017c027004a) (w 0x1ac40df86af035a 0xc01186a7085a 0x2582017c02f004e 0xbc35487bb003e)))))) (q (q (q (q (q (w 0x9c21880e70d5a 0x80a001c0190006 0x64089822902fa 0x66c34b401f8006) (w 0x9e0018019047a 0x8cc07c819301a1 0xbe0018019084e 0x2201ac14f0031)) (q (w 0x5c40a280370386 0x336c5ba819308a6 0xd6001803501f2 0x20d201cc5ed06a5) (w 0x3602018c031066a 0x9e0018033004e 0x2cc0ef83830269 0x43201dc003037e))) (q (q (w 0x1acc355827307f2 0x10441f8876c807b 0x4ec35f803d0d1a 0x4001801f09fa) (w 0x1af41d386ab0032 0xbc3c1403d8d66 0x1ac35980190002 0x1abc35486b1007a)) (q (w 0x1afa017c6b3037e 0x12d4284819d005a 0x4c22981a1036e 0x34c0be81db0caa) (w 0xc00c81bf082e 0xe435c402d8d62 0xe401680348073 0x1af435783a70d6a)))) (q (q (q (w 0xb600186b1037e 0x13f409d80c30d7d 0x64000802f005a 0x1aa435886ab00a6) (w 0x6fc35786bd074e 0x9c3c1402d8d66 0x1afa017c02d0d66 0x15342488d1f14ae)) (q (w 0x66c11e839f078e 0x1ac400c80f701fe 0xd600180330a6a 0x6fc11b80b31b49) (w 0x1aac359803501f2 0xe600180330032 0x33cc346803b1b49 0xbc01a80f90072))) (q (q (w 0xcc35486b30d56 0x115a016c003005a 0x338435e868d074e 0x6400086b30d62) (w 0xbe01681bf0d5e 0x644f580e101f1 0x740778350806b 0x1e0c0cc858b103a)) (q (w 0xbc12180330d66 0x4001802d0046 0x1ec600401d8032 0x2d4181828702ae) (w 0x640df8113003e 0xf942cb401f8006 0xc0df828f033a 0xa4c02d818a805b))))) (q (q (q (q (w 0xb407c81430326 0x1ff413d402f8062 0xee34d80398d5e 0x74029802f037e) (w 0xea017c0190002 0x740df80f5005a 0xe201dc0190002 0xbe01781bf0f3e)) (q (w 0x1dbc1ec81ef0e75 0x76430c861d016e 0x342c372403d8086 0x7bc10a86510db2) (w 0xf424c83a71362 0xc4c02f81b70a12 0x137423a833705ea 0xfc5d6811508e2))) (q (q (w 0x27fc1b480a305c2 0xa3435581bb00a2 0x5c0c88021005a 0x6fc00e801f0d5e) (w 0xc0298031005e 0xc6a016c0190002 0xc401680f90522 0x64000801d00a6)) (q (w 0x60c19b402d805e 0xfc08a8471092a 0xa344ff836905c2 0xc6001832d01ea) (w 0xa4401ecbdd06d1 0xc400180f90286 0xb8411f81068063 0x15403986fe8083)))) (q (q (q (w 0xc402082bb010a 0x7c017802d065a 0x64000800300a6 0x293c043401f803a) (w 0x3ac1cf8aef0d36 0x6fc19280ff0336 0xc01386ab003a 0x1a2013c019003e)) (q (w 0xb6001803303be 0x98c051826d06c1 0x152c10581d716ba 0xbe0a180030aa2) (w 0x304405f804f15d5 0x15340eb8b5d18b2 0x18942f28a4d0416 0x11a4017839f03b2))) (q (q (w 0x50c5ee86ab02c6 0xc029803301f2 0x11c013802d0d36 0x7400f80190002) (w 0x35e404c840c805f 0xc00c81bf0116 0xc1b380b88063 0x17cc2a380a68083)) (q (w 0x10404580ed0062 0xc01980f90286 0x6fc00e80190002 0x3e40a18bdd005e) (w 0x40238053004e 0x7c0198019003a 0x2bbc07f40278006 0x640df83250042))))))) (q (q (q (q (q (q (w 0xf402940218006 0x6400082910286 0x74013802101f2 0x7e001801f0066) (w 0x4c05f8d930351 0x24a456b81b700ba 0x3dc00b819108a6 0x86001801901ea)) (q (w 0x5ec17d804508a5 0x9e0a18003037e 0x4240b48c93017d 0x50c01381a901ae) (w 0x114a017c02101f2 0xc0df817b083a 0x1742b181b68063 0x4c40de881b0552))) (q (q (w 0xfc199805b0012 0xc22981511aa2 0xc40d480f30042 0x24b41e4403d805e) (w 0x1b40508a85058a 0x3b42f98013033e 0x24083803f0256 0x7404d8053037e)) (q (w 0x4e00c80010006 0x4c172826d0691 0xc40d4803d0052 0x14c3558021005e) (w 0x7400c80010006 0xbc0294013803e 0xcc00e80190002 0x4e00f80030026)))) (q (q (q (w 0x5c0c8828d18c1 0xd1437040218006 0x14c013800f0053 0x7c009802101f2) (w 0xbe00c8001003a 0x324c06c8095177d 0x75c0298027001e 0x3e40a1829104c6)) (q (w 0x400f80130042 0xbc001801d0032 0xf404d84a0807b 0x9c007802f005a) (w 0x7c009802101f2 0x14c00c8001003a 0x1f74098400f8006 0x9e2298d51007e))) (q (q (w 0x2408381970051 0x3c01881a90066 0xc00e801f00a6 0xda004c0190002) (w 0x2400281c50576 0xcc01881a9004e 0x840018053001e 0x400e801f0026)) (q (w 0xea002c6b30032 0x7400184190336 0xcc01c4009800a 0x4551800901f2) (w 0x4434d80030032 0x260df801d000a 0x3e00c893d0069 0x1400780090d65))))) (q (q (q (q (w 0x8bc00c8001003a 0x1ae2002c12f0003 0xc00d8c811b66 0x10b4358801901ce) (w 0x9435f84310d5a 0x28cc09b40098002 0x40423a8bc9001f 0x1a9400486b5027e)) (q (w 0xe5c34689eb19c2 0x1aa435386ad0d7e 0xa7445e86570d62 0x1abc0028023053e) (w 0x10b40018019037e 0x160008431004a 0x30401582330609 0x340e087dd16ba))) (q (q (w 0x10b400a80250032 0x1fd2004c0030002 0x114c0aa80c10466 0x340bd81c100b2) (w 0x10b40018019037e 0x2a8c672400d8002 0x400c80e718de 0x2e00580008023)) (q (w 0x20a4004c0090019 0x360008005019e 0x208400c83c50191 0x32040ff860d117a) (w 0x1421886ad0006 0x10b435880250d7e 0x226c00081bf0d5e 0x33c00486a70d56)))) (q (q (q (w 0x3482009c001000a 0xfc42bd80a31a32 0xde410c80f91586 0xf140198447080e) (w 0x33c0718021001a 0x1430688210032 0x10b421880030d62 0xda006c0130002)) (q (w 0x9400186bd0b7e 0x69c0fa401b8002 0x154420383e90416 0x6c1e28033088e) (w 0x119423a8449002e 0x34352813f0202 0x172c32b80130d6a 0x2414d829d0d4e))) (q (q (w 0x6406786ab01c6 0x6fc3578003000a 0x421886ad085a 0x285c1e28bcc8013) (w 0x112400385df088e 0x1ab435880151992 0x39c3dd800b0022 0xa7c45e80050032)) (q (w 0x10b401280090046 0xe00084310006 0x4fc0808475001d 0x2c32b80030d6a) (w 0x1a9c3dd86a5053a 0x2401180e70022 0x6fc00286af0d5a 0x84310032)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h15 h16 h24 h31 h55 h59 h61 h79 h95 h119 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u68 := (R u4 Z141 4)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2084754 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1381,Z2341,Z3718⟩,⟨Z554,Z1519,Z2680,Z3934⟩,⟨Z935,Z1881,(R (R Z2960 u123 123) u125 125),Z4070⟩,⟨Z1158,Z2172,(R u63 Z3271 63),Z1158⟩⟩,⟨⟨(R u1 Z212 1),Z1412,Z2371,Z3762⟩,⟨(R Z617 u68 68),Z1545,(R (R Z2724 u55 55) u61 61),Z3958⟩,⟨Z970,(R u98 Z1937 98),Z2998,Z4114⟩,⟨(R Z1232 u72 72),Z2224,Z3441,(R Z1232 u72 72)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1438,(R u111 Z2465 111),Z3830⟩,⟨(R Z667 u79 79),(R (R Z1656 u95 95) u128 128),Z2782,Z4022⟩,⟨Z1043,(R u40 Z2025 40),(R Z3096 u59 59),Z4136⟩,⟨Z1274,Z2266,Z3572,Z1274⟩⟩,⟨⟨Z459,(R Z1494 u95 95),(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨Z815,Z1791,(R (R Z2907 u119 119) u128 128),Z4046⟩,⟨(R u82 Z1103 82),(R Z2114 u97 97),Z3220,Z4164⟩,⟨(R u82 Z1328 82),(R u111 Z2306 111),Z3617,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1393 u95 95) u123 123),Z2345,Z3724⟩,⟨(R Z563 u79 79),Z1529,Z2691,Z3938⟩,⟨Z950,Z1894,Z2965,Z4076⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3317,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z1423,Z2377,Z3773⟩,⟨Z637,Z1552,Z2745,(R (R Z3965 u15 15) u79 79)⟩,⟨(R u82 Z1000 82),(R Z1955 u104 104),Z3007,Z4120⟩,⟨Z1236,Z2230,Z3456,Z1236⟩⟩,⟨⟨(R u1 Z421 1),Z1442,Z2488,Z3841⟩,⟨(R Z694 u16 16),(R u98 Z1736 98),Z2789,Z4028⟩,⟨Z1057,Z2065,Z3117,Z4140⟩,⟨(R Z1283 u81 81),Z2270,Z3578,(R Z1283 u81 81)⟩⟩,⟨⟨Z498,(R Z1498 u125 125),Z2624,Z3884⟩,⟨(R (R Z824 u72 72) u79 79),(R Z1796 u97 97),(R (R Z2911 u104 104) u128 128),Z4053⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),(R (R Z3224 u125 125) u128 128),(R u82 Z1113 82)⟩,⟨(R u82 Z1334 82),(R u111 Z2313 111),Z3632,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1399,Z2358,Z3739⟩,⟨Z598,Z1534,(R Z2696 u114 114),Z3945⟩,⟨Z960,(R Z1901 u97 97),Z2972,Z4104⟩,⟨Z1210,Z2198,Z3327,Z1210⟩⟩,⟨⟨(R u65 Z237 65),Z1427,(R u127 (R u111 Z2416 111) 127),Z3800⟩,⟨Z650,(R (R (R Z1630 u16 16) u24 24) u31 31),(R Z2751 u125 125),(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z1021 u68 68),Z1997,(R Z3016 u114 114),Z4124⟩,⟨(R Z1259 u17 17),Z2252,Z3496,(R Z1259 u17 17)⟩⟩,⟨⟨(R u65 Z440 65),Z1453,Z2525,Z3858⟩,⟨Z710,Z1763,Z2799,Z4033⟩,⟨Z1064,(R Z2089 u33 33),(R (R Z3122 u123 123) u128 128),Z4156⟩,⟨(R u18 Z1297 18),Z2276,Z3593,(R u18 Z1297 18)⟩⟩,⟨⟨Z516,Z1502,(R (R Z2645 u119 119) u123 123),(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),Z4059⟩,⟨(R u82 Z1121 82),(R u98 Z2152 98),(R Z3229 u128 128),(R u82 Z1121 82)⟩,⟨Z1344,Z2329,Z3642,Z1344⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z1404,Z2367,Z3758⟩,⟨(R Z613 u68 68),Z1539,Z2706,Z3951⟩,⟨(R Z964 u81 81),(R u40 (R u34 Z1906 34) 40),Z2992,Z4110⟩,⟨Z1217,(R u111 Z2209 111),Z3335,Z1217⟩⟩,⟨⟨Z282,Z1432,(R u111 (R Z2430 u79 79) 111),Z3823⟩,⟨Z654,Z1646,Z2767,(R (R Z3977 u15 15) u79 79)⟩,⟨Z1032,(R u40 Z2014 40),Z3087,Z4130⟩,⟨Z1267,Z2259,Z3540,Z1267⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1473 u31 31) u61 61),Z2594,Z3866⟩,⟨Z720,Z1779,Z2859,Z4040⟩,⟨(R Z1072 u81 81),Z2102,(R Z3198 u61 61),Z4160⟩,⟨(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3613,(R u82 Z1319 82)⟩⟩,⟨⟨Z532,Z1513,Z2665,Z3928⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1866,Z2947,Z4064⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u98 Z2160 98),(R u63 Z3267 63),(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2333,Z3686,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1389 u95 95) u123 123),Z2342,Z3719⟩,⟨Z558,Z1520,Z2681,Z3935⟩,⟨Z936,Z1882,(R (R Z2961 u123 123) u125 125),Z4073⟩,⟨Z1161,Z2174,(R u63 Z3272 63),Z1161⟩⟩,⟨⟨(R u65 Z221 65),Z1413,Z2374,Z3763⟩,⟨Z618,Z1546,(R (R Z2726 u55 55) u61 61),Z3960⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),Z3001,Z4115⟩,⟨(R Z1233 u72 72),Z2226,Z3445,(R Z1233 u72 72)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1439,(R u111 Z2468 111),Z3835⟩,⟨(R Z668 u79 79),(R (R Z1657 u95 95) u128 128),Z2783,Z4023⟩,⟨Z1051,(R u40 (R u8 Z2026 8) 40),Z3111,Z4137⟩,⟨Z1277,Z2267,Z3574,Z1277⟩⟩,⟨⟨Z486,(R (R Z1495 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨Z816,Z1792,(R (R Z2908 u104 104) u119 119),Z4048⟩,⟨(R u82 Z1107 82),(R Z2116 u97 97),Z3221,Z4167⟩,⟨(R u82 Z1329 82),Z2307,Z3618,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1394,Z2355,Z3733⟩,⟨(R Z564 u79 79),Z1530,Z2692,Z3939⟩,⟨Z951,Z1898,Z2966,Z4077⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3318,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1424,Z2380,Z3787⟩,⟨Z638,Z1606,(R (R Z2747 u119 119) u125 125),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u82 Z1007 82),Z1958,Z3010,Z4121⟩,⟨Z1247,Z2233,Z3458,Z1247⟩⟩,⟨⟨(R u1 Z424 1),Z1444,Z2499,Z3847⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 Z1739 98),Z2793,Z4030⟩,⟨Z1058,Z2076,(R (R Z3118 u123 123) u128 128),Z4153⟩,⟨(R Z1285 u81 81),Z2271,Z3579,(R Z1285 u81 81)⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z1499 u95 95) u125 125),Z2630,Z3885⟩,⟨(R (R Z825 u72 72) u79 79),(R Z1798 u97 97),Z2912,Z4054⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128),(R u82 Z1114 82)⟩,⟨Z1337,(R u111 Z2315 111),Z3637,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1400,Z2361,Z3741⟩,⟨Z604,Z1535,(R Z2697 u114 114),Z3946⟩,⟨Z961,(R Z1903 u97 97),(R Z2989 u50 50),Z4105⟩,⟨Z1212,(R u111 Z2203 111),Z3328,Z1212⟩⟩,⟨⟨(R u65 Z238 65),Z1428,(R u127 (R u111 Z2420 111) 127),Z3803⟩,⟨Z651,(R (R (R Z1631 u16 16) u24 24) u31 31),(R (R Z2752 u119 119) u125 125),(R (R Z3972 u15 15) u79 79)⟩,⟨Z1023,(R u111 Z1999 111),(R Z3017 u114 114),Z4127⟩,⟨Z1262,Z2255,Z3536,Z1262⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1469 u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3859⟩,⟨Z713,Z1764,(R Z2802 u114 114),Z4034⟩,⟨Z1065,Z2093,(R Z3123 u128 128),Z4157⟩,⟨(R u18 Z1303 18),Z2285,Z3594,(R u18 Z1303 18)⟩⟩,⟨⟨Z521,Z1503,(R (R Z2646 u119 119) u123 123),Z3923⟩,⟨(R u82 Z906 82),(R (R Z1850 u68 68) u104 104),(R (R Z2934 u59 59) u61 61),Z4060⟩,⟨Z1126,(R u98 Z2154 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1126⟩,⟨Z1355,Z2330,Z3661,Z1355⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z1406,Z2368,Z3759⟩,⟨Z614,Z1540,Z2710,Z3952⟩,⟨(R Z965 u81 81),(R u34 Z1911 34),Z2994,Z4111⟩,⟨Z1223,(R u111 Z2214 111),Z3337,Z1223⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1433,Z2435,Z3826⟩,⟨Z663,Z1649,Z2768,(R (R Z3978 u15 15) u79 79)⟩,⟨Z1037,(R u40 Z2019 40),(R Z3092 u59 59),Z4131⟩,⟨Z1268,Z2261,Z3542,Z1268⟩⟩,⟨⟨(R u65 Z449 65),Z1478,Z2604,Z3873⟩,⟨Z721,Z1780,(R (R Z2881 u24 24) u55 55),Z4041⟩,⟨(R Z1074 u81 81),Z2106,(R Z3199 u61 61),Z4161⟩,⟨(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3614,(R u82 Z1322 82)⟩⟩,⟨⟨Z541,Z1514,(R (R Z2673 u36 36) u50 50),Z3929⟩,⟨Z917,Z1867,Z2948,Z4067⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u98 Z2161 98),(R u63 Z3268 63),(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2335,Z3688,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1390 u95 95) u123 123),Z2343,Z3721⟩,⟨(R Z560 u79 79),Z1527,Z2682,Z3936⟩,⟨Z948,Z1886,(R Z2962 u123 123),Z4074⟩,⟨Z1167,Z2185,(R u63 Z3273 63),Z1167⟩⟩,⟨⟨(R u65 Z225 65),Z1414,Z2375,Z3764⟩,⟨Z627,Z1548,Z2733,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z3003,Z4118⟩,⟨(R Z1234 u72 72),Z2227,Z3451,(R Z1234 u72 72)⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z1440,Z2474,Z3837⟩,⟨(R Z670 u79 79),(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),Z2787,Z4024⟩,⟨Z1052,(R u40 (R u8 Z2031 8) 40),Z3112,Z4138⟩,⟨Z1280,Z2268,Z3575,Z1280⟩⟩,⟨⟨Z488,(R (R Z1496 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨Z819,(R Z1793 u97 97),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4049⟩,⟨(R u82 Z1108 82),Z2117,Z3222,(R u82 Z1108 82)⟩,⟨(R u82 Z1331 82),Z2309,Z3619,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1395,Z2356,Z3735⟩,⟨Z592,Z1532,Z2693,(R (R Z3940 u15 15) u79 79)⟩,⟨Z952,(R Z1899 u97 97),Z2968,Z4078⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3321,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1425,(R u127 (R u111 Z2411 111) 127),Z3789⟩,⟨(R Z639 u15 15),(R (R Z1628 u24 24) u31 31),(R (R Z2748 u119 119) u125 125),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u82 Z1009 82),(R u40 Z1959 40),(R Z3013 u114 114),Z4122⟩,⟨Z1248,Z2236,Z3488,Z1248⟩⟩,⟨⟨(R u65 Z434 65),Z1446,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3848⟩,⟨Z701,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2794,Z4031⟩,⟨Z1059,Z2077,(R (R Z3119 u123 123) u128 128),Z4154⟩,⟨(R Z1286 u81 81),Z2272,Z3589,(R Z1286 u81 81)⟩⟩,⟨⟨(R Z510 u66 66),Z1500,(R (R Z2641 u119 119) u123 123),Z3886⟩,⟨(R (R Z827 u72 72) u79 79),(R u98 Z1827 98),Z2922,Z4055⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128),(R u82 Z1115 82)⟩,⟨Z1341,(R u111 Z2317 111),Z3639,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1401,Z2363,Z3742⟩,⟨Z607,Z1536,(R Z2699 u114 114),Z3949⟩,⟨Z962,(R Z1904 u97 97),(R Z2990 u50 50),Z4108⟩,⟨Z1213,Z2205,Z3331,Z1213⟩⟩,⟨⟨(R u65 Z239 65),Z1429,(R u127 (R u111 Z2422 111) 127),Z3806⟩,⟨Z652,Z1643,Z2753,(R (R Z3975 u15 15) u79 79)⟩,⟨Z1025,(R u111 Z2002 111),Z3071,Z4128⟩,⟨Z1264,Z2256,Z3538,Z1264⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1470 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3860⟩,⟨Z718,(R (R Z1769 u33 33) u36 36),(R Z2804 u114 114),Z4035⟩,⟨Z1069,Z2096,Z3177,Z4158⟩,⟨(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3595,(R u18 Z1306 18)⟩⟩,⟨⟨Z522,Z1504,Z2647,Z3924⟩,⟨(R u82 Z907 82),Z1852,(R (R Z2935 u59 59) u61 61),Z4061⟩,⟨Z1129,(R u98 Z2157 98),(R u63 Z3265 63),Z1129⟩,⟨(R (R Z1363 u31 31) u59 59),Z2331,Z3683,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z194,Z1407,Z2369,Z3760⟩,⟨(R Z615 u68 68),Z1541,(R (R Z2721 u55 55) u61 61),Z3955⟩,⟨(R Z966 u81 81),(R u40 (R u34 Z1916 34) 40),Z2995,Z4112⟩,⟨Z1226,(R Z2220 u123 123),Z3339,Z1226⟩⟩,⟨⟨Z342,Z1436,(R (R Z2458 u16 16) u47 47),Z3828⟩,⟨Z664,(R (R Z1654 u95 95) u128 128),(R Z2779 u50 50),(R (R Z3979 u15 15) u79 79)⟩,⟨Z1038,(R u40 (R u8 Z2020 8) 40),(R Z3093 u59 59),Z4132⟩,⟨Z1271,Z2262,Z3543,Z1271⟩⟩,⟨⟨(R u65 Z450 65),Z1479,Z2610,Z3874⟩,⟨Z722,Z1782,Z2898,Z4044⟩,⟨(R Z1075 u81 81),Z2109,(R Z3200 u61 61),Z4162⟩,⟨(R u82 Z1323 82),(R u111 Z2303 111),Z3615,(R u82 Z1323 82)⟩⟩,⟨⟨Z546,Z1515,Z2678,Z3930⟩,⟨Z924,(R Z1875 u33 33),Z2958,Z4068⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u98 Z2163 98),(R u63 Z3269 63),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1369,Z2337,Z3697,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1392 u95 95) u123 123),Z2344,Z3722⟩,⟨(R Z561 u79 79),Z1528,Z2690,Z3937⟩,⟨Z949,Z1888,(R (R Z2964 u123 123) u125 125),Z4075⟩,⟨(R Z1176 u95 95),(R (R Z2191 u47 47) u59 59),(R u63 Z3274 63),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z226 65),Z1421,Z2376,Z3765⟩,⟨Z628,Z1551,Z2736,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),Z3004,Z4119⟩,⟨Z1235,Z2229,Z3452,Z1235⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z1441,(R (R Z2487 u104 104) u128 128),Z3840⟩,⟨Z671,(R u98 Z1735 98),Z2788,Z4025⟩,⟨Z1053,Z2064,Z3113,Z4139⟩,⟨(R Z1282 u81 81),Z2269,Z3577,(R Z1282 u81 81)⟩⟩,⟨⟨Z497,(R (R Z1497 u95 95) u125 125),Z2623,Z3883⟩,⟨Z822,(R Z1794 u97 97),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4050⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3223,(R u82 Z1109 82)⟩,⟨(R u82 Z1332 82),Z2311,Z3620,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1397,Z2357,Z3737⟩,⟨Z595,Z1533,(R Z2695 u114 114),Z3944⟩,⟨Z953,(R Z1900 u97 97),Z2971,Z4103⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 Z2197 111),Z3325,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1426,(R u127 (R u111 Z2414 111) 127),Z3791⟩,⟨(R Z640 u15 15),(R (R Z1629 u16 16) u31 31),(R (R Z2750 u119 119) u125 125),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u82 Z1011 82),(R (R (R Z1984 u7 7) u47 47) u55 55),(R Z3015 u114 114),Z4123⟩,⟨Z1251,Z2242,Z3495,Z1251⟩⟩,⟨⟨(R u65 Z437 65),Z1447,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3854⟩,⟨Z704,Z1746,Z2795,Z4032⟩,⟨Z1063,Z2080,(R (R Z3120 u123 123) u128 128),Z4155⟩,⟨Z1288,Z2274,Z3591,Z1288⟩⟩,⟨⟨Z512,Z1501,(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨(R (R Z828 u72 72) u79 79),(R u98 Z1828 98),Z2932,Z4056⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128),(R u82 Z1120 82)⟩,⟨Z1343,(R Z2327 u125 125),Z3641,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1402,Z2365,Z3756⟩,⟨(R Z612 u68 68),Z1538,Z2700,Z3950⟩,⟨Z963,Z1905,(R Z2991 u50 50),Z4109⟩,⟨Z1215,(R u111 Z2207 111),Z3333,Z1215⟩⟩,⟨⟨Z281,Z1430,(R u127 (R u111 Z2425 111) 127),Z3817⟩,⟨Z653,Z1644,Z2755,(R (R Z3976 u15 15) u79 79)⟩,⟨Z1027,(R (R Z2007 u104 104) u119 119),Z3086,Z4129⟩,⟨Z1265,Z2257,Z3539,Z1265⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1471 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3861⟩,⟨Z719,Z1778,(R Z2805 u114 114),Z4038⟩,⟨(R Z1070 u81 81),Z2100,Z3194,Z4159⟩,⟨(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3596,(R u82 Z1316 82)⟩⟩,⟨⟨Z528,Z1510,Z2652,Z3925⟩,⟨(R u82 Z910 82),Z1854,(R (R Z2938 u59 59) u61 61),Z4063⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2158 98),(R u63 Z3266 63),(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2332,Z3684,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1411,Z2370,Z3761⟩,⟨(R Z616 u68 68),Z1542,(R (R Z2722 u55 55) u61 61),Z3957⟩,⟨(R Z967 u81 81),(R u98 Z1936 98),Z2997,Z4113⟩,⟨(R Z1231 u72 72),Z2223,Z3341,(R Z1231 u72 72)⟩⟩,⟨⟨Z345,Z1437,(R u111 Z2462 111),Z3829⟩,⟨(R Z666 u79 79),(R (R Z1655 u95 95) u128 128),Z2781,(R (R Z3980 u15 15) u79 79)⟩,⟨Z1039,(R u40 (R u8 Z2021 8) 40),(R Z3094 u59 59),Z4135⟩,⟨Z1273,Z2265,Z3553,Z1273⟩⟩,⟨⟨(R u65 Z452 65),Z1490,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z723,Z1789,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4045⟩,⟨Z1076,(R Z2112 u97 97),(R Z3201 u61 61),Z4163⟩,⟨(R u82 Z1325 82),(R u111 Z2304 111),Z3616,(R u82 Z1325 82)⟩⟩,⟨⟨Z548,Z1516,Z2679,Z3931⟩,⟨Z934,Z1880,(R (R Z2959 u123 123) u125 125),Z4069⟩,⟨Z1156,Z2170,(R u63 Z3270 63),Z1156⟩,⟨Z1370,Z2339,Z3716,Z1370⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
