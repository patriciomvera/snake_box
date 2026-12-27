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
private def s2573787 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737953443865) (lf 68725718556701) (lf 3277117)) (node (lf 963870386017198226) (lf 106115557073053) (lf 1621361844068098088) (lf 3473779)) (node (lf 100617059377319) (lf 893005) (lf 16175177905) (lf 1785946)) (node (lf 864788446912544936) (lf 12617996333166656798742) (lf 139104664527069) (lf 131955757547606))) (node (node (lf 5033517067) (lf 106115288604825) (lf 139103053652125) (lf 3490127)) (node (lf 32437539397651) (lf 106115288670369) (lf 59930564976683) (lf 3391869)) (node (lf 12416589993) (lf 7584096335) (lf 134156727894194) (lf 133052584837166)) (node (lf 133602945163411) (lf 66526963769429) (lf 8658034785) (lf 138553498501216))) (node (node (lf 1204243) (lf 103916399583387) (lf 123709823844512) (lf 3318163)) (node (lf 1286173) (lf 127007486189767) (lf 68726792478765) (lf 102264782405656)) (node (lf 129205167022219) (lf 118211795902611) (lf 136905641320629) (lf 117660227125306)) (node (lf 16443154611) (lf 123709622395033) (lf 3375385) (lf 16443154611))) (node (node (lf 954848893111279762) (lf 68723839311917) (lf 1612345848116297766) (lf 3359083)) (node (lf 123705863938201) (lf 50033081278475) (lf 1135039063399170220) (lf 113260167282716)) (node (lf 1433647) (lf 14564368595) (lf 13872528070709319761976) (lf 133053792796736)) (node (lf 828762948696850582) (lf 120410684874907) (lf 3522863) (lf 828762948696850582)))) (node (node (node (lf 9799024774) (lf 106115288719541) (lf 139103322218715) (lf 3440961)) (node (lf 119307280507029) (lf 7084401006900703232156) (lf 136904835915945) (lf 3309941)) (node (lf 127005875364007) (lf 14832738445) (lf 1990771) (lf 1966192)) (node (lf 1466419) (lf 119311441649815) (lf 139104597410012) (lf 123159932829786))) (node (node (lf 13624254603) (lf 7084382990303170461848) (lf 9298167940976811278492) (lf 3359063)) (node (lf 102814874558611) (lf 106115221553312) (lf 1630362445917274154) (lf 3539325)) (node (lf 1400875) (lf 925773) (lf 2007157) (lf 105565330604086)) (node (lf 1089971177462849682) (lf 136903762043093) (lf 8657838145) (lf 136354877866086))) (node (node (lf 10134659219) (lf 103366643826842) (lf 1859683) (lf 3514795)) (node (lf 103914654638235) (lf 118211393151111) (lf 139104396091627) (lf 119856968712216)) (node (lf 4094009387) (lf 133605092909203) (lf 139104933028021) (lf 128655343566906)) (node (lf 16443220149) (lf 9150562459341049888920) (lf 3522845) (lf 16443220149))) (node (node (lf 47830433718291) (lf 95509714816837451367415836) (lf 128108608643271) (lf 3539307)) (node (lf 123156108116120) (lf 120410282221707) (lf 1974447) (lf 126454307012636)) (node (lf 166029410254886) (lf 14832836821) (lf 136904835801273) (lf 119860592590926)) (node (lf 100617260679318) (lf 120960977551514) (lf 3359031) (lf 100617260679318)))) (node (node (node (lf 11208351879) (lf 106115288719513) (lf 121510733389981) (lf 3547567)) (node (lf 119307817394325) (lf 175926223011896) (lf 136904835670185) (lf 3408249)) (node (lf 1035927981531652230) (lf 5302214727) (lf 1666395641519816754) (lf 105564793733166)) (node (lf 11289668611578937106450) (lf 972895731106496662) (lf 1139544861982818492) (lf 133055537627226))) (node (node (lf 11476885643) (lf 33539064487979) (lf 6510338127) (lf 3490135)) (node (lf 120409073885339) (lf 1745101) (lf 130307900334251) (lf 3441023)) (node (lf 58827026554891) (lf 63228026200147) (lf 68727329415221) (lf 126456051843126)) (node (lf 4094074931) (lf 123709622509721) (lf 3293443) (lf 136355146301546))) (node (node (lf 10403111059) (lf 1548349) (lf 133606435250403) (lf 3342691)) (node (lf 121506840682645) (lf 1035945575462789254) (lf 139104396091597) (lf 131951596797976)) (node (lf 15906218155) (lf 1089990970819895442) (lf 1135041812513849524) (lf 138550948364346)) (node (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3309861) (lf 1396146674501828646))) (node (node (lf 118207768879251) (lf 139101174472891) (lf 127008828350631) (lf 3408241)) (node (lf 1482921) (lf 129207314768011) (lf 1892559) (lf 136349911810076)) (node (lf 11745452199) (lf 14832803989) (lf 1121530463204868280) (lf 131955220676686)) (node (lf 35737953558569) (lf 53332555817045) (lf 3506487) (lf 35737953558569)))) (node (node (node (lf 13356032135) (lf 136901614297241) (lf 139103322218701) (lf 3342661)) (node (lf 972878684850667668) (lf 175930450911288) (lf 1117024664621220008) (lf 3539321)) (node (lf 7046897705) (lf 13893197967) (lf 134706483716275) (lf 123156980039726)) (node (lf 102816485367955) (lf 53332287348821) (lf 8658067569) (lf 128657893703776))) (node (node (lf 94568470126730) (lf 1414163272302936090) (lf 1843297) (lf 3440987)) (node (lf 981870491076804746) (lf 56630151012359) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 129205167038635) (lf 63228026183699) (lf 13724936101522781667380) (lf 136351656640566)) (node (lf 7852236853) (lf 136904298930389) (lf 3482023) (lf 138554572243056))) (node (node (lf 14161240211) (lf 68723839311931) (lf 1892455) (lf 3457383)) (node (lf 8117414157133615939724) (lf 127557845983430) (lf 1135039063399416012) (lf 1277980)) (node (lf 12684992653) (lf 6241820755) (lf 66528305946681) (lf 123158187999296)) (node (lf 101717107957927) (lf 12765570287405265141786) (lf 3408175) (lf 101717107957927))) (node (node (lf 118209782145171) (lf 139100906021037) (lf 62129454243881) (lf 3539313)) (node (lf 56628003282983) (lf 1679437) (lf 1974385) (lf 1523770)) (node (lf 106114751783081) (lf 52232775721031) (lf 14020102025498824900700) (lf 119861129461846)) (node (lf 66524279136281) (lf 68725718605853) (lf 3440955) (lf 66524279136281))))) (node (node (node (node (lf 1138823) (lf 66524816023593) (lf 68725718491165) (lf 3350935)) (node (lf 963870386017198214) (lf 139101174472877) (lf 136905372803303) (lf 3506547)) (node (lf 100616656707719) (lf 14832738507) (lf 16175145137) (lf 1835104)) (node (lf 1080961229026328744) (lf 12617996332616565440534) (lf 139104664527037) (lf 133055269191766))) (node (node (lf 9597722763) (lf 136902151184553) (lf 9298167940976811344076) (lf 3539279)) (node (lf 32437539397643) (lf 106115490054320) (lf 58830516477995) (lf 3416479)) (node (lf 15637815465) (lf 794703) (lf 134156727763122) (lf 136351119769646)) (node (lf 133603213598867) (lf 53332287332377) (lf 8658034753) (lf 128658296356966))) (node (node (lf 5570224147) (lf 102816351084699) (lf 15101296800) (lf 3375457)) (node (lf 1279072875734867994) (lf 113812943986823) (lf 68727060930637) (lf 105563317338136)) (node (lf 1053944579064430763) (lf 133605361361107) (lf 139104664576213) (lf 119859250413626)) (node (lf 12685090997) (lf 136904298930329) (lf 3408153) (lf 12685090997))) (node (node (lf 954862087250813074) (lf 68723839311901) (lf 1612345848116068390) (lf 3391851)) (node (lf 123708011454621) (lf 120410416455883) (lf 1974507) (lf 117658213859356)) (node (lf 166029410254886) (lf 14832804051) (lf 136905641238745) (lf 136352327729216)) (node (lf 101167352135846) (lf 120960977617098) (lf 3162419) (lf 101167352135846)))) (node (node (node (lf 1105927) (lf 101717107974297) (lf 123709890977949) (lf 3473729)) (node (lf 101715631349911) (lf 9298010295745849426076) (lf 136905372803273) (lf 3342709)) (node (lf 127005875298439) (lf 15906480269) (lf 64329148424243) (lf 1982578)) (node (lf 63225610018867) (lf 118211661586583) (lf 139104597409980) (lf 126458467762266))) (node (node (lf 10403045515) (lf 9150418326558640242840) (lf 9298154428528259072156) (lf 3408215)) (node (lf 120407060603027) (lf 21743960140) (lf 1630361895557480490) (lf 3359103)) (node (lf 58827026571307) (lf 925793) (lf 68727597867123) (lf 113261912113206)) (node (lf 1089973376486105234) (lf 119311441764505) (lf 3162371) (lf 138553901154406))) (node (node (lf 10403094675) (lf 103366643761306) (lf 63229100089443) (lf 3539297)) (node (lf 121506840682651) (lf 127008023044231) (lf 139104127639757) (lf 123155503644696)) (node (lf 7315365933) (lf 133605361344659) (lf 139104664330421) (lf 131953878499386)) (node (lf 9002857885867424759956) (lf 9150593986187708924056) (lf 3178789) (lf 9002857885867424759956))) (node (node (lf 47830433718279) (lf 106115557187765) (lf 15638257831) (lf 3342701)) (node (lf 123158188531868) (lf 129206375243915) (lf 1925351) (lf 128653330300956)) (node (lf 97318524510375) (lf 16443449557) (lf 136905574121688) (lf 123159127523406)) (node (lf 1515577) (lf 990912328639266970) (lf 3408183) (lf 1515577)))) (node (node (node (lf 13355835527) (lf 136902151184567) (lf 139103053766813) (lf 3178821)) (node (lf 119309428072601) (lf 1441222253865304120) (lf 1117024664621465768) (lf 3424633)) (node (lf 1384489) (lf 52232104534087) (lf 1666395641519685682) (lf 113261375242286)) (node (lf 11289920813158069854226) (lf 118761685827734) (lf 1056863) (lf 136354072559706))) (node (node (lf 13624369291) (lf 33539064422427) (lf 6376087639) (lf 3539287)) (node (lf 120409073868947) (lf 14228750536) (lf 130307900137643) (lf 3473791)) (node (lf 10994520702001000833034) (lf 63228026216531) (lf 68727597867093) (lf 128655075131446)) (node (lf 3557187605) (lf 136903762043081) (lf 3350935) (lf 138554169589866))) (node (node (lf 12013723795) (lf 35738222026805) (lf 15705358563) (lf 3359079)) (node (lf 121508719763613) (lf 14564270279) (lf 139104396091565) (lf 133051108442136)) (node (lf 12685025453) (lf 1089990970954113170) (lf 1135043461982617780) (lf 113262583201856)) (node (lf 1396146674501828630) (lf 104575551798932480008470554) (lf 3326245) (lf 1396146674501828630))) (node (node (lf 100615582834823) (lf 103916399665309) (lf 1044962122311188646) (lf 3441009)) (node (lf 1482925) (lf 981897982156300426) (lf 1892527) (lf 138548935098396)) (node (lf 792729753094504590) (lf 16443416725) (lf 136904768684216) (lf 133054732320846)) (node (lf 35737953558553) (lf 53332555817037) (lf 3522871) (lf 35737953558553)))) (node (node (node (lf 204807) (lf 106115288703129) (lf 123709890863261) (lf 3211591)) (node (lf 972878685320454294) (lf 106115557171377) (lf 1925227) (lf 3187075)) (node (lf 11879653543) (lf 113813011087502) (lf 134706483585203) (lf 126455514972206)) (node (lf 133603213615283) (lf 66526963769431) (lf 8658067553) (lf 131956428636256))) (node (node (lf 112160656171146) (lf 1414162721943142426) (lf 12987084341976450695256) (lf 3473755)) (node (lf 981886983818403986) (lf 56630687883271) (lf 1941613) (lf 1245208)) (node (lf 129204227498123) (lf 12470512453668838203410) (lf 13724936103172250435636) (lf 138550679928886)) (node (lf 12416622771) (lf 123709622493337) (lf 3514795) (lf 136355683172466))) (node (node (lf 14161436819) (lf 68723570860061) (lf 57731273482311) (lf 3539303)) (node (lf 8117414155484147122316) (lf 1663051) (lf 1135039063399415980) (lf 100066027552796)) (node (lf 15906349229) (lf 7852433491) (lf 13872528070710125199448) (lf 126456722931776)) (node (lf 101717107957911) (lf 121510733439179) (lf 3440943) (lf 101717107957911))) (node (node (lf 118209782145159) (lf 139100906021021) (lf 66527500754985) (lf 3359091)) (node (lf 56628540153895) (lf 630859) (lf 70926084186217) (lf 1572928)) (node (lf 132504104607919) (lf 47834326425623) (lf 14020102025498824900668) (lf 123159664394326)) (node (lf 35737953542169) (lf 68725987057749) (lf 3473723) (lf 35737953542169))))) (node (node (node (node (lf 1204359) (lf 66524816023577) (lf 123709890978005) (lf 3375425)) (node (lf 963870385950048390) (lf 139101174472861) (lf 132506789404873) (lf 3539315)) (node (lf 127005875314855) (lf 15906480331) (lf 132507057856689) (lf 1884262)) (node (lf 1080969475564880044) (lf 119311441748167) (lf 139104664395965) (lf 136353804124246))) (node (node (lf 10403029131) (lf 136902151184537) (lf 8265136760400524181660) (lf 3162451)) (node (lf 50031738724379) (lf 106115490054304) (lf 1630362445917470794) (lf 3441021)) (node (lf 15637881001) (lf 925775) (lf 1099011914909499570) (lf 138550143057966)) (node (lf 837769598330101906) (lf 66526963769369) (lf 8657969249) (lf 131956831289446))) (node (node (lf 3422773267) (lf 846779546229620890) (lf 15101264032) (lf 3440993)) (node (lf 1279072875734867988) (lf 127008023060679) (lf 68727060930605) (lf 113259898847256)) (node (lf 1053937981860438154) (lf 133605361377491) (lf 139104664576181) (lf 123157785346106)) (node (lf 16443187381) (lf 136903761928345) (lf 3244315) (lf 16443187381))) (node (node (lf 954862087519248530) (lf 68723570810909) (lf 1612345298024710182) (lf 3441003)) (node (lf 123708011454617) (lf 113813212455051) (lf 1974503) (lf 119857237147676)) (node (lf 20267261994) (lf 16443416787) (lf 136905641238713) (lf 138551351017536)) (node (lf 101167352135830) (lf 990912328639266970) (lf 3309875) (lf 101167352135830)))) (node (node (node (lf 4765048839) (lf 136901614297269) (lf 139103053766869) (lf 3506497)) (node (lf 119307817394327) (lf 9298023808193998979228) (lf 136905372803241) (lf 3252619)) (node (lf 819750800968704134) (lf 1062970472097464460) (lf 63228563054643) (lf 2031736)) (node (lf 63225878470707) (lf 118761685926086) (lf 139104597278908) (lf 128657491050586))) (node (node (lf 11476787339) (lf 9150449853405299277976) (lf 9298167940976408625308) (lf 3424599)) (node (lf 102814874558603) (lf 1679561) (lf 15906726091) (lf 3383707)) (node (lf 58827831877675) (lf 1728595) (lf 66528306159701) (lf 119858981978166)) (node (lf 1482805) (lf 123709622509769) (lf 3187075) (lf 131957099724906))) (node (node (lf 12013707411) (lf 846779546229620890) (lf 194621209362531) (lf 3162467)) (node (lf 121506572230805) (lf 963883583378350214) (lf 139104127639725) (lf 126454038577176)) (node (lf 11879686315) (lf 981902380739747986) (lf 1135043461982863540) (lf 133053390143546)) (node (lf 1499191) (lf 1794139) (lf 3195173) (lf 1499191))) (node (node (lf 47832447000599) (lf 106115557187757) (lf 15504007367) (lf 3285391)) (node (lf 160532187676712) (lf 129207314800843) (lf 1925327) (lf 131951865233436)) (node (lf 11879702699) (lf 14564368533) (lf 136905574121656) (lf 126457662455886)) (node (lf 35737953558581) (lf 120410617757850) (lf 3424567) (lf 35737953558581)))) (node (node (node (lf 11208417415) (lf 101717107875993) (lf 139103322218709) (lf 3195205)) (node (lf 828750302635278484) (lf 1441222253865304120) (lf 1080992019110232232) (lf 3449251)) (node (lf 3825541159) (lf 1504253957890457670) (lf 1666395090623021106) (lf 117659421818926)) (node (lf 102816619602099) (lf 118211594469526) (lf 25636634718) (lf 138553095848026))) (node (node (lf 13624500363) (lf 1414163272303001642) (lf 6376087631) (lf 3359067)) (node (lf 120409073868939) (lf 1630279) (lf 15772442795) (lf 3506559)) (node (lf 102816082665643) (lf 50033618214931) (lf 68727597867061) (lf 131953610063926)) (node (lf 4094107701) (lf 119311441666201) (lf 3416479) (lf 133057014022256))) (node (node (lf 14161207443) (lf 35738222026797) (lf 16242229475) (lf 3408231)) (node (lf 121508719730837) (lf 15638012103) (lf 132507057627309) (lf 136349643374616)) (node (lf 11879686285) (lf 1744981) (lf 2039929) (lf 117660629778496)) (node (lf 1396146674501730326) (lf 12765570287955625000986) (lf 3162411) (lf 1396146674501730326))) (node (node (lf 118207768879239) (lf 139100906021045) (lf 1908841) (lf 3457393)) (node (lf 12081004712) (lf 1053955576194228362) (lf 1695919) (lf 1425454)) (node (lf 106114751783085) (lf 1761367) (lf 1121530463204868280) (lf 136353267253326)) (node (lf 66524816023607) (lf 68725987057755) (lf 3359035) (lf 66524816023607)))) (node (node (node (lf 1138699) (lf 136902151184565) (lf 139103322218653) (lf 3440975)) (node (lf 972878685320454292) (lf 106115557171361) (lf 59930565173323) (lf 3219847)) (node (lf 12416524455) (lf 6510207053) (lf 133605898215603) (lf 128654538260526)) (node (lf 102816619585683) (lf 53332287348761) (lf 8658067521) (lf 133055940280416))) (node (node (lf 113811198697611) (lf 103916399648939) (lf 123709890961569) (lf 3490139)) (node (lf 981886983818403978) (lf 1468220762757849094) (lf 68727060930667) (lf 95667712540696)) (node (lf 102816082649227) (lf 120410953392339) (lf 139104933028083) (lf 105565599039546)) (node (lf 12685058227) (lf 136903762026649) (lf 3547567) (lf 138554706460786))) (node (node (lf 15944596496403) (lf 35738221977629) (lf 56631493189671) (lf 3211625)) (node (lf 8117414157133615890572) (lf 58829174317131) (lf 1080994218401956012) (lf 102265050841116)) (node (lf 15906218125) (lf 7852466261) (lf 13872528070710125199416) (lf 128655746220096)) (node (lf 101717107859607) (lf 121510733439131) (lf 3457327) (lf 101717107859607))) (node (node (lf 819738705199775878) (lf 106115557138589) (lf 66528037642281) (lf 3391859)) (node (lf 56628540203047) (lf 7315497035) (lf 1657395039200706664) (lf 1687630)) (node (lf 132504104607917) (lf 12617996333166656897094) (lf 14020102025498824769596) (lf 126458199326806)) (node (lf 66524816023605) (lf 68725987057741) (lf 3506491) (lf 66524816023605))))) (node (node (node (node (lf 1204363) (lf 66524279021593) (lf 123709890977997) (lf 3408193)) (node (lf 10330573028832560988180) (lf 139100905906333) (lf 136904835915977) (lf 3277173)) (node (lf 100617059360903) (lf 15906611405) (lf 132506990739632) (lf 1917034)) (node (lf 1080969475564880040) (lf 119311441748119) (lf 139104127525053) (lf 138552827412566))) (node (node (lf 11476770955) (lf 136901614182553) (lf 9298167940976811344028) (lf 3293523)) (node (lf 10404224881745549475850) (lf 106115489988768) (lf 1630362445917470762) (lf 3473789)) (node (lf 1044936280432255142) (lf 7584096333) (lf 133605831098546) (lf 102266795671606)) (node (lf 1089973376620331187) (lf 123709622509781) (lf 8657969217) (lf 133056342933606))) (node (node (lf 5570453523) (lf 103366643826858) (lf 123709823844512) (lf 3490145)) (node (lf 88521223397517) (lf 118210990497927) (lf 13429788193594314162220) (lf 117657945423896)) (node (lf 1417261) (lf 120410953375891) (lf 139104933028053) (lf 126456320278586)) (node (lf 12685058197) (lf 8265118743802991411352) (lf 3391773) (lf 12685058197))) (node (node (lf 1237015) (lf 68723570745373) (lf 15638257891) (lf 3457387)) (node (lf 105563922071704) (lf 129207314784459) (lf 1974479) (lf 123155772080156)) (node (lf 20267261990) (lf 14295916693) (lf 136905641107641) (lf 117661569302606)) (node (lf 101167352037526) (lf 120960977617050) (lf 3326259) (lf 101167352037526)))) (node (node (node (lf 10134610055) (lf 106115288719529) (lf 139103053766861) (lf 3522881)) (node (lf 119309428007063) (lf 1581121) (lf 132506789159081) (lf 3375481)) (node (lf 1035923583082487942) (lf 1695823) (lf 1666395641519816786) (lf 2064508)) (node (lf 63225610002451) (lf 118761685926038) (lf 139104060407996) (lf 131956025983066))) (node (node (lf 13624270987) (lf 1531963) (lf 6510338139) (lf 3473751)) (node (lf 120407060603019) (lf 1745097) (lf 15906726059) (lf 3408255)) (node (lf 58827831894059) (lf 50033618231379) (lf 66528306159669) (lf 123157516910646)) (node (lf 3825639475) (lf 136904298930391) (lf 3227907) (lf 133056611369066))) (node (node (lf 14161191059) (lf 102816283967642) (lf 194621209395299) (lf 3309923)) (node (lf 121508719730843) (lf 1035941177416278150) (lf 130307900154029) (lf 128653061865496)) (node (lf 12684992683) (lf 1089988771796639890) (lf 1117027414004367540) (lf 136351925076026)) (node (lf 31339772796967) (lf 51133398212635) (lf 3260709) (lf 31339772796967))) (node (node (lf 100615582834835) (lf 106115557187741) (lf 15504007335) (lf 3375473)) (node (lf 1417385) (lf 120410416439435) (lf 1925295) (lf 133051376877596)) (node (lf 11879702695) (lf 16443482325) (lf 136905573990584) (lf 128656685744206)) (node (lf 31339772813337) (lf 1810525) (lf 3473719) (lf 31339772813337)))) (node (node (node (lf 13355901063) (lf 136901614297257) (lf 123709890928797) (lf 3293509)) (node (lf 7969822190145161576596) (lf 175930450911292) (lf 1117020816129196200) (lf 3473785)) (node (lf 466985) (lf 13893198023) (lf 134706483716307) (lf 119858445107246)) (node (lf 133602945179827) (lf 1777753) (lf 8658067577) (lf 126458870415456))) (node (node (lf 112711552835723) (lf 1414163272303001626) (lf 6376054863) (lf 3391835)) (node (lf 837755303000948874) (lf 56630687948871) (lf 15772246187) (lf 3539327)) (node (lf 102815948431499) (lf 63227757748243) (lf 13724918087124272185396) (lf 133053121708086)) (node (lf 7852204085) (lf 136903762043033) (lf 3449251) (lf 136355548954736))) (node (node (lf 12013756563) (lf 35738222026781) (lf 16242262243) (lf 3424615)) (node (lf 6936696433977169445004) (lf 15638143177) (lf 139104127393965) (lf 138548666662936)) (node (lf 15906250925) (lf 5973385299) (lf 66528306077785) (lf 119859653066816)) (node (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3359023) (lf 1396146124410372118))) (node (node (lf 118209782161559) (lf 103916399599773) (lf 66528037642343) (lf 3482023)) (node (lf 1368103) (lf 1053962173263995018) (lf 1080992568866095278) (lf 1490998)) (node (lf 132503030849709) (lf 52232775721043) (lf 2072701) (lf 138552290541646)) (node (lf 31339772715033) (lf 53332555816989) (lf 3391803) (lf 31339772715033)))) (node (node (node (lf 2885902347) (lf 136901614280857) (lf 139103053717661) (lf 3457359)) (node (lf 1269787) (lf 106115557105825) (lf 59930565173291) (lf 3375485)) (node (lf 15637749927) (lf 647245) (lf 134156727894226) (lf 131953073193006)) (node (lf 133603213631667) (lf 66526426882073) (lf 8658034801) (lf 136354475212896))) (node (node (lf 95667109314694) (lf 103916399648923) (lf 15101296856) (lf 3539291)) (node (lf 981886983751221386) (lf 118211393167559) (lf 68726792478797) (lf 100065759117336)) (node (lf 129205167055019) (lf 133605092925651) (lf 136905641320661) (lf 113262180548666)) (node (lf 12148170901) (lf 136904298930377) (lf 3383707) (lf 138555109113976))) (node (node (lf 46731190542357) (lf 68723839311925) (lf 1612345848116297798) (lf 3342697)) (node (lf 106113677893785) (lf 58829979639883) (lf 1135037413930401964) (lf 105563585773596)) (node (lf 8707709976289488486540) (lf 7852499029) (lf 13872528070710125068344) (lf 131954281152576)) (node (lf 100617327796375) (lf 121510733373595) (lf 3506479) (lf 100617327796375))) (node (node (lf 963853893275631750) (lf 139101174472885) (lf 1621361843598311464) (lf 3424627)) (node (lf 56628003266567) (lf 761933) (lf 16175177961) (lf 1753174)) (node (lf 132504104607913) (lf 12617996333166656897046) (lf 14020102025498287898684) (lf 128657222615126)) (node (lf 66524279119897) (lf 68725987057693) (lf 3522875) (lf 66524279119897))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x194a3e0c3450719 0x1a542ed46538d5a 0x1e7a3e2c6570f87 0x1b323e3c79708ee) (w 0x1ab430247c9874a 0x1e6c1d286d08f97 0xb401f47cd8f6e 0x183e2de860e8f9f)) (q (w 0x1f243cb47d18532 0x27c12447c98f52 0x1f5634a86928fa7 0x1a5433947d78c12) (w 0xed415947d98d26 0x1f6e35685d6876b 0x1f7e0b287dd8d1e 0x191634986950c89))) (q (q (w 0x1652349c4770ab5 0x1a3a3f0c5bf0d56 0x1ab435547e38d5a 0x1f9e2ca86430fcb) (w 0x1a4c22f86530d1d 0x1ab42fa47e988ee 0x1fae19587a48beb 0x19623f6c32b0e11)) (q (w 0x1fc623287ef8b72 0x1a3a3f9c11d03c9 0x1fd62ca87e58fca 0x1f2c2eb47f78d26) (w 0x1f8e3f185e88ff3 0x7923fdc2ed07c5 0x1ab433747fd83d6 0x200607e81628fff)))) (q (q (q (w 0x200e04f81290495 0xcac3cf480582ca 0x19ba404c7b7100f 0x67c123480b8fb6) (w 0x16fc2eb8164901b 0x204635a8594901f 0xe4a409c0fd02cd 0x61c0af481580ea)) (q (w 0x3d4016803d0046 0x20660978164902f 0x207637a881b8df2 0x178a40fc1a30011) (w 0x7d40e845e38d36 0x208e12c82929043 0x13f2412c1c50aa5 0x1f6427e482788fa))) (q (q (w 0x12f423b88298ac2 0x1f4a416c5971057 0x6ec0d247d384a2 0x53c0a8858a905f) (w 0x20ce2fa86049063 0x176c0b34835846a 0x20e610d80f4906f 0x1a7a41dc3c10889)) (q (w 0x1924323483d8b7e 0x187a41fc60d0c8f 0x5fc15448418cee 0x21162d486fa9087) (w 0x192431048478e06 0x17b22efc5df0c43 0x1a8c30348498b6e 0x213614b884b8d42))))) (q (q (q (q (w 0x22427c4330e01 0x18d2428c0ab015e 0xa1406e48538d5a 0x16ec2fe40dd883a) (w 0x215635185f68bfb 0x1e822fec5fd0c79 0x21443a148578b3a 0x2166056800890a3)) (q (w 0x2146428885b8152 0x37242ec8530d3d 0x54c14540dd81c6 0x186242fc2a50552) (w 0x21862e982ab0b66 0x110a358c6b10b29 0xf041dd82b30832 0x10541594863888a))) (q (q (w 0x88441c48658832 0x219e17183e89073 0xeac1da4869881e 0x21ae0c686f6876b) (w 0x1772436c4090885 0x182c0b3886f8b72 0x16fc2eb816690e3 0x2f400380ba8baf)) (q (w 0x1d4c27a87108177 0x1bf421b86fe817b 0x21ce35685e88e23 0x181243ac7d70abd) (w 0x21e60ea887790e6 0x17c243dc189046d 0x1a5431645bb8b76 0x18a6356862890fb)))) (q (q (q (w 0x19dc359487f8d1e 0x59c2eec5950bba 0x17862de85e09103 0x2216319888382ce) (w 0x1a82443c40f0565 0x47c07a48898d46 0x1d640fa879e9117 0x5d407a488d8e5e)) (q (w 0x224614182a6911f 0x16ce07685b30ba5 0x223a2e9c53d0add 0x534123488f82f2) (w 0x222a449c26d0546 0x222e2b785730a82 0x91a44ac2710491 0xa5a44bc2490062))) (q (q (w 0x4f40044899907e 0x22761a3838e9137 0xa5a44fc53d0a41 0x1a8c31b48a190e2) (w 0x1c3a451c62b0c6f 0x165c3b148a58b2e 0x168c38648a78b3a 0x219421f48a98df6)) (q (w 0x22b62b9848b1157 0x15aa457c5a30f09 0x169c3b148b18a7a 0x219422148b38b3e) (w 0x166c2cb879e916b 0x1c0c2d0870c916f 0x167c2d2879e9173 0x1d642d087629177)))))) (q (q (q (q (q (w 0x16a42d1879e917b 0x223c44848bd917a 0x1fbc317489181ea 0x1f0c2f648bf88c6) (w 0x23060ea81670f87 0x15cc0e4812301e9 0xa9a461c1530ade 0x231e14188c582fa)) (q (w 0xa9415483c31185 0x192461c21101ca 0x3560e3837101aa 0x16dc31683810dfd) (w 0x6f40f141c78bb6 0x232e447816f1193 0x223a024c04901a9 0x1bfa464c1091192))) (q (q (w 0xbbc1f1484f909e 0x1e9c199878a919b 0x96412b86f2919f 0xa5c3e586aa91a3) (w 0x1f2e13186ab8b2a 0x1c1a469c47708c5 0x235e38588d58896 0x19246cc44b0f31)) (q (w 0x192435a4065837e 0x1e6c2d087b68d6b 0x65412348bb9176 0x16e433a48db84d6) (w 0x1e841fc878891bb 0x1ab433048df8dce 0x8e2471c68f11c3 0x8aa472c25b025e)))) (q (q (q (w 0xa62473c0ef01e6 0x3f4474c59310e2 0x202e40584fc91d7 0x17e4476c6950cfd) (w 0x23be05880e88bf3 0x198627e87ff0cc1 0x1a12356c6ad0cf5 0x4840c047ff8b7a)) (q (w 0x15f442582948303 0x1cb407e878a91e3 0x19f435185ea91e7 0x19ee41e867a8bd7) (w 0x1a3c2b0483d8afa 0x6ec0e1824891eb 0x15e4444869091ef 0x53407a46918aba))) (q (q (w 0x5a43e181d091f3 0x1f0e3e1816891f7 0x23f60c6812f11f5 0x924127814f0289) (w 0x240634d85aa91ff 0x240e07680010b96 0x157a482c12b0262 0x14ac3864907874a)) (q (w 0x242e351867c9213 0x5a2486c6ad0d1d 0x1a8c32a490f825e 0x2424387467d8cfa) (w 0x244613182969213 0x244e0b287f9052d 0x248ac59304b2 0x19c22d5c5ad0b56))))) (q (q (q (q (w 0x14ac28945ad9112 0x7543f18560922f 0x246635185d88fc7 0x96414b491b8bee) (w 0x247e426857c923b 0x24860f981f50da9 0x1c8a419c8330471 0x8ea491c74f025e)) (q (w 0x16f42ff4925831a 0x17fe295857c8b7b 0x1192483c1f9120d 0x17d434f492781fa) (w 0x24ae2dc85ee9253 0x1e6a2f5c5eb0a25 0xcac3b8492d864a 0x23d623b88f4925f))) (q (q (w 0x182a498c4770ac1 0x10c437e49338b72 0x14a42c444318e06 0xa644998674926b) (w 0x14a4128858c8ceb 0x24de26485889267 0x158249cc1f50df5 0x103444347dd8fba)) (q (w 0x1daa49dc3e3110f 0x202c0b2492f925e 0x24fe1b5854e927b 0x163243bc87703a5) (w 0x12ec49a49418382 0xf7412549358a1e 0x251605983e69287 0x16224a3c6770ccd)))) (q (q (q (w 0x19624a4c58f0392 0x7242a7492b9256 0x8da4a5c58f0b12 0x4bc254494d831a) (w 0x25463518662929f 0xd3a4a9c5290b15 0x83c151495586ca 0x256622584aa92af)) (q (w 0x19fe33f86950cc9 0x198a4adc5bd0469 0x3f40e846639232 0x25761b7858e9233) (w 0x1896309869b0c49 0x5924afc5290abd 0x16322dac5b50bb2 0x164c498496184e2))) (q (q (w 0x258e25e857e9263 0x1d8a4b2c361087d 0xe9c159496783f2 0x25a61ca838f057e) (w 0x25ae1d682bf0725 0x195a4b6c34507d9 0x202c0b346578d2a 0x1fce3f9810e9017)) (q (w 0x25be1598407087d 0x1b7a4b8c4070565 0x641ca497384b6 0xda41594975802a) (w 0x25e620383e292ef 0x25ee00880190635 0x1ffe2f987ff0a29 0xe3a4bec0190725))))))) (q (q (q (q (q (q (w 0xf6c21f497f80a2 0x118424f84fc9303 0xeb4159498382c6 0xe524c3c3a7130b) (w 0xefc15949898592 0x2636486855e9317 0x7a22dac5b50bed 0x3bc11645f78312)) (q (w 0x264618183e6931f 0x14ac2af890d0a25 0x26561b182b29327 0x15ac2b981c50aa1) (w 0x26662028970932f 0x157a4cdc8830d31 0x3bc0c2499d873e 0x195c41b4185830e))) (q (q (w 0x96c41e8512830f 0x10fa41bc593031a 0x24d4252499f930e 0x26861c3843e926b) (w 0x268e23a85290ad5 0x19bc34f84fd0af2 0x11d42b949a58b26 0x176c32c8982934f)) (q (w 0x16fc2db85b90cde 0x7542f485ed0bde 0x3f42c981f908ee 0x16e60dd82288b6f) (w 0x15ac2b781250929 0x17b609185728bd3 0x24c232cc9470951 0x7a24c1c0fd1336)))) (q (q (q (w 0x70c153499b8fe6 0x1a7c2bf49a98552 0x240430945bf8b7e 0x6c309c2ab0002) (w 0x176043805f00ba 0x17e27984ef08a5 0x21e2c281c90aa5 0x8aa480c9290469)) (q (w 0x26ae15382a50242 0x7a24d6c3250f1d 0x67c12749af833e 0x26ce10782a49363) (w 0x3b24dac26d0495 0x54c152486190c2 0x16d411c49b78552 0xdac2c445b5825e))) (q (q (w 0x1e0421b87709373 0x1de405286e29377 0x1f0e3e181d6937b 0xa324dfc4910ad5) (w 0x1d924e0c5850392 0xb324e1c59b0b52 0x226421d42cd85a6 0x109c15884289133)) (q (w 0x10a6192871e884f 0x147a1dac3b51029 0xd0c1f3881586de 0x271e204858c938b) (w 0x272624883b30ad5 0x272e2b581250add 0x273603c807b0011 0x2da4c8c99107d9))))) (q (q (q (q (w 0x149a4e7c057047e 0xebc3db49d1833e 0x274e2d485a30f36 0x1f962ca87e50abd) (w 0x1f9c21d49d58a56 0x276631b86ae93af 0xfd44edc59507a2 0xe3a4eec42f0b36)) (q (w 0xcc17a49df875e 0xa524f0c3e707c6 0x153a4f1c59d04c6 0xa524f2c1c10a36) (w 0x137a43ac5a310ea 0x16fc31a44df860e 0x12f425245bf87a2 0x279e06f82a48c6b))) (q (q (w 0xcbe19a832f0c25 0xcd61e083bb0565 0x262a1ddc2050531 0x19dc31d498b8772) (w 0xb7c25583d10cce 0x7040e482468ccf 0x27ae0cf852093d3 0x18c24f6c1890a45)) (q (w 0x27b22ddc1d30b76 0x187418a49ed8a52 0x74a30ec62d0d2a 0xfdc4eb462d83d6) (w 0x27be0a089b08d2b 0x10ea30cc6190555 0xfbc4eb49f1874a 0x27d608d810e93e7)))) (q (q (q (w 0x1a8c4fbc6af0b29 0x1ad431849f98d42 0xffc4eb46b58b2a 0x27f6028899a93f7) (w 0x279a4ffc3f513ad 0x1a8c35749e784de 0x27e42bc46a18d42 0x218e07288628d5f)) (q (w 0x15fa318c6490c61 0x207a350c5950d42 0x16f435b4a018282 0x28162ca823b1407) (w 0x187e33b861f0629 0x18442f946778d66 0x16540e986b70be7 0x282603681f9140f))) (q (q (w 0xe3a350c25b0d41 0x8da505c38d002e 0x4941544a0d84b6 0x284607282a4941f) (w 0x10fa509c8650b19 0x19dc2ca4a15872e 0x285e0bf82a28cef 0x286650582cf0719)) (q (w 0x17a250dc3970719 0xebc21f4a1d875e 0x288600a810e943f 0x1c4a511c1e303ca) (w 0x1acc2ca4a25864a 0x7940788a208d67 0xcac38c4a2183c6 0xc1c21f47198e3e)))))) (q (q (q (q (q (w 0x117a514c2b3144f 0x83c0f14a2b88ee 0x15040cb8520945b 0x28c62d68578945f) (w 0x692519c1c90491 0x120c2b54a35847a 0x28e629e8588946f 0xe4251dc56703c9)) (q (w 0xb9c4bc4a3d856a 0x28fe08f849492f3 0x147a30bc6170555 0x7042a94a418892) (w 0x2862521c51f0a4e 0x123407a4a45875e 0x189631282aa948f 0x18f2524c3bd0add))) (q (q (w 0x2d41f6463d8c92 0x280e50185948c93 0x8da525c3a71431 0x10542c44a039406) (w 0x293e0be80f4949b 0xf52528c3970889 0x27641ea4a53813e 0xda422249d98b2a)) (q (w 0x4941514a558886 0x2966432858894af 0x15ba52dc1f30531 0x1340324a5d8426) (w 0x1961b78086809b 0x1a4a043c5a713a5 0x168448346938b3e 0x1fa62cf87e8920f)))) (q (q (q (w 0x10fa464c29b1191 0x16a444c49d3882e 0x27fe21789fe9133 0x23e5c59d0f95) (w 0x16bc00045b18b62 0x16be2e580ec8003 0x3b22e5c5cd01d9 0x174407645cd8b9e)) (q (w 0xaae30a82aa81db 0x171a2cac6b70b29 0x18442e445c78d46 0x173e34d864c8b93) (w 0x172a2e8c69b0ba9 0x1a7415545cb8d3a 0x634680008557 0x189a2e6c66d0b99))) (q (q (w 0x19042d845d58c82 0x184632086168b63 0x27922f3c6030bcd 0x1674411460386ca) (w 0x185e14d88ca8c2b 0x10fa313c59b13fd 0x29450646418606 0x19b60ed882e8c9b)) (q (w 0x13f2346c4530a3d 0x24a42bd469b91ba 0xd3402d85208d3b 0x106c22146a38a3e) (w 0x232e1f784428d6f 0x27da4f2c2570529 0xb7c4ed49ff8c6e 0x28362688a5893b7))))) (q (q (q (q (w 0x218252fc5c90185 0xc40a24a6188f6 0x1402a899a94c7 0x299e01880b894cb) (w 0x16447f4a698492 0x1f843024a6b800e 0x15f43e983d494db 0x1f844fb869f0c6e)) (q (w 0x29c60bf80f494df 0x21fe2af887f06fd 0x2052539c17d14e1 0xd94293481586c6) (w 0x187c31d4a758a42 0x29de4a386b28c3f 0x29e62c6815b09b9 0x9842d94a4d949a))) (q (q (w 0x29f615a831494f7 0x2942bf885d07ad 0x28da53fc25b07f2 0xa041534a818a7e) (w 0x29061968a409507 0x149a542c0550699 0x16b42bd4a878892 0x2a2653682988b5b)) (q (w 0x2a2e14c87d70ac1 0x624546c32d0a45 0x6241968a86951f 0x2a46138858e950f) (w 0x78a549c32d06fd 0x67c47f4a958236 0x2a661a48394952f 0x15f254dc2cb0729)))) (q (q (q (w 0x183c14a4a9d93f2 0x217642e83d4953f 0x21fa425c84b0af9 0xb7c2df487f80da) (w 0x88c07a45bf897a 0xa52551c21d1543 0x21742be4aa594da 0x143c24e857890bb)) (q (w 0xf52553c88907a2 0x142e2be864d0a16 0x247a554c3650b19 0x247e29583f904c6) (w 0xdfa555c0670725 0x7e443f4aad80da 0x12944a3862e90ff 0xb7c15b844b06fa))) (q (q (w 0x238c31a4aaf8666 0x238e295844b0d26 0x130e26284c310c1 0xaa415281530305) (w 0x5f413682a6898b 0x29e653c85889563 0x151c2c44ab38a8e 0x2ade196838e956b)) (q (w 0x142e1fc80a50a15 0x922532c05b14c9 0x18e255cc09f0312 0xad41ca463991da) (w 0x2af600983949577 0xaca55fc2df07a1 0x19aa560c41f0842 0xda44dc4ac38b66)))))))) (q (q (q (q (q (q (q (w 0x12f42bc49b99296 0xe3402a8350958b 0xbe43084ac78726 0x15840db85389593) (w 0x150c19f851e836f 0x6de0db855a8a73 0xcea565c5450a41 0x10e1be83810086)) (q (w 0x2a6a566c30505e9 0xad41c94acf80f6 0x2b4e2d9865e95a3 0x10ea56ac2c50719) (w 0x14ac562483f907e 0x2d417883e8958b 0x2d417883ea95af 0x2b66026809887d7))) (q (q (w 0x2b6e12782790289 0x288256ec2710495 0x2262510c553104a 0x2c41244adf84ae) (w 0x2b8e1ff843a95c3 0xaca572c2cb0725 0x6240e94ae7858e 0x2bae056824a95d3)) (q (w 0x1641a74aed8282 0xb9c4bc8aef87d2 0xf8a578c2b1080e 0x80c30a4af3869e) (w 0x2bde12c86aa95eb 0x29aa57cc2b706f9 0x2bee1a78a6b80b6 0x2bf6124814d14c5)))) (q (q (q (w 0x14cc26182030525 0x2bfe2bf857d0a6a 0xa9404d80490139 0x9b409c824a8093) (w 0x121416282d89603 0x2c0e1d68444890b 0x2c1615782c5158d 0x2c1e0c4832d0a25)) (q (w 0xfa2584c4d11295 0xd3c003805905ea 0x67c0f14b0b93c2 0x1f944998294961b) (w 0x2c461638392961f 0x1622589c2130545 0xb6c49a4b1589a2 0x24d61f383e9065a))) (q (q (w 0x7a40f381bb0355 0x2c660f58298962f 0xaca58dc2b70629 0x2b921d4c3b30752) (w 0xef41594ae580f6 0xdbc4cb43bd878a 0xabc2458996963b 0x2c862a8856e963f)) (q (w 0x15ca577caef07c5 0x7740864b23844a 0xe4c2398015023a 0x1524106856c821b) (w 0x133413c858e83bb 0x152413a858c964b 0x92c02b81a8964f 0x13ac22a4b29848e))))) (q (q (q (q (w 0x16bc2e881329657 0x1ac4476850e8267 0x7a2596c44b0ba3 0x8342b74b2f833a) (w 0x2cce0e485509663 0x122459ac2170ae5 0x2ce62a480f4966f 0x287a59dc3ef087d)) (q (w 0x3c42a84b3d8606 0xccc57c4b3f892a 0x148235ac6b515f3 0x15045984a3b9476) (w 0x2d061a585269663 0x192a5a1c15b0b19 0xc141f147d18fa2 0x103c51c4b45860e))) (q (q (w 0x1f463e8843a968f 0x2d261a28b450751 0x148a5a5c19f0491 0x2d1a5a6c5410336) (w 0xa525a3c3a91692 0x134c2c54b4984be 0xacc2688a38969f 0x2d4e22484b896a3)) (q (w 0x288a5aac26d0545 0xc03e4b57833e 0x142e12d850a96b3 0x2d6e3fd836115dd) (w 0x2bba5aec1230929 0x12f427e4b5f85c6 0x1234241810e96c3 0x2d96266858a96c7)))) (q (q (q (w 0xaca556c39d1559 0x2ad41594ab39566 0x132c4a54ab5910e 0xafc5634b678566) (w 0x180c2c84b69855e 0x1916322843a8b23 0x3d2155c2ab0c35 0x109230dc28304fe)) (q (w 0x3ec2304b6b855e 0x9c412340fb88f6 0x2dbe15a845e96db 0x2dc62b6847509f9) (w 0x14da5b9c2130549 0x25da29bc6110d12 0x19c5494b758606 0x204431e83d69527))) (q (q (w 0x6e41ae853696ef 0xd2403c838e8373 0x2de629f851e8a6f 0x6e62bf81b90af1) (w 0x93a5bdc1bd0349 0xc0c4ca4b7d8346 0x2dfe0c48514932b 0xd42344c6110d11)) (q (w 0x121c16c4b8186c2 0x2c261588b089707 0x13725c2c4d301e9 0xccc1bf4b878562) (w 0x2e2e29588749713 0x2e3615f83490719 0x23d25c7c81f0491 0x17f411c48f58fc2)))))) (q (q (q (q (q (w 0x2d7e2038b5e9723 0x2d9a5c9c2510d55 0x6240f14b6790ca 0x6442f38618972b) (w 0x2e5e3fa85608bcf 0x21925ccc5490add 0x2e6e2228443077e 0x162a5cec5450b19)) (q (w 0x16f411c4b9f8a8a 0x2e8e2f981d49743 0x15ca5d2c05b069d 0x55c2c54ba78446) (w 0xa941b78b329753 0xdac2a84bab8ade 0x60a5d7c56d175b 0x21825d8c0f101e6))) (q (q (w 0x14cc2614bb384ce 0x2941ea4bb58a6a 0x2ee628c84b8976f 0x10d44dd896d0f1d) (w 0x2eee16483929377 0x2b7a5dec32b0e5d 0x4f41254adf87ee 0x2f061d88392977f)) (q (w 0x1cd25e1c3250e55 0x81439c4bbd977a 0x2f1e12b8296978b 0x189a5e4c0310011) (w 0x29b430a4bcb874a 0x2f3612d857e8c2b 0x2d225e7c3a50e71 0x20cc48e4b4983fa)))) (q (q (q (w 0x105c159483384b2 0x2f4e21f8bd18836 0x92a5eac301098d 0xd8428f4bd78162) (w 0xd841a64bd986d6 0x2f761768b5a97b7 0xf8a4b8c36912e1 0xeea5efc3e900b2)) (q (w 0xd845424be18c1e 0xadc30e8af8950b 0x2f8e0cd82468c3b 0x9220dbc689036d) (w 0x9f415246898346 0x2f9e13e80f497cb 0x11dc5454be98502 0x54c0ab858e9517))) (q (q (w 0x66c2a0852097d7 0x2906520863497db 0x9b45f7c26b01e9 0x92c02b824697e3) (w 0x2fd62f0816497e7 0x1b2a5fbc0a511c9 0x2fe60f9888d076e 0x1c245fdc32b0e05)) (q (w 0x2ffe27387ec97fb 0x258a600c25b0db1 0x300e12d88e51252 0x15aa602c88707cd) (w 0x2cfc2f44b1d963a 0x178440e4b3f932e 0x19f633e850e980f 0x1c0c3f684e70861))))) (q (q (q (q (w 0x30260e081a88863 0x24ae0ea892b08c9 0x2436349890d0a1d 0x5a2605c5930d35) (w 0x4bc48a4c0d8bc2 0x303e60586a6922b 0xa62608c1df049d 0x14c004487990f2)) (q (w 0x147c0e081a49827 0x7cc43c4c158a4e 0x305e16982ce90f3 0xd1c60cc395071e) (w 0x1e6c192876a9837 0x307e1a28526983b 0xd1428f81c10a4d 0x30840d285269843))) (q (q (w 0x4bc3cc4c23868a 0x309e2768798984b 0xe4a5fccbf90e5d 0x30a6164898906c2) (w 0x8d2612cc250e89 0x30b60b28c2b9236 0x594331c6630951 0x4740d581e4985f)) (q (w 0x30c658b810f01e2 0x3fe07f80f91205 0x16342c583070849 0x30ce225850e9207) (w 0x13f261ac18d0a25 0x15bc23a85290b5a 0xaac15e45ad8ae6 0xaf607e88788557)))) (q (q (q (w 0x58a43cc90b0a25 0x5f45aa4c378ff2 0xb5c16a83929873 0x70c14e82289877) (w 0x2cca61ec56f1396 0x4c60b4c3f8b0a 0x12e260bc395071e 0x310617383e9060e)) (q (w 0x2c5a270c15b09c1 0x5a2621cc310022 0xe5c5684c2b9856 0x1eb448a87b895a3) (w 0x147a48ac74b0e3e 0x2b6c1244c458a7a 0xd3c1b183e895b7 0x14a43494c478c92))) (q (q (w 0x312e1f783e89893 0x1372626c39f0d25 0xa8c2c58c4f82ae 0x2e5607b8b9498a3) (w 0x17842de8163046a 0x315610286c698a7 0xabc2068aa91809 0x2aa626b858e881b)) (q (w 0x17da62bc4430861 0x112c3c645f781ee 0x316e0af80f498b3 0xb4262ec4bd0af5) (w 0x1f5c4984c5f85a6 0x164c102839f0532 0x318622585108faf 0x12e2631c53d13d5))))))) (q (q (q (q (q (q (w 0x162c18181bd146a 0x12e251ac4cb0b12 0x16242c583db047a 0x250e2c3894298cb) (w 0x250c2c6823f07d1 0x20bc63284ad095e 0xea416b86a30ada 0x147c02d8a350566)) (q (w 0x250e5ec853d0a42 0x3d426682790b15 0x15bc4e5882f0376 0x148428f805b1286) (w 0xc9439f49438a7a 0x24f62d3893c946b 0x31963b883230f35 0x319e21883af0e21))) (q (q (w 0x1dac3bb86270ed1 0x1664131891298d3 0x31ae3d086e70eb2 0x16742eec5dd02c5) (w 0x1e943dc89bb01fa 0x26ee3b887350ebe 0xfa4203841118d5 0x1b2c0438a5a98d7)) (q (w 0xebc1db872f0eb2 0x18141958c6b0d46 0xacc4dd81650fb6 0x13b437a8bd905ae) (w 0x90c11e82a3096e 0x15a44a18129027e 0x125407881a50246 0x148428f805b05ae)))) (q (q (q (w 0x1e3c313879a896f 0xc8438149bb8f72 0x26ee63489bb18d7 0x1d7a634c0fd1101) (w 0xebc4dd4c6d8642 0xe5c4a18c410d46 0x2f6416b82b309da 0xebc1cb89ba98df)) (q (w 0x31c65ec89430d46 0x296a639c3210df9 0x169c15e4a5b8b4e 0x1bec38286bb00da) (w 0xaf638486f70dfe 0x2c437a80eb0786 0x3c40d28c71068a 0x13bc290851f00b6))) (q (q (w 0x31cc6324c7189da 0xf742218c658e06 0xa8c63884ed0d46 0x16c07881a5047e) (w 0x12dc63785690a42 0x147c5ec84950246 0x13b44dd44b785ae 0x250c25b83af068a)) (q (w 0x319a25bc51f072e 0x101c1f449bb89da 0x88c15e4c6f85ce 0x90c25c84cf01ea) (w 0x1bd44c582e718de 0x20bc0dd83c309de 0x148402d84b70ada 0x12e215ec51f068a))))) (q (q (q (q (w 0x89c07a84cf0272 0x6ec15682e7078e 0x31c602d882f0566 0x31d63c083210ef5) (w 0x16ee03685bb1559 0x1df43cb87310d9a 0x1dac2dd86c498ef 0x16ee395876709da)) (q (w 0x1cba63cc9190de9 0x31f639a8c7b8642 0xdf431985f318f2 0x16ec63a8397056e) (w 0xf1427784ed18ee 0x6241a282bd18e2 0x26ec0f58bd9065a 0x148428f84b70ada))) (q (q (w 0x1ee42cd86b0857b 0x166435843c58642 0x1ac2638c79b0f42 0x31c41e287710b4a) (w 0x2a821e2cc791092 0x1caa550c1bb1602 0xc843d24c7198fa 0x31c41e2876d0f2e)) (q (w 0x1a8c1d784ed09de 0x15b40f589bb057a 0x14840c48943096e 0x31ac38442bd97b2) (w 0x138c27582bc878b 0x12de27e8708857b 0x1d624ddcc6b0df9 0x1ee2635c75f0656)))) (q (q (q (w 0x27743814c758b4e 0xbca63bc70f0e02 0x1fac3cb4c7d8066 0x1c3c2cc8a0698ff) (w 0x7ac21887090dee 0x32c2154c8180ce 0x3202641c43f088a 0x56c1258c830312)) (q (w 0x287c63b4c81905e 0x57c16d82770856 0xcb44a18c810972 0x30ec1a282af055a) (w 0x4e427184eb0bd2 0x15bc0dd80f5105e 0x148428f805b1396 0x92a63bc2bd0ad6))) (q (q (w 0x55c0a984b918fa 0xa41794c7d8272 0x31f463b815d0972 0x17a415684ed068a) (w 0x20bc09c84e309d6 0x272c2b781bb01ea 0xaf4290851f00b6 0x31ce639870882bb)) (q (w 0xcac3b88b1b0f49 0x183c14a8c6a9637 0xc843b346238c46 0x270c3118b1b0f02) (w 0x188c18a4b1b8862 0x1dac3bd8599056e 0x2c6c3cd87a10f2e 0x92c21f82510862)))))) (q (q (q (q (q (w 0xb6c1f083db1542 0x6ec07a813903d6 0x1b62311c05b105e 0x183c38786fb13c6) (w 0x270c38484fd0cf2 0xf142dd49e38e06 0x1c440f589e3044a 0x92c1ee80b1087e)) (q (w 0x188c25c84bb02b6 0x17a4157815d0d46 0x4e427184ed09d6 0x20bc0dd847501ea) (w 0xaf42b789cb0ad6 0x16c19681891286 0x92a0aec5210a3e 0x256c2ca42bd89c2))) (q (q (w 0x1386192874a878b 0x1bf22ddc3230e7d 0xd8c1a84623864a 0xdbc2a7495b87ba) (w 0x2a862c789e38b16 0x209258dc6230e11 0x1d4a635c52114ea 0x31f63ac8c778646)) (q (w 0x1d52322c6450abd 0x91a640c75b056e 0x278c5924c858386 0x257a4f1c279099a) (w 0x9e4594495f8faa 0x321e1b1834c964b 0x5444aec95d0a9d 0x13a426e4c899062)))) (q (q (q (w 0x16342c58145060e 0x2d0c2c44c8b9062 0x32362dd87449687 0x1dca647c3230eed) (w 0xc943db4c918646 0x32160dd8c849927 0x3256090811d02e5 0x1bca2a6c95d0a99)) (q (w 0x14824aec3f507ee 0x22c42154c9780be 0xc843c74c99943e 0x327661d84969937) (w 0x113264fca350e95 0x22d2328c5b30ca2 0x264417a48b5875a 0xad430f42f587da))) (q (q (w 0xc8c3c4461f87a2 0x323e64787a09943 0x24b2651c10703d1 0xd041594ca598e6) (w 0x329e2b285068683 0x1da2654c1a90491 0x23dc6544cab8646 0xe9419086c49953)) (q (w 0x32be1918774995b 0xffc3ca4cad995a 0x1f3665687cc9963 0x25764ae8cb10dc9) (w 0x162a656c52b0f21 0x138c0a24cb18a02 0x138c27284529967 0x32de29e858a996b))))) (q (q (q (q (w 0xa9265cc44b0e61 0xc943624cbb84d6 0x32fe18384dc997b 0x33062c6858b027e) (w 0xa92661c1c5190a 0x331e1358cc5990a 0x1e22546c5291519 0xc943b44cab9956)) (q (w 0xabc2154cc98f1e 0x257446f4ccb855a 0x3336191876e91bf 0xaa2667cccb0885) (w 0xe7c37f4cd18446 0x335625e870699a7 0x32fe2c58cbf0b19 0xe5c2204cd7838a))) (q (q (w 0x330c1524cd987de 0x282c03e4cc384d6 0x54407a4cdb871e 0x15bc16b8a3e99bb) (w 0x28fc2b94cdf8ada 0x337c2a8836b055e 0x338e23b84fc99c3 0xa8a5ebc27b17ad)) (q (w 0xe543884ce584e2 0x33a608d80f499cf 0x2da675c48b0a0d 0x139424b4ced8066) (w 0x9d42c544978a0e 0x16a45444cef8a92 0x15bc0f5821d0df6 0x10941b484390862)))) (q (q (q (w 0x33c60608439079a 0x15b46428a6311ed 0x21943814cf389d2 0x2b0438086d919e2) (w 0x1524679848b110e 0x33bc2648b27060e 0x33c62d489d699df 0x1f42679c4390862)) (q (w 0x7ac10e86fb0b52 0x10c42b5856d072e 0x1f461f785490872 0x160467ac1210a0d) (w 0x21941df89bf0ae6 0xc8c37e4cf7891a 0x1c0c67dc4e719f3 0x88c6724cfd99ee))) (q (q (w 0x340613d80e699ff 0x2782681c5a91549 0xcb41fb870109ce 0x18a43238aad0876) (w 0x16a414a86050c1a 0x1aec37b86d90dfe 0x94413d83a90df6 0x7ac1118227042e)) (q (w 0x24dc2b6858d09a2 0x10c41cb848d0b12 0x10c453646298872 0x163c12882970872) (w 0x2c2c557870094db 0x139427387050dfa 0x1bfc383870b072e 0x1324556c4d10752))))))))) (q (q (q (q (q (q (q (q (w 0x10c45368cfd0976 0x14f42a385a90872 0x3392536ccfd0c52 0x159c53686fb02fe) (w 0x2e6a314ccfd0c52 0x163c548827b01ce 0x1c0c4c583c309a2 0x1bfa314ccfd0c52)) (q (w 0xad415b832d071a 0x235c07e84650a1e 0x1bf438287ef1216 0x139435989f70dea) (w 0x29b638584e909ce 0x10fc21887030b52 0x88c10b86fb0dee 0x272c2b985290a7a))) (q (q (w 0x123467e862909c6 0x29b2314ccef01ea 0x14a429e8223108a 0x10c427189cb0ae6) (w 0x123459a86f70872 0x1c0c67b843e908b 0x15242b54845908a 0x181c2e380c294db)) (q (w 0x1b6412b80a5052a 0xfbc4438ac10e02 0x284c38185a90b1a 0x7ac0e1821d0df6) (w 0x162a2e3c48b0a92 0x171c2b74a138992 0x211407a854914da 0x262a2e3c6290df2)))) (q (q (q (w 0x8044304845941a 0x18142538295025a 0x1f844eb82ff12a2 0x235c37d85a913ee) (w 0x16345ec825104fe 0xef415986bb06aa 0xe5c2c484bb09a2 0x21143818431035a)) (q (w 0x24dc38384530916 0x4b624187050ac6 0x162c13f8adf0df5 0x1c0436c82b309a2) (w 0x4b44438ac106d2 0x3d442284310e06 0x1be4246848b0ac6 0x4b62e383970c52))) (q (q (w 0x15240d6c1c30ad9 0x262c3e8870286ab 0x15241aa858b09a2 0xd5467e80f486ab) (w 0x1bea1aac12d0b8e 0x15b40f582231a06 0x13444c584310e06 0x1f462c6858904a2)) (q (w 0x138c28384bb1559 0x1bda422c4e718ce 0x8d40c4818d03c6 0x9440b285d910aa) (w 0x2114280811b0b1e 0x1c1c27486f5025e 0x159c2a386f909c6 0x3d43e8853d0e16))))) (q (q (q (q (w 0xd5409685c70c52 0x15240d6858c8b8f 0x4b609683550b8e 0x1c020d6cbe10c95) (w 0x235c382435585be 0x18a616f83d68b8f 0x117a3e8c0b107cd 0x14167467d8cfa)) (q (w 0x2f6a422c351158e 0xb5c24c49378752 0x203a24cc569024a 0x4bc253480f825e) (w 0x29b61fa8700941b 0x1c22556c2f10011 0xe7c43f4be1864a 0x3036606869890ff))) (q (q (w 0x17ba633c0e50df5 0xaca677c1d10d36 0x84c5aa4cf7890e 0x1e842d087be99fb) (w 0x215c3ac48b7916e 0x84c0f148579386 0x139c27884949387 0x112c3f886b29a07)) (q (w 0x2dde0528b768fe3 0x34163a7839f0d81 0x1b2a683c2130ae5 0x1e7a684c39b073e) (w 0x1b5668486d5073a 0x342e3bd83a50d8d 0x6aa686c3a50d75 0x343e0e0851b00b6)))) (q (q (q (w 0x1b5636a8d0b0f09 0x1d9a657ccaf0f3d 0x78a688c6c5073a 0xb5450c4d138382) (w 0xa0c1514d15871a 0x14c0d54d1782ea 0x78a68cc1e703c6 0x1dc37f4d1b82de)) (q (w 0x347e03a809a9a3b 0x3d2690c3350889 0x8945084d23843a 0xe3416a85729a4b) (w 0x34a609f89e89a4f 0x25c2695c40b0885 0xe1c5424d2d875a 0x30fe1b78c3e950b))) (q (q (w 0x342a4adc05912b5 0x167448e4d099a12 0x17fe2cb85fe923b 0x2e224b1c59912c5) (w 0x1ec6514b898866 0x2be621a8af89947 0x2fe25a4c5971691 0x3cc4f14bf9851e)) (q (w 0x338e2cf8ce293c7 0x349a685c5a90529 0x10d435a4d278766 0x300e2cc8c028d6b) (w 0x1fda661c0f31985 0x165c4ea47f78b3e 0x199e21a866693ab 0x23c248fc597123d)))))) (q (q (q (q (q (w 0x16642d648f18b3a 0xeee2d183ba8b5b 0x20604080050105 0x2b12041c3b316d1) (w 0x10bc56f4ac58b3e 0x20ce2ce883295bf 0x18724edc43513b5 0x167457b461d886e)) (q (w 0x2abe21b8aae95ef 0x3262545c5a71515 0x95c3554c99875e 0x9c413585529a5f) (w 0x34ce4738b549a63 0x34d601983df05ed 0x34de53a85530a41 0x2da55ec00f1579))) (q (q (w 0x23c269cc003000a 0x34f63a88d3b84c6 0x118269fc3ef07cd 0x239c1514d418896) (w 0x82413f82a29a87 0x351e10482a29a8b 0x83c6a4c20901e9 0x35364c58a5c9a97)) (q (w 0x118a53fc2df14fd 0x140874d4f856e 0xadc3d54d518356 0xb3c1c94d538eee) (w 0x355e00781e69aab 0x337a6accaf90dfd 0x35760f38d5b8212 0x1dd26afc3250ed9)))) (q (q (q (w 0x11dc3df4d61864a 0x20543514d638f56 0x11fe569847e9acb 0x1482569c54f0b15) (w 0x46c68c4d6788de 0x35ae281856c9ad3 0x13f26b6c1c90ad9 0x7040f24a319462)) (q (w 0x96c2ff4d6f8ada 0x1e9c23b87ba9ae3 0xa26144858c9ae7 0x1dea6bac209111d) (w 0x35de3ce87891712 0x35e62be8bb50afd 0x35ee3c1852b0f0d 0xe3a6bec2df0955))) (q (q (w 0x32c0744d7f86ca 0x360e015824a9b03 0x9226c2c17d19f9 0x298c1244d8780a2) (w 0x9ac07988db14c7 0x14408781e09b13 0x33e43814d8b800a 0x363e2048a909b1b)) (q (w 0x13245484d918992 0x255e0bf89569b27 0x1aea6cac07703c9 0x67c6354d1d9a3a) (w 0x3666269858e9b2f 0x366e69b810508a5 0x3676269854d169d 0x15f26cfc41b130d))))) (q (q (q (q (w 0x46c5864da19196 0x7641234da396ae 0xc943bb41d982e6 0x369e0ca80f49b4b) (w 0x15426d4c17516a9 0x19ec28a4dab86ca 0x1ed26d6c9630896 0xa8a6d7c7b90a56)) (q (w 0x36c613588db02d6 0x1802099c1490265 0x262c21f41498b9a 0x1ce26d9c2e30c03) (w 0xa8a6dac7370a56 0x36e61118db782f2 0x2fcc12580330171 0x36f61b78b3e9b77))) (q (q (w 0x146c66d4dbf943e 0x370e23b855c9b83 0x147a6e2c0590a4d 0xd145054dc7868a) (w 0x372e05883e89b93 0x26a6e6c2f10c91 0x9dc6d3409b81d6 0x12e26e7c24f0496)) (q (w 0x374616d8b2b9656 0x67c586801503c9 0x40c6d381e49ba7 0xac0044dd5802a) (w 0x1c0a6ebc00f00a2 0x7142904dd98646 0x335e0798cd69bb7 0x3776301895b0b19)))) (q (q (q (w 0xe3c1ca82d312ed 0x4e440689e292ef 0x94412349e384da 0x378613c80f49bbf) (w 0x153a6f1c3dd0699 0x2e1e65f8aa1170e 0x14421efc3df1b75 0x446ab45c78b8e)) (q (w 0xb0e161831a9aaf 0x37961d783c300fd 0x379e0cf81950aa1 0x14426f4c051049d) (w 0x55c5504deb9216 0x1440044ded970e 0x37c603c81e49bdf 0x369a69fc32d1a7d))) (q (q (w 0x37ce0f281e7020a 0x17fa6fac23d0545 0x27e42ff4df78cf6 0x2a342be4df98b2e) (w 0x18f434f8a8d87aa 0x11826fdc8110fc2 0x341a6fec8d708ee 0x38062468dff975e)) (q (w 0x275a701c2b70df9 0x14d40764e058736 0xd744e586110e1a 0x15fc2be84c10a52) (w 0x275c34f831d072e 0x138c37e87070fc2 0x3d4089825109ce 0x166c218826d04d6))))))) (q (q (q (q (q (q (w 0x9c4387870307fe 0x1c1a1aec26f0db2 0xd745fe4e0789da 0x3826275870686bb) (w 0x382e2b68bad0ae5 0x12607280490881 0x14ac23b8c0f0af5 0xaa2607c4bd0b32)) (q (w 0x1f8a706c22101ca 0x1f8e0fc839f00da 0x74a707c2230ad9 0x383c6914e11831a) (w 0x85c07a4d238ada 0x9d41244e0f841a 0x28ce51989ea9c27 0x3856018803512d9))) (q (q (w 0xa4a114c2290add 0x4d45f9487190e2 0x386610780f49c2f 0x386e3b680fd0e55) (w 0x14162c585050ad9 0x206270ec5e11031 0x198c40c4e1f90de 0x14141514663825e)) (q (w 0x283433f85108a0b 0x141233fc18d0896 0xa8c0be8a171672 0x285e0978c2a8a0b) (w 0x141259cc28301e9 0x160c2834c2b8c36 0x5fc282848d0ada 0x14f42b645059856)))) (q (q (q (w 0x3886225878a9857 0x388e3b582df0f11 0x1414111821d1709 0x23f607e88fc970b) (w 0x162a712caa30a09 0x329c2c54e2784e2 0x3894141817d0a0a 0x4bc3994505970a)) (q (w 0x29436c4b858e4e 0x389621a86fc994f 0x1652714c27f0549 0x3f42ee4e2b9c3a) (w 0x1ce407e87a89c5b 0x26444bb83e69c5f 0xb5c3e04e31868a 0xbbc68a4e3385aa))) (q (q (w 0x148c23480530012 0xdbc40a8dc90f82 0x25b471982b316ea 0xd141f389911c62) (w 0x38d62cc86b296eb 0x338a71bc0fd11f5 0x66c56546758cea 0x38ee09c880c9c73)) (q (w 0x2271ecdd503cd 0x30d271fc07100ea 0x8c62d4c358666 0x3f43d14e41805a) (w 0x390e0b388190e66 0x39162d385a30f6d 0x2a22723c4bd1419 0x4dc4064e4983ea))))) (q (q (q (q (w 0x89c07a4e4b84da 0x67c2914e4d843e 0x3946029838e9c9f 0x394e02f84b50289) (w 0xf5a4c7c0f3131d 0xcac3bd4b919722 0x1fd63fa855c9cab 0x342a72bc3fb0c21)) (q (w 0x97c53d4d0b840a 0x39661fe8a6094f7 0x186272dca650699 0x395a72ec3fd07f6) (w 0x14d432843fd87fa 0x39543c046518a56 0x395e08080f49cab 0x3d272fc0a90011))) (q (q (w 0x15b2730c27904ea 0xf0c2b74e638906 0x2e865d085949ccb 0x399e38882ed109d) (w 0x39a62938a750699 0x39ae2bf84a107ad 0x2176196852910b9 0x2a3644486371519)) (q (w 0x10c420580e318ad 0x2d7e1588b5e9cdb 0x1d9a737c8cb12c5 0x8742b74e71864a) (w 0x13d46394e738a82 0x1fd623b87f49ceb 0x34ba73bc5a31c91 0xcd421f4d2f8b52)))) (q (q (q (w 0x39ee36a87e49cf3 0x21d273ec4d11315 0xfdc5db4e7f942a 0x14ee1ad853a9d03) (w 0x213a4a0c1bd1281 0x39ea741c4310812 0x14f42c64e7b8862 0x3a1e0c68a029d0b)) (q (w 0x2842744c5810ad5 0x1204230421b8436 0x3a2e10e82a48903 0x4bc1e24e8d81ea) (w 0x18b6033862c878b 0x101c747c98b0889 0x106c7474e918886 0x14ec28a4e938886))) (q (q (w 0x11444a1453b8a22 0x348e2448d2288a3 0x16c0d24e958c36 0x3a662a1858c9d2f) (w 0x293a74dc12f1001 0xa9410d82a70442 0x115c239421b81ca 0x203c3024e9d89d6)) (q (w 0x4bc11a480f852e 0x337c0e08ce09d3f 0x7140e1858a9d43 0x3a9622585149d47) (w 0x8c61188bd5094d 0x2d725eac06f0011 0x2d762e98c2b05ae 0x152424a82d70add)))))) (q (q (q (q (q (w 0x65c56541dd83ba 0x131e56184c69d4f 0x112c4fb89510955 0x6f40e181e29587) (w 0x81407086c69d53 0x3aae205843e8d8f 0x203a4d1c9a30af5 0x258a407c2590b3a)) (q (w 0x6845a04b3b9676 0x253e16f894e9683 0x271c756c93f087d 0x3ac65af86009d5f) (w 0x1aaa759c41d0b1d 0x5ec5114eb58b4e 0x1bca75bc2130906 0x2baa377c6ef0a56))) (q (q (w 0x2b46e74aeb827a 0x93c0a7828c9b9f 0x7c414c4eb98492 0x5260a482689d77) (w 0x9a6125802701b5 0x572493c2b7124d 0x26d275ec51b0a3a 0x379a75fcb55029a)) (q (w 0x30fc2b74ec186de 0x3b162cc879a9d87 0x15b41b482d7078d 0xc843d64ec78ade) (w 0x24845e286be9d93 0x24844b386c2978b 0x3b2e03686ba92cf 0x3b362a4821f0add)))) (q (q (q (w 0x3d2767c53d0d45 0x1bd2768c53d1396 0x3b4e0f380f71102 0x163a44bc8970011) (w 0x3b5656082b309a2 0x6a4003814517e5 0x3b6615b87f09daf 0x3662531ca63048d)) (q (w 0xc843db4edb84f2 0xd42598acc9dbb 0x220607b88808967 0x1c2c3828ed90e0d) (w 0x29b6536870e959b 0x3b6637682630f71 0x16ca76fc02b0171 0x7ac2b9425d84ba))) (q (q (w 0x3f40c384629dc3 0xe6430c4187856e 0x3b8e0c48a028733 0x1b826ccc2871b31) (w 0x79a772c769014a 0x59c14c80f703d6 0x1bdc0fa8aa49dcf 0x120c2b94aa58e1a)) (q (w 0x3bae6e980089dd3 0x2e2776cda71445 0x384a777c003000a 0x22778c0f51b4e) (w 0x3972779c0b50166 0x70407a4ef594f6 0xc00280be9def 0x3bee2a3856e9df3))))) (q (q (q (q (w 0x3bf6159848b0ae5 0x59a491c9230f61 0x9e471d4eff9c5e 0x82c0cb8d949e03) (w 0xf145ca81688417 0x2e562ca85e1025e 0x29a781cde70add 0x1baa000c0010b8a)) (q (w 0xc843a540a785be 0x2f560398bd48b8b 0x3b9e30785e11dcd 0x3c160e880fd0e09) (w 0x353a783c5410add 0x12f43b84d4f81fa 0x7d43ba4f098ede 0x34bc36c4f0b8e56))) (q (q (w 0x207640e87069e1b 0x3c3e3d983f50f19 0x147c290805b105d 0x3c4e02c82489e23) (w 0x8ea197c32f06fd 0x1be22fcc5150bf2 0x350278ac5e11c86 0x29c45c34d4181fa)) (q (w 0xa0c6ce4f1784e2 0x3c6e63486f49e33 0x3c76381859b0e1d 0x16542f0881b0e0d) (w 0x2ca2790c6f51e3f 0x14144964f238252 0x231407a492d8ed6 0x9fc65f4f258c36)))) (q (q (q (w 0x145c1c84f2781e6 0x3cae0e485209e53 0x3cb62d2859b0f71 0x3cbe3a5812f0f59) (w 0x1be2798c83913cd 0x2b646ca4b95972a 0xc943dc4ad980ee 0x5f45f74f338eee)) (q (w 0xfdc7024bef82fe 0x3cc2a28cbe9c0b 0x3cde53982a69e6b 0xa8a79cc3f70db1) (w 0xe943ba4f3b82fa 0xe943a74f3d8d8a 0x2e661068b989e7f 0x3d0621c88df13ad))) (q (q (w 0x1bc279fcf3f0d81 0xffc3764f4387fe 0x3d0c3df4f458f72 0x48c5868dfe9e87) (w 0x3d1e10780f10236 0x1f3621c87cd0875 0x3462421c20f1085 0x3c242bf4f499d52)) (q (w 0x35ec2be4f4b8eee 0x340a7a6c7870f0a 0x3d3e61585d305ae 0x224c2378a2f01e9) (w 0x84c0cf8b0d16ae 0x274425a8a96945f 0x1c532805116fa 0x374c0f2810500fe)))))))) (q (q (q (q (q (q (q (w 0x6da5bec19f161a 0x1fdc17f87d506be 0x6de4eb86b108ee 0x365a1afc0f31e31) (w 0x3c662728b57196a 0x26ba7a8c26d1c75 0x60c6a34f53801e 0x9242068ba49eab)) (q (w 0x103605884130fa2 0x79c1ca80191831 0x3d5e5ec8a42974b 0x29742b683b30929) (w 0x7247aa4f598426 0x11bc69b852101e6 0xe527aac4e503c6 0x366c516447188e2))) (q (q (w 0x11bc2294d9b81e2 0x26bc1098d971eb7 0x3d627aec19f03ca 0xf927acc4eb09c6) (w 0x35bc6ff43e585b6 0x27543da4d6f8426 0x4bc3d94f5f8f72 0x646184f618ea2)) (q (w 0x3bb27b1ca65162e 0x36227b2c2131b0a 0x3d7c3db4d89832a 0xabc16b8b209ebf) (w 0x288c0ca8dff092a 0x3c47004b218426 0xa0c79d4e01841e 0x3d9e0be85069e77)))) (q (q (q (w 0xf747774f6989a6 0x14e41e54f6b8196 0xe3c1ca82d308da 0x2ea65d48cbe9edb) (w 0x14f42e98a850a3d 0x2d961418b649edf 0xe3c1ca82d30795 0x3dc629e8cde85a7)) (q (w 0x78c511811b0545 0x135c1b289e09ee7 0x3dd62c6858f0a9e 0x288c7ac81c10355) (w 0x13342a68b649eb3 0x35fc2a7454d8506 0x83c7754d7f927e 0x3a9c4e880f514ca))) (q (q (w 0xc427b8f51096a 0x9c4406819f0492 0xa9c7b580089dd7 0x25dc2c64f519522) (w 0x46c6d34d7f9afe 0x3dae67281e503ce 0x3d267dccfb0fd9 0x3d927bbca23032e)) (q (w 0x1647a84f799c02 0x2744124814d02a2 0x9c40cf8e4b101a 0x3d460ab81829c97) (w 0x3dee5d881c91625 0xe3c04b83670099 0x3462026c0771b2a 0x64087409799c2))))) (q (q (q (q (w 0x288c6a88d1886cf 0x1eb46d78c609aa3 0x14ac62e4f7d8f6a 0x1e943d587a70f46) (w 0x3dfe1cb89f298bb 0x206a49ac44b1269 0x1aba40dc5950bc2 0x366c7aa4f81897a)) (q (w 0x3d127aac4eb033e 0x39527a2c9d70656 0x395621c8f450736 0x3bb27c1c1410011) (w 0x2347b54eed9872 0x84413882a51a0e 0x6e00d89049f0b 0x1e3a7c3c2ef0011))) (q (q (w 0x35a42624f8992c6 0x3dec2b64f8b8552 0x253c3704f8d9bfe 0x2af27c7c6e50dd6) (w 0xa044624abd868a 0x34d61818d34918b 0x3a0266bc1c319ad 0x14141af442f885e)) (q (w 0x1536079854c86bf 0x1226c3c0531b0d 0x65451940498442 0x3a062d382989467) (w 0x380275bc48d1d6d 0x10545264e018a0a 0x36760798d9c949b 0x19d26c5c0571b15)))) (q (q (q (w 0x84c6ff46758b4e 0x103613d840c9bff 0x19da1efc3df0495 0x10dc5664677886a) (w 0xcbe219832e886f 0x18a2219c5a715fd 0x150c5264435886a 0x29361048db08c53)) (q (w 0x1e92566c31b09ed 0x1e3a57fc7b71efa 0x2ec46a34db199c6 0x3e1c1f44f7d84fe) (w 0x3e4e0a681449f23 0x1baa714c2091c51 0x3e561e28a03014a 0x130a7cbc4bd0f31))) (q (q (w 0x13f429a8533040e 0x1872103c55b0ac2 0x18763b587891c46 0x2a9e31b890b154d) (w 0x33927ccc1eb18a5 0x33ec3814f9b841e 0x100c2008bb29f3b 0x12f456281ff0af6)) (q (w 0x1c1c35d870f0db2 0x1f942ad81190e12 0x1f84347869f1212 0x1fdc275870483ff) (w 0x1c2c0ff89090e12 0xe7c35d41ff8e1a 0x1c340ff86ff0803 0x1bf407b843683ff)))))) (q (q (q (q (q (w 0x14440c484e703c6 0x1ac4476870511ae 0x138c3f281eb09ca 0x100438581ff1212) (w 0x39438684378dfe 0x1c125d9cf9d01c6 0x338c37e8f9f89e2 0x3e8638484bd064a)) (q (w 0x139c701ce030e09 0x380a7d0cfa109ca 0x3e8438384eb09da 0x148c20288249f43) (w 0x1c040c483e703ca 0x2fdc12d8235013e 0x3d7437c812f11ca 0x81a7aec70f0e0e))) (q (q (w 0x138c382870908ee 0x19c1968f5d09d6 0x1a3c7d0838106fa 0x1f8431885bd0cde) (w 0xe7c38788110b2a 0x1bfc36c870d0d76 0x3e8614e81e49ebb 0x2eca7d1c39f0dad)) (q (w 0x3e7407280e31eba 0x14a44e387009ebb 0x62428a85110666 0x9c4253812916da) (w 0x3e9e2788b1a9f4b 0x3e9446b870509ca 0x9c46c48aa10976 0x3c7c383870b02c2)))) (q (q (q (w 0x1ac447686b3128e 0x1bfc67d87031eba 0x3ea627686fc9e3f 0x3eb63848fab864a) (w 0x3c7e78f8faf89c6 0x224c0f587df1339 0xc464581450a52 0x67c40682490252)) (q (w 0x1c1c40d816104e2 0x39435d870d0dfe 0x3d7478f8cfb0e06 0x3c5c7cd47df9f5e) (w 0x2a8456e8cdd02a2 0x1024757481b84e2 0x3c5e6c482711d5f 0x138c78fc4ed1839))) (q (q (w 0x392c7ad81e89ebb 0x2a4420480b900a2 0x924018814502a2 0x3d6e138819f101a) (w 0xf9c1f181a119d9 0x32f43684f9b8a4e 0x1bf425e8e069f63 0x3ece387832509fa)) (q (w 0x11d435988dd0e12 0x84c0b08f791f1a 0x4bc6294f798fbe 0x25a7dbc7071f6b) (w 0x138c04bcd4d1ef6 0x142c3808fb715e2 0x18f42de869f04b6 0x1c3c38586f90db2))))) (q (q (q (q (w 0x3de440885950fc2 0x1f7c071821302c2 0x11d45b04af19f3a 0x84c0b08f8d0e12) (w 0x237438384e50e1e 0x2bc43ef84eb0d66 0x1c0425d8d8e95e3 0x251c47683331f4a)) (q (w 0x14a435986b10ba2 0x1c2c38388d71752 0x1c246728fab04e2 0x2d844408d1896c3) (w 0x5847be86ff0e0a 0x2d7c6278a9096c3 0x14145b04f798812 0x1f7c1098f9d15e2))) (q (q (w 0x2d842828fa696c3 0x28ba578caf10fbe 0x314a517c21316fa 0x1c1c37c812f04b6) (w 0x84c2ca870f0db2 0x2bc451780e31f5e 0x5843ef8f9d1186 0x2df65ca870696c3)) (q (w 0x9445be84cb1315 0x14f421e85891d0a 0x2bc45178b610ba6 0x1f7c461821302c2) (w 0x82465d47df9f3a 0x210c55880f5145f 0x27c0c4824495e3 0x111452a83c896c3)))) (q (q (q (w 0x1ebc70f8e3494ab 0x2e563a687bd0f6a 0x314e2628bb11ad1 0xbca66cccd913a9) (w 0x37e2179cb2b09da 0x2943794f7b87f2 0x3e9646e8ce29f1b 0x37e27d5c39f0fc9)) (q (w 0xb5c52a4fb79196 0x37e252ac4450a0e 0x56c52a4cd999b2 0x26d45f9885894ab) (w 0x2e5c4ea8d6290b3 0x1f94484870a9ac7 0xa940f58445072e 0x1f7c67d87030e1a))) (q (q (w 0x3ee413781fe9f73 0x3ef610882a49f77 0x1e743d088df1bf1 0x3edc3874fbf8f3e) (w 0x9bc7df870b0e1a 0x1f7c7dd8fbd04a2 0x29444ea4fbd99f6 0x38640b08f8a9f7f)) (q (w 0x3ef40ff827d0502 0x314a0ffcfb90fbe 0x1f7c10882a902c2 0x1dca0ffcfbd03fe) (w 0x314e3da832509da 0x110a3e8c32d0fa1 0x3e2e02483c112e2 0x3d27dcc211098a))))))) (q (q (q (q (q (q (w 0xa94136826b1f16 0x1f7c7ce8fbb0422 0x24244ce4f8b83fe 0x7ac7df87870dae) (w 0x1c343f0868f054a 0x2ec4695828a9f77 0x7fc0b082a902a6 0x1f7c7c58f9d1f76)) (q (w 0x7ac66c870e9a57 0x1c347dd82511a56 0x336638587df1f3a 0x15ec25e8f1f0f31) (w 0x33ec3d0879b0a56 0xa9412887e10d3e 0x8440ff81611f72 0x1e7a695c7df19b2))) (q (q (w 0x33ec0b08d2b1f72 0x7fe66c81ff0fbe 0x7fc7c58c531729 0xa9c0be8d4883ff) (w 0x314e4218b95854a 0x1f7c4218be9086d 0x7fc629870d03fe 0x3edc38541ff8fbe)) (q (w 0x94467d87030e1e 0x1f7c0ff8211054a 0x3d1c07a41ff8e1a 0x37fa21bc15304d6) (w 0x1312629c0f10246 0x84c1548c5302c2 0x15b266cc1ff0fbe 0x84c0de81c91d6e)))) (q (q (q (w 0x37fc2418d509a57 0x10dc6298cd91a56 0x7fc1098b730552 0x3d20ffc7df02c2) (w 0x1e2a66cc2a91ad2 0x35a61c08b89056e 0x3366138828319b1 0x1f7c0ff8e29054a)) (q (w 0x33746d38b6c9d6f 0x3c7e5508ded099a 0x15343598e1f0f31 0x2ea270fc74501ea) (w 0x60c2a684150a9e 0x33ec70f844302c2 0x3adc10782a71e3e 0x186c0ff87df1c52))) (q (q (w 0x387e0ff8eb7041e 0x387c75bc8431e49 0x387e3ef81ff1c52 0x387c1098cd916e5) (w 0x7fe3ef81ff1c52 0x352a4d9c7df1365 0x218266cc80d029a 0x14d4299847d0652)) (q (w 0x34144ce82070653 0x1b043a787510e96 0x1f84347866f0e82 0x26741948b969c3f) (w 0x1ecc3bf86cf073e 0x1f843478e2b0f62 0xca470e87ac8653 0x357a194c5951c3e))))) (q (q (q (q (w 0x39c26afcb9708ee 0x358465e8d5f073e 0x14cc18f8860997b 0x2e5c3f2847b0a6a) (w 0x1b443d28771073e 0x32f43db87b90f02 0x51c19484eb09da 0x7ac1088cd91a92)) (q (w 0x26cc3ef82a7054a 0x2a4c0f4431f83fe 0x2e5418f4a938a4a 0x368a18fc7df1366) (w 0xf143a249b39eaa 0xf143d64b958f32 0x9445be4cd98e96 0x7fc18f829b1366))) (q (q (w 0xfbc6bc49b382c2 0x1f8434f8d610886 0x36943ef811309da 0x13b467d8f5d04a2) (w 0xe02089c31f1366 0x1ac443e8d5f94a2 0x1e043d28771056e 0x3d740f380670226)) (q (w 0xa6c3ef8cfb0236 0x26cc27584ed063e 0x1f7c0b0829b098a 0x9b46a54113863e) (w 0x51c0f583289367 0x8444d9820f1a92 0x1f7c18f81130552 0x35e62018bcc8653)))) (q (q (q (w 0x2e5a6d2c0a51805 0x32f23e3cd090f8e 0x44c154821103d6 0xca427584ed0fbe) (w 0x3b42018610997b 0xcec1708b769c3b 0x1ac2ea84030b56 0x3b42d7886100d2)) (q (w 0x14d4299838106fa 0x2e5c3f2887d08f6 0xe7c15b86b10dda 0x1e943b881470502) (w 0x1e043a580f50da2 0x13b465e87b70f72 0x8444d9832909d6 0x26a415481eb041e))) (q (q (w 0x7fc28487df0226 0x359c5114069863e 0x3d40cb81c91d52 0x210c18f82a902a6) (w 0x5840ff80690fbe 0xa6c52a80f480d7 0x1d1403582090422 0x210c78c831f19f6)) (q (w 0x5840ff80690fbe 0x177407b8a928227 0x39ec09781890a52 0x1dec3cc8d09172a) (w 0xca6358887d0f3e 0x1f7c4218a551a91 0x1ac14d821100d2 0x33ec2298329063e)))))) (q (q (q (q (q (w 0x210c78c831f04a2 0x1a427181610fbe 0x8440f5811303fe 0xe7c367406b80d6) (w 0x139403541138efe 0x194351406980d2 0x11145ec84430812 0x28d466c406b88a6)) (q (w 0x9c45ca806b09e2 0x28b40c48cfb04a2 0x83c15282a90236 0x1ae0ff80690fbe) (w 0x21b41e28f950f19 0x6245ca828500d6 0x9c4154811b145a 0x1a410782a504a2))) (q (q (w 0xa9a035ccfb0fbe 0x38a4138880d11f2 0x1d3c7d586c0863f 0x2ea429481eb0e82) (w 0x7fc035831f054e 0x1f7c03482a50422 0x1ec408987e48653 0x8440f583291c56)) (q (w 0xa9c5d48529054a 0x1ac59c80690fbe 0x1ae03487df1c52 0xca637480a50f15) (w 0x3b9419482b71abd 0x1ac4501887d137a 0x327c12884430812 0x79c0c48067183a)))) (q (q (q (w 0xaa4142811b145a 0x1f7c67d820f054a 0x1ac27584ed1dd6 0x7fe0b0806903fe) (w 0x1dd43b68c4d0d89 0x26747d8433b8ee2 0x1df219dc33b1926 0xcec3c287811b86)) (q (w 0x2d9429487e10d1e 0x7ac10881610306 0x13b43ef82a5054e 0x7fc034806b09d6) (w 0x1a471481ff1672 0x1a47148eb70fbe 0x1f6434940698fbe 0x18743cb406b99c6))) (q (q (w 0x60e3bd879d0f32 0x24320ffc19d0011 0x23bc125433b8896 0x1440f04403826a) (w 0x9240b5813d0172 0x358c6b945ab848e 0xe7c36645d5972e 0x14ac385461d8efa)) (q (w 0x12f4387477b8e1e 0x1f667d187868f0b 0x1fda3efc4ef0de9 0x1dee38487050ef6) (w 0x1ae43698d710dad 0x1b8c12d8f4c91df 0xfbc477839f0f0e 0xe5c3f0869f087e))))) (q (q (q (q (w 0x1c3437c877b11df 0x96c35c477b97e2 0x1d02486cd05073e 0x1d0648686e304b6) (w 0x1a4486c4e90de9 0x15ec1fc86ee9367 0x1bbe2bd8cad0afe 0x5d40bc8d490549)) (q (w 0x38624dec17917e2 0x26a415382a904da 0x232410482a49407 0x23260ba817901ea) (w 0x28d64048e550e05 0x28d46ba8be70549 0x386252ac17502f2 0x26a415382a90502))) (q (q (w 0x1a438c8a3514aa 0x1a437a4a359766 0x2ecc5018bb3137a 0xa940bc877a937b) (w 0x1a437a88c91aea 0x3d323bdcbb3146a 0x11041f788ef1a0a 0x1dea464c9f9072e)) (q (w 0x5e46ba82a517d2 0x1dee5d980690dea 0x84430bc6170549 0x2ecc3bd80690dea) (w 0x23242ea8f5e8ef7 0x39bc3d845d584a2 0x1edc3f0869f09de 0x386414085d50f7e)))) (q (q (q (w 0x1a44de86f5146a 0x7ac15382511352 0x2ecc3bd82a90422 0x175603486f509e6) (w 0x1bd40bd89a901e9 0x24342ea477b9086 0x293458645d580d2 0x1bd402f8d971a6e)) (q (w 0x223c37a48c9833e 0x26f60cb8d1a91df 0x1a42ea86f511de 0xa844de888e91df) (w 0x26f603485d50dea 0x2e5c23b87eb0f8d 0x39644eb4a038daa 0x1e6c29a8533028e))) (q (q (w 0x280c3dc87a501ea 0x202436a8b970fca 0xe5c3a08b3a9013 0x23d408987d90e83) (w 0x1c14384870d0fb3 0x202407187e10d3e 0x351c0f58211041e 0x232437a84ef0546)) (q (w 0x20262ea89bd00d2 0x1d443a289fb0db9 0x280e0db87a0937b 0x280c19582070d95) (w 0x1f84347866f08ee 0x1c2463f88070daa 0x19bc10348078a12 0x11dc35d87e10d1e)))))))))) (q (q (q (q (q (q (w 0x81c3a08112840f 0x1c14384870f0e1a 0x1f8434f880701c6 0x1a446486f509de) (w 0x3945fd41138baa 0x1e841cd8786840f 0x1e6c1cd8f448e83 0x39406f82070f02)) (q (w 0x1ec47a18962840f 0x81c3cf87bf0f6e 0x37c07287e10d3e 0x13bc40482510226) (w 0x1bd427980690dea 0x23bc154411380d2 0x27ec37442078226 0x81c0f588f50f8e))) (q (q (w 0x3d0c4eb48078daa 0x201e36a88070f3e 0xa940bc817517cd 0x51c07648098552) (w 0x11f44eb83fd01ea 0x39ec2b087c70a6a 0x20240f58209041e 0x1f1e36a87e10d1e)) (q (w 0x1e7c19084f50ee9 0x1a437a88070f8e 0x6dc3d547c78226 0x14243e387bf0f42) (w 0x1e6a3e3c6d50baa 0x1a437a87c71cea 0x201e54180f48f8f 0x3d45e681471c39)))) (q (q (q (w 0x14cc3a386e9176a 0x157c47a847d0a6a 0x7ac104820f0ac2 0x1f8434f868f040e) (w 0x11f62ea80691192 0x1bc425e88cb1799 0x1872477c74f0f62 0x81c23e81eb0fb2)) (q (w 0x1a7c08984ef11de 0x1a446486f50fc2 0x1f6223ec7c70baa 0x1efc3d5820703d6) (w 0x1f8434f84ef08fa 0x175403488c90dea 0x35d4403447d8f8e 0x18764048209041e))) (q (q (w 0x44c03486f508fa 0x298425f8d7888fb 0x158429a8533028e 0x824107899d01ea) (w 0x1a3c376820703d6 0x1e943dc87e10d3e 0x1bd427787ad0e96 0xe7c2ea80691192)) (q (w 0x11f43c087b70da2 0x44c03486f50c3a 0x84430b82a8840f 0x1bd408984f3040e) (w 0x366c511411380d2 0x114c0cf8d9709d2 0x26cc089420789c6 0x1f843378fb28227))))) (q (q (q (q (w 0x6d4099447d88ee 0x15ec2ae81150042 0x1f5423084a5094e 0x19cc32988e11112) (w 0x14ac27e866f0ce2 0x1c7423b84bd0896 0x1c8c392871b0e42 0x11f438640218e3e)) (q (w 0x3eca099c7090e0a 0x1c24386870508ee 0x114c6c48d3688fb 0x312c37744bf833e) (w 0x1c122eac4bd12c6 0x2aaa30bc7091bfa 0x46c262461d856a 0x346408d8d508ce3))) (q (q (w 0x14b629682aa8ce7 0x77c02d8abb08c5 0x6f468c81ab01ee 0x1bbe07184448357) (w 0x19ca38ec0e318fd 0xfbc6fc47c79762 0x8dc5478bb68fb3 0x1c0a403c5f510a6)) (q (w 0x33a40f3480981c6 0xd141f148c980ee 0x1c041fc8da491df 0x267637c87070db2) (w 0x1c2c36c8f7b0e01 0x1b6412d89b38e1e 0x1c22501c70f0df2 0x2b541594a35933a)))) (q (q (q (w 0x2a0e7d3813294ab 0xf9a547c397156d 0x37e44d983ef016a 0x1ec4ab800904a2) (w 0x1c2c0f28a231be2 0x6c405a89b29527 0x7409b80ff048a 0x1e415a80090fe2)) (q (w 0x51c1c7838d1416 0xa743f280f5072e 0x2a4c0f58209041e 0x143c0c48047065a) (w 0x1c2c48488d70a22 0x27dc48587050e0e 0x2a0c08984e30dea 0x38c7ce401d8e1e))) (q (q (w 0x765418af1003a 0x3fe04f832d07c9 0x4bc47285d10956 0x25442ca85bd0896) (w 0x280c12d87d913ee 0x1be438286d90e0e 0x38c38586f50a56 0x2a0c271870f1f3a)) (q (w 0x8245f241b1803a 0x1c3c12d8fb6848b 0x3e7437c86d90e16 0x35421f2c1b1003a) (w 0x746a482a504fa 0x6c442183e5118a 0x35c200ec70d1506 0x139400e41b187f2)))))) (q (q (q (q (q (w 0x329c5d0401d9506 0x1c1c380825b025e 0xf9637c86d90e1e 0xd147cd88151485) (w 0x138c22983e50fb3 0x2a0c10386f50226 0x33ec404801d803a 0x231412280f48227)) (q (w 0x2a0c0898843003a 0x2a0c2748a8309ca 0x1af41cf8828803b 0x2d5425d81eb0422) (w 0x36245c38aa11bda 0x1c8c38f847704e2 0x1c7c2768a248227 0x7403487150226))) (q (q (w 0x35fa089c0690e36 0x33745b681db1bba 0x37b40778b5509ae 0x362440d8b871542) (w 0x36c43c9420784e2 0x3eb410343e58f16 0x3862089c01d0226 0x392c0a246bd9a8e)) (q (w 0xc427684530e2b 0x67c4068eeb0492 0x44e00e82710226 0x367407a82091dd9) (w 0x1c5238dc27112ae 0x203422982490062 0x44c38d84e3033e 0x236a089c01d04e2)))) (q (q (q (w 0x1c561388ded02da 0x1eb43b88aaf0f1d 0x1ac6b0471b8f02 0x1fc438d87b48fe3) (w 0x163c25d84f50e3a 0x1b54074840d0196 0x10361388ba90a52 0x4f420680730011)) (q (w 0x29340f0805111b6 0x369c6f68e130542 0x9c4089817902ea 0x2d142c7440d803a) (w 0x16ac7bc84091616 0x1444aa840d01c6 0x384c526854b03c2 0x5e46f68ba91b4e))) (q (q (w 0x44c13882a102ea 0x31cc0c141e1803a 0x3dd20c1c6d50806 0x60c07180b90812) (w 0x385c0ec802b09ea 0x2a8407a881b19ba 0x33946a38211041e 0x44c00e827103c2)) (q (w 0x76c6ee8c168307 0x206c66e8b6d03b2 0x33946a3820f1542 0x13bc13884f50e2a) (w 0xa9c5178dec83c3 0x13bc13881e10306 0x3d20c1c01d0226 0x2b2c0b88135145a))))) (q (w 0x13bc0cf880d08a6 0x9c408984e90306 0xa843e34113803a 0x60e0898f2082e3) (w 0x24fc2a78415087d 0x5c435e82a283c3 0x7408981830a9a 0x2e3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(13,32340684347767820887728146),(14,9298276011972355948638),(16,41875712504042078808148142195275677742),(33,6937420966373282454330931436748870),(36,1013428676367556761),(38,65289927187904618030137497),(46,693273021172001792512934199306),(47,1859759),(50,136355885326525),(52,74961296891865898507026479),(53,4464634545524142039128),(64,117659959230615),(65,9187568539678377894089),(67,1080983222009995329),(75,2810232856466326990862119255473734917866053806),(77,67707815756651370304970902),(83,8633778838071021232156),(93,119859250954395),(94,105558351282222),(106,121508719665298),(110,9335065917326600863884),(118,222104838832168),(125,13208413748962376736809),(127,990912320115400731),(134,574474002033400409435051335854),(137,74961887187678459927199838),(150,139104932995244),(153,9298276037814033317982),(164,37478951172067865624117276),(174,9187577560622870315190),(184,337600322000791265092902723841654048948318),(192,864792845160399020),(193,614088990132367641408154107998),(194,131954281685166),(195,3837386685927263756335),(213,59487861686870414517395828986201571431),(214,1589841045326667801),(216,114852565094406981922807837),(219,2596455474971368998528150712074328),(220,7707632599821051413454918989324364),(227,11179690730671198224406),(236,465521978879489530049099808910),(238,626472924366146514227314466984),(240,9335169528711037591732),(255,842273747645841542),(259,42041866003515193292193574532721074350),(261,1094492919233421465),(269,1085491218207965337),(276,616567892008974100318041473176),(280,60487216347533177735584826015986638892),(290,869295345544462493),(302,15089729419808250069021),(308,66497856896835771717288075),(324,626471412470831097305934168220),(341,3173218325932796338182),(350,76171182140342293014855834),(353,932356187030143111),(358,977398780709625990),(361,74961665925842512922214550),(377,73148720008353628869181578),(378,8634062630277010899082),(399,76473524077542662844252320),(404,8486484144393913065499),(407,846778493180615152768106184710),(410,123709622419609),(413,299616552599090953313529299026),(416,968389932053233811),(426,119853948723275),(430,123158255870139),(431,1139543762806513837),(435,1035937327380496551),(460,1837521980254511180),(468,136903762043084),(474,968386083359498375),(477,175929981149209),(478,136903761952921),(482,38689574254271261716135983),(495,8154375214670621786268),(498,111230326070596813047300186),(501,8670960626972128403595),(510,222659494027357),(512,83571004612695),(531,1135030266232520860),(532,131953072922670),(535,12765583798204147130397),(536,1835103),(537,940931148534689195368192155708),(538,12765628834750780792858),(539,76171513983568989845381297),(552,9335174031210683621558),(568,8523418197380820164758),(574,13577938681711877210240),(575,4427691511729749327912),(576,891425031574052344718489354278),(578,1085494518286573769),(587,9150670557825929183400),(588,131957033476281),(601,130305953980587),(603,1657456612858495080),(607,5111781311830584149200305441398958),(609,4612194985114302054440),(610,8855306451275415355552),(611,37480832969660159670714408),(623,1135037413930541228),(624,131953878229050),(642,139104932995265),(645,63145348290971402350547985950191345693),(662,299616854830424243836153290758),(667,1094493471136735379),(668,1139544311555875029),(669,921139219441970303187357696050),(678,9335169527061300125869),(712,76473708738656327737770163),(714,28992077918),(726,75263602093181567148851260),(727,213308745809960),(728,222652312666118),(729,224853617901608),(730,481918149437284378),(731,2454451368833296749082463522988054),(732,7084382990303103352984),(733,113262180704314),(734,3547451),(735,21270183513565901537836806884918157372),(738,1080966171660509242),(739,111834567592453638510764082),(740,3547421),(741,216057524879400),(742,220455571390504),(743,3187043),(744,4722888963654916227154),(745,1139547611231617208),(746,4237484632559919008380440970196589169590755388),(747,27716345894),(750,576512432504389670),(751,2744623),(752,3547439),(753,3186995),(755,25390246378244885212192786),(756,9187577558973267247304),(757,1400683263504826418),(758,1121515066820534441),(761,3547447),(762,3383611),(763,100615380688935),(764,34760233245086644238106650),(766,2842939),(767,14020088512500852293692),(768,136904298954956),(769,136355885244595),(775,3547457),(776,27179778124),(777,378344151349018630),(778,4722929484504475590712),(779,108207790160633555424583718),(780,27381104716),(781,139101174472872),(782,118761684787223),(783,60147527928094857838059594),(784,3514703),(785,1687665),(786,22750593100),(787,68725987041368),(788,76473524289237686672859340),(790,1396217599444312114),(792,3514711),(794,13356005721448725102666),(795,3416411),(796,3039579),(798,3514715),(800,123709555318987),(802,316949224343182218854402818104),(803,3514721),(804,986403780672577675),(806,11585118278274758623261),(808,37783396502000237560561704),(809,3383655),(811,3449191),(812,1914089222441615402),(816,1634877041063854184),(817,486447588594638895),(819,32342381650910976496230442),(822,837771247530205330),(824,72542670448849852262834336),(825,599232499111769452597506089134),(826,4464621031976145002552),(827,576510785384693830),(829,3121523),(830,35063091988392191936053318),(831,287236849716500806075570118703),(836,1094478076094660755),(838,1099011915446534354),(840,316950433453554850310979813432),(841,13872496542763753201752),(842,4722803383716654284829),(845,1914100217960824936),(846,11622025295916583190588),(848,38690238400127003955519517),(849,9003105606939157643476),(853,70375052943420),(854,3383667),(855,4722929496601989464156),(856,28186771550),(857,28455207006),(858,38689869442725882091987023),(859,123708816752797),(867,557137701150329229767650844729),(874,1117015867252736089),(887,123709555220637),(904,14362984543),(908,131956429144110),(928,9298167937122211668057),(957,8892199938872944361518),(962,138546049294443),(992,1094495120471548102),(993,2029367053930761338902),(994,2941231),(996,9150621011629736509529),(997,68725785501725),(998,7140022271288023457899419850752092),(999,95668988403846),(1000,990912327095394387),(1001,102816283074587),(1002,3449209),(1003,36574175471426185154011161),(1004,5111781311830288951767624748294300),(1005,3383599),(1006,11179303435947725226040),(1007,1925166),(1008,27717009502),(1009,38690090808156164995727385),(1010,4722911482202540408888),(1011,23690477662),(1012,36574286196931022469922886),(1013,131956831207521),(1014,1966177),(1015,3481959),(1017,69519986937908557633470598),(1018,38690090862213657397018680),(1019,4464634545523806421080),(1020,2629935),(1021,1058466873409683663),(1022,100617260548153),(1023,1400682712608161842),(1024,1360143716006092842),(1025,103366642720795),(1026,1360190454108643355),(1027,68626344792006845190309010120823250970),(1029,4722875449008145686566),(1030,1094478076094898346),(1031,563008781655957551),(1032,28723642462),(1033,166033168457775),(1034,133605831188693),(1035,4868362675143939162794154221756555),(1036,166033436925999),(1038,166041960792238),(1039,1094477525801844870),(1040,11437526296992653131814),(1041,11806492736650255753272),(1042,1135043461982617785),(1043,13577380165530571079721),(1044,38690090848700109802897464),(1045,316950433453541338962274746424),(1046,37783396483988588098945080),(1047,837771247731761298),(1048,139104596893867),(1049,562985691508981786),(1050,1445688469694595114),(1051,2535588437305695620888026249879581),(1052,106115288629401),(1053,123708548317337),(1054,13688060632172052840508),(1055,11843386209406458495064),(1056,3481935),(1057,1085473625350676640),(1058,4908912642396202648349303235002568),(1059,15033958529),(1060,3449143),(1061,11843386224801097678908),(1062,209465555558460),(1063,14631485535),(1064,707150362641645626),(1065,3383643),(1066,3416379),(1067,138553499058305),(1068,58337607614445821954859142),(1069,102814874558598),(1070,4969712802281476021418593589100570),(1071,76169447916704787734986908),(1072,378344153630998568),(1073,139103321989273),(1074,139103322218696),(1075,990912328437964954),(1076,1139531116141191322),(1077,100063276130355),(1078,139103322202272),(1079,3481903),(1080,4722659249834531610662),(1081,3383607),(1082,4464634531777360658488),(1083,1445686270402904086),(1084,1878064824006098994),(1085,1414228693312036890),(1086,3449175),(1087,316949224343168704206558650393),(1088,91817811623983),(1089,29058523174),(1090,23018725414),(1091,139103053766856),(1092,3416445),(1093,9187573042176412975271),(1094,9150593972441799458873),(1095,106114953126063),(1096,9334921794992907550880),(1097,869297544769192109),(1098,1139516821147631770),(1099,846779546229424262),(1100,3579091739248066830396),(1101,842269349062525062),(1102,986407080079573139),(1103,1139547611231699122),(1104,576496490458243110),(1105,2842967),(1106,16912490617),(1107,136352327803005),(1108,16644571265),(1109,139103322177736),(1110,9335174030110500782264),(1111,1117010363989803073),(1112,1139547611231748312),(1113,136352327802993),(1114,1139534415347245216),(1115,138555109933185),(1116,16644833409),(1117,136355549806721),(1118,136354475802753),(1119,1544791853705510950),(1120,252231818856939542),(1121,1121520015226888345),(1122,1085473624679514269),(1123,1139543209829310624),(1124,64986552030363142990430361),(1125,15100805213),(1126,990912328639307915),(1127,8929260079443331440723),(1128,1134992872366907451),(1129,13208413754460270542886),(1130,128650578813027),(1131,133056611278947),(1132,8634085096041432768608),(1133,869297544702107818),(1134,3481969),(1135,1135030266030686301),(1136,3383659),(1137,309521584070648513799190675530),(1138,94905289007684416478355482),(1139,1116994424628682904),(1140,427877702486581286),(1141,3800457156886654279727),(1142,3449203),(1143,1094495670428688586),(1144,4612208486566060326968),(1145,8486484158686758821927),(1146,38690090848697360352739384),(1147,102816753819802),(1148,98967926169768),(1149,2066283061725920313382),(1150,34760565381055563587575855),(1151,8633918497494601515146),(1152,1715904447336824874),(1153,76473561110659443088392348),(1154,32340684347767820887670790),(1155,13872496542762679066649),(1156,138555109056627),(1157,3416435),(1158,1974318),(1159,1360145915297783846),(1160,1441222257891876893),(1161,576496490458243114),(1162,623994323982922527991430635585),(1163,13651153631026661179442),(1164,11437445227251558137903),(1165,2580783),(1166,175930249584699),(1167,4612231017210325770269),(1168,1116976274834137143),(1169,9150639005139001606187),(1170,11585073224686030372890),(1171,108202661326189092844003375),(1172,3121467),(1173,31133455732197912253612054),(1174,9335174020763376689248),(1175,131956429406286),(1176,113643491664804369251631160),(1177,139102985822269),(1178,7505387898412236316570225952514151),(1179,9187460452737296728210),(1180,105561236906039),(1181,1139531116342493384),(1182,4169450606597081784362),(1183,1117027414004408500),(1184,139102986346675),(1185,9335174031210683580598),(1186,990912328639144083),(1187,3481963),(1188,139104060407989),(1189,9335169527061367455956),(1190,11585073225236054728730),(1191,109411771653779054783848495),(1192,3416427),(1193,139104060145781),(1194,1103514963975757970),(1195,1085473625686335657),(1196,13355960682153647882282),(1197,133055739748507),(1198,1135026963334570077),(1199,15533261962349013303352),(1200,1139544860908855483),(1201,14020088508102268911676),(1202,123709823819987),(1203,1116998270905163831),(1204,8302003222551797006486),(1205,1013428127551529110),(1206,1094495120404332698),(1207,1013430327178854600),(1208,1013431426891849928),(1209,7084252354570109820987),(1210,118211594215559),(1211,995413729243398294),(1212,1058469622188753101),(1213,113813010833543),(1214,972895728220422279),(1215,972895731106144403),(1216,1013430327178846411),(1217,299615645461923309330811510831),(1218,1013429227600117964),(1219,123709622509772),(1220,968389382498336903),(1221,136904298930380),(1222,13688060629973029552184),(1223,1116998273120706712),(1224,120410617782426),(1225,316950433453550335714759475250),(1226,121510196502728),(1227,9298280542513307254996),(1228,123709890977992),(1229,8486326530506415587462),(1230,70730204065627245072228399),(1231,123709823836364),(1232,1013430876867551383),(1233,940909693458729988911014944828),(1234,1020137855972980809108606935132),(1235,136903694680169),(1236,106115020226720),(1237,74960522106096258303393944),(1238,131956025802831),(1239,1094477526070509718),(1240,1094477526070542490),(1242,869297544030929050),(1243,106115221528736),(1244,9335169527061367455961),(1245,15034073201),(1246,623989486508621505119818285114),(1247,1121530462131003561),(1248,9039899997201130422428),(1249,1121502422369714342),(1250,1094498968963555482),(1251,1139544861244612796),(1252,1121530462063894697),(1253,136905573990569),(1254,118209782145162),(1255,851278746333962378),(1256,1094498968359362743),(1257,123709555384477),(1258,4612231017210527285304),(1259,576514084926357592),(1260,4722789871818260496410),(1261,4722848418613416312911),(1262,563003285842837578),(1263,1121520016703504534),(1264,8634067138824709456076),(1265,76473708734137883092770989),(1266,11806492703664504242205),(1267,869297544769020057),(1268,134702725243050),(1269,1099011914909311159),(1270,133604756594739),(1271,8966176068551893532811),(1272,106390195037559124554121241),(1273,995365892903387224),(1274,1035925232752582790),(1275,27918336094),(1276,25569525854),(1277,4722929486155689426973),(1278,69519986937908556828139654),(1279,23287824478),(1280,8966176068551625236614),(1282,4722789853673566847002),(1283,4722789852024635015190),(1284,38690090763120168722120729),(1285,118761685926023),(1286,13355929156955920621615),(1287,1049444827861950624),(1288,1013416031648415897),(1289,1139544862318485692),(1290,15101296729),(1291,3947873480190435123238),(1292,8486475169637500305608),(1293,118211594469465),(1294,75264635363109005894017224),(1295,136904298954967),(1296,623996742240588306150480822446),(1297,8486331036855090659496),(1299,130307229155533),(1300,1067476821242183880),(1301,13208413754460270772294),(1302,869295345343209638),(1304,38690238436166247409057884),(1305,8966135536155247419546),(1306,72544183234991230370684975),(1307,1121530463808970968),(1308,1139547611231781084),(1309,75264598406563314047271062),(1310,972895731106103367),(1311,1080992019110232231),(1312,896342341883292443312474710090),(1313,9298276039463033012434),(1314,75264118786712700272099528),(1315,1121528814004240556),(1316,1121530461929537689),(1317,69521536631065378811396296),(1318,7121285486199667286183),(1319,1085473625149415592),(1320,15100805209),(1321,12765845008632473411666),(1322,8523368657785053659340),(1323,1049444828667314345),(1324,1139544861982859464),(1325,1441214007528054809),(1326,1121530462130938039),(1327,1950109220213071898),(1328,36573880323514957748928556),(1329,8633923006042299809964),(1330,1035943925054292115),(1331,981878737481195666),(1332,65893393987040003142942866),(1333,1053958323832209555),(1334,138553095626845),(1335,3793251341227086400811801053454418),(1336,1085473625149415596),(1337,132504104632497),(1338,133605831123122),(1339,24361566302),(1340,9335151511563212128460),(1341,1842040971433844776),(1342,1504311683257589834),(1343,2596457946922180315549132560752669),(1344,9187573055923462799573),(1346,119861331779735),(1347,133597307232307),(1348,70375052943416),(1349,4464621029226359300152),(1350,69290938346567771454956415572857290778),(1351,118207567044691),(1352,1139540462862344379),(1354,828762948696940713),(1355,73450877460088965743984778),(1356,1094492920239800467),(1357,1040449725516660871),(1358,4722929496601049923644),(1359,1950129011758170168),(1360,9335169527061367193780),(1361,136902151184556),(1362,9150404786067171975228),(1363,69288605738238080202272175032671887442),(1364,1139531665762648237),(1366,1058466322579603590),(1367,284758853980834210783664201807),(1368,1085473625619144864),(1369,76473745650166570851860680),(1370,9335174027361318961352),(1372,103366642786331),(1374,1094495120403849351),(1375,104576031423286146071412815),(1376,139103053611165),(1377,38689869460746878073782314),(1378,114852565094406983399596124),(1379,8929206035155875692742),(1380,27180769364),(1381,1139544311555596466),(1382,72544183289043224811126926),(1383,1040449725516931207),(1384,118207567044679),(1385,76473708765686721662124212),(1387,1058466873409495179),(1388,65289927314005958895829145),(1389,76473192009122789901680778),(1390,1139516821147566234),(1391,3579078226248617910301),(1392,986391685037965469),(1393,106390195055573523063570461),(1394,1040450275608289415),(1395,968390481809039495),(1396,1396214294534086678),(1397,846779546028187787),(1398,1058449279075721355),(1399,8929215044004330766538),(1400,1085473625619226784),(1401,73148129640483477639479442),(1402,11806479223652350386217),(1403,68725785501755),(1404,103367400792108542938767439),(1405,73148646126798443791212718),(1406,70729097265498520244568235),(1407,7505115550093248009750285254524978),(1408,1058452027854921882),(1409,123709488177312),(1410,8929264583050610270409),(1411,1666447872617250931),(1412,9335169527061703000269),(1413,599233709292125307270466224332),(1414,1094477526137757862),(1415,6490997537324055928356931486883896),(1416,972895730502123655),(1417,1121502422705299632),(1418,1139544862318362829),(1419,8929061901822569136274),(1420,175934276632641),(1421,1966286),(1422,9298280542513307295960),(1423,9298280542513911234761),(1424,41875732786451682312077987517155360936),(1425,1121523865061171353),(1426,76473487157030168680571050),(1427,1139547609687875765),(1428,8929070911221921120426),(1429,1090000867967975594),(1430,38689906390266022139248722),(1431,842273746773524627),(1432,1121529912375042229),(1433,1135041812513849533),(1434,1121523865061089449),(1435,1121523315305275561),(1436,1139516821281865896),(1438,1121520016703463627),(1439,623997044361407791259610415304),(1440,1094498968963309715),(1441,139104597278893),(1442,130306826453197),(1443,9335174031209609765079),(1444,1441220608355999797),(1445,1094478076094898330),(1446,1121529911972421813),(1447,1139544862318100653),(1448,76473745663681218024734920),(1449,1062978718233084003),(1450,869297544769175725),(1451,73450729886136926427529384),(1452,819738705199775883),(1453,599234011523580212577161568458),(1454,76473745663680668939780273),(1455,8929237562002467578061),(1456,846779545691775003),(1457,9187564044322335940742),(1458,1139544861915488429),(1459,76473708765686172778922184),(1460,8929206035155875651785),(1461,8265136760399987286172),(1462,1139516821147631786),(1463,1612398074985767010),(1464,111230362982074064168689772),(1465,1121502422705299616),(1466,1094502817254269082),(1468,1121529913046376658),(1469,851282596369686674),(1470,579412160225396097141390671919),(1471,1666430276136091730),(1472,1089990971155439762),(1473,1121523315305423046),(1474,8633913996085943459883),(1475,626472622208523650349258932396),(1476,12618090910408166268950),(1477,37783396492985339442855992),(1478,8966090515553747280019),(1479,8965964399367460831366),(1480,232760536037143348928926007322),(1481,103912439529537),(1483,4722911475605470642232),(1484,1139547609419407541),(1485,139104932864160),(1486,1139544311153000629),(1487,1139544312226742453),(1488,4722789854223926640666),(1489,1950089428668301334),(1490,69521167673662056447795350),(1491,1121523865061171369),(1492,9335151511563211866289),(1493,623997044361322215168565248160),(1494,1135041812513890484),(1495,76171514204269013099806900),(1496,131953543487662),(1499,104575551798932480008347677),(1500,74055672631994578025996458),(1501,972895730904776839),(1502,131956429209654),(1503,846779546028163211),(1504,1013428126947156118),(1505,113261912399926),(1506,1116992773347090489),(1507,1441222253865295901),(1508,94018647244934),(1509,563016480385097753),(1510,114852675792881974466011165),(1511,9150404769024406110233),(1512,123709890822301),(1513,123709555277981),(1514,100615582834826),(1515,1139531114798727325),(1516,133605831155925),(1517,981904030141407378),(1518,73148683047312037668110543),(1519,120960977551507),(1520,1966159),(1521,1094478076094881962),(1524,106115557032093),(1525,139102986313901),(1526,1121529913046163637),(1527,1085473625753477297),(1528,106115557187752),(1529,103366643761299),(1530,29058523178),(1531,94905289007702009469853725),(1532,67707852753721205614714937),(1534,1966304),(1535,1695841),(1536,85770296074299),(1537,309519165923766777377276010522),(1538,1139531116342476954),(1539,238056751087723),(1540,1103514961828012178),(1541,1914091971288039519),(1542,207261096296486),(1543,309521584070648513799190732860),(1544,6899906535768877908119),(1545,98416425255046),(1546,8966135548799832473746),(1548,8486470663288824971398),(1549,69521315270132641979064454),(1550,131956429406304),(1551,1094498968963571890),(1552,1094498968963571893),(1553,73450582456316567458594962),(1554,8634085135073625366571),(1555,123159194714208),(1556,968391031765778567),(1557,1139547611231748280),(1558,270248416591077418),(1559,486447588594540586),(1560,599232499111764944048062873734),(1561,13651113095330943262802),(1562,111829918476942290041921591),(1563,176474770718758),(1564,1085473625619234989),(1565,128107534688406),(1566,75264635255000071962632344),(1567,134706416558269),(1568,8670987648569556943002),(1569,599232499111764944048062873743),(1570,1139547611231699154),(1571,599229175598864247485581377675),(1572,13873054991866326212696),(1575,1080994218401956017),(1576,626471413208890021335142990008),(1577,76171514204247570341306537),(1578,7895891077217273782329),(1579,14765260895),(1580,8634058074443668545626),(1581,71333560143779537458888844),(1582,63143441566239147381290725659529494588),(1583,1035947225669755014),(1584,13651113095330943262770),(1585,9335174031210079281335),(1586,16107962574),(1587,123705863905344),(1588,576517383460937775),(1589,9298276039463032791218),(1590,1080969470195392576),(1591,1058469622188712090),(1592,1080987069697146934),(1593,16107815009),(1594,1135039056150757441),(1595,113262583357504),(1596,11437765008663691845682),(1597,1008906379673067574),(1598,123159128309824),(1600,8486466149785069477952),(1601,76170628652458287556034715),(1602,102816753819818),(1603,995415378779332754),(1604,76473708765660331235451051),(1605,9335151508261589835914),(1606,123159128260666),(1607,138553499172988),(1608,133054732320865),(1609,136355548954703),(1610,833262149740863630),(1611,134156727500975),(1612,5050921700294358184761058471280796),(1613,1080983763846643791),(1614,9150634525731381903510),(1615,131955221282874),(1616,123159932780623),(1617,968374537145409671),(1618,131956429406287),(1619,85768014356507),(1620,73146948904731627220058258),(1621,123159933730906),(1623,136354475917432),(1624,1139544862318100657),(1625,1085463179252031626),(1626,1974499),(1627,1139547611231781052),(1628,8486321992267675230262),(1629,869297544769216672),(1631,9335151511563211866284),(1632,626471413208682846405227020459),(1633,76473413397078220452782240),(1634,7121289991998317871264),(1635,869297544567799968),(1636,131956026753114),(1637,1135028616763613340),(1638,128656685744225),(1639,9298172442926029996188),(1640,1121502421899878560),(1641,117655865073689),(1642,128651249983597),(1643,1139542662825058485),(1645,7969961829223346929810),(1646,130304208887976),(1647,9187577558973266985127),(1648,623997044361407791257462669479),(1649,1657391190910009447),(1650,1139516821147680944),(1651,945869184734249055),(1653,1121528814205739184),(1654,914332989407846546),(1655,316946806196426588720887906342),(1656,436900847076180033),(1657,53332488683585),(1658,1085497268139139241),(1659,1121524415823773900),(1660,1687649),(1661,97),(1662,9187347846252058771629),(1663,9335174003719671251113),(1664,9334917296341887754392),(1665,128106997809320),(1667,1121523865061171383),(1669,11806461196059701379097),(1670,83571004678233),(1671,134704335896755),(1672,7896134288640320413774),(1673,1103483076057931942),(1674,8597218685024632193230),(1675,1139516820946280621),(1676,8929061902373466046630),(1678,100615448084504),(1679,7969961814928219381895),(1680,123708749643929),(1681,9187577554022981533865),(1682,1121520015226929305),(1683,1121514518809747640),(1684,1103511113872875695),(1685,75264524470952838343073969),(1686,1013431426891849943),(1687,436900845264003101),(1688,9150688559029829476539),(1689,74960522101592658407694488),(1690,128657693171867),(1691,9298276039463032750258),(1692,102265051635847),(1693,4612208486566060294173),(1694,623977999130502730810137182237),(1695,120406858768467),(1696,108203104088588605979025455),(1697,74960522106096258035064984),(1698,1139516820879220912),(1701,106115288719532),(1702,9187577550725185020087),(1703,108202698242195238399959087),(1704,599232499111769452597506064552),(1705,9298194954321929101383),(1706,69521204589668203077222534),(1707,101167351849095),(1708,103371053301484930229534799),(1709,75264635363083714307678375),(1710,75264635363083714307678358),(1712,136353267253361),(1714,9003105606939359002838),(1715,1099011915244781735),(1716,6937153602757642903437406078885910),(1717,1121530463808585905),(1718,1121523863249158325),(1719,76171514204269011489185942),(1721,9150675058121249792105),(1723,846824135148410040490903928854),(1725,9298249001915302977622),(1726,13355924648408021327914),(1728,1008927823371657368),(1729,846779545692528779),(1730,9187564022332975931565),(1731,103366643605651),(1732,8633945524040772264110),(1733,69520023853914703256576147),(1734,1835214),(1735,9335115474518849102011),(1736,76473450479738445492658363),(1737,9335137998014611202235),(1738,968375087236792473),(1739,76171477315281164759933111),(1740,1139543211641249949),(1742,9335169527061702738093),(1743,1013431426757615773),(1744,114856254618869258408329276),(1745,73450729886136926427553966),(1747,842273747646120104),(1748,869297544769167533),(1749,1135041812513841332),(1750,2535585960821596911723025896276018),(1751,9298249016208954138736),(1753,9187491979584492658891),(1754,9150675031733708955702),(1755,869298094524981417),(1756,1121502422705234089),(1757,8043694750228364476572),(1758,5111783788315420822729688700616904),(1759,41875732793879927379801612034477056200),(1760,606664069463339737252917084306),(1761,113643749955257346237980728),(1762,1094498966211616915),(1763,1099011914909573335),(1764,1094495120471548039),(1765,990912328102273181),(1766,1058466323049701515),(1767,6899906535768945041547),(1768,1090000867967713355),(1769,1094477526137757831),(1770,6899911046515666509959),(1771,10403111055),(1772,1835087),(1773,1094498966681591986),(1774,76473708765672976156090523),(1775,102816283967549),(1776,1139514622124392616),(1777,8154424767462272884882),(1778,9187491977930661314694),(1779,9298262511619103187123),(1780,842270998262898835),(1781,1878064824006230066),(1783,85222285721734),(1785,8523238036351483216022),(1786,7121285486749288890539),(1787,13688047119174080364604),(1788,4612231017210527318076),(1789,4929066279031579845472555744329754),(1791,76171514204269011489185972),(1792,9187568552321285021865),(1793,126457662332999),(1794,38690090776634818311151645),(1795,1695850),(1796,1892458),(1797,9298280542513306992820),(1798,1013416030842986649),(1799,136901614297260),(1800,11437499272096421175318),(1801,1139513522210095258),(1802,1094495120404078731),(1803,846779546028318867),(1804,869296445190471852),(1805,8486430115490425069607),(1808,8486484121854260568154),(1809,8265123242997524987979),(1810,13825204315),(1811,1139544861982597307),(1812,1139516820879220896),(1814,4722830405312002252842),(1815,9150620988537844391975),(1816,1094495120403939478),(1817,1094502817254269129),(1818,233104854622302),(1819,3800281511003225972778),(1820,1139544311555645621),(1821,8966176069101918019757),(1822,6899911046515666370695),(1823,118207768879242),(1824,71333560143779537324466315),(1825,11142887389289425362991),(1826,136355549028417),(1827,109412398870107956040917039),(1828,576527279065669687),(1830,136901614207129),(1831,1099011913835569335),(1832,972895731106341011),(1833,124806113878154),(1835,824257699600760999),(1837,69521278372144197561409710),(1838,224308761469021),(1839,842259452384067718),(1840,139100906021032),(1841,1121530463808970936),(1842,1121530462734844057),(1843,129206979223647),(1844,8966135553199758000274),(1845,517286689427102108695301729244003095109658),(1846,120409476538463),(1849,1121529912375124149),(1851,66526762246199),(1852,123709823746201),(1854,9335174030111306162393),(1855,68010194465714654228742200),(1856,175929444278328),(1857,139103053725791),(1858,1139547611231649980),(1859,38689869402176441069002778),(1860,9335174027911947329752),(1861,1121502422705283232),(1862,9187347846801076322464),(1863,136904298823840),(1864,136904298946720),(1865,136904298463389),(1866,76473745668179318281838764),(1867,950361788171845811),(1868,1139544311153205436),(1869,11142315362309506523183),(1870,1089998668676251814),(1871,11585037196439035723823),(1872,623997044361407791257462661287),(1873,139104060121269),(1874,13651108587333000773682),(1875,1139544311555612853),(1876,103916131229862),(1877,123709756735645),(1878,9150688575524651630772),(1879,76473708765680674817933492),(1880,75264561508573218684453071),(1881,1139540463197847709),(1882,62128715735100),(1884,76169411027718040785748122),(1885,1441222253865263145),(1886,9187573052623585460403),(1887,869297544769151130),(1888,9298262516566905512115),(1889,9187568541327712297144),(1890,1080987064529297504),(1891,75264635291046463315312792),(1892,1080992560543703119),(1893,83568722632727),(1894,1139547609419391129),(1895,76473745663672971553325268),(1896,9335174031209408135340),(1897,6789226073524502790238),(1898,9335137985368885264541),(1899,4908922536848503224489126426689708),(1900,9298239962829606625341),(1901,1139543211641364653),(1902,1117024657037074511),(1903,981870491076804751),(1904,136904768684089),(1905,6604510890821396422682),(1906,8043708243427744768027),(1907,15975704609036243050543),(1908,1121528813870317752),(1909,5132051341127000919071551087108270),(1911,119857237680263),(1912,9334894775044209442970),(1913,120409073868934),(1914,4612122918722896109608),(1915,134702188298408),(1916,119859250946183),(1917,1139547609419653304),(1918,9187564034979037544632),(1919,11142950439684209049647),(1920,9335147005211651268781),(1921,623997043402050974995499638963),(1922,11438017184404234190895),(1923,1121529912375050421),(1924,8855491110951476633678),(1925,9150512902143969075257),(1926,702614874492510267),(1927,9298212975316300472413),(1928,9003105606937009922230),(1929,950362888019001491),(1930,15975934336601597329455),(1931,42041866003513379571440773660696567982),(1933,783696710819627063),(1934,16913268865),(1937,8929070911221921120299),(1939,9335151511563211907253),(1940,74055672591451736891768982),(1941,1094498966950027442),(1942,138554572284001),(1943,8855491099955487432747),(1944,869297543963713689),(1945,138554572914812),(1946,9335147007963584495797),(1947,1085473625686311072),(1948,85768417288283),(1949,1139543209829400749),(1950,9150512885652569923662),(1951,9150422813660022513722),(1952,76170370118769692495298648),(1956,8929075414271926919334),(1957,7707939643711617773674649356976188),(1958,7707939646129764596837884078243900),(1959,9335174031208804188328),(1960,1080994214576505000),(1961,8965959893569615552647),(1963,9298276039463033053394),(1964,2776772209598979912317127548839037655338778770),(1965,5132051339313427663658776270323868),(1968,9298212957725321977899),(1969,599232500034174211926862971030),(1970,616566985831122729758635704488),(1971,1085497268139204781),(1972,1139543212446720173),(1973,76471679376112044857458838),(1974,5132063721434125112150308842307734),(1975,76473745663672971553079447),(1976,76473745663680668939780263),(1977,69520355917831526730317998),(1978,42041866003513379386973340070493716653),(1979,73450729872625577185607848),(1982,9335133471322756522158),(1983,995414823251222622),(1984,38690238436166247341867100),(1985,1058448728246075526),(1986,626472924070831977511016300697),(1987,986402131471908998),(1988,940906973449409311594649436220),(1990,9297861642867312123931),(1991,7342811698354348181614135569932316),(1992,8117553794560386285702),(1993,1053939631262097546),(1995,8634085101539662078048),(1996,130872971751863002918674474),(1997,601707171519056836361146785948),(1998,224),(1999,1695846),(2000,7121294493398720585878),(2002,1914096369670127719),(2003,1966311),(2004,1925198),(2006,1966315),(2007,235),(2008,131955221004312),(2009,1657463209928302696),(2010,130873009199320292984840239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573787,get4 s2573787 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573787 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c47148e190549 0x5c600e81830a9a 0x3d22108c9a107c5 0x44c37a829d1102) (w 0x19cc154440382e2 0x5c413f84031c32 0x44c00e81830a9a 0xafc432858e82e3)) (q (w 0xe5c671838d0976 0x1c3438287f711ba 0x1c0c27b86b30e12 0x1a41518ba90a52) (w 0x60e37a801d19f6 0x288a201c4091f35 0x146c0c1440d952a 0x5c41518ba9081a))) (q (q (w 0x25ac4324183803a 0x1536290858d03b6 0x1c2438687f50e09 0x100e1a284028b57) (w 0x16ae29481eb0b55 0xc5c26b80370619 0xe544b488650012 0x146c07a896b1312)) (q (w 0x153201bc1db0342 0x13dc0c187030b56 0x1bd40348cfb08a6 0x5c67d6801d02e2) (w 0xa747d68b7d0de9 0x5c6089817104a2 0x33ec38188b50889 0x740b886f500d2)))) (q (q (q (w 0x1a620e8442803b 0x1aa0b8cc490b19 0x14a42c781838976 0x1006200870c862f) (w 0xad428a85f708c9 0x16ae1c78393065a 0x188a2fbcca70e01 0x3d200ec01d09ea)) (q (w 0x7438446bd9c52 0x1784271881c803b 0x13a4089801d0b2a 0x13947d3801d803a) (w 0x5ac123401d803a 0x4d407a411383c6 0x44e6d3811282d7 0xb4a38ac44b0b55))) (q (q (w 0x68403c852306d6 0x2272169c3490a6e 0x814545436b80f2 0x114c5198d368e37) (w 0x26ba38ec19f13de 0x13da3e3c19f0fe6 0xaf23f8c2f105de 0x1fc40a08b2b1882)) (q (w 0x266a15ec455016a 0x1aaa3f8c19d00f2 0x80c4eb8e5d14f6 0xe3c583899a8feb) (w 0x1d843aa852b00ee 0x20261cd83970eca 0x1c5240dcce30f4d 0x9643a6471580ee))))) (q (q (q (q (w 0x22062ac852b052a 0x22760f4805b162d 0xfa23f9c7f3165d 0xd44f58e690b0a) (w 0x27bc124824f08a6 0x92c13c8ef0916b 0x40464a8b0c9343 0x9d413c802b01ea)) (q (w 0x67c09e880d049e 0x22d60cf88b49367 0x26864d081371de1 0x92245ac0071169) (w 0x85456c4a0383fe 0x85404d4a259342 0x28be05686d88137 0x1bfa519cc37052d))) (q (q (w 0xe5c1cd8a83871e 0x2a561bf86fe9527 0x2aae0b4845d0629 0xf9a55bc0770d75) (w 0x9ec5014abb8826 0x2b665c9824a95ab 0x18f44eb8a8f07a9 0x22d438e4a8f9022)) (q (w 0x2cbe1f78898960f 0x153c013837301b5 0x2dde15b87729677 0x1ad45bec4e70df9) (w 0x1bfc385839b0d6b 0x1fb458387050e02 0xabc1b08d54960f 0x138c46b4b9586a2)))) (q (q (q (w 0xe9435d80770b56 0x275c32b88ed072e 0x1c2c38287ed0d62 0x16340788b3a9767) (w 0x1b6413d89a10496 0x2ecc1f783f714da 0x1aea1fbcb070e02 0x1f1c30280771a16)) (q (w 0x92409e82510fc2 0x1bec1fb819f049e 0x1b7a1fbc01d160e 0x179a583c7551c0a) (w 0x1abc28883390602 0x1d046bd825f154e 0x1ac447689f71e9a 0x2a9e3c187e10d3e))) (q (q (w 0x1d843ae87150d85 0x202436147158eb6 0x6743f94809874a 0x2a9e2258aa68fe7) (w 0xe6c1d0877d0efe 0x2cee21c88df13ae 0x2cec4eb839b0f05 0x240ce8adb11be)) (q (w 0x8bc21c81cd160e 0x2c1e3f8800891bf 0x2ed63b288090c4d 0x174428a852f0bcd) (w 0x2422583330082 0x3c3c3c387bd0f56 0x275c31383f107e6 0x2a9a020c6b111da)))))) (q (q (q (q (q (w 0x1df43c1877f07ea 0x1041cd83a10e82 0x10e400e81cd176a 0x3a92020c6b111da) (w 0x2b5402043a18666 0x74583822f11be 0x13a43f684e307ee 0x27543b240418fda)) (q (w 0x32ca1f8ca890ec2 0x924127814f09d2 0xfdc3f68041033e 0xfde3fa89d48083) (w 0x1e9a020c0410e01 0x14be5c4838116ee 0x179e2738c3100ce 0x131c0a583cf1741))) (q (q (w 0x80c2258a0d0956 0x3c3c3b287ab03fa 0x1d447b087bd07e2 0xfcc31389f712a2) (w 0xeec68e414b93ae 0xdd43f086050df6 0x7f600e80071862 0x1fb21ddcb951831)) (q (w 0x206466643cf89c6 0x16542f084e70b76 0x1043f683f18dea 0x1061e787ed09d2) (w 0xfce0d08a650a4d 0x1d063f08605161d 0x311a3fac4e30eb9 0x280a46fc035000e)))) (q (q (q (w 0xfbc3e849d5977e 0x27ec4eb85d10dbe 0x1d843ad875d0896 0x1043f684e3003a) (w 0x1f4600e87610a56 0x138c3ad8b2d0eb9 0x1b0c03b838f065a 0xe5c1cd83a50eaa)) (q (w 0x1d843b2852b0fa2 0x2b623e8c7ed003a 0x237c1254aa7806a 0x280e5c988df9406) (w 0xd41f483ef1765 0x1043e88a030496 0x1045018b071726 0x23b42d54ad58fa2))) (q (q (w 0x27522d5c44b0cae 0x1f463e88ad51726 0x23b44a889350eb9 0x1ac44fb84e307de) (w 0x2b563ad876113ae 0xfa45358aa70011 0x2b544eb83ef07ce 0x743f680410fa2)) (q (w 0x1ac2535c7ed09c6 0x1b0c3fa80770b56 0xe5c3ad87610eaa 0x1b3c03b809a8b57) (w 0x6246d385150896 0x1b3a04dc2491b3a 0x144c22581891b2a 0xa540f585590ba2))))) (q (q (q (q (w 0x18141cb809b04a2 0x26e35888ed0fc2 0x324404d8a250f91 0xfa419683630826) (w 0xe5c21c801d07da 0x2a9c27384e3074a 0xe942d58a03160e 0x10400e8a6b0736)) (q (w 0x1fb427487ed0fa2 0x1bfc1a380088137 0x116c3ae837d05e2 0xfa419685d10896) (w 0x275c2ad83ef07ce 0x18c43f0868f0a56 0x1d843b288091022 0x16ae3ad86b111da))) (q (q (w 0xfdc7b08ac30f65 0x1d1c48e87aa8d87 0x1d3457b87bc8f93 0x1f8430287c90d86) (w 0x275c1f783e905b6 0x7404d85ab0dea 0xfdc3b946c38082 0xdf46a987c9056e)) (q (w 0xf9c1f4832d05da 0x275c302863107de 0xbb637f87e11022 0xf9c1f483471559) (w 0x16ac36182ed13e6 0xbb600e80410136 0x1d1c3a68c330e91 0x1b0e440857d04b2)))) (q (q (q (w 0x17441c9855716dd 0x1ecc36b844b00ee 0xfbc36187ab0f7a 0xe5c1f683e9065a) (w 0x195c3f0869f0c0a 0x1d222abc6b111da 0x1b0e287844b15ee 0x1f223a6caf70e99)) (q (w 0x1814440874d0d86 0x1b0e35888ed0fc2 0x1ef47b089590f65 0x96479f47c98f56) (w 0x2a4c1f780771bf2 0x1d34361832d07ce 0x25442ab82db0f92 0xe6c37f83a513ee))) (q (q (w 0x16ac37a82ed09c6 0x743f680410136 0x16ea176c7ed09d2 0x1b3a2abc2ef15ee) (w 0x16ae36686d3126a 0x16ee03380771529 0x16ec361ca651861 0x1d0419682050b56)) (q (w 0x2b544eb83ef07ce 0x23b440886310082 0x138c4fb89510d62 0x7404d87ed05da) (w 0xdac55b8c3085db 0x2adc54945ab872e 0x16ee1cd86ff074a 0xe6c1d285ab0dfd))))))) (q (q (q (q (q (q (w 0x13a4020809b05da 0x1c74004409b8fda 0x16ae640875285db 0x1bfc1778d530aae) (w 0x2044318837d0012 0xe6c00e82ed0dfe 0xcb41a583450dfe 0x10404d83e707d2)) (q (w 0xd1455b838e8aaf 0xe5c1cd83a50dfe 0x10404d86d393ae 0x3b4a2abc55707de) (w 0xbbc2d5874103d6 0xdfc033837d07d2 0xd1440886310dfe 0x241f3832d003a))) (q (q (w 0xd2c1a286ff0736 0x10404d855707ce 0x155c1f786d28aaf 0x1fb427480410136) (w 0x25742dd89d68083 0x2a47a0409b815a 0x2cec3c145578012 0xe6c42d87550ef2)) (q (w 0x740e68b070aae 0xd4a2abc22f0082 0x2b404d895d1766 0x26e0208557000e) (w 0x1d5c3c883f70f29 0x2adc361414b8296 0xe6c1d285bb0dfe 0x7404d86f50296)))) (q (q (q (w 0x1fb427487ed09f2 0x1d941ff86de8137 0x3d844fd86ea8297 0x52c4688ba1025e) (w 0x243421c89bd13ae 0x1aaa1fbc09f015e 0x26f44eb814b11a2 0xfdc00480ab0872)) (q (w 0x2c64026414b9de6 0x23b4686871501d6 0x1f8435886050cae 0xe6c37f83a5072e) (w 0x24057801d0872 0xe5c1cd86ff06d6 0x1fb400e809b0296 0x1b7a026c3cf0082))) (q (q (w 0x1c0204dc7570d2a 0xeea075c9d71e72 0x3aa0a5cd1d09ce 0x3ae0208009015a) (w 0x275c1f787fd0e81 0x144054801d0136 0x13402080eb00ae 0x1fb40a586fe8137)) (q (w 0x2a604d83a50736 0x2a402880591505 0x26c1cd83970082 0x179a04dc0411de6) (w 0x1fb437f870109d2 0x2a604d88110c62 0x2fc3f684e903f9 0x2a6054809b0082))))) (q (q (q (q (w 0xe6c37f83a50295 0x266a054c7ed0152 0x15c02880bf89d2 0x2a602087ed0152) (w 0x2419688cd13c1 0x3ae408863106fe 0x3ac03384e91861 0x1fb44eb83ef1612)) (q (w 0x26c37f804d0152 0x1bec78686f881d7 0x2a402080eb0156 0x1d02055c09b003a) (w 0x30c468e86fb040a 0x3ae2748375003a 0xfbc075805713f9 0x13a404d804113ae))) (q (q (w 0x1363f6804d0156 0xdac2748d1d1861 0xe5c1cd83a50dfe 0x2a404d87ed009a) (w 0x368a026c7ed09c6 0xacc24785070302 0x9e42c180f5061a 0x27a40328d371366)) (q (w 0xcc0128031101a 0x27ac53a80590012 0x1fb400e819f13a2 0x106229804d0082) (w 0x1043f684e907e1 0x1361fa8a8e8083 0x10204dc0571b89 0x10d437e4041879e)))) (q (q (q (w 0xebc57240a98e0e 0x13c438840ab8862 0x3ac2055c0ab01d7 0x381a0a5c4310816) (w 0x3a143878833025e 0x102c73686fb0296 0x32462b414b8862 0x34e437a840b0296)) (q (w 0x52e04f84310df2 0x149c0f483e112f5 0x7f605584ed08a6 0x52a144cb430511) (w 0xc6a0a5c71109ea 0x7f41f0800f002e 0x13b4229819f13a2 0x7f6055814b0e22))) (q (q (w 0x182c44489a31815 0x98c25e82970c0e 0x3a0c21f43bb8b26 0x1c221f8c431079f) (w 0xfd636c87070776 0xa8a1fbc4450861 0x338462981e3047e 0x1bec1098d891642)) (q (w 0x262c1f8870f07ea 0x13b427381fd16be 0x52c058871109ea 0x287a055c0ab0862) (w 0x1ec1d7838f07ba 0x213c055c4310156 0x26bc4ad8a1e8297 0xe3c1c980191df2)))))) (q (q (q (q (q (w 0x2ac0a5807b075e 0x62474f40ab8862 0x3dc30281e90bea 0x4bc2c98a33052e) (w 0x7f6171898a8297 0xffe2188db307d1 0x3a7c0c981b30189 0x16c42e485bd0bca)) (q (w 0x258c05080a30d52 0x1be4384825b1806 0x1024205870f0db2 0x2c28483ff07de) (w 0x25a050c7110862 0xfd204bc4310426 0x1c3c04b86fb1d56 0x2d7c4c583f10147))) (q (q (w 0x13b427387070142 0x13d437a80ab039a 0x1982050c4310e22 0x3162c98e47097a) (w 0x28638884f10141 0x28e218898b0145 0x1bea0c9c43f0861 0xacc1fa84911642)) (q (w 0x64c202840b163a 0x2d7c4c583f10e1e 0x13d427684e7152e 0xc050871109e2) (w 0x25ba050c0ab0862 0xe3c1c9833d058e 0x10c4050807b075e 0x1c02055c84f0143)))) (q (q (q (w 0xe4c16481b39c4a 0x284055807b075e 0x1f5c35d40a18862 0x102c62b843101c2) (w 0x1cc35d40ab8862 0x13b4383814b0fae 0x28438686d904ae 0x1c2437c86fb0dea)) (q (w 0x1bfc382871109ce 0x28438687050156 0x1bfc38884e70e12 0x31438740ab8df6) (w 0x1c4427880aa818b 0x20b47cc86788157 0x164c387847d04b6 0x4bc38287090e1a))) (q (q (w 0xa0c3ea81708297 0x40c0b180f50bb6 0xc5c2c6417181ee 0xa0c0938f76862f) (w 0x5c418b829f053a 0x21a40c982b305ae 0xe7c0a58e831d4e 0x28438680e50d76)) (q (w 0x4bc38284e70e12 0x114c4e287070dea 0x1c4421884ed09e2 0x290c1ed82c282e3) (w 0xfdc62b840912e2 0x34e436c89c502e2 0x13b427884530142 0x1be438884310156))))) (q (q (q (q (w 0x5c60558e6d0dfe 0x64c1f38361069d 0x96c60743f19d06 0x34e436c83f10e1e) (w 0x1c442768707000a 0x3121f8c70b0df2 0x112c1f880e300d2 0x1c24382870b08ee)) (q (w 0x1c1c050870d0df2 0x139c388843109da 0x5c438880ab0dea 0x20b2055c71109e2) (w 0xb643848705072e 0x1024203870f0566 0x39b469c89c507d2 0x124c383831908a6))) (q (q (w 0x10c410784ed09e2 0x7ac00980a10e1a 0x3c58b84e71aae 0x1c4400280ab0022) (w 0x1c3c205858e8027 0x95c12c84bb0db2 0x10c4616893d04a2 0x31423b8f9e818b)) (q (w 0x1c242768707025e 0x139c00986fb0df2 0x4400781e90312 0x1c3438886f50156) (w 0x4e38884f50142 0x10c2034c0e300d1 0xde433e40ab9e2e 0x1a5c2ad80c586ee)))) (q (q (q (w 0x1c3c48484bd1816 0x164c38588d70156 0x13c438284770e0e 0x5c6384870d0e22) (w 0x28425f8e6d1eb5 0x1c4421884f109ea 0x6247b943198026 0x1a042ae8c6103d6)) (q (w 0x11dc1288c0b0d2e 0x1e0c3c08c0f097a 0x5c43878d7b0efa 0x13d427883190156) (w 0x1c1c050870d0b26 0x2ae388801309ce 0xb0c21f80930791 0x29d41ee83e118ae))) (q (q (w 0x374c0cf89d1152e 0x1c4405080030862 0x39e435d41718026 0x1c1437d84310fae) (w 0x2843868e830e12 0x1c44273843116be 0x31403542c38156 0xc663878909097a)) (q (w 0x11dc38588d70586 0x28438687090e0a 0xb0e38884e70e0e 0xe5c19a8c551515) (w 0x1bec5af83cf06ef 0x1c4421880a10e1a 0x19d436386e286f3 0x1c3c60784bd04c6)))))))) (q (q (q (q (q (q (q (w 0x1e041bb83f706f2 0x2d7c161877d0f06 0x284386843102e2 0x1bec38884e70e0e) (w 0x374a0b8c4530156 0x13d40b843779b2e 0x19d20b8c71109e2 0x1df43c083790f0a)) (q (w 0x1c1c050870d0586 0x7ac05586fb09ce 0x4400789af1aae 0x4e38881710026) (w 0x4a055c9090189 0x1aa009c71109e2 0x13b4009406b897a 0x32469c40138e22))) (q (q (w 0xbd45a2858f10da 0xeb44c389710aa6 0x371c4c489d1074e 0x10c41a28dc91842) (w 0x4c03d80a10006 0xb8c621831a818b 0xb2461484f50566 0x4c03d800512d6)) (q (w 0x114c0628b1b0862 0xb0e605869682e3 0x2b9a1bcc9870861 0x261c5058393067a) (w 0x1c6c35d43cf8862 0x81c07343f18e12 0x8fc6ee455789ea 0x2c42ab84f71946)))) (q (q (q (w 0xc141d8844307d2 0xac44a58b45144e 0x2842188409079e 0x114c062801300f6) (w 0x20ac387455782e2 0x16c62c987090e0e 0x5943de849f0a29 0x11dc2c9882d1052)) (q (w 0x1a3c35686990bc2 0x245c3d945e59262 0x1a3c35685e50f5e 0x263457f45e59262) (w 0x822f3c5931b5e 0x264c3d540218b26 0x164c2f385e50f4e 0x7ac0c480210e1a))) (q (q (w 0xc6c4bd8d5703d2 0x314050837905c6 0x155c0b8822f08a6 0xe4c1cb8989065a) (w 0x13d4009807b0592 0x1c1c4848c6082e3 0x1a3c35685e58e16 0x6240f585e71262)) (q (w 0x13dc0838ca303ce 0x284386807b072e 0xf3c203843f0e0a 0x1ec218855702e2) (w 0x41e22980c50026 0x17920b8c3e10635 0x7942ec81891216 0xc1428382a102ce))))) (q (q (q (q (w 0x1c140718d3907d2 0x10c42038b090886 0x327407b8107079e 0x31458b80a10206) (w 0x4c002807b08a6 0x1bec10288e88aaf 0xec435d870d0aae 0x10c41e78407087e)) (q (w 0x114c0628b1701ee 0x4c050807b000a 0x135407a45578dea 0xab4150820f092e) (w 0x179461c8e3c8bcb 0x2e2a2f2c07b1b12 0x1c2c38786d904c6 0x141c18283e90162))) (q (q (w 0x65411681250242 0x101c58481e903ce 0x1aec37d82050862 0x2c406d45e78e1a) (w 0x141c073815302aa 0x37540ca84d500c6 0xac403d800503ca 0x8b40a28c8482ab)) (q (w 0x40c64e8155131e 0xc2ab85e50bce 0xe5c22980c50142 0x101c221843f0762) (w 0x10c4009807b079e 0x31608384e9020e 0x11cc272849903cd 0x2b94165834508ae)))) (q (q (q (w 0x1ec062810b159e 0x25e41e740c58026 0x1ada083c431068a 0x59a0aac43101c6) (w 0x55437d82050fba 0xe4c23b86bb072e 0x1c3437a80f71782 0x2c5c7b187050e12)) (q (w 0xf3c63789791a72 0x28400284310b26 0x4c03d80c5020e 0x133e2678b2a8933) (w 0x1ec0f28dd50486 0x133e09c84ce8aaf 0x12ec51383971051 0x79c12181eb1656))) (q (q (w 0x1796218859303d2 0xe5c0948c0d0ac1 0x3d41c981eb190a 0x3dc08180190aae) (w 0x1bd423b84cf0bca 0xb9c38287090e1a 0x164c24c83cf18de 0x31408380a10862)) (q (w 0x314277801300f6 0x31427580c509c6 0x2b9a062c84f0027 0x261c5058393067e) (w 0xa0c2a641078862 0x7ac10780f50b62 0x7a40f381970c06 0x1c14050870d08a6)))))) (q (q (q (q (q (w 0xb241c983971312 0xb9e21880c500f6 0xf3e7538b390b1d 0x26541e78a350e1d) (w 0x40c4bd8155060a 0x2624009845305ce 0x1ec08382ad0dea 0xfc437d4107818a)) (q (w 0x1c14050870d020e 0xe4c1cb84311782 0x13d4062807b0592 0x3bbc071822c820f) (w 0x2b6c43281030886 0xddc4d78ca31596 0xc0838dd3033e 0x2f044b584530142))) (q (q (w 0x144c483510592 0x4c0d98c290862 0x2962050c0c500f6 0x6ca062c2ad0996) (w 0x284009810789da 0x55627381b28143 0x6ca050c0a10026 0x28400982e789e2)) (q (w 0x25c40468c568027 0x2f1a050c4310782 0x1b640978257106a 0x38407286fb0df2) (w 0xfda1e0c4310b26 0x78c0c483c10142 0xf06009807f161a 0x23e047808b0889)))) (q (q (q (w 0x15cc21f84091a6d 0x3c408f84310142 0x23c1e0810f03be 0x4c21883f300fe) (w 0x114c38384f50dea 0x28669e86dc811f 0xac18d8c5f087d 0xf06177843107d2)) (q (w 0x4bc12d89011799 0x1c2437c86d9097a 0xfbc204840b0e1e 0x266c0c480090782) (w 0x164c37a87c707e6 0x1c1c27a80130862 0x13b4388808f08a6 0x349c159408f8e22))) (q (q (w 0x101c2028a43079f 0x76c7c383e30812 0x149c5a080130862 0x101c46643f1868a) (w 0x10c41f889690012 0xfc61a28b410026 0x261c20485731485 0x2dd44c883e7138a)) (q (w 0x1f6224cc3450862 0x100c2038405079e 0x126401980af07c6 0xfc460c81db0012) (w 0x10c45a0852713a2 0x23c21e7c3450026 0x7ac37d80a111a2 0x2882050cd271a0e))))) (q (q (q (q (w 0x148c29480a109de 0xfbc4b680af1b9a 0x1014159870f1c66 0x2417883e30812) (w 0x25e44c380130a6e 0xd1421883cf08a6 0x164c7d940a1811e 0xd141f184090e12)) (q (w 0x1c1438484770862 0x1c3451586530cde 0x28428c81db0ae2 0x1c1471982b50892) (w 0xf8c20282b30e12 0x4c29b800905e2 0x25e44c3838f0f82 0xd1421883cf08a6))) (q (q (w 0x83c62d408f811e 0xa401a8f730542 0x83c72040a181ce 0xc6c0738f730542) (w 0x19420e85810142 0x227c7538445087e 0x240d980770862 0x4c047884f00f2)) (q (w 0x270c6658a3e8143 0x2cd21f8c0e31a0e 0x57c07a84038922 0x136421580d3030a) (w 0x2cf401a8029132a 0x136420188168053 0x39c20d80d317a6 0x11141f880290636)))) (q (q (q (w 0x2845108a1f1662 0x149c53a8a850716 0x6cc03b84310a42 0x23c42780790012) (w 0xc32014c4530026 0xc6c29480230306 0x261c54282e50a3e 0x10c421f83970712)) (q (w 0x60e65385b48143 0x1c0438386f90dea 0x13b4628825107e3 0x146c07381b309ea) (w 0x261c15f8445071a 0x28420e841910ca 0x67c0ed8f6f0e1a 0x13b427a84530052))) (q (q (w 0x240d9870500ee 0x213c384801300f2 0x290a050c431011e 0x100e1d783a7150a) (w 0x114a24cc99d0e1d 0x38c4ce44cf820e 0x19d226cc6f50862 0x136437d820519aa)) (q (w 0x76c28d856f0e1a 0x13d42228029033e 0x1dc35d87090e0a 0x13b405084030e1e) (w 0x23c42781b30862 0x153624c86f48053 0xe3415f8bd309ea 0x100c276802913a2))))))) (q (q (q (q (q (q (w 0x28438481b30862 0x23c267808f109e 0xad43f4870c8053 0xe5c1d785290892) (w 0x14dc2918527072a 0x28621881a10692 0x1c0438381830df1 0x100e38d86fa8307)) (q (w 0x163412883f101ba 0x376384843110ca 0x106c2d881eb10bd 0x1c2421884d90886) (w 0x18c06e84030e1e 0x1f1c4cd81970a36 0x1aec18d84f50046 0xebc1d883850e1a))) (q (q (w 0xcfc15982e5072e 0x284004843112d6 0x213c01487050e12 0x10c2050c013011e) (w 0x1f1c2a643f19156 0x1c245e9801309ea 0x10c44b580a107e2 0x286047884f0052)) (q (w 0xdc545820f0df5 0x65c2a981e703d6 0x194c46980f7074e 0x14a41cb86930d1e) (w 0xebc3868395056a 0x149c28f8431071e 0x1c1438484ed0142 0x133c047884f0052)))) (q (q (q (w 0xd242934029811e 0xa40d940378342 0x52c36c4029811e 0x9b40a2408f8df2) (w 0x1c22050c8df049e 0x52e382870b11c6 0x1c3a0d0c8e30f05 0xf9c16d84090296)) (q (w 0x1c34028805507da 0xe5c19a898b00fe 0x213c218871116be 0x284669808e866b) (w 0x1bc35d840b1826 0x14402a83e70812 0xa4383884f0012 0x1c4427a86f50026))) (q (q (w 0x19d2047c70d0862 0x100e37d8205097a 0x1c24382870d011e 0x1024387806f0d76) (w 0x24028805507ce 0x4c383884f0862 0xfd405086fa811f 0x1c445af808f0146)) (q (w 0xa438383351826 0xf9c204870f0816 0x4c004805100aa 0x1c4427a884f0862) (w 0x52c23b80aa811f 0x1c3437f870b11ae 0x102416d870f0146 0x1fcc02b83e707da))))) (q (q (q (q (w 0x2d7c009899b14ca 0x213c21880290e22 0x28638387090e0a 0x11dc38588d70631) (w 0x13d405040ab8e1a 0x4c004808f0e22 0x29e2047c71109da 0x2d7c74188cd12aa)) (q (w 0x1c42784310e22 0x1c05a8c468143 0x2ae05587068633 0x2aa19ac4f51861) (w 0x2d7c05086ff0146 0xc6438487050862 0xa442782ef09ea 0x1c442768711011e))) (q (q (w 0x2860098008811f 0x2f7c60c82e312d1 0x10240508079068e 0x28e218808f0026) (w 0x1be40d58fb50cb5 0x94407a820f0e0e 0x16242c6896909ae 0x1bd44cd8a650fe6)) (q (w 0x4c27a8f7d03c2 0x1e44b588650052 0x11dc218808f0366 0x6ae38287090e1a) (w 0x1aec25d82050ce9 0x29941c783b11372 0x25ac432870509ea 0x1c3421881b300f2)))) (q (q (q (w 0x25ac1a0896883c3 0x6ac0f086fa8683 0x287c04787090052 0x2403c896b10ca) (w 0x4c21880a30366 0x84421840a3811e 0xad41968a1a8357 0x1f545158c330ab6)) (q (w 0x1a7c35286530d5a 0x78623b844b0b26 0xd02108ca1f0861 0x101c1bc43f585c6) (w 0xdac60c83f517be 0x10c40508079068e 0x100a050c08f0026 0x1c1400987f309b2))) (q (q (w 0x10fc1d886bb09ea 0x10c40d980790886 0xdae384808f0e1e 0x13d437a87f30931) (w 0x1c1c1b5841b0e12 0x4c0d984310682 0x24051808f00f2 0x2cfa1b5c0a10026)) (q (w 0xac41b5870d075e 0x2403c896b0682 0x10c405180a10366 0x28e04780290026) (w 0x28605180a1020d 0x6ac1f480b50669 0x1c00982ef0147 0x26e20d5c4310812)))))) (q (q (q (q (q (w 0x10241c38987168a 0x56c7ba43358862 0xcf44a584dd01e6 0xd06218840913c2) (w 0x10c42048335087d 0x23c2188409143e 0x3514073436b8052 0x2274080816f01ea)) (q (w 0x102422180130d86 0xec405a80af0862 0xba426b8a2707d2 0x10c420483411296) (w 0x4c1b58c19067a 0x23c01480a10356 0x23c2188409143e 0xa400980a28357))) (q (q (w 0x2841778007011e 0xcf624982d88147 0xd0614586730545 0x1ab446e89171035) (w 0x12f44b1869f0d4e 0x36b43dd436b8e1e 0xdae1b587a90f7e 0x1ec43d98df7122d)) (q (w 0x20f457f43f58f5e 0xdac3db8daf0f72 0x93c128818907ea 0x3bc10783410496) (w 0xb4073833d01e2 0xc6c196895b007a 0x261c22282bf071a 0xa421885930566)))) (q (q (q (w 0x23c03b83ef0142 0x7860f08ac486d7 0xf40738b21012d 0xfdc15f84910636) (w 0xdac1d782b3132e 0x28417781ab0052 0x28c2058405080e 0x25e04780770862)) (q (w 0x101404b896b0565 0x23c21880a3080e 0x28e17483e2812f 0xdae2188387130e) (w 0xfd6050808f0326 0xebc386852b0675 0x64c19dc431072e 0x4c1fa8c19065a))) (q (q (w 0x6ac3878709011e 0x1c1438380290e16 0x14ac0f043f5812e 0x15e433d8c3283c3) (w 0x353407343f78b26 0xcb403b83f70a52 0x2c7468a8c3b088a 0xacc4c3840b097a)) (q (w 0x1c342188405080e 0x1c2c1fa83ef03c2 0x6ac38787070052 0x25c04787050e12) (w 0x6ae265899e812f 0x10241f480311656 0x25c17880290862 0x10fa1fac08f0142))))) (q (q (q (q (w 0xf8c27786c306d6 0xbc4009843115ae 0x23c05080970052 0x15e47d286a68807) (w 0x83c1a044998b26 0xe2c19e80e701e2 0x2cac09d803107da 0x1c1422284990976)) (q (w 0x261c20583ef0e12 0x10c420284070566 0x1c15e8c3100ee 0x4c178840309de) (w 0xa4385870d0a56 0x28404b83f50e1e 0x84c7ac413b811e 0x12662c98a308683))) (q (q (w 0x1244222834101cd 0x30c403b813b163a 0x261c15984ef057a 0x100c20384050816) (w 0x4c218809707ea 0x284003808f0052 0x3df449f80dc812f 0x1c3403080e715ba)) (q (w 0x2ec0a186bb072e 0x1c6c37d80e3040e 0x1aec26b830b0886 0xe9c1d689871372) (w 0x1c01483970762 0x13d438487050142 0x1c34218808f0366 0x2ee218843f012e)))) (q (q (q (w 0x2ea06ec3ad16d1 0x25c0d980dd10ca 0x2ee2188029011e 0x8c4da84db0619) (w 0x1752011c02b005a 0x1954128823f1112 0x3dc4fa88d30546 0x266c2d881eb03ce)) (q (w 0x8c18d82b50712 0x1c6c37d80e309b2 0x1aec17284f50886 0x164c1cb83b1130e) (w 0x23c01480130862 0x1c240d987050142 0x2ec387870d0e0e 0x782011c193012e))) (q (q (w 0x2ec011870f07de 0x1c24382808f0e1a 0x8e38380290e16 0xebc50e83f11b7d) (w 0x23c0d980dd0046 0x13b401480970862 0x271a011c0970366 0x26e4079815b127e)) (q (w 0x2f7426e40298812 0x2d7c20489b90052 0x139c011408f8862 0x306a050c711012f) (w 0x2d41f440bb80f2 0x261c618813b85d2 0x24218843f06d6 0xf3c27480130176))))))))) (q (q (q (q (q (q (q (q (w 0x25c0d98023196a 0x301c35441938142 0x1b6437c825b0afa 0x138c38384e90b26) (w 0xf3c385870f0a56 0x2840d98023196a 0x20f46304207812e 0x93c125818904a2)) (q (w 0x232407342bd8b26 0x123c4ab85070302 0x944124819501ea 0x30cc356869f0bfe) (w 0x4dc1f684df065a 0x81c05a82bd006a 0x111458f870d0a56 0x102c38789870566))) (q (q (w 0xfbc2048407080a 0x1c1c1e7870b0326 0x8c27184e9196a 0x2ec00487050862) (w 0x4c04b80a10366 0x2a62011c4f10027 0x25e22b8009139a 0x4ec00483471289)) (q (w 0x8e0118b1a8143 0x4a051c0a313c1 0xf8a009c02309ca 0x1bda011c9e105e2) (w 0x3dc23940bb8026 0x37745b6418188ea 0x2c6a0c9c0e704e2 0x241437a420789ca)))) (q (q (q (w 0xb6c00584ab09d2 0xcb437c83e30142 0x30cc0c5818d031e 0x238435680fb18c2) (w 0x14ac2af868f0ca6 0xe5c2c98b090e1e 0xec435d81f9130e 0x10c450f870d087e)) (q (w 0x1c1c22580bb0e22 0xaaa050c7050e16 0xcec471831106b2 0x261c17c837503c2) (w 0x194c2308a2b001a 0x7e41cb89310d1e 0x1c4421883b10d76 0x1c1c22584770176))) (q (q (w 0xc4c29640fb8e16 0x12ec19684a51866 0x1c3c19a894b19ce 0x118415a800d01f6) (w 0x194c47086ad1456 0x1c2423b89310d1e 0x1c2c383844b0142 0xbe41d3839706ea)) (q (w 0xec435d81f9130e 0x10c450f870d087e 0x81c38280bb0e22 0x1a5c46e847c801b) (w 0x2d9c27187091262 0x7e41038705001a 0xec41d383ad0d76 0x2ec2c9843f072e))))) (q (q (q (q (w 0x1c442188a1f0e1a 0xf9c0118dee801b 0x10c4505838f12f2 0x319c35d40238e22) (w 0x2ec21881f903ea 0x3ee03381d28143 0xde20c5c2e3130d 0x338c62e42ab85c6)) (q (w 0x182c491888911ba 0x96448e88330c0e 0x259c47542bd845e 0xaf439d87ab0e4a) (w 0x1bec18689150976 0x8bc05b80e3018e 0x110c04f80130b26 0x1ac39840c78862))) (q (q (w 0x185a035c7331b6a 0x14ac349868f0ca6 0x1c1407e870b0e0a 0x13c4009870900d6) (w 0x31c010870d0e1e 0xc6c27a802b06f2 0x2f7c1f183e9070a 0x13c41d883970556)) (q (w 0x342738431143e 0x1c7c33f87348043 0x1ae3d287ad0f6a 0x14a403583170e09) (w 0x8bc05b80c9138e 0x64a035c4310026 0x1c3403586f90162 0xc6c27a802b028a)))) (q (q (q (w 0x2f7c1f183e9070a 0x26e4221818b0976 0x287c27880210052 0x139c21883b1072e) (w 0x8600684ed001a 0xf9c1c7805119b5 0x8421f40298026 0x2ac0d040218862)) (q (w 0x139c38484f10e0a 0x2d7c4c5870d072e 0x10c401087070e1e 0x1ae1f182db001a) (w 0xb6c27884e70295 0xe5c035836115de 0x345af898b0e1a 0x84383870f0862))) (q (q (w 0x347338b5a80d7 0x1ac273808e8157 0x10c45af898b0156 0x10c421f800d0042) (w 0x861778318801b 0x1a4a035c00d02a9 0x11dc25e852b0586 0x285438587050e12)) (q (w 0x6cc218806b09e2 0x41c00687070e1a 0x10c450f800d0e1e 0x1bd2035c00d109e) (w 0x118407e808f89ea 0x24c423b868f0ca6 0x1c1422584e70e12 0x110c1cb80a109e2)))))) (q (q (q (q (q (w 0x2ec0d9870b087e 0x3438687070862 0x344278431143e 0xe9c1d68b668157) (w 0x2ac2188a1f087e 0x36006884f00d6 0x74c00480671535 0x14a4291818900ae)) (q (w 0x19942f987d50abe 0x7e41cb85930cd2 0x2ec21883b10d76 0x2ae272870880d7) (w 0xcc16d806b0c6a 0x341a283e707c6 0xe3c038800880d7 0x114c0358dc90052))) (q (q (w 0x27841588a430892 0xcc383870d0e1e 0x341a283e707c6 0x1ae0c5843e8053) (w 0xd141f184310052 0x31e0758029801a 0x1c14273882d0e11 0x10c422180a1018e)) (q (w 0x1c3c38687070e22 0x10c421f83970052 0x31e09784aa8053 0x17c22486f90dea) (w 0x1bec60f88e11522 0x157c43a89cf0d1e 0x28429482510192 0x110c2c4858f072e)))) (q (q (q (w 0x1c344f08b45087e 0x10c401485930e0e 0xf9c1f1803305b6 0xf8c035800d068a) (w 0xa6218800d068a 0xa4035c4e70e21 0x1c144c186f48297 0x2ec38884f109ea)) (q (w 0x1bfa0c5c7090142 0x52c0c541939d96 0x10c4221843f072e 0x273a014c0290e1a) (w 0xc1e040c98192 0x52e01482110e22 0x224c1288145048d 0x15b4294851b0af6))) (q (q (w 0x222432b846308ea 0x2dc0b385d90bb6 0x3f4218859301c6 0x1c1c25e80bb0dea) (w 0x377c2bd418b83d6 0x129c294851b0252 0x13f423a845b0ada 0x1f6c4a888890cde)) (q (w 0x2dc0c581670bb2 0x7ac0f986fb01c6 0x1bd407e84310b26 0x1c2425e86bb0176) (w 0x1bd407e88c10e0e 0x3a120c5c0bb0326 0x62c387889f0192 0x13d438284530296))))) (q (q (q (q (w 0x2f7c1f184e709e2 0x10fc1ff81fd0786 0x34108871118ae 0x8a014c4310052) (w 0xd143fd8979130e 0x36014800d0862 0xa400684ed0e21 0x58a011c2e7001b)) (q (w 0x3f42308ce3093e 0x194c46e84f50dea 0x1a6434786970bc2 0x8c382893108ee) (w 0x1c1c0d984e70e12 0xec435d81f9072e 0x213c2188a1f0e1a 0x10c421f800d0176))) (q (q (w 0x3600681b309da 0x121c25e83f70e09 0x15cc384832d0a52 0x1c3458f8d270ade) (w 0xfbc21884450142 0x7ac387870b001a 0x7540c0855c8047 0x1aa435285f30faa)) (q (w 0x1c241c98ac500ce 0xfbc2c984e5058a 0x14ac38380bb001a 0x3f437a40298e1e) (w 0x19c15a892b09d2 0x261c05d8977071a 0x1c14218800d080e 0x13a440986f48193)))) (q (q (q (w 0xcb461986850bc2 0xfbc0f087090192 0x1024387852b0176 0x1c14225800d0862) (w 0xacc20480290e0e 0x342038987080a 0x1ffc70840298862 0x30f465486f9031a)) (q (w 0xfdc294856f0116 0xd1c1ee80670896 0x30ec25e8705065a 0x265c38484871a2a) (w 0x1114014870d163e 0x2ec38583ef0026 0x1c1c01184570e1e 0x101c4c384050566))) (q (q (w 0x8e00684310812 0x3f40c685eb03ad 0x13bc12486f50df2 0x30ec0e0870500ce) (w 0x14a45998551090e 0x15bc2b9832d07ba 0x1114050870d1a4e 0x261c05d870b0812)) (q (w 0x3420284070566 0xa60f580230862 0x3f40ea861d11a5 0x17cc32984ef0dea) (w 0x11dc2ae86990d1e 0x13ac38284e30e12 0x101c4c380bb0b26 0x1c3c29580290046))))))) (q (q (q (q (q (q (w 0x1c2c00684310812 0x52e40080ba8193 0x4a425c84bb1349 0x17bc439886f0296) (w 0x13bc37a80fd03aa 0x1c1422a83db00ce 0x1c242438d151876 0x3243868b1f132e)) (q (w 0x102438780bb07de 0x101420382b3130e 0xa40118431001a 0x1cc40f087328047) (w 0x7d439a873b0e6e 0x3c03e80e50df6 0xe341a383db0636 0x13b415982bf12d6))) (q (q (w 0x139c1bc844509e2 0x101c20483ef0026 0x8c218800d080a 0x1b6c1dd87328053) (w 0x4c39a873b0e72 0x98c71788a08193 0x164c3df86f10e46 0x20dc3a4414b8026)) (q (w 0x126425e87af0dd6 0x2ccc12589150e1e 0x3240a5856f0a52 0x1f3c37d82d908ea) (w 0xc6c007807d01ca 0xf6c1ee84f109ea 0x13b41c6832d068e 0x139c15982bf12d6)))) (q (q (q (w 0x102c20483ef0026 0x10144c284450046 0x326218800d080e 0x32014c1eb0052) (w 0x20720a5c4311a5a 0x18140d487db049e 0x1554249829901e2 0x1f3c37d80c905b2)) (q (w 0x3c03e80e50116 0xf6c1ee84f50636 0xafc4b5838d068e 0x139c27884ed0566) (w 0x101420380130b26 0x8c0a584450052 0x336a011c431001a 0x290c0298d270116))) (q (q (w 0x261c4bb8013183e 0x101c15984091606 0x10c40068345080a 0x3260118cb50053) (w 0x1a3c0e989ed0ab9 0x28ac32d86530be6 0x2ec2c980a108ee 0x3f402f86f48297)) (q (w 0x1c3469381eb1256 0x112406487090296 0x25dc0338b030052 0xb1438282b50176) (w 0x101c15989870f82 0xd14218800d080a 0xa603580238046 0x202a035c02301d5))))) (q (q (q (q (w 0x11dc27a86f501fa 0x1c1c25e806b0e0a 0x102438780bb0b26 0x1c342188711001a) (w 0x13b401180290e12 0x2e0a014c0230e22 0x175c4d2406b8582 0x12f427a86f501fa)) (q (w 0xfbc38384e70e12 0x1c14204870f0176 0xacc014898b00d6 0x10c40068405080e) (w 0x1c4427680230e22 0xa60aa80238046 0x1c2427881e10e09 0x1c341f787070052))) (q (q (w 0x374432870f0e16 0x10c4006884f0366 0x8c083406b8046 0xafc432406b80d6) (w 0x3762c986908193 0x14a4290818919dd 0xfbc2c980a101ba 0x1c3423b806b001a)) (q (w 0x1c2425e80bb01fa 0x1aec0fc882880d7 0x1ac22283970762 0x213c2188593097a) (w 0x1c3438484770176 0x16dc35d406b8046 0x181474086fb10c6 0x19c05081d510e6)))) (q (q (q (w 0x21941d6896b088a 0x1bd407e806b0e1e 0x13c427a870508a6 0x3421880290e12) (w 0x213c38680bb0366 0x6cc27680230e0e 0x36f42f440298046 0x178440980ba80d7)) (q (w 0x12f429485790d52 0x1c242f487050dea 0x1c1c27384f109ea 0xebc0d983ef0b26) (w 0x21943878029109e 0x13b40118431001a 0x332a050c0230366 0x2ee070808b0ba6))) (q (q (w 0x37618d84ed05ed 0x2ec03e8003001e 0xafc5b48b8d12d6 0x4c22280a1055a) (w 0xa41d781b3001a 0x36011884f0862 0x2082009cbc30e69 0xd0c4f0402381fa)) (q (w 0x3b9411c40298562 0x3ae13189628143 0x15bc4e585b90a41 0x2a0419f8a44820f) (w 0xdbc292414b875e 0x146c0ae415586c6 0x62e4b387288303 0x6862cf85970f71)))))) (q (q (q (q (q (w 0x1ecc3bb84350f29 0x7867c687948367 0x18fa108cf890f19 0x166453f42ab94be) (w 0x1c1c36c8709097a 0xaf600687010dfa 0xb062cb85990f6d 0x1c0437e89db0e0d)) (q (w 0x1e7a173c32d0587 0x2042185c72f1cee 0x31cc3c44313801a 0xcd600689fe862f) (w 0x3416f8ca71721 0x165c12d8ba08677 0x1dd43708ee5025e 0xd06006876f0eee))) (q (q (w 0x34052825b1721 0x1b6c0fc8b9686b3 0xdae00686f10d72 0x1a821acc2df06b1) (w 0xb043c786e5097a 0x8cc4b14379801a 0x18f434f84a9086a 0x38d440887e1128e)) (q (w 0x8ce00684bd0b32 0x37ea1c2c3210e89 0xcea1d3c00d1dc6 0xeee383833b825e) (w 0x16f438388e50db1 0x286419683d50c7e 0xfbc6658ca709ca 0x1c0400684e90dea)))) (q (q (q (w 0x1bea1e0c4e30e1e 0x38c3878707101e 0xf3e27484450dea 0xf3a1f8c87b1519) (w 0x2bda1e0c3c109c6 0xabc21143cf801a 0x2a1c1e843f5855a 0xb7c0978e9f0956)) (q (w 0x3447088530bea 0xffe19689da87ef 0x3342201c2df1721 0x34716440582fe) (w 0x181c2fa83f08863 0xf046c643f18c0a 0x29cc5518f068783 0x123459a445582fa))) (q (q (w 0x1bac16f823288b7 0x342df42338dda 0x96c05283a688c7 0x11f61908788874f) (w 0x27dc30788890865 0x3412c83ef0b2a 0xb043b887530eea 0x127e1e087088933)) (q (w 0x14cc37d8af50985 0xfbc2bf857d0a6a 0x27dc44485950c1e 0x96437d44a9801a) (w 0xb0424f84a90987 0xf0424c8c930782 0x247400683f08933 0xfbc1d386d887e3))))) (q (q (q (q (w 0x692254c3c10582 0x1bbc25444cb8692 0x12661e08c650932 0x12a600687cd0ed5) (w 0x1c02267c0e50889 0x33dc2b544998932 0x208a26bc4170836 0x15bc37d84d983d6)) (q (w 0x1654307857d0a52 0x130c00689f71112 0x15ba261c49907de 0x3cbc20144d989b2) (w 0x100e006822f0f5a 0x13662be852909b1 0x349c29380530cd9 0x21742f444db871e))) (q (q (w 0xfbc6658ca7148a 0x16743af4525801a 0xf04261852d8b32 0x153600687e08987) (w 0x1bbc1e084eb0579 0x11a428f42bd8986 0x335438445518ad6 0xf0415e8c648aaf)) (q (w 0x148410e84ca857b 0x156e52e856f0a3e 0x14922b8c0e31d25 0xf0424c82bd1802) (w 0x334215ec4c30dde 0x319224cc2230bda 0x127a15ec3c1057a 0xe3215ec2bd0b32)))) (q (q (q (w 0xf04664449f8aa2 0x13ac3d942bd857a 0x13cc08644c393b6 0xc843d0410d8ae6) (w 0xf0415e8f328a4b 0xf060d087be857b 0x164e45383a70dbd 0x164c12c8ca707e1)) (q (w 0x18521f8c3af114e 0x1e4c3648757040a 0x229c1d883ef07e2 0x367c00682bd075e) (w 0xe9c11943f1857a 0xde2119c4e50582 0xd04119878d09ca 0x1bd41d783ef09d6))) (q (q (w 0xe9a119c2bd09e6 0x1da43ba86e10b2e 0x1bac2608f8e8683 0x13a42718a610dea) (w 0x157c37685350a66 0x254434781f908ee 0x1ba435c86db06d6 0xe9c4fb87e10de2)) (q (w 0x1ec21b5c00d003a 0x138c49186f106b2 0xdac160859709d2 0x1e321a0c341045e) (w 0x1e3c43084e30982 0x23d429a853308f6 0x7e45e6857d0ac2 0x1f8439688890d1e)))))))) (q (q (q (q (w 0x165c12d801d13ee 0x1e4c36486e50f16 0x261c11982f90682 0xebc1d883f11b3e) (w 0x3415e839707de 0x1d5c1cb8b2e8467 0xdae7cb879a8683 0x1c1a1bcc00d13ad)) (q (w 0x166c7bf43f1957e 0x3415e82330e06 0x11ee16f86348467 0x201a260c59b06f1) (w 0xa54302860912be 0xfbc46885a3040a 0x340f086f30f2a 0x62463582a48a67))) (q (q (w 0x8e411d844904a2 0x13a437a8f610956 0x14d63d981e1045e 0x251c29a81a113ed) (w 0x18fc31d86370b7a 0x1ddc3d981b305be 0x340f087bf0f2a 0x23d40fc873a8367)) (q (w 0x1eac0d087b9003a 0x1d940d984eb09c6 0x367c3df86d70a66 0xfbc1d783b1087a) (w 0x3411982bd072e 0x6ce1ff8a428343 0x68611981a1191d 0x78665384350e0d)))) (q (q (q (w 0x1bf44fb86370e02 0x340d0841d07de 0x27dc31b81e08467 0xaf638081e1801a) (w 0xffe3a985a30ee9 0x14ce3c985a30ead 0x14d64598e450ebd 0x8ca2b0c2c70769)) (q (w 0x2f1414c42339152 0x62c50387288b27 0x27c436745b1801a 0x276c32387990f62) (w 0x1b822dbc00d1022 0x343b587531a5e 0x29412b8b908b73 0x1e643738e23025e))) (q (w 0x10bc37045bf801a 0x2432217c76b0ed2 0x1bf419187590b7e 0x16fe1198cab07de) (w 0xc5c2dc88bd03c1 0x78611983ef0b7e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(6,95),(9,131955221250102),(13,32340684347767820887728146),(14,1116998822741934174),(16,8929210537655454359691),(17,93696215596106098189680687),(20,8966171583096624423118),(27,1094498968694874259),(32,614087779472288341232139903070),(33,6937420966373282454330931436748870),(36,1013428676367556761),(38,532359556333878552956364349466),(46,693273021172001792512934199306),(47,1859759),(50,136355885326525),(52,139103321989277),(53,623997044361407791259945992392),(64,117659959230615),(65,9187568539678377894089),(67,1080983222009995329),(71,1695790),(75,70730536237648054674604166),(77,133605830647955),(80,777492238729148972721857060906),(81,8634067138824709456011),(83,8633778838071021232156),(84,12766200854575686836250),(85,1892464),(93,41377150551479012773752150068397547671),(94,105558351282222),(95,8892366572059559641222),(98,1139544861915750605),(99,13355924648406880313391),(100,9335065932723656450247),(106,121508719665298),(110,8043712773423704948874),(117,114852565058373786924490781),(118,222104838832168),(125,1396198901371297842),(127,990912320115400731),(131,616567893005251421378190950552),(134,75264192600716640591208646),(137,465521978842596042451436535976),(150,139104932995244),(153,9298276037814033317982),(157,990912328303599755),(164,37478951172067865624117276),(165,616567590700005037278085365960),(170,1094498969097773234),(174,9187577560622870315190),(181,842272098110234792),(184,8080624277618901082254),(192,75264598447100660375011507),(193,8634058113479887781935),(194,131954281685166),(195,3837386685927263756335),(197,9150449851754151936057),(201,117657945169943),(208,76171292748756839694975035),(213,9335119983616437485783),(214,1589841045326667801),(216,114852565094406981922807837),(217,41875712506513726834234108301695213647),(219,2596455474971368998528150712074328),(220,7707632599821051413454918989324364),(227,11179690730671198224406),(236,465521978879489530049099808910),(238,626472924366146514227314466984),(240,41210997074288818996771518285278838843),(254,9187491979034602627275),(255,842273747645841542),(259,1892558),(261,1094492919233421465),(264,940906974040123966614305194044),(269,1085491218207965337),(276,616567892008974100318041473176),(280,60487216347533177735584826015986638892),(281,41210997074290028033285113104335110203),(290,869295345544462493),(302,15089729419808250069021),(308,66497856896835771717288075),(324,76473561092630749182853276),(341,1562799652259209242),(350,70730203930503860873453627),(352,136355549028477),(353,8634058124473125273682),(358,977398780709625990),(361,74962366942651357987012755),(371,8634058127227139129436),(374,5111781311830436381587432015020166),(377,73148720008353628869181578),(378,8634062630277010899082),(389,9150593966938469941313),(393,3506304),(396,8929210537655118815371),(399,76473524077542662844252320),(404,8486484144393913065499),(407,846778493180615152768106184710),(410,2842752),(413,386269634417324117662334672943),(414,74962256289209064458076328),(416,547235391828058751246457847868),(426,119853948723275),(428,309517351981630540618521722909),(430,123158255870139),(431,1139543762806513837),(435,1035937327380496551),(437,8855491120847081283680),(443,76171477315281164759916679),(444,70375254491224),(450,1008908578696323130),(460,1837521980254511180),(464,111829881547431942942285874),(467,73446966471072129072193565),(468,136903762043084),(474,968386083359498375),(477,579403089887133719753988202543),(478,136903761952921),(480,1135043461646393468),(482,38689574254271261716135983),(487,8389140539),(495,8154375214670621786268),(498,111230326070596813047300186),(501,8670960626972128403595),(504,104580716896280868297523279),(505,8966153571994233585811),(506,1135030266232520905),(507,8377236837509392865375709563412527),(510,222659494027357),(511,1117005970171502670),(512,136349643120727),(513,39881586234721108129432972288642637850),(514,1121528811319795872),(518,8486331036855090684078),(531,1135030266232520860),(532,131953072922670),(535,856722215075089812891990868027),(536,576517380843626538),(537,940931148534689195368192155708),(538,12765628834750780792858),(539,76171513983568989845381297),(552,9335174031210683621558),(554,9187573055922455978161),(557,1121528812863414441),(561,2596457948433337581060219975884860),(568,8523418197380820164758),(573,109412398870107956041179215),(574,1008926170882457679),(575,4427691511729749327912),(576,891425031574052344718489354278),(578,1085494518286573769),(587,9150670557825929183400),(588,1121515067424448672),(591,75264635376620353927962834),(596,7140022271288687783893649492508750),(601,130305953980587),(603,1657456612858495080),(607,5111781311830584149200305441398958),(608,68725987049560),(609,623991599988839383191079501903),(610,8855306451275415355552),(611,37480832969660159670714408),(613,73450176591902205642440883),(615,123709555220633),(619,75264635322573860200186013),(620,63144820787416098778774548763889860667),(621,616567590146562182669951115450),(623,1135037413930541228),(624,131953878229050),(642,139104932995265),(645,63145348290971402350547985950191345693),(658,1135030259722100815),(662,131954281291901),(663,6937183316948720518830955654995990),(665,1117012567241269338),(666,136355549544577),(667,1094493471136735379),(668,1139544311555875029),(669,921139219441970303187357696050),(678,3383424),(680,75264635376620353927921863),(683,131957099831405),(685,616567893005251421379734544570),(688,968386083560824967),(696,136904298733725),(712,76473708738656327737770163),(713,11807033199947460640833),(714,28992077918),(725,8486466157489234174016),(726,75263602093181567148851260),(727,213308745809960),(728,614076294640189578897028169750),(729,224853617901608),(730,481918149437284378),(731,5030617005349454108236548542185551),(733,945856535182712921),(734,3547451),(738,1080966171660509242),(739,111834567592453638510764082),(740,3547421),(741,216057524879400),(742,220455571390504),(743,3187043),(744,4722888963654916227154),(745,1139547611231617208),(750,576512432504389670),(751,2744623),(752,3547439),(753,3186995),(756,9187577558973267247304),(761,3547447),(762,3383611),(763,119857236893723),(764,34760233245086644238106650),(766,2842939),(768,136904298954956),(769,136355885244595),(775,3547457),(776,27179778124),(777,378344151349018630),(780,27381104716),(781,139101174472872),(783,60147527928094857838059594),(784,3514703),(785,1687665),(786,22750593100),(787,68725987041368),(788,76473524289237686672859340),(790,1396217599444312114),(792,3514711),(794,13356005721448725102666),(795,3416411),(796,3039579),(798,3514715),(800,123709555318987),(802,316949224343182218854402818104),(803,3514721),(804,986403780672577675),(806,11585118278274758623261),(808,37783396502000237560561704),(809,3383655),(811,3449191),(812,1914089222441615402),(817,486447588594638895),(819,32342381650910976496230442),(822,837771247530205330),(824,72542670448849852262834336),(827,576510785384693830),(836,1094478076094660755),(838,1099011915446534354),(845,1914100217960824936),(846,11622025295916583190588),(849,9003105606939157643476),(853,70375052943420),(855,4722929496601989464156),(856,28186771550),(857,28455207006),(858,72842503516234865525325911),(862,9334921796641973665952),(874,1117015867252736089),(887,123709555220637),(908,131956429144110),(928,626464155521392693811075358776),(957,8892199938872944361518),(992,1094495120471548102),(993,2029367053930761338902),(994,2941231),(995,73450729886136376067539078),(997,68725785501725),(998,7140022271288023457899419850752092),(999,95668988403846),(1001,102816283074587),(1002,3449209),(1007,1925166),(1008,27717009502),(1009,38690090808156164995727385),(1010,4722911482202540408888),(1011,23690477662),(1013,131956831207521),(1014,1966177),(1015,3481959),(1016,69521167570066619963170950),(1018,132504036917312),(1019,4464634545523806421080),(1020,2629935),(1024,1360143716006092842),(1025,103366642720795),(1026,1360190454108643355),(1027,68626344792006845190309010120823250970),(1030,1094478076094898346),(1032,28723642462),(1033,166033168457775),(1034,133605831188693),(1036,166033436925999),(1038,166041960792238),(1039,1094477525801844870),(1042,1135043461982617785),(1043,13577380165530571079721),(1047,837771247731761298),(1048,139104596893867),(1052,106115288629401),(1053,123708548317337),(1055,11843386209406458495064),(1056,3481935),(1057,1085473625350676640),(1058,4908912642396202648349303235002568),(1059,15033958529),(1060,3449143),(1061,11843386224801097678908),(1062,209465555558460),(1064,707150362641645626),(1065,3383643),(1066,3416379),(1067,138553499058305),(1068,58337607614445821954859142),(1069,102814874558598),(1071,76169447916704787734986908),(1073,139103321989273),(1074,139103322218696),(1075,990912328437964954),(1076,1139531116141191322),(1077,100063276130355),(1078,139103322202272),(1079,3481903),(1080,4722659249834531610662),(1081,3383607),(1082,4464634531777360658488),(1083,1445686270402904086),(1084,1878064824006098994),(1086,3449175),(1087,316949224343168704206558650393),(1089,29058523174),(1090,23018725414),(1091,139103053766856),(1092,3416445),(1093,9187573042176412975271),(1094,9150593972441799458873),(1095,106114953126063),(1096,9334921794992907550880),(1097,869297544769192109),(1098,1139516821147631770),(1099,846779546229424262),(1100,3579091739248066830396),(1101,842269349062525062),(1103,1139547611231699122),(1105,2842967),(1106,16912490617),(1107,136352327803005),(1108,16644571265),(1109,139103322177736),(1110,9335174030110500782264),(1111,1117010363989803073),(1112,1139547611231748312),(1114,626471110608410154864590667915),(1115,138555109933185),(1116,16644833409),(1117,136355549806721),(1118,136354475802753),(1119,1544791853705510950),(1120,252231818856939542),(1121,1121520015226888345),(1122,1085473624679514269),(1123,1139543209829310624),(1125,15100805213),(1126,990912328639307915),(1127,8929260079443331440723),(1128,1134992872366907451),(1129,13208413754460270542886),(1130,128650578813027),(1131,133056611278947),(1132,8634085096041432768608),(1133,869297544702107818),(1134,3481969),(1139,1116994424628682904),(1142,3449203),(1143,1094495670428688586),(1145,8486484158686758821927),(1146,38690090848697360352739384),(1147,102816753819802),(1148,98967926169768),(1149,2066283061725920313382),(1150,34760565381055563587575855),(1151,8633918497494601515146),(1153,76473561110659443088392348),(1154,32340684347767820887670790),(1155,13872496542762679066649),(1156,138555109056627),(1157,3416435),(1158,1974318),(1159,1360145915297783846),(1160,1441222257891876893),(1161,576496490458243114),(1164,11437445227251558137903),(1165,2580783),(1166,175930249584699),(1167,4612231017210325770269),(1168,1116976274834137143),(1169,9150639005139001606187),(1170,11585073224686030372890),(1171,108202661326189092844003375),(1172,3121467),(1174,9335174020763376689248),(1175,131956429406286),(1177,139102985822269),(1179,9187460452737296728210),(1180,105561236906039),(1181,1139531116342493384),(1184,139102986346675),(1185,9335174031210683580598),(1187,3481963),(1188,139104060407989),(1190,11585073225236054728730),(1191,109411771653779054783848495),(1192,3416427),(1193,139104060145781),(1194,1103514963975757970),(1195,1085473625686335657),(1200,1139544860908855483),(1201,14020088508102268911676),(1202,123709823819987),(1205,1013428127551529110),(1208,1013431426891849928),(1209,7084252354570109820987),(1210,118211594215559),(1211,995413729243398294),(1212,1058469622188753101),(1213,113813010833543),(1214,972895728220422279),(1215,972895731106144403),(1216,1013430327178846411),(1219,123709622509772),(1221,136904298930380),(1223,1116998273120706712),(1224,120410617782426),(1226,121510196502728),(1228,123709890977992),(1229,8486326530506415587462),(1231,123709823836364),(1232,9334894775043940892811),(1235,136903694680169),(1236,106115020226720),(1237,74960522106096258303393944),(1238,131956025802831),(1239,1094477526070509718),(1240,1094477526070542490),(1241,9335146978823103701131),(1242,869297544030929050),(1243,106115221528736),(1244,9335169527061367455961),(1245,15034073201),(1247,1121530462131003561),(1248,9039899997201130422428),(1249,1121502422369714342),(1251,1139544861244612796),(1252,1121530462063894697),(1253,136905573990569),(1254,118209782145162),(1256,1094498968359362743),(1257,123709555384477),(1258,6936818045462168944774),(1259,576514084926357592),(1260,4722789871818260496410),(1261,4722848418613416312911),(1262,563003285842837578),(1263,1121520016703504534),(1264,8634067138824709456076),(1265,76473708734137883092770989),(1266,11806492703664504242205),(1267,869297544769020057),(1268,134702725243050),(1269,1099011914909311159),(1271,8966176068551893532811),(1274,1035925232752582790),(1275,27918336094),(1276,25569525854),(1280,8966176068551625236614),(1282,4722789853673566847002),(1283,4722789852024635015190),(1284,38690090763120168722120729),(1285,118761685926023),(1286,13355929156955920621615),(1287,1049444827861950624),(1288,1013416031648415897),(1289,1139544862318485692),(1290,15101296729),(1291,3947873480190435123238),(1292,8486475169637500305608),(1294,75264635363109005894017224),(1295,136904298954967),(1296,623996742240588306150480822446),(1297,8486331036855090659496),(1299,130307229155533),(1300,1067476821242183880),(1301,13208413754460270772294),(1302,869295345343209638),(1303,102814740209692),(1306,72544183234991230370684975),(1307,1121530463808970968),(1308,1139547611231781084),(1309,75264598406563314047271062),(1310,972895731106103367),(1312,896342341883292443312474710090),(1313,9298276039463033012434),(1314,75264118786712700272099528),(1315,1121528814004240556),(1316,1121530461929537689),(1317,69521536631065378811396296),(1318,7121285486199667286183),(1319,1085473625149415592),(1320,15100805209),(1321,12765845008632473411666),(1322,8523368657785053659340),(1323,1049444828667314345),(1325,1441214007528054809),(1326,1121530462130938039),(1329,8633923006042299809964),(1331,981878737481195666),(1332,65893393987040003142942866),(1334,138553095626845),(1335,3793251341227086400811801053454418),(1336,1085473625149415596),(1337,132504104632497),(1338,133605831123122),(1339,24361566302),(1340,9335151511563212128460),(1341,1842040971433844776),(1342,1504311683257589834),(1346,119861331779735),(1348,70375052943416),(1350,69290938346567771454956415572857290778),(1352,1139540462862344379),(1355,73450877460088965743984778),(1358,4722929496601049923644),(1359,1950129011758170168),(1360,9335169527061367193780),(1361,136902151184556),(1362,9150404786067171975228),(1364,1139531665762648237),(1365,6775072554536879025069517389029418),(1367,284758853980834210783664201807),(1368,1085473625619144864),(1369,76473745650166570851860680),(1370,9335174027361318961352),(1372,103366642786331),(1373,1139531116342124698),(1374,1094495120403849351),(1376,139103053611165),(1377,38689869460746878073782314),(1379,8929206035155875692742),(1380,27180769364),(1382,72544183289043224811126926),(1384,118207567044679),(1385,76473708765686721662124212),(1390,1139516821147566234),(1391,3579078226248617910301),(1392,986391685037965469),(1393,106390195055573523063570461),(1396,1396214294534086678),(1397,846779546028187787),(1398,1058449279075721355),(1399,8929215044004330766538),(1400,1085473625619226784),(1401,73148129640483477639479442),(1404,103367400792108542938767439),(1405,73148646126798443791212718),(1406,70729097265498520244568235),(1408,1058452027854921882),(1410,8929264583050610270409),(1412,9335169527061703000269),(1413,599233709292125307270466224332),(1414,1094477526137757862),(1416,972895730502123655),(1417,1121502422705299632),(1418,1139544862318362829),(1420,175934276632641),(1421,1966286),(1423,9298280542513911234761),(1424,41875732786451682312077987517155360936),(1425,1121523865061171353),(1426,76473487157030168680571050),(1427,1139547609687875765),(1428,8929070911221921120426),(1429,1090000867967975594),(1434,1121523865061089449),(1435,1121523315305275561),(1440,1094498968963309715),(1441,139104597278893),(1442,130306826453197),(1443,9335174031209609765079),(1444,1441220608355999797),(1445,1094478076094898330),(1446,1121529911972421813),(1447,1139544862318100653),(1448,76473745663681218024734920),(1449,1062978718233084003),(1450,869297544769175725),(1451,73450729886136926427529384),(1452,819738705199775883),(1454,76473745663680668939780273),(1456,846779545691775003),(1457,9187564044322335940742),(1458,1139544861915488429),(1461,8265136760399987286172),(1462,1139516821147631786),(1464,111230362982074064168689772),(1465,1121502422705299616),(1468,1121529913046376658),(1469,851282596369686674),(1470,1974350),(1471,1666430276136091730),(1472,1089990971155439762),(1474,8633913996085943459883),(1475,626472622208523650349258932396),(1476,12618090910408166268950),(1478,8966090515553747280019),(1479,8965964399367460831366),(1480,232760536037143348928926007322),(1483,4722911475605470642232),(1484,1139547609419407541),(1485,139104932864160),(1486,1139544311153000629),(1487,1139544312226742453),(1489,1950089428668301334),(1490,69521167673662056447795350),(1491,1121523865061171369),(1492,9335151511563211866289),(1493,623997044361322215168565248160),(1494,1135041812513890484),(1495,76171514204269013099806900),(1496,131953543487662),(1499,104575551798932480008347677),(1500,74055672631994578025996458),(1501,972895730904776839),(1502,131956429209654),(1506,1116992773347090489),(1508,94018647244934),(1509,563016480385097753),(1510,114852675792881974466011165),(1511,9150404769024406110233),(1512,123709890822301),(1514,100615582834826),(1515,1139531114798727325),(1516,133605831155925),(1517,981904030141407378),(1519,120960977551507),(1520,1966159),(1521,1094478076094881962),(1524,106115557032093),(1525,139102986313901),(1526,1121529913046163637),(1527,1085473625753477297),(1528,106115557187752),(1529,103366643761299),(1530,29058523178),(1531,94905289007702009469853725),(1532,67707852753721205614714937),(1534,1966304),(1535,1695841),(1538,1139531116342476954),(1540,1103514961828012178),(1544,6899906535768877908119),(1546,8966135548799832473746),(1548,8486470663288824971398),(1550,131956429406304),(1551,1094498968963571890),(1552,1094498968963571893),(1553,73450582456316567458594962),(1554,8634085135073625366571),(1555,123159194714208),(1557,1139547611231748280),(1559,486447588594540586),(1560,599232499111764944048062873734),(1562,111829918476942290041921591),(1564,1085473625619234989),(1565,128107534688406),(1566,75264635255000071962632344),(1567,134706416558269),(1570,1139547611231699154),(1575,1080994218401956017),(1576,626471413208890021335142990008),(1577,76171514204247570341306537),(1580,8634058074443668545626),(1583,1035947225669755014),(1584,13651113095330943262770),(1585,9335174031210079281335),(1586,16107962574),(1588,576517383460937775),(1589,9298276039463032791218),(1590,1080969470195392576),(1592,1080987069697146934),(1593,16107815009),(1594,1135039056150757441),(1595,113262583357504),(1596,11437765008663691845682),(1597,1008906379673067574),(1598,123159128309824),(1600,8486466149785069477952),(1601,76170628652458287556034715),(1602,102816753819818),(1603,995415378779332754),(1604,76473708765660331235451051),(1605,9335151508261589835914),(1606,123159128260666),(1611,134156727500975),(1612,5050921700294358184761058471280796),(1613,1080983763846643791),(1615,131955221282874),(1616,123159932780623),(1617,968374537145409671),(1618,131956429406287),(1619,85768014356507),(1623,136354475917432),(1624,1139544862318100657),(1626,1974499),(1627,1139547611231781052),(1628,8486321992267675230262),(1629,869297544769216672),(1631,9335151511563211866284),(1632,626471413208682846405227020459),(1633,76473413397078220452782240),(1634,7121289991998317871264),(1635,869297544567799968),(1636,131956026753114),(1637,1135028616763613340),(1639,9298172442926029996188),(1640,1121502421899878560),(1643,1139542662825058485),(1645,7969961829223346929810),(1646,130304208887976),(1647,9187577558973266985127),(1648,623997044361407791257462669479),(1649,1657391190910009447),(1650,1139516821147680944),(1653,1121528814205739184),(1654,914332989407846546),(1656,436900847076180033),(1657,53332488683585),(1658,1085497268139139241),(1659,1121524415823773900),(1660,1687649),(1661,97),(1662,9187347846252058771629),(1663,9335174003719671251113),(1664,9334917296341887754392),(1665,128106997809320),(1667,1121523865061171383),(1670,83571004678233),(1671,134704335896755),(1672,7896134288640320413774),(1673,1103483076057931942),(1674,8597218685024632193230),(1675,1139516820946280621),(1676,8929061902373466046630),(1678,100615448084504),(1679,7969961814928219381895),(1680,123708749643929),(1681,9187577554022981533865),(1682,1121520015226929305),(1683,1121514518809747640),(1684,1103511113872875695),(1685,75264524470952838343073969),(1687,436900845264003101),(1688,9150688559029829476539),(1689,74960522101592658407694488),(1690,128657693171867),(1691,9298276039463032750258),(1692,102265051635847),(1693,4612208486566060294173),(1695,120406858768467),(1696,108203104088588605979025455),(1697,74960522106096258035064984),(1698,1139516820879220912),(1701,106115288719532),(1702,9187577550725185020087),(1703,108202698242195238399959087),(1704,599232499111769452597506064552),(1705,9298194954321929101383),(1707,101167351849095),(1708,103371053301484930229534799),(1709,75264635363083714307678375),(1710,75264635363083714307678358),(1712,136353267253361),(1714,9003105606939359002838),(1715,1099011915244781735),(1716,6937153602757642903437406078885910),(1717,1121530463808585905),(1718,1121523863249158325),(1719,76171514204269011489185942),(1721,9150675058121249792105),(1723,846824135148410040490903928854),(1726,13355924648408021327914),(1728,1008927823371657368),(1729,846779545692528779),(1730,9187564022332975931565),(1731,103366643605651),(1732,8633945524040772264110),(1733,69520023853914703256576147),(1734,1835214),(1735,9335115474518849102011),(1736,76473450479738445492658363),(1737,9335137998014611202235),(1738,968375087236792473),(1739,76171477315281164759933111),(1740,1139543211641249949),(1742,9335169527061702738093),(1743,1013431426757615773),(1744,114856254618869258408329276),(1745,73450729886136926427553966),(1747,842273747646120104),(1748,869297544769167533),(1749,1135041812513841332),(1755,869298094524981417),(1756,1121502422705234089),(1757,8043694750228364476572),(1760,606664069463339737252917084306),(1761,113643749955257346237980728),(1763,1099011914909573335),(1764,1094495120471548039),(1765,990912328102273181),(1767,6899906535768945041547),(1768,1090000867967713355),(1769,1094477526137757831),(1770,6899911046515666509959),(1771,10403111055),(1772,1835087),(1773,1094498966681591986),(1776,1139514622124392616),(1777,8154424767462272884882),(1778,9187491977930661314694),(1779,9298262511619103187123),(1780,842270998262898835),(1781,1878064824006230066),(1783,85222285721734),(1785,8523238036351483216022),(1786,7121285486749288890539),(1788,4612231017210527318076),(1791,76171514204269011489185972),(1792,9187568552321285021865),(1793,126457662332999),(1796,1892458),(1797,9298280542513306992820),(1798,1013416030842986649),(1799,136901614297260),(1800,11437499272096421175318),(1801,1139513522210095258),(1802,1094495120404078731),(1803,846779546028318867),(1805,8486430115490425069607),(1808,8486484121854260568154),(1809,8265123242997524987979),(1811,1139544861982597307),(1815,9150620988537844391975),(1816,1094495120403939478),(1817,1094502817254269129),(1819,3800281511003225972778),(1820,1139544311555645621),(1821,8966176069101918019757),(1823,118207768879242),(1825,11142887389289425362991),(1828,576527279065669687),(1830,136901614207129),(1831,1099011913835569335),(1832,972895731106341011),(1833,124806113878154),(1835,824257699600760999),(1837,69521278372144197561409710),(1838,224308761469021),(1839,842259452384067718),(1840,139100906021032),(1841,1121530463808970936),(1842,1121530462734844057),(1844,8966135553199758000274),(1845,517286689427102108695301729244003095109658),(1849,1121529912375124149),(1851,66526762246199),(1852,123709823746201),(1854,9335174030111306162393),(1855,68010194465714654228742200),(1856,175929444278328),(1858,1139547611231649980),(1859,38689869402176441069002778),(1860,9335174027911947329752),(1861,1121502422705283232),(1862,9187347846801076322464),(1863,136904298823840),(1864,136904298946720),(1865,136904298463389),(1866,76473745668179318281838764),(1867,950361788171845811),(1868,1139544311153205436),(1869,11142315362309506523183),(1870,1089998668676251814),(1871,11585037196439035723823),(1872,623997044361407791257462661287),(1873,139104060121269),(1875,1139544311555612853),(1876,103916131229862),(1878,9150688575524651630772),(1879,76473708765680674817933492),(1881,1139540463197847709),(1882,62128715735100),(1884,76169411027718040785748122),(1885,1441222253865263145),(1886,9187573052623585460403),(1887,869297544769151130),(1888,9298262516566905512115),(1889,9187568541327712297144),(1890,1080987064529297504),(1891,75264635291046463315312792),(1892,1080992560543703119),(1894,1139547609419391129),(1895,76473745663672971553325268),(1896,9335174031209408135340),(1898,9335137985368885264541),(1899,4908922536848503224489126426689708),(1900,9298239962829606625341),(1901,1139543211641364653),(1902,1117024657037074511),(1903,981870491076804751),(1904,136904768684089),(1907,15975704609036243050543),(1908,1121528813870317752),(1909,5132051341127000919071551087108270),(1911,119857237680263),(1913,120409073868934),(1914,4612122918722896109608),(1915,134702188298408),(1917,1139547609419653304),(1918,9187564034979037544632),(1919,11142950439684209049647),(1920,9335147005211651268781),(1921,623997043402050974995499638963),(1922,11438017184404234190895),(1924,8855491110951476633678),(1925,9150512902143969075257),(1928,9003105606937009922230),(1929,950362888019001491),(1930,15975934336601597329455),(1933,783696710819627063),(1934,16913268865),(1937,8929070911221921120299),(1939,9335151511563211907253),(1940,74055672591451736891768982),(1941,1094498966950027442),(1942,138554572284001),(1943,8855491099955487432747),(1944,869297543963713689),(1945,138554572914812),(1946,9335147007963584495797),(1947,1085473625686311072),(1949,1139543209829400749),(1950,9150512885652569923662),(1956,8929075414271926919334),(1957,7707939643711617773674649356976188),(1959,9335174031208804188328),(1960,1080994214576505000),(1961,8965959893569615552647),(1963,9298276039463033053394),(1968,9298212957725321977899),(1970,616566985831122729758635704488),(1971,1085497268139204781),(1972,1139543212446720173),(1973,76471679376112044857458838),(1974,5132063721434125112150308842307734),(1975,76473745663672971553079447),(1976,76473745663680668939780263),(1977,69520355917831526730317998),(1982,9335133471322756522158),(1983,995414823251222622),(1984,38690238436166247341867100),(1985,1058448728246075526),(1986,626472924070831977511016300697),(1992,8117553794560386285702),(1993,1053939631262097546),(1998,224),(2000,7121294493398720585878),(2003,1966311),(2004,1925198),(2006,1966315),(2007,235),(2008,131955221004312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573787 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149a18bc4851581 0x16e61c78c1500a6 0xcb42dc85bb0e19 0x275c18b84530586) (w 0x22f411783ef0e06 0x340d081e10466 0x1dc22985b8862f 0xb0c196838f14aa)) (q (w 0x204432387030f9a 0xfc22ddc00d045e 0xfbc2dd43f1801a 0x22f40d0841f0842) (w 0x78618b81e10466 0x329c4fb86370151 0x346974233801a 0xa541028d1c862f))) (q (q (w 0x1b643868257154a 0xf54196838f0df6 0x27dc2ca86370c1e 0xfbc0068ca706ea) (w 0x107438143759152 0x26b21bac1a106ea 0x7841ba876909c6 0x16ee1568b6a86eb)) (q (w 0x7841ba84e318e5 0xdd603d8b1083c3 0xa522dfc54501e9 0x114c241879b0b4e) (w 0x16f411b8189113e 0x10d4403863f0c0a 0x1d6437380a504ae 0x14f43cc87890ed6)))) (q (q (q (w 0x76c08345d5801a 0x114c5cd80bb0a42 0x174c43284871876 0x31ca2ebc53d0ad6) (w 0x174c0f585d50906 0x175c1f7853d0ad6 0x1bf22eac1a103c2 0x13a437a87010776)) (q (w 0x17a429c890304a2 0x14f41f785d508a6 0x6840f085d70b76 0x14841a4866c8777) (w 0x121c61d84531a2a 0x174c11783bb1582 0x6840f0853d0ad6 0x95c2d38a9e8777))) (q (q (w 0x1b6437d87090c7e 0x1c040068ca707aa 0x15ac1f788650916 0x14e62e981eb0a7a) (w 0x14e42dd84e30bd1 0x14e619684eb0a7a 0x17562d285a90ebd 0x1074560848b18c9)) (q (w 0xeec2758d150a72 0x6840f0853d0ad6 0xeee2a8839083c3 0x8ea119c2330e01) (w 0x18fc2de8707025e 0x3465383d50a73 0x62419687010aa3 0x139422985210a3e))))) (q (q (q (q (w 0x17961f784e90dea 0xe3c29180710349 0x22ec1f782328bcf 0x6842f2823390ca) (w 0x17b609786668bd7 0x17fe3ba859f0ee1 0x18263d8859f0f59 0x182e3c9859f0f1d)) (q (w 0x114c64b84cb0a3d 0x14c03e44cb89e6 0xe3c50585230bce 0x3465389d88bcf) (w 0x1c3230bc7010c2b 0x179c19686170b3e 0x179e793822f0e12 0x147c30bca5508a5))) (q (q (w 0xcf230ec2af055a 0x944628820f14fa 0x18ec2de8841046e 0x329c1f882df0c7e) (w 0xcf600682ad07de 0x325c22485ed0de9 0x13cc19e46558a42 0x62411d812f0dea)) (q (w 0xfc431f85bd0caa 0x1874196860b194e 0x179c00e85ff0c12 0x6841f785e50bd6) (w 0xb0a19ec00d03c2 0x10741f783f19172 0x684560861d065a 0x16843ba433d867a)))) (q (q (q (w 0x295c28345e58ed6 0x16042f3ca73092e 0x68419e854500ca 0x2aac38245eb83c2) (w 0x1bf409782df0bda 0x18ec2f088410e0e 0x3465383d50c7e 0x16e4304c32d0e02)) (q (w 0xfbc2f5848508a6 0x121611784e90dea 0x5f428386091a29 0x1214272895701ea) (w 0x7841f784e90dea 0xcf42a280650b02 0x8cc0d044858342 0x185c2dc4233890a))) (q (q (w 0x185415e87688bd7 0x1c342cf8708857b 0x17ac19682bd0c13 0x7215ec2ad045e) (w 0x121411982bd0c12 0xcf42a181e107de 0x1e62119c00d0342 0x1bd409789230b42)) (q (w 0xcb41f842bd845e 0x150c11783ef0bd6 0x6841198421083a 0x22e400e433d867a) (w 0x784119841d067a 0x2c6a119c00d0342 0x8ce119833d89c6 0x1c343848a2b0e09)))))) (q (q (q (q (q (w 0xacc1b1838c87e3 0x114c183848708d2 0x3d430d8b65196e 0x15ac4e5855b043a) (w 0x784119853d0ba6 0x21920f0c1a1045e 0x2b7c3754233875a 0x8cc38144698eba)) (q (w 0x3dfa242c1a103c2 0x10e40f088b9001a 0x13cc2294439890a 0x1bd411b8189113e) (w 0x2e4431f812f0b7a 0x1b9c71180a5086a 0x341d7876b0f32 0x13a42a886f4890b))) (q (q (w 0x227c28f8189065a 0x14f41f784e508a6 0x2822a1c4390342 0x192c32185bd07ee) (w 0x175421d40a1825e 0x28423443f7801a 0xf44053842e88d3 0x114c28f832d176e)) (q (w 0x214c23486f509e6 0xe5c2a183f70c86 0xda44818251090a 0x78421c83af0a7a) (w 0x29e00683ef0342 0x1bac217c0a5100d 0x28600686430142 0x100a21dc00d0875)))) (q (q (q (w 0x16943b886ed014a 0x3572050c0a10876 0x13cc10984531ede 0x14f42828f270996) (w 0x3d469184528807 0x28420186f488d3 0xfbc24280a70a0a 0x240c1288397045e)) (q (w 0xebc0d0853d06d2 0x1d5a050c1e10872 0x9441a040a79132 0x68429e83691206) (w 0x10e41d780a10f12 0x326a1a0c00d03c2 0x1e241a084038a0a 0x7841d780a10ed2))) (q (q (w 0x68456081a10872 0x2860f084390766 0x18142718087052d 0x1b9c3ac80a5100e) (w 0x34128853d075e 0xd06006842e810f 0x190c1a088990dbd 0xe5c04384e307ee)) (q (w 0x21e00682510a7a 0x21c2828c731259 0xe5c0534087875e 0x240c043878904a2) (w 0x684050853d06d2 0x78421c83af07de 0x1da43c48403001a 0xda41f78903010e))))) (q (q (q (q (w 0x10e40d0853d075e 0xecc56080a103c2 0x21e0d081e10872 0x1d92050c00d0d55) (w 0x29e45387bf0b46 0x6864f5819f1441 0x290a0f0c44908f5 0x27e47a5434185ce)) (q (w 0x14a452043b3801a 0x27dc7c089db12a2 0xd8c52543f785be 0x26bc4be87c68807) (w 0x10e604f89d8885f 0x78619681e10a3d 0x1c321fbc00d07ed 0x121638782c30b2e))) (q (q (w 0x132e24b8a0f0a0d 0x100c521832d0909 0x332c1f784e5196a 0xb041e04485884e) (w 0x1c241fb86fc8583 0xfbc160870f0e0e 0x12144d643c1890a 0x4ca1e0c3c10ed2)) (q (w 0x13ac271800d0582 0xb9c52241338782 0x109c09983ef09ca 0x167437d42e79996) (w 0xb9e17383c18e1e 0x1216683848d1ec9 0xf4437e82df0e0d 0x9b40af4543801a)))) (q (q (q (w 0x12340b480f50252 0x1c1437b850701fa 0x150c31f85e108aa 0x1214380845317da) (w 0xb9c27486f50df2 0xc1c1848a45065a 0xfbc0a5842b09ca 0x109c1d78ccb010e)) (q (w 0x14b44fb414b8266 0x166438442e7801a 0x52e0a58b1a8613 0x10c4394445589c6) (w 0x3454e44858eb6 0x1c2438785990a87 0x50405c824904a2 0x146c28b84b90df2))) (q (q (w 0xc1c22a85e90a52 0x100c1a489950856 0xebc0a584eb148a 0xfbc66584270266) (w 0x66c0b54133810e 0x5ae7288cda8297 0x1caa201caeb171d 0xc8c00687751cee)) (q (w 0xc2e0068c7d0616 0x52e125814b0491 0x424586805f1b2d 0x115640f88fe8213) (w 0x187a2a8c32d1479 0x341c78393065a 0x42c03d89ae8ab7 0x2d2c0188e5e8bd7))))))) (q (q (q (q (q (q (w 0x276c3cc460b901a 0x114c40a83408c2b 0xd061f784e5014e 0x92230bc0870df1) (w 0x3845a586891b82 0x1114641856b01a6 0x106c1d78bd10916 0x277425084308c3b)) (q (w 0xe5c0dc8a19065a 0x1cac4fb89d71112 0x1dac3bb876f0eda 0x31e2250c00d10ae) (w 0x149c4248bf90312 0x185419686b11432 0x114c3ac87970e5e 0x14242508323001a))) (q (q (w 0x128637a88570aaa 0x343cb8c690e5d 0xfd41f784a08c3f 0x185c30e842305f2) (w 0x114c40a81330682 0x28ea250c4e909ca 0x9dc07a463f950a 0x116c217807b0c16)) (q (w 0x12840cf89d10c7e 0xd04274861717da 0x1c0427284530266 0x114c40a81b28683) (w 0x1d443a7859709ca 0x21c1f7873f0e92 0x8ac1d884448367 0xa940bf8c6b0376)))) (q (q (q (w 0xf52250c0e3054e 0x1acc31b886f100a 0x128445b86f513ee 0x12fc40a8a43065a) (w 0x6cc13784e508a6 0x4cc1a084e907de 0xebc37741b3801a 0x1dda325cc8d0943)) (q (w 0x363232ac76b0b36 0x114c40a864b0c3a 0x4cc0d9808709ca 0x31a439641b38682) (w 0x1e2c2748717097e 0x1e543c9859709ca 0xd0404381b30e86 0x128465044bf801a))) (q (q (w 0xd040d98769097e 0x209c32841b38266 0x251c34f847b0af2 0x98431d885311ba) (w 0x12f416f846307a2 0x367c52a4341801a 0xe14231c4170836 0x1d2c3a78341065a)) (q (w 0x1cfc3a487510e7a 0xd06053845907de 0x27dc124863714a5 0xece00683b304a2) (w 0x18141ea87d30865 0x27dc3f086371112 0x276c3d8875d0f5a 0xfbc28e83b30986))))) (q (q (q (q (w 0x118c006832d014e 0x5943fc85928767 0x92c0c481290b62 0x34c06580e10492) (w 0x13cc37a80a7088a 0x2f44162839300ce 0x19430544639b3e 0xecc23185eb13d6)) (q (w 0xd04084830a8767 0xd041d9830a8213 0xc2e04381330366 0x1e843cc83f70f35) (w 0x1c0c4898c7688c7 0x33c4d881290dea 0xc2c2f5860b04a2 0xd041d98109014e))) (q (q (w 0x29e04381330366 0x2f4424382c50219 0xebc26b8a550a2e 0x1d2a084c4170836) (w 0x3b22086c73f070a 0x3c24253430b85be 0x100a1a0c7770ede 0x207a1c2caeb1cbe)) (q (w 0xece123824b015a 0x1cac362883f14b5 0x343b587530ee2 0x3418583148807) (w 0xc2c2ef81648617 0xdae1b587a08617 0x67c707810503c5 0x11ee4268962882f)))) (q (q (q (w 0x4246528109125d 0x130e42d8454897f 0x135e0cf863f13a1 0x6cc09984bf014d) (w 0x1d2a053c1b31992 0x1cfc3a4875107ee 0x4dc07a43f78582 0x216c22a824b11ee)) (q (w 0x9bc15382a50242 0x38c6cf844488ab 0xb0453b83408b63 0xad41854341801a) (w 0x92c094838d0617 0xe522efc6f504de 0x37c06b80890616 0x118c2ef83690796))) (q (q (w 0xfbc224851d0682 0x92c09482490582 0x16da044c6f504de 0xcb437e845501be) (w 0xfbc04488151486 0x130c12580270582 0x13cc1fb826f10b6 0x21c0d985b107ea)) (q (w 0x22609980a707de 0xe541b480750795 0xb0421c40d79416 0xb2c06b832d07de) (w 0x8aa165c00d07ea 0xa9c75f830b81be 0x5140cd80ef029a 0x9bc165824b0492)))))) (q (q (q (q (q (w 0x21c1fb85eb0006 0x4cc2d884f307de 0x22604481b3014e 0x1da43c785b108f9) (w 0x29c0d981330112 0x2260d98133097e 0xcb416083ef0585 0x114c40a81b31486)) (q (w 0x76c61d40a78112 0x14842b7856b105e 0x214c34f85790a52 0x136c196834907a2) (w 0x341f783af17a2 0xb7c25e8599021a 0x1cfc3a487510e96 0x3ec61d410d88a6))) (q (q (w 0x15bc2b5818903d6 0x1ac429488490a42 0x3ee006872b0d5e 0x216c27b813d1361) (w 0x3ec1ba80370012 0x114c3bb8f090a5a 0xf5431b82e681f7 0x41c28d8249013e)) (q (w 0xb1c50583b5065a 0xb1e0068453070a 0xfbc16380d31d25 0xb1e1d78bd10836) (w 0xe3c69381890c59 0x1ac419688490a4e 0xb1c3d9873b13b6 0xebc5e8845307de)))) (q (q (q (w 0x2f4407d84f7001a 0x29c043810d075e 0xfbc09981b30112 0x14b463a876481f7) (w 0x33c44d89b0858f 0xdd401b860b09ee 0xb1c07d42cb88a6 0x4341d78bd10596)) (q (w 0x6cc0448087014e 0x223c27b40fb8266 0x3ec13780e3054e 0x4cc0d9810d17da) (w 0x22422980a7010e 0x286428d85e881f7 0xb1e03e8c18821b 0x3192165c5250f71))) (q (q (w 0x52a07dc1b301f6 0x8444e482511906 0x27dc7c088890a52 0xfbc20d83af17a2) (w 0x1e3c2cc878d102a 0x22422987950366 0x29c04380fb0e86 0x1da423e800d0266)) (q (w 0x13dc07d81b30f1e 0x39da044c1b30112 0x13bc04440a7801a 0x52e271808881f7) (w 0x3bfc0068e770025 0x3416086b310de 0xb8402280008367 0x19c1e883d503ae))))) (q (q (q (q (w 0xae41c68393065a 0x1ca407e88d3056a 0x1d4c3af875b0ec6 0x18dc42486570366) (w 0x3041f789f70d62 0x1bd40068d9f0582 0x3ec0a584eb010e 0x367c37781330112)) (q (w 0x216c17640018266 0x367c5e8853706ea 0x224099800109d6 0xda450c40018c2e) (w 0x2124782404586c6 0x84600686b10367 0x1cbc35f8bcf19e1 0x8460068bc50422))) (q (q (w 0x1d6c394818b1231 0x3435888490422 0x9cc25a8d368317 0x290a108c249049e) (w 0xf54123832d096a 0xfbc108809f019e 0x39dc7174273801a 0x34358884903a2)) (q (w 0x347c068809885c3 0x280471f82e103d6 0x286428e84b90282 0x3454440d18312) (w 0x3c2c0fa8edc85c3 0x62c06882e117f2 0x9cc1f786f50312 0x22dc63889f70c6e)))) (q (q (q (w 0x1182068c00d008a 0x11dc07e812916a6 0x1d6c3b18729090a 0x1ac432b80d10ebe) (w 0xc0c00686f5116e 0x4cc0228423060e 0x22427583f50c2e 0x34607d80010296)) (q (w 0xf2c41283890129 0xcb450c852301ae 0x32c066885b07aa 0x9bc1f78249013e) (w 0x187a04ac00d008a 0x204432386f50f9a 0x1343d540cd801a 0x21240e880fd0c3e))) (q (q (w 0x27c5de800d0d62 0x7ac11080f51602 0x207c06689e700ea 0x18dc04a81890336) (w 0x2bb445b83ef13ee 0xfd400686f504de 0x22400084eb0296 0x3ec099861701a2)) (q (w 0x12d4067880c809b 0x4cc02281a10422 0x67c04484eb07ea 0xd8c1b78e4e80eb) (w 0x403a804c812b 0x3c6a000c61701f6 0x1c9c39e859d09de 0x1d443a38571001a)))))))) (q (q (q (q (q (q (q (w 0x4cc0848089010e 0x12d40c08cda809b 0x38412586890492 0x3a4c1d780d30196) (w 0x4cc0448001009a 0x1cfc27184e0809b 0x336043808900eb 0x182c06789ef0011)) (q (w 0x13429b8375019a 0x22409983af17a2 0x138c2e2404d8002 0x22404387450e7e) (w 0x386c2ee40cd809a 0x29bc16540d1801a 0x145c25c812901a2 0x17a4086832d0a52))) (q (q (w 0x34600688571432 0x35e3d280fd0e69 0x3441cb83790e05 0x34637a885707de) (w 0x3ee50c85170bd1 0xc1c00084e301a1 0x108c06684ef0606 0x1341fa84eb008a)) (q (w 0xc8430f40d18112 0x32c24c80f48213 0x150412382490272 0x9bc27185e9021a) (w 0x52e1bc876a821b 0x52c08483790f35 0x3cb476287a08213 0x4341cb81090303)))) (q (q (q (w 0x13bc06684e30dea 0x409983ef01a2 0x13404484eb07ea 0x2d344e5822881a3) (w 0x12e2084c36306de 0x3ec29b807b1f06 0x33c4d840fb885e 0x3ec26b84b5101a)) (q (w 0xc0c18383f50266 0x25421184e309de 0x402684eb01a2 0x638080cd0112) (w 0x1bec386800d1c91 0x19c574404d9152 0x16544bb85270be6 0x341f789db065a))) (q (q (w 0x3360b585268113 0x1e62026c04d0ded 0x1f32044c7890112 0x18543c440cf8fce) (w 0x33e00680ce81a3 0x92409e8eef0011 0x9c41a4851b16da 0x339404982a681f7)) (q (w 0x3ec50c83cb111e 0x17c0228e391206 0x134138886509e6 0x3072049c0010c2e) (w 0x2ea4699410d89ca 0x432099c271197e 0x443284e518e6 0x109418385e6821b))))) (q (q (q (q (w 0x114c02284f71c72 0x62e000827110ca 0x185c0268093021a 0x43677782488127) (w 0x9c4099807d0a36 0x29541c98349099e 0x261c15782c509ca 0xb7c2ad41a1855a)) (q (w 0x13fc16c87070716 0x29a45b642119c4e 0x844066422184e2 0x88428d870108a6) (w 0x39406683490dfa 0x114c1568987088a 0x3ec06642118342 0x12444840fb8266))) (q (q (w 0x84427b80fb01ca 0x261c0d084531c72 0xfbc04982ad0b76 0x126000804d0c2e) (w 0x122049c00d13b1 0x25d42394049867a 0x3db40b5807d05ae 0x1a2412485190a36)) (q (w 0x4cc2a289ab0196 0x1394162841d04e2 0x20e40a683b281f7 0x37c4f38561054e) (w 0x9c4560842101f6 0x179479e814a81f7 0xc8c068414b8ed6 0x34619688b90296)))) (q (q (q (w 0xb1a0d0c453019a 0x3da40a2800301a2 0x2b0427481a105ae 0x26ac0658add0d12) (w 0x3ec13884531c72 0x13430b8049083a 0x1cba068c3ef0002 0x222067c8bb019e)) (q (w 0x33940f580cf18e6 0x34427b88bb02da 0x26ac0658add0296 0x1074210827107de) (w 0x12407d84531c72 0x22630b8001009a 0xa9c41c814d10b1 0x9c406f89e70ac2))) (q (q (w 0x33c19e8088819f 0x13402484211582 0x1c1a024c0010c2e 0xebc2eb408986aa) (w 0x3460908b5c819f 0x100a06fc3690211 0x30aa07dc76b0baa 0x42607a848d19ea)) (q (w 0x272c1cb8ca501f5 0x9e40848e610a7a 0x37c481858704ea 0x33c29e861707de) (w 0x240a06fc0010092 0x185c02281099bc2 0x16ec00080490a7a 0x127c1b181088297)))))) (q (q (q (q (q (w 0x174c4e5821f0296 0x185c06780df076e 0x33e00080490a7a 0x1f42588eef0499) (w 0x2e6c05d8c3d196e 0x345461d83491d7a 0x185c1d788650ad6 0x33c4a184eb0a7a)) (q (w 0x31b206fc0010092 0xe5c07d8c1d1132 0xfbc2718251001a 0x9e407a89cb076e) (w 0x16ec022890304ea 0x33c30b80df09d6 0x33e02480010a7a 0x2194777807d1875))) (q (q (w 0xeec777807c81bf 0x16ec48185e906c6 0x337456e8bf301be 0x15ac4e5821d044a) (w 0x389c18383a90ba6 0x185c067850504e2 0x33e00080490a7a 0x15ac245841d18c9)) (q (w 0x2b0429e84210752 0x1260008049019e 0x2d2c40683751791 0x27ac03288650466) (w 0x119c16c40cf806e 0x114c4328233058a 0x185c0248001019e 0x2d2c533880c81bf)))) (q (q (q (w 0x32d401b89eb00ca 0x1b140d684a881f7 0x42645e87530eea 0xc65a580311019) (w 0x2c3410a8ca50211 0x9d413c8d6701ea 0x17ac00480310b0a 0x3ec0cf800107de)) (q (w 0x426024861701be 0x328c03280310011 0x42422984f713d6 0x12430b80fb033e) (w 0x25c2368c1881f7 0xb4c1a4806f006e 0x37c07d8005000e 0x15844c740378092))) (q (q (w 0x328c6e982b3028a 0x9ec305880d0062 0x67c04a80370842 0xde02480010c2e) (w 0xf4a037c08700ea 0x194c38083f10622 0x3414b860510a6 0x393c19686fd0df6)) (q (w 0x26c41288585013e 0x13ac22484b5101a 0x138c29a83ef019e 0x12403780370002) (w 0xde01b84e317fa 0x114c23689cd1e51 0x62a037c0cf0466 0x22ec27284e90b76))))) (q (q (q (q (w 0x67c5b68c8b00de 0x7400082710062 0x3401b80490c2e 0x1d4065831e80eb) (w 0x322c03788bb12ae 0x67c1248b6d003a 0x185c13880490062 0x1be0068001006e)) (q (w 0x4fc27184eb1dd5 0x185c037819f16da 0xde0248001006e 0x9d413c841701e9) (w 0xd242f580090062 0x792037c53d1c9e 0x3c0470785d3150a 0x67c727806f08a6))) (q (q (w 0xdc30b853d18c6 0x2112000c0010092 0xde0008a19008a 0x1160d889290c99) (w 0x22024c00d0c89 0x1be0f48ca300f2 0xf5a03ac00d06f9 0x341ea4079801a)) (q (w 0x25e00683d0810f 0xe0a067c00d0701 0x341bf40df801a 0x42600683d881f7) (w 0x71a0a5c00d0629 0x343e5416d801a 0x6860068a068317 0x1f920d6c00d1411)))) (q (q (q (w 0x342ca41b1801a 0x84600686b0838f 0x1aca114c00d13ed 0x3443f4233801a) (w 0x9be0068a04849b 0x142a021c00d0085 0x345db4273801a 0xb1e00685d0858b)) (q (w 0x37e2165c00d0fed 0x3473542d3801a 0xbb600683c485cf 0x2b0a18ac00d1519) (w 0x342ee431f801a 0xd560068c688683 0x3a1a1bac00d1d69 0x340db437d801a))) (q (q (w 0xdfe00688f4836f 0x35a21c0c00d1f01 0x345714383801a 0xece0068b96870b) (w 0x10200ec00d0039 0x342974041801a 0x3600687408777 0xda1e2c12101e9)) (q (w 0x12345d343cb9332 0x12341118baf07a3 0x11021e9c50501e2 0x39411283c31756) (w 0xf5e05285b487ab 0xf6621f8e7d0a0d 0x147a1f8c631019d 0x64c37b43f5996a))))))) (q (q (q (q (q (q (w 0x1e1c2ce87548327 0x2a8c26a850687ef 0x74c37b44038542 0x64c07d86330be6) (w 0x110c4c5840307ee 0xf0c1cb81eb0ad2 0x1ca2201c3af0312 0x69220bc73b0b3a)) (q (w 0xa8c0de80f504da 0x1eac2ce875a8847 0x10e645f8074885f 0x10e46a9859d0b55) (w 0xfdc20b842f01fa 0x11d424685030846 0xebc1cb84030ada 0x52c37e43f789ce))) (q (q (w 0x1d4201c62f1082 0xc3416d86ff1c06 0x140c07a8b1302b2 0x15b44c5848d09fe) (w 0xfdc0cb83c10426 0x139427384e90dea 0xcb465a852100b6 0x2d441d7839707ea)) (q (w 0x21040a54159877e 0x3f444280ce87eb 0xfcc03f43f780da 0x44609381110f8e) (w 0x1fbc0a584a3124d 0x18bc0b481279082 0x1bdc067816d01fa 0x3d40888dd30326)))) (q (q (q (w 0x141c15184d50516 0x29cc38387050dfa 0x13547b3411188a6 0x15047018110882f) (w 0x38c37f84e709d2 0x3a7a088c4e90dea 0xf02211c8191236 0x13944c584430222)) (q (w 0x2d441e183af072e 0x5642b38563077e 0x150407a411189c6 0x44421f41598d46) (w 0x10be0e18ed08223 0x1c2c08883b9087d 0x10e629f89ca8223 0x1b7c39e825b1d3d))) (q (q (w 0x39a220c7650eba 0x137c28344558432 0x1a8a231c0ef0242 0x14f420a8409196a) (w 0x15ac245886488db 0x11b629e846d075e 0x32641a28cb50199 0x2c8c15782ad0942)) (q (w 0x17ba066c48b1a0e 0x3f40e987c3024e 0x1bfc70187070dee 0x149c0c487050dfa) (w 0x2e8c31941278326 0x380c37b80df01fa 0xcb437f81d38e0a 0x32d42728193024e))))) (q (q (q (q (w 0x13a437a84e709c6 0x15cc0f58d071646 0x11b41e080cd0916 0x2312066c70b0222) (w 0xcec37c412781c6 0x30e437e87010e0e 0x105c2b282a304a2 0x5640be81270856)) (q (w 0x1bd44cc80010d46 0x138c65a84e9102a 0xfbc1e880cd09ce 0x1c2c088846d0782) (w 0x159c4db80f4819b 0x32d420286a30a82 0xee4385846d0782 0x444066843d075e))) (q (q (w 0x5661df8970824f 0x33608880cd024e 0x14140ac8b1f1331 0x5b2088c0cd0a12) (w 0x64c37c8e431c06 0x7044f48f730dfe 0xa8414f856d175a 0x141420b8507028a)) (q (w 0x33a093c6f5072e 0x6f46a840cf8806 0x33a0accf651446 0xf4c0ac81931c06) (w 0x140c15186ff0a12 0xba422181270ad2 0x2bbc58582db060a 0x10fc1cb83b9075e)))) (q (q (q (w 0x139427483d50222 0x33428484e709c6 0xccc0e941118a0a 0x10fa093c6ff0e02) (w 0xaac16241599d86 0xccc65383f904b6 0x1c0436c870f0df2 0x44406680e30a0a)) (q (w 0xda155c6ff02db 0x120c174c43f09ce 0xebc2828b1f0ae6 0xf461b18a1e8677) (w 0x8746d58a3705d1 0xebc1c78b1f0676 0x142408885050556 0xf441a842ab819a))) (q (q (w 0x1424088805506a6 0xb3a155c2ab019a 0x282c1c68b1f09ca 0x1bfc06685090a0a) (w 0xebc37f42e982da 0x139c155816d05d2 0x139c01b8a1e82db 0x142458f811109ca)) (q (w 0xaae1d78505019a 0x1fc07a826b1b0d 0x369c0f289c31baa 0xba61098d851c02) (w 0x15b4271814513d1 0xf4c07a82a30a06 0x5b461c80cd0a12 0x4340b68897000e)))))) (q (q (q (q (q (w 0x4360b6811101c6 0x43407a81c11ad5 0xf4c0b68c390546 0xf4c5f880cd0a12) (w 0x4360b680cd0a12 0x33427284e7024d 0x1bd408681eb0326 0x5b415582e90222)) (q (w 0x13a407280cd0a12 0x446184870e821b 0x3394138821d1651 0x5b65518ce4824f) (w 0x5b2155c0f70901 0x3cca093c127026a 0xe8c30c416d8612 0xe8e1d784448677))) (q (q (w 0xf461068d130add 0x11ca1e9c271086d 0xb362448b37059a 0x5ca1eac07b1775) (w 0x100e09e80b51822 0x398a20bcc3b0929 0x1fa215c20d1a26 0x11fa21bc003000e)) (q (w 0x1a7c21944738232 0x9640e3854d0c1e 0x222411444338b3a 0x6fc048806288fb) (w 0x9c06d80d906da 0x2b4003824b0492 0x18e097826e804f 0x32048c2510141)))) (q (q (q (w 0xe9421d400d8b46 0x36e1ef8b2a81b3 0x37a2137cb890ead 0x15417a436d833a) (w 0xf2451343a58166 0xa3406983e888ff 0x67c22988b51cd2 0x41416644839696)) (q (w 0xc6c2768d34859b 0x3dbc5a385d2890b 0x12861998092893f 0x12a637d85a70e11) (w 0x10fa25fc12d0e19 0x130e27384e50796 0x61210fc21f01cd 0x2ca20c2c4f509ce))) (q (q (w 0x18e416244d5990a 0x139c25444d7986a 0x1ec42d1875c89b7 0x13fe457875489c3) (w 0x136c3a985a90ed5 0x51401a83188a07 0x168c4c587a88a17 0x22a228bc8470eb6)) (q (w 0x2c2a28cc8470772 0xfbc04b451d8812 0x18ac25d86371372 0xb7c57c8aaf0666) (w 0x145c27f851d0a66 0x211c1cb83c1130e 0x138627084db07fe 0x138227fc4191611))))) (q (q (q (q (w 0xf0427f84e309ca 0x1386423870b0a32 0xa4227fc8471316 0x1b34398829183e6) (w 0xa4439945178eb6 0x145c22587f50d9e 0x143c2898189081a 0x18cc315860f1216)) (q (w 0x1b40f3872a8523 0x19c07a86c50236 0x1b40f387308a2f 0x2be407a86cd0236) (w 0xa441dd80670a2e 0x1bfc27484db0666 0x112c6f5862a8523 0x1da43bc878d0706))) (q (q (w 0x2bec11f80671322 0x3d408d8f4903ce 0xe0e0a9840d0312 0xeee36483f70e59) (w 0x33a28bcd010781 0xeec57782db0326 0x54c14883830dea 0x158c1ec83c304a2)) (q (w 0x13a458a85290ace 0x134420c89490b1e 0xebc27f83c109ca 0x1464423870b09c2) (w 0x33e15b84db072e 0x7cc28b88fd0e7d 0x1d4c3b786c50e56 0xe0c06786f509b6)))) (q (q (q (w 0x54c14886ff09b6 0x1394294856704a2 0x158c1ec83970e16 0x25242c784e9162a) (w 0x13fc20c8b9b09a2 0x13841d783c30782 0x13943828519108e 0x33445440cf89c6)) (q (w 0x12a406788470a12 0xa462338452819f 0x136c3a985a70ee1 0xeee31c8c348707) (w 0x15aa1ecc6210295 0x1a8a233ca371a2a 0x13244f044e188a6 0x3a2428344ff89a2))) (q (q (w 0x50e28581428a2f 0x142e1e08409108d 0x142c28cc43f108d 0x3bc096450b819e) (w 0x14961e088a90952 0x1be422583330bd9 0x156c59287050dfe 0x1bd42b9808b0432)) (q (w 0x10740a6817701ce 0x10fc28b84e507de 0x1424067848b088a 0x3cc4548847019a) (w 0x5de16f84a90782 0xf0442380cf1155 0x138c383417782ee 0x4b425481770a5b))))))))) (q (q (q (q (q (q (q (q (w 0x5de25488a90782 0x2194245821f0ae9 0x22a42a4843f083a 0x33c2548847088a) (w 0x23f43a1421f8782 0x7ac10c872d164a 0x53445686f501ce 0x122c28b878d09d2)) (q (w 0x142420e886509c6 0x13943c58445019a 0x211c292821f01ea 0xf0406784a91152) (w 0x211c21f850b02ee 0x33c28c4177819e 0x5dc2748382843f 0x1cfc0a68b248953))) (q (q (w 0x4842a488fd01ea 0x1bd4456856b03d6 0x122c28b872b0952 0x87c271876f10ca) (w 0x140c1ff80cd0a12 0x1db41e08383019e 0x15ca254c4db02ee 0x111420e84a908aa)) (q (w 0x87c28188650916 0x5dc1c184db07fe 0xe0c27283c1019e 0x122c44340cf82ee) (w 0x15ba0bbc56b0b12 0x5dc01b421f9632 0x1834323843b1a22 0xfbc432876b052a)))) (q (q (q (w 0x8645a7858904a2 0x15ac2b7848b03d6 0x116c5cc80f509a6 0x131c07c8340806f) (w 0x4bc50684ab05fa 0x33ca0bbc22912a2 0xfbc432876b0676 0x8042d984d30b1e)) (q (w 0x2e6407a814703f6 0x151c15982f908b6 0xb840f585730916 0x33c2728753006e) (w 0x13a438942fd89ce 0xbf413c873f02ee 0x7ec271876f0896 0x1db427c857705c2))) (q (q (w 0xdc29e8773028e 0x2e6407a80cf0ea6 0x5de27284e708b6 0xbf628888ed0421) (w 0x112c2748a230312 0x1b1410c84e30ede 0x14a422d876d02ee 0x1d4c01b853d0ee6)) (q (w 0xde27380cf09ca 0x19c1bd83910ecd 0x7ac22f81a1056a 0x195c2b5856f08ea) (w 0x1454294832d0422 0x23b43b6818d0a22 0x139401b872b0422 0x129a0bbc0cf09ce))))) (q (q (q (q (w 0x68625d85831e46 0x25440d080910b1d 0x15240bb873f0452 0x1dcc3a98037019e) (w 0x4a4218409189ce 0x13a459487130343 0x1db42a480910b0a 0x139401b872b019e)) (q (w 0x139c3b981770e7e 0x1d4c2a68605043e 0x692048c0cf09ce 0x393402d8b4f04f2) (w 0x41c28f85211d9a 0xde01b85d30a7a 0xdc3b9844b0121 0x139c3b6849b08a6))) (q (q (w 0x138c3b7403789ca 0x1bea01bc4e7006e 0x48c249409185c2 0x5de7858752820f) (w 0x1dda10fc3f9074d 0xfe418a437b8b32 0xe0e31880de862b 0x2aa21c8c47d0af5)) (q (w 0x33c18943a784f2 0x71c07b88828783 0x1dfc25087ae87ff 0x21e41144455886a) (w 0x36da249c33308b7 0x44c15144a9841e 0x44e1358da90952 0x282122c0e30489)))) (q (q (q (w 0x2a7c0e344a9819e 0xa3c067829889b7 0x140e32c82328533 0x142e41d8bd10885) (w 0x8ca28bc1c31ad9 0x2f6421c4519928e 0x12f42cc83908873 0x14961de85d28723)) (q (w 0x1352297c05b0351 0x2fd40e345339912 0x55c65b84d48a6b 0xb843aa4537829a) (w 0x158e55c81d68ab7 0x15e60798549197d 0x165613a89e90b15 0x142a2cecea31541))) (q (q (w 0x153434740e181c2 0x73e0e784808a17 0x3ba22d1c1f90361 0x3a322d4ce63175a) (w 0x16c6558840517e2 0x378a281c2df0a05 0x16de12485270136 0xd8c1ee80590699)) (q (w 0x174644181c68b8b 0x138c65a8f2b14c5 0x1c322eac19b01e6 0xb7c08445d7914a) (w 0x1c04383870b0666 0x48447c41098dfa 0xb622eec2a7054a 0x12a22efc865087a)))))) (q (q (q (q (q (w 0xc4a254c28f04ae 0xb021f8c2b707e2 0x179e221841d1d26 0x25841f386030491) (w 0xf9a2f5c40904e2 0x2d922f6c3e319da 0x16ba2f7c4cd1772 0xf2a132c26504ce)) (q (w 0xb82133ca1f075e 0x335c5c3460b819e 0xe5c4d3845e8c1b 0x112c10883f10cae) (w 0x33c1144615856e 0x146628c84aa8c2f 0x18663a781f50e79 0x137a048c0cf0121))) (q (q (w 0xc4a26fc15b0b0e 0x824089461d8b32 0x187e1aa86f48227 0x3e4c0a28cfd0351) (w 0x3b7a310c24b0492 0x399403f462b80ae 0x3c4dd862d875e 0x79c2468709175a)) (q (w 0x1fa317ce0b023e 0x3c0728639943e 0x3394151806b06ba 0x2cdc24c81230922) (w 0x76c0ce819f1c02 0x360c01f406b9a0e 0x2d546d4826d029a 0x654035849981ea)))) (q (q (q (w 0x1262035c1db001e 0x12660ed800f032a 0x1f3c01f802b15b9 0xa8c316835c8c77) (w 0x65431d8c53175a 0x3c035849903b6 0x18ba31dc19f033a 0x5e4672862f89ea)) (q (w 0x67c03584990c76 0x1ae0ed8195033a 0x6540ed819d0c5d 0x5644ea4499833e) (w 0x3c0ed819f0932 0x13a463244998056 0x28437d462f807a 0xabc16b8f028c77))) (q (q (w 0x6540cf8e0b092a 0x76c27484f3092b 0xbf224cc62f0932 0x1694381462f8896) (w 0x171a322c7090c7f 0x1c1a2e3c6171216 0x1c2c37f87050c2a 0x23643cb4615819e)) (q (w 0xd3c1b0856e8c97 0x185437e434f9b56 0xde469f80fa8c2b 0x1852326c21110fa) (w 0x171c385465189e6 0x19662b785290ca7 0x196e4478df502e5 0x23e42c781230bbd))))) (q (q (q (q (w 0x188656e8621095e 0xc140ab84ad09b9 0x1872256c58f07c6 0x1c243878b890c62) (w 0xe5c38586ff0e02 0x26641f3466182b2 0xd3c11f84910cc2 0x339415180f51bfe)) (q (w 0x1ec174806719fa 0x6740ca81db00e6 0xd3e0cf81ff1f3a 0xba46298fa70929) (w 0x67c0ff807300f6 0x12b2330c34f03b6 0x19844e3840912aa 0x67c7ce82e9033a))) (q (q (w 0xf4c0ff807300f6 0x3afc07a42e9869e 0xba405c862118a6 0xd3c1e98b7301c6) (w 0x6540ce819f0cb6 0x7fc00b8d5703be 0x1a6a174c1db1f3a 0x1c2438782330aae)) (q (w 0x11d417480cf069f 0x6540ed819f1c16 0x102420c82f687a7 0x1d841378754895b) (w 0x163c43e82510142 0x262c0fe83050422 0xc6c256843f072e 0x2aca137c0cf09ee)))) (q (q (q (w 0x121c07a8865074e 0xe9a256ce9d0912 0x13d430a43a78832 0x67c1e984ad04de) (w 0x355c0ef8067032a 0x76c7ce801700f6 0x9be7d681ff05d2 0x13445cd8d010b1d)) (q (w 0x22b41df898b10ca 0x16a4273861487a7 0xba413784e307a6 0x7fc039807b1f3a) (w 0x76c0338195033e 0xea456480ec84df 0x14c419680f9071a 0x118430a82cf06b6))) (q (q (w 0x235c27385110a2a 0x8cc48587ef09c6 0x13a406786f50c2e 0x1c1407a81471872) (w 0x1c3c23a848b091a 0x6540c48e0b0b52 0x76c137800300ce 0x171a07cc19f0e16)) (q (w 0x162c01985291656 0x9e409b89a109ca 0x141409680ef09a6 0x67c0c4870b01f2) (w 0xef403f40f984de 0x318437542cf8752 0x16141c389be85d3 0xfa432489a1110e))))))) (q (q (q (q (q (q (w 0xc4ea802f0932 0x4ea017c26f016a 0x15cc2b682cf187e 0x100c0a980f50246) (w 0x67c05a89d5005e 0x9bc0018195033a 0x3e4632402f83b6 0xd6e1b283508277)) (q (w 0x15cc1ad84f31a29 0xbc09d83af0ade 0xc03f81db033e 0x10a2017c19d04de) (w 0xbe017871301f2 0x1ac461865b0e31 0x76c07c81df032a 0x67c3284365805e))) (q (q (w 0xbc03b81db00ce 0xbe1b286f509de 0x36a013c421004d 0xe1c32440db8282) (w 0xf4e09b815e86cb 0xa5a201cbad0c59 0x18e2214c75f1db2 0x15bc76084999186)) (q (w 0x9bc001813b0806 0x76c0cf819d032a 0xfac6dd8b2a895b 0x16b425d85570282) (w 0x1bec36c870f04c6 0x3b046d580f90e12 0xc09d84030ade 0x67c0ce819504de)))) (q (q (q (w 0x9a21f5c4ad03b6 0x3b041f58373015a 0x67c201856f1bce 0xc0ed8195033a) (w 0x1852134c13b04de 0x287c03f82cd1186 0x67c0a08cdd08ae 0x163c0ed800300ce)) (q (w 0x654137813b04d2 0x19bc25b42cd833a 0x15cc06784750a9a 0x28a21b9c3c31186) (w 0xdcc03f83af1a4e 0xb3412580b506b6 0x16342c785470976 0x9bc001819d033e))) (q (q (w 0x9a409d80f903b6 0x121c06d84f6859b 0xefc2b785730b02 0x9a4166841d10ca) (w 0x3e4137819f0276 0x9a6017816103b6 0x373c21383650631 0x2cac27b84891342)) (q (w 0xb3c3168303060e 0xc61f856f0ada 0xbae1758b2a859b 0x1bec18cc3750e11) (w 0xa5c1fc884a86b7 0x1bec36c870f0e02 0xc201856f0a52 0xc20189d3019e))))) (q (q (q (q (w 0x36ac1f38de704a2 0x65400184030ade 0x58411e82cd0276 0x76c13780f9005e) (w 0x9a411f819f033a 0x8fc16680030932 0xbc0b08269047a 0x6740ed826f01f2)) (q (w 0x3bea166c13b033e 0x18b42b743658772 0xacc17584f686e7 0x37942b98b370922) (w 0x26841b283730b06 0x8f411f813b059a 0x67c017816104d2 0x9bc00181db033a))) (q (q (w 0x29b4381402f81f2 0xd746f281588277 0x67c0ce826f0006 0x13c424a415983b6) (w 0x382c0ac82a30246 0x76c01780f9033e 0x340c2b94159832a 0x3a42c7808d0b76)) (q (w 0x23e46e78f51016a 0x9c41528ce51342 0xb3c01380e8847b 0x3bc0918d071f0a) (w 0xa946728003047a 0x1024041402784e2 0x230c21f807f10ca 0x196c0ac80271bca)))) (q (q (q (w 0x6540ce819f00d6 0x3e4137800303be 0x3e42013c1db005e 0x1962035c003016a) (w 0x9c27884ed0312 0x20e017819f03b6 0xb9418d838905a1 0x13c404182cf055a)) (q (w 0x674137802f0006 0x92c128863a805f 0x9bc017802b005a 0x382a013c027019e) (w 0x3a82017c217091a 0x33c77340839be6 0xbc04181e681f3 0x6540cf80f5042e))) (q (q (w 0xe741bc402f804e 0x5664ab80f48107 0x22089c1131cad 0x36240a0819d9b0e) (w 0x44c07a88db04d6 0x1262d080488283 0x33ec3a282ed0f31 0xaf42d0874483b7)) (q (w 0x141432a423d9246 0x3a0438442698bca 0x23dc07a426f8c1e 0xf0c2b942bd823a) (w 0x25ec0f342cd8432 0x36a40808da685a3 0x1212172c1e703ca 0x27d41b38a911aae)))))) (q (q (q (q (q (w 0x3afc08d815705d7 0x26d41758b2086cb 0x84c5aa80ef09e2 0xd9e294839085d7) (w 0x1bd21f5c4f50df9 0x309a201c0f70ba2 0x109e3a282511d3e 0x16b222bc53d1751)) (q (w 0x1b642f6825b087a 0x12463848a350aae 0x34e443344998df2 0xdcc6a6843d150a) (w 0x84c24c8d0f14ba 0x1c3c0718053003a 0x13b422b8f9d0933 0x84c5898bb11a32))) (q (q (w 0x1bd4201801d1386 0x7f469c83e8895b 0x174c7b78373087a 0x13c422984990a7a) (w 0x14c00e821301c6 0x3d2427681db09da 0x62410984ad04a2 0x1bd4201801d1386)) (q (w 0x1e841b5869c83b7 0x270c0c48cfb084e 0xdae00e84ed04a2 0x1eca1b9c47d1b41) (w 0xdac1b9875105da 0x13b42b68c2b0a52 0x13141288f490246 0x6240ed8b730552)))) (q (q (q (w 0x7410984031386 0x3a7c38341db8dea 0xbb60b385d910aa 0x84c0ed840303cd) (w 0x19c415441db803a 0xfac0ed86fc86d7 0x1bd417686f883b7 0x79c0f2818901ee)) (q (w 0x46c15182511f52 0xbb610781e70202 0x1c1438388d7018d 0xb6c0b385d912a2) (w 0x1be401c898b061a 0x23407783af086e 0x23437e84ed01d2 0x2cd414285850b06))) (q (q (w 0xdac1518cdf1ee2 0x46c082811f0dea 0xbb410780f70202 0x379469c88688073) (w 0x127c21c83c70566 0x122427684531ede 0x174c154808d05ae 0x30ac09182a3050a)) (q (w 0x270c68c80530dfa 0x83c07882ed0072 0xa8c071828a8073 0x3c4080811b06d6) (w 0x1d2a063c20f01de 0x60438785990922 0x1bd42b68d0f1f52 0xa2c5898db90246))))) (q (q (q (q (w 0x14c07880ef01c6 0x60406381e71386 0x31e107803903b6 0x217a080c37b0ee1) (w 0xe40c080c70bce 0x182410780f103b6 0x18240ed403983b6 0x13c47a78d50818f)) (q (w 0xe437e82131efa 0x1524793411b818e 0x84c68b80f5023f 0xe408d84ef05db) (w 0x1c242cc870f018e 0x3aa4152403983b6 0x139c01c40c78412 0x46e45b801c8073))) (q (q (w 0x1e20edc6630e0d 0x1bf203ccca70a72 0x165c3ba40398072 0x34ac527430d803a) (w 0x84c4218b730552 0x746dc82ec86d7 0x13bc27a876b0b4a 0xbb601c82710e12)) (q (w 0x624294864b05f9 0x368c2068ba90f3a 0x2c4c3b584f109da 0x9c400e8cfb0426) (w 0x3daa17ec2ed0072 0x103401381e706ca 0x84c3b5836589e2 0xdce01c82711626)))) (q (q (q (w 0xdcc2d283650ee1 0xbf445d82131626 0xbb601c827105da 0x3dcc6d18c530929) (w 0x337a17ec2131626 0x9b401781e306ce 0x84c27882fd04a2 0x13b43cc879b0236)) (q (w 0x33ec3b58cfb0f42 0x78a17ec03905da 0x36a401781138226 0xbb408d821305fa) (w 0x9c089411b8072 0x44e1098da905ca 0x44c00e84f50bfd 0x102405c41138072))) (q (q (w 0x163c5a583f305cb 0x4de09b81510b3a 0x79a176c6090039 0x84c4e182fd804e) (w 0x3a842358d6e86cb 0xbac37e43678426 0x3dac6728157029a 0x84c089802706ce)) (q (w 0xbae01c82ed06ca 0x3624531827119c1 0x224c37e84ed09e2 0xd94109811305d6) (w 0x23fa175c03905da 0x1bf421b805109da 0x79444583af1bca 0xbac0cf8dd31126)))))))) (q (q (q (q (q (q (w 0xbb410988c306ca 0x14601c811b0226 0x1d9c3b582690c99 0x2a141c38de51de6) (w 0x32d427289d107e6 0x19c6ea84e909ce 0xe5c282802f03ca 0x1446c283651116)) (q (w 0x502089c2130072 0x37540f281131c02 0x14141b28d85005e 0x44e02880390426) (w 0x7402884e704d1 0x362c05c411b8226 0x3d406d8da71c26 0x36446c984c912ae))) (q (q (w 0x742eb8c3904e2 0xe408d80e30226 0xc3208dc05109ca 0x506028811309ce) (w 0x1440a084e70eed 0x255c6d38a628283 0x30e408d814104e2 0x50208dc0510072)) (q (w 0xe408d817b19ca 0xd7c07a411b80a2 0x46c107820900a2 0x139c18687768237) (w 0x2bc408980510236 0x298a08dc0510072 0x34c45b68f73026e 0x148453a8d3700d2)))) (q (q (q (w 0x13a465a8d890bca 0x138c272801d09ce 0x144089811b033e 0xf7400040398072) (w 0x134c2c78b4b0b6e 0x67c53a89d104f2 0x6400b89ae80a3 0x460088f528033)) (q (w 0x44e1b6814f1b0d 0xaf208dc39f10e9 0x1c3a09bc9b1029e 0x181c38086d9062a) (w 0x50414a86fa8283 0x394c4e84141819e 0x1c1b680550226 0x7a409b8b4a8227))) (q (q (w 0x1f1a09bc19f03ca 0x4dc04d805f08de 0x67c002811303d2 0x203412888708227) (w 0x114c27684b50ea6 0x33c02f846f0dea 0x7940f580f70072 0x2b320a7c19f03d2)) (q (w 0x39a41f082098972 0x56c1bb85670726 0x4dc089824104f2 0x42c008801913a2) (w 0x47429081c501ea 0x9a60cf81e903ca 0xa564e881711cd1 0xaf60088019033e))))) (q (q (q (q (w 0xed42c784211ddd 0xd142b3822d1a6e 0x337427b82bd07aa 0x3d4134880d1c76) (w 0x4dc08980190216 0x7144e881e9023a 0x4760cf81e50a42 0x1f1c0f4c4f10df9)) (q (w 0x53c5be8039023a 0x5c4777411d87d6 0x114c4e880190022 0x2405a8140829f) (w 0x13c451181eb029e 0x44c37e84f509da 0x3ae404f80ef04a2 0x3cc13c819f04ee))) (q (q (w 0x359c08741418072 0x3c40e48ea9192e 0x5c60898008821f 0x39a40e4cfa908a5) (w 0x67c0898171016a 0x160c4d9820882e3 0x7244e885210716 0x2b4019802b051a)) (q (w 0x43c5be81410072 0x4740b88241033e 0xc6a019c1130012 0x272056c07f0716) (w 0x270406a8411059e 0x120c734806b00ca 0x3d40568077042a 0x114c27b89d10a42)))) (q (q (q (w 0xb401a89ef027a 0xe401989b10012 0x2df408e81410226 0xb60f4819f021e) (w 0x13c42298295152d 0x44c0cf86fd09da 0x4600880190006 0x14a410b811b0ee9)) (q (w 0x2f407a86c50ece 0x440b084f5192e 0x1cc03d81eb0386 0x9440a0802d1ba6) (w 0x4608e819f0072 0x12bc53a85b70b1d 0x85c5318e531a6e 0xc40cf80f101de))) (q (q (w 0x394c6ed4019901a 0x39a2016c98f045a 0x13c40a784530162 0x1bf403d8113033e) (w 0xb410680f51c76 0x1cc03d83eb0032 0xc4406819d1ba6 0x67c08e80111696)) (q (w 0x9bc37d40118072 0x7ac27380cf038e 0xe437e84f11446 0x18bc3b0401981de) (w 0xb6067875d0eb6 0x2c22019c0f31649 0x10244cf406b881e 0x2f61cd843a815b)))))) (q (q (q (w 0x672087c2fd03c5 0xd1403f411b8062 0x11c4229407f8696 0x3cd208ecc1f068a) (w 0x14a473f413d84fe 0x10fc046886c8283 0x9ec570408d8812 0xde2828036829f)) (q (w 0x1752086c10d019d 0xac4314417189d2 0x70e2cd8384833b 0x1fc205fc4e5017d) (w 0x169c14b41c9800a 0x82655180ce83d3 0x28a020c5a10081 0xfe41ac40a3919a))) (q (q (w 0x9061568560845b 0xe92134c5a71221 0x166423d426f800e 0xa560928462851b) (w 0xe0215ec1530a6d 0xf0c05d42cf8b32 0x5560aa85b68177 0x14ca175c0cf0851)) (q (w 0x2bb406d42ed84f2 0xa3c067829681b7 0x82610482c085fb 0x33a020c5550081) (w 0x167c1bf430d97e2 0x62b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094496220117393614),(6,9335043359741414219832),(8,133603213631566),(9,131955221250102),(12,824256600022032462),(13,32340684347767820887728146),(14,136352395354240),(16,8929210537655454359691),(17,93696215596106098189680687),(19,1121499123834839191),(20,8966171583096624423118),(22,73148646198845036336513074),(23,9298280512273448853676),(24,1094478076094898315),(25,9335142475223409205418),(27,1139547611097399374),(28,12953509966),(32,1035928528602734689),(33,846853145309220565352855535686),(34,37783396492986988307562525),(36,4464634536726975152184),(38,16644571318),(40,626471111014292578127358386349),(46,693273021172001792512934199306),(47,1859759),(49,4722848400468722704410),(50,136355885326525),(52,139103321989277),(53,9335169527061702992077),(55,7932924208295196278922),(58,1540279456911474758),(60,579403089887133717005141950511),(63,8966104024149914738822),(64,117659959230615),(65,576514084792098841),(67,1558296054712647706),(68,128657490829387),(70,1139534415480955031),(71,1695790),(72,1572920),(73,576511335945879578),(74,1094496219781619895),(75,1558296054712647754),(77,133605830647955),(80,8590467132),(81,1053963273782313099),(83,8120705079),(84,12766200854575686836250),(85,1892464),(86,1139534415481462988),(93,5050921698178590426475167734767767),(94,12987084355170791555159),(95,1085468127456837766),(98,1139544861915750605),(99,869295345544511648),(100,9335065932723656450247),(102,1121528813466951794),(103,1572993),(104,76473745663680668939722921),(106,121508719665298),(107,8855473083357954695207),(108,12987084355170791555097),(109,73148720008355277063020683),(110,8043712773423704948874),(111,1540278906820018198),(112,15100780697),(117,114852565058373786924490781),(118,222104838832168),(124,15975745159576307638319),(125,1540279456911474710),(127,990912320115400731),(128,1135039061318180942),(131,1117024664621465777),(132,104581012674759272432328730),(134,1121528813467213953),(135,1121499123901980838),(136,16913399937),(137,133603213631635),(141,8965964399369407094918),(142,73450877604221746274427030),(143,9335174029561348759733),(147,626472924439766858985140256943),(150,139104932995244),(153,5132063721736688653471193010454680),(155,1094477526070411414),(157,138553499271261),(158,9335147007963584536757),(160,74055008477087649086537784),(161,73148646149317538956542123),(164,37478951172067865624117276),(165,183623744045126),(167,1139531114798792861),(170,73450582465323217091780786),(172,8892199941622461792428),(174,9187577560622870315190),(181,7969961829223347151000),(182,138554572914817),(184,133606837543093),(187,9150512907648506642489),(192,138554573062273),(193,8634058113479887781935),(194,13893107889),(195,3837386685927263756335),(197,8389140509),(201,117659959230487),(206,9335147007963584798933),(208,770185911937196079),(213,9335119983616437485783),(214,4722911466257004249113),(216,576527280542253112),(217,15533194368767754649647),(219,316950131222090942203143397464),(220,7707632599821051413454918989324364),(225,1585335794821431325),(227,3539072),(228,8486470650642897944723),(231,59822521210098784730594229708680224808),(233,569514684465991780937687752726),(236,465521978879489530049099808910),(237,1053901691399135279),(238,626472924366146514227314466984),(240,7342836464707931695615793362001999),(244,175929444278332),(254,9187491979034602627275),(255,842273747645841542),(259,1892558),(260,1135039059909247105),(261,1094492919233421465),(264,3440768),(269,1085491218207965337),(271,8965694149300729634845),(272,76472601740338977031028882),(276,3408000),(278,37782879876059936313393181),(280,60487216347533177735584826015986638892),(281,3473536),(286,74962034901242087692312619),(288,118210990121095),(290,1013416031312847005),(294,38690090862199362336251929),(302,15089729419808250069021),(306,1747465378990456861),(307,9187514500331140137160),(308,1441220607819128861),(311,8634062628076712550547),(313,7708172398800220013494626989596701),(324,76473561092630749182853276),(326,4612194984015327404092),(328,15705383139),(330,9298244509317503328425),(332,21475369016),(341,891425033308082321392344514600),(350,76473745411448850015985837),(352,138555110064257),(353,8634058124473125273682),(354,12765561280206010277917),(355,576524531696156754),(357,544999334170386520),(358,1121523865665069209),(359,563013732679901276),(360,7637861874807835115655),(361,563016481593065532),(368,8590467128),(370,76472860120839754557309066),(371,63145347830456800377835441619514777626),(372,916146356987535491015058538524),(373,11807051246234491912304),(374,626472622208284932630570762413),(377,73148720008353628869181578),(378,8634062630277010899082),(382,21475369020),(388,16107184253),(389,614076596982460083579682824349),(390,103916399558785),(393,3506304),(394,544997684231733304),(395,53330676506653),(396,16106659900),(399,4722884455657577725994),(404,8486484144393913065499),(407,846778493180615152768106184710),(410,2842752),(413,1837521980254421017),(414,1925326),(416,70371898638374),(423,1135039063197220968),(426,70375656841263),(429,16107700284),(430,123158255870139),(431,1139543762806513837),(437,1121528811319910560),(442,7583834172),(444,70375254491224),(446,4722884429816101527578),(449,1932092074401251350),(456,563013732679901244),(460,1837521980254511180),(464,111829881547431942942285874),(465,136904298913952),(467,1139534414541709485),(468,136903762043084),(473,576527279736946744),(477,104878595014158172287361079),(478,136903761952921),(480,3506368),(482,101716906614956),(485,69521536658088626178605256),(487,8389140539),(488,1121515066753458342),(489,71333560175304735051579531),(490,972895730905047175),(491,3948013092329243402269),(492,235850546364486),(495,8154375214670621786268),(498,111230326070596813047300186),(504,4722830402015615115286),(505,8966153571994233585811),(506,233651523108934),(507,31133086873885328309346329),(510,222659494027357),(511,11208228911),(512,136349643120727),(514,1121528811319795872),(518,8486331036855090684078),(523,8855486620552029077654),(529,481918149437308975),(533,9187564043223428407462),(535,76473745663667472048791724),(536,576517380843626538),(537,4612231016110881251387),(538,12765628834750780792858),(539,117657945956491),(541,1585337444088905816),(544,6369300608055669179713394143805487),(552,9335174031210683621558),(554,7018312956572548321169490475343898),(555,76473745663680669208248497),(557,576524531696025650),(563,75264635367604908268863694),(564,75264635336085756714582188),(566,9335174031211086225629),(569,4427691511730084937772),(575,614089896642359503180113969304),(576,891425031574052344718489354278),(578,995409330391179406),(585,4722888963654446407730),(587,9150670557825929183400),(592,4722884447410435317786),(596,4362559517),(601,130305953980587),(607,139104395559032),(608,68725987049560),(609,1085491219751690440),(611,37480832969660159670714408),(613,74962293209710013011329184),(615,123709555220633),(618,8929070911222122463402),(619,2353044268041280957057245622231069),(620,63144820787416098778774548763889860667),(621,70373106745400),(623,130307833176253),(624,73753441168080973772538068),(639,76473450488742895968469198),(641,4722852930459380867114),(642,139104932995265),(645,3088512),(651,136904768463029),(652,576519582752784426),(654,5132048863433349210006662137102540),(658,9335174031208602861721),(662,1974378),(663,1089987120515678387),(666,8590319658),(669,921139219441970303187357696050),(673,576529479565541436),(678,3383424),(680,972895727079022663),(683,131957099831405),(685,963875881964191800),(689,93698687838108845269540886),(696,136904298733725),(700,9335174029561348718773),(712,76473708738656327737770163),(713,11807033199947460640833),(714,1139540460647653546),(721,4722911482202137485337),(725,8486466157489234174016),(727,213308745809960),(728,1121528811319943328),(729,224853617901608),(730,481918149437284378),(732,73450582442805770187129014),(733,1008927827197239452),(734,3547451),(735,1139545412208001192),(738,121510397894811),(740,3547421),(741,216057524879400),(742,220455571390504),(743,3187043),(745,1139547611231617208),(747,16913465473),(750,869298094256513184),(751,9335097460120473878689),(752,3547439),(753,3186995),(756,9187577558973267247304),(757,76473708689116180872913050),(758,8117553796211801292946),(759,626471110792823555704424341674),(761,3547447),(762,3383611),(763,119857236893723),(764,34760233245086644238106650),(766,2842939),(768,136904298954956),(769,136355885244595),(772,16644964481),(773,12885434424),(774,626472622208523650349258973356),(775,3547457),(776,27179778124),(777,378344151349018630),(779,3408064),(780,9150449853946866901047),(781,139101174472872),(782,28723617905),(783,95666102394935),(785,1687665),(786,22750593100),(787,68725987041368),(789,981883135527706767),(792,3514711),(794,13356005721448725102666),(795,3416411),(798,3514715),(799,15033442417),(800,123709555318987),(802,16107962497),(803,3514721),(804,986403780672577675),(809,8929278100444950724658),(811,3449191),(827,576510785384693830),(838,1099011915446534354),(849,9003105606939157643476),(858,72842503516234865525325911),(862,9334921796641973665952),(874,1117015867252736089),(957,8892199938872944361518),(992,1094495120471548102),(993,2029367053930761338902),(994,2941231),(995,73450729886136376067539078),(1002,3449209),(1007,1925166),(1009,38690090808156164995727385),(1013,131956831207521),(1014,1966177),(1015,3481959),(1018,132504036917312),(1024,1360143716006092842),(1025,103366642720795),(1030,1094478076094898346),(1033,166033168457775),(1034,133605831188693),(1038,166041960792238),(1039,1094477525801844870),(1042,1135043461982617785),(1048,139104596893867),(1052,106115288629401),(1056,3481935),(1057,1085473625350676640),(1060,3449143),(1064,707150362641645626),(1066,3416379),(1069,102814874558598),(1073,139103321989273),(1074,139103322218696),(1076,1139531116141191322),(1077,100063276130355),(1078,139103322202272),(1079,3481903),(1081,3383607),(1083,1445686270402904086),(1086,3449175),(1091,139103053766856),(1092,3416445),(1094,9150593972441799458873),(1097,869297544769192109),(1098,1139516821147631770),(1103,1139547611231699122),(1105,2842967),(1112,1139547611231748312),(1115,138555109933185),(1116,16644833409),(1117,136355549806721),(1120,252231818856939542),(1122,1085473624679514269),(1123,1139543209829310624),(1125,15100805213),(1127,8929260079443331440723),(1128,1134992872366907451),(1129,13208413754460270542886),(1130,128650578813027),(1131,133056611278947),(1133,869297544702107818),(1134,3481969),(1139,1116994424628682904),(1142,3449203),(1143,1094495670428688586),(1145,8486484158686758821927),(1148,98967926169768),(1149,2066283061725920313382),(1151,8633918497494601515146),(1154,32340684347767820887670790),(1155,13872496542762679066649),(1156,138555109056627),(1157,3416435),(1158,1974318),(1159,1360145915297783846),(1161,576496490458243114),(1166,175930249584699),(1167,4612231017210325770269),(1168,1116976274834137143),(1169,9150639005139001606187),(1170,11585073224686030372890),(1171,108202661326189092844003375),(1172,3121467),(1177,139102985822269),(1179,9187460452737296728210),(1180,105561236906039),(1181,1139531116342493384),(1184,139102986346675),(1185,9335174031210683580598),(1187,3481963),(1190,11585073225236054728730),(1191,109411771653779054783848495),(1192,3416427),(1193,139104060145781),(1194,1103514963975757970),(1195,1085473625686335657),(1200,1139544860908855483),(1201,14020088508102268911676),(1202,123709823819987),(1205,1013428127551529110),(1209,7084252354570109820987),(1211,995413729243398294),(1212,1058469622188753101),(1215,972895731106144403),(1216,1013430327178846411),(1219,123709622509772),(1221,136904298930380),(1224,120410617782426),(1228,123709890977992),(1229,8486326530506415587462),(1236,106115020226720),(1237,74960522106096258303393944),(1238,131956025802831),(1239,1094477526070509718),(1240,1094477526070542490),(1242,869297544030929050),(1244,9335169527061367455961),(1251,1139544861244612796),(1253,136905573990569),(1256,1094498968359362743),(1261,4722848418613416312911),(1262,563003285842837578),(1263,1121520016703504534),(1264,8634067138824709456076),(1265,76473708734137883092770989),(1266,11806492703664504242205),(1269,1099011914909311159),(1285,118761685926023),(1286,13355929156955920621615),(1288,1013416031648415897),(1289,1139544862318485692),(1290,15101296729),(1291,3947873480190435123238),(1294,75264635363109005894017224),(1295,136904298954967),(1297,8486331036855090659496),(1301,13208413754460270772294),(1302,869295345343209638),(1303,102814740209692),(1308,1139547611231781084),(1313,9298276039463033012434),(1315,1121528814004240556),(1316,1121530461929537689),(1318,7121285486199667286183),(1319,1085473625149415592),(1320,15100805209),(1329,8633923006042299809964),(1334,138553095626845),(1336,1085473625149415596),(1337,132504104632497),(1338,133605831123122),(1340,9335151511563212128460),(1341,1842040971433844776),(1346,119861331779735),(1352,1139540462862344379),(1360,9335169527061367193780),(1361,136902151184556),(1368,1085473625619144864),(1370,9335174027361318961352),(1372,103366642786331),(1373,1139531116342124698),(1374,1094495120403849351),(1376,139103053611165),(1379,8929206035155875692742),(1384,118207567044679),(1385,76473708765686721662124212),(1390,1139516821147566234),(1401,73148129640483477639479442),(1406,70729097265498520244568235),(1408,1058452027854921882),(1410,8929264583050610270409),(1412,9335169527061703000269),(1417,1121502422705299632),(1418,1139544862318362829),(1421,1966286),(1427,1139547609687875765),(1428,8929070911221921120426),(1429,1090000867967975594),(1440,1094498968963309715),(1441,139104597278893),(1442,130306826453197),(1443,9335174031209609765079),(1444,1441220608355999797),(1445,1094478076094898330),(1447,1139544862318100653),(1451,73450729886136926427529384),(1452,819738705199775883),(1456,846779545691775003),(1457,9187564044322335940742),(1458,1139544861915488429),(1462,1139516821147631786),(1464,111230362982074064168689772),(1468,1121529913046376658),(1469,851282596369686674),(1470,1974350),(1471,1666430276136091730),(1472,1089990971155439762),(1474,8633913996085943459883),(1475,626472622208523650349258932396),(1476,12618090910408166268950),(1478,8966090515553747280019),(1485,139104932864160),(1486,1139544311153000629),(1487,1139544312226742453),(1490,69521167673662056447795350),(1492,9335151511563211866289),(1493,623997044361322215168565248160),(1496,131953543487662),(1502,131956429209654),(1509,563016480385097753),(1510,114852675792881974466011165),(1512,123709890822301),(1514,100615582834826),(1515,1139531114798727325),(1517,981904030141407378),(1519,120960977551507),(1520,1966159),(1521,1094478076094881962),(1524,106115557032093),(1525,139102986313901),(1526,1121529913046163637),(1527,1085473625753477297),(1528,106115557187752),(1529,103366643761299),(1531,94905289007702009469853725),(1534,1966304),(1535,1695841),(1538,1139531116342476954),(1540,1103514961828012178),(1546,8966135548799832473746),(1551,1094498968963571890),(1552,1094498968963571893),(1553,73450582456316567458594962),(1554,8634085135073625366571),(1557,1139547611231748280),(1559,486447588594540586),(1560,599232499111764944048062873734),(1562,111829918476942290041921591),(1564,1085473625619234989),(1570,1139547611231699154),(1575,1080994218401956017),(1580,8634058074443668545626),(1583,1035947225669755014),(1586,16107962574),(1589,9298276039463032791218),(1593,16107815009),(1597,1008906379673067574),(1598,123159128309824),(1600,8486466149785069477952),(1602,102816753819818),(1603,995415378779332754),(1615,131955221282874),(1619,85768014356507),(1623,136354475917432),(1624,1139544862318100657),(1626,1974499),(1627,1139547611231781052),(1628,8486321992267675230262),(1629,869297544769216672),(1631,9335151511563211866284),(1632,626471413208682846405227020459),(1633,76473413397078220452782240),(1634,7121289991998317871264),(1635,869297544567799968),(1639,9298172442926029996188),(1640,1121502421899878560),(1645,7969961829223346929810),(1646,130304208887976),(1647,9187577558973266985127),(1649,1657391190910009447),(1650,1139516821147680944),(1653,1121528814205739184),(1657,53332488683585),(1659,1121524415823773900),(1660,1687649),(1663,9335174003719671251113),(1667,1121523865061171383),(1670,83571004678233),(1671,134704335896755),(1676,8929061902373466046630),(1680,123708749643929),(1682,1121520015226929305),(1684,1103511113872875695),(1691,9298276039463032750258),(1693,4612208486566060294173),(1696,108203104088588605979025455),(1697,74960522106096258035064984),(1698,1139516820879220912),(1701,106115288719532),(1703,108202698242195238399959087),(1704,599232499111769452597506064552),(1708,103371053301484930229534799),(1709,75264635363083714307678375),(1712,136353267253361),(1714,9003105606939359002838),(1721,9150675058121249792105),(1723,846824135148410040490903928854),(1726,13355924648408021327914),(1728,1008927823371657368),(1730,9187564022332975931565),(1731,103366643605651),(1732,8633945524040772264110),(1735,9335115474518849102011),(1738,968375087236792473),(1740,1139543211641249949),(1742,9335169527061702738093),(1747,842273747646120104),(1761,113643749955257346237980728),(1763,1099011914909573335),(1764,1094495120471548039),(1765,990912328102273181),(1768,1090000867967713355),(1769,1094477526137757831),(1771,10403111055),(1772,1835087),(1778,9187491977930661314694),(1783,85222285721734),(1791,76171514204269011489185972),(1793,126457662332999),(1796,1892458),(1798,1013416030842986649),(1800,11437499272096421175318),(1802,1094495120404078731),(1803,846779546028318867),(1808,8486484121854260568154),(1811,1139544861982597307),(1815,9150620988537844391975),(1816,1094495120403939478),(1817,1094502817254269129),(1819,3800281511003225972778),(1820,1139544311555645621),(1831,1099011913835569335),(1837,69521278372144197561409710),(1838,224308761469021),(1844,8966135553199758000274),(1849,1121529912375124149),(1852,123709823746201),(1858,1139547611231649980),(1861,1121502422705283232),(1863,136904298823840),(1864,136904298946720),(1865,136904298463389),(1866,76473745668179318281838764),(1867,950361788171845811),(1868,1139544311153205436),(1869,11142315362309506523183),(1871,11585037196439035723823),(1875,1139544311555612853),(1878,9150688575524651630772),(1879,76473708765680674817933492),(1881,1139540463197847709),(1885,1441222253865263145),(1891,75264635291046463315312792),(1895,76473745663672971553325268),(1896,9335174031209408135340),(1898,9335137985368885264541),(1899,4908922536848503224489126426689708),(1901,1139543211641364653),(1904,136904768684089),(1911,119857237680263),(1914,4612122918722896109608),(1915,134702188298408),(1918,9187564034979037544632),(1928,9003105606937009922230),(1929,950362888019001491),(1930,15975934336601597329455),(1934,16913268865),(1943,8855491099955487432747),(1944,869297543963713689),(1947,1085473625686311072),(1949,1139543209829400749),(1960,1080994214576505000),(1963,9298276039463033053394),(1968,9298212957725321977899),(1972,1139543212446720173),(1982,9335133471322756522158),(1993,1053939631262097546),(1998,224),(2000,7121294493398720585878),(2003,1966311),(2006,1966315),(2007,235),(2008,131955221004312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573787 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb20eec20d03b9 0xedc6e4420d81e6 0xd2e15a80de85db 0x1f8a1acc48908a5) (w 0x148a1b2c0fd08ee 0x9c412489610b8a 0x1261cd804886cf 0x224a1b6c9390ded)) (q (w 0x259428e437391ce 0x1554035840913c2 0x1ac0568039061e 0x11740a543778aaa) (w 0x21044a38d7d02d2 0x28b21bdc5fb10de 0x5a474f80f70312 0xe21bfc5e10b7a))) (q (q (w 0xe163cf83818646 0x36744f1845300a1 0x1461388039061e 0x1c0a1d2c5bb092d) (w 0xe161c2801d0b42 0xe1400e84090bad 0xf1e2eb801c876b 0xf861c283b50885)) (q (w 0x13fc05685bf12a9 0x1394028895709a2 0x25841388039061e 0x17ac05983b51522) (w 0x27821f5c3c7070a 0x278c1d38b6d0c06 0xe418780f519ba 0xed45488961070a)))) (q (q (q (w 0x1bc5794403878e 0x152c46d85450966 0xc3c7be8195149a 0x1be54889610072) (w 0x83c0048dd31d5d 0x2cc1f5806f0806 0xf1c13885eb016a 0x2c22037c3b5070a)) (q (w 0x83e2f689e11682 0x255c319825106fd 0x380c09780f500ea 0x1bd41cb82d71ed2) (w 0x13a421f86ff0792 0x3a9c0148345065a 0x114c3838377041e 0x1be430484e509c6))) (q (q (w 0x394071806f0e1a 0x741da83c707c2 0xa61c28039061e 0x13443018fa10b1d) (w 0x2a141c28987162a 0x16c05f406f8052 0xd84037834d000a 0x742eb8029150a)) (q (w 0x3562037c385087e 0x10fc43e8397130e 0x1c2c46b8d7d0cca 0x4bc24d85d71612) (w 0x6241bd823a817f 0x1bd409780bf0a4e 0x741c280a509d2 0xa438082df0e0a))))) (q (q (q (q (w 0x139424d84530072 0x298c0bd8d44817f 0x1444ab8da701ea 0x126c05f86f904e2) (w 0x14b4272801d0bae 0xe1407186d900de 0xb7c0ed86f880df 0x12ec26487071b12)) (q (w 0x2fe37a87010072 0x2fc2c581c10819 0x742eb802909ca 0x5ec53982a1053e) (w 0xfcc0c48e68817f 0x367437c80790002 0x1bd407a828300a2 0xc3c28384e9091e))) (q (q (w 0x351443283ef01c6 0x1c1c16f84e508a6 0xe4014870109c6 0x1bc00e85d7017e) (w 0x134c0ac4051870a 0x2fc6a280510b0e 0x2f84037801d0bae 0x9fc5ce401d8072)) (q (w 0x231466784ca80a3 0x5f4153815b118e 0x1d3c2cb875080df 0xa4037838480f3) (w 0xffc0634029803a 0x74014877b0516 0x2fe6a582a480df 0x1be00e802900de)))) (q (q (q (w 0x2fc4014801d017d 0x175c00e884300de 0x7401488430d7a 0x1bc12280f480df) (w 0xa400e8843070a 0xa65f08038803b 0x1664376401d803a 0xfc437f406f8de6)) (q (w 0x11ac2b940bf8e0a 0x84c272840c818f 0x1c0a0acc029003a 0x13a401441db8702) (w 0xa41b5801c841f 0xa40bd8158848b 0xe5c1d780be82b3 0x19c0ef842b07a2))) (q (q (w 0x3d400e810d0072 0x76c122817f02fa 0x79a0acc1590052 0x5ec37a815907fe) (w 0x91400e810d0426 0x14b20acc02903b6 0x17840b486f9025e 0x43410786f5038e)) (q (w 0x7401481db048a 0x14146c2802e853f 0x1c1a017c01d0052 0x1c3c37c86d917ee) (w 0x4340e387010b7a 0xbc10784e30dea 0x76c122850501c6 0x2fa1b0c01d0052)))))) (q (q (q (q (q (w 0x79c21f8067072e 0xa7c1b080f71332 0xc3c283848b04ce 0x56c1098039021a) (w 0x6f4071802f0516 0x9140ac8b130a0a 0x139400e802903b6 0x44c145402f8052)) (q (w 0x341c28b8dff1bca 0x91407180290a0a 0x540ac8b1303b6 0x84c01781e503c6) (w 0x13a45b14039803a 0x78c00a80290072 0x74109802f03ca 0x3bc1078a22802b))) (q (q (w 0xa401784e5002a 0x1c3a00ac01d0426 0x1d200ec605123a 0x364386402f9c06) (w 0x1bda01cc7031172 0x36637d80bf802a 0x1c320acc94101e9 0x1c04381870f1796)) (q (w 0x68c29341db8d76 0xdb438641e38692 0x84e30c8726841f 0x9163828dc30e19) (w 0x56c51c42678a16 0xf3c37c415b9d0a 0x98c3a8428b8e1e 0x121214fc8d10dba)))) (q (q (q (w 0x3241c643618c56 0xe3c6f783e68193 0x23bc1a28a0b05e2 0xdae72e843a85e3) (w 0xdb635d82050e19 0xfc21bbc1eb1b2a 0x1aec37f8193073e 0xdfe20e870e86f7)) (q (w 0x1bea1c0c0cd0bad 0x222430b43859a76 0x1c3c1f7870901d6 0x1bec5e886d910ca) (w 0xed600a8e0909ca 0xf1e00a891f0df5 0x13c437e81e10585 0xb3c114852912a2))) (q (q (w 0x13ac27287090b32 0x266438083ef1c12 0x140a0f0c8650e1e 0x13c426a86fd0252) (w 0x258c37c825116e2 0x1a7c2de863704e6 0x8a429489090cde 0x155c167854d038e)) (q (w 0x266438083ef0e0e 0x7843858bd10db2 0x1c3c3848599076a 0x17f44a641e190ca) (w 0xb1612d8ca7058a 0x782022c18d0089 0x2fbc15241e189d6 0x7e435d80e50552))))) (q (q (q (q (w 0x1c3437b81eb041e 0x936199824c876b 0x187a0f0c4e503c1 0x139c1e543c982f6) (w 0xf860f0843d07a3 0x1c34153825105a5 0x1c141f783e10792 0x93437f870f03c2)) (q (w 0x21942eb89090d76 0x1c0437b870b0e1a 0xe1436c424d9332 0x93413387088793) (w 0xfbc35d81f90792 0x1c340f0870f17a2 0x1c2c43289090bae 0x7ac508424d8dee))) (q (q (w 0x944131855d0df6 0x11dc2a682d30d1e 0x383407a42678e16 0x2ac410d826b14e6) (w 0x1c241da838501ca 0x11437c824d04ce 0x266438083ef0dee 0x1c145e886d90e1e)) (q (w 0x24242eb870d03c2 0x1c341e3870b10ca 0x219438789990e02 0x1163858bd10db2) (w 0x33c1f785290a85 0x2f4436c86fb04c6 0x1bfa10dc8650e1e 0x1c041cb83af0d6a)))) (q (q (q (w 0x1c2c0f087051332 0x7ac26d424d808a 0x11410d824d0ade 0x5437d8263019e) (w 0x21943878bd10db2 0x5437d82630632 0x2f4436c88650e1e 0x25c0948dd08437)) (q (w 0x1bfc37a83331002 0x14a425d8a1d09de 0x3ac2be857f0e0e 0x187431e85e104c6) (w 0x71c2a6869f0e16 0x3ae38287090b32 0x15bc017c397005d 0x27c5808aa309da))) (q (q (w 0x287437f83330942 0x258c2be87070a52 0x153434f861d0c62 0x1282133c7090b32) (w 0x1bdc37f81930ac6 0xebc27683ca85a7 0x13bc37a80fd05a6 0x99c1288d250be6)) (q (w 0x86c37b80eb0df6 0x9cc37c83ef008a 0x1a7c385861d0c7a 0x16f44cc87010a9a) (w 0x1c3c3848599038e 0x1b640f0870510ca 0x2d841d042d397a2 0x4a450e86ff0942))))))) (q (q (q (q (q (q (w 0x235c16784a70a52 0x94416987070aae 0x1be407586fb04ce 0x16f44a8890b04e6) (w 0x71c114863d0d3e 0x1c242cc861d0a9a 0x1c3c4cc870107de 0x1c2c5e886d910ca)) (q (w 0x1bdc02281e10e0a 0x139c16140eb8436 0xf4438086ff0666 0x784385899907de) (w 0x3ac27180eb049a 0xb142d886f8849b 0x4341d186ff0666 0x266438083ef049a))) (q (q (w 0x2f4436c88650e1e 0x86c37b80450e16 0x62c37d404581d6 0x1b64432870f008a) (w 0x2d5c37b404597a2 0x87c3f786f91a9e 0x1bf437f86f50466 0x123427384c309d2)) (q (w 0x2664380857308ea 0x1c145e886d90e1e 0x10f428488650702 0x1bea075c04503c2) (w 0x34ec28380f502fa 0x7ac29485650a82 0x86c26186a28437 0xacc18380eb052a)))) (q (q (q (w 0x10f42718453102a 0x2194387899907de 0x1140f08bd10db2 0xac427184e081d7) (w 0x3ac1d180451332 0x86e0758e8f03c2 0x9441318f370df5 0x86c29485410a86)) (q (w 0x1b6438783ef01d6 0x1424432838117a2 0x32d46b240eb808a 0x1144cc84e70002) (w 0x93610f86f88437 0x86c1b7855302e2 0x2664380838101d6 0x2f4436c88650e1e))) (q (q (w 0x992075c0450a12 0x353c22784790b9e 0x1bf400086ff124e 0x1bec00a86f70a12) (w 0x13bc37a84ed04c6 0x14a4167857d0e0e 0x2f4436c899907de 0x153434f81e10e0a)) (q (w 0x1c242cc82330fde 0x11407588650e1e 0x1c34224815c8437 0x73407e88d308ca) (w 0x393c04a8e5a82bb 0x5840ae86f7049a 0x2f4436c89990e02 0x8cc3f781e10e0a))))) (q (q (q (q (w 0x219438787090b32 0x256022821b01d6 0x1bd404f81a10495 0x1bdc00084f50126) (w 0x27ac12886a3065a 0x114c4b188150a3e 0x78438283ef0e0e 0x1be410d854d0d3e)) (q (w 0x1b644cc8701043e 0x1c3c384859917a2 0x3ae02280eb10ca 0x1bd437f8e030129) (w 0x3ac27684ef0002 0x11602281e11332 0x1c3204ac28f0c15 0x33da075c60906f6))) (q (q (w 0x2fac0aec419082a 0xccc4a982c68343 0x4bc43585f883c3 0x1bd401986f9194e) (w 0x784067802902ea 0xccc0a6815302ae 0xa422587048053 0x21942458beb083a)) (q (w 0x55c65b8beb0342 0x1024380870702a6 0x32dc385402997d6 0xa40a981570343) (w 0xa456386fe8053 0x32dc20a886505aa 0x2fac204815302ae 0x1cac19984d68053)))) (q (q (q (w 0x7863b4873f0dc2 0x233c3a383bb012d 0x78437b81870f16 0x1dcc0c38736812f) (w 0x1bfc37a80970f4e 0x13b456380db1aa2 0x121c16a84ef05e6 0xb6c294856510ca)) (q (w 0x11d40148b2b0b16 0xfbc0a680ef01e6 0x32dc20c8415083a 0x2fac204815302ae) (w 0x25e45180de8053 0x7ac22282a10121 0x2a82014c0290ae6 0xb62048c0f30002))) (q (q (w 0x24427882bf020e 0x5f4204815710ca 0x2460a98beb0052 0x2fac20a802915a5) (w 0x41e079815702a6 0x24408381850001 0x10d2048cbeb0812 0xfd41194107866a)) (q (w 0x61e29e89ca830b 0x1bdc0f0c1f30129 0x4220f9c6bb0df6 0x28aa084c3130c7a) (w 0x86e3c58793056e 0x87e37d84a90df1 0x24cc61a424d8db2 0x98e4858855129a)))))) (q (q (q (q (q (w 0x1e4410d8e210f19 0x124c3b9421b8ef2 0x8ca132c7670ed2 0x18242d142679082) (w 0xa3e1d3860084e7 0x1e3c3d683a10f49 0x3ab2161c7810f6a 0xa3e5a180f3051e)) (q (w 0x35cc37f84a107c9 0x18ac2428c5f0ad6 0xb0c27e84751dde 0x84411988ed11ba) (w 0x16041f78015019e 0x92c1238189013e 0x13c425d815104f2 0xb0e147841d0812))) (q (q (w 0x25dc064838906c1 0x10541a883a70586 0x9e45f9824b048e 0xa3c20e840902a2) (w 0x3e600a80f88193 0x62401684f50dea 0x14a41878019038e 0x162c27a8015019e)) (q (w 0xb0e27882790192 0x13d416180270031 0x9e407980c91542 0xbca00cc4ed061e) (w 0xe9c266813901b6 0x9e147840904f2 0x944c5802907a5 0x43a012c279074e)))) (q (q (q (w 0x57c014816f0ace 0x4d412580250076 0x3cc550858b09ee 0xa3c20e8279074e) (w 0x2e2012c019004e 0x86a01dc24b17e6 0x84431b865708aa 0x77c5d28d5b0c2e)) (q (w 0x13dc384817303b2 0x27c12383ef019e 0xd4401d824b0056 0x55c0a8841517e6) (w 0x9c00c80250b02 0x9e4147841d0812 0x9600c86fd002a 0x99201dc9871609))) (q (q (w 0x92441881890a52 0x1d9c250809f0496 0x1da43b988650076 0x10241f78279074e) (w 0x128455c845a8173 0x33c1f782790666 0x156c1478529002a 0x262c243857303d6)) (q (w 0x10541d380f30a9e 0x219400a80cf004a 0x41c3bf40c9851e 0x27c2508015019e) (w 0x9e406488310496 0x9c01280b907de 0xa3c00a80cf0032 0x59440184348193))))) (q (q (q (q (w 0xf04119863d10de 0x9e406487210f5e 0x9405c84f307de 0x33c1478019004e) (w 0x2e420489ad002a 0x33c1478019004a 0xec4324019802a 0x10241d380250032)) (q (w 0x33ac4324019851e 0x3674269898b0052 0x9e41d3828f0032 0x163c20e82e48033) (w 0xc45a5811302a2 0x6613c8019101a 0x1292012c21d1975 0x1182013c2fb0602))) (q (q (w 0x174a014c119022a 0xe3a01dce85085e 0x3a6205cc33f0756 0x3c442b740c9883e) (w 0x1d24225874681b7 0x45665c8732820f 0x147c1b183dd0849 0xe6c0db41198b1a)) (q (w 0x1bfc3f5870d0e12 0x6a428487031176 0x128c32b89268273 0x99c0a584310422) (w 0x32040c2415f856e 0x56c01d416f819e 0x1d7416f816e8077 0xae4309416f8eae)))) (q (q (q (w 0xce41988d7d003e 0x112c21a814b004e 0x251c42082df13b6 0x7e189863d0466) (w 0x33fa013c26b17c5 0x34601380f501a2 0x14942e9898b1d8d 0x5437d414b8a7a)) (q (w 0xcdc08b890482e7 0x128c12381890a2a 0x8a448585350252 0x28412882e1036a) (w 0xcdc5bf41178e16 0xa40948905048e 0x8cc3f7844b063e 0x6d438282291216))) (q (q (w 0x1c2c050825105c2 0x33c37f81170dfe 0x13d437a84f10016 0xc3c008801502e6) (w 0xb42005c4ed0e0e 0x182a08bc31b002e 0x3c1684185802a 0xf3c3874117822e)) (q (w 0x1c3c12c86f8836f 0x5cc00a80cf0142 0x13b434641d98a7a 0x141a681d909e2) (w 0xee427385e8800b 0x7642788005055e 0x3c40ee81b6800b 0x139c0c281eb1a32)))))))) (q (q (q (q (q (q (q (w 0x337a0dbc4f102e6 0x7ac5118d510382 0x139c0db81850206 0x1427a84f102e6) (w 0xebc1ea40058df2 0x45a002c005030b 0x10fc17081eb03fa 0x5cc0058005019e)) (q (w 0xa5a08bc015030a 0x45c204840b053e 0x140b981c70c1e 0x6140058015019e) (w 0xc6a002c4e717fa 0x15409b411785c6 0x67c4e88e6900b2 0x944018829e80b3))) (q (q (w 0x6167ab8a0a8063 0x6de1388f130441 0x16345a18e9508a5 0x14f420c8ecf018a) (w 0x70a062c98b0772 0x3a2c2ee41c38736 0x7762098dca83b3 0x7520efc20105c1)) (q (w 0x8640f2420183f2 0x9961f7800c8437 0xa92133c0e51a41 0x32147c21d0a2e) (w 0x1b7a006c205073e 0x540994205814a 0xec0ae88b0852f 0x96612c84d882bb)))) (q (q (q (w 0x3bbc7398cdd0495 0x61c5c6896b00fa 0x9c400a8001196e 0x2d9422942b98812) (w 0x57429e8ed101b6 0x253a161ce73002a 0x307c38542c58976 0x1374156847e859f)) (q (w 0x1c1407586fc85a3 0x32fc29e8839002a 0x13d427782710546 0x3112075c4f309d2) (w 0x4e2169ce850b8a 0x91c16988e701ca 0x3ac09a8e17136a 0x13cc274805f1c72))) (q (q (w 0xa9c1518577002a 0x1514660405f84e2 0x5e40ba80f5004e 0x9e138805f02f6) (w 0x5ec13884ef197d 0x3ae0bd8c6480bf 0x4e637f839f0e19 0xb446c786090211)) (q (w 0x1bfc01380eb01ca 0x152c694817b1986 0x704124809f0a92 0x9c40bc80f500be) (w 0x13a4306405f89ea 0xa8c09384d5027e 0x9c138801500be 0x17c09a803280bf))))) (q (q (q (q (w 0x1f0a013c015004e 0x1bd431f873501ae 0x1aec041870280bf 0xfbc1af86ff0c8a) (w 0x54455082251522 0xcc0a682a301e6 0x21a041c271002a 0x27c2ef82b5012e)) (q (w 0x18c41a5408787de 0x62428986830bbe 0x1c041998087112a 0x89404184090326) (w 0x2a4455082a30aca 0x5442ee814d0a52 0x1bfc38580331062 0x20e0798271002a))) (q (q (w 0x20c40a6853d1a85 0x1bda043c271002a 0x25e35d870d04e6 0x14f435d870d073e) (w 0x114a075c6ff0a52 0x3ac0998c4502ba 0x6741a68015087a 0x20c043827117e6)) (q (w 0xa9c15e89aa81d7 0x3cc1388015054a 0x3a147a88d428213 0x3bc13880151522) (w 0x20c08480eb024f 0xf7c2f740eb804e 0x49c20480cb01d6 0x21c4da82470212)))) (q (q (q (w 0x3ae041802704e2 0x30e2099c3a704cd 0x4cc075850511ce 0x12438640eb802a) (w 0x3b6c3f640498e06 0x1bfc381804907de 0x12611281eb01d6 0x1242948b4f17f9)) (q (w 0x2ff2024c0eb04e2 0x12607580491e76 0xde439781ad0d95 0x4cc1bc879e8267) (w 0x32dc1f786d51176 0x339479d8157024e 0x3ac01380150dfe 0x12404382470312))) (q (q (w 0x3a12093c2710106 0x3bc079822b1b02 0x42409380eb136a 0x9c40418049010e) (w 0x12c40684049802a 0x32dc65f84511286 0x12413880150a7a 0x17c1bc40838a0a)) (q (w 0x13ac44a87030312 0xe5c21e80e90196 0x64c1f785050ae6 0x4a40918121004e) (w 0x177402480f519fe 0x9c404180151652 0x1c0d4405f8a92 0x2ca402f8a63028a)))))) (q (q (q (q (q (w 0x9c13880150a92 0x15b202fc0830092 0x3d467f81210246 0x3392043c04900be) (w 0x21c07881bb1ea2 0x141402f8e27004e 0xdc40258060810f 0x18610e81ca8097)) (q (w 0x48c2ba843d01d1 0x18407a8cff0242 0x91c0ec80cb0096 0x9c402f80870492) (w 0x12bc531404b8092 0x545948a91004e 0x12c59382710106 0x12bc0a2405f8092))) (q (q (w 0x2ca402f8c09000e 0x12c4b08a91164e 0x9c13880150106 0xd94382404b8092) (w 0x1bdc384870d0c12 0x9c37f86f50d76 0xd9a02fc0150096 0x1cd2030c5450336)) (q (w 0x64a041c6d100da 0x7e44604087802a 0x12438280fd097e 0x21c013805f0dea) (w 0x139402fc0bf0d76 0x25c09c8fb0810f 0x9c465f852909e2 0x21c02f804b0092)))) (q (q (q (w 0x12e02f84eb002a 0x17e365806d1aed 0x9c415280e517f9 0x21e024804b1072) (w 0x3d453182430b29 0x9c40bf84e30a02 0x20e46728087012f 0x21e02580270092)) (q (w 0x109404283690131 0x13447c981430006 0x6640df8e271426 0x29cc0ac80610382) (w 0x2b7444a8bfd02fe 0x339415280e5010e 0x1240258f311072 0x9e00a8271004e))) (q (q (w 0x141479785a51849 0x2192024c6f5047a 0xebc594803b0572 0x9c0348d250af2) (w 0x3d82025c01504e2 0x33c02487450b36 0x126383812f02c2 0x186383812f0df1)) (q (w 0x3d408483b10121 0xa9c26a819b0242 0x9c40138b6d054a 0x4a4067801500c2) (w 0x3d41868cc480c3 0x110c18384cb02fe 0xeb41608ab1130e 0x18409480cf075e))))) (q (q (q (q (w 0x26666380ce810f 0x3d40bf82950551 0x33c1608ab10132 0x34653980ce8133) (w 0xaec2ed887d065d 0x3f403683f702ce 0x5439d86ff0f56 0xc9408040eb819e)) (q (w 0xbe43ca80eb09e2 0x1ee436b898b1332 0x4c415480d10612 0xf0c06783970e0e) (w 0x1840438099077e 0x18dc2e140f18252 0x27c080805d086a 0x1b437982f909e2))) (q (q (w 0x3a4c272898b136a 0x1cec07a86d70f2a 0xf0c1f78397002a 0x406067822303d6) (w 0x4c408085990155 0x21c04c86ff0e0e 0x2ae078812900c2 0x1740ea88730b81)) (q (w 0x1b4404180d700de 0x34406780150e6a 0x1c1c09882f90836 0x2641e186ff072e) (w 0x7ac0948061010e 0xefc1b482b301e2 0x17609480610132 0x1e544c582f901d5)))) (q (q (q (w 0x2ac02e85990dae 0xf0c1cb87070262 0x4a403080870132 0x18404c83bf1332) (w 0x141c104405d8252 0x174153826d09be 0x26406780f10ad2 0x264012812900c2)) (q (w 0x110c0308129019e 0x111c5d580ce804b 0x96012844480bb 0x17c43188a511711) (w 0x7dc0c7801a80df 0x1bc0ea81d703de 0x17200dc0fd00da 0x6c36082250786))) (q (q (w 0x14247488743019e 0x4bc3a38079019a 0x6c1d186fe8037 0x1e42cc874b09ca) (w 0x1840128b851ec2 0x1c1c09780cf002a 0x962d880ce8037 0xa941538c850789)) (q (w 0x2ac401288b704e2 0x115c5944025819e 0x22ec1388579054e 0x6c02480250302) (w 0x6e09480cf002a 0xea408c82911161 0x32dc74283070196 0x2b742bc8b290a7a))))))) (q (q (q (q (q (q (w 0x60445d8271004e 0x33a012c0cf002a 0x4a401281110096 0x4bc37c86090036) (w 0x166c3d540258e0e 0x25c67240498f2e 0x421f405d9872 0x141c2688987015a)) (q (w 0x1354115812509ce 0x39400a82a1190a 0x33c0138271021a 0x1be42eb8add00ba) (w 0x6c01280cf021a 0x5840948707025e 0x3c7202ec8b90037 0x9402e85050036))) (q (q (w 0x1f146a0401b819e 0x166c39d40259002 0x17606780150e5e 0x33c030c5051171) (w 0x32c203ccf1d00df 0x33c0bf817d1dee 0x33c0dd8a728107 0x1cec2cb8738810f)) (q (w 0x26608685d6812f 0x1e40418087054a 0x20e0888079819e 0x115c043cbb1034d) (w 0x58430480cf002a 0x5aa055c08300f2 0x115c69283af0a5e 0x9c5d481c10c12)))) (q (q (q (w 0x1e406780150156 0x1c7c940ab8106 0x2ea42bc8b291812 0x21c22b80cf002a) (w 0x5405588bb08ae 0x20c03c8161019e 0x1f04273800080f3 0x69c1068ed68107)) (q (w 0x21e0dd80cf002a 0x277a055c06f0c89 0x14bc04380271b0e 0x33c00a81a70352) (w 0x12c16140878376 0x3a1465b843d19ba 0x33c304804b8446 0x32e71b8704815b))) (q (q (w 0x21c05684e50dee 0xa8c0f581bb0156 0x5840678015054e 0x21e03c81890036) (w 0x2ae2eb810d0221 0x23ec07e84e50091 0x7ac055818100ba 0x6c06782a70546)) (q (w 0x12604380790312 0x182461583591889 0x6f40d3829d00bb 0x1241388b7b00b6) (w 0x182203cc0cf002a 0xa0c07a807919a2 0x1240de80cf0222 0x16c02e80f480f3))))) (q (q (q (q (w 0x541388b7b034e 0x54c067829b037a 0x176088804900f2 0x14240d3840517e1) (w 0x33c00a810d019a 0x175c02e8049037a 0x33c00a809680bb 0x21e20483e680f3)) (q (w 0x21c14282510305 0x9c45bd805700b6 0x17406780150092 0x17478e806f00bb) (w 0x14f42348c4480df 0xa0c5bd81a700b6 0x5445d818104e2 0x17403781bd019e))) (q (q (w 0x21bc40040498092 0x16e0c682350bf6 0x1e402d8c6b0e15 0x116422980490036) (w 0x1be273872a80bb 0x3a4436d872d045a 0x1c1c02d873b17d2 0x5402e80cd0446)) (q (w 0xa741288f1d0036 0x33c15486f9019e 0x2fc202dcf1d0132 0x26402d82a90446) (w 0x16e2eb80cf1e3a 0x13943d585970f51 0x43420280f480bb 0x33c136826b00ba)))) (q (q (q (w 0x4344d480ce80bb 0xa04523850680f3 0x8b44a786e90976 0x251c03c84e70eda) (w 0x6343c582350bf6 0x1d1c39887a31d22 0x43406684e50f56 0x94400d80cf002a)) (q (w 0x175c78e805b00ba 0x33c04c82a680b7 0x16d202dc05b1e3a 0xa94128827d0652) (w 0x3d410e87a30e8e 0x264748817d02fe 0x33c78e84e500b6 0x3d410e8cbb00f3))) (q (q (w 0x3c7404c817d02fe 0x1b6a043c0cf00b6 0x9ac13e872707ae 0x87447982a504a2) (w 0x3f43998a731d22 0x139402d8099010e 0x21e06780151e3a 0x12ac39682df00dd)) (q (w 0x5439981151d22 0x33a037c0cd019e 0x9423a80f5051e 0x1741524025819a) (w 0x9407a821d00f2 0x17644a8806f0e0e 0x5fc272808702c6 0x16c78e809902fa)))))) (q (q (q (q (q (w 0x1c2a012c01b019e 0x942eb405b8a4e 0x3cec18588c6804b 0x141400a80f301de) (w 0x33c030802480bb 0x1be1388a6280c3 0x8aa03cc2df185d 0x5415382a301ca)) (q (w 0x33c2828087819e 0x33c5cf8a4f173e 0x7ac27281d2812f 0x99c02781cb0326) (w 0x1bfc291832d069a 0x1444e384150002 0x12400a80f50a8a 0x25c26884d3019e))) (q (q (w 0x945be830f00c2 0x1c1c4a78700809f 0x6c0b285d912a2 0x1472028c4bb16fa) (w 0x271c21f89870a96 0x1e43a140978812 0x3d404b80510e92 0x12ec26984d114c6)) (q (w 0x94024801b02c2 0x13c0308b7d061e 0xd7c53186f880a3 0x94067804902c2) (w 0x329c054404f809e 0x5942ec86370e02 0x163c03483ef0812 0x1845be830f0036)))) (q (q (q (w 0x14402780cf004a 0x13e06780250c36 0x33c00a80fd0ded 0x1be42fb823880a3) (w 0x1c1203cc5d910aa 0x6c03c816900a2 0x9c414284e504a2 0x1c12028c025019e)) (q (w 0x64a03cc0fd09ca 0x75404f80671c62 0x2154424870b0472 0x285c2ec85db031a) (w 0x1aec0fc807902d2 0x1bdc38386f90e1a 0x944282801b002a 0x14443680e504e2))) (q (q (w 0x960308025019e 0x307c28382c50e01 0x212438581d50326 0x17642ed818d12a2) (w 0x49407e81690196 0x3834151870503d6 0x298c37c84e5196a 0x5fc01286f70e0e)) (q (w 0x2df4030804f01de 0x6c0b080cf002a 0x88c30440258092 0x13e06782a3004a) (w 0x225411081b712fd 0x363c2b38051804e 0x298c0a8883111ce 0x33c034801516da))))) (q (q (q (q (w 0x21c2b3843e80c3 0xa8c20489c7038a 0x21544924079819e 0x59402585d90e16) (w 0x182436c80a50af2 0x1e437c87010dee 0x5403480e500c2 0x94024801b02c2)) (q (w 0x13c06782a70546 0x13e01286448097 0x2bf45b6404b8096 0x163c1828c4e80c3) (w 0x329c380840907d2 0x115c3854079813e 0x8ec37b8609031a 0x33c034801500f2))) (q (q (w 0x176442a80250df2 0x12c030801b02ca 0x33c02781610092 0x13e01281108097) (w 0x143402d404b8096 0x30aa030c32d0892 0x1c2c03cc89f0522 0x63405f80ce810f)) (q (w 0x327c04bc70b046a 0x1e40b285d910aa 0x94024801b0446 0x12c027827104a2) (w 0xa0c07a84f1019e 0x33c025804f04fe 0x26600d816480f3 0x1d1c25384fb1a81)))) (q (q (q (w 0x1d2c3a48727020e 0x21544a88657012e 0x1c2c04c85d90bb6 0x5403c8453113e) (w 0x94401280490036 0x33c025804f04e2 0x6c01286088037 0x6c276816c8037)) (q (w 0x9600d84e31736 0x940868fad0035 0x6c2718608804b 0xfbc131401b804a) (w 0x141400d8f1c804b 0x22e400d8645019e 0x188c047801b8036 0x34dc38540498e12))) (q (q (w 0x13e290870a8097 0x6c37a84e90091 0x12606d870a8037 0xa4a03cc01b0141) (w 0x343438640978036 0x2861a2870a8133 0x1c2a055c1970e15 0x148c38540ad8a3e)) (q (w 0x32e40f870a817f 0x10ea066c50906a1 0x14f438540cf8036 0x35e00d855e81a3) (w 0x1c2a06dc01b0ab9 0x14241a940eb8686 0x4061a4870a81e3 0x13f2084c51b0e15))))))))) (q (q (q (q (q (q (q (q (w 0x6c2bd410d8036 0x45600d857c8223 0x1c2a08cc19f0e15 0x68c38541218a7e) (w 0x49600d83788247 0x1c2a093c9d10e15 0x26bc38541319486 0x4d62848ac68267)) (q (w 0x6c209cc01b0a99 0x6c0e3413f8036 0x51600d82108287 0xc4a0a6c01b0451) (w 0x6c11941518036 0x56640a870a82af 0x6e20b1ca750e15 0x2d1c38541658036))) (q (q (w 0x5b628489b882d3 0x1c2a0bac01b1225 0x142461841799846 0x5fe610870a82f7) (w 0xb1a0c0cbed0e15 0x227c38541838036 0x65e6e3870a831f 0x1c2a0ccc5091b39)) (q (w 0x27ac385419b9ba6 0x67e406870a833b 0x2e1a0d1c5091541 0x305438541a78a12) (w 0x6b670a870a8353 0x19da0d8ce310e15 0x38cc38541b78036 0x6ee00d82e68373)))) (q (q (q (w 0xd020dece850e15 0x82c38541bf8036 0x71600d83548383 0x2ca20e3c01b1d75) (w 0x6c1be41cb8a12 0x766284835e83a7 0x2f320f7c01b0765 0x1f1c38541f78036)) (q (w 0x1ae284806a8413 0x1c2a010c5090041 0x26c38540bb8176 0x6000870a8137) (w 0x164a105c01b0861 0x16e4385420d8036 0x24e00d80928423 0x1c2a10ec01b0941))) (q (q (w 0x311438542219362 0x896458870a8447 0x2792114c46d0e15 0x6c28c422d8036) (w 0x5560aa870a8467 0x2f20b8c1710e15 0x4438540bd8036 0xb6284802c8023)) (q (w 0x1c2a09bc1370e15 0x6c1a7411b8236 0x8f62848b808477 0x1c2a08ec11d0e15) (w 0x1424329424385da 0x44e089870a848f 0xca03fc07f0e15 0x2de438540338a12))))) (q (q (q (q (w 0x56e0ad870a84c7 0x136a135c2f10e15 0x6c1bd426d8036 0x18e00d806284e7) (w 0x168a122c01b0489 0x61c385427d8036 0x9fe00d836a830f 0x1c2a0f1c1e30e15)) (q (w 0x32438540318062 0x77e00d81de8193 0x7a0a5c14b0e15 0x6c0af401f8036) (w 0xee01d870a82bf 0x1c2a05cc0b90e15 0x1643854185830a 0x316062870a80b3))) (q (q (w 0x1c2a140cabd0e15 0x6c12c415d82ba 0x966161870a8037 0x1c2a02fc50900bd) (w 0x4f438540838106 0xa164248144827b 0x8e2147c0a105e9 0x2941fc825b0376)) (q (w 0x44649481108377 0x1c1438388d51419 0x436239810c8473 0x1d243a38d410e4d) (w 0x1ca40c6802c8523 0xa4e43e8144805b 0x97202bc057017d 0x1d8c1cc82fd038e)))) (q (q (q (w 0x494302839b0de2 0xc8c0bb425d8272 0xa562738cae82ef 0x1e643b5815f0f2d) (w 0x57c1cd812482bf 0x13a427282950dea 0xfbc37f84e309ce 0x21dc106415f8812)) (q (w 0x1bec00482411242 0x6a447c824b016a 0x3da428380650312 0x65c167806700a6) (w 0x57c05089770372 0x3cc0e68887196a 0x19620784d301de 0x57e0d4809b07cd))) (q (q (w 0x4fc0fa85ab00e9 0x6a60a2887d0dfe 0xe6c3ac888d012d 0x183c0e686ff0352) (w 0x243c3a741b98286 0x17840e687b11c5e 0x28540dc420d8286 0x13a437a820d0352)) (q (w 0x32d40af832d0142 0xa0c12884e709c6 0x73476d8b430a52 0x139426980650b1e) (w 0x54c6758ab480cb 0x1940ad81a1081e 0x3b8404a406589a6 0x57e19187590916)))))) (q (q (q (q (q (w 0x7642048887006e 0x7843ac41a980ca 0xe5c1de80cf0d96 0xfbc204840f0352) (w 0x1940ec81390c86 0x27c1968c04819f 0xa440c681d30a26 0x11d424584e90dea)) (q (w 0x23b432b8529039a 0x2d0c27284e3028a 0x3b6c269858f04a2 0x54c2838065019e) (w 0x33e26980cf0b1e 0x6a639e821304d9 0x248c3ae80230f45 0x6a40c682350846))) (q (q (w 0x1bd40a185f30b7a 0x7640e684e909c6 0x33c0cc827904a2 0x68a011c4e500ca) (w 0x3aca032c0f304f2 0x57a067c28709a6 0x33c56080370a0a 0x21f402f40379b32)) (q (w 0xef437f8145024a 0x108401b83970752 0x6840678d9907de 0xde143802309a6) (w 0x17e01b82870331 0x1bfc00082bf0105 0x3b5409280bd072e 0x4e432180c90eb2)))) (q (q (q (w 0x17c2c783ef083a 0x29c011828709a6 0x7b474d814880bf 0x178417e8299038e) (w 0x1ec43d481430c1e 0x13a437a805f0ec6 0xdc06081470aee 0xde02e84e309ca)) (q (w 0x3cec11580e50749 0x134c07780f30b1e 0xa0c463817d0a0a 0x17601b8023039a) (w 0x17e04a825d0eb1 0x1a1c32f81cf0a75 0x7b40f885cd0b66 0x15dc27c80950107))) (q (q (w 0x5144768657028e 0xcc09481be8183 0x41c27486f501fa 0x138c2aa81cd0182) (w 0x35f409481ca8067 0x139c3a940c18eba 0x1d7413c844b0182 0x138c01987570e7a)) (q (w 0x55c4a380f3039a 0x1cf2019c02300ba 0x194109825104da 0x1c12032c4d30332) (w 0x1740e680650066 0x1d6c12b81d28067 0x20a032c3290dd2 0x7d405284e318b2))))) (q (q (q (q (w 0x13e412b822d129a 0x16f430781470aee 0x51447686570286 0xdc02e803300ca) (w 0x14a401640c18046 0x74c12884e30b16 0x7340608757014a 0xcc011805d09a6)) (q (w 0x29622586ea805b 0x162c29484e305d1 0x29404140c189a6 0x94413684e303ea) (w 0x19401686df0182 0x6340a2865711da 0x51c2bb84f90066 0xb6011805d006e))) (q (q (w 0xb2019c2050ead 0x7d4136402d89ca 0x1e42738c7c80cb 0x8a40ad408380ba) (w 0x1b7c01980c2814b 0x8c0a180790b92 0xce02e83ef006e 0x10fc24b82d70a0d)) (q (w 0x3bc019858f02a6 0xb404180a509a6 0x84c0a0873c8067 0x134c76d85890e9e) (w 0x2440aa40c1814a 0x36c0c484750a0e 0x17cc3ea839703a2 0x114c0a18145027e)))) (q (q (q (w 0x1943ad80fd09c6 0x6a413c858b0a52 0x30427284e90dea 0x20c05284d30066) (w 0x83c02e81cd005a 0x174041802d014a 0x7341074033839a 0x294019876304da)) (q (w 0xce02e802d0106 0x1d4a032c0950ec5 0x20e24d809502de 0x24404180950fe9) (w 0xe5c23a850709ce 0x1f54032813f01b6 0x13942948023028a 0xcc12881a10b16))) (q (q (w 0x83c02e802d09a6 0xb40d0805d039a 0x196269803304a2 0x73444684e702ed) (w 0x9440d0806500ba 0x20e01684d30066 0x139c000805f0dfd 0x19421282f90106)) (q (w 0x162c0d083ef06de 0xb401982510b1e 0x134c011803700ba 0x14c0d84023828e) (w 0xb60bc82cf0136 0xce14f89730ec9 0x36201bc12902e9 0x1c2438281c504d2))))))) (q (q (q (q (q (q (w 0x102420586d90e1e 0x1002029c3e90dea 0x160048bd5000a 0x55c43784ed1039) (w 0x4401080f080bb 0x13d402e405f861e 0x2f5402a805f00bb 0x1965ff870280bf)) (q (w 0x10dc002829301f5 0x154196806700be 0x6c1bf40058dfe 0x24c302869f0bee) (w 0xcb450f83ef0272 0x10742fb401b8e02 0xfbc21980930e1e 0x1c34384843f0e02))) (q (q (w 0x4403f86f90036 0x5437d832d061e 0xe1c1ea84e700ee 0x375c029401b800a) (w 0xbbc30284f50636 0x139c00d81350272 0xf54004838b09e2 0x6e02a8005070e)) (q (w 0xe1c00d8363087d 0x162738bfd000a 0x39e200dc38302a1 0x20418d83db05c6) (w 0x154042800f002e 0xa7c39e4053800a 0x14c5fe40338066 0xac406e405389ce)))) (q (q (q (w 0x14c001834d001e 0x1402a8085002e 0xf40e286f4802f 0x14e4c0831a807b) (w 0x14c18d864105ed 0x14c007803e80a7 0x5c1c5838709ea 0x132007c4ed00ca)) (q (w 0x3c001807d099e 0xe1c0328055000a 0x23411d403f802e 0x14001807d00ca) (w 0x3c27684e700aa 0x33405d804480a7 0xd8c2b9847500a6 0x1f4222843f0116))) (q (q (w 0x154002800f0006 0xfc00b838700ca 0x5e0668000801f 0x54201fc06d0401) (w 0x450f405387b2 0xec58a83a880ab 0x10b44f0405f81a2 0x17e000805e80db)) (q (w 0x66c0f5826d02e5 0x1fe0cf825110b6 0x20622f85510a29 0x20e1f48bdf016d) (w 0x261a01cc0390d75 0x216050826b12f2 0x22e0c48529009d 0xe3a01fc0fd007d))))) (q (q (q (q (w 0x1fc110407180e2 0x246282811e80ff 0x26aa00bc017190d 0x541b94093802a) (w 0x110401983748137 0x62468780ab0512 0x215427884ed1336 0x440018709029a)) (q (w 0x2bc1ee8005061e 0x139c27a86f5002a 0xc3c008828a800b 0x5412684130df6) (w 0xbbc1f4830f0022 0x3a3c16680e68157 0x1024242813105aa 0x1c05785ed002a))) (q (q (w 0xabc156830f0022 0xac27684f108a6 0x1d12015c0ab000a 0xac3f6879900c6) (w 0x114c37a805b0312 0x13b427384f109ea 0x440558005013e 0xa343a4402b861e)) (q (w 0x18e39e874b0ea2 0x4543b281e90f71 0x8dc2fa86050d3e 0x16c294818900c6) (w 0x13b422984e7015a 0x1c2f683ef013e 0xbbc015893b0066 0xc3c0088015000a)))) (q (q (q (w 0x1627880ab015e 0x54273803306b5 0xfb4007817a8057 0x1417780070006) (w 0x13d427880af0067 0x25ac4cc402b8056 0x1924007806500c7 0x8405a82ef07d2)) (q (w 0x192010c0050056 0xbbc05a83e90812 0x13c4019402b8042 0xc0bd40338056) (w 0xac00284f1000e 0x1617783e3001e 0x1bec37c83170db1 0x2bc00284090e06))) (q (q (w 0xac01080150066 0x9a436c400589ea 0x183c17586fb0e1e 0xfa4204840b0286) (w 0x1e5a003c2ef09ce 0x2ef437a832b038a 0x1c00284f10e12 0x6a003c4e709ea)) (q (w 0x99c37f82b50326 0x19420380630636 0xfb41f4832d001e 0x1e003800505de) (w 0x1437b803d0e09 0x1c12003c00709e2 0x3c540a1401b838a 0xae2728bfc8043)))))) (q (q (q (q (q (w 0x1bd400284ed0041 0x13c400380b509ea 0x1e05083e6800b 0x234a010c1e30059) (w 0x792019c31515a2 0xf608c819b0236 0x25413082030b5d 0x4e43028b4900f2)) (q (w 0x8940c3841680c7 0x89c1de809c80cb 0x14e15b8052813b 0x12a055c07706d9) (w 0x7e40f740af996a 0xcc03381d4816f 0x40402b403381fa 0x2ee1db803a80af))) (q (q (w 0x25ac15f800f0719 0x89424388868183 0x27c05440c38076 0x75c0c480608153) (w 0x492030c0fd124e 0x3ac13140c984ca 0xfec3128042819b 0x514092887d05fe)) (q (w 0xfbc09287028087 0x36619d827e819f 0x36e18e81fb0b66 0x14ea031c5e300c5) (w 0x16cc335868b0462 0x514476825304aa 0x1ee03d804081bb 0x22042c4090109)))) (q (q (q (w 0x98403c40e78146 0x2ee00080ba81d7 0x8da061c1690185 0x624294809f0222) (w 0x16e02d80ad07ce 0x284068816908cd 0x29e45a28588813f 0x144428a8529065a)) (q (w 0x3be0908a48815b 0x1c12078c32702c9 0x1c2079c12f0416 0x11341194071868e) (w 0xff418882b70c9e 0x191c1cd80bd0086 0x189c02140bd82a2 0x63c74b82228087))) (q (q (w 0x3ce079890c820f 0x111435d8397016d 0x2de382847710c6 0x63470880670101) (w 0x195c0a185f311aa 0x13a040c14511da 0x4f41088101034a 0x100429486ff0102)) (q (w 0x7e418a8245072e 0x1a3c05b80e50d76 0x11dc7d684530272 0x1be438487050e1a) (w 0x1f7a027cf9d002a 0x10fa040c705038a 0x1161d780c1008a 0x962012c0250439))))) (q (q (q (q (w 0x9637f8025018a 0x41c46a818d0159 0x1be400a84090122 0x1142fb80248123) (w 0x1c0437c814d0ae2 0x51447687050122 0x1c24311808108a6 0x338a012cf9d009e)) (q (w 0x1c14387870d0aae 0x20409c866f0e12 0x232c0fb404f804a 0x1c3c2ab85710db2) (w 0x18d407f85148123 0x23b446a818d03a6 0x1c1c0a68951028a 0x140fe8082815b))) (q (q (w 0x12437f832d005e 0x14a4056802d00b6 0x7dc380839107de 0x38c36c81bb04b6) (w 0x1c3c38385570122 0x5437c87090e0a 0x54431e863108a6 0x4e434f81430b7a)) (q (w 0x3e74012804f0102 0x1c1c07986f8804b 0x3e9c012c02509c6 0xbe0b084f6805b) (w 0x822024c16116c5 0x5840e4404f82c2 0x2060b088fe80b7 0x1ba041c16114c5)))) (q (q (q (w 0x1394016406f82c2 0x9600a86f7004a 0x6f2016c08b03a1 0x25412881eb0296) (w 0x3bc77e409186ea 0x17cc01640ad877a 0x1c2016c143027e 0x9840864071876e)) (q (w 0x59426040b7897a 0xc9c0f8869f1dea 0x29c04a83750272 0x22c1c840a7897a) (w 0x3061cd80c88117 0x17a062c12b1001 0x3c032405f813e 0x2de0da80b6813f))) (q (q (w 0x38e5ed8c870075 0xea072c05d1635 0x3846ec403b8786 0x252070c05d0dfa) (w 0x9437d80e106da 0x3be012821e81c3 0x1b62079c05d19f1 0x392070c0e101de)) (q (w 0x6bc26340ef921a 0x12ac06e82dd0846 0x8e409780950052 0x138c0a3870711aa) (w 0x39427c8577025a 0x1bf437d86f90aaa 0x9430b89510e0a 0x7402e81570fde)))))))) (q (q (q (q (q (q (w 0x9437d86f90272 0x4b200ec0ef01c2 0x74145805d814a 0x9437d80f30e06) (w 0x39200ec0e101ca 0x88a00ec01d09ca 0x8bc00e402581c6 0x2aec2598590814b)) (q (w 0x9ec0ee814f0826 0x72058c01d0162 0x9d400e40dd832a 0x32e065801c81c3) (w 0x7205ac0b50039 0x8fc00e40b38166 0x396125801c81c7 0x72077c2490039))) (q (q (w 0x2940c840f3849e 0x40608c801c81ff 0x72083c2710039 0x9dc00e410d8246) (w 0x29605288508223 0x7208ac8930039 0x4cc00e4119824e 0x47e548801c8237)) (q (w 0x72090c6490039 0x339400e41238302 0x4ae5eb801c824f 0x72097c19d0039) (w 0x30e400e413186ba 0x13e027801c8267 0x7202dc05b0039 0xa5c00e4135945e)))) (q (q (q (w 0x50642d801c827b 0x72040c0810039 0x258400e41478442 0x52e137801c8293) (w 0x72041c0830039 0xe9c00e414f82e2 0x46008801c82a7 0x7204dc09b0039)) (q (w 0x4dc00e410f821e 0x6600c801c826f 0x720aac1e30039 0x363c00e415b9db6) (w 0x16602c801c82bf 0x72005c00b0039 0x66c00e4027804e 0x146028801c82c3))) (q (q (w 0x72037c06f0039 0x1fc00e416983fe 0x44e089801c80ff 0x2200ec03d0039) (w 0x860508021030a 0xf607183dd0379 0x842a981590145 0x860bf81970142)) (q (w 0x444069809d01e9 0xc03e80d500da 0xa3c0d880071322 0xe52001c0a101ca) (w 0x1e03d8393047a 0x1b6486808f1635 0x88a03dcb4513c1 0x91a01ec18f007a))))) (q (q (q (q (w 0x31ec395407d9212 0x2760e287a8811f 0x1bda051c1b30289 0x55c43787051026) (w 0x18406f40d380da 0x13947d380d280c3 0x2c409540d381a6 0x85c082810e8163)) (q (w 0x36653d80d881ab 0x37604180dd034d 0x2541ba866f016d 0x3842bc40b78272) (w 0x9b206fc01901ea 0x191c18e80db01b2 0x197415540d982a2 0x7ac01485cb021e))) (q (q (w 0x1e404a826104be 0xa60a286570aaa 0x36e09680191bb1 0xbd41f6803501e5) (w 0x36c014870e806b 0x2c6c27c84e311aa 0x1bf406980150df6 0x3e2014c2070e0a)) (q (w 0xfbc204803917aa 0xcb401a89e1016a 0x235412381830312 0x50c38281510c8e) (w 0x33a01ac0150df6 0x9442ac858d138e 0xd42948079012a 0x34c00a86fb00d6)))) (q (q (q (w 0xa4386820700da 0x1c0a01acb1b067a 0x5b402d8007087e 0xfbc15a86ff0976) (w 0x7c0db8053094a 0x34c01a87010112 0x235438380290e1a 0x1bf419e814d12a2)) (q (w 0x1c3c103870500da 0x11c03180fe800f 0x14ac5a4807d0306 0x235430780070aee) (w 0xa4386833d0286 0x73437d82070e0a 0x13b4003c0d3002a 0x140b48080803f))) (q (q (w 0x6406e402980da 0xd627880068033 0x1401480b30011 0x43c05581e68053) (w 0x5437d816701ee 0x337c087403983d6 0x242400c8702808f 0x143c29480470fda)) (q (w 0x2c01487010666 0x7ac12880390dfe 0x1bec384809506ea 0x50c2f088d5002a) (w 0xd4382814511da 0x34c003806d003e 0x43a003c00709ce 0xadc030400b8432)))))) (q (q (q (q (w 0x7e2718c648033 0x1fa014c1eb02c1 0xc9400840358252 0x1c27180398e12) (w 0x1c061404783e6 0xa3c0a58b5880a7 0x17c632405b8362 0x264064405f800e)) (q (w 0x40402f83770e1a 0x7cc38186fb000e 0x56c00684be80bf 0xe746798c7307de) (w 0x1bec35d805f0dfe 0x3ac06c400d8e06 0x1c0c0ef800d0e1e 0x1c00886bb0df6))) (q (q (w 0x94400e400d83e6 0x40c07a405f83d6 0x2bc0a9811b009e 0x10fc50f8987070e) (w 0x4641678163002e 0x44c2728cb5029e 0x5e003810100da 0x340f980070072)) (q (w 0x4dc21b80808073 0x13e003810100da 0x35406f80b70e1d 0x1b4384802f08b2) (w 0x1d2030c5550e0e 0xf7421f8631072e 0x46402c8151065a 0x1842728cb51c06)))) (q (q (q (w 0x7cc027800d000e 0xe437f86fb008e 0x19c237811a801b 0x4bc196845301f6) (w 0x5442948631017e 0x1c341b68401027e 0xe437d86ff001a 0x1c02381f30202)) (q (w 0xe6003805c801b 0x7ca023c00700a9 0x1c006830f0022 0xb241408116801b) (w 0xb3c66d80cb0752 0xc3c00880a102aa 0xfa027c005000e 0x6ac08f403f850a))) (q (q (w 0x3401380850002 0x200fc01f000e 0x14e00381bd00a6 0x15604980b101d1) (w 0x1c3435d89070e05 0x14a404781390d1e 0x13943848053027a 0x340138107002a)) (w 0x141402a405d803e 0x1c006814f020e 0xab 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(1,188591534483705497915798472750237251050538722347073650),(2,14698537099),(3,115),(5,136901479940249),(6,1573016),(7,14161666199),(8,12281856078),(9,131955221250102),(10,1581239),(11,1085491219684507831),(12,7261949482789720653150694150627350),(13,15435489327),(14,103366442541170),(15,139103993184408),(16,623996741834741925980799418482),(17,139104395567159),(18,76473745587107379572523122),(19,16980295873),(20,100614374572089),(21,1892576),(22,68308773433751125872795686),(23,1080992568866095151),(24,76169078846690581281251389),(25,7261870225915882372859095769604143),(26,100615850967083),(27,94012606742575),(28,139104932995297),(29,9335174021314071699570),(30,9335174021863760420978),(31,4464575984431777832985),(32,1035928528602734689),(33,4612199482117128380486),(34,136904298913999),(35,1121520016904872142),(36,9187564044321865908271),(37,9298276030114096889970),(38,16644571318),(39,9187496482634095779992),(40,9335034404776009154716),(41,9335174024612271472828),(42,9335137991967230247064),(43,1098996516981465202),(44,1017933376915955826),(45,579422135007209662884344954994),(46,1139537714351816856),(47,100612964851769),(50,626472924366146531821647741042),(52,139103321989277),(54,46),(55,9335106449724656681007),(56,1121516718168154259),(61,8744810654212109779150),(65,1053945678844493871),(67,9335174026259458310258),(69,68308921007717462867148851),(70,1139534415480955031),(72,76473745533056480751525953),(74,532536),(75,175926223011896),(77,1116998822406758552),(78,1117019159478591535),(79,5132066196407472388682942389018738),(80,120410953375858),(81,1035858704312188975),(82,86322065752154),(83,37783138229571555762380855),(84,12766200854579914702939),(86,9187564028380088311922),(87,9298276038360434098290),(91,4612226512512260816961),(92,968391028141899890),(93,76473745551076932749303922),(94,2535600816404299764167285039292458),(96,9334597490184097898552),(98,11142315362309238022189),(99,1121523315305283751),(101,98415552807026),(102,1121520566727778418),(104,139104933027954),(105,182),(107,1693419988130136120),(113,12685041819),(115,8634067138824708964486),(118,222104838832168),(119,12617924762),(120,7707625170669437061222499319775321),(124,1950159254032228399),(128,12282388594),(131,16980123837),(132,134704335839346),(134,12013690994),(138,106115221569709),(141,100616455241842),(142,70730241089731879131857010),(143,139104060408001),(144,120410617757835),(145,136904365744242),(146,6510313560),(147,139101174431920),(150,139104932995244),(152,15033966781),(153,132504104665261),(154,10403012636),(155,100615649935474),(156,413),(157,138553499271261),(158,76473708774696121416556696),(160,10537361542),(161,432),(162,420),(163,100616723710066),(164,139104597278913),(166,416),(167,16174719090),(170,124259243548786),(171,424),(173,139104395952301),(174,9335174024612942643314),(175,1139540463198101697),(178,940872213216484013512659247180),(181,7969961829223347151000),(197,8389140509),(199,1139547610090455154),(201,117659959230487),(203,1099002568590942322),(208,1139547610761625714),(214,986406527370879090),(222,1139547609687883890),(224,968374537346556018),(225,12987070844371909402653),(237,1135043460573380760),(259,1892558),(269,1121496924475826326),(273,1139547610090717298),(289,9187464955233519591538),(313,7896026202250874249295),(318,544999332492271641),(357,544999334170386520),(358,1121523865665069209),(359,1017933926738837618),(414,1925326),(442,7583834172),(460,1837521980254511180),(576,891425031574052344718489354278),(642,139104932995265),(683,131957099831405),(729,224853617901608),(776,27179778124),(779,3408064),(787,68725987041368),(795,3416411),(811,3449191),(1042,1135043461982617785),(1060,3449143),(1076,1139531116141191322),(1079,3481903),(1086,3449175),(1092,3416445),(1179,9187460452737296728210),(1219,123709622509772),(1262,563003285842837578),(1290,15101296729),(1334,138553095626845),(1336,1085473625149415596),(1337,132504104632497),(1514,100615582834826),(1586,16107962574),(1593,16107815009),(1645,7969961829223346929810),(1712,136353267253361),(1738,968375087236792473),(1793,126457662332999),(2007,235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573787 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xe5c05180d70e71 0x624084816b03d6 0x1404294806f024e 0x47c0a4815b0d1e) (w 0x141402a80010272 0x54036805d005e 0x7c0068007004e 0x284204807a80ab)) (q (w 0x5aa02ec02702be 0x9c00a80510212 0x358413e801280a3 0x4f42948051072e) (w 0x41c27280530e12 0x5401380690d76 0x4e003800d00ba 0xbc02884d1130d))) (q (q (w 0x408f80130292 0x7c02a806900ba 0x34003806d004e 0x6600c806c8027) (w 0x159c0998a710545 0xb3c0cb8cdb01c6 0x53c00a805b0142 0x34017804702aa)) (q (w 0x7e229806d000e 0x3bc380813b0151 0x7540c48193059e 0x4c415181eb0146) (w 0x212407e8453000e 0x1c140a68637028a 0x1b400680150dee 0x1bfc0c98018808f)))) (q (q (q (w 0x21f432b8047003e 0x1c1453981451092 0xbc0a786fd0dee 0x3400a8007040e) (w 0x66036833d0026 0xb40ed80011429 0x3f413981f90042 0x1bf437b87050e1a)) (q (w 0x6410384530d76 0x1c0368013067a 0x13c4009c00d002a 0x3c49b80648033) (w 0x6840278223060e 0x5542738107037a 0x3401384ed08a6 0x26c037400f800e))) (q (q (w 0x27200fc00d00da 0x1b405186bb03f2 0x64007801f0312 0x1ce2010c01309da) (w 0xe5c01087310596 0x14a400f810919b6 0x114c0aa800f027a 0x9c27684e70e12)) (q (w 0x4c0068015000e 0x454041400f8032 0x75c0ea818903d6 0x3c4092401f80da) (w 0x7c0c9804f0276 0x4c438180fd0aae 0x2124382870f0e12 0x1b409c81450d3e))))) (q (q (q (q (w 0x139c2aa800f002a 0x4c00384ed08a6 0x22a010c019001a 0x1c00f81d704a2) (w 0x7c0228192803f 0x1c1c387870901fa 0x1b40a288490e0a 0x13b422984e7001e)) (q (w 0x5400980210032 0x3400a86f7001a 0x139c0198708801f 0x7e442486570dfe) (w 0x1c143868145007e 0x3c009806d0d76 0x3400a86f70032 0x484181842c801b))) (q (q (w 0x1c416780cb01ce 0x33400682430142 0x6b4001400f800e 0x3c05280cb000a) (w 0x341218071059e 0x114c0668123079a 0x27c05d4003800e 0x88c0868025076e)) (q (w 0x160068007031e 0x65c01e88690121 0x1bec0688c65000a 0x1c240038faf08a6) (w 0x3c053870e801f 0x1c0c37d80070e12 0x4b2007cfaf0e0e 0x380c02140138046)))) (q (q (q (w 0xc37f84e70732 0x4c3878703000e 0xd5c4ee40038dee 0x189c0b28611093a) (w 0x1204001870114da 0x3b42d982f90cbe 0x7c40f680c5015a 0x222432b886f03d6)) (q (w 0x185c0a28157012a 0x3c27c80130e1e 0x1c1c015870501fa 0x155437d86f70e06) (w 0x3ebc006800700da 0x8640434003809a 0x3e0038101001a 0x3403b811d0235))) (q (q (w 0x22009c0070202 0x50402b80970062 0x7ac41284530216 0x12c08d81370172) (w 0x340e080771b2a 0x1b2004c0070202 0x4d200cc251006e 0x1c3c00c81470316)) (q (w 0x8640078bd5003a 0x3ebc080800d0436 0x102007c6fb000e 0x6627280c10052) (w 0x70c05e80350db1 0x31cc32180190e1e 0xf3400986ff0272 0x1c1c0038011061e)))))) (q (q (q (q (w 0x56c07a40138e1a 0x419082150e12 0x40400681c11b2a 0x60038011061e) (w 0x437f801918e5 0x1c340038011061e 0xe6c00486fe8003 0x1c3409c86270c0a)) (q (w 0x4c000870f0e02 0xc37d8703001e 0xf0c0ae40019f5e 0xea001c00d000e) (w 0x12004c00d000e 0x114c01c80090812 0x47d7804d0006 0x139405b87088007))) (q (q (w 0x13400d855508b2 0x1bec37b87070e1e 0xe7d7806d0006 0x1cc02480c7005d) (w 0x86c10c800b059a 0x404006806d0786 0x160038011061e 0x1c04a805f06e9)) (q (w 0xc27287090013 0x23407c400b8df6 0x5c02c814f015e 0xc3c00680090e12) (w 0x1c00881430202 0x1bec005845300da 0x3ebc0008003000a 0x400a80d28003)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2573787 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1411,Z2348,Z3602⟩,⟨(R Z561 u79 79),Z1540,(R (R Z2673 u36 36) u50 50),Z3839⟩,⟨Z948,(R u40 (R u34 Z1917 34) 40),(R u119 Z2889 119),(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z1229 u72 72),(R Z2195 u59 59),Z3220,Z4120⟩⟩,⟨⟨(R u1 Z213 1),Z1437,Z2375,Z3686⟩,⟨Z624,Z1649,Z2710,Z3874⟩,⟨(R u82 Z1007 82),(R u40 Z2019 40),(R (R Z2960 u123 123) u125 125),Z4031⟩,⟨Z1277,Z2235,(R u63 Z3270 63),Z4140⟩⟩,⟨⟨Z406,Z1481,(R (R Z2484 u111 111) u128 128),Z3756⟩,⟨Z671,Z1778,Z2762,Z3924⟩,⟨Z1069,Z2094,Z2995,Z4054⟩,⟨(R u82 Z1323 82),Z2267,Z3432,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z507 u66 66),Z1515,(R (R Z2616 u55 55) u59 59),Z3801⟩,⟨Z816,Z1867,(R Z2805 u114 114),Z3949⟩,⟨Z1129,(R u98 Z2145 98),(R Z3096 u59 59),Z4076⟩,⟨(R Z1388 u95 95),Z2320,Z3543,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1421,Z2358,Z3616⟩,⟨Z595,Z1547,Z2682,Z3848⟩,⟨Z961,(R u98 Z1949 98),Z2912,(R (R Z3977 u15 15) u79 79)⟩,⟨Z1235,Z2205,(R (R Z3224 u125 125) u128 128),Z4124⟩⟩,⟨⟨(R u65 Z227 65),Z1441,Z2379,Z3716⟩,⟨Z650,(R (R Z1657 u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨Z1023,(R u40 (R u8 Z2027 8) 40),Z2965,Z4035⟩,⟨(R Z1285 u81 81),Z2252,(R u63 Z3274 63),Z4156⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1496 u95 95) u125 125),Z2488,Z3763⟩,⟨Z700,Z1790,Z2781,Z3930⟩,⟨(R u18 Z1081 18),Z2106,Z3004,Z4060⟩,⟨(R u82 Z1332 82),Z2273,Z3458,(R u82 Z1332 82)⟩⟩,⟨⟨Z516,Z1525,Z2623,Z3809⟩,⟨(R (R Z825 u72 72) u79 79),Z1887,(R u127 (R u119 Z2841 119) 127),Z3955⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u98 Z2154 98),Z3117,Z4104⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3572,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1426,Z2364,Z3620⟩,⟨Z604,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2693,Z3859⟩,⟨(R Z969 u81 81),(R u40 Z1959 40),(R (R Z2934 u59 59) u61 61),Z4019⟩,⟨(R Z1256 u17 17),(R Z2220 u123 123),(R Z3228 u125 125),Z4130⟩⟩,⟨⟨(R u65 Z237 65),Z1452,(R u63 Z2390 63),Z3722⟩,⟨Z654,(R u98 Z1739 98),Z2733,Z3883⟩,⟨Z1039,Z2070,Z2972,Z4044⟩,⟨(R u18 Z1293 18),Z2256,Z3325,Z4160⟩⟩,⟨⟨(R u65 Z443 65),Z1500,Z2525,Z3774⟩,⟨Z710,(R Z1796 u97 97),Z2793,Z3936⟩,⟨(R u82 Z1109 82),(R Z2115 u97 97),(R Z3016 u114 114),Z4064⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3495,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z542,Z1530,Z2636,Z3827⟩,⟨(R u82 Z907 82),Z1898,(R u127 (R u119 Z2849 119) 127),Z3959⟩,⟨(R u119 Z1168 119),(R u98 Z2161 98),(R Z3121 u123 123),Z4110⟩,⟨Z1399,Z2330,Z3578,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1430,Z2369,Z3641⟩,⟨(R Z615 u68 68),(R (R (R Z1631 u16 16) u24 24) u31 31),(R Z2699 u114 114),Z3864⟩,⟨(R u18 Z985 18),(R u119 Z2000 119),Z2947,Z4025⟩,⟨Z1267,Z2224,(R u63 Z3266 63),Z4136⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R (R Z1471 u31 31) u61 61),Z2435,Z3737⟩,⟨(R Z666 u79 79),Z1765,(R Z2751 u125 125),Z3918⟩,⟨Z1058,Z2083,(R Z2990 u50 50),Z4048⟩,⟨(R u18 Z1306 18),Z2261,Z3335,Z4164⟩⟩,⟨⟨(R u65 Z450 65),Z1504,Z2594,Z3789⟩,⟨Z721,(R (R Z1850 u68 68) u104 104),(R Z2800 u114 114),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u82 Z1119 82),(R u34 Z2122 34),Z3087,Z4070⟩,⟨Z1369,(R Z2302 u61 61),Z3538,Z1369⟩⟩,⟨⟨Z554,Z1535,Z2654,Z3832⟩,⟨Z924,Z1905,Z2859,(R (R Z3965 u15 15) u79 79)⟩,⟨Z1213,Z2175,(R Z3198 u61 61),Z4114⟩,⟨Z1404,Z2339,Z3593,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1412,Z2349,Z3613⟩,⟨(R Z563 u79 79),Z1541,Z2678,Z3840⟩,⟨Z951,(R u98 Z1936 98),(R u119 Z2892 119),(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z1231 u72 72),(R Z2196 u59 59),Z3221,Z4121⟩⟩,⟨⟨(R u65 Z221 65),Z1438,Z2376,Z3688⟩,⟨Z626,(R (R Z1654 u95 95) u128 128),Z2719,Z3875⟩,⟨(R u82 Z1009 82),(R u40 (R u8 Z2020 8) 40),(R (R Z2961 u123 123) u125 125),Z4032⟩,⟨Z1280,Z2236,(R u63 Z3271 63),Z4153⟩⟩,⟨⟨(R u1 Z421 1),Z1490,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3758⟩,⟨(R (R Z695 u6 6) u16 16),Z1779,Z2767,Z3925⟩,⟨(R Z1071 u81 81),Z2096,Z2997,Z4055⟩,⟨(R u82 Z1325 82),Z2268,Z3433,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z509 u66 66),Z1516,(R (R Z2619 u55 55) u59 59),Z3803⟩,⟨Z819,Z1880,(R u127 (R u119 Z2834 119) 127),Z3950⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2148 98),Z3111,Z4077⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3553,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1423,Z2359,Z3617⟩,⟨Z597,Z1551,Z2690,Z3849⟩,⟨Z963,(R u98 Z1950 98),Z2922,(R (R Z3978 u15 15) u79 79)⟩,⟨Z1239,Z2211,(R (R Z3225 u125 125) u128 128),Z4127⟩⟩,⟨⟨(R u65 Z231 65),Z1444,Z2380,Z3718⟩,⟨Z651,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨Z1027,(R u40 (R u8 Z2031 8) 40),Z2966,Z4038⟩,⟨(R Z1286 u81 81),Z2253,Z3317,Z4157⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),Z2499,Z3764⟩,⟨Z701,Z1792,Z2787,Z3931⟩,⟨(R u18 Z1094 18),Z2109,Z3010,Z4061⟩,⟨Z1337,Z2275,Z3488,Z1337⟩⟩,⟨⟨Z521,Z1527,(R u119 Z2627 119),Z3817⟩,⟨(R (R Z827 u72 72) u79 79),Z1888,(R u127 (R u119 Z2843 119) 127),Z3956⟩,⟨Z1156,(R u98 Z2157 98),(R (R Z3118 u123 123) u128 128),Z4105⟩,⟨Z1394,(R Z2327 u125 125),Z3574,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1427,Z2365,Z3632⟩,⟨Z610,(R (R Z1628 u24 24) u31 31),(R Z2695 u114 114),Z3860⟩,⟨Z970,Z1969,(R (R Z2935 u59 59) u61 61),Z4022⟩,⟨(R Z1259 u17 17),(R (R Z2221 u111 111) u123 123),(R u63 Z3235 63),Z4131⟩⟩,⟨⟨(R u65 Z238 65),Z1455,(R u63 Z2394 63),Z3724⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2736,Z3884⟩,⟨(R Z1044 u17 17),Z2076,Z2977,Z4045⟩,⟨(R u18 Z1296 18),Z2257,Z3328,Z4161⟩⟩,⟨⟨(R u65 Z446 65),Z1501,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3784⟩,⟨Z713,(R u98 Z1827 98),Z2794,Z3937⟩,⟨(R u82 Z1113 82),(R Z2116 u97 97),(R Z3017 u114 114),Z4067⟩,⟨(R (R Z1364 u31 31) u59 59),Z2298,Z3496,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z546,Z1532,(R Z2644 u123 123),Z3828⟩,⟨(R u82 Z910 82),(R Z1900 u97 97),(R u127 (R u119 Z2850 119) 127),Z3960⟩,⟨(R Z1176 u95 95),(R u98 Z2163 98),(R (R Z3122 u123 123) u128 128),Z4111⟩,⟨Z1400,Z2331,Z3579,Z1400⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z1432,Z2370,Z3644⟩,⟨(R Z616 u68 68),Z1643,Z2700,Z3866⟩,⟨(R u82 Z997 82),(R (R Z2006 u104 104) u111 111),Z2948,Z4028⟩,⟨Z1268,Z2229,(R u63 Z3267 63),Z4137⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R (R Z1473 u31 31) u61 61),(R Z2458 u16 16),Z3738⟩,⟨(R Z667 u79 79),Z1766,Z2753,(R (R Z3919 u15 15) u79 79)⟩,⟨Z1059,(R Z2089 u33 33),(R Z2991 u50 50),Z4049⟩,⟨(R u82 Z1316 82),Z2262,Z3337,Z4165⟩⟩,⟨⟨(R u65 Z452 65),Z1510,Z2597,Z3792⟩,⟨Z722,Z1852,(R Z2801 u114 114),Z3944⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),(R Z3092 u59 59),Z4073⟩,⟨Z1370,Z2307,Z3539,Z1370⟩⟩,⟨⟨Z558,Z1536,Z2656,Z3833⟩,⟨Z926,(R u40 (R u34 Z1906 34) 40),Z2870,(R (R Z3966 u15 15) u79 79)⟩,⟨Z1217,Z2185,(R Z3199 u61 61),Z4115⟩,⟨Z1406,Z2341,Z3594,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1413,Z2356,Z3614⟩,⟨(R Z564 u79 79),Z1542,Z2679,Z3841⟩,⟨Z952,(R u98 Z1937 98),Z2898,(R (R Z3975 u15 15) u79 79)⟩,⟨(R Z1232 u72 72),Z2198,Z3222,Z4122⟩⟩,⟨⟨(R u65 Z225 65),Z1439,Z2377,Z3697⟩,⟨Z628,(R (R Z1655 u95 95) u128 128),(R (R Z2721 u55 55) u61 61),Z3876⟩,⟨(R u82 Z1011 82),(R u40 (R u8 Z2021 8) 40),(R Z2962 u123 123),Z4033⟩,⟨(R Z1282 u81 81),Z2242,(R u63 Z3272 63),Z4154⟩⟩,⟨⟨(R u1 Z423 1),(R Z1494 u95 95),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3760⟩,⟨(R (R Z697 u6 6) u16 16),Z1780,Z2768,Z3928⟩,⟨(R Z1072 u81 81),Z2102,Z2998,Z4056⟩,⟨(R u82 Z1329 82),Z2269,Z3445,(R u82 Z1329 82)⟩⟩,⟨⟨(R Z510 u66 66),Z1519,(R (R Z2620 u55 55) u59 59),Z3805⟩,⟨Z822,Z1882,(R u127 (R u119 Z2837 119) 127),Z3951⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u98 Z2151 98),Z3112,Z4078⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2324 u111 111),Z3560,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1424,Z2361,Z3618⟩,⟨Z598,Z1552,Z2691,Z3854⟩,⟨(R Z964 u81 81),(R Z1955 u104 104),Z2932,(R (R Z3979 u15 15) u79 79)⟩,⟨Z1248,(R (R Z2217 u111 111) u123 123),(R (R Z3226 u125 125) u128 128),Z4128⟩⟩,⟨⟨(R u65 Z232 65),Z1446,Z2381,Z3719⟩,⟨Z652,(R u98 Z1735 98),(R u119 Z2729 119),Z3881⟩,⟨Z1032,Z2064,Z2968,Z4040⟩,⟨Z1288,Z2254,Z3318,Z4158⟩⟩,⟨⟨(R u65 Z440 65),(R Z1498 u125 125),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3765⟩,⟨Z704,(R Z1794 u97 97),Z2788,Z3934⟩,⟨(R u82 Z1103 82),(R Z2112 u97 97),(R Z3013 u114 114),Z4062⟩,⟨Z1341,Z2276,Z3489,Z1341⟩⟩,⟨⟨Z522,Z1528,(R u119 Z2632 119),Z3823⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1892,(R u127 (R u119 Z2846 119) 127),Z3957⟩,⟨(R u119 Z1159 119),(R u98 Z2158 98),(R (R Z3119 u123 123) u128 128),Z4108⟩,⟨Z1395,(R (R Z2328 u111 111) u125 125),Z3575,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1428,Z2367,Z3633⟩,⟨(R Z612 u68 68),(R (R Z1629 u16 16) u31 31),(R Z2696 u114 114),Z3861⟩,⟨(R u18 Z972 18),(R (R Z1984 u7 7) u55 55),(R (R Z2938 u59 59) u61 61),Z4023⟩,⟨Z1262,(R (R Z2222 u111 111) u123 123),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4132⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1469 u31 31) u61 61),(R u63 Z2396 63),Z3733⟩,⟨Z664,Z1746,(R u119 Z2739 119),Z3885⟩,⟨Z1051,Z2077,Z2978,Z4046⟩,⟨(R u18 Z1299 18),Z2258,Z3331,Z4162⟩⟩,⟨⟨(R u65 Z447 65),Z1502,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3786⟩,⟨Z716,(R u98 Z1828 98),Z2795,Z3938⟩,⟨(R u82 Z1114 82),Z2117,Z3071,Z4068⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2299 u61 61),Z3517,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z547,Z1533,Z2647,Z3829⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1901 u97 97),(R u127 (R u119 Z2852 119) 127),(R (R Z3963 u15 15) u79 79)⟩,⟨Z1210,Z2170,(R Z3123 u128 128),Z4112⟩,⟨Z1401,Z2332,Z3589,Z1401⟩⟩⟩,⟨⟨⟨Z194,Z1433,Z2371,Z3683⟩,⟨(R Z617 u68 68),Z1644,Z2706,Z3868⟩,⟨(R u82 Z998 82),(R u40 Z2013 40),Z2958,Z4029⟩,⟨Z1273,Z2230,(R u63 Z3268 63),Z4138⟩⟩,⟨⟨Z342,Z1478,Z2474,Z3739⟩,⟨(R Z668 u79 79),(R (R Z1768 u33 33) u36 36),Z2755,Z3922⟩,⟨Z1063,Z2091,Z2992,Z4050⟩,⟨(R u82 Z1319 82),Z2265,Z3339,Z4166⟩⟩,⟨⟨Z460,Z1512,Z2610,Z3794⟩,⟨Z723,Z1855,(R Z2802 u114 114),Z3945⟩,⟨(R u82 Z1121 82),(R u34 Z2131 34),(R Z3093 u59 59),Z4074⟩,⟨Z1375,Z2309,Z3540,Z1375⟩⟩,⟨⟨(R Z559 u79 79),Z1538,Z2665,Z3835⟩,⟨Z935,(R u34 Z1911 34),(R (R Z2881 u24 24) u55 55),(R (R Z3969 u15 15) u79 79)⟩,⟨Z1223,(R Z2191 u59 59),(R Z3200 u61 61),Z4118⟩,⟨Z1407,Z2343,Z3595,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1414,Z2357,Z3615⟩,⟨(R Z588 u16 16),Z1546,Z2681,Z3847⟩,⟨Z960,(R u98 Z1948 98),(R (R Z2911 u104 104) u128 128),(R (R Z3976 u15 15) u79 79)⟩,⟨(R Z1233 u72 72),Z2200,Z3223,Z4123⟩⟩,⟨⟨(R u65 Z226 65),Z1440,Z2378,Z3704⟩,⟨(R Z639 u15 15),(R (R Z1656 u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3877⟩,⟨(R Z1021 u68 68),(R u40 Z2025 40),(R (R Z2964 u123 123) u125 125),Z4034⟩,⟨(R Z1283 u81 81),Z2250,(R u63 Z3273 63),Z4155⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1495 u95 95) u125 125),(R (R Z2487 u104 104) u128 128),Z3762⟩,⟨Z699,Z1781,(R Z2779 u50 50),Z3929⟩,⟨Z1076,Z2103,Z3003,Z4059⟩,⟨(R u82 Z1331 82),Z2271,Z3452,(R u82 Z1331 82)⟩⟩,⟨⟨Z512,Z1520,(R u119 Z2621 119),Z3806⟩,⟨(R (R Z824 u72 72) u79 79),Z1886,(R u127 (R u119 Z2840 119) 127),Z3952⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u98 Z2152 98),Z3113,Z4103⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3561,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1425,Z2363,Z3619⟩,⟨Z601,Z1606,Z2692,Z3858⟩,⟨(R Z966 u81 81),Z1958,(R (R Z2933 u59 59) u61 61),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1251,(R (R Z2219 u111 111) u123 123),(R (R Z3227 u125 125) u128 128),Z4129⟩⟩,⟨⟨(R u65 Z233 65),Z1447,(R u63 Z2385 63),Z3721⟩,⟨Z653,(R u98 Z1736 98),(R u119 Z2730 119),Z3882⟩,⟨Z1038,Z2065,Z2969,Z4041⟩,⟨(R u18 Z1290 18),Z2255,Z3321,Z4159⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1499 u95 95) u125 125),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3773⟩,⟨Z707,(R Z1795 u97 97),Z2789,Z3935⟩,⟨(R u82 Z1107 82),(R Z2114 u97 97),(R Z3015 u114 114),Z4063⟩,⟨Z1343,Z2285,Z3493,Z1343⟩⟩,⟨⟨Z541,Z1529,(R u119 Z2633 119),Z3826⟩,⟨(R u82 Z906 82),Z1893,(R u127 (R u119 Z2847 119) 127),Z3958⟩,⟨(R u119 Z1162 119),(R u98 Z2160 98),(R (R Z3120 u123 123) u128 128),Z4109⟩,⟨Z1397,Z2329,Z3577,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1429,Z2368,Z3639⟩,⟨Z614,(R (R (R Z1630 u16 16) u24 24) u31 31),(R Z2697 u114 114),Z3862⟩,⟨(R u18 (R u4 Z984 4) 18),(R u119 Z1996 119),Z2946,Z4024⟩,⟨Z1265,Z2223,(R u63 Z3265 63),Z4135⟩⟩,⟨⟨Z283,(R (R Z1470 u31 31) u61 61),(R u63 Z2399 63),Z3735⟩,⟨(R Z665 u79 79),Z1763,(R u119 Z2742 119),Z3886⟩,⟨Z1057,Z2080,(R Z2989 u50 50),Z4047⟩,⟨(R u18 Z1303 18),Z2259,Z3333,Z4163⟩⟩,⟨⟨(R u65 Z449 65),Z1503,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3787⟩,⟨Z718,(R u98 Z1839 98),Z2799,Z3939⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),Z3085,Z4069⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3536,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z548,Z1534,Z2652,Z3830⟩,⟨Z917,(R Z1903 u97 97),(R u119 Z2855 119),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1212,Z2171,Z3177,Z4113⟩,⟨Z1402,Z2333,Z3591,Z1402⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1436,Z2374,Z3684⟩,⟨Z618,Z1646,Z2707,Z3873⟩,⟨(R u82 Z1000 82),(R u40 (R u8 Z2015 8) 40),(R (R Z2959 u123 123) u125 125),Z4030⟩,⟨Z1274,Z2233,(R u63 Z3269 63),Z4139⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1479,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3741⟩,⟨(R Z670 u79 79),Z1777,Z2761,Z3923⟩,⟨Z1064,Z2093,Z2994,Z4053⟩,⟨(R u82 Z1322 82),Z2266,Z3341,Z4167⟩⟩,⟨⟨Z472,Z1513,(R (R Z2615 u55 55) u59 59),Z3800⟩,⟨Z815,Z1866,(R Z2804 u114 114),Z3946⟩,⟨Z1126,(R u34 Z2134 34),(R Z3094 u59 59),Z4075⟩,⟨Z1381,Z2311,Z3542,Z1381⟩⟩,⟨⟨(R Z560 u79 79),Z1539,(R (R Z2671 u36 36) u50 50),Z3837⟩,⟨Z936,(R u40 (R u34 Z1916 34) 40),(R u119 Z2886 119),(R (R Z3970 u15 15) u79 79)⟩,⟨Z1226,(R Z2193 u59 59),(R Z3201 u61 61),Z4119⟩,⟨Z1410,Z2345,Z3596,Z1410⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
