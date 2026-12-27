import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2570227 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133051108442136) (lf 90119) (lf 90119)) (lf 1941681) (lf 120410953375891) (lf 136905641320661)) (node (node (lf 43433863536647) (lf 131953610063926) (lf 43433863536647) (lf 43433863536647)) (lf 1396146674501828646) (lf 1117012018962530504) (lf 3195139)) (node (node (lf 101715094462613) (lf 138555109113976) (lf 101715094462613) (lf 101715094462613)) (lf 16980091067) (lf 14967070935) (lf 3375425)) (node (lf 4362330137) (lf 50033081278475) (lf 1639378441399468108) (lf 3441009))) (node (node (node (lf 10134610055) (lf 133051376877596) (lf 10134610055) (lf 10134610055)) (lf 8781442908838841073806) (lf 14295916693) (lf 136905641238745)) (node (node (lf 936845489248256140) (lf 12885540928) (lf 936845489248256140) (lf 936845489248256140)) (lf 35737953558569) (lf 122610379350227) (lf 3162395)) (node (lf 50031738724379) (lf 12953551024) (lf 958565) (lf 3342667)) (node (lf 417827) (lf 13758980237) (lf 1974385) (lf 3424633))) (node (node (node (lf 1812062219) (lf 16643981342) (lf 1812062219) (lf 1812062219)) (lf 106114751783057) (lf 122610110882003) (lf 68727329366109)) (node (node (lf 14161240211) (lf 14362001486) (lf 14161240211) (lf 14161240211)) (lf 136351858475160) (lf 8389369947) (lf 3260711)) (node (lf 120409073868947) (lf 56630151028807) (lf 66528037642343) (lf 3359067)) (node (lf 127005875298439) (lf 5436465229) (lf 1990771) (lf 3539327))) (node (node (node (lf 86321394720907) (lf 117659421818926) (lf 86321394720907) (lf 86321394720907)) (lf 102816619585683) (lf 66526426882133) (lf 1056891)) (node (node (lf 47832447049751) (lf 133055537627226) (lf 47832447049751) (lf 47832447049751)) (lf 846779546229620890) (lf 1135028616763703500) (lf 3277107)) (node (lf 846763051944411276) (lf 7047094345) (lf 16040960227) (lf 3162467)) (node (lf 12550791339) (lf 63227757764691) (lf 133605898215603) (lf 136349106503696)))) (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (lf 1062952877965000844) (lf 981902380739747986) (lf 136355885498580)) (node (node (lf 96216999387271) (lf 105565599039546) (lf 96216999387271) (lf 96216999387271)) (lf 101717107957927) (lf 51133398278219) (lf 3293443)) (node (lf 119307280490633) (lf 139101174472861) (lf 761937) (lf 3195205)) (node (lf 532511) (lf 14698504331) (lf 16980484301) (lf 3539313))) (node (node (node (lf 13355901063) (lf 11677319198) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 16443482325) (lf 136905574121656)) (node (node (lf 3422740499) (lf 126456722931776) (lf 3422740499) (lf 3422740499)) (lf 66524279136281) (lf 122610245066955) (lf 3473695)) (node (lf 50029859659787) (lf 614467) (lf 1612345848116297766) (lf 3457359)) (node (lf 30239724216359) (lf 15906611405) (lf 13577380161132188991536) (lf 3539321))) (node (node (node (lf 5033385995) (lf 12482723875) (lf 5033385995) (lf 5033385995)) (lf 16174817457) (lf 122610110881943) (lf 114852675792889672658419772)) (node (node (lf 117108525703317) (lf 16107044942) (lf 117108525703317) (lf 117108525703317)) (lf 67623924949035) (lf 6241820701) (lf 3244331)) (node (lf 981886983818403978) (lf 56630151012359) (lf 66527500754985) (lf 3490139)) (node (lf 126456052375686) (lf 7583965263) (lf 64329148555347) (lf 9663963152))) (node (node (node (lf 112710479126669) (lf 131953073193006) (lf 112710479126669) (lf 112710479126669)) (lf 102266796662930) (lf 66526426882121) (lf 8658067577)) (node (node (lf 118207768879251) (lf 16107044965) (lf 118207768879251) (lf 118207768879251)) (lf 35738222026781) (lf 1135028616360984732) (lf 3424567)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 15906463915) (lf 3359079)) (node (lf 1532075) (lf 50033618214931) (lf 133605831098546) (lf 10200834072)))) (node (node (node (node (lf 1006706695) (lf 105563585773596) (lf 1006706695) (lf 1006706695)) (lf 1360113478899417126) (lf 5973385299) (lf 66528306077785)) (node (node (lf 95667109314694) (lf 119859250413626) (lf 95667109314694) (lf 95667109314694)) (lf 828762948696850582) (lf 51133398212635) (lf 3482023)) (node (lf 972861642219094152) (lf 4362575929) (lf 1859683) (lf 3342661)) (node (lf 237585) (lf 6241755211) (lf 16980517101) (lf 3506547))) (node (node (node (lf 84122371432583) (lf 548894) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446959) (lf 1761367) (lf 8389615707)) (node (node (lf 5570453523) (lf 138551351017536) (lf 5570453523) (lf 5570453523)) (lf 94298575369917379513745432) (lf 999920078253867210) (lf 3293473)) (node (lf 85231410240267290920763402) (lf 696397) (lf 128108608643239) (lf 3277139)) (node (lf 56628540203047) (lf 44535523139655) (lf 132507057856689) (lf 3391869))) (node (node (node (lf 13624254603) (lf 15435874339) (lf 13624254603) (lf 13624254603)) (lf 32439284441139) (lf 999917878962176198) (lf 139104664527069)) (node (node (lf 30238650343447) (lf 14362124374) (lf 30238650343447) (lf 30238650343447)) (lf 11585104750433446281242) (lf 105181121517887267174711324) (lf 3440943)) (node (lf 103914386186389) (lf 127007083520135) (lf 136905372803303) (lf 3318163)) (node (lf 7046766631) (lf 7583965257) (lf 13651140117479000129618) (lf 105562780467216))) (node (node (node (lf 43431850270727) (lf 102266795671606) (lf 43431850270727) (lf 43431850270727)) (lf 4094074931) (lf 103972048106303450790821912) (lf 8658034801)) (node (node (lf 118209782145171) (lf 133056342933606) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311925) (lf 778319) (lf 3211577)) (node (lf 2080563215) (lf 15638077641) (lf 130857723248842) (lf 3539303)) (node (lf 11745452171) (lf 102158438002440724053245970) (lf 66528306159669) (lf 105563317338136)))) (node (node (node (node (lf 4764917767) (lf 119857237147676) (lf 4764917767) (lf 4764917767)) (lf 97318524477583) (lf 7852499029) (lf 13872528070710125199448)) (node (node (lf 114908697043081) (lf 133053390143546) (lf 114908697043081) (lf 114908697043081)) (lf 100617260679318) (lf 104576584825608357357961290) (lf 3211529)) (node (lf 972878684850651272) (lf 106115557171377) (lf 16242229475) (lf 3424585)) (node (lf 532497) (lf 7315628109) (lf 16175194287) (lf 3309941))) (node (node (node (lf 109960827576454) (lf 827422) (lf 109960827576454) (lf 109960827576454)) (lf 11215908654132681310224) (lf 12617996333166656897094) (lf 8255135803)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 136901614297241) (lf 999919527894007962) (lf 3260709)) (node (lf 120407060603027) (lf 1745101) (lf 1071984270166999206) (lf 3473751)) (node (lf 88859811084653856798556166) (lf 12322848423588720623630) (lf 8892402629997261095088) (lf 3408255))) (node (node (node (lf 11476885643) (lf 102266258800686) (lf 11476885643) (lf 11476885643)) (lf 63225878470707) (lf 999917878962077846) (lf 139104597409980)) (node (node (lf 47830836371475) (lf 136353804124246) (lf 47830836371475) (lf 47830836371475)) (lf 102816351084699) (lf 121510733389981) (lf 3309873)) (node (lf 121508719730843) (lf 1646665) (lf 136355549880550) (lf 3473761)) (node (lf 1400875) (lf 131955422757064) (lf 13651140116928103333938) (lf 9664503824))) (node (node (node (lf 43432789794827) (lf 117659958689846) (lf 43432789794827) (lf 43432789794827)) (lf 1499191) (lf 119311441666201) (lf 8657969217)) (node (node (lf 963870385950048390) (lf 136355548954736) (lf 963870385950048390) (lf 963870385950048390)) (lf 12953559227) (lf 6376087583) (lf 3506491)) (node (lf 2080612369) (lf 15638012041) (lf 130857051963562) (lf 3309933)) (node (lf 1400973) (lf 118211795902611) (lf 112434528969722038816768052) (lf 119856968712216))))) (node (node (node (node (node (lf 155659) (lf 136349643374616) (lf 155659) (lf 155659)) (lf 1548429) (lf 133605092909203) (lf 139104664576213)) (node (node (lf 43433863667727) (lf 133053121708086) (lf 43433863667727) (lf 43433863667727)) (lf 1396146674501828630) (lf 977398781112287384) (lf 3227907)) (node (lf 119307280507029) (lf 139100906021021) (lf 14967062742) (lf 3522881)) (node (lf 253977) (lf 12175256454401242972170) (lf 16980517101) (lf 3457393))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (lf 1071953480082866318) (lf 14832836821) (lf 136905641238713)) (node (node (lf 936845489248256136) (lf 117660629778496) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737953558553) (lf 122610379350219) (lf 3244315)) (node (lf 32437673615379) (lf 12953518256) (lf 1892455) (lf 3359055)) (node (lf 811043) (lf 14832771277) (lf 62129722695761) (lf 3449251))) (node (node (node (lf 2885804043) (lf 16912449566) (lf 2885804043) (lf 2885804043)) (lf 132504104607919) (lf 119311441748167) (lf 68727329366077)) (node (node (lf 14161436819) (lf 14630469710) (lf 14161436819) (lf 14161436819)) (lf 1531963) (lf 6241869853) (lf 3326247)) (node (lf 120409073868939) (lf 56630687899719) (lf 62129454243913) (lf 3391835)) (node (lf 100067236438150) (lf 62127843434573) (lf 67627817787491) (lf 83572547584016))) (node (node (node (lf 10537246859) (lf 119858445107246) (lf 10537246859) (lf 10537246859)) (lf 133603213631667) (lf 5973401673) (lf 210015311839326)) (node (node (lf 47832446984199) (lf 136354072559706) (lf 47832446984199) (lf 47832446984199)) (lf 102816283967642) (lf 995415378645057692) (lf 3309875)) (node (lf 990878240020267148) (lf 7047159881) (lf 16040960203) (lf 3260771)) (node (lf 11745452171) (lf 47834460741651) (lf 134156727894226) (lf 138548129792016)))) (node (node (node (node (lf 1204363) (lf 95667980976156) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 1089988771796639890) (lf 138554908754132)) (node (node (lf 79174434898054) (lf 12482797626) (lf 79174434898054) (lf 79174434898054)) (lf 101717107957911) (lf 67626206978131) (lf 3326211)) (node (lf 119309428007061) (lf 16980091037) (lf 729169) (lf 3227973)) (node (lf 4362313753) (lf 119860459298954) (lf 2072813) (lf 3359091))) (node (node (node (lf 13356032135) (lf 12214255646) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 14832803989) (lf 136905573990584)) (node (node (lf 5570224147) (lf 131954281152576) (lf 5570224147) (lf 5570224147)) (lf 66524816023605) (lf 122610245066907) (lf 3490079)) (node (lf 50031738740763) (lf 680003) (lf 1612345848116068390) (lf 3490127)) (node (lf 56628003282983) (lf 14832738445) (lf 13577380161132188794928) (lf 3187075))) (node (node (node (lf 9597722763) (lf 12885426211) (lf 9597722763) (lf 9597722763)) (lf 16174686353) (lf 122609976631495) (lf 114852675792889672658288700)) (node (node (lf 116558434312338) (lf 16241279054) (lf 116558434312338) (lf 116558434312338)) (lf 67623924949019) (lf 8389369933) (lf 3309867)) (node (lf 981886983751221386) (lf 98531217821732469624815622) (lf 66528037642313) (lf 3539291)) (node (lf 3288670247) (lf 5436465169) (lf 64329148424243) (lf 95667175669776))) (node (node (node (lf 13758603405) (lf 133052584837166) (lf 13758603405) (lf 13758603405)) (lf 133053122240658) (lf 8120901717) (lf 8658067569)) (node (node (lf 100615582834823) (lf 16241279077) (lf 100615582834823) (lf 100615582834823)) (lf 68723839311931) (lf 1826911) (lf 3473719)) (node (lf 990895282651824268) (lf 15638012103) (lf 16040878283) (lf 3424615)) (node (lf 1400971) (lf 63227757748243) (lf 2007157) (lf 95667712540696)))) (node (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (lf 1360113478899417102) (lf 6241820755) (lf 66528306077753)) (node (node (lf 1187857) (lf 12483076154) (lf 1187857) (lf 1187857)) (lf 101167352135846) (lf 50033349713947) (lf 3514795)) (node (lf 972878684850667668) (lf 4362575921) (lf 13060754226330580041762) (lf 3211591)) (node (lf 532509) (lf 7315497035) (lf 16175177933) (lf 3539315))) (node (node (node (lf 110510650499207) (lf 639006) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688721) (lf 48934106587159) (lf 8389615675)) (node (node (lf 10403094675) (lf 639043) (lf 10403094675) (lf 10403094675)) (lf 94300641436780481642561560) (lf 999920078253867162) (lf 3178789)) (node (lf 85232590831888008332066826) (lf 11953940565911115726914) (lf 128108608413863) (lf 3342675)) (node (lf 56628003266567) (lf 44535523139599) (lf 132506789224625) (lf 3416479))) (node (node (node (lf 10403045515) (lf 16107044899) (lf 10403045515) (lf 10403045515)) (lf 63225610018867) (lf 8191327264458147414166) (lf 139104664395965)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 11585104750433446215706) (lf 139103053766869) (lf 3457327)) (node (lf 121506572230805) (lf 127008023044231) (lf 132506789404873) (lf 3375457)) (node (lf 3825606697) (lf 7583965201) (lf 13651140117479000129586) (lf 9664315408))) (node (node (node (lf 25840603766799) (lf 105565330604086) (lf 25840603766799) (lf 25840603766799)) (lf 4094107701) (lf 136903762043093) (lf 1056889)) (node (node (lf 118209782145159) (lf 136354877866086) (lf 118209782145159) (lf 118209782145159)) (lf 68723839311901) (lf 778271) (lf 3309881)) (node (lf 17044242358287) (lf 14027399305) (lf 130857723248810) (lf 3211625)) (node (lf 12550758539) (lf 102158438020455122562727954) (lf 68727329415253) (lf 10201096216)))) (node (node (node (node (lf 9597689991) (lf 10469810204) (lf 9597689991) (lf 9597689991)) (lf 96218744414351) (lf 14564368595) (lf 13872528070710125199416)) (node (node (lf 792713258540826760) (lf 136351925076026) (lf 792713258540826760) (lf 792713258540826760)) (lf 1515577) (lf 104576584825608357357961242) (lf 3211535)) (node (lf 1269787) (lf 106115490054320) (lf 827491) (lf 3162443)) (node (lf 10625612833327407104016) (lf 14027432139) (lf 1958119) (lf 3342709))) (node (node (node (lf 109961364447366) (lf 15435874334) (lf 109961364447366) (lf 109961364447366)) (lf 12953460911) (lf 12617996333166656897046) (lf 2072701)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 136902151184537) (lf 1810525) (lf 3309861)) (node (lf 102814874558603) (lf 14228750536) (lf 1071984270166769830) (lf 3490135)) (node (lf 100617059360903) (lf 12322848423588720590862) (lf 1085498367919390896) (lf 3441023))) (node (node (node (lf 13624369291) (lf 105564793733166) (lf 13624369291) (lf 13624369291)) (lf 63225610002451) (lf 999917328870719638) (lf 139104597278908)) (node (node (lf 47832446984211) (lf 14630559834) (lf 47832446984211) (lf 47832446984211)) (lf 103366643826858) (lf 139103053766813) (lf 3326257)) (node (lf 121506572181645) (lf 5973286983) (lf 131957033582792) (lf 3490145)) (node (lf 32438747488267) (lf 114912656949392) (lf 134706483716307) (lf 126453501706256))) (node (node (node (lf 43433863536651) (lf 119858981978166) (lf 43433863536651) (lf 43433863536651)) (lf 31339772796967) (lf 136903762043033) (lf 1056833)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 106115557187741) (lf 6376054863) (lf 3522875)) (node (lf 4362330141) (lf 8560262142083443769480) (lf 1941613) (lf 3342701)) (node (lf 1941675) (lf 133605361361107) (lf 112434676543674628493180980) (lf 10201374744))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138548666662936) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1941693) (lf 133605361344659) (lf 139104933028053)) (node (node (lf 81605370651179753903570950) (lf 136351656640566) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1396146674501730326) (lf 1117012018828214424) (lf 3260675)) (node (lf 119307280507017) (lf 12953559197) (lf 6241853521) (lf 3547567)) (node (lf 4362330129) (lf 14698520779) (lf 16175177933) (lf 3482023))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 1071953480082833550) (lf 16443449557) (lf 136905641107641)) (node (node (lf 936845489248239752) (lf 119859653066816) (lf 936845489248239752) (lf 936845489248239752)) (lf 66524816023607) (lf 122610379350171) (lf 3359007)) (node (lf 50029859659795) (lf 106115490054320) (lf 57731273482311) (lf 3408207)) (node (lf 1315106070263562274) (lf 15906513101) (lf 62129722695729) (lf 3473785))) (node (node (node (lf 5033287691) (lf 11677319203) (lf 5033287691) (lf 5033287691)) (lf 132503030849681) (lf 119311441748119) (lf 68727329235005)) (node (node (lf 7748434236364146507923) (lf 827470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33539064422427) (lf 68725718605853) (lf 3424553)) (node (lf 981870491076804746) (lf 56630687948871) (lf 62129454243881) (lf 3440987)) (node (lf 126456052433063) (lf 5436465225) (lf 67627817787475) (lf 85771570872336))) (node (node (node (lf 112710479093899) (lf 11677769774) (lf 112710479093899) (lf 112710479093899)) (lf 133602945163411) (lf 8120901719) (lf 1958111)) (node (node (lf 84023517438318590189256710) (lf 138553095848026) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1548349) (lf 1135028616763703452) (lf 3359031)) (node (lf 990895282651873428) (lf 99135754527527676485877768) (lf 15906660555) (lf 3309923)) (node (lf 1433771) (lf 63228026200147) (lf 134156727894194) (lf 85772107743256)))) (node (node (node (node (lf 9799024774) (lf 100066027552796) (lf 9799024774) (lf 9799024774)) (lf 26941189349415) (lf 1089990970819895442) (lf 138555110105300)) (node (node (lf 95667176464522) (lf 12482887738) (lf 95667176464522) (lf 95667176464522)) (lf 101717107859607) (lf 51133398278171) (lf 3350935)) (node (lf 119309428007049) (lf 1135012671898730652) (lf 1056857) (lf 3260741)) (node (lf 237593) (lf 1679437) (lf 1941709) (lf 3391859))) (node (node (node (lf 7305658333200028598407) (lf 12482723870) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688745) (lf 16443416725) (lf 136904768684216)) (node (node (lf 3422773267) (lf 133053792796736) (lf 3422773267) (lf 3422773267)) (lf 66524816023593) (lf 122610245001371) (lf 3522847)) (node (lf 50031738707987) (lf 811075) (lf 1612345298024710182) (lf 3539279)) (node (lf 56628540153895) (lf 15906480269) (lf 13577380161131920359472) (lf 3219847))) (node (node (node (lf 10403029131) (lf 639011) (lf 10403029131) (lf 10403029131)) (lf 132504104607889) (lf 122609976631447) (lf 114852675792889672121417788)) (node (node (lf 116558702747794) (lf 16643981390) (lf 116558702747794) (lf 116558702747794)) (lf 67623924883483) (lf 6241755165) (lf 3359023)) (node (lf 1286173) (lf 127008023060679) (lf 66528037642281) (lf 3244381)) (node (lf 3825541159) (lf 62127843434513) (lf 67627683307571) (lf 100065222246416))) (node (node (node (lf 1171471) (lf 136351119769646) (lf 1171471) (lf 1171471)) (lf 133053390676114) (lf 8120901705) (lf 1056893)) (node (node (lf 118207768879239) (lf 16912449637) (lf 118207768879239) (lf 118207768879239)) (lf 68723570860085) (lf 778331) (lf 3506487)) (node (lf 2080595991) (lf 13490512009) (lf 16040878251) (lf 3457383)) (node (lf 102816082649227) (lf 63228026183699) (lf 68727597867123) (lf 100065759117336)))) (node (node (node (node (lf 4764852231) (lf 10469621788) (lf 4764852231) (lf 4764852231)) (lf 1360113478899384334) (lf 7852433491) (lf 66528305946681)) (node (node (lf 3288473615) (lf 126456320278586) (lf 3288473615) (lf 3288473615)) (lf 101167352135830) (lf 67626072694811) (lf 3547567)) (node (lf 7969822186296669536392) (lf 4362543153) (lf 13060808269526108487714) (lf 3293511)) (node (lf 204817) (lf 6241787981) (lf 1974511) (lf 3178869))) (node (node (node (lf 110511187370119) (lf 14362001438) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446953) (lf 48934106488855) (lf 8255332443)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 106115288719513) (lf 999920078253801626) (lf 3195173)) (node (lf 85232590957988797898440714) (lf 1679561) (lf 127008828350631) (lf 3359063)) (node (lf 56628540137479) (lf 43435743043599) (lf 1085498367919587536) (lf 3359103))) (node (node (node (lf 11476787339) (lf 16912449571) (lf 11476787339) (lf 11476787339)) (lf 63225878454323) (lf 999917878962176150) (lf 139104127525053)) (node (node (lf 47832447000599) (lf 131955757547606) (lf 47832447000599) (lf 47832447000599)) (lf 11585104749883086422042) (lf 121510733455517) (lf 3506479)) (node (lf 103914386186381) (lf 117661167575174) (lf 136904835915977) (lf 3408225)) (node (lf 7046897705) (lf 132505178579089) (lf 13651140117478999998514) (lf 117657408552976))) (node (node (node (lf 43433863553039) (lf 12214362166) (lf 43433863553039) (lf 43433863553039)) (lf 7852204085) (lf 119311441764505) (lf 8658034753)) (node (node (lf 819738705199775878) (lf 138553901154406) (lf 819738705199775878) (lf 819738705199775878)) (lf 68723570810909) (lf 6376087639) (lf 3359035)) (node (lf 10551960965571011592206) (lf 15638143177) (lf 130857723052202) (lf 3178861)) (node (lf 1450155) (lf 120410953392339) (lf 68727597867093) (lf 10201186328)))) (node (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 14832804051) (lf 13872528070710125068344)) (node (node (lf 936828446616682632) (lf 138550948364346) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737953558581) (lf 104576584825608357357895706) (lf 3211543)) (node (lf 32437673631771) (lf 106115490054320) (lf 860261) (lf 3244363)) (node (lf 319523) (lf 14832738507) (lf 1958063) (lf 3252619))) (node (node (node (lf 109961364504713) (lf 16107044894) (lf 109961364504713) (lf 109961364504713)) (lf 11879702673) (lf 12617996333166656798742) (lf 68727732084829)) (node (node (lf 14161207443) (lf 16643981379) (lf 14161207443) (lf 14161207443)) (lf 105565532897432) (lf 6241869909) (lf 3326245)) (node (lf 120407060603019) (lf 1630279) (lf 1071983720075411622) (lf 3539287)) (node (lf 127005875364007) (lf 12322848423038629232654) (lf 1085498367650955440) (lf 3473791))) (node (node (node (lf 13624500363) (lf 11677491246) (lf 13624500363) (lf 13624500363)) (lf 92487031301390908245950482) (lf 1777753) (lf 139104060407996)) (node (node (lf 30238650327047) (lf 126458467762266) (lf 30238650327047) (lf 30238650327047)) (lf 103366643826842) (lf 139103053717661) (lf 3162419)) (node (lf 121508719730837) (lf 7047028807) (lf 136355080093896) (lf 3514795)) (node (lf 1342097980609806346) (lf 1728595) (lf 134706483716275) (lf 131951059927056))) (node (node (node (lf 25840603750407) (lf 12214640694) (lf 25840603750407) (lf 25840603750407)) (lf 31339772796951) (lf 136903762026649) (lf 3162371)) (node (node (lf 3825410071) (lf 136355683172466) (lf 3825410071) (lf 3825410071)) (lf 139101174472891) (lf 6376054815) (lf 3326269)) (node (lf 253981) (lf 1663051) (lf 68727060930637) (lf 3285391)) (node (lf 1548465) (lf 133604958691475) (lf 112434676557187076642734132) (lf 126454038577176))))) (node (node (node (node (node (lf 1138823) (lf 10469228572) (lf 1138823) (lf 1138823)) (lf 1941645) (lf 1089990970954121427) (lf 138555110105330)) (node (node (lf 96216999387275) (lf 138550679928886) (lf 96216999387275) (lf 96216999387275)) (lf 1396146124410372118) (lf 1794139) (lf 3285391)) (node (lf 101715094446217) (lf 16980123837) (lf 761945) (lf 3178821)) (node (lf 253969) (lf 13758980235) (lf 1974509) (lf 3506545))) (node (node (node (lf 11208417415) (lf 286750) (lf 11208417415) (lf 11208417415)) (lf 1071952929991475342) (lf 14564368533) (lf 136905574121688)) (node (node (lf 1812127763) (lf 12885729344) (lf 1812127763) (lf 1812127763)) (lf 66524279136297) (lf 121510733439179) (lf 3440927)) (node (lf 32437673615371) (lf 581699) (lf 1612345848116297798) (lf 3440975)) (node (lf 1368103) (lf 14027432077) (lf 13577380161132188991568) (lf 3506553))) (node (node (node (lf 2885902347) (lf 12214255651) (lf 2885902347) (lf 2885902347)) (lf 12953460881) (lf 122610110881991) (lf 114852675792889672658419804)) (node (node (lf 86321931657363) (lf 15435874382) (lf 86321931657363) (lf 86321931657363)) (lf 32439015923739) (lf 8389369941) (lf 3162411)) (node (lf 981886983818403986) (lf 47834057990151) (lf 66527500755017) (lf 3473755)) (node (lf 126455515504774) (lf 62127843434569) (lf 67627817787443) (lf 9663922192))) (node (node (node (lf 10537279629) (lf 126455514972206) (lf 10537279629) (lf 10537279629)) (lf 133603213598867) (lf 5973401625) (lf 1949918)) (node (node (lf 100615582834835) (lf 15435874405) (lf 100615582834835) (lf 100615582834835)) (lf 35738222026805) (lf 1135028616763637916) (lf 3408183)) (node (lf 990895282651873420) (lf 14027399367) (lf 15906660523) (lf 3342691)) (node (lf 12550758539) (lf 63228026216531) (lf 134156727763122) (lf 10200793112)))) (node (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 25841409253391) (lf 1744981) (lf 2039929)) (node (node (lf 95667176464518) (lf 117660227125306) (lf 95667176464518) (lf 95667176464518)) (lf 100617327796375) (lf 67626206978123) (lf 3449251)) (node (lf 828746454143238280) (lf 1581121) (lf 12987084340327049003088) (lf 3293509)) (node (lf 4362313745) (lf 5436448843) (lf 139104396091597) (lf 3424627))) (node (node (node (lf 9740205143287027277830) (lf 12885426206) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 35737416622097) (lf 9003002018649834406036) (lf 8389615731)) (node (node (lf 5570256915) (lf 136352327729216) (lf 5570256915) (lf 5570256915)) (lf 66524816023577) (lf 120410684874907) (lf 3178785)) (node (lf 50031738707979) (lf 630857) (lf 128108608643271) (lf 3162451)) (node (lf 30239724199943) (lf 8707854109071898132620) (lf 132507057856721) (lf 3375485))) (node (node (node (lf 11476770955) (lf 14630469667) (lf 11476770955) (lf 11476770955)) (lf 1466419) (lf 122609976533143) (lf 114852675792886373586534460)) (node (node (lf 1237015) (lf 16912449614) (lf 1237015) (lf 1237015)) (lf 11585104750433446281258) (lf 8389369885) (lf 3408175)) (node (lf 4093878299) (lf 118210990497927) (lf 108807456308923179341512744) (lf 3342685)) (node (lf 2751782921) (lf 7583965261) (lf 63228563054643) (lf 102264245534736))) (node (node (node (lf 25839664226311) (lf 138550143057966) (lf 25839664226311) (lf 25839664226311)) (lf 3825639475) (lf 8120901657) (lf 8658067521)) (node (node (lf 118209782161559) (lf 131956831289446) (lf 118209782161559) (lf 118209782161559)) (lf 68723570860061) (lf 778327) (lf 3522871)) (node (lf 2080595983) (lf 14564335817) (lf 15235375275) (lf 3506535)) (node (lf 12550791339) (lf 102157552558725185994768402) (lf 66528306159701) (lf 102264782405656)))) (node (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 1360112928808026126) (lf 7852466261) (lf 66527500640313)) (node (node (lf 114908697059465) (lf 131953878499386) (lf 114908697059465) (lf 114908697059465)) (lf 101167352037526) (lf 67626072629275) (lf 3383707)) (node (lf 972878684850667656) (lf 11806492703664571351088) (lf 16309346531) (lf 3342663)) (node (lf 532505) (lf 7315529805) (lf 16175194343) (lf 3277173))) (node (node (node (lf 110511187435657) (lf 14630469662) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446929) (lf 47834326425623) (lf 8255332411)) (node (node (lf 14161191059) (lf 14630469699) (lf 14161191059) (lf 14161191059)) (lf 136902151184567) (lf 990912328639266970) (lf 3227941)) (node (lf 102814874558611) (lf 1745097) (lf 1071984270166999238) (lf 3424599)) (node (lf 88858040197222780681601030) (lf 12322848423588720623686) (lf 1085498367919587504) (lf 3383707))) (node (node (node (lf 13624270987) (lf 100067235512366) (lf 13624270987) (lf 13624270987)) (lf 32439284424723) (lf 972895731106496662) (lf 139104597410012)) (node (node (lf 30238650327059) (lf 133055269191766) (lf 30238650327059) (lf 30238650327059)) (lf 103916399648923) (lf 139103053766861) (lf 3522863)) (node (lf 121506572230797) (lf 126457260597382) (lf 136905372803273) (lf 3440993)) (node (lf 89464347826477860678582280) (lf 132505178546321) (lf 13651113095330339110962) (lf 119856431841296))) (node (node (node (lf 25840603750411) (lf 12214452278) (lf 25840603750411) (lf 25840603750411)) (lf 7852236853) (lf 136903762043081) (lf 1056881)) (node (node (lf 963870386017198226) (lf 133057014022256) (lf 963870386017198226) (lf 963870386017198226)) (lf 11658630518499585720348) (lf 6376087631) (lf 3391803)) (node (lf 2080612377) (lf 14564270217) (lf 129757540335786) (lf 3244397)) (node (lf 1548459) (lf 133605092925651) (lf 68727597867061) (lf 117657945423896)))) (node (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 1071953480082866342) (lf 16443416787) (lf 13872528070709319761976)) (node (node (lf 7674638247921714299016) (lf 12885450816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524279136309) (lf 104576584825607806998102042) (lf 3277079)) (node (lf 50029859676187) (lf 12953551032) (lf 893029) (lf 3293515)) (node (lf 352291) (lf 15906480331) (lf 16040911023) (lf 3375481))) (node (node (node (lf 1138699) (lf 16241279006) (lf 1138699) (lf 1138699)) (lf 16174686383) (lf 12617996332616565440534) (lf 68727732084797)) (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (lf 136352328261814) (lf 6241869901) (lf 3211559)) (node (lf 120409073885339) (lf 47834058006599) (lf 1908841) (lf 3211609)) (node (lf 127005338427527) (lf 1712209) (lf 1085497268139327664) (lf 3506559))) (node (node (node (lf 7453250302387237781643) (lf 11677581358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 92487031319405306755432466) (lf 5973401685) (lf 1139544861982818492)) (node (node (lf 47830836371463) (lf 131956025983066) (lf 47830836371463) (lf 47830836371463)) (lf 103366643761306) (lf 139103053652125) (lf 3195187)) (node (lf 121508719730829) (lf 5973352521) (lf 136355549880520) (lf 3539297)) (node (lf 1342104577679573002) (lf 50033618231379) (lf 134706483585203) (lf 133050571571216))) (node (node (node (lf 43432789794823) (lf 126456051843126) (lf 43432789794823) (lf 43432789794823)) (lf 31339772698647) (lf 136903761928345) (lf 3187075)) (node (node (lf 84122774184073) (lf 138554706460786) (lf 84122774184073) (lf 84122774184073)) (lf 12685107357) (lf 6375989279) (lf 3350935)) (node (lf 2080579601) (lf 50033081294923) (lf 1639371844329701452) (lf 3375473)) (node (lf 1450125) (lf 133605361377491) (lf 139104933028083) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216a481c51f0b01 0x1f4211bc233046e 0x8de11b87cb0462 0xf24482c4f1076d) (w 0xc9c1968526920f 0x6740d185289213 0x24361b7833a9217 0x1a92487c7b70ed1)) (q (w 0x1e8c36849118f6e 0x1c0a48ac76b1227 0x46c16e47038d2a 0x24663d187a0922f) (w 0x246e3d087a30f01 0xcea48ec5170a6d 0x1edc366491f88f2 0x1e843d187568d9b))) (q (q (w 0x248e2a086189243 0x249646e812b1129 0x249e34b87b50cc5 0x1ed2494c7b70f3d) (w 0x198c3a9892b8f6e 0x24be487879e925b 0x24c62a089230a4e 0x1f1a37ac7b70de9)) (q (w 0x1db2499c83d07a6 0x24ac3cf49358d22 0x1b9249bc6631257 0xe6c48649399252) (w 0x24f63db877e9277 0x1ab249fc9210c39 0x1e743bb46ad8d2a 0x250e2c086b71283)))) (q (q (q (w 0xccc2c089410e15 0x25160f782269283 0xa5a4a3c1b10421 0x15c24a4c0eb0376) (w 0x1b343bf494b8bb6 0x253e3df8662929b 0x254636987850d51 0x11624a9c33d0871)) (q (w 0x99c006495581da 0x1acc3d586dc92af 0xa0212ec1a504ba 0xbac18b46dd854a) (w 0xd9c1b7845892b3 0xac1a681c692b7 0x257e49e876892bb 0x258611180570ae9))) (q (q (w 0x258e0f2823f0b0e 0x196248bc2e5122d 0x16d24b2c1f703f6 0x11ec31649678b06) (w 0x25ae2ff85e692d3 0x22724b6c5830ae1 0x22224b7c8b105f6 0x25be4b783090606)) (q (w 0x1d563d887b30ea9 0x1d6a34bc6970f5d 0x1e1439449718eba 0xa1a4bac7bd12e7) (w 0x1d7439542c7858e 0x1ba24bbc6d50e57 0x4f400649798d1e 0x1d024bec13912f7))))) (q (q (q (q (w 0x18c444e497f8f6e 0x1a4c37c49819122 0x1bde3d986f69307 0xc8a4c1c9830e91) (w 0x261e18f898583fa 0x1af4199868d0e21 0x262e3dd86629313 0x19744c6c2010641)) (q (w 0x11d448f498f860e 0x26461ff8450923f 0x21824c9c6910da5 0x2c0a3499589de) (w 0x13f446041478292 0x1b920a4c4f11066 0x24e414246e58f6e 0x266612782d0932f))) (q (q (w 0x1cda4cdc6930dd9 0x267e353899d8f46 0x1e7c4d0c7b70e69 0x16b434a87889347) (w 0x1aac4cd8286934b 0x26a63c287bc934f 0x854369c6630da6 0x26b634a86d69357)) (q (w 0x10f44d7c99d0e4d 0x78c11149b18776 0x26d611d83209367 0x6f414c49b7860e) (w 0x26ee26b833a9373 0x1ec24dec9a10ea5 0x1a4c35549bf8f66 0x270623d862a8d27)))) (q (q (q (w 0x69437887ad0d69 0x2716317864a9387 0x1ae412f86870dc1 0x1ae638383328d0f) (w 0x1af2370c3070641 0x89a346c1a50d1a 0xa2400686bd80a6 0x78416f82db017e)) (q (w 0x27262ff862a938f 0x272e16e805905b5 0x87a4e6c40108a9 0x7bc2ba49cf83de) (w 0x274e4ce843c93a3 0x6924eac0bf0019 0x1bdc37349439286 0x275e28b85728dcf))) (q (q (w 0x1d0a4ecc7b70e45 0x19a445747438f66 0x1dac29549db8cde 0x277e2ff862693bb) (w 0x2102347c68f13b9 0x163c2dd49dd8ce6 0x19ec33988ae93c3 0x279649a873893c7)) (q (w 0xc82374c9130dd1 0x279e18389138492 0x576215815d0199 0x20a24f4c7a30e4d) (w 0x89a27fc85f09fe 0x98c41649eb837a 0x210c3178633107e 0xbac174882493db)))))) (q (q (q (q (q (w 0x22bc2a088aa85d3 0x27c62a0852a93df 0x19940f686bd05bd 0x10ac0a980cc8d7b) (w 0x26c445041538166 0x13640b149b19146 0x11d41fc845493e7 0x16dc1b8855c93eb)) (q (w 0x47440e49f78b76 0x1efa4fcc8951076 0x19cc47c49fb8eba 0x98414a49fd8cee) (w 0xdd42de49ff81ce 0x1a443c14a0186de 0x281602d85749407 0x281e430846510d9))) (q (q (w 0x28260fb82050ae9 0x1e3a505c94d0b51 0x15404d478f8f46 0x1edc3c54a0d809e) (w 0x21ec0d888dc941f 0x284e1fa833a9423 0x28560ec824f05b5 0x187a34bc6970f15)) (q (w 0x1ba410b478b8f3e 0x285e3d5867c8dd3 0x28660d280050d66 0x18722f7c5ef0c39) (w 0x17b44204a1b88de 0x1e363d9878c943b 0xa4250eca1d1085 0x19f40024a1f849e)))) (q (q (q (w 0x17ac324467d8cfe 0xa8c15288028cff 0x215c152885a8547 0x288e0d882169443) (w 0x20ca34ac6950df5 0x286a279c4f309e2 0x6c429646fb8552 0x1bd637a87ae9437)) (q (w 0x133c3234a2585a2 0x1a4634886ea944f 0x28a602c805b0af1 0x15ca512ca251389) (w 0x15e2515c1d90af6 0x15ca516c05500ae 0x17ac2e94a2f8b06 0x24f649e87229463))) (q (q (w 0x17ac32b4a338b5a 0x1b9e3738280946b 0x20ba51bc5830cad 0x134c4dd4a39854a) (w 0x12e251dc4b11377 0x182251ec1410802 0x3a42294a3f884a 0x14fc1bd4a41923e)) (q (w 0x290e0a084b286f7 0x29160fb81fd0445 0x195a348c6910ed9 0x17ac32c4a478c12) (w 0x15ec32e4a498af6 0x293634a82ce9497 0xa02527c5530b69 0x10a432e4a518362))))) (q (q (q (q (w 0x1cbe3d5872e94a7 0x14fc2934a558e0e 0x1c6e3d5871a94af 0x1f7252cc5ed119d) (w 0x82c1188869045e 0x29764d0877e94b7 0x2282154c2a9115d 0xffc25c4a5f89e2)) (q (w 0x298e3d1876a94c3 0x116a505ca0b0429 0xcea532c0270056 0x189c4574a678846) (w 0x1c8a534c5eb0bda 0x15742da49299252 0x29b620e833a94d7 0xa12537c60b0c4d))) (q (q (w 0x29c629586918d22 0x1b5a539c55b0c4d 0x71c14c46d7934a 0x1450b8706934b) (w 0x95c50c4a178666 0x194c3064a7584a2 0x29de18281608ca7 0xb0418f4a7980c6)) (q (w 0x29f628885e494f7 0xb8a53fc2630531 0xbe416f4a8184c6 0x26264c481a49507) (w 0x22c2542c4250cad 0xd52543c66d0cf6 0xce42734a8986d2 0x1d743c344e589ca)))) (q (q (q (w 0x2a2e0f482e289cf 0xffc22a4a8d84c6 0x135c1c284b4951f 0x255648f89549523) (w 0x12cc549c4290bc5 0xda422a4a9587f6 0x1a1c0d24a9788b6 0x275e2cd89d68d0f)) (q (w 0x2a6625c839d0965 0x146254dc2630bd1 0x24ac30e4a9d8a6a 0x2a7e2f6892b8cc6) (w 0x1264550c7430f71 0x19b42608aa38cc6 0xe0450b4aa589da 0xd9c29d4aa786fe))) (q (q (w 0x145c2f14aa986e2 0x2ab610286569557 0x1862557c5df0c11 0x178c29f8ab18bd6) (w 0x15442de4ab38a6e 0xfa41ef8a16956b 0x2ae629f85bc956f 0x1d1a55dc3110c39)) (q (w 0xfd41c547478f0a 0x6c01d4abd8676 0x127255fc0a50142 0x192a560c6310982) (w 0x2aee23285ed1576 0x1d242e8875d0f21 0x2b162c485709587 0x1792273c4e70eb5))))))) (q (q (q (q (q (q (w 0xc4c3264ac784c6 0x2b2e1e4885e9593 0x18b4566c58b0c19 0x178c2f481c30512) (w 0xcdc1b584090a72 0x19942b983551512 0x161c2af4a898a2e 0x2b3a568c601159f)) (q (w 0x179420d82890c56 0x2b3e19d8ad10bc6 0x4ac3c18747093d 0xf2442c85a70c72) (w 0x13ac1ee8829151a 0x2b342f1474790c6 0x21b43388747151b 0xcdc2a9855510d2))) (q (q (w 0x14f429f81c3159e 0x15ec28b86650a6e 0x47c0b1880a8e8f 0x1ebc3db87411582) (w 0x19cc26086310c8e 0x10b4214886d10de 0xcec2f586010c06 0x112c1a688290bc6)) (q (w 0x217c43187471512 0xe1c028805b0af6 0x15e42b9837d0712 0x2c28b866509d6) (w 0x266e4cd873a8e8f 0x28244c64a898506 0x60c414498d8cca 0x62442d4acf8fd6)))) (q (q (q (w 0x2b562c1886e95a7 0x21a256bc58714e5 0x19c43348ad995aa 0x2b760be880a95b7) (w 0x2b6256fc82909aa 0x169a570c6770cda 0x21a42a08ae38792 0x198c318886f0b06)) (q (w 0x1edc3ae877f0f7e 0x1a962bd86a50d56 0x20a40c4898d10b5 0x263607088288d57) (w 0x5f4281897d1015 0x150456c4ae59052 0x1dbc33185270c62 0x18402f47bf8f7e))) (q (q (w 0x2b9e0f98a8095b3 0x12da574c4870a05 0x2b7e574886315be 0x2bae3b285150a4d) (w 0x198a576c309063d 0x1ec43d987b98f72 0xb7c172864915df 0x1faa578c4eb04d2)) (q (w 0x20a40778af38306 0x18c45788ae908ae 0x180c436886f15b6 0xd5c2f584250c02) (w 0x218c3a385e30bd2 0xe2402e805b0aca 0x1d1e2bd800b0d56 0x27ee33189fb0e75))))) (q (q (q (q (w 0x3a422b4ae9887a 0x20a41ab8af308ea 0x20a2578c747001a 0x2b7a579c80b02fa) (w 0x15e256fcaf115ca 0x2bd63328ae583f6 0x2b7a57bc35708ad 0x274a56fcaf50a2e)) (q (w 0x198c3dd8a0701c2 0x219c5788861068a 0x34132885709d6 0x2b6c414885f0c66) (w 0x255c42c860110da 0x178c301886f0bd2 0x274e3a38adf0aca 0x2bc61aa8ad10a6d))) (q (q (w 0x178c1c589d30a02 0xce43a38adf0aca 0xc0c40547478cca 0x1304261886f13a7) (w 0x1fac067811295bf 0x2be617d831e95eb 0x130457dcaef0c8d 0x180c437863115fb)) (q (w 0x1c441994aff8bd6 0xedc37f83c11603 0x151c0db8aa70d86 0x149c29683e90a92) (w 0x1cdc3b587290872 0x1ef428887a30f0a 0x2bfc33185e30f76 0x103c432884510ba)))) (q (q (q (w 0x44c3f546c3868a 0x2c162c388689607 0x1ed43db879f1246 0x180c43786330cc6) (w 0x4fc56e4b078bd6 0x2c2e19c838a9613 0x21b454d8b0710b1 0x202a583c5e30c02)) (q (w 0x193c51084cf05f6 0x1edc3cf87af0c3a 0xb7c21e82e50e6a 0x2c1c42b826901c2) (w 0x217c4148345140e 0x2c2c28084ad10c2 0x1804301886d10de 0x15a42f185e90bd6))) (q (q (w 0x15ec43386ab0aca 0x1d1c004800709d6 0x14dc01585388c9f 0x1aae28b85e315a2) (w 0x1d1c3558ae10c9d 0x14442bc464f8cca 0x198c4d4876c8e8f 0x1db643485410a4e)) (q (w 0x2b3a4d4c0ef0fd5 0x2c1e2288ad188ea 0x2c362f185610ccd 0x149a587c64f0c02) (w 0x15041e485a712be 0x1cee3ae873a92bf 0x20a4070843d0f7e 0x1efe1a284f710ae)))))) (q (q (q (q (q (w 0x1a9406f807f02e9 0x18c4414812b0d86 0x257c434858310de 0x13dc57f85e30a22) (w 0x98c42c857b068a 0x179c28887bf04f2 0x15ec27b8aff0bc6 0x1b0e0708ae88d4b)) (q (w 0x1a923dfc1f312ad 0x2ba64368861140e 0xb54588c6950f81 0x2c3c5744b138cc6) (w 0x218c42f8357160e 0x1142574c8670c9e 0x1bd43264b0786ae 0x216431982ef05a2))) (q (q (w 0x93c05f800d0286 0x179c4be880b0236 0x12ec269842910de 0x15ec57484b90962) (w 0x1a9442f46f58c9e 0x178c352c60110da 0x281c43188670aca 0x21842b285e30c02)) (q (w 0xe244ea84b295d3 0x10942148b0715d2 0x159432785e30bd2 0x246c2d346f58dea) (w 0x219c43485411246 0x1bbe38286ee9237 0x1c1633182830f82 0x2ba6228802908a9)))) (q (q (q (w 0x1a944334ad195a2 0x1bd45688861161a 0x2b5a352c8630c9e 0x1bd45688a070c02) (w 0x186a37ac45d0c9e 0x1bd43524ad18536 0x1bd617782d08d4b 0x2c3e42b898d0505)) (q (w 0x193c25884291619 0xf2448d46a58d4a 0x158c333491b90d2 0x143a352c64f0d4a) (w 0x2c12273c5a709ce 0x1ec43d98725120e 0x18c42bd84c10c8e 0x217c0fd857906fa))) (q (q (w 0x166c3278451067a 0x180c43784250bd6 0x1ec635285170bc6 0x1ece2cd851715e1) (w 0x1eca578c6ef050d 0x166c35588630f62 0x1ec635285170bc6 0x2a54258805b13a9)) (q (w 0x178c2f484290f62 0x1a9428b859b0d56 0x19b4437464f8c9e 0x193e570864e8d4b) (w 0x1f2a355cae9160d 0x1b404a82290142 0x1ec61e485aa812b 0x1e143d9c7bd0cc5))))) (q (q (q (q (w 0x1ef62d387838f06 0x193c4eac58d0675 0x2a5649b89228c9f 0xa4c14a8027038d) (w 0x2c160958b1295c3 0x20a2583c45d0a1d 0x107c5394b0d8312 0x193c2c6833b0836)) (q (w 0x217c1e487bc962b 0x21bc318867709da 0x21b42a0857b0b12 0x1ef64338869162a) (w 0xd142d38a5d0871 0x2c0a52ec6770792 0x297442f4b1781fa 0xcec1fb8861140e))) (q (q (w 0x2c5443685410f7a 0x193c1ee857b10d2 0x202a3dec4ed10ce 0xb9408d814f02ca) (w 0x1ebc3a2864d0936 0x1cd439b87b70f46 0x281c42f83450872 0x107c20e886115ae)) (q (w 0x13041fb84210836 0x21bc19d866d0c62 0x15ec3de85830b0a 0x13b4433864f07ba) (w 0x1d163188aa4829f 0x1c9c2d580950775 0x1cdc3db87a30efe 0xf2427784390e6a)))) (q (q (q (w 0x218c1fd89d4812b 0x53e327814f0e6f 0xccc3b087ab0e0d 0x624190885a8e0f) (w 0x2a962a085268f7b 0x18ac4eac41f13a9 0x2c56556865a95af 0x16242ff833b083a)) (q (w 0x1c2e38583329633 0x2c6e3ce846308be 0x199a4eac9d50c9d 0x2c7e0a78b1d8b36) (w 0x1edc3a98acb0a1d 0x15e41be84990e82 0x166c28b83dd03f6 0x2c7c2758869029e))) (q (q (w 0x2c6443784c10c62 0xae458747418c9e 0x119c3ae87eb0dda 0xfdc24c88610e92) (w 0x16342bc833b06fa 0x179414d824f03f6 0x1d0422e89d515ae 0x166c28b83dd0982)) (q (w 0x18c458f84eb029e 0x1cdc3278b1910de 0x24b428747378c9e 0xd52496c3c90e83) (w 0x14dc4eac5390056 0x2b5e2af85369597 0x2b2c1e4853f0b4d 0x1cd43db877f10be)))))))) (q (q (q (q (q (q (q (w 0x112c4308a070872 0xf742bd84ed163e 0x2b5c19e88690c9e 0x53c28b859b0e6e) (w 0xeb404a885e961f 0x2184503833b074a 0x2c3c43183ff07f6 0x21a432783dd0af6)) (q (w 0x166c39b8ad7067a 0x189a04ac14f0a2e 0x161c04a414f8aa2 0x21b458c86a4812b) (w 0x256327809515b6 0x2b3a1d6c5ff0cad 0x15d2327c00d01d2 0x1faa352c1d906fa))) (q (q (w 0x189414a4737831a 0x216c15d89868c4b 0x20a40c181890fd6 0x2c3e584882895b7) (w 0x1a242a1875115d5 0xfa40098005156e 0xeec21c843d0702 0x1dbc3918735120e)) (q (w 0x1d6c3a9875d0f6e 0xf241a284ef0a1e 0x2c66095849c95d7 0x26f621e89bd0a1d) (w 0x121258fc1e910b1 0x2c86228845b01de 0xd04591c70f0665 0x144435d85270ea2)))) (q (q (q (w 0x17dc0e985e3034a 0x187c2d685eb0bea 0x1e9c3b787871246 0x19c4287875b0eba) (w 0x12c2592c3c90a82 0x12ec2608863070a 0x13fc355845d164a 0x2194422885d10be)) (q (w 0x21a419d838d10ce 0x198a593cadb10da 0x178a594c63109f2 0x149c595c5eb0a22) (w 0x1e8c3cf876b1246 0x19c43da87bb0f6e 0x18342f14b2d8a82 0x1304592885e965f))) (q (q (w 0x211442e8a071663 0x219c436838d10ca 0x21a419d886109ea 0x2c9227acb2715b6) (w 0x12ec42f8995140e 0x13d443183850962 0x2194422885d164e 0x21a419d838d10ce)) (q (w 0x241a27acadb10da 0x1d4c393850f091e 0x1da43b587b70f46 0x1602593c3c909da) (w 0x17ac3d5891b0eea 0x144428a85e30ec2 0x1704432884510ba 0x198a2c0c8690ce2))))) (q (q (q (q (w 0x19c45968527164e 0x21a427688670a82 0x248c25d8a348eeb 0x19c43a9879f0a1e) (w 0x1e8c3ab850e946b 0x186416d87a115be 0x1e8627685eb0bba 0x1964596c2fd15a5)) (q (w 0x21640f985770f42 0x1edc3da86630c72 0x344148387146a 0xcf422d80ed01d2) (w 0x117424285810eea 0x13b442f86ab0792 0x19c419d838d012a 0x21a456d886d0a82))) (q (q (w 0x1e8627a886f10ce 0x1dd251dc3851475 0x160642f83450b02 0x21b41c68867140e) (w 0x21bc51d886110c6 0x21bc51d88630f42 0x13d656d833b09ea 0x6240c381cb0471)) (q (w 0x1dfc3b585ad0a52 0x1ed43dd87b70f46 0x1d4436c86630473 0x11b423583330e1e) (w 0x18c45978b250a22 0x211442e863b0982 0x21b42a0867110ca 0x250236cc3c91052)))) (q (q (q (w 0x28d42d3846d08d6 0x19c4432885d0efe 0x18623d0c86f0a82 0x12ec2f5850f1242) (w 0x2cb43ddc65d0cb2 0x18e442c886f0a82 0x1e843db87b50cc6 0x21a433888670792)) (q (w 0xe1c0f98574946b 0x115c07680e9001a 0x1d9428a8527067a 0x1fac199870f0ea2) (w 0x1174237846d08d6 0x198c31c8859146a 0x1704432884510ba 0x1ed43b485410ce2))) (q (q (w 0x21a41e487a10f6e 0x218c36c8867071a 0xe34280882910be 0x13ac433886910da) (w 0x217459846d98cca 0xe344338865108a 0x281c2c084eb10da 0x21b4434838d10ce)) (q (w 0x2b6c27a86d910c2 0x143a2c0c0950676 0x1edc3a987a10c82 0x149c4af89310ed2) (w 0x281c28883450792 0x218c1c2857110be 0x199436c88610b02 0x19c42a084f509d6)))))) (q (q (q (q (q (w 0x2544348adb10da 0x13d619d838d10ce 0x199a2c0c3d50b75 0x3a43f546d98b2a) (w 0x1c3e22e846f08aa 0x4ac08f89d310b1 0x28d60c3882893a7 0x5c1f483df154d)) (q (w 0x14b41db84390a8e 0x1dbc39187350a4e 0x1d6c3a9875d0f6e 0xd14339850f137a) (w 0xf5451a87ca8e6b 0x25456d8a6b0eb7 0x13d627a85950676 0x1f2a51aca550665))) (q (q (w 0x6240c3885b049a 0x1d263ae87489477 0x198a3aec1430971 0x3841414a559622) (w 0x2cc654a88689623 0x2cce260857d15d5 0x2ccc59ac6d910d1 0x2184503885f15fe)) (q (w 0x2194422885d0d56 0x10944338adb0b82 0x2bfe27a860310de 0x219a3b6c76d10cd) (w 0x16545354b319662 0x241c49489229667 0xa6c0678b16966f 0x1e7c39c861d087a)))) (q (q (q (w 0x1c8c39487b70f0a 0x165453583bf076e 0x281c1a28b3710d2 0xdf442f86ab10c2) (w 0x25457f88630962 0x17ac4338adb10da 0x13d4214842d084a 0x1c8c35589948e47)) (q (w 0x139a391c4f5084a 0x130459287298afa 0x12c41e4854110c6 0x21742ca856b10d2) (w 0x217c3338865108a 0x178c4338adb10da 0x108c32b886f08ba 0x1e1604a872309ea))) (q (q (w 0x14444368a070ee9 0x21841a285950bc6 0x143a4cac86710be 0x12c425d8a070792) (w 0x1edc3a9899510c6 0x15041a285270ed2 0x217c355886910c2 0x21b443385950ad6)) (q (w 0x1c8c2f1851115b6 0x324217456b8f0a 0x13fc2b58666885f 0x15c402e838a8ad7) (w 0x295416847238ae6 0x219c55288688ed3 0x2c941e487288f0b 0xabc4d447298a82))))) (q (q (q (q (w 0x24c24cac85b1442 0xd14394895f0c82 0x1dae4f4876a9263 0x21a43c289a9920e) (w 0x1dd4269886293d3 0x21a4498886f0cae 0x19cc432884510ba 0x219c1a285e30a22)) (q (w 0x295632b886e8eeb 0x1cd457fc4bb0982 0x2c5e432884510ba 0x20a4592ca3b13ed) (w 0x21b442f8a070eea 0x15ac430866509d6 0x13d456d886d0ce6 0xdf42b84775812a))) (q (q (w 0xd144988b370a22 0xf6c12589f69263 0x217c498886914d6 0x219c432884510ba) (w 0x21bc503866509d6 0x21843ba85eb0c06 0xce443686730ad6 0x1dd656d809509ea)) (q (w 0x169c388857d0665 0x1edc36d877f0dfe 0x1ca43da823906b6 0x18c42608b290eda) (w 0x1504432884510ba 0x8e643483c910ce 0x21bc32b84dd15b9 0x2c94339840f0472)))) (q (q (q (w 0x20a236dc82910da 0x180c4378b250472 0x218c39185110db6 0x1dd4280882910be) (w 0x19cc2b584eb0cca 0xce42078adb10da 0x126a11cc09509ea 0xb7227ac6631542)) (q (w 0xd14483456b85f6 0x281c29f86188db7 0x1ef2388c86d1596 0x275c0fb882903ea) (w 0x16d211cc239012a 0x25d433147298aa2 0x1ed64d184388eeb 0x1ede14a80270525))) (q (q (w 0xe2a498c2d310b1 0xadc315497580b6 0x2ca605a80cc9543 0x194a530c50114c1) (w 0x67c0ee46538852 0x248e338892283bb 0x17ea2a7c51d0a9d 0xc9c1a545fb8a42)) (q (w 0xe0e19483828697 0x17f20efc19f03bd 0x14842fc45fd8a42 0x97e0d0825e8bf3) (w 0x15fa0dbc19d036d 0xcac1f9457f8a3e 0xfbe19583ee87e7 0x6e21f8c32b07e1))))))) (q (q (q (q (q (q (w 0x68c28941b9833a 0x14560d185148a27 0x1bea4fac0e913e9 0x13b456046fb8ce6) (w 0x258e2cc89629583 0x2c9a12ec1a104b9 0xca45534b278cee 0x2ade1958ab6954f)) (q (w 0x257a4dec4ef1379 0x19dc273495f8cee 0x26c652f89b089cf 0x1cd23ddc6730f75) (w 0x1a24002473588ca 0x1a2e34580048d13 0x12340c6810009 0x1a1400246838d06))) (q (q (w 0x1a1635981a4800b 0x692359c6b50349 0x1aec0d246b58d6e 0x75e36281d6834b) (w 0xcca35bc7090665 0x1c641b243338e1a 0x198e3e0866286cb 0xd920ebc7a303ad)) (q (w 0x1eac3b043658f46 0x1a863d586a08d77 0x1b7a362c7ab0d8d 0x1eb434046c78f5a) (w 0x1ace3d686b28d03 0x1a0a35bc7ad0d6d 0x1e7435a46838f3a 0x1b7e3ce870a8d6b)))) (q (q (q (w 0x1b02384c77d0ec5 0x1df400246c18efa 0xcce3be8332800b 0x1c52358c7510d61) (w 0x1d4438f470b8ea2 0x1a263a886888e1b 0x1bf238ac7511645 0x1bfc34546fd8dfe)) (q (w 0x144e19685128d17 0x144a28ac32d0a29 0x146c28a45138a36 0x1bfe20f8aae8a2b) (w 0x281238cc66f12b1 0x13f4361471f80b2 0x1d4627d8a5c8d87 0x248a39ac4fb0e69))) (q (q (w 0x70413447618f6a 0x341a984088ec7 0x1d0c392477d8186 0x1bd609086f48e4b) (w 0x71a3cec28b04d1 0xea42dd47a3803a 0xd7e1af89888f57 0x1eb62a385491311)) (q (w 0x1ed600480bd1349 0x126a3e0c9270e01 0x1b8a48bc64b122e 0x107454946e38d12) (w 0x179420f85e892b3 0x29762cb8666940b 0xc8252fc33d15ad 0x1d0c3dc4a93860a))))) (q (q (q (q (w 0x2c8e05e8408955f 0x179a59bc0c30811 0xf744a94b398c1a 0x2cee1ee85e692a7) (w 0x29f259ec1a70a75 0x14c41494a7d849e 0x7040064b3f8c52 0x2d0e1a9800c9683)) (q (w 0x116a5a2c0ef08a9 0x26fc3254b4786a6 0x2d2e1f68aa69693 0xc7a5a6c7af0c95) (w 0x24f41db4b4f8536 0x15ec2b84b518b4e 0x26541578b0296a7 0x219a581c85b0536))) (q (q (w 0x35421d4b5595ae 0x2d66011800c96af 0x2d6e1dc8041093d 0x1de25aec5830e45) (w 0x153a5afc57f0e2a 0x325b0c6b30ee6 0x2d8e22a8ae90172 0x2d5619e834516a9)) (q (w 0x12cc05c805b0019 0x2d9622a8ae90962 0x3b40064b6787ea 0x26225b5ca4116d3) (w 0x8a42d64b6d8afa 0x2dc617c832096df 0x1a5437a4b738492 0xdf408d84b48deb)))) (q (q (q (w 0x2dde302865696eb 0x18aa5bcc5870b6d 0x17b452a4b7b8bd6 0x30c3da4a558bd6) (w 0x2df612782dc8f6b 0x2b0e31a8ac30931 0x116a5bfc2b5063d 0x14fc2da4b81804a)) (q (w 0x180c04a8afe9707 0x21ac3a08b858676 0x1c423a0c8690792 0x262c48c85170b36) (w 0x1c4c1a54b8790d6 0xee42a580150d6e 0x24643958619120e 0x2e261e4898b129e))) (q (q (w 0x216c3f5830916fd 0x2d0a5c5c1890306 0x100c2b88ad7070e 0x25411c85170b36) (w 0x21ac4368b31170e 0x2e1e42f88630e82 0x25c4287858915fd 0x2e3643483c9129e)) (q (w 0x2e3e24e89d31051 0x1d045c385eb1719 0x202a3a0c86310be 0x12ec261865d0616) (w 0x2a8e1be8aa2970f 0x219c53583bf162d 0x21b428885170bb6 0x2c5e2ca8239012a)))))) (q (q (q (q (q (w 0x2c5c2b88b871545 0x25411c859507ba 0x2184435886310be 0xc2c32e4aa390de) (w 0x202c25d858f171b 0x25fc5c74b918986 0x16ea5c7c50f0ea6 0x2e3c1df8b9383fa)) (q (w 0x28d41f84b8f8b2e 0x29ac1d18a36972b 0x2e5e2ca85170bb6 0xe745358b8f0cb9) (w 0x2e5c2b8837d0736 0x16541fb833b170e 0x2a8c43580950472 0x1d0643788630e82))) (q (q (w 0x2a8e25d8adf0cb9 0x219c28b859b16a9 0x8e41ee8439068a 0x7cc5a18ad6970f) (w 0x2544eb85170b36 0x2c0a5a1c2390806 0x187c32b82fd02ba 0x248c2a085eb0f76)) (q (w 0x21842018b4310ce 0x1d5c4d08919170e 0x21a41e4850f0ea6 0x57611c809510da) (w 0x2543ddc1e90ae5 0x29b451b4b8f8b2a 0x5745c785db172e 0x216404a82391546)))) (q (q (q (w 0x218c42f87410c72 0x1a2a0aec86b10de 0x17640548aa716b6 0x1c5458087650a26) (w 0xcfc1a384bf097a 0x10e421d850f068a 0x1e3c3a1872b12e2 0x262c3dc894f133a)) (q (w 0x217443288690792 0xf9c31a885f108a 0x10ea5adc8610e83 0x267414d82af15ea) (w 0xc2442d898b1256 0x295432e880b085a 0x12ec2618aff148e 0x18d41f385830b82))) (q (q (w 0xec42874af590da 0x1d0c4b884390932 0x262c3dc894f133a 0xf9c5ad8af51733) (w 0x2bd631a885f10c2 0x241c5adc0150695 0x6925cdc3c90772 0x2e7642288650be2)) (q (w 0x144c5ce84890ba1 0x1c5438987651736 0x15042a6854b0d6e 0x12fc42e88650b4e) (w 0x262c3c783c9097a 0x249c3bf894f0e56 0xc245814b9d8c6a 0x295432e842d1256))))) (q (q (q (q (w 0x15ec581caff148e 0x18d443685c1173a 0x130c40584bb0862 0x21b42e08b02973f) (w 0x130c40584bb0c6a 0x217c5cf88690b06 0x7542a74af595ea 0x2c0e495854f8c32)) (q (w 0x16ec5cfca3b1051 0x143c1df85830b2a 0x21a4437894f12e2 0x217c57a8635125a) (w 0x576431815d10de 0x10400a868b0e2d 0x241c1dc8b9b07da 0xf2431a8499093a))) (q (q (w 0xeec00c817495eb 0x124c553882900fe 0x1d9428985d107da 0x150457a837f0e2a) (w 0x217443285a70c22 0x11ac232846d108a 0x262c3c786630d5a 0x253c39587b90e86)) (q (w 0xf2431a89270efe 0x137426f833a95eb 0xc245d0c65d1737 0x5f40c4880b10b6) (w 0x15ec5d2c8291747 0x160c5d24ba795ea 0x2e9e42f8ba710d2 0x2c3411486e110b5)))) (q (q (q (w 0x2ea61e485410b5a 0x21b44318507174d 0x15c41be8498974f 0x8e428b859b07ba) (w 0x21ac04a8ba49757 0x2e9e4378ba7175b 0x2ebe30183f7085d 0x5725d8cb910675)) (q (w 0x18d44a7415d974e 0x21a422e892c974f 0x9d40e989429767 0x1504273861f0b5a) (w 0x2d0c43389439246 0x106c19d8481071a 0x2ecc31c88590472 0x280c48c8ba710d6))) (q (q (w 0x143c3ac875712e2 0x1174436884510ca 0x2e725d9c8690792 0x21a4436845d0e82) (w 0x1094523474190be 0x17043a0857b15fe 0x25443547418976 0xb4c0ec89d6973b)) (q (w 0x198c5c486950922 0x12f425f885d10ca 0x18e459885230c72 0x197442c85eb05ca) (w 0x10c45ce8aa315fe 0x21ac5c283390902 0x21a45d984bb0e82 0x1174437885f10da))))))))) (q (q (q (q (q (q (q (q (w 0x1d0612585ba8923 0xefc1e587cb0b2a 0x2cc65d389710a1e 0x2cc2542c4231509) (w 0x29aa598c45d15aa 0x2eb25c2c5951756 0x1244437885f1662 0x291a598c86302ba)) (q (w 0x2e262e08583150a 0x2e245ce8a851761 0x5742488b310976 0x2d6a0aec86f10c6) (w 0x1adc1dc83b70e26 0x2bea248c46d0a0a 0x15ec04a886b0bda 0x16b40e9861a9663))) (q (q (w 0x15042894b898a9a 0x9c413985d30c36 0x1c543b28b89034a 0x11ac32389c50afa) (w 0x24644df8a0308da 0x1ee43d9892d0f1e 0x2e761e485ed1316 0x29c056829f0505)) (q (w 0x72c0db8aa7034a 0x16b43b685290692 0x1afc3b285410a2a 0x126c35b871510ce) (w 0x11b4235837f1756 0x1bbc53187431406 0x1ee43d9892d0e8a 0x2cc41e486631316)))) (q (q (q (w 0x2e74435823907ba 0x2114260863110d2 0x2cc6436886510ba 0x12425d5c4c11739) (w 0x174449583e70912 0x69428985f10556 0x15342a587150eca 0x1cac1e485a70a82)) (q (w 0x280c4c5878f174e 0x2eb625e84bf0f66 0x21b45d5848702b9 0x2ec6432885d108a) (w 0x216c18486090cb1 0x291c27188290312 0x21bc2e084871767 0x2eac2bd8337066a))) (q (q (w 0x2ec4432885d108a 0x2bd6436892d15ea 0x216c5dac3090641 0x15ec2d58bad0452) (w 0x1ecc50185c1148e 0x12ec1e48bb1066e 0x21bc57a84c31016 0x2174422886d1756)) (q (w 0x2c3442d4af590ca 0x114405e840c961b 0xcdc5d94bab88b2 0x21bc0ae8583066a) (w 0xc9429f8ad0975b 0x62451d885b0b6e 0x27142bd82e51052 0x17045d685ed0c8e))))) (q (q (q (q (w 0x1ee44df898b1232 0x191a568c59510da 0x2b444344bad8afe 0x15fe3bb857e95a3) (w 0xd342cb85530a6d 0x2bd42438ad08eef 0x2ec607781c295a3 0x2b525d9c24d0641)) (q (w 0xcdc5234ad58982 0x1704243858302ba 0x2b44260886f0976 0x14da568caf510d2) (w 0x145c2cd8af5869a 0x14fc2a08867176f 0xf243d98a030b4e 0x5f45c5880a9773))) (q (q (w 0x15ec5dc80949717 0xdfc4e9849c9777 0x8a441487a10f7a 0x145c43385410b5a) (w 0x1ee43a1892710de 0x21a41e487b31406 0x1ef65d488668f43 0xcd43d087230b36)) (q (w 0x121c3d98a0302ba 0x281c434886f1776 0x1e864368ad110d6 0x6942fb829f0c35) (w 0x14a42d681cb036e 0x219c3b685410692 0x2464531884510ca 0x21a43d98a031316)))) (q (q (q (w 0x145c2cd872293a7 0x1afc3b2851513a6 0x15ec2be86b70e2a 0x219459883351772) (w 0x11ac236848710ba 0x21b4568886b140e 0x1e863d088690792 0x1dda4e9c3350e45)) (q (w 0x2bc1f847778a2e 0xdac1b385b487e3 0xfdc3ad833a9663 0x16da3adc239170a) (w 0x2e7c5d4c5bb06e2 0x1d0c2ca875b1773 0x1e842c3886b0f72 0x2523adcad1140e))) (q (q (w 0xfc424c47a18eee 0x2d6c1db43f19582 0x166c48e4b5b8772 0x24b25ddc53f123b) (w 0x15240d24bbd8eb6 0xfc428a83b10a4e 0xccc38a87310eca 0x143c2fb85f50782)) (q (w 0x1d0c4df89710c8e 0x262c3dc894f14c6 0x254437886706b2 0x217443285830f42) (w 0x15ec218886b108a 0x143c1df8b8487e3 0x1ee44a7874312e2 0x21ac436875b07e2)))))) (q (q (q (q (q (w 0x15265de886915a2 0xfc42a485951771 0x2b443ad8bbd10d2 0x145c59743f190da) (w 0x127402083bc8a93 0x14b400b8aa70cfa 0x1ae43b28515087a 0x25c428783c10e2a)) (q (w 0x267453187430e56 0xfa44c587b9129e 0x1e861a28b9907be 0xcdc1ac854910ce) (w 0x21744328583012a 0x21a4568886b108a 0x21845cc83dd177a 0xef25c2c75b07e2))) (q (q (w 0x2ee61a3843d0026 0x1c8c3d0851710cd 0x165411c833506b2 0x121c422885d10ca) (w 0x2e145cc83dd10d6 0x1d6c56883f110c2 0x15c21f8cbbd10d2 0x1e862cd875b8a2e)) (q (w 0x2525c2c50707e1 0x15ec2d3853f176e 0x297c4834b9990ce 0x15c4391837d066a) (w 0x2e6452fc59b0a2e 0x21a41e4848710ce 0x187c13a85fa9733 0x2e642a08923176f)))) (q (q (q (w 0x5741ac83330f2e 0x1ecc48c872b1406 0x2194434898b129e 0x12fc243886d10ba) (w 0x21ac1f884c1097a 0x178a5cccb8515a2 0x18625dec60307ee 0xdc08b4bb7976e)) (q (w 0x265415787eb08f2 0xc924cac29b10b6 0x26543e54bbf8612 0x216c436819902ba) (w 0x2bfc18485eb1256 0x21b45cc8ad50cba 0x130c40584bb090e 0x2e141f884c110de))) (q (q (w 0x10e42448906932b 0x21ac48e886695ab 0x1e5c5db853f068a 0x2b5419e833f0666) (w 0x253c4ce89190e56 0x12fc42e88651316 0x2d7256ac4bd0982 0x219c5c885970a2e)) (q (w 0x2b54434886b090e 0x2b445c2899510c2 0xfc4260886f10da 0x2a8c172893095ff) (w 0x2adc02185830cba 0x2ee41db83bd078a 0x1cac21c8489091a 0x262c4a78695133a))))) (q (q (q (q (w 0x21a457f83450cc6 0x21944ca886115aa 0x12fc25d886d108a 0x2b441f884c110de) (w 0x3bc22c43f1970a 0x4413f81b68913 0xeec295861f039e 0xccc1e2854706ca)) (q (w 0x298c42e88650d82 0x9cc4c441b79232 0x186432481d50a8e 0x1cc41f985ed153e) (w 0x160c43784cb036e 0x211442e88650af6 0x1cac3dc89bf1232 0x10f40558413129e))) (q (q (w 0xd144c5899d0872 0xe541c883b6839f 0x16dc12583da84ff 0xcdc19c85950b6a) (w 0x17ac30c853f148e 0x1a2a1b2c86d0cae 0xedc3e5804500e2 0x16d41df83d70776)) (q (w 0x1c6422885d0b2a 0x123629183bf1665 0xedc02280130d15 0x1c424646c18776) (w 0x10f421c80ab0d82 0x21144308345140e 0x14fc2a38b0110ba 0xd9443785ed0c32)))) (q (q (q (w 0x6dc39883f30b82 0x104c05581cf04fe 0x24643958439087a 0xd144c5894f133a) (w 0xfc4436885d10ca 0x1c650388610976 0x154c2a489531239 0x2ac1f941b7866e)) (q (w 0x2520e7c439087a 0x6de433886b036e 0x6dc2f6854f153d 0x21bc26386b70ee6) (w 0x21941e283c10b06 0x281c430886d10ba 0x24644ce80710b42 0xfac36041b79316))) (q (q (w 0x1b7c19f8439087a 0x1236268874d0e9e 0x1cca2a7c1711051 0x10f405583f30d82) (w 0x145c559474f8872 0x21ac4c5891907ba 0x154c48e4931867a 0x1d3c19e8953812a)) (q (w 0x219c422885d10d6 0x253c395898b133a 0x216c5cf8324932b 0x192414d82e50622) (w 0x131c4ca85ed153e 0x21b40db858310de 0x1c4503886107e2 0x6de2bd87b9137e))))))) (q (q (q (q (q (q (w 0x26561e2833f0e9d 0x2b464c589191605 0x153c1dc837d0eb5 0x73c28489310876) (w 0x165c43286b90e5e 0x1cac4ca886b10ce 0x21144c5899d129e 0x24c421d499590ba)) (q (w 0xe4413f83b90a9e 0x219c2cb8995072a 0x253c395898b133a 0x1adc3b98ad09263) (w 0x10f42a783ba8ee7 0x17b43b983c5067e 0x17041b2886f0996 0x21b442e88651262))) (q (q (w 0x281c43084bb07e2 0x24644ce80710b42 0x6dc4a7872b1316 0x202c5c6886e80e3) (w 0x6dc03884c9098e 0x7dc4eb40718976 0x153e2c181b78cba 0xcca498ca35039d)) (q (w 0xf74398823906b2 0x21744328439039e 0xfec11c41cf90d6 0xd4400649958676) (w 0x2b460fe85b6946b 0x160c52383371749 0x16da56ac4bb10de 0x69257fc597173e)))) (q (q (q (w 0x1d9428985d304de 0x2e2430c854b0e2a 0x24643c785ed153e 0x2c0e3d98a031316) (w 0x2d762d386410c31 0x21ac0e7833d1239 0x211442e88651606 0x21a4433898b133a)) (q (w 0x131c5ae853f0a82 0x280c4c589190996 0x2e1643483c90f66 0x64c5c8c98f10b5) (w 0xc545df885a9733 0xe645cfc5ab0452 0x2e64405848d174b 0x211442e88650536))) (q (q (w 0x123643783c90976 0x12ec5dcc58b14a9 0x262c4ce848d1256 0x253c3d98a030e56) (w 0x45c3f5448d90de 0x187c06780fd0536 0x14fc1bc83750876 0x2e1c559853707ba)) (q (w 0x21ac3a78517067a 0x211442e859b091a 0x1cac4c58919133a 0x2e1443483c9129e) (w 0x21b44308a0700e2 0x1d34268448d87e2 0x123443344d18dbe 0x10e42e4874e891b))))) (q (q (q (q (w 0x148c1a289230eda 0x21b4422885d091a 0xf24503886107e2 0x1cac4c58919133a) (w 0x12360388869129e 0xa6c2e4caed1619 0x132420c880b1256 0x1c45c2886f091a)) (q (w 0xfc44368861140e 0x174405883ee80e3 0x1ddc11c43ef8ba6 0x247c5b1448d87fe) (w 0x12c42598389070a 0xe142b8474d8a02 0x299429d476d8b0a 0xe2409c800d06a6))) (q (q (w 0x1dde28084b10966 0x28dc523842516cd 0x284a532c5010b06 0x165c57f87770b0a) (w 0x12d4200897a8eef 0x1dda4bdc5010962 0x1dcc30c83590a7e 0x246442e88650bda)) (q (w 0x1dde29185a11316 0x21aa509c0ed08b5 0x12ec4368777091a 0x132c1f8886300e2) (w 0x1236267880b098e 0xeec1db80450705 0x14241f785250eef 0x1b7c35c871d0e5e)))) (q (q (q (w 0x21942f686190a8e 0x262c48c878f10ba 0x131c265894f0e56 0x2ace1d0809c8a4b) (w 0x60c19e8a130fd5 0x20a40068509076e 0x12cc1be805b0272 0x140425d83ff0962)) (q (w 0x1dca576c4cf1016 0x21941e283c90a4a 0x17b426384cb10ba 0x123429288668ee7) (w 0x2bb4435843110da 0x218c038894f0e56 0x248c581448d87e2 0x17b43b9848d10d2))) (q (q (w 0x132c2638aed10d6 0x21b4422885d10ca 0x1c421883f110c6 0x253c395898b1232) (w 0x14962c18364891b 0x21bc4c589190976 0x13423b9c5c1091a 0x152c5cc880b174a)) (q (w 0x219449586190536 0x262c48c84bb10ba 0x2bb643787b31406 0x6942a0870b16b5) (w 0x152c5cc84d10722 0x29542bd85a70a9a 0x21744328aed0be2 0x280c39584bb108a)))))) (q (q (q (q (q (w 0x253c1e4886f0f66 0xa6c2bd8b9e8e17 0x13242f78a471016 0x21a41e4870b081e) (w 0x12ec43685c10ee6 0x262c48c80710862 0x123443787b31406 0x16544b344c987e2)) (q (w 0x2edc385c53f0bdf 0x217443287150f32 0x1c2c30c477390de 0xf0443487730832) (w 0x21b41df83c50792 0x3b4567470b90de 0x1dce22d864f8c9e 0x1c2c1db8967867a))) (q (q (w 0x12c4259837d00b6 0x1234264886b07fe 0x262c4a789190e56 0x218c03885010976) (w 0xd344aa448d87e2 0xe141c4833b001a 0x100400644c98a02 0xe14280874d12aa)) (q (w 0x3b44bd470b8712 0x1ddc19e84590e16 0x1b7c38e85050a02 0x11b4235885d10ca) (w 0x12ec22e846f0fd6 0x133c40584cb10c6 0xd2a52ac94f0e56 0x1c741c187770002)))) (q (q (q (w 0x1adc36f84910e26 0x6282846b08da 0x202c19e895512f5 0x41c684cd04fe) (w 0x21943a684010992 0x11bc3f5843110ba 0x140422e886716ce 0x253c39584bb10c6)) (q (w 0xfc4038886d091a 0x12461cc89408003 0x15ca266c5410b4e 0x160c32e86df83ee) (w 0x219426688690b2a 0x21bc25d886d10ba 0x1162389c5230a32 0x1c4c0004acf867a))) (q (q (w 0x170452a87b31406 0x11ac23683f100e2 0x6436848d0a0a 0x141628083ff16c9) (w 0x1174282800110d5 0x218c25d8071091a 0x934192400187e2 0xa6c038c2e510b6)) (q (w 0x2a7c2f689c51576 0xc94292886e864b 0x25c428783cb0f96 0x1ee44a78919137e) (w 0x21a4430886d1316 0x12362e08001125a 0x21bc292c4db15e5 0xf2c3e583250e27))))) (q (q (q (q (w 0x24644df89710a1e 0x12344c587b9129e 0x21841f8886310da 0xc96000892d10d2) (w 0x9cc0ea835916c1 0x192c30c861d0e22 0x219c436884510ca 0x1d6c1c28994891b)) (q (w 0x1c4648e89530aa6 0x13c02a809d0f95 0xd44287800d0796 0x2543ab836d06ce) (w 0x10e43ad8579133a 0x145c1ee8405094e 0x17d40e7404f867a 0x145c388848d067a))) (q (q (w 0x21ac430886310da 0xfc443488670b2e 0x24644ce8325125a 0xf043dc89bf1316) (w 0x44a789710a1e 0xa6c1888070839f 0x1ee44df892b0c96 0x1c42fa893080e3)) (q (w 0x217443281cf068a 0x21a443083f110da 0x262c4ce8325125a 0xf2c3e583c1078a) (w 0x44a789710a1e 0x2e642e4880a80e3 0x24ac2f58a36839f 0x21a443781cf0536)))) (q (q (q (w 0x279c42d41cf925a 0x73c26d880b0326 0x24b4434807110de 0x41f8886310da) (w 0x298409e84e880e3 0xc9628086d8839f 0x1c4000892d10d2 0x8e2038c3f110c6)) (q (w 0x1142246c549066e 0x8e41a6891d06ea 0xbbc12c8a248a93 0x4f40a1880b10b2) (w 0xe2442b84b90236 0x1154574800d01de 0x1fac280845d0e1e 0xfba2e4c5ed08de))) (q (q (w 0x1cbc2898bad0d2e 0x1c5435c87650ef2 0x11645d8853a8d2f 0x1de61a6855312aa) (w 0xfd434b838d0676 0x117442e88650b92 0x1404235846508da 0x168423787eb10c6)) (q (w 0x21ac2cb85230bda 0x341a7870a8d2f 0x172420084a7157a 0xe241c2846f0fd6) (w 0x191c2bd85950ae2 0x14643dc89bf0bda 0x1726431886b0d2e 0xe2419a8337039d)))))))) (q (q (q (q (q (q (w 0x340e7c3ff0472 0xffc282870f15d2 0x1174000863b0b92 0xfc44318a070a02) (w 0x1de22e4c86d00e2 0x140453289bb09ae 0x7dc32e46978b2a 0x2cc45b584528e17)) (q (w 0x1de6280870b1376 0x1de41fa84a7148d 0x15c42b983850712 0x16542c186970a32) (w 0x11bc3f58a0708ba 0xfc4431886d00e2 0x17ba34bc5c910de 0x11444dd836706d6))) (q (q (w 0x21bc34b83ff0a0a 0x281c280845d0b92 0x172603883f110c6 0x11443a6834d1375) (w 0x14fc57a46978a02 0x15ec2c485a70676 0x291a3a6c59b0ae2 0x18442d3857b0a4a)) (q (w 0x13243a685110ba2 0x1a5c1ee840107ea 0x21b423787eb08ba 0x21bc3de8a0710d6) (w 0x211442e8865173a 0x21b403883f110c6 0x1ecc501898b0f1e 0x172443483c90002)))) (q (q (q (w 0x2e64405400190d6 0x202c09e8a608993 0x20a4483817d06fa 0x1154228864f067a) (w 0x253c395800107fe 0x140422e85c910d2 0x1c41f88863140e 0x1c658784b28003)) (q (w 0x27fc5a043f18976 0xa6c29f853b0a4b 0x1b722e4c61d0c32 0x187c2e3853f167a) (w 0x193e42b8a210c3a 0x50c34bc3890969 0x216c2cd864e8e9b 0x10e42e289228c9f))) (q (q (w 0x1d4c3ab89a11232 0x170c49a87848ef3 0xf7421c87610e72 0xf243bc850f07e2) (w 0x219c1a286d910d2 0x281c430886d163a 0x4435863710b2 0x16ec12587ca87e3)) (q (w 0x160c33283bf0796 0x21ac3178ad48f7b 0x28ec5d449318002 0x1d5c48c83651376) (w 0x160c3de89310a1e 0x21ac317886f140e 0xfc441486650002 0x1ef60c48b9086cb))))) (q (q (q (q (w 0x24c63178bb910dd 0x254e0a18389096d 0x18dc42c89310b91 0x12dc2b482de8b93) (w 0x193c17e8b090cba 0x254c317886f0b92 0x1ef22e4c63710b2 0x18bc437864f8976)) (q (w 0xa6c29282969263 0x3842e288570c3a 0xcf44de8439019e 0x18dc42c89530b92) (w 0x1d4c4d0875f0dde 0x149628787571232 0xb7c29f85670a6d 0x17262bd86550b4e))) (q (q (w 0x17242ba8637163d 0x18dc42c862f10de 0x2ca408a45c990d6 0x215c30e829b052a) (w 0x10e406780e10b8a 0xcf41b4836d137a 0x136c25184a50b92 0x246429284d31376)) (q (w 0x1d643ab89a11406 0x21b4498850f0ea6 0x18bc4378a0710c2 0x20a4332800110d6) (w 0xd9443483c907e2 0xd9425087bc86cb 0x18bc43781830fd6 0xfc4414800110d6)))) (q (q (q (w 0xcdc2518a4686cb 0x21a42c18a6b0ae2 0x146433283bf0792 0x134e2c18b24894b) (w 0x21a43bc864f0a1d 0x219c1a284a509a6 0xfc4332882906ca 0x21bc503886110da)) (q (w 0xd96000886b0c5e 0x263421d83dd00e1 0x28d21f8c7531342 0x1d6c2bc809503e6) (w 0x2652252c59b0a2e 0x12941c28389146a 0x1234319840510b2 0x166c388854f10de))) (q (q (w 0x1496572875a894b 0x17162cd854f8a2e 0x18f421d89a30c31 0xfc4414850f01c2) (w 0x14f429f81c110ae 0x26540068351123a 0x171425483850712 0x18cc1ee840510b2)) (q (w 0x2184436886f091a 0xf242cd8517140e 0x41b284a510d2 0x169c19e8bba87e3) (w 0x1d644d08a030872 0x1ef441444a58ea6 0x17121f8c3f10b93 0x14e2246c48d094e)))))) (q (q (q (q (q (w 0x199a31ec53d06d6 0x178c328875b0946 0x139a327c5170b36 0x15ec29f88690792) (w 0x13c3ad891d0e22 0x12ec246864f094e 0x281c430859b07e2 0x7f45d4404f86ca)) (q (w 0xf2443485830cba 0x18cc2e4886e87e3 0x4038848d90b2 0xcdc5c5860c8b93) (w 0x123413185e70472 0x193e414800106ca 0x14442b28b830a4d 0x195611c8337165e))) (q (q (w 0xbf4388c5830cb9 0x21a41df865515a6 0x12dc1be86db076e 0x1ce44b989351612) (w 0x193c42b80e1087a 0x12342e486651052 0xd141b28a070002 0x1236430804f10ce)) (q (w 0x1d3c21c84151245 0x1d5c4ec89a11232 0xd141e4850f0ea6 0x194c09f82dc8b93) (w 0xcd419b85e709d2 0x18cc42c823904c6 0x161c592464f90de 0x19562e48b348ca7)))) (q (q (q (w 0x170402788670976 0x21b44308a07090e 0x12341b2885d108a 0x1de652b85ee8ebf) (w 0x149c29f8a3b0b79 0xefc59789350a22 0x10f44de83370e72 0x193c42b80e10472)) (q (w 0x193e25d8a0710c2 0x20a432784db15b9 0x1724434875f0cca 0x211442e848d0976) (w 0x121c503800110da 0x219c1a283650b82 0x1792246c861009e 0x12d4171856f0c1a))) (q (q (w 0x8a4051464f84c6 0x288430e863f062e 0x1e7c39e870310b6 0x934051463f9342) (w 0xf2c3e580330c7e 0x2654434806d077e 0xe1436d83bd076e 0x3425a864f06fa)) (q (w 0x10141fd886d0e9a 0x2c3c39c897306ca 0x10e4437863310b2 0xd14000848d07ba) (w 0x281c430804f10ce 0x20a433286528c7f 0x15045ae85c88c9f 0x18fc32788690792))))) (q (q (q (q (w 0x21b4422885d10de 0x280c1b285c1090e 0x10e44d0879f0e72 0xd14503848d07ba) (w 0x18fe430804f10ce 0xedc434859507e1 0x2a441be89950db6 0x28da327c345096a)) (q (w 0x194e2ca85831296 0x9fc3b2870d0eed 0x1e141e485c90a2a 0x193c257865310d2) (w 0x1704243884510ba 0x10e439c893512e6 0x1726433834507ba 0x15042888b530b4d))) (q (q (w 0x194c43487850792 0x172433284a910ce 0x24d41b2886d0c7e 0xf7421c87391406) (w 0x219c1a28a07091a 0x19522e4c861009e 0x12342e484bb0942 0xd942e0804f10ce)) (q (w 0x21b4422885d090e 0x219a027ca0710c2 0x2c7428883658e6a 0x160c55183f10e46) (w 0x211442e88650b2a 0x2eda246c33510c6 0x122c1ef850f1242 0x143a1efc6310c6a)))) (q (q (q (w 0x15ec3ab865f15be 0x1d843a8899d0bd6 0x1aec3ca83df0872 0x150459385270a2a) (w 0xf2458e8867068a 0x216411c848d10d2 0x21bc31a886b0c72 0x2e3a1efc8630c62)) (q (w 0x2184436848d162e 0x21ac31c8859140e 0x218c318886f0c6a 0x143a245c001009e) (w 0x1d5c1db848d891e 0x10e439c899d12e6 0x2c741a28866891f 0x122c43483c9091e))) (q (w 0x443683df07ba 0x13c4318a0710c2 0x144428b836487bf 0x217443287231546) (w 0x162c3328863108a 0x199411c833507e2 0x6cb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74959820859572488577343534),(2,14794586003383372562438),(39,614084456070162677555184394286),(56,67103500542408131064741934),(74,1094505015002120238),(163,119859250954395),(164,1753183),(167,1121530463808970968),(169,14832328853),(174,614084153322198939836036661294),(210,1819509228529057826),(219,1139544312227094748),(220,10847144907794660253702),(231,623995230197820534378716028974),(235,127243279689435022388150280),(238,163830319898634),(239,163831125205002),(283,864786795631353905),(284,1094490171595145262),(302,34458075451054643992657938),(303,11289920815357093109778),(319,12322848430735546228806),(337,1116976274834137143),(340,9150449786876590481433),(355,93693927983656080322551830),(372,1134992872366907451),(402,16175030487),(409,14794739153262386675778),(421,12027736550504451858438),(431,2028461339082590766840669842767906),(434,2821375059131464032013420720116875926323191854),(445,7969930299079226622057),(449,1486237360156401674),(470,1139547611231781084),(495,5030587293581873042945836042543150),(503,7505328437694192634765444486185044),(505,12470512453668838203410),(535,73752592536779443454320793),(580,8191327264457341984921),(582,871548477821457812193781874763),(583,21270142901700136816989598196962025542),(584,37480722248672668763619394),(594,480519082078290642479656648335246725103696),(612,1139531663682011182),(614,4103511361706986564569685700215325154739814466),(616,2515266406971510306941989988876316),(617,626472622171621152802621210655),(626,138553297944732),(627,34156139369259239916372048),(633,95),(634,38690127656611067336474650),(639,11677720622),(642,1094495670428696791),(649,23757373539),(650,23757471843),(658,1094505566838735050),(676,73450766937268105046769710),(679,133606636576970),(693,869297544366366874),(703,217710819385420),(704,8892402629995448893585),(738,16309346506),(759,139104396050640),(764,13724918087124272185396),(765,13724936101522781667380),(766,13724936103172250435636),(786,9187582049925356470422),(798,1071983720075436198),(809,9335147008512400974026),(817,237503102533726),(830,14351864145614343323654),(831,114856992344515369245704252),(832,14499438098204019736582),(833,14647012050793696149510),(834,1747451634491129890),(835,282280554242613596177530372114),(836,14942159955973048975366),(837,15089733908562725388294),(838,1842027226665910306),(839,1896072624640409638),(840,1616823056242884630),(841,3514655),(842,3547451),(843,999920078253408395),(848,3186971),(850,130857722011691),(853,8486502191785355919560),(854,3547423),(856,3318049),(857,1769969632627982370),(858,1787984031137464354),(859,14499591248083033849922),(860,14315123807345938333762),(861,3187043),(862,8228094636420488282251),(864,67963555842068352477073370509482319890),(865,38690127629586719383674911),(866,3186987),(867,3219763),(870,3383599),(873,166584602542174),(875,11179303431549678649392),(876,1974494),(877,12322934004626561294410),(878,11437526296992653131814),(879,130857723248829),(880,16980123824),(881,11326598117525976858630),(882,3383607),(883,1418664672638681126),(884,1400645325454360590),(887,3547447),(890,130870832208791221827944477),(891,3416379),(893,1693419988129865753),(894,3350845),(895,136355885244595),(897,3547457),(898,38690127656591273710993430),(899,13097638698481107927106),(900,3285347),(901,139104060407979),(902,3318091),(903,549710364953929346488751300654),(904,139104395952316),(905,995415925850079278),(906,14942313105852063088706),(908,11806479192865622130736),(909,3187019),(911,130857722667147),(913,1071986468854644940),(914,2842959),(916,9187564047075276284112),(917,3514703),(919,3187027),(923,95667712540701),(925,3514711),(928,1085498367919390865),(929,3416411),(930,68725584314442),(931,130855441088611),(932,3514715),(934,999920078253678731),(935,31243321877580584061201579937868077580969868541986),(938,3121505),(941,1094505567174320330),(942,8191340772507713495179),(944,2454458798286921186300601679102022),(945,8523233530002002821255),(948,38690127656593473002684442),(949,2941263),(950,1085498367248392397),(953,67103316034428399380414510),(954,184176788586590),(955,827043686091145484349154623558),(956,108208195993492474487914566),(958,69823509818040105039192202),(961,202868486258782),(965,15200693644016407478328),(966,3416435),(967,3449203),(974,837771247530205330),(976,133606502359242),(977,126455515504777),(981,8892402621749313249456),(982,2454431560583631633390943951290402),(984,13577380161132188786736),(985,233105056022622),(986,1035943925054292115),(987,101167352135815),(988,228707009511518),(989,130857723248827),(991,1094477525802115206),(992,176480207192158),(1153,200119438647372),(1154,1504246261309063238),(1155,1504264403250921542),(1156,196819561537603),(1157,196819561537571),(1158,119311240405196),(1159,3383655),(1160,3383583),(1161,16174817468),(1162,2941231),(1163,4237612569590951963057511799170157659135107154),(1164,3449209),(1165,39881505258598139833486266248712544302),(1166,133606233923782),(1167,119311441690777),(1169,13872496542763753201752),(1170,8486484160886587252763),(1171,227057742069854),(1172,3088719),(1173,38690127778221451616387128),(1174,38690127742180559835299919),(1175,3088743),(1177,131951059673118),(1178,3481959),(1179,207266532769886),(1180,3088695),(1181,119311240405195),(1182,3023183),(1183,13023977843319485694008),(1184,37480722248667720424423490),(1185,281390219170921886223164729381133277553191857295032354),(1186,1071959527396786318),(1187,11142297321521979711530),(1188,828762948495417479),(1190,3023151),(1191,235304079278174),(1192,2482463),(1194,8191322754810400415879),(1195,1094477525801844870),(1196,133605831188693),(1197,999917328803635350),(1198,968384434159337639),(1199,36574175493948582075686982),(1200,8781713125366574694539),(1201,16174669963),(1202,16980541611),(1203,67103316034415202824413230),(1204,1121523864993988761),(1205,1139547611231568050),(1206,1139543212849643722),(1207,851266649557827642),(1208,3514721),(1209,3481935),(1210,119860459298971),(1211,2744623),(1212,3449143),(1213,8117553798961654112390),(1214,120407060603014),(1215,3383643),(1216,1135026965348048954),(1217,2842939),(1218,12953559224),(1219,1581240),(1220,247613398103517356856889901090),(1221,230906032767070),(1223,16980345025),(1224,8966117539351138853062),(1225,3481903),(1226,8966104020304845455406),(1227,1697887849535553558),(1228,11585361489697134043162),(1229,2810167),(1230,3449175),(1231,2810143),(1232,3383639),(1234,8486326530506415587462),(1235,1292563332980850710),(1236,1616854393935183942),(1237,38690127656586875127513102),(1238,3547439),(1239,2810191),(1240,529896368500471543287483908110),(1241,1071953480082636939),(1242,12953551023),(1243,16980123823),(1244,1040432131183337622),(1245,139103053766856),(1246,38689020824942297481789462),(1247,3416445),(1248,1121530462063755417),(1249,1409681662438342690),(1250,114852675792886374056296508),(1251,71938023085116998112632966),(1252,1139547611231617208),(1253,103366643826827),(1254,8191340775807120490643),(1255,1071959527463968934),(1256,1071986467243778223),(1257,1071986468854644937),(1258,71939646596776410226426055),(1259,133606502359210),(1260,3383631),(1261,136352327803005),(1262,16644055070),(1263,1139547611231748312),(1264,9335137999663073435824),(1265,16644571265),(1266,2941271),(1267,16980517057),(1268,4868347809887209883372199875231790),(1269,8781690611216728539278),(1270,1135007723424800798),(1271,9150666030030670061632),(1272,13208413754460270542886),(1273,8080597228530393317516),(1274,999917329071677587),(1275,9150670558927857172656),(1276,1035930179346415643),(1277,188574835097694),(1278,16644964481),(1279,842274297670213779),(1280,1085498366644265136),(1281,3481969),(1282,133605831123122),(1283,1117010367009726510),(1284,15973564605),(1285,316946806196426584322304425998),(1286,792727552393306248),(1287,3383667),(1288,8486484158686758821927),(1289,8191322758108935299207),(1290,103366642786347),(1291,2028448957264014187361744988487686),(1292,247607957051741242705001398278),(1293,13208332681418425950255),(1294,1135043453391888414),(1295,828762947891413043),(1297,11142297321521912561678),(1299,114852675792889672658419741),(1300,130857051578507),(1301,130857051201579),(1302,130857051480203),(1303,1139543212849643690),(1304,13651694063531701583922),(1305,12359895052267089952816),(1307,139104597450972),(1308,864757652734271518),(1310,8191340775256492564627),(1311,136355885498585),(1312,67103316034431699526033555),(1313,8191345281055680061587),(1314,130854568714382),(1315,9335169527061367455956),(1316,139100838338669),(1317,139102986403949),(1318,15975429839976319565866),(1319,8892402629997193986249),(1320,11437445227251558137903),(1321,1139545411738575036),(1324,1134973634403524686),(1325,1080943079768596527),(1326,16175128798),(1327,6774938899330242511935355126423631),(1328,1094495120404332698),(1329,3449191),(1330,76473708765689470978318551),(1331,121510599164104),(1332,70125667395848190443806784),(1333,74962293218737005958660296),(1334,121510196510920),(1335,9298280542513307254996),(1336,31435871654542306642804758),(1337,9187577558973267247304),(1338,2028404386284037923460473700827142),(1339,869281050081263756),(1340,869281050081263755),(1341,1116998823077920920),(1342,134156726853683),(1343,1094477526070509718),(1344,1094477526070542490),(1345,106115422830746),(1346,139104060383445),(1347,16913006721),(1348,1544765462205054998),(1349,12550815898),(1350,9150679565576684863698),(1351,8966117539351138853014),(1353,12953452701),(1354,316949526759190142087810760792),(1355,999917328870744214),(1356,999919527894032538),(1357,1094498968359362743),(1358,133056142303399),(1359,316950433490470860304155344952),(1360,1121530462130938039),(1362,13208413754460270772294),(1363,2028466290842674116885172300431366),(1364,1071983718934585510),(1365,134156727935186),(1366,139104597278909),(1367,190773858353246),(1368,13873054995715153789016),(1369,7674768884196946591880),(1370,9187564047074940551344),(1371,2028466291749516060052333485178886),(1372,1085498366040080489),(1375,7674746351355872551052),(1376,1558314196654440474),(1377,287236849347507371761057022026),(1378,1139541562776723658),(1379,1099011914909311159),(1380,940873120095352194018654560305),(1381,8781695141208057888968),(1382,136355885457620),(1383,999917878961684551),(1384,1085498367919587517),(1387,74962256325246109491986630),(1388,61057026490673648194666635),(1389,16711532590),(1392,1035929081647349934),(1393,13577380161132188991567),(1394,130857790357706),(1395,1094477526070411403),(1396,999917878962176135),(1397,11693284394948285278327231313685731600610206695458),(1399,209465556025438),(1400,1950088878576943126),(1401,11678220334),(1402,8781695141208057897161),(1403,69521204589670402100478086),(1404,106115422945437),(1405,38690238463189494440640604),(1406,38690238463189494440640603),(1408,15052993570294320398402),(1410,316949525762953342426439565343),(1411,12987485179385716899920),(1413,119861063278730),(1416,11437373169657520209951),(1417,38690127656592922642825242),(1418,16980541660),(1420,856691382891383663475881893919),(1421,14647165203422227562562),(1422,1892574),(1424,614085362801592058547415859383),(1425,981902380739747991),(1428,116560246309013),(1429,133604756594787),(1430,9334903784442620657695),(1431,9298276039463033012434),(1432,1085498367919333575),(1433,9150670557827942711496),(1435,981902380739748019),(1436,9298276039462093471922),(1437,134156727500883),(1439,75264635322574957228515506),(1441,5030639293108779500976207186739246),(1442,8191327264458147291289),(1443,8523395679382683172999),(1444,126035239624324992524320828),(1445,19109680905699008494701080303833989126),(1446,124524082349806706055938108),(1447,12953550905),(1448,2596428236361126785952045410631750),(1449,130857051963501),(1450,41210936236965038849050307262394458158),(1451,103366625961301253300871193),(1452,91819019985034),(1453,6775131975356348764950071230414920),(1455,33853944789823832900304962),(1460,968358042658816138),(1462,20771479616325677961960456857401491490),(1463,13577600845760602898512),(1464,12953542832),(1465,16174817467),(1466,999920078252761115),(1467,1139547610761887957),(1468,132507124957360),(1469,136903694680181),(1470,103366643630131),(1471,106115490046105),(1472,8191322758105713991815),(1476,931042135440921994812029796393),(1478,139104060407965),(1479,73451135890155729866571822),(1481,1085498367919390909),(1482,2312442308819152052944432278290450),(1483,5132063721434494101081575699095752),(1484,1139531663681110045),(1485,139103053611165),(1488,1139540461520126109),(1489,9335115460771932651551),(1491,1927611016977039451),(1492,1085498367919333552),(1493,73148203422957272563351750),(1495,626471110239484295984830455961),(1497,132504104698001),(1498,139101174366365),(1499,7627107077052457967525339046019156),(1502,1139544311555875029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160c51b85db0f75 0x122e2c5872287e3 0x219c28b8b55066a 0x21a41e4848f068a) (w 0x19941b283dd07e2 0x281c430886d07be 0x18d4435863910b2 0x13c431863110de)) (q (w 0x19442f143658002 0x1b6a1efc51714be 0xf7c4338aeb06fe 0xf24287875313b2) (w 0x217443286d910d2 0x21ac5038861108a 0x218c318886f0c6a 0xd9425d8001009e))) (q (q (w 0x1d6c1ce872287bf 0x15ec25245c98a2e 0xd14433859b0b92 0x21a41e4850f091e) (w 0x21841ef83dd0db2 0x218c31a886b140e 0xd9425d8001009e 0xf7e2ee865886cb)) (q (w 0x140c1b2448f85ba 0x1404038404f809e 0x196c18184c880e3 0x291c2bd891b0bd6) (w 0x1c41fa8b1d10da 0x140431b885914ca 0x13c435862f10de 0xd4c22c43658002)))) (q (q (q (w 0x132613582e2894b 0xcec31fc34f08b1 0x1174317886f0b12 0x18dc42c874d001a) (w 0x3b4523886b0a02 0x1c420083f5001a 0x1d341b2846f0fd6 0x18bc31b886f10b2)) (q (w 0x1404000886d10d6 0xda43b94071809e 0x12cc258805b0472 0x140403883ff0a0a) (w 0x2cc42284071809e 0x240c1988bb686cb 0x9d4346877b0f36 0x16b4491861f03a6))) (q (q (w 0x1d643ab8a031232 0x14162a0850f09ce 0x17ba327c6330e25 0x1c4a32ac36f06ea) (w 0x4038886b0c5e 0xd3c4ab82e28e27 0xdbc1ba85b48e6b 0x15bc2b2873508a2)) (q (w 0x2cbc274813f14c2 0x16540e78335066e 0x1cd61ff85010472 0x16542c1865506c9) (w 0x140439a89bb06cb 0x259c4f4473587fe 0x144409f8a6106fa 0xcd419b8b2f09d2))))) (q (q (q (q (w 0x21b411c8549039e 0x1cda0e7c3ff0a02 0x141239bc45108f2 0x219c1e4884510ca) (w 0xe24530474d90d2 0x1c3c00681430ea3 0x1cdc1a7834d0e9a 0x18ec4dd84db1016)) (q (w 0x17041ff8735039e 0x12ec32788590e26 0x4436850100e2 0x24645db4071809e) (w 0x133438a87810f32 0x150428284bf097a 0x14541bf8706839f 0xf242a0895f16a2))) (q (q (w 0x1c1e596865c8c9f 0x20a4389c64f0af6 0x11742358451067a 0x219c43483c9039e) (w 0x8e42a4835906ca 0x218c422885d10ca 0xfc22a4c86b10de 0x1c1c41443f18b2a)) (q (w 0x21ac318886f012a 0x218c31c88590c6a 0x122a383c00100e2 0x1cd619a85170b36) (w 0x4ec030830302cd 0x2e640c3880b0f96 0x18c4437863910b2 0x255439bc00d1052)))) (q (q (q (w 0x218c31a886b0806 0xb8a3afc46f0fd6 0x176c2ef857700b6 0x342bd865703e6) (w 0x1d7c19e834f0c9e 0x1cd443381cf08d6 0xf24383833506b2 0x152420183f110d2)) (q (w 0x21b4422885d10ca 0x21ac31c8859009e 0x218c318886f0c6a 0x19721f8c00100e2) (w 0x1c1e2c185498602 0x1fac07480ed0e6d 0x162c437473788de 0x176c391475f8c62))) (q (q (w 0x199422b875f0cae 0x21ac318886f066a 0x1c4a3afc8630c6a 0x11ac39b875f067a) (w 0x1cd443381cf08ba 0x21a41e4815d06b2 0x21941f888290e0e 0x2164436884510ba)) (q (w 0x21ac318886f0c72 0x403888630c6a 0x2e5c19d415d809e 0x160c11c8b8f07ee) (w 0xfc62ed8658839f 0xd9427187230606 0x160c0e78335066e 0x137c57941cf8b2a)))))) (q (q (q (q (q (w 0x21bc11c83f70676 0x4ec16f470790d6 0x3439bc1f30e27 0x1fac20189550ebf) (w 0x141422e846f08a2 0x1cd427188670606 0x21943838335066e 0x21a425d886d108a)) (q (w 0x1c1e435886f039e 0x11ac1c689410c9d 0x219c3a6833b08da 0x219411c8b4307ee) (w 0x2164318886d10ba 0x21a431a886b0c72 0x193e18187368473 0x193c00684030e1d))) (q (q (w 0x1cd41a784e30e9a 0xcf411c8335066e 0x73c43483c90e0e 0x21bc31c885910da) (w 0x218c31a886b0c62 0x12ec027800100e2 0x2545d141cf82ba 0x18c4437863510d6)) (q (w 0x20a4000807110c6 0x8e639a84d2812b 0x134e07680e90019 0x4dc327c0c70189) (w 0x115c1a7800d12ae 0x117423787eb09a6 0x8e443483c90a0a 0x12ec436884510ca)))) (q (q (q (w 0x1cd443388290cca 0x1cdc027863510d6 0x138c318886f0606 0x57404a8337066a) (w 0x218c31c8859039e 0x1c8a027c00100e2 0x13c2c5823987e2 0xcd419b84e30606)) (q (w 0x5740e78665012a 0x18c442c886b10de 0x1c443186390c6a 0xab438c40018002) (w 0x2c204404f846a 0xd1421c40718716 0xab411a8316812b 0x192c2fb85f516da))) (q (q (w 0x7a42bc415d8c9a 0x8d60f482de839f 0x15f42d343f185f2 0x2eaa383c3c30a0b) (w 0x1752387c337069a 0x24aa39ac24f07ba 0x18dc493474d8bd6 0x1e1613182928ee7)) (q (w 0xcea3cac1d9059d 0x15c23dec4d909aa 0x1b240ee47cb95ca 0x1c6c35c41dd8d6a) (w 0x24f42d546c98eee 0x14dc01581c28fd7 0x9b414c480b8a72 0x215e2ab833a908b))))) (q (q (q (q (w 0x216623b84730675 0x1292432c55515e9 0x117c287486781e6 0xda4565486b898e) (w 0x11f419d491b8a6e 0xaec191492188fe 0x24f62148a6e9263 0x24324a5c551029e)) (q (w 0x1972486c4230746 0xc7a4a9c58b1412 0x18b24afc3090576 0x4e425949678576) (w 0x268e14d8a1e931b 0x15224f4c3851589 0x140433345498b16 0xb7c05f826a940f))) (q (q (w 0x166c28c4a1f85b6 0x1c8634587209443 0x28964c5878f0ba1 0x251ac37d16a5) (w 0x98414c400195b6 0x107c2998456946f 0x3bc316862b052e 0xf7422b4a3b8572)) (q (w 0x295e2c58b8c94ab 0x15da52fc5110ae5 0xf945a54a6586fa 0x27ec1f380949523) (w 0x18942f240958c6a 0x27ee0f482da8c4b 0x10142f44aa384c6 0x2af64dd83ac9577)))) (q (q (q (w 0xcc41f187210705 0x1d3c21c80450026 0x27644d089070776 0xf2428789bd0ea6) (w 0xe0e50482de8663 0x138a1f1c0670135 0x17fc1d686590606 0x2b162c886588e43)) (q (w 0x2b4e2f18b370bc9 0xc7256ac5110aed 0x98c5704adb85f2 0xcdc3028a7295bb) (w 0x2b962a881c695bf 0x1962575c6050675 0x19c0b04aed8b16 0x1d062c3874095e7))) (q (q (w 0x202a57ac46716ad 0xcea57fc62d0572 0x12d2581c9bb16ee 0x2a142404b098f7a) (w 0x2712240c5830caa 0xcdc27149c58bda 0x172e2e58282961b 0x17e2587c2b7063d)) (q (w 0x299a2fcc7150f32 0xefc2874799873a 0x2c7e1238320962f 0x2c9613b84170bf1) (w 0x1152593c14315cd 0x178a596c40301e2 0x2c943234b318c02 0x2a1419d4b258c9a))))))) (q (q (q (q (q (q (w 0x29b2542c5830caa 0x154457f4a6d873a 0x10144c64b358cca 0x2cde20d840c931b) (w 0x2cf629b837515ad 0x186a5a0c79f0c31 0x15042d64b4384ee 0x260e4c182d29697)) (q (w 0xa4a5a8c0d50509 0x442f4b53849e 0x196c2c78aea8003 0x163e2ab83070cba) (w 0x216c2c882490b75 0x21bc33b88690cf6 0x10a419d4aeb8cda 0x163c18383a30cb2))) (q (q (w 0x16da2c7c3710b5e 0x2bac2c785910492 0x19cc436867b10b6 0x19b4437867710d2) (w 0x195c48686268b1f 0x21a42ca858e8b5f 0x16d2000c0010cee 0x182a2c7c33b0752)) (q (w 0x42c0b54869884a 0x21be1ba855e90db 0x2bae2fb85f516d9 0x16b25aac1210935) (w 0x145c56b4b578a7e 0x9c05e800c96bb 0x2d8e0c4882a96c3 0x22125b2c1d90425)))) (q (q (q (w 0x7bc17142af855e 0x2dae28b857896cf 0x2db238cc7c10e31 0x21c23e0c54b0a9a) (w 0x21c4d94b778c66 0x48c093868a9707 0x2e1e1158684970b 0x1a2258cc6391631)) (q (w 0x27825c5c1250252 0x4fc16f49e187aa 0x8c10c81c2971f 0x109420d85e29723) (w 0x2e660f782de972f 0x88a5cec517172d 0x106c2044b9f847e 0x2c8e20d8b229747))) (q (q (w 0x15e42b9839f0715 0x2eb61238a92974b 0x24be30f892f0a55 0x2ce0b380b302d5) (w 0x2afe0528379157d 0x191a5d8c9191245 0x2fc16d4bb78c22 0xe4c2d34bb985be)) (q (w 0x1dbc39583c3076e 0x201a1e1c90f0efe 0xbbc4034bbb8322 0x24f649e8626977f) (w 0x29ba5e0c2590ba5 0x2d8422c4a6f8ab6 0x8fc4fb4bc388a2 0x1b5e36b8214978b))))) (q (q (q (q (w 0x12ca5e3c39b07b5 0x11625e4c33b0846 0x2ec0064bcb966e 0x2f3e13485e8979b) (w 0x11545e8c36906ad 0xffc2f44bd388b6 0x2f5e1ff8bce97ab 0x2f225ecc1ed0991)) (q (w 0x6f414b4bc99532 0x2f760e1853c97b7 0x44a5efc1970ff1 0x1b9c1684be1818e) (w 0x2f8e0e388448dcf 0x196c32c83a909c5 0x2f9e12c85d497cb 0x17525f4c6c50d09))) (q (q (w 0x26b41084beb8f1a 0x2fbe12c828097db 0x116256dc24915b5 0xa025f8c37506d6) (w 0x144a5f9c7010dca 0x16543e54bf58362 0x11540128bd097ef 0x11745674bd188b6)) (q (w 0x8c012853c959f 0x11541a68bc897f3 0x107425a4bc988b6 0x2d4a3aec75d0816) (w 0x1a5410882cf034e 0x10742054b53935a 0x2ae61df8ab897f7 0x2ff612882ed059d)))) (q (q (q (w 0x16d25ffc533038d 0x12a43334c018aae 0xc0432c45638ac6 0x178c06182690b16) (w 0x15e2601c5ff0bca 0x1f1a602c573073e 0x1f4a603c0750106 0x1ce603883300e6)) (q (w 0x204227fc4ff0001 0x2282603c7f1031a 0xeea604c8330312 0xf342d64c0b868a) (w 0x303e1ba855a981b 0x292608c0e10875 0x61c3e84c1380d2 0x15da60bc82f182b))) (q (q (w 0xe142c68c1983d2 0x306e06182690676 0xef403680f70059 0xd1421c873912e6) (w 0x20c41a40f788ba 0xa0437589730772 0x218446a81b10792 0x3de14d80f710f2)) (q (w 0x218606a8a8915e9 0x21e6469887f0ffa 0x6c4140899b15e9 0x217c43b88c10fea) (w 0x16740e2887901ee 0x12a41c48667001a 0xa6c1ee824f06fa 0x21843fa40f78186)))))) (q (q (q (q (q (w 0x242fc8771182 0x132c364486194a2 0x19dc1e4833110d6 0x21d443e8881110e) (w 0x25cc3a98861108e 0x1cf439c89a10dde 0x211e22e83450872 0x211c3fb81831069)) (q (w 0x73c2ce887910be 0xda423f837701ee 0x121c1ff8c1b06b2 0xf741278c030b82) (w 0x9a4279829b172e 0x178c0618c0f0c52 0x60c41b40f78bca 0x60c42148478ff2))) (q (q (w 0x130443cc80510bf 0x19dc1e4850f108e 0x19b4318898a90fb 0x230643e88fb11be) (w 0x233c31886771315 0x25c446088c31192 0x117443086ed12f2 0xfc40cb88728ddb)) (q (w 0x1d4c4bf849b0236 0x221c260863110fa 0x21dc43d88810fda 0x65c45448c184d2) (w 0x25fc24d811b07e2 0x1304318887d0ea6 0x237447788f50ffa 0x167446086ed118e)))) (q (q (q (w 0x2b4c23d84410cce 0xa6c13484f301ee 0x93c6018c0f0c52 0x17942f180c307ba) (w 0x205207bcb9708ba 0x1bb64468833023a 0x110456984a90a9d 0x2e5c2f18b1d0b36)) (q (w 0x65c3fe40f781ee 0x12a40e7826890fb 0x1b642ca844115a6 0x178c0618b9701ee) (w 0x161c2b940f78bca 0x25d416f48c18b2a 0x15cc102857911a7 0x7a4602833b07f6))) (q (q (w 0x178c2f280c304d2 0x2940c48c1692eb 0x178c2b18ad292ff 0x210c3a288368ac7) (w 0xffc4694a8992fe 0x8144ba83370ac6 0x7a460285790ae6 0x17942f180c304d2)) (q (w 0x3d415d897e8ac7 0x2e5e065816a92eb 0x25d40038955028a 0x18c4382497589c2) (w 0x20ac42188370cd6 0xa6c2798975107a 0x81416f824f019e 0xbe4544497584d2))))) (q (q (q (q (w 0x25d42bb820906fa 0xcdc19a83dd1806 0xffc1b8837906d6 0x23042cd8a7317e2) (w 0x30c315826903d2 0x3dc31385e50bc6 0x15da4bac5630cca 0x7a410081fd11a6)) (q (w 0x15dc028838a91a7 0xffc4698975040e 0x158c2cd8a73066a 0x30c13481e91182) (w 0x234e07b85e50bc6 0x80c2bb84af05bd 0x28ca4bac1e9040e 0x1b6c1e4866b046e))) (q (q (w 0x20f4421883b1066 0x8404f897f106a 0x306e1e483b89513 0x7f45948a890221) (w 0xb7c00682bd05fe 0xdf4257838907e2 0x30c13481e90a7e 0xf2411888a09513)) (q (w 0x201a60ec5a70b52 0x30864178c1f8326 0x19dc5714c2392fe 0x4fc1908c2295c7) (w 0x15dc102820105be 0x234c56989751512 0x29cc19b837906e2 0x23042b1859d0b36)))) (q (q (q (w 0x18ac313826903d2 0x178c0618c0301ee 0x81416f40f78bca 0x1c9a4bac57311a7) (w 0xd1436d868f8d1e 0xbac52686629513 0x20c4174a4d8c66 0x1fac4834c239142)) (q (w 0x15e42b9837d0af6 0x22b23f5c3c90cee 0x722612c7df0482 0x309e111821d0b3e) (w 0x88c10f805316b1 0x30a616f8bb916b3 0x10a43044c2b83c2 0x30be32e8c2d8cb2))) (q (q (w 0x2d62618c2010ae5 0x1832619c599047e 0x87a61ac5e5140a 0x30c25c4c378b32) (w 0x30ee31e83549873 0x228a61ec5170a79 0x152261fc8a9068a 0x1526180858b185a)) (q (w 0x1822616c41d0811 0xd40884a5394a6 0x31060f28226806b 0x15ca5e2c5991789) (w 0x16740f28c438b16 0x181e5298606988b 0x294e1e583d31191 0x311e26084c31049)))))))) (q (q (q (q (q (q (q (w 0x2f4a624c5830b6d 0x2a9c1dc4c4b8806 0x313e0dd8298989b 0x14ea628c59d1749) (w 0x29644654c538b36 0x31562ff865894b3 0x2ada62bc34510ed 0x314262cc38106fe)) (q (w 0x16744a24c5183de 0x2cee2f58b3a928b 0x8924dec4671379 0x3262dcbf9037e) (w 0x317e0448c5d810e 0xc5a630c1e10446 0x9c1124bf397e6 0x2e344034c638042))) (q (q (w 0x319626084c31086 0x2e6c1d189bb09c5 0x7a44164c678852 0x161c2ba4c698c66) (w 0x16746154c6b8b3a 0x31be102820118db 0x18aa638c1e51181 0x18b2607c629181e)) (q (w 0x182c21283370ab6 0xe541af4c0f981e 0x191c2d381d304e6 0xd7e33585a90c92) (w 0xe561c4813d0969 0x87a1edc33907b5 0x31ce33281fb0402 0x146263ac5410b51)))) (q (q (q (w 0xdc0884c778bba 0x10e44d783b698f3 0x2e3e1818b8e935f 0x1972527c597149d) (w 0x16da633c65918ce 0x16ea63dc5510b2e 0x6644174c7d8b2a 0x31fe1eb87c70492)) (q (w 0x164463f85951751 0xc2c1838c2098ff 0x30862c88c7f18ce 0x15725aac63916a9) (w 0x15762dd85bf0b2e 0xcea63fc1970fcd 0x4fc2594c8187ae 0x2eac00483569907))) (q (q (w 0x21645d14c85881a 0x6660cc87c69747 0x2472643c4c1106d 0x5a2644c37506d2) (w 0x2f22645c80705ca 0xce45974bc98a02 0x2f242e4838b0cba 0x794405836b06aa)) (q (w 0x99405f80bb03ee 0x145c2cd80090186 0x1972646c05d0ad2 0x1df4597855f1726) (w 0x17241c583390736 0xd441a98acb0ad2 0x145c02e8c8d001a 0x5a45df477d8b36))))) (q (q (q (q (w 0x1bdc08d82cf177f 0x7e40fb87b91626 0x9a442189ed0cd2 0xfec2f1842d0c06) (w 0x1df41c2833b12b2 0x341a983510292 0x210428b882d191a 0x1df6127805d03b2)) (q (w 0x1df24f6cc7f105d 0x24204477d83d2 0x100c0064c8d86aa 0xe146464c8f86a6) (w 0x10140064c8d8676 0x323419a83510e46 0x1df42f48a05191e 0x145c2cd856900ba))) (q (q (w 0x10141c4800c8efb 0x25dc10a407180e2 0xd440388a8c92ef 0x30142b98337069a) (w 0x2a3628b859b0efa 0x2fc05d8bc906a9 0x23042af4c918012 0x324400683531596)) (q (w 0xcec502838907f6 0x166c3be8c05151a 0x13146454c918a2e 0x249c3d786470c92) (w 0x17ac21686690c62 0xfdc5de85e31086 0x1c028805b06aa 0x324441b838b09ee)))) (q (q (q (w 0x15ec546833b12b2 0x166c3be8573180a 0x1df642088330a2e 0x1492546c1fb0f41) (w 0x1df628b859b0efa 0x8440398229013d 0x18cc3d94c8b842e 0xd4403885249923)) (q (w 0x180428b859b066a 0x2a3460245258efa 0x323c292833b191a 0x1df430085170b36) (w 0x324e132800c8a4b 0x325629c880b0056 0x241c40386f50e59 0x3405f80b502d2))) (q (q (w 0x18c41278833067a 0xa414b82688deb 0x14cc31186f50012 0x7a40f2882d192a) (w 0x20dc394883d03ee 0xe6c1ce839f0742 0x3014546837d070a 0x1df4300859b0676)) (q (w 0x2efa014c5170bd2 0x1ebc32386490976 0x249c2bd8207040a 0x79441e85730cd6) (w 0x145c2cd8c9518e2 0x2fc05a882d0c66 0xd440a4800d12ae 0x17a40148555069a)))))) (q (q (q (q (q (w 0x1df428b85eb0a4a 0x12a458540299086 0x166c58e87cb191a 0x341a885170bc6) (w 0x178c2f28c8f0186 0x275a014c5170052 0x5262ff858b12ca 0x189c225855506a9)) (q (w 0x1c2f18ba3163a 0x15e41c48c050016 0x52401481eb0b36 0x1faa1a8c5170efa) (w 0x6f43e388290466 0xd9c1b6863d013e 0x20f41a886010676 0x301446080510402))) (q (q (w 0xcf40f585790ae6 0x5240148a2d1066 0xd4628b859b0efa 0xcec2aa8c6f1015) (w 0x9a43df8573180a 0x1c28b859b0c02 0x1df40a480290016 0x166c1a8856306a2)) (q (w 0xd3403843518a2e 0x166c2bc8c050676 0x1df40a48029000e 0x145c1a88a050bd2) (w 0x1df40a4802903d6 0x188c14a8bdc8053 0x177c204860d0012 0x2d8448e81e5083e)))) (q (q (q (w 0x145c2cd80290a7a 0x1d8c006407183d6 0x1d2a1a8c0c30293 0x7424c8c8b135a) (w 0x100c0068c6517f2 0x20cc41b807109ee 0xcec536839b070a 0x1794502860d0aaa)) (q (w 0x7640d383dd06a2 0x7ec3ad837d03d6 0x7a40f2882903f2 0x166c29e8c690c76) (w 0x1c6014891d0a2e 0x524004826517b9 0x274c2af41498a7a 0x1c442185ff03f6))) (q (q (w 0x5242f484050bca 0x166c0f481eb03ca 0xd46014891d0a2e 0x20ca1cfcc210b75) (w 0x844366877f181a 0x2fe404f87c70466 0x19c41b88379001a 0xe7c41e855f06a2)) (q (w 0x1c442185ff1082 0x20a40a485e50bd2 0x7d40fc81e503d2 0x14fc0ec81eb03f6) (w 0x145c2cd853d034e 0x310c038c029123a 0x9a21a8c59b0a2e 0x282a204c1bd18de))))) (q (q (q (q (w 0x27c3e380730466 0x247429f8149145a 0x15ec014853d034e 0x166c28b80710ae6) (w 0xa9c5f441499052 0xa0402181df053e 0x26b43778211042a 0x1f1c11985a90f12)) (q (w 0x20ac5ee8bf9013e 0x20a40a482c304c6 0x18342f2824f0812 0x157c19b837106f2) (w 0x14fc41c88271082 0xa448e853d034e 0x210c41e866b0af6 0x15cc1a882070402))) (q (q (w 0x5262cd851700e2 0xf742bc837d0e89 0x18042f183fb106e 0xa448e85550676) (w 0x145c2cd8071180a 0x23041a888430292 0x23020a4c51700e2 0x2d721a8c51700e2)) (q (w 0x10262cd83370c02 0x102459785550675 0x247406185e30b16 0x1c460285730052) (w 0xd440a485170b36 0xcec2aa8acc8293 0x30140a485e5140a 0xa448e80710ae6)))) (q (q (q (w 0x52a014c59b0a2e 0x18cc421407180b6 0x18b44204149905a 0x24021a8c45d08ca) (w 0x157a204c66d0ce6 0x119c401452586e2 0x11bc3fb456388ca 0x177c061826c88df)) (q (w 0x158c23788d88b53 0x158e3bf85a688df 0x1aaa37ac0c108a9 0x14a23adc45106d6) (w 0x16743334763926a 0x8ec183831c8efb 0x1fae02a821e8f13 0xa5c14980bb04d9))) (q (q (w 0x23660f889608fef 0xee2112c7eb0449 0x1cc1e582130d4a 0x13cc41487c71066) (w 0x1fae014883e8d4b 0xe24b0c2bb15f1 0x6240cc49d386da 0x24ac1888b488333)) (q (w 0x281631884c10f72 0x1dfc25d8a4b0b55 0x282e1e48927125a 0x20aa525c5890cb9) (w 0x11145914a8d830e 0x26462808990959b 0x27423b6c5950ed9 0x165c39449d18b3a))))))) (q (q (q (q (q (q (w 0x2c2e0cc8c168e53 0x2ff227cc4f91631 0x19a44e24b198c66 0x13f627e8c10938b) (w 0x3122591c1e518d5 0x3cc6274b498b2a 0x2e8e23a8bae96c3 0x2362435c4ef10d5)) (q (w 0xcac5ca48d98b3a 0x17e629085f8972b 0x2a5204ac4f70129 0x19a454f4a958ce2) (w 0x24b633b892c953f 0x28ea5c4c6711711 0x147c5b64a3b88e6 0x1f0628e87c096db))) (q (q (w 0x3072575c51f15d5 0x14743d64baf8cee 0x26be27d89ae8f5b 0x23a505c4f11415) (w 0x2e8a046c08d000e 0x19b4435408f89ba 0x1c1e335870690d7 0x306a57ac4ef15e9)) (q (w 0x2c5ec4ba389e2 0x2a7e3178a9e977f 0x1722496c4f11259 0x166c5ae45c98b36) (w 0x29363378a4c96bb 0x282a266c6710999 0x1d41dd4a0b8cee 0x13be27783450796)))) (q (q (q (w 0x2e025ecc17d1049 0x167c4f54b818042 0x247428b89d493d7 0x2ff61a2852a93ab) (w 0xe2a606c7670a29 0x240e34c118736 0xd1447a426d84da 0xd5c22c4c17919e)) (q (w 0x307601082969837 0x32610c3451065 0x2d620f1c26503c6 0x1dac1dd4c4980b2) (w 0x14e431e855e8ed7 0x31960f2821e989f 0xac635986f10561 0x1ace47a85411201))) (q (q (w 0x32378c1f513ad 0x150447e4c698376 0x30ec29e48fd91e2 0xe7e2c8839e9877) (w 0x2232635c3790075 0x161c5e24c8b868a 0x2e40e38290978b 0x3bc14a42918012)) (q (w 0x323e1318c34991b 0x182a64ac3e70ba1 0x17b447b4c97883e 0x287441f4c9991f6) (w 0xb7c02d81449937 0x10a45374c9d9772 0x327e2a0861a94df 0x30e60a08c3905b9))))) (q (q (q (q (w 0x12d2650c3ff15d1 0xf745a24ca3827e 0x329617f8736968b 0x28862ba8a210aed) (w 0xa52653c26305b5 0x1e161318785004e 0x115422d836914cd 0x7a4653854886d3)) (q (w 0x8c60e4ca985f2 0xdc41b7862c983b 0x182e131860a9957 0x2712656c0f10529) (w 0x2bbe334862f15de 0x2cee24d8b3b0c95 0x253c49387490f5e 0x13cc5774caf8c62))) (q (q (w 0x2d660a08b589963 0x2d323a7c3450e9d 0x18b25a6c631124e 0x1862659c62910d2) (w 0x19a45b687c108d2 0x32de12c8282996b 0xef265cc24916f1 0x18aa65dcba70e56)) (q (w 0x7845dc4cbd857a 0x231c0d88876997f 0x245648a82149983 0x202a08ec11d1031) (w 0x92418e480b8aa2 0x33162ca8a2e9987 0x18a2661c3071985 0x4ac08e4cc78bfe)))) (q (q (q (w 0x332617e82da823b 0x2d22665c2fd0cb1 0x92466186590c46 0x29c2661c583060e) (w 0x33c22a4a718362 0x6440c687c2999b 0x48409588068323 0x6c406887fc999f)) (q (w 0x33464bc872681a3 0x6c45f6cbed0cc5 0x22140d888f299a7 0x335e05785d899ab) (w 0xffc54c83690965 0xdd44c84cd98a02 0xdbc4c84cdb86d6 0x19ac6484cdd86ce))) (q (q (w 0xd1404183bc9923 0x3386070828499bf 0x29f22e1c5c30a51 0x186c36e85290bd6) (w 0x29f648c897914c6 0x2a8a621c1e91885 0xdf43a34ce38602 0x33961a28cdf0a5a)) (q (w 0x87a673c1d90421 0x95c1434ce983fa 0x692676c0a719d7 0x33be29081cd04ea) (w 0x2f9a678c6ef19c1 0x25c01c4be787ce 0x8dc455409786e6 0x19bc38c423794b6)))))) (q (q (q (q (q (w 0x296e12083208e33 0x31ca679c2630bcd 0x24dc30d4c73837a 0x228c0c48834926f) (w 0x33de263871499eb 0x2e3a178c2f10d19 0x13cc4934cf983de 0xf3e1e7850499f7)) (q (w 0x2c02282c04303bd 0x15e267ec4cb098e 0x141410a4cff8712 0x132c67b45058422) (w 0x704075829699ef 0x340e2e087f69a03 0x143a682c0170371 0xa7c3464bb7976e))) (q (q (w 0x76458c4d07854e 0x342e0d885289a13 0x18f429e8bf906a9 0x34360c3883486ab) (w 0x343e5718a351745 0x19f2688cd071601 0x15443144d13824e 0x15fe35a857e9a2b)) (q (w 0x1ad64df87431675 0x2c0259dc5990ccd 0x37433e4d17970a 0x19745d48b9a9a33) (w 0x7fc0b04d1b8b22 0x347e5d489ba9a3b 0x2d52690c0230391 0x10542fe4d238986)))) (q (q (q (w 0x34963b385128bfb 0x24aa110c59d0441 0x196a237c4f308de 0x19c464f4d278bfe) (w 0x235e31b88d69a53 0x275c07b857b0cfd 0x95c67687688cff 0x84212bc6630dde)) (q (w 0x198c4d6871904f6 0x33b6526866f0c66 0x16ec50083a90675 0x19fe28b867e9403) (w 0x35c06e82a71431 0x34ae28b8c349433 0x34b615381a90501 0x5ce10b8173050d))) (q (q (w 0x1a14689c1231a25 0x2c640b981af0352 0x1a5437789ad1626 0x34620b9c6330cc6) (w 0x6a453a4b1981ae 0x5d268cc1db035e 0x11b42874d2f9632 0x34ce11482129a63)) (q (w 0x2af269ac22d15d5 0x2af623f89210b12 0x176269bc5171805 0x1e6c28985d30bfa) (w 0x17f6342868d0d76 0x17c42e9479b8352 0x34e63b281a50a26 0x11ac38487970bf5))))) (q (q (q (q (w 0x14a430d861f0a2a 0x8a410a45fb8ce6 0x1f403b86888e13 0x34ee06182688f2f) (w 0x24d43cf8b430bf5 0x17ee14086eb0dca 0x28025a1c58318f9 0x2c643424a018846)) (q (w 0x28c62888a309a7b 0x18cc260812b0d69 0x2666319812b1332 0x11c635b873f08e1) (w 0x1cfe0fa82010ae9 0x16ec2de859310ad 0x215e1ea8c808b27 0x19c0504c818b26))) (q (q (w 0x8946318bcc9a7f 0x8960de8bdb0526 0x2e6a631c0e70019 0x27246638d2706ea) (w 0xf5e1eb8a4e998f 0x2e82527c93b0ae9 0x11fc31643d787ae 0x149a5d0c2b90aaa)) (q (w 0x2eb467a4d418682 0x351631788e09a87 0x452371c6e304bd 0x7b43894115803a) (w 0x1b40d389448e27 0x1a0c35181349a8f 0x35260f9800c826b 0x1ad24a8c951042d)))) (q (q (q (w 0xcac21f46b58c62 0x2b43714d4b864e 0x18c432546e38342 0x145c6024d4d8982) (w 0x35462c685749a9f 0x286a6a2c6311a89 0x8142b94d53868a 0x355e0f489749aab)) (q (w 0x356610281fd18f5 0x35426adc3851241 0x357e1c28d5d83d2 0xe26b0c6cb03bd) (w 0xf243ee4d6386f2 0x342a529ca530fa6 0x18d447f4d0b8a2a 0x1d1a6a2cd4511ca))) (q (q (w 0x85c296837d03b2 0x1d1e0d8834519be 0x18a421183750905 0x13045a644838c56) (w 0x359611e8222969b 0xabc3f64d6783c2 0xaa43f842af8546 0x7a446042a38546)) (q (w 0x1e0e3c185ac8553 0x198a4d5c1b11355 0xc0411a4d698c6a 0xd4629f83509ad7) (w 0x197437f8569096d 0xc0c09f865b05ba 0x1ec22b4cb8f09b6 0x8c461146ff8462))))))))) (q (q (q (q (q (q (q (q (w 0x2ca62168b288f63 0x285a5c7cc871085 0x1dd41dc4c878782 0x199468f865c8eeb) (w 0x71a6b6c5831a3f 0x11ec51d80c9022a 0x45615c80ef052e 0x14aa695c2631a55)) (q (w 0x25dc6054d6f922a 0x93c3b449778362 0x35ce18587109ae3 0x27226bac63311c9) (w 0x2ea45e34abd957a 0x19942c185751686 0xb1616282129aef 0x2d7a6bcc5510c59))) (q (q (w 0x287a1cbc647072e 0x35ee69b864783d2 0x34fa5abcb570c59 0x27544344d3f8496) (w 0x199468a862d08fe 0x19c0b349d58aa2 0x1c00481449afb 0x355e3328d569aff)) (q (w 0xbfc16f81f902c1 0x2ea45e385ba9b03 0x1c004814a9b07 0x23ec31988969b0b) (w 0x19941258b789b0f 0x362631b88ca96f3 0x18b26c5c30b1af9 0x3636490833b0aae)))) (q (q (q (w 0x1c61d780b300e1 0x58a6c7c0c90675 0x45a6c8c4d50192 0x2e841bc8ae1051e) (w 0x18b431586050676 0x292a6c9c2b91242 0x1fda6cac30b09be 0xc2c6ca8d93198e)) (q (w 0x4e40064cc78572 0x2b9430087f69b2f 0x320423e862d0c56 0x35d223ec2b90cca) (w 0x1c1ab4d758c72 0xd2a6ccc38b08ae 0x1b2c38b81df1446 0x4940948b8b0d16))) (q (q (w 0x1b4c10b4a23864e 0x67c0ce82168da7 0x745ff84569b37 0x18ac14b81170b52) (w 0x16a615c8969191a 0x2ffe2c5830b18a9 0x16a6077847b0b51 0x324f0c66513c1)) (q (w 0x1d024e5c9cb0f6e 0x4dc00647418cca 0xb7a6cfc13b1b3b 0xc4e172831316ca) (w 0x8d2374c6e9050d 0x18404e4235827e 0x33963328ce49b43 0x295a6d1c5870411))))) (q (q (q (q (w 0x15445bc4da589b6 0x19c0f48da29b4f 0x36a6305862a9b47 0x454315860b1919) (w 0x2b9208ac47b0572 0x182e08b8297003a 0x7a42c5838b0ae9 0x2b9628086651b2a)) (q (w 0x1da2038c07102cd 0x2fc5794dab84b2 0x36b648d8b3495e7 0x4c634186a30261) (w 0xd52341c6311085 0xf242d643558cca 0x2e963328ba48d47 0x150441e824b1691))) (q (q (w 0x93c5f985fb0a7e 0x1704152863b0cf6 0x31522fdc0291076 0x8d42814bf38b16) (w 0x20b40c48193100e 0x1d3432d42358312 0x297a3a6c4bb0a0e 0x6c45f6852903b2)) (q (w 0x297e3d989350cca 0x20ec2a886a31079 0x17ac57d857b14be 0x2e3c4b4862b0a7e) (w 0x210c31889270efe 0x11ec4198501106e 0xa040d8883a8d47 0xb6c50f824f0052)))) (q (q (q (w 0x20ac351829b03d2 0x210c31886630dde 0x2fb2351c501106e 0x198c37786dd142a) (w 0x142c5488b5a94bf 0x17b454f85d108da 0x1d9c38b883f0a26 0x6a441d82f10052)) (q (w 0xc5c52f81af0362 0x1e3c3518841054a 0x198c4c5872b0e06 0x209c218867b129e) (w 0x18c441588331072 0x1a8e28088371086 0x18d45adc1d919a5 0x35ec41f8a1f1076))) (q (q (w 0x20ac280883717e6 0x34c61e28d3099a7 0x2a4624e8a910935 0x1ec38280a70261) (w 0x46c16e8313049e 0xa441f8d311522 0x6bc0d883171076 0x1c0c4d681930e9a)) (q (w 0x198c52f874912e2 0x209c416867b129e 0x4c615288391062 0x1b941088a150db9) (w 0x1b1c34e43138d9a 0x2a413880e504be 0x3c4bc86dd050a 0x4dc108800d0da2)))))) (q (q (q (q (q (w 0x1cdc16d82dd03b2 0x64c0cc88070bf6 0x6c41898701062e 0x18d441f80291076) (w 0x334c42082a50262 0x19ec07d882b0d46 0x140441b882d0862 0x2ca464641319066)) (q (w 0xae408a862b0226 0x364a08ac0ef08f6 0x323414b8b291b2a 0x11ec15c862b0226) (w 0x14443dd425f81de 0x199414c824f0ba6 0xb7c08d8a908627 0x2fb410a81d90102))) (q (q (w 0x11b42bd8313034e 0x2bec3a489ad0f1e 0x2e9c6b4898b140a 0x210c08a8a1d1082) (w 0x20e4413867b171e 0x20fc31a80ef1066 0xc4e28088371546 0x249c41e877f0dfd)) (q (w 0x97c617857b0b06 0x2a8c41f86350626 0x20b441988370262 0x20a433d82350a02) (w 0x2ae428741318312 0x25c43cf874d0c3e 0x97e332894f124e 0xc4e33285850b01)))) (q (q (q (w 0x151c2de8cfd162d 0x187c346883b0a7e 0x25c43cf85f70052 0x253c493892b107e) (w 0x8a433d8665153e 0x20e441888270456 0x11944218231107a 0x26843a7422b9082)) (q (w 0x15ec564454793b2 0x1ebc11486650b6e 0x2ff22c0c67b124e 0x119430f45bd8362) (w 0x14b22fdc67b054a 0x13042c0469d868a 0x23ec31888de8b03 0x160c1b88c668d47))) (q (q (w 0x8aa363cb491686 0x10b408946e5862a 0xae44908d8d0c56 0x28162c387228f77) (w 0x20ec0d885290a22 0x24d429f86650aa2 0x285641b86310f66 0xa435d8d0b1075)) (q (w 0x28742fb883f170e 0x285442082a50c36 0x1ecc29f879f126a 0x18c41898581124e) (w 0x209c114867b1086 0x1f1c118883d1072 0x20ac2808837045e 0x8c441e82290d8e))))) (q (q (q (q (w 0x186c5518c9a94bf 0x249c18a853f0f3e 0x45431888410b02 0x20dc52f839f1086) (w 0x8d4280882d107a 0x199409882290462 0x4c60c488290cf6 0x6240c982ff100d)) (q (w 0x4c60988189105a 0x8d643b82a51199 0x24b43bf845d16ad 0x10f21cfc3c9124e) (w 0x38c00a852b06a2 0xa8414e86850cfa 0x26ac5f6871903b6 0x1cec41c8831104e))) (q (q (w 0x95c3d98935129e 0x18cc33d82eb0362 0x2bc1f38132802b 0x144c12c8dab0bb2) (w 0x19fc35d86a1107e 0xa8414e883b0d0a 0x1c6400a81d903b6 0x20ac41c882719da)) (q (w 0x1e3c49387af05d6 0x56319867b1316 0x3240b587bd0a05 0x20f40338c81066e) (w 0x1c6411482310332 0x52099c6330cca 0x33d4099829b062a 0x1c62099c14d1086)))) (q (q (q (w 0x8ae42082a50456 0x18cc4158cf50266 0x140a099cc1f1086 0x20a40998c1f1b4a) (w 0x2052099c1310312 0xf9c2ec42578326 0x22ec4c4435184b2 0x18b233fc85311d2)) (q (w 0x15ec29f85751ab6 0x19941e486ff0b5a 0x15d2350c2b90cf6 0x17ac2bd862b1ab6) (w 0x2626332864b0c9a 0x1614324892116f5 0x12b46be4a5f8af6 0x262425d8a5f0aea))) (q (q (w 0x6640ec86a1107a 0x307c15c866516a6 0x1ebc3bf866305d6 0x4c44218633124e) (w 0x262633d81891052 0xc4c3dd80eb08f9 0x8c4117883d0f8e 0x140c4c4847d8452)) (q (w 0x4c416181331066 0x32d23ddc1891052 0x24b437f886b0c82 0x2626232867b0792) (w 0x143c32683c10afd 0x142419f87768aff 0x26242bf84cb19ee 0x1c6c4198503090e))))))) (q (q (q (q (q (q (w 0xaac1568685034a 0x20e441888270e32 0x253c4b8872b08ca 0x249c3d7879f0efe) (w 0x19ec421863305d6 0x210c42086330dca 0x62441487bb0dcb 0x307a38dc13119ea)) (q (w 0x20f23ddc2c3198e 0x140c50584db0e22 0x1eec42084651066 0x97a388c193100e) (w 0x8a4118883d062a 0x2104232867b0e22 0x104c21c425f8f76 0x16b43bf89a10a8e))) (q (q (w 0x11941e485410662 0x136c60f4331868a 0xcc441e85830cba 0x20cc41888270cf6) (w 0x20fc014883b106e 0x8c46b6883c8663 0x18dc41b83310452 0x1eec420825f0c72)) (q (w 0x4c467a81891052 0x52099c71b0266 0x198c38183170536 0x20ca00ac6330cf6) (w 0x16dc41d853f0b7a 0x54118883d1ab2 0x53433281fd040a 0xb9418687b3126a)))) (q (q (q (w 0x18cc33d82c319ea 0x20ac115882b1086 0x56421863319ea 0xe140338d911b19) (w 0x20f452f8575095a 0x2d4c0cc81d90d42 0x1ebc3bf86630cca 0x210c3198829124e)) (q (w 0xae433d81310312 0x1b94419850308fa 0x33d40c48829002a 0x4c4161830d05ca) (w 0x80c0b140158266 0x64c18588068457 0x54099818904bf 0x4ce33286de802b))) (q (q (w 0xcc62f18d3b0bc9 0x2ea42148b9b09c5 0x160c33286590cba 0x8bc41e87c713c2) (w 0x1a9223ec2290462 0x19942c18d1b0496 0x174c28887228d43 0x196432e85eb09be)) (q (w 0x1a8441e86ff0af6 0x20ac5f9883f04b2 0xb0c33d86650b52 0x140441b86391066) (w 0x20ec01486068d4b 0x16b42bd85410cb2 0x1a8441e83c90dfe 0x64c40386a51082))))) (q (q (q (q (w 0x253c395825f08fa 0x249c3bf8663135a 0x20dc31c898b0f1e 0x97e419867b0a02) (w 0x14042d48a151055 0x20fc01489f688fb 0x16ec1ea847d143a 0x8bc41e87c70b02)) (q (w 0xb0c33282290462 0x249c3d7864d0af6 0x210c1758b4d0c72 0x19ec2808837171e) (w 0xab40ae857e8053 0x27044208d310c2a 0xa438c829b04ea 0x2e3c1758b4d0bd6))) (q (q (w 0x1c0c3d7825f1086 0x253c331892712e2 0x20e441988370c72 0x5428088271062) (w 0x4c40c488290cf6 0xa60978688802b 0x1972098c53f1691 0x36b2117c571073a)) (q (w 0x1e5212fc5510cca 0x319c510847d85ca 0x18143168cab1276 0x4cc117457f8b5e) (w 0xf7c16d422f8cca 0xcd41cd8a6a87bf 0x160c33287230ae2 0x16be67185488b03)))) (q (q (q (w 0x2b12014c12d0051 0x1a862ff86159ab2 0x8be332822f0e45 0x196c352c96f1021) (w 0x130e31d84bb0986 0x18d44588d371159 0x341c30f46df8c62 0x1cfc5548bc68dcb)) (q (w 0xa6c5f781a716f2 0x34dc33282590afe 0x160c3948c7b0aa2 0x1c461808d7a8aff) (w 0x19944508c230e8d 0x19946214719905e 0x253c39587188e37 0x1ecc49a8663135a))) (q (q (w 0x22aa3a3c8a910e6 0x15e4517837d1746 0x11ec4ef47958cca 0x1eec5a489ee8f77) (w 0x144428c85290a7e 0x262645088a90f2a 0x13e41e283491445 0x130456083b9077a)) (q (w 0x143c5db8b249383 0x14b42e0835d0762 0x144428c857b0a52 0xdf41bf85790aea) (w 0x262445884c11382 0x26ac10b822903b2 0x14044508c23114a 0x1ebc49a87471146)))))) (q (q (q (q (q (w 0x1cac3a48971135a 0x253c33189270f66 0x227c42588a70cca 0x21cc45481b1105e) (w 0x270638d88888e8f 0x278660188ad0c6e 0x26b44b989350e31 0x33c238cc73d0e72)) (q (w 0x354c4e487710536 0x22bc4f085110a32 0x1c6421e845d08ca 0x22a40d888a1187e) (w 0x21cc41780e10862 0x15bc2b283de93c3 0x27864f0874687bf 0x1cac4b8848d1745))) (q (q (w 0x1b9460649ef8792 0x27bc3d3876f0a52 0x1b962a086350362 0xe0424b8d2f0d71) (w 0x1a4c3958ba306fe 0x85c51585a6892f 0x11b424b86d50f0e 0xf242a086e508d6)) (q (w 0x300c45785811156 0x227c42588a70cca 0x228443988a90362 0x16064528635115a) (w 0x123a3c3c30117e5 0x5f408d88110606 0x12341dc448f82ea 0x14a2246c9710e56)))) (q (q (q (w 0x2d0c29f8229122a 0x8a409849158bde 0x1b543b782150a52 0x22ac48a83bf091a) (w 0x6c442588a70dca 0x35c06e8c4c8263 0x160c48a848f077e 0x1a4c39584971156)) (q (w 0x6c444f884b114e 0x18d445686391112 0x2d24455448d8a22 0x14a4114853f0a82) (w 0x123436a876f042a 0x22bc098846b08da 0x22b42c085110f0e 0x229431c86351112))) (q (q (w 0x228c28088a11846 0x22a40d8882f13c2 0x3392098c74710e6 0x1bac0ec8973126a) (w 0x3840d882870dd2 0xf043958c0a891b 0x1cc46a983330ede 0x2c42f483f30a22)) (q (w 0x117c1ee848d049e 0x30fc21e843f08c6 0x2284611871901c2 0x229445685011146) (w 0x4c445886310c5e 0x20bc44f88a70e8e 0x5443988a910b6 0x16ec12587d08263))))) (q (q (q (q (w 0xcce33283bf0796 0x1b9a246c9c30565 0x29b4095896b049e 0x155c14d82e51412) (w 0x27245f983ad1112 0x8bc28c87870f76 0x1994243850308f6 0x21cc45481b1105e)) (q (w 0x10f2247c58310b6 0x30fc07087190a1a 0x123c45285011146 0x21cc454882f1142) (w 0x22ac4f18a870cc2 0x5442d81310cee 0x69c38480a28263 0x2f7429e8bf9003a))) (q (q (w 0xefc1e587d10cca 0x216c1de83b9067a 0xdf425d84b6803b 0x2eba247c3b90a1e) (w 0x26b43bf801d146a 0x253c33189270e56 0x125e450885b0cca 0x2cd429f88ab0dbe)) (q (w 0x121c281847b15fe 0x216c61181310cca 0x246c57f450d802a 0x1c6c45845818cca) (w 0x1b7e31b862f1112 0x18cc19d8d5f1111 0x34dc07b88b10c02 0x155424b86df115a)))) (q (q (q (w 0x97c45585810a7e 0x199428688a50a02 0x5442d8c230262 0x1c442bf8888892f) (w 0x2f04444450d90e6 0x15d44b281e90bd6 0x14344558ba306fa 0x21cc45086650b16)) (q (w 0x96432388888a1b 0x29a45a685d305ca 0x21cc456898b0f1e 0x4ac511464788f6) (w 0x76410b81af1522 0xdf41ad857b0aea 0x2e8c4968baf0776 0x14fc2a888ab0792))) (q (q (w 0x143445884c10c8e 0x199424385030862 0x2284417884b114e 0x1cac288885b1846) (w 0x1bbc4d6894f0e92 0x249c3bf86630d2a 0x145c456898b0f1e 0x544398131092e)) (q (w 0x308c28681308c8f 0xe7a286c01510b6 0x5cc14d8cfd041a 0x96465b8b85050e) (w 0x335a1cfc6630dde 0xcfc1cf8135015a 0x2e8c1dd8049068e 0x22c46d388ab0792)))))))) (q (q (q (q (q (q (q (w 0x5d40be8b0b0a1a 0x229428088a301c2 0x1bbc34a878f0c8e 0x198c4c586930e56) (w 0x227c42588a7129e 0x216c61188a1105e 0x125c28b88ad0a22 0x4d600a88730262)) (q (w 0x22c21cfc17d1021 0x18dc31788890e22 0x125c28b88ad026a 0x1f2a09ac0150262) (w 0x2284332801d06fa 0x198c4d6894f0e56 0x17ac1728658892f 0x96409585d31b56))) (q (q (w 0x14342a488888a1b 0x22b44c5878f105e 0x345c4b7450d8b06 0x204424783d70782) (w 0xd1c19f83dd07c2 0x10ec0be8b0b0236 0x38423281750d86 0x143445285011146)) (q (w 0x227c42588a70b06 0x1cac34988af105e 0x22b44a789710e76 0x17c469e43d78c76) (w 0x4ac69685d302ea 0x25bc5be450d84b2 0x46c24988110bb2 0x308c417817502fa)))) (q (q (q (w 0x1e3c4a7869310b6 0x130a2f8c8891316 0x11b4698835d1562 0x37434587170696) (w 0x10c428685f101ae 0x229c24383810a06 0x2284417889f1096 0x25c4349885b1846)) (q (w 0x1e7c33186ef129e 0x18ec4c5878f124e 0x46c1ee848e8697 0x38423281750876) (w 0xd2c45285011146 0x22ac1e48ba30776 0x2284291882f07ae 0x1a4c457885b1846))) (q (q (w 0x253c4b8873b0e56 0x374548434b915a 0xb9416e811b02ea 0x1a4c2608b4d1a62) (w 0x17b44a789710e92 0xf24284839686bb 0x1b0c08d833f091e 0x38423283e102ea)) (q (w 0xd7445285011146 0x93c12c83dd1112 0x22c42f685d30ba2 0x144428b88ad0696) (w 0x25c43d7878f092e 0x249c4c586930e56 0x227c42588a7129e 0x308c450882f10e6))))) (q (q (q (q (w 0xe7a1a5c8af10b6 0xf5e444835d8ad2 0x125e31a8637114a 0x2702261c7bf1809) (w 0x347a286c5170c72 0x145c2c181330de2 0x1ba40d38c4e8ad3 0x19940ba82cd0596)) (q (w 0x228c070885b1846 0x13422f8c82f0a02 0xcfc0be84130722 0x10ec21e801d0a1e) (w 0x26744c989730ea6 0x17c435386a91222 0x229c2b488ab0792 0x38428b863b113e))) (q (q (w 0x229428088a308ca 0x308c24b88ad0a1a 0x21cc41788a110b6 0x22941eb88af0696) (w 0x20bc24b88ad0a1a 0x46c6ab43d78696 0x145c42d8c2302ea 0x21cc41788a301c2)) (q (w 0x15e416c848e892f 0xf741be83b10bd2 0x1d4c21d843d003a 0x24444ce899312e6) (w 0x145c33286a70d52 0x125a00ec5011146 0x384232801d0a02 0x229444485011146)))) (q (q (q (w 0x18bc3188633115a 0x22bc1a583d71162 0x216c4508c23026a 0x4c400a882f10e6) (w 0x97c23d8b34803b 0x97e332880a826b 0x1e4c37786950afd 0x97c28882590ba6)) (q (w 0x222212fc6150bd6 0x1a84456825f0e22 0x2a1c4f186771156 0x21cc098801d0cc2) (w 0xf8450b401d802a 0x97e611885a8263 0xf242b885871155 0xd2e66f83bb06fa))) (q (q (w 0x1eca1ebc3450cca 0x20bc1eb89730dbe 0x125e00a885b1142 0x228c2d4871b0229) (w 0x22a400e825f092e 0x97e28c8015115a 0x19943d989730695 0xd2e417834510b6)) (q (w 0x18bc44485491161 0x216c611834b0c6e 0x146445688a11152 0x15ec2f68afc8697) (w 0x19943ca85731162 0x125e5d3872b0c6a 0x93c0f48b051111 0x76410b81a70532)))))) (q (q (q (q (q (w 0x18d46b489ad092e 0x3bc4178c23114a 0x22bc1a588a30a02 0x74456851904be) (w 0x97e00a88a110b6 0x14fc14985dd0c51 0x14442968527034e 0xae44b9893507ae)) (q (w 0x2c9c006434b868a 0x18cc444878513fe 0x1ecc55e83d79162 0x20bc21885030696) (w 0x4521a5c8a10572 0x228c23d85a91392 0x216c15c8c230696 0x22221a5c01d002a))) (q (q (w 0x18c431c88b10b5e 0xf243a088aa89a3 0x13bc60587d1077e 0x22a442d87b312e6) (w 0xe244b688aa8a1b 0x39c4d8800d0792 0x228433280cf01d6 0x85c0ec87948ad3)) (q (w 0x45a2bfc99312e6 0x14fc32a85ef06e6 0x248c30c833b1156 0xf742f185eb0c06) (w 0x15fc3d287390872 0x27a42b48297034e 0x22a41a284310cca 0x22aa1b9c4651142)))) (q (q (q (w 0xefc1e489350ef2 0x10c421e89b10e72 0x15a645088a9068a 0xefc1e48b431155) (w 0x1cac10a8c0b0452 0x14b43b8876f135a 0x15a40678297034e 0x22a41a283730a22)) (q (w 0xdce1eb84651142 0x4cc1ebc4a30cb9 0x22aa2b4c6650ae2 0x24d46058aa50666) (w 0x15d22d7c34512e6 0x17ac4b286570946 0x14442d787a50c3a 0x18cc458858b0ad2))) (q (q (w 0x16be23288a90cca 0x7a450484ad05c5 0x16bc44482631546 0x140c28683730536) (w 0x22bc45086650862 0x22a412f834b1846 0xdce00a885b003a 0x2e542bd85f515f5)) (q (w 0xdf41bf80ab0aea 0x13045608d310936 0x7640ba89891162 0x85410b812b0452) (w 0xa5c13181a71112 0x17044538665191a 0x1404452882f01de 0x264c49387531146))))) (q (q (q (q (w 0x1d0c3d9893512e6 0x14364a786930f72 0x177422b895d0531 0x196448f82390676) (w 0x23c1858d95045e 0x3bc28086650b16 0x10442fa892a8b5f 0x126c1bf80ab172a)) (q (w 0x22c42608ac11a62 0x5d40be88110b5e 0x170445088a70256 0x1d4c28088a5105e) (w 0x1a4c3dc8743124e 0xb8a055c8a3129e 0x7a44d282ff1afe 0x2ac44482631546))) (q (q (w 0x228442d850d0536 0x134445180ef0a02 0xdcc4518501114a 0x97c1a588af1846) (w 0x54454801d10b6 0x2af428c85688157 0x25a212fc5830572 0xae423d80ef0c16)) (q (w 0x2a1c12f85028697 0x5433b88ab0696 0x2ae00e80ab13c6 0x44c4ff8d950199) (w 0x11ec07785a90676 0x4545d082b91476 0x2ac28181158b52 0xe244a9425f803a)))) (q (q (q (w 0x199414b8293179a 0x2e844dd82b91a02 0x364c1c289528697 0x2e8433289bb0696) (w 0x22ac29f8d0e8697 0x228433281350b02 0xdce15c89d4826b 0x17642f5824f167d)) (q (w 0x25f425b83dd0ba2 0xdf40be88110f7a 0x14441b988ab1746 0x1dfc3c78973026a) (w 0x18bc493898b0f66 0xae46808ba1115a 0x216c611882f1142 0x25cc09a43739162))) (q (q (w 0x4d649387b30efe 0x12ae54d84ab1aad 0x12ac44486330269 0xd2c45883730a2e) (w 0x45442d825f1846 0x4d600e80ab002a 0x4d4543834b0a05 0x45600e80ab022a)) (q (w 0x12ec408897d1b15 0x1194496817d1616 0xa2429c4135905e 0x17ac30f85e50a7e) (w 0x1994493892b0f3e 0x2b44562425f8536 0x1d321a5c6650b22 0x22ac49684bb155a))))))) (q (q (w 0x17ac30f853f0696 0xd2e493892b0f3e 0xf2445585910665 0xcf422e8a548667) (w 0x22b465d8a9f0e8a 0x136c25b4373915e 0xf7408d83891022 0x10ec0ba800d02fa)) (w 0x308c41780cf01ce 0x1ab44c5899d10b6 0x4d18cc6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712430),(2,14794586003383372562438),(10,8228112643670695198785),(14,8228112648070151479390),(20,122407096840672632358789126),(26,7969898747490334834823),(39,96718677800186443045756969),(56,4787193425973211725245750300614796),(57,9664061455),(70,11678122127),(71,9335146994218279608473),(74,38689869442725882091987023),(75,114908562792582),(85,8486506682188091826270),(89,990895282651816076),(104,69518842685763405895426071),(123,1121530463943147702),(138,9187482956989054787678),(142,981870484633411611),(152,156546505898354161178027518096747805097990),(153,129757540507837),(154,42041277689810642798499410036302405696),(163,119859250954395),(164,138550948356126),(167,1121530463808970968),(169,14832328853),(174,284378990019264943986674732126636339133730541925793826),(185,1427417850506677007530128195947216313386287135),(200,10201727005),(204,1179713),(210,1819509228529057826),(219,1139544312227094748),(220,10847144907794660253702),(231,130857051963579),(235,127243279689435022388150280),(238,30225064158938620204695562),(239,163831125205002),(241,8965941876972687024262),(272,792729753094504590),(274,8781690611767021273263),(277,990895832407687316),(279,1139540463265243354),(282,1116992768381034553),(283,8855301942176215605295),(284,626471110903657156280055333052),(299,10469621825),(302,34458075451054643992657938),(303,330792846689907223534600253302635756240984),(310,8929260061856313491623),(319,12322848430735546228806),(328,69520023853916902682484883),(337,1116998270905163831),(340,16175087803),(343,1116992773347090489),(344,247607352773361936419373989912),(354,91276150149420264703877134),(355,93693927983656080322551830),(372,1134992872366907451),(376,123617277192009961460531234),(393,1085490119501545617),(402,16175030487),(408,1099011914909302966),(409,9335056909572489470016),(421,344402811448911822982772108789777493917752),(424,916112505551872189365477662775),(426,8523413698179507732623),(430,76473708662079739298054175),(431,284383374490721734512147088713562060227569061898690594),(434,9335137990867450216649),(436,8191349782456284315798),(441,185597739511584829473927563416970139022617057169965070),(445,7969930299079226622057),(449,1071967774539333786),(458,999920078253432971),(459,4237315833064344092731978464436526119039598658),(463,105563585773599),(470,1139547611231781084),(481,888879638002563292213115723846),(487,13577380167729594302541),(491,9335115473419337556156),(493,117112015749264),(495,9335147000814678540475),(497,792719855811936392),(503,7505328437694192634765444486185044),(504,12953542810),(505,12470512453668838203410),(516,16913465473),(535,73752592536779443454320793),(567,614082942625284725249149927480),(568,2434136767347830231678982132613144),(574,11585406552635603378226),(576,1139547061341593814),(577,9187577548526832779416),(580,8191327264457341984921),(581,1139541562776830156),(582,297135834935421606908727148568),(583,479173072335873061358707708801443735134222),(584,37480722248672668763619394),(587,2520287771210174117522771534897752724828848142),(594,8523395679932774531207),(597,8966135555948872687799),(609,73451025209694036388372614),(612,8929066404872709161106),(614,500916249596007452038377671161135122415682),(616,189337082538077461811463870859242929035439471938166848),(617,118207768879242),(626,138553297944732),(627,34156139369259239916372048),(631,12322888959833657434129),(633,95),(634,38690127656611067336474650),(636,12765561280205473407007),(638,12617969311018801094687),(639,1425454),(642,11143175525098584399910),(649,23757373539),(650,23757471843),(658,136355549880529),(675,4605259069371606841755806892291028983633952802),(676,139104865894587),(679,133606636576970),(686,9150670557826466250928),(689,15200693639618629533776),(692,1139540463265243355),(693,869297544366366874),(703,70620369285319682075972952425419292686),(711,72846562326917117336223944),(713,9187564047073665482928),(734,108202698242195238399959087),(737,108203399281535828987011110),(738,16309346506),(740,1094504467327066330),(741,93696068076206599713513494),(764,297140974714950986839901093940),(765,13872496536164938293303),(766,503638508551674704137137611096170661478434),(771,1117027414004564156),(786,75264598406563314047271062),(798,1071983720075436198),(799,8191327264457543041159),(807,63475173277808086433841299),(809,9335147008512400974026),(817,237503102533726),(830,14351864145614343323654),(831,72539681625894416395173928),(832,14499438098204019736582),(833,138546720235550),(834,1747451634491129890),(835,282280554242613596177530372114),(836,14942159955973048975366),(837,15089733908562725388294),(838,1842027226665910306),(839,1508763056686546982),(840,1616823056242884630),(841,3514655),(842,3547451),(843,999920078253408395),(846,13208332681419566997542),(849,1135039062123438192),(850,7084400972808057208860),(853,8486502191785355919560),(854,3547423),(856,3318049),(857,9298276032309361516649),(858,69290938346567771454956415572857290778),(859,14499591248083033849922),(860,14315123807345938333762),(861,3187043),(862,8228094636420488282251),(864,67963555842068352477073370509482319890),(865,38690127629586719383674911),(866,3186987),(867,139104395690160),(868,454633859463090455976202208202782331682882),(870,3383599),(873,38690127656586325036154894),(875,316946806048744545341571121166),(876,1974494),(877,12322934004626561294410),(878,11437526296992653131814),(880,16980123824),(881,282270278373146871828672757766),(883,302075505649895039029792260122),(884,16624574905800796888285198),(886,102265051004955),(887,3547447),(888,133606502359217),(890,8191327264454456033427),(891,3416379),(893,1693419988129865753),(894,3350845),(895,111225898279994890541080623),(897,3547457),(898,38690127656591273710993430),(899,13577366650333038239821),(901,139104060407979),(902,3318091),(903,73148535482366097423524041),(905,846779546028187787),(906,14942313105852063088706),(909,139103389343931),(911,130857722667147),(912,626472924476854018960980017339),(913,1071986468854644940),(914,2842959),(916,1121528814205984976),(917,3514703),(919,3187027),(922,13651540972480922288243),(923,103366643654795),(925,3514711),(927,15973564593),(928,132506118127761),(929,3416411),(930,68725584314442),(932,3514715),(935,31243321877582079523831428445331070963849705832482),(936,1094495120403939467),(938,3121505),(941,8597218688323234226386),(942,4908892835657731691631724427624587),(943,846779544820138118),(944,2454458798286921186300601679102022),(945,1914087023150120998),(948,38690127656593473002684442),(949,13245185627274198171662),(950,132506319544525),(953,1860057022566481979),(954,38690127656604469461336078),(955,827043686091145484349154623558),(958,1818799),(961,38690127742186057527590960),(964,139101174431919),(965,15200693644016407478328),(966,3416435),(967,3449203),(971,122406174417886809864421391),(972,121510599155912),(973,33798608175557174692179405292448497319086209163298),(974,837771247530205330),(976,133606502359242),(977,126455515504777),(981,8892402621749313249456),(982,299613227610234533880162320418),(984,864753254150823951),(985,233105056022622),(986,1035943925054292115),(987,101167352135815),(988,228707009511518),(990,121510733349021),(992,2535600816102142132265419658395682),(997,15973761226),(1013,15503081502),(1019,1089973376754573478),(1058,8929061901822569136274),(1059,14630977626),(1067,132505379938449),(1068,136903762043084),(1071,16912449561),(1072,93698170950993854387904562),(1074,9187550532427432255689),(1075,8523395679932774801543),(1076,138554908754137),(1077,1585335794150318160),(1078,66498926812511039862808716),(1079,136355549880537),(1084,16912679036),(1086,126454038577217),(1120,16175087786),(1129,130304678641818),(1131,1089988765822926907),(1132,129754184671371),(1150,9150675058121249792105),(1153,200119438647372),(1154,1504246261309063238),(1155,1504264403250921542),(1156,196819561537603),(1157,196819561537571),(1158,14832836817),(1159,3383655),(1161,16174817468),(1163,4237612569590951963057511799170157659135107154),(1164,3449209),(1165,8781695141208057913558),(1166,133606233923782),(1167,119311441690777),(1168,136903761952921),(1169,13872496542763753201752),(1170,8486484160886587252763),(1171,227057742069854),(1172,3088719),(1173,38690127778221451616387128),(1174,549501283120906319),(1175,316949223900487379383126261798),(1176,136902151110809),(1177,131951059673118),(1178,3481959),(1179,38690127778221452287524920),(1180,3088695),(1181,119311240405195),(1182,9298280542513307295960),(1183,13023977843319485694008),(1184,37480722248667720424423490),(1185,281390219170921886223164729381133277553191857295032354),(1186,102816082608270),(1187,11142297321521979711530),(1188,828762948495417479),(1189,76171514204273961841959128),(1190,3023151),(1191,235304079278174),(1192,1292558934397468686),(1193,139104194625738),(1194,8191322754810400415879),(1195,1094477525801844870),(1196,133605831188693),(1197,999917328803635350),(1199,1139547607875690649),(1200,1121502422637977753),(1201,16174669963),(1202,16980541611),(1203,1121523865061171353),(1204,1121523864993988761),(1205,1139547611231568050),(1207,851266649557827642),(1208,3514721),(1209,3481935),(1210,1071980968678867098),(1211,2089320948200596116642836349575182),(1212,3449143),(1213,8117553798961654112390),(1214,120407060603014),(1215,7674710322558048206879),(1216,1135026965348048954),(1217,12802589859298276622362),(1218,12953559224),(1219,1581240),(1221,230906032767070),(1222,8966117539901095518355),(1223,16980345025),(1224,1094495120471548102),(1225,3481903),(1226,8966104020304845455406),(1227,1697887849535553558),(1228,69292378558581835830655951012748550175),(1229,2810167),(1230,3449175),(1231,2810143),(1232,3383639),(1233,824250001340702771),(1234,8486326530506415587462),(1235,1292563332980850710),(1236,1616854393935183942),(1237,316949526095008244352936173582),(1238,3547439),(1239,26599578134329822517215302),(1241,1071953480082636939),(1242,12953551023),(1243,16980123823),(1244,1040432131183337622),(1245,139103053766856),(1246,38689020820434848892264470),(1247,3416445),(1250,14020088512500852293692),(1251,71938023085116998112632966),(1252,1139547611231617208),(1253,6936818046012461826194),(1254,8191340775807120490643),(1255,1071959527463968934),(1256,129755929600175),(1257,109411071762566),(1259,133606502359210),(1260,3383631),(1261,136352327803005),(1262,16644055070),(1263,1139547611231748312),(1265,16644571265),(1266,2941271),(1267,16980517057),(1269,1040432130981970062),(1270,12886147102),(1272,13208413754460270542886),(1273,8080597228530393317516),(1274,999917329071677587),(1275,9150670558927857172656),(1276,1035930179346415643),(1277,12617998514),(1278,16644964481),(1280,8892402621749917253808),(1281,3481969),(1282,1085498367248384204),(1283,15973703895),(1284,15973564605),(1286,792727552393306248),(1287,3383667),(1288,8486484158686758821927),(1289,8191322758108935299207),(1291,2028448957264014187361744988487686),(1292,20106601840632532152688235246744952842),(1293,13208332681418425950255),(1294,1135043453391888414),(1295,1089974476467519658),(1296,133056746307754),(1298,38690127755702903992205394),(1299,114852675792889672658419741),(1300,130857051578507),(1302,130857051480203),(1304,13651694121256531943474),(1305,12359895052267089952816),(1307,842273746773524627),(1308,864757652734271518),(1310,8191340775256492564627),(1311,136355885498585),(1312,67103316034431699526033555),(1313,8191345281055680061587),(1314,130854568714382),(1315,9335169527061367455956),(1316,139100838338669),(1317,139102986543292),(1318,4612109392530448465962),(1319,8781713147909046411434),(1320,11437445227251558137903),(1321,16107307089),(1323,16980344989),(1324,1135040155125456974),(1325,106115489980561),(1326,16175128798),(1328,1094495120404332698),(1329,3449191),(1330,129757540073547),(1331,121510599164104),(1334,121510196502728),(1335,5111783788315420822729688700616904),(1336,31435871654542306642878486),(1337,9187577558973267247304),(1338,2028404386284037923460473700827142),(1339,869281050081263756),(1340,869281050081263755),(1341,1116998823077920920),(1342,69955552220664109067963232467118645286),(1343,1094477526070509718),(1344,1094477526070542490),(1345,106115422830746),(1346,139104395927756),(1347,16913006721),(1348,34155991790799201449361446),(1349,12550815898),(1350,12214255633),(1351,8966117539351138853014),(1352,3858194996250536134584916265177087982535131142),(1353,12953452701),(1354,36876702132791713634959448),(1355,999917328870744214),(1356,999919527894032538),(1357,1094498968359362743),(1358,133056142303399),(1359,4612231017210527285304),(1360,1121530462130938039),(1361,133603280773303),(1362,13208413754460270772294),(1363,2028466290842674116885172300431366),(1365,134156727935186),(1367,190773858353246),(1369,7674768884196946591880),(1370,9187564047074940551344),(1371,2028466291749516060052333485178886),(1373,1094498968963268755),(1375,8597119583838369095820),(1376,1558314196654440474),(1377,287236849347507371761057022026),(1379,1099011914909311159),(1381,8781695141208057888968),(1382,119861331779735),(1383,999917324843294791),(1385,9003105606939157643476),(1386,129755929460835),(1387,74962256325246109491986630),(1388,61057026490673648194666635),(1389,132504104689848),(1390,8966153550553824026798),(1391,9335174029561080512725),(1392,1035929081647349934),(1393,1657386792527921231),(1394,9335056922223987368074),(1395,1094477526070411403),(1396,999917878962176135),(1397,2535600817311215543840439949131810),(1398,16980541628),(1399,4612231017210527318076),(1400,1950088878576943126),(1401,6936782002369686823057),(1402,1540278906819895321),(1403,69521204589670402100478086),(1404,106115422945437),(1405,38690238463189494440640604),(1408,15052993570294320398402),(1409,9335174027361318961352),(1411,12987485179385716899920),(1412,8191340768109532520602),(1413,1573008),(1414,995415378108162204),(1415,136902151209143),(1416,11437373169657520209951),(1417,38690127656592922642825242),(1418,16980541660),(1420,117570471175457090184601610),(1421,14647165203422227562562),(1422,1892574),(1423,12953550993),(1424,614085362801592058547415859383),(1425,16174891183),(1428,134702188167317),(1429,133604756594787),(1430,8966117537701804040339),(1431,9298276039463033012434),(1432,1121529913046376658),(1433,9150670557827942711496),(1435,1089990971155439762),(1436,9298276039462093471922),(1437,16175055023),(1438,74962256325246109492125894),(1440,15200693644017212915800),(1442,8191327264456335106131),(1443,8523395679382683172999),(1444,139104396050608),(1445,111225898316026437949849648),(1446,4722929496601049915452),(1447,12953550905),(1448,11437373169657520111641),(1450,104575551798932480008347677),(1452,71939166783244619765596315),(1453,423414183563297198576578723887),(1454,9150679567226287751366),(1455,33853944789823832900304962),(1456,968374537145409671),(1457,12214345782),(1458,1360181098931675150),(1459,102816284008602),(1460,968358042658816138),(1461,1094505566838538410),(1462,2535581007851665260734022372622370),(1463,13577600845760602898512),(1464,12953542832),(1465,16174817467),(1466,999920078252761115),(1467,837769594638655542),(1471,106115490046105),(1472,999917328870269063),(1473,1071953480082661515),(1474,123615100291544634567647238),(1476,113652604392412726822567977),(1477,122407096840658888262115334),(1478,139104060407965),(1479,138553095594014),(1480,100067437764751),(1481,1085498367919390909),(1482,282280555275775397087943393298),(1483,66498742345054909268902028),(1484,103366643802266),(1485,139103053611165),(1486,133606166700245),(1487,1085498363825438862),(1489,1504264403250921486),(1490,1017936125963354250),(1491,1927611016977039451),(1492,1085498367919333552),(1493,73148203422957272563351750),(1494,12953297041),(1495,13577668391508340703279),(1496,15532703509397612847192),(1497,132504104698001),(1498,139101174366365),(1499,517287686348098951916674426899430927728720),(1500,103366643761299),(1501,10469228561),(1502,1139544311555875029),(1503,8929066404873044705419),(1505,8191327264457341853834),(1506,136355616964783),(1508,8523382168583801094294),(1509,599230082440861471039386992786),(1511,8966135548799832473746),(1512,8486502191235264069775),(1513,8486502191235264069766),(1514,1094498968963571890),(1515,73450582456316567458594962),(1516,138548935098399),(1517,1040432681274695830),(1518,71939609680754869359984774),(1519,119856968712257),(1520,7969822188495894134931),(1521,599232499111764944048062873734),(1522,9335151499467107565724),(1523,916112505588842238706562064439),(1524,1346631267655155746),(1525,15385134060407697850418),(1527,11437499272096421175334),(1528,1049460773398061206),(1529,139104933011644),(1530,1594328697606103079),(1531,16175087818),(1532,1071983720074961031),(1533,1089992620221554834),(1535,139104933011613),(1536,9187564047075276095689),(1537,1139547611231699126),(1538,130857051988138),(1539,105563586494528),(1540,1572942),(1541,100949106390486919353589774),(1542,27381350499),(1543,9298280542513844240568),(1544,119860794843274),(1545,7674768869354344947848),(1546,105562780467231),(1547,1135033558256771143),(1548,129757540335803),(1549,69521425955105635021537414),(1550,101167351849095),(1552,56630687883294),(1553,105557411618831),(1554,8929021365024385925136),(1555,6715407572583371096198),(1556,8781496958631842013354),(1557,1071960077957988527),(1558,995415378779332754),(1560,130857051758762),(1561,1085463728873496722),(1562,1135043461848514738),(1563,1085464278964977830),(1564,8191340768108727459987),(1565,8781690634858845749382),(1566,1094505566838505638),(1567,8486466149785069477952),(1568,130853629116558),(1569,139104194674875),(1570,16980394159),(1571,138548934844507),(1572,8781442908837834277003),(1573,73450730043779953600913542),(1575,9150666055327894225062),(1576,1017933375103950986),(1577,127558852591782),(1578,1139547611231781052),(1579,819711762869313590),(1580,2028466291749516073564784185065478),(1581,8781690634856295686279),(1582,788210208870621318),(1583,96217066512527),(1584,8781492448984833343633),(1585,824242854582894726),(1586,130853696299174),(1587,1139540462124204220),(1588,824254950284607626),(1589,128103306305670),(1590,103366643810479),(1591,15906332847),(1592,16175087791),(1593,1067480120246591663),(1594,111225898316026438285582384),(1595,134705611301043),(1596,7969898747490334834833),(1597,1121528814205984944),(1598,132506990543024),(1599,10201079838),(1600,9187564047073665220753),(1601,8191345281055680061597),(1602,4908912643605202259445476209877192),(1603,16617053870288320457410596164958502918),(1604,133606166700233),(1605,837726161378795578),(1606,968375087236792473),(1607,9298276039463032807607),(1608,1909594969065898043),(1609,1094475326778589318),(1610,111830139842387969061904471),(1611,138554908754131),(1612,9298249016208954138736),(1614,8043694750228364476572),(1615,113643749955257346237980728),(1616,8966117539351138852999),(1617,8191345281055143190685),(1618,12550643851),(1619,1094478076094898346),(1620,1139547058120122551),(1621,136903225057464),(1622,968375087236792467),(1623,4929066279031579845472555744329754),(1624,563016481593065532),(1625,1135044011537268920),(1626,4192710258614144095408718211193115768867061794),(1627,11437499272096421175318),(1628,132507124957377),(1629,316947410142769027822110949390),(1630,9187577545776577298584),(1631,103366643802259),(1632,1035927975088218151),(1633,139104932995265),(1634,139104396001450),(1636,1139516821147631786),(1637,1139544861982597307),(1638,999917878962176023),(1639,85768014356507),(1640,2744631),(1642,9150620988537844391975),(1644,1094495120403939478),(1645,1094502817254269129),(1646,1094495120404390089),(1648,11437373169657520111647),(1649,139104529899703),(1651,1360181098931675174),(1652,1071960626908446886),(1653,11437247068317056942099),(1655,1819518574713430050),(1657,1099011913835569335),(1658,14362869846),(1659,14942425704639981224002),(1660,1139531114798768285),(1661,27717009530),(1662,15053106169082238533698),(1663,1071980970826350731),(1664,1040432681274515591),(1665,837770698042949747),(1666,10847144907794660253719),(1667,15089981642828732096546),(1668,11585325462549315379253),(1670,14362001425),(1672,2454419175439955638654474631176226),(1673,117570471193471488694116358),(1674,1121530463808970936),(1676,2028404386284037923464322595741730),(1678,846774047262064788),(1680,126456052375695),(1681,12765570287405265018909),(1682,27381252195),(1683,1139547611231649980),(1684,13872496542763753201720),(1685,9298276039463368351927),(1688,106390195037557475152355401),(1689,1360184397399408654),(1690,20771641895413477735140884063891873826),(1692,67133518580785546534585805729180221474),(1695,1085481869942857870),(1696,13208337187768711635017),(1697,117658281451606),(1698,138554707230843),(1699,102816081567759),(1700,102815814008966),(1701,1540282755446235158),(1702,14020102025498824761404),(1703,1094505566838562986),(1704,130855642677418),(1705,108202661326189092844003375),(1706,130857051857066),(1708,136905372786877),(1710,130855642677435),(1712,222105241477130),(1713,128102769434758),(1714,1071952929991303310),(1715,1071959527396614286),(1716,1945625415486521435),(1717,16980074650),(1719,31435871654537908059422734),(1720,54104153343728360826036250),(1721,139104395952285),(1722,138553095839803),(1723,9335137991414588457104),(1724,1121528813870317752),(1726,990895282651873425),(1727,119857237680263),(1728,102814874550420),(1729,8892402629995314675856),(1730,119859250946183),(1731,1135039059975954544),(1732,133049161990203),(1733,1139531662541144209),(1735,918844285683703957),(1738,16980222109),(1739,986374640459923590),(1740,4665494015986939928317479913848982),(1741,166029410197518),(1742,842259452384067718),(1743,102814874558598),(1744,7674552679528794251400),(1745,8892177423074099175569),(1746,16980336797),(1748,623997043402050974995499638963),(1749,316949526537730104871482744858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a45a481351155 0x69c2bf82150a62 0x119445084d1052e 0x140c61188af1146) (w 0x740558d0110b6 0x278c33189ad0f66 0x123a09ac115002a 0xcfc08d8047190e)) (q (w 0xf741f583e1068e 0x10ec21e8175042e 0xa5414980cf034e 0x262c4ce89270ea6) (w 0x25cc33186ad135a 0xdb408b448f8f66 0x14dc565891b051e 0x93c2e985111876))) (q (q (w 0x17b430c853f091e 0x1e7c3c781351162 0x229c33289271316 0x22844f1889f1096) (w 0x22bc4518465115a 0x140c611882f022a 0x2ac680801510b6 0xd744584135803a)) (q (w 0x4d431b862f1112 0x140c4178115115a 0x18dc4444135802a 0x2a7c45885490696) (w 0x228c23281350536 0x22b445088af13c6 0x15d209ac115002a 0x11e42c48a470f32)))) (q (q (q (w 0x115c458891f08ea 0x17642e983dd0bda 0x76424b85110a6a 0xa5c12781a7042e) (w 0x26b40778665191a 0x262c3c788af1ad2 0x22b428088a50c6a 0x141c00c8a9086bb)) (q (w 0x22241dd812b02ea 0xd2c2a4833308da 0x1a4c31a884b114e 0x22b45d387490e56) (w 0x16945b24019915e 0xdfc2bd8b5f1442 0x11ac30d8afb06fa 0x2a7c2f683731a62))) (q (q (w 0xa6c00c88b10982 0x25c44d6879f06ba 0x18d45d38d69124e 0x3bc4178c23114a) (w 0x229c45681350a02 0x2ac00e885b113e 0x228408a88af13c6 0x324c2f44019802a)) (q (w 0x7645b584a90712 0x26b42818c23042e 0x4544f1885b0cc6 0x340461d81a7002a) (w 0x6428b8665003a 0x15a411741358156 0x2222117c5170b16 0x18c431988a50956))))) (q (q (q (q (w 0x5409a822f1162 0x2ac00c8517003a 0xcce3198888826b 0x97c11788b1191e) (w 0x744518465026a 0x5408a88af13c6 0x4d605580190a2e 0x22ac56087251745)) (q (w 0x19945b588c106fa 0x1d24560425f8a2e 0xb543d086f906fa 0x4ac12f81d903f6) (w 0x30d43188889049e 0x229411788b11a56 0x4d4280882f1846 0x7442d80190a2e))) (q (q (w 0x5445081150156 0x6609d800c802b 0x206200ec17d101d 0x45641b80ab82fa) (w 0x225444b8c9f1135 0x5f40c387c4826b 0x97e0c387ce845f 0xd2e33b866d11f5)) (q (w 0x1f1a1aecbd91085 0x20b2117c22f1776 0x521b9c88d0106 0x18dc6d5448f930e) (w 0x12ae31b883e892f 0x20b2268cd751301 0x210a286c80f02fa 0x23ba29ac7e3030e)))) (q (q (q (w 0x15ec2d588811356 0xcf40ec8c530aea 0xee41dd821306fa 0x1ecc39589ad1406) (w 0x1526332894f0cc6 0x28222b4c1870fa5 0x15fe33285871b06 0x16064168639106d)) (q (w 0x210441f84cf15dd 0x232a2d4c843100e 0x16be43b86ed092e 0x22322e8c0830ee9) (w 0x145c2d485d10b5e 0x23044fb83bf06fa 0x161c3a081f71412 0xb9433282bb1526))) (q (q (w 0x23fa2d4c24d0642 0x22622d7c6370c66 0x16be2d7889d0c5e 0x7dc46089f70a2e) (w 0x93419085a90b0e 0xc822d4c2bb0cca 0xaec20485a90afe 0x54000848f13ce)) (q (w 0xf622bfc0150492 0x28404d839b006e 0x12a419b8b388b53 0x314c1c583d90a32) (w 0x9a405285250736 0x24011801b004a 0x4cc2d480570122 0xc1c10282031412)))))) (q (q (q (q (q (w 0xaec2bf86650642 0x8ba292c015091e 0x542928321060a 0x15a62b488328a4b) (w 0x16a652980730a92 0x18e42e8c1870fad 0x4d449483b88bdf 0x16a42c085ef111a)) (q (w 0x181c28b81c50ab2 0x263c32c84db0bd6 0xc6411489fd0536 0x8040fa857300e6) (w 0x294c332873f06fa 0x123c15d8525048e 0x4d62bf80150002 0x152c4658aeb0ba5))) (q (q (w 0x34642d585ad0de2 0x23344678cc10352 0x22cc46288771192 0x8541dc819f111a) (w 0x280c4b9878f0426 0x198c3d9898b135a 0x59a2d4c2290002 0x16a22f7c4a3095a)) (q (w 0x1344000807314a6 0xc644fe85ef026a 0x144439f837d03fe 0x91c10081f50ae6) (w 0x54247857f0576 0x91c11786650a4a 0xc8209ac0150a4a 0x18c43eb431985f6)))) (q (q (q (w 0x149617e831e891f 0x15fe09a8b730029 0x542d4c2f9063d 0x18c446e45ef826a) (w 0x335435985410be3 0x26b43bf82150b5a 0x152439689d90d46 0x1cc5298569076e)) (q (w 0x5ac083802d067a 0x7142ac839d01da 0xe2c006850307be 0x2e944eb808d06fa) (w 0x1cfc09b813f143e 0x7a40ff8201048e 0x1cdc18c822907e2 0xaec17c89fd0cca))) (q (q (w 0x409a857f0bde 0x1cfc1904319802a 0x7a43328c9d076f 0xf7c25683b687bf) (w 0x199417c831907e2 0x1f8a09ac135002a 0x2be41174319891e 0xa543db8c6287bf)) (q (w 0x4d415a8984891f 0x4d415a831f002a 0xbe458f4015802a 0x1ffc0cb88aa826b) (w 0x18d431c88988a93 0x6240c187f08ab3 0x224431b88e08aff 0x62463f45598ab2))))) (q (q (q (q (w 0x60c12387c28bdf 0x5f43f24603830e 0x634403460b8306 0x222230ac60b0fce) (w 0x15fc417462994fe 0x195619e8c528c8f 0x6443f281950f89 0x65412387c68323)) (q (w 0x5419086030fce 0xc1430a46038416 0x180e301820b002a 0x6560c381950fcd) (w 0x6543e381830f85 0x230c03a87d68d43 0x1a8c11982148d47 0x191a351c8df0fae))) (q (q (w 0x180e10580150c06 0x5840b3842b0195 0x1b7e123831a8c8f 0x2c72372c92d1065) (w 0x2a8a376c30f0c06 0x8453f46f185f2 0xc3c30186d88df3 0x1c461828d1c8e13)) (q (w 0x23da38bc3050dbd 0x1c6647c88fb153e 0x1e2a392c2fb0635 0xc1c5764731924e) (w 0x223431c88c28e83 0x1d362a087308e8f 0xc1c2c586070e81 0x249c32085628c0f)))) (q (q (q (w 0xf242a08a95125a 0x6545d687c68ac7 0x6560c180fb0c2a 0x1dd6407811f1121) (w 0x1f0a3bcc1d50561 0x8cc2d64785830e 0x1e0a119c54107a6 0x9b43fb43d38a82)) (q (w 0x44017426d95c2 0x6ac11681d7042a 0x1c542fb8699034a 0x8cc1e7861b0d6e) (w 0x1e7c4d6846b08da 0x198c4c587310efe 0x1bb43fe8541124e 0x1fec14d87090ffe))) (q (q (w 0xadc40187f30fd2 0xad43f788050c66 0x1e12008c195130e 0xc245bf87e7175a) (w 0x1f9a008c011032a 0x4600881950c16 0x261a017c8d7111d 0xc7a008c011056a)) (q (w 0xbec58741d7860e 0x2c3a34cc60b1006 0x91c39246b785f2 0xad435b88230fc2) (w 0x6540be81870d32 0x2ee400646998022 0x24da35bc73703d2 0x2a8c400862f0bda))))))) (q (q (q (q (q (q (w 0x117443386b68ddb 0x1c5c14d8a9f08de 0x34ac400862f0bda 0x61c3e188050c1e) (w 0x42237c60b05f6 0xa6c37646b795f2 0x11bc3fe85410d6e 0x1f0c17d8bb30ffe)) (q (w 0x180c40281870c16 0x1a640088195061e 0x79c09d8a8288df 0x1a6617c86de8c17) (w 0x16a21efc2b507bd 0x11be008846f056a 0x149623785250021 0x11bc29282b71951))) (q (q (w 0xf7c3f3446f8022 0xf7e2378011032a 0x1f9c1ef82b50d31 0x460ca801108de) (w 0x2a520cac27104b9 0xc14489425d8bda 0x25e00d809687bf 0x328200ac4eb0029)) (q (w 0x82c11b446f8a02 0x13ae0ce8cee846f 0x302a292c59b16d5 0x13b469145a989f6) (w 0xf3e33583ce8d33 0x89235bc66d144d 0x19c463a42258b3e 0x1bb63398d308dbf)))) (q (q (q (w 0x368a384cca515c9 0x19c411947378496 0xa4605f82908467 0x2f9a3c1c51f16bd) (w 0x147c24847858c6a 0xd4631a83508923 0x2d323c3c1a114e9 0x13dc65d478b8cda)) (q (w 0x1e563398bb68f27 0x26623d2c6351521 0x13ec2a347b789da 0x57633c815c8a8f) (w 0x3532278c4f10dd9 0xbfc39b46ed8cda 0x19e633c86fe8e6f 0x1e2a37fc24b1901))) (q (q (w 0x13dc3d244ed89da 0x1e2e33687b689ef 0xf6a27dc4fb0e9d 0x945e543db866e) (w 0x8cc46f474f9702 0x1e9646e87d711c6 0x20ea3dbc13f0ad5 0x322c44a47bb9842)) (q (w 0x1f7c31b87ce8f7f 0x200431b87ee8f87 0x1f3c31c87d68fd3 0x2a0c5dc80188fef) (w 0x210c0bb88248033 0x2c3c15b89848ff7 0x219e6a588b49017 0x313a447c2610019))))) (q (q (q (q (w 0x13fa44cc1bd0b3e 0x11945d848cb8efa 0x23862ce857291af 0xc144da48ff8a32) (w 0x244e31788fa9223 0x169a48ac62f1201 0x242c30d85ad1a6a 0x248dc5411212)) (q (w 0xc72494c77d0022 0xd7a49bc3050476 0xffc258435f96da 0x225431c88dc92bb) (w 0x12ae255882c92db 0x23c647886371129 0x260647b8637112d 0x261647c846511a9))) (q (q (w 0x2626667811d106d 0x1d424ccc307163d 0x9946564751827a 0x270607889cc9363) (w 0x27b24e1c3c90b51 0x974456457f8afe 0x1ec410b49cd9162 0x273445547b18422)) (q (w 0x71c53f49cd9152 0x2786494857e93ab 0xe240f988d31441 0x30fc45048d38286) (w 0x22b431789cc93d3 0x18bc12e49cd9162 0x39c0e38a3684bb 0x20fc12e8842838f)))) (q (q (q (w 0x24a44e681891076 0x27b60c4883c84bb 0x97649489cd04ba 0x3bc22a87351349) (w 0x22b445185ed0e6b 0x234c00649a59162 0x2c02469cd45038e 0x2bbc42888b905e2)) (q (w 0x1504359854d0afa 0x16b42d5851d11fa 0x11744d242f18462 0x142c17848fd88ca) (w 0x11b423582f18a0e 0x23f4493877f0002 0x23f649487b90f1a 0x326447b87351309))) (q (q (w 0x234c3dc878d11fa 0x1cd612e845d13c2 0x1cd2469c27316d9 0x4ec40847358efa) (w 0x20bc006817d15ce 0x201c09d8ae691ef 0x23dc0c98189001a 0x1cd4333859d038e)) (q (w 0x268a0e3c9e11252 0x17b42ea861b034e 0x22c4456854113e2 0x1e7c3bf82f11152) (w 0x298c3dc878d124e 0x11b423585af1316 0x1cd64f688aa85e3 0x115419e83dd05e2)))))) (q (q (q (q (q (w 0x119467a80ef08b2 0x24a4000825d08ba 0x9763be81c713c2 0x222431985631141) (w 0x2baa178c8a91162 0x2a5436f85ad07a2 0x1dfc2a089091216 0x23de4c58a63124e)) (q (w 0x16b415683c9119e 0x1504493877f0e9a 0xbc411881891076 0x52247ec0011252) (w 0xbc447e89098312 0x1cd43be8929038e 0x4b433e42f19252 0x27c424d86b90366))) (q (q (w 0x280c49a8749079e 0x324401f84c1129e 0x222400688a50a82 0x229c42588a91162) (w 0x20ea0d9c4d1113e 0x142c0c488fd87a6 0x11ac00081b30462 0xcf41ee8b2d08da)) (q (w 0x11541ff84d108b2 0x11742328cf501de 0x27840e3825d05e2 0x19fa0d9c77d1252) (w 0x193429583930356 0x1ebc53186110bee 0x1d14493898b09da 0x23bc236846b0002)))) (q (q (q (w 0x1df4260889705d6 0x6cc45588fb11be 0xf741ff833d09a2 0x33d4077845508b2) (w 0x974178845d08ca 0x6ce49489e1038e 0x22820e3c30105bd 0x79c0e3425d8792)) (q (w 0xb74130875e838f 0x20441c9c30305e3 0x2042308c82f02fa 0x1844417817d1b3e) (w 0xb72308c1b31252 0xe4c403467f911e 0x18440c481930366 0x261609d88068727))) (q (q (w 0xe4c4c28d9d100d 0xe4e30881930312 0x1332308cd891119 0x2c1c22c44cd897a) (w 0x30fc1a084cd019e 0x5d41e483bb067a 0x20bc0958c231142 0x1d4c3bf86930e56)) (q (w 0x229431c8927129e 0x227c45388a91112 0x23f2266c0010c76 0x160447ec8330792) (w 0x426682310312 0x1a5e26d8696899b 0x1334417817d1022 0x62434b8806930b))))) (q (q (q (q (w 0x24a426689850326 0x582266c3930366 0x204406380670616 0x15fc585882f02fa) (w 0x13340d98929001a 0x2616063810e8d2f 0x268e01b8b9b1b15 0x2c2c40380e7130a)) (q (w 0x1cc414d800d0afe 0x26961e9850b0a82 0x160425584db1319 0x27344d2883a939b) (w 0x64c0c4800d100e 0x24a426686970462 0x13361c980010366 0x1174232845519e9))) (q (q (w 0xdc5cd865e8d2f 0x15ec050809d03fa 0x1dfc1e986df077e 0x8b415846df924e) (w 0x2a5413a85eb0dbe 0x212c45382790e62 0x8cc3e880fb0a82 0x22a400089270efe)) (q (w 0x33d45a2849a8563 0xac422e84650a0e 0x5f4408894f0e92 0x204409e88a50c72) (w 0x14c2bf882f02fa 0xac6444811b009a 0x4e41cfc39f105d 0x1cc414d82908dbf)))) (q (q (q (w 0x1a5c36f88a50c72 0xac400680b90182 0xa4645488890a82 0x624000823111f9) (w 0x24a40d983930522 0x4f440342b1899a 0x4e440346978b02 0xac434b8581001a)) (q (w 0x133414881930312 0x6ce1c981b31252 0x1cd2148c0831191 0x33fa0d9c9290366) (w 0x6ca158c59d03e2 0x18e445241b38efa 0x62440343939112 0x12ca1cfc39f0326))) (q (q (w 0x62441d44cd89b6 0x6241c946979152 0x225c31c88de8dbf 0x26961328aba91fb) (w 0x21024e6c59d1705 0x27be45789e18312 0x306a0d9c9290366 0x27fe20683370836)) (q (w 0x2f4a505c6d90365 0xe741c549ff93fe 0x174005875c942b 0x1efa02ec67f05be) (w 0x17a233fcc170c66 0x233a3dfc0bf0182 0xdcc0418a238c66 0x108c3554a278292)))))))) (q (q (q (q (q (q (q (w 0x1b7e36f85809457 0x1eb2517c95909c1 0x17d42878ac1071e 0x1cc43a987430bee) (w 0x130449387b91256 0x4c61f58130871f 0x1eb637b82eb0f15 0x2882015c02b08b1)) (q (w 0x1d3a2c6c1e90b1a 0x8ec4d9474f8012 0x99420185e89367 0x2c0a1875c946b) (w 0x28de1b583568ebb 0x1f2a51dc4011485 0x290e4ac8b2f14da 0x44252aca6f14e5))) (q (q (w 0xa8c4394a5f819a 0x9401084588547 0x19a433588f894d3 0x6140bd87c494d7) (w 0x13cc095849a830b 0x20dc0c488a48f8b 0x1fc40bb882e94df 0x1f960c087e494eb)) (q (w 0x32ba541cbdf1149 0x1382548c4f31ae2 0x1b4a549c335066e 0x28ba369c4f30362) (w 0x28be2e485170752 0xc4c5c1838b1645 0xc4e2ca82451676 0x199a551c12b1521)))) (q (q (q (w 0x16542bf8313002a 0xe8c3d543139616 0x4ac4c187c48f57 0x193427887829307) (w 0x13b44df89710bea 0x20cc42087b9129e 0x13cc17589831062 0x2aa655787c48f07)) (q (w 0x2ab61d183a91665 0xc4e18983df09c9 0x2abe1ce873f0f55 0x2ac600480bb15ed) (w 0x9342df8931157d 0x16fe1d583a90746 0x22c2558cab104d1 0x2aee4218ab98312))) (q (q (w 0x10a42f38aa11561 0x61c3f14ab1883a 0xbbc0908a90957b 0x2b062788aea8243) (w 0x2b020dac1b513e1 0x4ac4198831104e 0x2b04027882e9583 0x1934325812b107a)) (q (w 0x26fc33187031522 0x13cc4a789710f72 0x2db43218b889583 0x24b42788ae308d6) (w 0x22ac45485410792 0xbb442588a1113e 0x1dfc3cf8ac105d6 0x13cc4a7892712e2))))) (q (q (q (q (w 0x27bc53582c309a2 0x190e18984bb145e 0x2b0615381ad0509 0x11ac55383490369) (w 0x209c415856309e2 0x20f441c883b1066 0x1f1424d8499025a 0x12ec49486ab07ba)) (q (w 0x1ee43a18a930c86 0x262c531894f12e2 0x13441898a6b145e 0x520dac4f30586) (w 0x1ffc562c3210482 0x61c0c182e50fba 0x1a543dc883d0f16 0xeda564c4f30cc6))) (q (q (w 0x2a4424e82e506fa 0x29ac3dc87430976 0x2b2e27982c309a2 0x2c0455283490d15) (w 0x290c23583cf0a22 0x209c2b184f10a82 0x20e441d88331062 0x12ec097812b025a)) (q (w 0x249c3bf894f12e2 0x13cc535898b14c6 0x20cc0c187f49487 0x2b245218aca95a3) (w 0x2a4c32181b50cca 0x13441898a6b145e 0xd2455341b58586 0xf743e288408693)))) (q (q (q (w 0x2b144014a438d56 0x61c0c182e50fc2 0x6d452188410f16 0x198c3dc86950e86) (w 0x29ac16184d10976 0xc4c5178a930c86 0xd043bb41b589e6 0x17240d288dd0e1a)) (q (w 0xcbc1e3857b0bee 0x13c0ae864d0c96 0x253c38189bf0e56 0x22dc25d86630f72) (w 0xbac461884f11b6 0x29ac16184d109e6 0x186a027c8e311be 0x2bac5b6864b04e6))) (q (q (w 0x1aec28a85290396 0x13c42d6846b0d72 0x1c1c1e4856315c6 0x25c43bf879f14c6) (w 0x253c493898b137e 0x13442e084bb0f72 0x213c46d88b70586 0x28bc46e85411186)) (q (w 0x238c18988df14d6 0x2a8a0aec4f3036a 0x6d6450883305d6 0x29ca0e5c3631a81) (w 0x20bc17584ed0bd6 0x134425d83dd0f8a 0x2e52197ca930586 0x2c4c20880b10396)))))) (q (q (q (q (q (w 0x76409587c5125a 0x22ac41788a90a22 0xe341ce85710aea 0x13842bd851f05d6) (w 0x17ac2148afb0c96 0xcbc355866514e6 0x26fc5318a93036a 0x28bc3dc898b0e86)) (q (w 0x13442e084bb0862 0x13cc0ae83130586 0x72e05d879c836b 0x22aa197c2b91919) (w 0xc4c0da866b0cde 0x17de37b878a836b 0x190e2798aa91065 0xed429585a50421))) (q (q (w 0x6c436989ad14c6 0x198c4c58afb0e8a 0x20ec41e80111056 0x34cc19045a589e6) (w 0x20c3a582e5135a 0x190c2d287c51306 0x15c40ec859d0002 0x1aac1ee85db0aee)) (q (w 0x16962798a730bd6 0x16943328305076d 0x2ac419d83a9073a 0x12ec51784e51526) (w 0x6d418982c309a2 0x15d20dac66d02ba 0x6d453745a58b3a 0x1aee0c187f88cd7)))) (q (q (q (w 0x28bc41b855b12ce 0x5740da866b1526 0x6d655d815d8626 0x210c0c38bad0fc5) (w 0x5760ae81b509ca 0x1e0a0dac17b0fc9 0x17d4278882f172a 0x25c4095812d0a42)) (q (w 0x17044a78a9109da 0x14b2189c4f3150e 0x32341d8887304f6 0x298c12784f90a1e) (w 0x2c4c14d874312e2 0xe3c3dc894f1316 0x227c41788a90256 0x10c418982eb1096))) (q (q (w 0x14440ec84f3150e 0x16842ca85710aea 0x1eb441e427b93de 0x1a5c2b187b91156) (w 0x13cc54389ef04f6 0x117425d8c0904f7 0x12141ce83a9071a 0xb0c2688a6f0846)) (q (w 0x57421184e11526 0x11ec2bf4313945e 0x2322189c15d0626 0xc6c114824d11ee) (w 0x1f4c1c7829b054e 0x22cc548818705ca 0x21dc279812b109a 0xec64668833118e))))) (q (q (q (q (w 0xecc1c78a1902e9 0x1e2c27c82ed0702 0x22ec47788810256 0x20f447c88e910a6) (w 0x1d0c37b83b1125a 0x25c428786930f72 0x237a1c7c4f3129e 0x2ccc1c788c3125a)) (q (w 0xb0c26884091252 0x1a821c7c4f308ba 0x60c41e43b18b7e 0xec41d9c92d0ffe) (w 0x11ec2d0cad10763 0xe3c26884bb08ba 0x13841d183a9145e 0x12ec0ae84231526))) (q (q (w 0x22921c7c2c30626 0x28bc556827b009e 0x121400a89111812 0x117416184d10976) (w 0xe34549879909ca 0x108c1c784e10752 0xecc568404f82ba 0x11ec2d0831284f7)) (q (w 0x134425d84e1009e 0x574211845d0586 0x23ea189cabb009f 0x12ec517892d1666) (w 0x233c22e82c309a2 0xea40278a93121a 0xe3e0ae842309c2 0x233c22e84bb0761)))) (q (q (q (w 0x1384189838f08f6 0x13440ae8423009e 0xd3c4aa404f8586 0xc4e0cb87f482bb) (w 0xe3e46186991029 0x11545e780bb0bd1 0x259467486588763 0x226414c85dd18e6)) (q (w 0x199400a80ef037a 0x19941228ba88767 0x31c0748110890b 0xea45de84e28b43) (w 0x2c32335c5c90a2e 0xf2441e4699866a 0x3cc31f47079066 0x1c3631c87c48c7f))) (q (q (w 0x1aac556841d09c5 0x11ac4a08ae28e8b 0x2074278892d0a82 0x208c40d8813103e) (w 0x1dfc3a48b55071e 0x18e4493894f0ea6 0x64c40c438f89e6 0xd9418582388e97)) (q (w 0x137c2c185950676 0x162c2e4478389ba 0x1e7611883168f17 0x57c04d8a6918b9) (w 0x186c00085eb0cb2 0x15ec11483150462 0x1dfc3cf8ae30b5a 0x20f438389270a82))))))) (q (q (q (q (q (q (w 0x2c2c60481891082 0x13cc2bf85a10d2e 0x13e41bf89408f5b 0x1dfc3a4846b15c6) (w 0x249c4a7892d0a82 0x227c41788af1156 0x13e62798639114e 0x15fc34b80370f5a)) (q (w 0x12ec31c8c091616 0x1e2c1ac89e30c76 0x13c1cf87831736 0x160c242478394de) (w 0x2240d3802c890b 0x3429484d3069e 0x1c8c2ba851103e2 0x1944198478b806e))) (q (q (w 0xece2e485170766 0x8a43c58b830715 0x298c57185ad0af6 0x249c4c585410efe) (w 0x624420883d0e0e 0x12141d9869709f2 0x1b7c00a80370b42 0xcec1ac8a6f0afe)) (q (w 0x2c2c1cf84df09ba 0x1e0c33289e31812 0x13c31d82c30976 0x165450443b389e6) (w 0x1a645f28a7314da 0x121620e8b1d0bfe 0x13e633b867b1155 0x2c743ad8bff0909)))) (q (q (q (w 0x13c1d985ff0c4e 0x11340e5896a890b 0xe745368d98889b 0x29cc2c18c551412) (w 0x19942ff86990cd6 0x2724242844d17fe 0xece02782c30766 0x1d12226c6731199)) (q (w 0x12162c185c90d32 0x18f422c802717b9 0x17262cd8517069a 0x1a8a1c7c9fd071d) (w 0x452313c7a5129a 0x1074271838d071e 0x1a6433586ab07ba 0x13c31d84bb090a))) (q (q (w 0x8e41b2833a822b 0x20ea11cc5830b2a 0xd96420883d154a 0x23344648aa5118d) (w 0xd9409581750106 0x253c4c5869314c6 0x2a921b2c4f30c72 0x237404183c90ed6)) (q (w 0x230c47188df106e 0x33c19e851106ca 0x422a84510762 0x172411c89fd0586) (w 0x137c26e83090676 0x13c1d9877d022a 0xd24295436589e6 0x24b42a081b108d6))))) (q (q (q (q (w 0x20f441d882b025a 0x126c4208839104e 0x1d2453187c50932 0x18e4321894f1316) (w 0x189a1a4c4f313fa 0x23741c7c1b1175a 0xd941ee834910f6 0x8e419d83590b92)) (q (w 0x45426f84dd0612 0xecc3be80010976 0x27f208ac4f3009e 0xecc08a89290db2) (w 0x26dc027411589e6 0xd9600a86148693 0xd2608a83b30692 0x29ea1d8ca5b0d41))) (q (q (w 0xc244888485802a 0x5435d4627809e 0xecc31383488c87 0xad43c44627822a) (w 0xc245bf83b08ca3 0x180c00043b1809e 0x189c1a4830f0762 0x45627981150766)) (q (w 0xecc08a85ff0e81 0x95c4504115809e 0x1a643358aac84af 0x45421184e30693) (w 0xc4c45043b1809e 0xec426f8a848627 0x207a1d8c115009e 0x95c49688ab0326)))) (q (q (q (w 0xec422e84bb0c72 0x1d2c4524257822a 0x24b4189425784ae 0x247c22e83b38a92) (w 0xec408a84bb0c72 0xec6027825709be 0x137c1d8891f1505 0x95e08a804f04ae)) (q (w 0xec654284df0691 0x5f440a892d103d 0x253c4b8850f0e0e 0x138c1a484f313fa) (w 0x108c22e804f0976 0x9ea1a4c639022a 0xd2426f8a85123e 0x117402784bb0c72))) (q (q (w 0xe344a14349822a 0x18ec33584e311ba 0x1d64501884f11b6 0xf2428787571232) (w 0x13cc33984bb1186 0x248c52484e68c4f 0x2e6c64488dd0a82 0x1d5c48c86270612)) (q (w 0xec446f83c90a1e 0xd2446188e30ce6 0x117402784bb04ae 0x95e27981150846) (w 0x18521a4c3c90a91 0x2e6c08a825708f6 0x13c08a825708ee 0x240433a88b0809f)))))) (q (q (q (q (q (w 0x1834563411593b6 0x1f9c0c5880684af 0x27520c5cc07036a 0x1f32015ca7f0056) (w 0x1b4a0dac7db0362 0x1b4c43943b180ea 0x20b2273cc231152 0x18922a4c8890312)) (q (w 0x19b44674625959a 0xd4c0df853c8c4f 0x189454d466b8b3e 0x177c539462584c6) (w 0x13c2a445df8d56 0x1a8e27289110d33 0x5435dc1830fdd 0x108c355882d0e8b))) (q (q (w 0x11ac688474b883a 0x225c1e4892d1236 0xe341d183a91666 0x298c278874b09c2) (w 0x262c4b8877f0f3e 0x44438894f124e 0x1a645498a2f112a 0x226c33486a30002)) (q (w 0x224c445889d09a2 0x13c25d8849111a 0xe744e846a389e6 0x2dbc630474b8752) (w 0xf2434b8b0b0a82 0x454493877f1812 0x45639a89ef09e6 0x4543abc6311575)))) (q (q (q (w 0x8ec17d8c28822b 0x179c1338bc5022a 0x1d2c270841d0852 0x13940f7859d145e) (w 0xa9453e41158d46 0x1dae20e8a2a8eb3 0x13843c1c39d1ab9 0x165454986a30ed6)) (q (w 0x34441d4789945e 0x25e438282810362 0x1fb2068c4f31316 0x34615780d1032e) (w 0x22a443982a314a1 0x13cc4c5897901a2 0x18c42f788b081a3 0x179c12780d10547))) (q (q (w 0x2ab4270841d0852 0x4540008789002a 0x13cc51784091526 0xbec24286d881a3) (w 0x45435184e501a2 0xb8c2b68c3481a3 0xf742b68b2e855f 0x46c0ac849b05b6)) (q (w 0x121627984bb055e 0x1e2635585e11831 0x1e2e27988610d2d 0x8d4152892d11f1) (w 0x25e43c4845d0f16 0x13cc25d824f1316 0x1ee43a18667090a 0x13cc3b5840916c6))))) (q (q (q (q (w 0x76456a8528846b 0x21cc27385410362 0x8d445588a9115e 0x4204898b14c6) (w 0xea41ce875709e6 0x1a8c272876b09c2 0x4540688a2f1526 0x12163188878846b)) (q (w 0x45411a80150afd 0x126c1ee8b38846b 0xbec25d82dd0236 0x1f6a3c4c4f30ed6) (w 0x6c441d878b830e 0x13cc4c589790502 0x2204119887e8f4b 0x91c3d287cd110a))) (q (q (w 0x93c57c83210536 0x249c3a1877f0f12 0x417d84090f72 0x61c18c478989e6) (w 0x18c44218321048e 0x28bc0688a930f12 0x1394351823505f6 0xbec53d40d1822a)) (q (w 0x8d406880150f13 0x34608a86a309ca 0xabc2b68159194d 0x138412b839d1aba) (w 0x28bc54984e50ed6 0x10a4679411584c6 0x19946ae4235883a 0x13841ce811504af)))) (q (q (q (w 0x34635180d1046a 0x1eac2ba822919cd 0x4561ce83a90b2a 0x13cc3a189bf122d) (w 0xf742f58abb0f72 0x2a1c3558a730bbe 0x6c444042af89e6 0x11ec1d946a391de)) (q (w 0xabe25d82af08ba 0xece35585db14e5 0x34436c8757055d 0xabe5498a2f0d32) (w 0x2d6a3abc5ef09cd 0x1eac2ba80010452 0xe741d485951676 0xaec32347a589e6))) (q (q (w 0x192c08d82e5063e 0xf7420185eb0936 0x1d0c4df86ab14e6 0x225c49687b908ba) (w 0x2254438866d0f4a 0x12ec446889d09a2 0x13841d584e5009e 0x3445498a2f0ed6)) (q (w 0x27ea1d5c4f3055e 0x177e17d86d90bbe 0x177c22e848504f5 0xabc1d589610db2) (w 0x2a4c06884e50976 0x30cc6c0427b945e 0x10ac21485e704ce 0x7bc3a584e1083a))))))))) (q (q (q (q (q (q (q (q (w 0x4540d8887c855f 0xeae2148cbc822b 0x84c08a80831055 0x1eac1148663135a) (w 0xea41ce857503b2 0x15d40ec84e709e6 0xeac27083a9073a 0x216208aca870626)) (q (w 0xc4e33287991aba 0x418982a30229 0x2a4c27282af002a 0x28bc13d86650a92) (w 0x456279804f01a2 0x138442c842914e5 0x2a1c3ab42a39526 0x5400081d9090a))) (q (q (w 0xea41ce874b0aea 0x13c2a481150546 0x9ec3328a2f01a2 0x2164558411589e6) (w 0x28bc54980d109c2 0xec400042af822a 0x1eac2df82430f9e 0x156c4b3431389e6)) (q (w 0x24b422e81830fde 0x15d40ec8313112e 0x19b415783a9073a 0x134444a8871105a) (w 0x13c25d888d113a 0x19945178a9301a2 0xa8a157c11504f6 0x45415783df0f06)))) (q (q (q (w 0x344272827b0cca 0x16545574115945e 0x3cc6a4857684f7 0xae01583b3165a) (w 0x15b465381591501 0x1394333802b0c4a 0x1d2c1ce83a91526 0x45411a84e104f6)) (q (w 0xe7412b80d1145e 0x45434c823509c2 0x4449b80008057 0x13cc15b889d0cda) (w 0x98c17d89ca81e7 0xac15b89b101e6 0x139402780d1022a 0x218a068ca6f0057))) (q (q (w 0x23743be86d9071e 0x3cc488864281e7 0x13940688837145e 0x211a079c02b10f6) (w 0x139407980d112c2 0x3ce027802b1122 0x218c068866d0021 0x3cc11a84e10e96)) (q (w 0x13c01588e51122 0x64c407402b89e6 0x13c28640d19112 0x45664485c881e7) (w 0x256c029810102c1 0x8a418d80a50136 0x168400680610dae 0x5740c387cf006e))))) (q (q (q (q (w 0xdcc0c187ef08f2 0x22540d88541105a 0x444b83c9022a 0x21c4446877d0472) (w 0x137426f889b0ce6 0x3cc184804f1736 0x456279802b0d32 0x61c3e78a5b0e89)) (q (w 0x3cc1848115105a 0x3ce027802b0d32 0x17fc3a08bff01a1 0x3ce015804f01e6) (w 0x8dc1e680750dad 0x1f1a08ac8ab0fa2 0x1d7a0c7c807031e 0x11e40ae80370b42))) (q (q (w 0x137c5cd8b0b0afe 0xac1cf80f30606 0xac1cf80f30e12 0x33242ee8cca846b) (w 0x13d211bc56d0ac2 0xe7460c423989e6 0x8dc5de84e30752 0xac11a80f30cce)) (q (w 0xc840fa8018846f 0x2e6c53d82fd02ba 0x8d417e823709be 0x30a200cc02b01e6) (w 0xbf40f782378476 0xbf453d42578cca 0x3cc11a8257002a 0xe7a00cc0190056)))) (q (q (q (w 0xac00c85ff0e82 0x13742c58720846b 0x3cc00c823509be 0x26c58540198056) (w 0x64671869881e7 0x19c444b42358056 0x13cc44d86d91252 0x432886ba84af)) (q (w 0x95c416830f0c06 0x13c00c82350056 0x6411a86f109e6 0xea41838c548003) (w 0x338c34c8aa110b2 0xac00c80010bfe 0x660c2818e8003 0x4355876b1909))) (q (q (w 0x13e52c88cc8057 0xa645b080f10019 0x8d62798438831f 0x12720bac4f302e9) (w 0x13cc24d425789e6 0xa8e27984988533 0x10f2157c4f30a1d 0x13cc21f431389e6)) (q (w 0xeae279843a871f 0xee21d8c4f3093d 0x13cc1dd43b389e6 0xeee27983bc8773) (w 0x1c121dec4f3153d 0x13cc3b0442989e6 0x10e6279892a8857 0x262a21dc4f30cc5)))))) (q (q (q (q (q (w 0x13cc3dc443d89e6 0x1216279894e887f 0x2b0a24cc4f30f65 0x13cc3bb449b89e6) (w 0x127e27986c0893b 0x2e9a272c4f31625 0x13cc13f44e789e6 0x13d627986c884ff)) (q (w 0x2932287c4f30ee5 0x13cc1e1456189e6 0x15b62798a248787 0x2bea2dfc4f31529) (w 0x13cc3b445c989e6 0x18962798c908bbf 0x5ca321c4f30d69 0x13cc3ca417389e6))) (q (q (w 0x19462798d688c8f 0x25da331c4f31355 0x13cc301469989e6 0x125e27984968c07) (w 0x1d32008c4f30021 0x13cc38c46b589e6 0x158e27985628d77 0x219a360c4f30e61)) (q (w 0x13cc49446c989e6 0x1c162798a0a8de3 0xf4a0d9c4f30365 0x8411343d389e6) (w 0x13ce130828f001a 0xc4a384caf10ee1 0x6c437447198e76 0x164e12485928e43)))) (q (q (q (w 0x1d3a398c99f071d 0x325c0a747458042 0x1d2e0308162829f 0x1d361dc81a70ca9) (w 0x1d3e2cf823d18c9 0xee232ac6550771 0x2fc42ad47578106 0x1d8610381688ebf)) (q (w 0x20fa3b4c599173d 0x2bc50b47738312 0x73410847778826 0x1e562cb8ab48f07) (w 0x2e4a3d2c20502cd 0x8043ca45918b22 0x1ed45e947ab8e52 0xb9c18b47ad8012))) (q (q (w 0x76c34481a5053a 0x85410981a9035e 0xaba3d9c703135a 0x19cc232848512e2) (w 0x5d434984848f6b 0x44448680a48f73 0x1f7c5d688208f8b 0x1dcc456818702fa)) (q (w 0x4a43714773907e 0x1f7e1d28a208fa7 0x31223f2c9bf087d 0x42405247ed8016) (w 0x22b23fac06902c6 0x5f40c48821176a 0x1cfc0fe83d68ff3 0x359a1ebc6650b16))))) (q (q (q (q (w 0x167c29e4821810e 0x18d41f38238907f 0x1cc63988174908f 0x16d4311823f04d9) (w 0x16d633285bb0e52 0x32ac15e823f0029 0x21863328c671752 0x300413dc27b0675)) (q (w 0x197427c866510c2 0x278c54386590c0a 0xf9c22b88a290c3 0x14ec24d828d07ba) (w 0x144428c88a506fa 0x7d466283d70e7e 0x24345d483711956 0x21842da8c6706ce))) (q (q (w 0x17ac27c88ad0cca 0x197425d89e30cb2 0x278c5438c55150e 0x1cfc38f838a851b) (w 0xe8c5d48d6b07ae 0x126e32e866518ce 0x126c39485190e35 0x2a1c27c828d18aa)) (q (w 0x215c6bb428d93c6 0x2a1c4f1849b8c0a 0x348410f45b589f2 0xaf400a87690e3f) (w 0x16d432b890d0c56 0x19940fe81f704f2 0xa344f184f91ab2 0xae453a45b5950e)))) (q (q (q (w 0x278c32b890d0c56 0x2a1c146830b1022 0x7f424d85b510e6 0x2a1c14684f903ee) (w 0x13e4146859113c6 0xa3633d8a870cca 0x2a1c146858309f1 0x4ac08f86a4851b)) (q (w 0x7f410180a48937 0x16d615c88728b23 0x13e42ca828d0ccd 0x13e612c86e6851b) (w 0x101a33dc259050d 0xf9c1c74407990a 0x15c41cd87228d4b 0x166411f8c2a8dcf))) (q (q (w 0x17c62f888f48e53 0x482430ca030931 0x7946b24121898a 0x218e3328d4e898b) (w 0xeea433c73b071d 0x10de3958175086e 0x155431e82890c59 0x2fac21f48778cca)) (q (w 0x19940f28d5490f3 0x21f6041817490f7 0xec40ba83b5071d 0x16cc298821e876b) (w 0x22401880a28a63 0x20d40be88168b67 0x34343ea48179a86 0xf5405247d5902e))))))) (q (q (q (q (q (q (w 0x31c0b1488580d2 0x224617d82de9117 0x8de0f082f9046d 0x275a44cc2bd0c59) (w 0x1c7c11148b78402 0x23de49089c88e3f 0x287a061c0c304d5 0x23e60fa820118aa)) (q (w 0x21a668a88691af1 0x328a48bc1f71181 0xdf41d94927870a 0x19363f2864c9253) (w 0x12123f2c1f50641 0x193238cc3450e32 0x1722326c2eb0c66 0x8d22e4c62f0bda))) (q (q (w 0x145c5d2492b956e 0x89c02984f2926f 0xa3421f44f3851e 0x250e35e877c9283) (w 0x253644d82a51111 0x15824a7caf10875 0x964272495583b2 0x846118821089cb)) (q (w 0xc4c1c7841107e5 0x1046070838e87e7 0x12aa4b5c39b1565 0x1fa24bbc7e90306) (w 0x62444449838306 0x267e6d285589317 0x318a0aec33502b9 0xadc30349ab81d6)))) (q (q (q (w 0x35142ac82fd143e 0x44c1bb8a668c0f 0x15c60849b1821e 0x275609b81609397) (w 0xc7c30381e90ab1 0x15666a2855905fa 0x29ba303c0830775 0x15663b986350ab2)) (q (w 0x274231ac90d1401 0x89602b82250402 0x156c19b83751b51 0xa2c4e8c2631966) (w 0x276c11f8c3693b7 0x7b4147828b044a 0x276e33b883c844b 0x1ff641d81830ff9))) (q (q (w 0x15fc4f1c2470645 0x18bc40049fb8d42 0x3ac4fd4801900a 0x1a92447c28b111e) (w 0xe6c3ef46a5868a 0x14640f388c08fbf 0x2a146bc486990d2 0x160c5108519070e)) (q (w 0x223c13181f3198a 0xa2c13188690516 0xa342424869911e 0x107e20f840c9403) (w 0x13fc447828f1285 0x8944f589d09287 0x223c0f688690516 0x250c16b81c683db))))) (q (q (q (q (w 0x7b627f81ed111e 0x17ac2ea83e714dd 0x40c4a0862b0f1a 0x1dcc02e81610ab2) (w 0x5409d881700c2 0x27ec1cf8b0b01de 0x1c131824f063e 0x7b4105828b111e)) (q (w 0x2cdc20f862a80bb 0x21a458e89d0844b 0xe1c51045d58516 0x223c0e385d4902f) (w 0x27ea02ec05d05ae 0x7b4105805d002a 0x28a44ba405d8516 0x1a820e3c66503e6))) (q (q (w 0x7bc47041ed975a 0x199450380008517 0x178c2508ad285af 0x90411745d592b2) (w 0x244430a82b50646 0x21a63328c64856b 0x19941df85bb0e0d 0x225431988f4911f)) (q (w 0x544f186a09287 0x4215bc2b5056e 0x60c401495993ba 0x443398959002a) (w 0x4615b82b509fe 0xad62268cc30c4d 0x310215bc5170f7d 0x6f42cf8c3b17f2)))) (q (q (q (w 0x119c06a8312889b 0x25d608d816292b3 0xa5a4e8c5330ab5 0x8c37c405d80ba) (w 0x277623289228df3 0x278e2cf81bf0c79 0x170a02ec05d0525 0x26a2e1c9230a82)) (q (w 0x2ba41fa833b0066 0x13341cf403394d2 0x27ee5ba83ba9247 0x204441781790fa1) (w 0x14044e040198032 0x2576280895c9383 0x1752503c5011475 0xad414645d585ae))) (q (q (w 0x282e3398704856b 0x1daa145cc6f0515 0xa34382476b866e 0x7760cf81dc8e0b) (w 0x23e216cc2d909e5 0x165c29844f383fa 0xf4e33883d28a63 0x4c23bbc32b0eed)) (q (w 0x19dc2b141318656 0x48631881208657 0x246a2b1c6750eb1 0x183c50546758cd2) (w 0x1ad633886b48eb3 0x19322e4c6690b91 0x3c43d6464d8cde 0x19a61be890681e3)))))) (q (q (q (q (q (w 0x1b62337ca391055 0x4437847ad8022 0x27c2008c7ad13fa 0x210441e883b0f76) (w 0xdac4e846f1906a 0x23e631987188f5b 0x225c47d88d511de 0x46405801091ab)) (q (w 0x16a2405c0831085 0x2302347c3450d1e 0x356457081f718ee 0x16c2568c109237) (w 0x15d449d842702c6 0x80c0fb890d0cce 0xc3410281fd0b76 0xc3648d862b0022))) (q (q (w 0xc3456e85190551 0x18d2186c5951ab2 0x9b44e483ad0b2a 0x35640fe830d0602) (w 0x7dc5274301840a 0x8140fe85990b76 0x179c0438c92861b 0x16ec186841b07b6)) (q (w 0x7f42cc85b70c42 0x1da461b81bb040a 0xc360fe830103ee 0x18ac30088570115) (w 0x30dc18689630376 0x16642dd81f70ed2 0x23fc0fe82050602 0x8140fb8d590602)))) (q (q (q (w 0x149c33f8cfa8377 0x17bc3014301921e 0xa24333821f132a 0x230428c83fb0bce) (w 0x7dc19c83370572 0x16542db86231ab2 0xc360dd820503fa 0x16542db8c6b01e5)) (q (w 0x72e0e585e687b7 0x304400389cb07b5 0x80c2ca857518fa 0xc3400881bb0572) (w 0x6ee0fb820503fa 0x28b44eb8201184d 0x20fc00681bd03e2 0x145c201844b0cd6))) (q (q (w 0x3142186c6651556 0x30c411143db838e 0x7d42dd43fb945a 0x106e60285850dce) (w 0x28a4111816906c9 0x8140fd8ba5145a 0x10b416b82070402 0x140439183f70bc6)) (q (w 0x62a1b2c6650672 0x18c4443418b82ca 0x201437d8886884f 0x72435e45ef9202) (w 0x51c026816a8d7b 0x8ac0b246fb8296 0x15fc3c486148457 0x112c1868bdc8ed3))))) (q (q (q (q (w 0xd943328b2f0c1a 0x1994261430d84c6 0x1c6c18644c38676 0x178c3108456861b) (w 0xc3443284c28e37 0x1a82186c3650cca 0x185417f816b00ce 0x99c1b280cb05ae)) (q (w 0xc36186866b002a 0x199451481e9126d 0xc36280830d1516 0x15fa261c1630c29) (w 0x7d40fb8015063a 0x1794311886303ca 0x14dc1b288650676 0x179633285e90896))) (q (q (w 0x30d42c581330cb9 0x62a2f2c2d70bca 0x7ac4eb866b840a 0x341b280cb1452) (w 0x14f40de80150382 0x112c20182690022 0x199416b830d0bca 0xb5c2c581b68897)) (q (w 0x188c2278296836f 0x113e33285390a7a 0x14f622385330c59 0xa2429e871b0a6d) (w 0x178c332844f051e 0xa240db860c8513 0x112c2f185e506ca 0x17fc20d8c4e836f)))) (q (q (q (w 0x1404332863d0676 0xa2622585e306ca 0x241448c450385 0xc3422581b7179e) (w 0x70c0f289368513 0x5a41cf41c38a02 0xe840fa81f7063a 0x14e431185c5126e)) (q (w 0x2cbc432833b0386 0x2c3df80b50512 0x178c0db8bcf0012 0x199418685e50896) (w 0x5a61b282d70a02 0xc745d28a2d01e5 0x81410081fb040e 0x156c19a83790e46))) (q (q (w 0x188c0b485010cca 0x79438f41b781ee 0xa260fa8c308387 0xa22147c6650385) (w 0x5a60b4828f0cca 0x246c280cb0985 0x541b282d70a02 0xec04f86a08513)) (q (w 0x1c8c19a82890122 0x7ac0fc81fb0dce 0x5433281e903ea 0xc8444c403b8a02) (w 0x15cc6188859040a 0x5a400a803b180a 0x1da201dc665036e 0xcc41ed8169802a)))))))) (q (q (q (q (q (q (w 0xd94280803b0c1a 0x71c0f48ba48077 0x7ac0a5818a836f 0x32c00882d703ee) (w 0xec51a81b7002a 0x19aa0c5c50106ca 0x62c5d285731452 0x140433280150196)) (q (w 0x4451a836505ae 0xfec5d2403b8076 0x1404332803b03ca 0x140420d8a048077) (w 0x52a01dc6650076 0x9bc371418b80a6 0x71e00a86a0836f 0x21020fdc167073d))) (q (q (w 0x253443842898cde 0x1994280848a861b 0x30142c4870a86cb 0x199401d82d706ca) (w 0x5146bf86bc8077 0xd9611e8b0a828b 0x5a43328c2b046e 0x11ec5cb416984c6)) (q (w 0xe2c19a833914e6 0x145c39f814500b6 0x1994615872903fe 0x177413182670a02) (w 0x5a416f82d70076 0xe845cb8c9c828b 0x18ac42c84731aa2 0x8de2808665057a)))) (q (q (q (w 0x16ec2ba804d1821 0xe8612485870412 0xf422484470059 0xcd45d68a73011a) (w 0x16c1c58c9d001a 0xedc00a82df0a02 0x145c0e282370742 0x98c13385010cca)) (q (w 0x51400a816905be 0x7a416b803b0bba 0xbe417f839e805b 0xb6a016c02d007b) (w 0xb601681e9007a 0x2ce201ec4250c19 0xa3a0a2c44108ea 0x24440e341698a2e))) (q (q (w 0x5a400a41c5975a 0x71411782470c2a 0xeb20e3c0110076 0x5a211bcd27040a) (w 0x71c01d801506ca 0x2bda0b4c1c70afe 0xcbc3068145066e 0x3bc20182650bce)) (q (w 0x71c0b4857f0a2e 0x8f44e641458076 0xcbe0e38b0a851f 0x8f41478c69043d) (w 0x540f28265065e 0x5a40e3857f0cca 0x341478b0a865f 0x541978b61028a))))) (q (q (q (q (w 0x5160e381690afe 0x22c06281070b21 0x291446c89cb001a 0x197414a8b6103fa) (w 0x162c2ee85db028e 0x51458a895314ae 0x5a42bf801501de 0x1404332802d038e)) (q (w 0x2612016c03b05ae 0x1a448f403b81d2 0x51e48f85a0828b 0x13b20b4c2911079) (w 0x3120e3c5eb05ca 0xbcc44e40c581d2 0x2842148c2e9101e 0xa562f881b1084e))) (q (q (w 0x59216bc683106d 0xd1411a42e98df6 0x12d45fd84b885e7 0x11b446986ec865f) (w 0x266c1c743a188d6 0x38441d43b7850e 0x18dc44143db90fe 0x24844bb43fb90e2)) (q (w 0x135c3858a208837 0x106c212c3850b12 0x16ba20dc5af0ab2 0x10942d74427933e) (w 0x544c144258ab2 0x30943fc44418956 0x203a223c1870312 0x111c31b888912be)))) (q (q (q (w 0x6240c1817d0fd2 0x110622084ab0b5e 0x16bc2ac858b1605 0x119c3f44447884a) (w 0x1d4c1fd82af0572 0x1b6c54489d90362 0xdf42538451005e 0x2c543158a210976)) (q (w 0x106c2ac866112ca 0xf242d7858b0882 0x6160c284aa8893 0xc1c1018033022a) (w 0x100432e800d03fa 0x2a243ea875b094e 0xe2413683fb0362 0x15643308a2106fa))) (q (q (w 0x23c429f8981084e 0x311427f858b0c22 0x25da019c5190b5e 0x4560f5875f09a6) (w 0x1b403a809f0f85 0xfec008839e813f 0xbc04f868f0362 0xcc0fa81f9022a)) (q (w 0xf2427f84490c46 0x14644788611188a 0x15541b8836b06f2 0x106c2d7853f088e) (w 0x26042208427084a 0x198406a89bc805f 0x27e31b80d08067 0x25da068c4270ee6)))))) (q (q (q (q (q (w 0xbc20d80d112ce 0x222431b88ac805f 0x300442b818481a3 0x160c0688b03066e) (w 0x109c0178cc30b2a 0xbe2ac85af084a 0x22c208acb77110d 0x24844b341858c66)) (q (w 0x108c486858e83d7 0xbc300827a83f3 0xdae2ce84fe84f7 0xfee3a081930725) (w 0x26ec5cd86391032 0xfea20dc02f0bfe 0x106c407802f0bfe 0x20721fdc9bb1736))) (q (q (w 0xaba20dc8a90326 0x2fcc01743498692 0xc2c2c881908883 0xfec23f836f06ee) (w 0x164400c41918882 0xc2c4ef837906e2 0xbc1fd8191060e 0x18cc3f741918882)) (q (w 0xd24450436f900a 0xabc0cb8a530e2e 0x5220cbc4670cc2 0x1d4c4d0831301a6) (w 0x119c274819701a7 0xcdc19a86d90976 0x134466d87d50cfe 0x6441b7802f0aaa)))) (q (q (q (w 0x341c48576832f 0x294075820103ea 0x26945858067022e 0x3ae00885270a22) (w 0xc4c28585a91811 0x1cac39d8117019e 0x134451380eb0ede 0x13fc27480110faa)) (q (w 0x14fc19b83350efa 0x19fc4a1837906ea 0x134466d87d506e2 0x65c01785550322) (w 0x9bc449868681d7 0xe3c0cf82cd015e 0x1cec10b8175050e 0x74c4d686ad0dde))) (q (q (w 0x14ac6b787710ede 0x3840d88a2714e2 0x18cc44940af8292 0x2bc465419791da) (w 0x1f5433f80eb022a 0x14fc2aa8cdb1286 0x644268802f0b82 0x145c2938942815f)) (q (w 0x97445540eb8a22 0x1f5423b899084bb 0xbc19e891d0cfe 0x288c446437589a2) (w 0xde6057862c86ef 0x35401983c911a9 0x11dc644836f0faa 0x19841bc845d08fe))))) (q (q (q (q (w 0xdd436c84bb005e 0xce0c88377015e 0xd241b780d30fa9 0x198422e847f08ee) (w 0x1b6425d862d0022 0x4541bb80af06ea 0x22c2019c1910066 0x18cc41289870326)) (q (w 0x64401984d10f7a 0x203c0be8148815f 0x64426880af0f7a 0xaec1b740af8066) (w 0x64c0c688b101a7 0x13443de8825015e 0x52206ac1910c66 0xaec08ac36f0306))) (q (q (w 0x64c48488b08327 0x64406a80330c66 0x60c06988888067 0x2bc0a480d38312) (w 0x262a019c1910066 0x13a40c387cf175a 0x2be0a48335066e 0x7206ac18306dd)) (q (w 0x13440a480af0f7a 0x79439f871e803b 0x2be33280150572 0x19942c58a0918a9) (w 0x64e0178033003a 0x7f41a4c71f0029 0xe7433288f70572 0x159462a85170ade)))) (q (q (q (w 0x64c01985ff0baa 0x2b7a1b7c02f003a 0xc1c27182bd0376 0x17fc24185170616) (w 0x108c5ff84e28377 0x159462a836f0376 0x17540c984a3073a 0xcc016801d0bfe)) (q (w 0x64408a401d805e 0x248426c835c8327 0x7431981930377 0x35215ec19109a2) (w 0x2aac15e862b015e 0x52425184a1005e 0x3560c8803309a2 0x35606a855704f5))) (q (q (w 0x12741578b1b0e39 0x1dbc1e187530e56 0xf2428880eb0602 0x14fc06a8d870f96) (w 0x250c33f80af0c5a 0x199425d86610a9e 0x65c31c802d0faa 0x128c00e8633117e)) (w 0x64401984d106ee 0x64c0dd8193005e 0x74319819109a2 0x3b))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605495619799),(2,14794586003383372562438),(8,1581239),(10,14966702233),(12,12886179984),(14,136904030240891),(20,122407096840672632358789126),(21,69521425977625283500105928),(22,16309280983),(23,136905439527035),(26,7969898747490334834823),(29,7932928700348475007112),(30,138555110105305),(39,1135043461780512846),(46,1121499123901980838),(56,4787193425973211725245750300614796),(57,9664061455),(70,11678122127),(71,9335146994218279608473),(74,38689869442725882091987023),(75,14026924169),(79,864793393506508915),(85,119857237147679),(89,990895282651816076),(97,133055068422323),(98,64987511238522682488291475),(104,1089976675423182912),(105,76171513952041589134540831),(120,8486502191233452327059),(121,864787895008985224),(123,1121530463943147702),(138,138550948593787),(142,981870484633411611),(144,8965694149300729634845),(152,2332724718724998253256490438705158),(153,129757540507837),(154,12953542801),(162,8006855288231761682573),(163,7933018772341022417032),(164,138550948356126),(167,76171514204273961841918163),(169,14832328853),(174,999917328266371207),(180,131948911910927),(185,174245343079359018887799839951105105870879),(186,1288046537603203086),(194,1135012667468546107),(197,981886983751221391),(199,7932924208295196278922),(202,34458075482580940895879186),(204,1179713),(210,1819509228529057826),(217,74962256289212361784475776),(218,8486322008206566809616),(219,282270278373169389826809610246),(220,10847144907794660253702),(225,1071983167366627503),(226,14966857885),(227,134702859001947),(229,9003105598140916899991),(231,130857051963579),(235,16980123832),(238,3689583027214187036682),(239,163831125205002),(241,8965941876972687024262),(245,1121523864255864985),(246,12953297048),(252,8892402627797499715784),(253,990897483755503756),(264,11142342363015744405542),(272,792729753094504590),(274,9187568539678109270162),(277,120956816408724),(279,1278096),(281,13577348635934461386769),(282,1540279456911474758),(283,139104933011676),(284,4722915972607826870298),(299,12765696388745191309338),(302,131954280898624),(303,102264245534751),(310,8929260061856649109678),(319,1504253408134668358),(324,1116998272918429726),(325,15168135343),(326,1572993),(327,11745239179),(328,1135009371148263485),(330,76170813119880326979903527),(332,12765696388745191374874),(337,12765696388745191374922),(340,16175087803),(343,1585337443753328720),(344,124259512213643),(346,16174293070),(347,133606166192275),(354,91276150149420264703877134),(355,93693927983656080322551830),(363,138553095839774),(364,71937986173611153112129687),(372,66498963705999737037684882),(376,6936818045460960985222),(377,12618036865563303231567),(390,9150449853955188408377),(393,1540279456911376406),(396,1135026962529476624),(402,16175030487),(405,37783433413508831071895631),(407,73148203427459771806204050),(408,1099011914909302966),(409,864793391426134080),(420,71939572773747126563061913),(421,16913399937),(424,111829881506892948957519927),(426,8523413698179507732623),(430,16912711804),(431,19084645202558914143219784659779216488306733817225387635441698),(434,12886352047),(436,8191349782456284315798),(437,1957934),(441,102258474082319),(445,7969930299079226622057),(449,1071967774539333786),(455,1540278906820018198),(457,981890284366291008),(458,999920078253432971),(459,4237315833064344092731978464436526119039598658),(463,1573020),(464,4237311749011205341691789795334883080027832354),(469,1540279456911474710),(470,1139547611231781084),(472,12765696388194831515674),(473,1504246261309063182),(474,471007626116469870107112967513624864309270),(475,26297162157928486757777430),(476,1504246261309030414),(477,1504245711217672206),(478,563016481593032760),(481,108505815185859775874834502),(487,1657393389933232205),(489,4501550551669362262064),(491,139103187984561),(493,1035927976699158551),(495,16174817437),(497,792719855811936392),(503,7505328437694192634765444486185044),(504,12953542810),(505,846853145309220564801958363154),(515,599232500440088166436014022856),(516,16913465473),(520,12617964804669589348383),(525,126456723374182),(527,1103514964244193426),(530,133054665801851),(531,133053390495867),(532,4722915952814201389078),(533,299616552525258930575983132742),(535,73752592536779443454320793),(539,8701861847966236941350088009269262),(540,4722915988552423243832),(541,28992077946),(542,28186771578),(543,27918336122),(550,1040455773099319471),(567,1094495120471548039),(568,2434136767347830231678982132613144),(574,11585406552635603378226),(576,1139547061341593814),(578,28723642490),(580,8191327264457341984921),(582,297135834935421606908727148568),(583,828762948696744074),(584,4575283473772280610882),(587,4722884429816101527578),(588,28455207034),(589,58035412769258448464633883),(591,8296332496021207130562548075782162),(594,8523395679932774531207),(597,133053390217246),(610,130853628944526),(612,8929066404872709161106),(614,9335052420824926757018),(616,138553096355963),(617,118207768879242),(626,38690127751168515153149978),(627,235304079220827),(629,222109201014823),(630,68727262109756),(631,12322888959833657434129),(632,1585333595462557769),(633,1139547607473242289),(634,55497297287835200326191574136708972610),(635,57491443542417847953778846112267059206),(636,302092128416821739677337042970),(637,3813882065134531181969828853543102339344777250),(638,12617969311018801094687),(639,1425454),(642,11143175525098584399910),(646,12483526714),(647,227057742012475),(649,23757373539),(650,23757471843),(658,133606166577322),(664,72846377854976078946623658),(666,16912613500),(675,562165413741641321675455296180960576946210),(676,12886425658),(679,133606636576970),(684,16242131067),(686,9150670557826466250928),(688,562985691509047338),(689,1042418959786412277015595376678),(692,1179726),(693,869297544366366874),(694,4722915985803577147474),(703,1573016),(704,119859250683934),(710,133054665932987),(712,114361894051976),(713,9187564047073665482945),(720,7969961800084342595720),(722,129755929501866),(724,12322888959833724805134),(727,138554706968699),(729,7674638264415126954119),(730,9187343341550905589814),(734,108202698242195238399959087),(735,4501550553319300980824),(737,7627072413220089994872765557702694),(740,563016481593196636),(741,93696068076206599713513494),(744,119856431841311),(751,4722915955013493080090),(759,113648325319781065383968884),(760,1135033564565299302),(763,126039482375444899532595231),(764,297140974714950986839901093940),(765,13872496536164938293303),(766,503638508551674704137137611096170661478434),(769,14965801007),(771,12322780866295170981919),(773,106115422724235),(778,1278104),(786,233104854622267),(787,16912490574),(788,73449327915563028171980858),(794,1085498366912831664),(798,1071983720075436198),(799,8191327264457543311495),(801,8458366497383761163934009743867930),(803,7708187196958725082319566899216464),(806,563009333223759931),(807,63475173277808086433841299),(808,237503102476379),(809,9335147008512400974026),(810,100953866267494516076961806),(817,38690127697123120131727374),(820,1504313883555913798),(826,511845831598309714870363812961930837426223),(828,13577312604387052888111),(829,11437499272096353927190),(830,14351864145614343323654),(832,14499438098204019736582),(834,1747451634491129890),(835,282280554242613596177530372114),(836,14942159955973048975366),(837,15089733908562725388294),(838,1842027226665910306),(839,31435871731116696058249230),(840,1616823056242884630),(841,3514655),(842,3547451),(843,15436611686),(844,255041945181199821217651351566),(846,13208332681419566997542),(848,1245328),(849,8855473083357954695207),(850,103367400792108542871592982),(853,8486502191785355919560),(854,3547423),(856,3318049),(857,9298276032309361516649),(858,4501550551669362327608),(859,14020088513050675347485),(860,14315123807345938333762),(861,76171477310785256679997496),(864,4722915988551617937464),(865,38690127629586719383674911),(866,3186987),(867,139104395690160),(868,188030850195478),(870,3383599),(873,38690127697123120064577550),(875,316946806048744545341571121166),(876,1974494),(877,12322934004626561294410),(878,11437526296992653131814),(879,119859653853307),(880,16980123824),(882,549501283120906270),(883,1071986468854644945),(884,16624574905800796888285198),(887,3547447),(888,108208011521560239841525790),(890,8191327264454456033427),(891,3416379),(892,1094477526070321287),(894,3350845),(895,1121528814340046993),(897,3547457),(898,9150621010532909899910),(899,16106790942),(900,1616822506151526422),(902,12765561280206010277919),(903,73148535482366097423524041),(904,869292045398917268),(905,846779546028187787),(906,14942313105852063088706),(907,106115221397649),(908,38690127697141264691093526),(911,8781686107067412504746),(912,31131869222130632009891854),(913,1071986468854644940),(914,869297544769175709),(917,3514703),(919,3187027),(920,26297162157915291007500302),(922,16107700336),(923,132503701790865),(925,3514711),(927,15973564593),(928,16980541633),(929,3416411),(930,8929224050653896237191),(931,119859250683982),(932,3514715),(933,8117274542246028517515),(934,100953866267447237009530894),(935,127005338419345),(936,1094495120403964043),(938,3121505),(939,12322785372643577421855),(940,1035949972367917177),(941,8597218688323234226386),(942,73148203427459771806474379),(944,8744747586220979339412),(945,1914087023150120998),(949,1035949974918717653),(950,132506319544525),(953,1982578),(954,8043618171433854951451),(955,2028471242300489109506482273075206),(956,259997633756860199762070355992),(958,1818799),(961,11142090152090762821673),(962,111829918476942290041921591),(963,247607957310063223078670909446),(965,126453501706271),(966,3416435),(967,3449203),(969,38689869388676088554110990),(970,1121528813870252208),(971,122406174417886809864421391),(972,121510599155912),(973,33798608175557174692179405292448497319086209163298),(974,96718788444595699669467183),(976,133606502359242),(977,126455515504777),(978,1067474068503216268),(981,136905372786896),(982,131957033328807),(984,11142698173774585741350),(985,4828285576670432177931104467669742351640838158),(986,549505681167409232),(987,986394433817034909),(988,4722915939068359655438),(989,126449676247070),(990,121510733349021),(991,133605830647955),(992,2535600816102142132265419658395682),(994,547222695745580433061920735368),(997,15973761226),(1001,2312420019852856447709170228224006),(1002,1753174),(1007,133054934393002),(1010,12953551019),(1013,15503081502),(1014,1071953480082743435),(1018,4462667441652123926058495919726737),(1019,981886983012835344),(1021,138548935098393),(1022,15436284006),(1024,1135040157205880856),(1029,1134975281120272399),(1035,1090000865954447499),(1040,1071959527396614283),(1058,8929061901822569136274),(1059,4722884447410435317786),(1067,132505379938449),(1068,136903762043084),(1071,16912449561),(1072,24764219514),(1075,1932092074401251350),(1076,122607359090854),(1077,1585335794150318160),(1078,66498926812511039862808716),(1079,136355549880537),(1083,616563963369134864528970277043),(1084,4722915985803577016370),(1085,124259780763823),(1086,10551893420373029634070),(1090,8892253978219175354504),(1093,8117274542246364078220),(1095,1062972119417757726),(1096,869297543829495962),(1115,133606166372522),(1131,15532703509397612847191),(1136,129757540114602),(1148,316950432789345951321319497750),(1150,1080983769819603056),(1153,200119438647372),(1154,1504246261309063238),(1155,1504264403250921542),(1157,196819561537571),(1158,14832836817),(1160,12953444509),(1161,1135039055748030576),(1162,1135043453794582643),(1163,16175087805),(1164,3449209),(1166,133606233923782),(1167,119311441690777),(1168,136903761952921),(1169,9335052420824927043738),(1170,8486484160886587252763),(1171,8191345281055344517277),(1172,1504313881341321230),(1173,465522895143708307142464802077541291606022),(1174,549501283120906319),(1175,316949223900487379383126261798),(1176,136902151110809),(1177,131951059673118),(1178,3481959),(1180,3088695),(1181,119311240405195),(1182,9298280542513307295960),(1183,13023977843319485694008),(1184,27918860410),(1185,1135033562417815654),(1186,102816082608270),(1187,11142297321521979711530),(1188,828762948495417479),(1189,76171514204273961841959128),(1191,4722915952264109932566),(1192,1292558934397468686),(1194,770184260119650354),(1195,1094477525801844870),(1196,1540278906014588953),(1197,999917328803635350),(1198,1094495670428688586),(1200,1121502422637977753),(1203,1121523865061171353),(1204,1121523864993988761),(1205,923349533773119624),(1206,1035947773545898086),(1207,851266649557827642),(1208,3514721),(1209,3481935),(1210,990878239617548315),(1212,3449143),(1213,8117553798961654112390),(1214,120407060603014),(1215,7674710322558048206879),(1219,1581240),(1220,119857236893723),(1222,8966117539901095518355),(1223,16980345025),(1224,1094495120471548102),(1225,3481903),(1227,1697887849535553558),(1228,16980123793),(1230,3449175),(1232,3383639),(1233,9334759651111194468489),(1234,1094498968963309715),(1235,1292563332980850710),(1236,1616854393935183942),(1237,100615582834826),(1238,3547439),(1239,26599578134329822517215302),(1240,8154379716068944035988),(1241,1071962825931473035),(1242,12953551023),(1243,16980123823),(1244,1040432131183337622),(1245,139103053766856),(1247,3416445),(1248,986407080079843475),(1249,12322934004626561294350),(1250,14020088512500852293692),(1251,71938023085116998112632966),(1252,1139547611231617208),(1254,96768768483467),(1255,1071959527463968934),(1257,109411071762566),(1258,6936818031166705787020),(1259,133606502359210),(1260,3383631),(1261,16107184158),(1262,13872496542763753201751),(1264,16643981377),(1265,1040455772226838663),(1266,2941271),(1267,16980517057),(1268,1035945574924869696),(1269,1040432130981970062),(1270,16107044929),(1271,16644571256),(1272,13208413754460270542886),(1273,8080597228530393317516),(1274,999917329071677587),(1275,9150670558927857172656),(1276,1035930179346415643),(1277,827011049743176359737815162894),(1278,16644964481),(1279,599232500440088165882096926854),(1280,28724166778),(1281,3481969),(1283,990912328974688403),(1284,15973564605),(1286,792727552393306248),(1287,3383667),(1288,8486484158686758821927),(1289,8191322758108935299207),(1290,121510666264714),(1291,2028448957264014187361744988487686),(1293,13208332681418425950255),(1294,1135043453391888414),(1295,1089974476467519658),(1296,133056746307754),(1299,1135009368933523471),(1302,130857051480203),(1304,13651694121256531943474),(1305,12359895052267089952816),(1307,128108541304966),(1310,8191340775256492564627),(1311,136355885498585),(1312,67103316034431699526033555),(1314,130854568714382),(1315,9335169527061367455956),(1317,139102986543292),(1321,16107307089),(1322,623997044361407791259945992392),(1325,106115489980561),(1326,16175128798),(1327,65289816381322892860866696),(1328,1094495120404332698),(1329,3449191),(1330,129757540073547),(1332,999917878961627271),(1335,14631305306),(1339,869281050081263756),(1340,869281050081263755),(1341,1116998823077920920),(1343,1094477526070509718),(1346,139104395927756),(1349,12550815898),(1350,12214255633),(1351,8966117539351138853014),(1355,999917328870744214),(1356,999919527894032538),(1358,133056142303399),(1362,13208413754460270772294),(1363,2028466290842674116885172300431366),(1371,2028466291749516060052333485178886),(1372,138551351017503),(1373,16913006716),(1374,138548129792031),(1375,8597119583838369095820),(1376,11437526317883373985814),(1383,999917324843294791),(1387,74962256325246109491986630),(1388,61057026490673648194666635),(1389,132504104689848),(1393,1657386792527921231),(1395,1094477526070411403),(1396,999917878962176135),(1401,6936782002369686823057),(1402,1540278906819895321),(1408,15052993570294320398402),(1412,8191340768109532520602),(1413,1573008),(1416,11437373169657520209951),(1420,117570471175457090184601610),(1422,1892574),(1423,12953550993),(1424,614085362801592058547415859383),(1428,134702188167317),(1429,133604756594787),(1432,1121529913046376658),(1435,1089990971155439762),(1438,74962256325246109492125894),(1440,15200693644017212915800),(1443,8523395679382683172999),(1445,111225898316026437949849648),(1447,12953550905),(1448,11437373169657520111641),(1452,71939166783244619765596315),(1454,9150679567226287751366),(1457,12214345782),(1459,102816284008602),(1460,968358042658816138),(1464,12953542832),(1465,16174817467),(1472,999917328870269063),(1474,123615100291544634567647238),(1477,122407096840658888262115334),(1478,139104060407965),(1479,138553095594014),(1480,100067437764751),(1484,103366643802266),(1485,139103053611165),(1486,133606166700245),(1489,1504264403250921486),(1492,1085498367919333552),(1493,73148203422957272563351750),(1494,12953297041),(1495,13577668391508340703279),(1497,132504104698001),(1503,8929066404873044705419),(1505,8191327264457341853834),(1508,8523382168583801094294),(1512,8486502191235264069775),(1513,8486502191235264069766),(1514,1094498968963571890),(1515,73450582456316567458594962),(1516,138548935098399),(1517,1040432681274695830),(1520,7969822188495894134931),(1521,599232499111764944048062873734),(1524,1346631267655155746),(1527,11437499272096421175334),(1530,1594328697606103079),(1531,16175087818),(1535,139104933011613),(1537,1139547611231699126),(1540,1572942),(1542,27381350499),(1543,9298280542513844240568),(1545,7674768869354344947848),(1546,105562780467231),(1550,101167351849095),(1553,105557411618831),(1555,6715407572583371096198),(1558,995415378779332754),(1564,8191340768108727459987),(1565,8781690634858845749382),(1566,1094505566838505638),(1567,8486466149785069477952),(1568,130853629116558),(1569,139104194674875),(1570,16980394159),(1571,138548934844507),(1573,73450730043779953600913542),(1575,9150666055327894225062),(1577,127558852591782),(1578,1139547611231781052),(1579,819711762869313590),(1580,2028466291749516073564784185065478),(1581,8781690634856295686279),(1583,96217066512527),(1586,130853696299174),(1590,103366643810479),(1592,16175087791),(1596,7969898747490334834833),(1597,1121528814205984944),(1598,132506990543024),(1601,8191345281055680061597),(1604,133606166700233),(1610,111830139842387969061904471),(1611,138554908754131),(1615,113643749955257346237980728),(1617,8191345281055143190685),(1619,1094478076094898346),(1621,136903225057464),(1624,563016481593065532),(1626,4192710258614144095408718211193115768867061794),(1627,11437499272096421175318),(1628,132507124957377),(1631,103366643802259),(1632,1035927975088218151),(1633,139104932995265),(1638,999917878962176023),(1640,2744631),(1644,1094495120403939478),(1646,1094495120404390089),(1648,11437373169657520111647),(1653,11437247068317056942099),(1659,14942425704639981224002),(1660,1139531114798768285),(1661,27717009530),(1662,15053106169082238533698),(1665,837770698042949747),(1666,10847144907794660253719),(1667,15089981642828732096546),(1668,11585325462549315379253),(1673,117570471193471488694116358),(1682,27381252195),(1684,13872496542763753201720),(1692,67133518580785546534585805729180221474),(1695,1085481869942857870),(1699,102816081567759),(1705,108202661326189092844003375),(1706,130857051857066),(1708,136905372786877),(1712,222105241477130),(1713,128102769434758),(1715,1071959527396614286),(1721,139104395952285),(1726,990895282651873425),(1730,119859250946183),(1733,1139531662541144209),(1735,918844285683703957),(1738,16980222109),(1739,986374640459923590),(1741,166029410197518),(1744,7674552679528794251400),(1746,16980336797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570227 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaec06981890309 0xd7438b87e28067 0x1c5c3e740af9162 0x2bc3198889101e) (w 0xcc0be8189030e 0x3382019c1150292 0x18cc41240af99a2 0x1c2429440d3901e)) (q (w 0x7411b803281ab 0x1a64477401d805e 0x315c1ed402f9192 0x1eec1d5823509fa) (w 0x18e44714033846a 0x2282075c01d1136 0x22a4458888911f2 0x16542dc4115851a))) (q (q (w 0x64e11e8c6c8323 0x65e1cf824116e1 0x64a0ddc0c713a9 0xf8a0c9c19705fe) (w 0x252a0cbc0890062 0x7e62a8859703f2 0xae422c8533052d 0x2d2c457427b81de)) (q (w 0xaf614688ab1152 0xc0624c89730775 0x10da08ec11d0ee9 0x15c1d7436f8d26) (w 0x16ec298857286eb 0x21bbc6650b6e 0xb4625437994c2 0x1ec36943db8012)))) (q (q (q (w 0x36c67543fb83b6 0x7540e685288847 0xfdc23a8454886f 0x2f0c31e4441805a) (w 0x145c016834d1912 0x19941a444478b36 0x112639583ba8693 0xc061468c3f0601)) (q (w 0x2222225c59b1879 0x4ac6b04185830a 0x1b4c3dc81291716 0x93c4f483b68253) (w 0x46c24a849b05c2 0x1be443980e10c62 0xc0ef444f9146 0x74c34286870d8a))) (q (q (w 0xa1c142821504de 0x1a9c35489791326 0x1b40ec844f02ea 0x18e442588a70b82) (w 0x6c4451882f01c2 0x112c45486f910e6 0x1f4a001c023004a 0x1a4c142817504de)) (q (w 0x1c8436886d512f2 0x38400181b1042e 0xe4c31c86f910e6 0x3c44f85c100da) (w 0x22a445188a5105e 0xe01180250896 0x5d4439812b0c51 0x1ab4425889f0252))))) (q (q (q (q (w 0x652094c28d0876 0xb4c10b82d50356 0xf14285892a832b 0x27a418085a906fe) (w 0x4ac0ca81db1142 0x3644398a7f1112 0x1cac39d812901c2 0x10ec24289ad0d2a)) (q (w 0x170403684ff0006 0x3c42588a7051a 0x228c452882f0042 0x8c012844b1152) (w 0x6560448c148007 0x20ba001c82f0006 0x5b40944195832a 0xb4e452849b0c62))) (q (q (w 0x5162bf814503f5 0x46c08f881105a6 0x2294417800f00da 0x13fc016802108b2) (w 0xc0008195011a 0x8c012844b1152 0xb4e114897e823f 0x8e216ac3031495)) (q (w 0xb5445886310982 0x47c1cf857f123e 0x8422c88a5051a 0x940168b8107ba) (w 0x2a9a08fc0030002 0x12f41d883b90682 0x2a43a1872b0a12 0x10fc24281290472)))) (q (q (q (w 0xe7c0a282e50bbe 0x22a442588a7051a 0xe4c6c2882f0256 0x234000811f1112) (w 0x2294007806d1142 0x2e041ee802108b2 0x942258003005a 0xe0ca84ff0046)) (q (w 0x47e28083ff1701 0x1ab44b989fb02e9 0x4a6189873d0e72 0x7412e84811161) (w 0x25cc24285a90c66 0x228c14687390e76 0x2a920a2c8891142 0x2a1445589dd1656))) (q (q (w 0x1e9c3b788af1162 0xc041b789210c66 0xf74258837d070a 0x29fc444814505e6) (w 0x4a4070816d10e6 0x228445488a308ba 0x162c32e412993d2 0xbcc1ee84b302a2)) (q (w 0x2ffc457414588ca 0xf742084145828a 0x228c37c8c8310e6 0x142c1794151823e) (w 0x12c42d483dd032b 0xc04242837d0e56 0x22c40a888890c66 0x22a4451828d028a)))))) (q (q (q (q (q (w 0x4444f488a1073e 0x2c2c04480150252 0xc08f857f105e 0x8c00d80250896) (w 0x612094c06d0042 0xdf425886531946 0x12142d483bb04ba 0x4a439c873b12e6)) (q (w 0xe7c45488a3051a 0x22400a89e91142 0xc08f857f1616 0x1b401180250896) (w 0xedc02481b68253 0x6c41ee817519c2 0x4fc43984b901c2 0x18cc1be88890df2))) (q (q (w 0x1bbc4b984850776 0x1cf439c873b0d5a 0x227c14685c100da 0x3e08f88a3001e) (w 0x38408b85b5115d 0xbcc1c7845d08ca 0x974125897e828b 0x12e42d48157077e)) (q (w 0xc04242837d0e56 0xa3453f88890c66 0x22c445088a91146 0xa6c057415189b6) (w 0x117428581170b52 0x21cc07081b10626 0x3c0a283dd02a2 0x5409484db1162)))) (q (q (q (w 0x22445089e909fe 0x228c585839f0afe 0x22a44178003023e 0x8c00d80250896) (w 0x365a007c06d0042 0x255c5b340af80a6 0xc0404883330253 0x22c4450800f00da)) (q (w 0x12e41be8057099a 0x8520a2c00f015e 0x16a40d883bf05a6 0xdc4d6897309fe) (w 0x15fc39e8739010e 0x1b4070838f1616 0x6542d4404b8096 0x74242872b0e76))) (q (q (w 0x12c439870515ce 0xa3403688a113d2 0x148c218882f001e 0x101400680571612) (w 0x3c057814507ba 0x12e1cf85230862 0x914067863518f1 0x1ef4285825d022a)) (q (w 0x1cac25b85a909b6 0xa34180848506fa 0x45629188a10862 0x4543198da51161) (w 0x4a420280c71112 0x15fc00a8087001a 0x19941cf80af1616 0x12e007806d0096))))) (q (q (q (q (w 0x162c45886330875 0x222414389d70dde 0x99c07081a70436 0x21cc61d8091049e) (w 0x3420289a50bd2 0x22a42cd8517145a 0x3c14684310096 0xadc66c404b905e)) (q (w 0x28b45ea800d0176 0x228c007859b0a2e 0x134c2bf40af8096 0x228c66c8a6100ae) (w 0x2e45e841158096 0x3c08a8053001a 0x12c45183ff0a02 0x159c1c1400f815e))) (q (q (w 0xb42ac404b8f96 0x322419d40af8a02 0x13043da40b9973a 0x21842d641158c62) (w 0x23ac64a88d08253 0x1564290851b11b6 0x8c41e98696828b 0x313a0a8c9ed13c2)) (q (w 0x185c1af4157837e 0x17220c2c2ab055a 0x33ec3a982af0b46 0x9cc34641958c5e) (w 0x9bc69c41b78c92 0x33f467b81b70f82 0x16fc30c81d50a96 0x17b440988091036)))) (q (q (q (w 0x33ec3d7879f098e 0x18bc338843d0f1e 0x44683880c836f 0x33f40c281d59022) (w 0x1dfc3d781b708da 0x204c404881b19f6 0x131c2f6862f0ce2 0x206c14881d4836f)) (q (w 0x208a0eac63b1012 0x144c1f74267877a 0x1e7c64f843d0f1e 0x1ae43b2872f19f6) (w 0x99c232846d19ee 0x311c26384cb036e 0x18ec33888131036 0x6de41185ed0c5e))) (q (q (w 0x15343e082711a71 0x18bc338861b193e 0xb0c17b42678bda 0x99c0c2827303aa) (w 0x15f458087150dfa 0x17243bf87af0f1e 0x206c67d843d1962 0x17b433888131012)) (q (w 0x11b467d879f0c5e 0x18bc411867108d6 0x6545a04185836e 0x19c40db818519f6) (w 0x61641185ed0c5e 0x18aa0dbc02d0ccd 0xfdc30084550396 0x86432a41cb805a))))))) (q (q (q (q (q (q (w 0x1f9444841d580da 0x1bc10b421985f6 0xb945a7406f835e 0x80c55f819084cf) (w 0x136c6514203840a 0xd14232831284e3 0xaae05786668523 0x3661f480d90769)) (q (w 0x87a156c42d0ec1 0xb4e14581ef153a 0x87a16ac73307e5 0xbde2cf81bd047e) (w 0x6f410f81fd05b5 0x5fc3e843018b3e 0x17415c87f1047a 0x1e342e985ed115e))) (q (q (w 0xc04127882f087e 0xa34317828b0a22 0x7bc2cf81bd043e 0x14fc519417f8022) (w 0x941e68c530766 0x8f44e3837d0fa2 0x1b414681fd0e7e 0x228410f8229128a)) (q (w 0xbdc45581bd0b3e 0x62145c01103de 0x2e6404388b10606 0x307416c800d02fe) (w 0x98c3b9828b17b6 0x6f44a2859f04c2 0x660f783010022 0x167c0de873f043d)))) (q (q (q (w 0x7520bfc9eb00ae 0x5fc00641d58a7e 0x2c11e808a82ff 0x6f44f5821f02fe) (w 0x39c2bf408b8b3e 0x26e404581f1001a 0x84620408b8022 0x167c0de89b90116)) (q (w 0x25cc0ea85ac8043 0xf3428784990efe 0x1f4445082290ee6 0x7d445589eb047a) (w 0x344444828d047e 0x3194008885b0032 0x4442d859f037a 0x87c62d81e28033))) (q (q (w 0x22da045c59f037a 0x8428b808b03ea 0x66008885b0032 0x32c2010c12b02e9) (w 0x112c3b9408b85de 0x142c62c890481a3 0xd1438c838f08c6 0x5fe242873b0e56)) (q (w 0x75628384330531 0x78e482850904ad 0x2a9c04083470771 0x142c22f85070546) (w 0x29c0ea423f88c6 0xd14179823f071e 0x12fc1e082ae814f 0x21640e5833a83ab))))) (q (q (q (q (w 0x8fe60187728397 0x1dca130c57b0c99 0x330c3ff426397aa 0xa2e33986771006) (w 0x141c23587c10c8d 0x17b41de861b0a16 0x33ec3d7879f0ea6 0xa2c40242998cda)) (q (w 0x17dc3b9428b8cda 0xbde33b888085b3 0x4419084f314f5 0x61c3f0430185fa) (w 0x24e458843139082 0x61c23287cd0c3a 0x119449f82ae8667 0x17ac18983331266))) (q (q (w 0xb6c4fe8659049e 0xa6c15d82010976 0x2dcc09a898f0fca 0xbf43ea831f0642) (w 0x237a17ec3010022 0x1d401743018cee 0x23d2017c8810fba 0xa2c14640758cda)) (q (w 0x4433688868517 0x19b444e4333851a 0xd7e2f487728683 0x225a1b7c3070519) (w 0x19dc40f43838cee 0x14442e7835e8767 0x91c14643b587ba 0xd2c370828c8783)))) (q (q (q (w 0x24d42de82b4879b 0x4cc36c42b58dd6 0x9242c38519063a 0x1544311833b0c02) (w 0xa32099c28d0aae 0x4cc1f7c5951972 0xe6c504831c8267 0x9241f785930c46)) (q (w 0x4cc19c828d0b2a 0x8604180208267 0xfce3b9802d0db1 0xa3412489170639) (w 0x189c1a289048823 0x72c3b787d50e56 0x104428885190a52 0x7dc2ba837d0736))) (q (q (w 0x16545d48adb063a 0x31f41df83ef0a7e 0x92463d80750362 0xa3466183330b0e) (w 0x1bbc5a887d48397 0x14a436c8771005a 0x2fba208c5110a32 0x4407b8773056a)) (q (w 0x104415483410266 0x1d40d882bb0516 0x92463d83ef0a7e 0xa3466183330b0e) (w 0x1b9a099c1cb0536 0x104409987d5064a 0x72c14d82bb0516 0x31f429f80750362)))))) (q (q (q (q (q (w 0x9242c383ef18f6 0xa342ca8cc30666 0xeb2099c3cd00eb 0x162c1a541cb8002) (w 0x32c38842a980ea 0x138c20f875b03d6 0xe74005805b10b2 0x19743028a21142a)) (q (w 0x72c183874103ea 0xa3458e81330552 0x1a82065c0750696 0x32c10580150782) (w 0xd2c18486148267 0x4cc190828d00ea 0xa3410580cb002a 0xecc0bb89da8197))) (q (q (w 0xa2c2c5865d09b6 0x32c1a5831d0576 0xd2a099c28d00ea 0x1a820e5c07506de) (w 0x2884253875b03d6 0x135c1e0847703ea 0xaa432e8c551376 0x140458e81cb0266)) (q (w 0x1d41a5828d0196 0x19dc01788c88197 0x1d4114824714a6 0xa3400880cb0faa) (w 0xd2c14683070642 0xf5c190402f80ea 0xa34183802f163a 0x276a017c0750696)))) (q (q (q (w 0x1e143c887490e1a 0x12ec017830107ce 0x17ac2ff865d0ee6 0xbdc18387410b16) (w 0xbf41c180110faa 0x1d4146834b0196 0xdbc12486c6805f 0x1d64fe8409051a)) (q (w 0x26dc27f402f805e 0x4ce146802f0197 0x356438f41cb8696 0x90c03a80110642) (w 0xbc27f8599051a 0xc8203ac1330696 0xa34121807503ee 0xbe0e5802f09fe))) (q (q (w 0x1b0203ac3db0ee5 0x152c1e385ad062a 0x4ce0178cfb0efe 0x24c20e5c1c50c29) (w 0xbc3ce41eb8482 0x4a601781288517 0x67c0d0819d0dd1 0x36609280d88343)) (q (w 0x253a146c08715b1 0xbc2728259041e 0xaa64eb8772841f 0x1dca15ac631119d) (w 0x178c3b942f787fe 0xc762f387728603 0x1822199c5170ee5 0x255c3b943418b82))))) (q (q (q (q (w 0xdbe2f087728697 0x9aa18bc02f062d 0x1704206426b8b82 0xeb62ff87728707) (w 0x187a1d9c02f0c39 0xbc30c43c1805e 0xf361fb8772878f 0x102a1edc3fd0ee5)) (q (w 0x10143b943ef8b82 0xff6201877287ef 0x169a1ffc02f0b55 0xbc3244403805e) (w 0xabe01782ae880b 0x1dca204c02f0c95 0x9943b9440b8c02 0x103601785ac84cb))) (q (q (w 0x1462208ca610ee5 0x170451f441f8b82 0x10a601784288897 0x291a227c02f0d85) (w 0x17045d5445f8b82 0x11ae48e877288cf 0x10e2239c02f19f5 0x23c3b94439805e)) (q (w 0x10ee017843a811f 0x10fa21ec02f0879 0xbc242443f805e 0x11fe017849888ef) (w 0x252a240c02f09cd 0x1e843b944838b82 0x122e2e0870e890b 0x25224ac9910ee5)))) (q (q (q (w 0xbc2874095805e 0x126e5ae87728933 0x1dca24ec98d0ee5 0x17045f144a197ae) (w 0x12de2e08844894f 0x2efa07bc0f70ee5 0x170449e44bd8b82 0xf0e01783c2897f)) (q (w 0x1dca261c02f0ad9 0x329c3b9446f88de 0x135e01785de8997 0x1dca271ccdd0ee5) (w 0xbc3c944e799b2 0x13ce2e08a2089d3 0x1dca287c9c90ee5 0x303a28bc02f0c86))) (q (q (w 0xbc0b945198b82 0x1496292877282e7 0x198a295c02f0ca1 0xbc1cb4531805e) (w 0x14ce2e08a1e872f 0x1dca29cc02f125d 0xbc24b43318662 0x14f62e086ba892f)) (q (w 0x16ba136c5c104d9 0xbc360454b8b82 0x6ce01781b28aa3 0x27fa2aac5c10e89) (w 0x170425545578b82 0x156e2e0875c8957 0x1dca2b2c5c10b19 0x43b9456d8f7e)))))))) (q (q (q (q (q (q (q (w 0x15be01786d28003 0x1dca2c1c95d0ee5 0x158c3b9458797fe 0x8e601782388ac7) (w 0x4863b9802f0241 0x13a2c5c5c114a9 0xbc36b404f8b82 0x53e2e0814e8b1b)) (q (w 0x1eca2c7c02f108d 0x17042034593805e 0x165e2e08c96880f 0x1c62272c02f09c9) (w 0xbc3dc4599805e 0x8962e082248b47 0x205a2d3c5c10fbd 0x170426445ab8b82))) (q (q (w 0x16b62e08b368993 0x20022acc5c10ab1 0xbc43c45af8b82 0x16de37c87728b6b) (w 0xcba2ddcb310ee5 0x1704212432f8b82 0xde61bc8772884b 0x1dca2a7c54f0ee5)) (q (w 0x1704213402d805a 0x17163a88772884f 0x1dca1fdc02f07f5 0x111c3b941b7836e) (w 0x7e62e081f8888f 0x1dca15bc2b70ee5 0x3c3b940b98172 0x6560178194801f)))) (q (q (q (w 0x512001c0030ee5 0x8dc3b941458b82 0x173e5478772846f 0x30a220c4410ee5) (w 0x47c3b940c38b82 0xb4e2e082d2823f 0x7520bfc02f02fd 0x9ec4b4402f805e)) (q (w 0x2cc0a5816683ab 0x17564d381748b83 0x5d22edc2590851 0x13c427b45dd80fe) (w 0x13c6240874912e2 0x203427bc17d1055 0x17860578b1c8bbf 0x272045c4cf0115))) (q (q (w 0x2eb443945e38212 0x203454687cd16c6 0x24442ef44f789ee 0x17961c285828bbf) (w 0x8b42a281ab0b19 0x179e4f38b0a8357 0x179e2f3824b0d8d 0x80c2c880370ab9)) (q (w 0xc1c1cf420383fa 0x20b22c8c5e70616 0xa022f3cce117de 0x292141c2831a0a) (w 0x1ad22f4c24b00ce 0x161c42045f788ca 0x1f5417e85810bee 0x136c18f829b0002))))) (q (q (q (q (w 0x20f43f5883b0612 0x180648888288bff 0x1bbc0d88b4f17dd 0x1b92302c5590876) (w 0xd342ac846708ba 0x12ec302883b038a 0x66a302c83d0676 0x1ac401481d900de)) (q (w 0x144c2cd87650af2 0x144441388311076 0xa405388328053 0xd4457a82a306fa) (w 0x18143ea858f07ce 0x53418784bb105a 0x26b441b88271072 0x1d2439d872b0876))) (q (q (w 0x156421e878f08ee 0x1be3f285328053 0x16442ff86010052 0x136c26e801109ee) (w 0x168a014c30909be 0x4ac11c40a7841e 0x6a41168214841f 0x8b60b88b190d0a)) (q (w 0xd4628984eb0ba5 0x6c40d786890eca 0x10a414381270246 0x10ec3778259014e) (w 0x137631b843d0f1e 0x9dc5f78bf50ba5 0x1a24116876504e6 0x5b424b84e503b6)))) (q (q (q (w 0x1e3c26e80dd01ae 0x10ec21e89ad0dde 0xa06bc2590c6e 0x2dc1af40038ab2) (w 0x3362168b29019a 0xf242a3841505e5 0x2ec27340dd9342 0x5b625082630ada)) (q (w 0x130a116c41305e5 0x149a131c3e10832 0x9aa13bc3610686 0xb7616e8165016a) (w 0x621a1c743087d 0x19944e743618c06 0x10ec381831687c3 0x163c32285b4862f))) (q (q (w 0x9641f3862f092e 0x1066377843a8827 0x58a216c53f0819 0x11da028c05100b6) (w 0x1441cf405b90ce 0xa1c12c825e80a3 0x25e43c584f70362 0x19ea12fc559087a)) (q (w 0x20ec415882d0362 0x156421e897904be 0x9a4306831c84bf 0x4400082e90612) (w 0x1641d485aa84d3 0x128418282e88943 0x11ec09d813d04d2 0x19453b891f08ea)))))) (q (q (q (q (q (w 0x3e42228103123e 0x196008800701ea 0x210ec21d09fd 0x122c12f42698706) (w 0xe24008800107e2 0x17c1ce833b002a 0x1c5c27f808d02ce 0xc6c11d806303ea)) (q (w 0x40403280f9019e 0x1c07a8a790192 0x20b2031c3050022 0x15642d1842904b2) (w 0xa6c08082e90002 0xc1408d831f019e 0x3d4031813d0276 0x13dc008800701f2))) (q (q (w 0x8ec61340658022 0x192046c0070022 0x16404684ff00e6 0x18e5d6806300a6) (w 0x2da2032c4270bb5 0x934442408d80c6 0xce426c826881eb 0x97e3b685588203)) (q (w 0x1b220c9c1930331 0x227a0ccc8b501c2 0x592222c1891222 0x204a250c7bd0272) (w 0x1fca222c44502fa 0x111400a84dd8306 0x20c2222c8310db2 0x137e3b7872b0c0e)))) (q (q (q (w 0x137c19683271435 0xc9c2cd88b91166 0x137441844df8652 0x137c33344dd802a) (w 0x20c226ec85d09ba 0x25cc48344df8332 0xca4193847f09d7 0x144e22288bb1166)) (q (w 0x2a92293c72b120d 0x144c00e88bd1352 0x22e41968329064e 0x144e45984451176) (w 0x25cc2968d470775 0xc9c21e847f14c6 0x22e426e832d0652 0x13722a3c5131166))) (q (q (w 0x151e2a380af0efa 0x22ec19483270a4d 0x137a293c8b3088a 0x1b41dd8727133a) (w 0x22cc26e8329128a 0x14b40d385470a26 0xc9c19685270ede 0x13ac39c432d9172)) (q (w 0xca419388310332 0xcb42f084451176 0x66629384771166 0x20c2193c3c90819) (w 0x21d4008889f0312 0x166c0e741998332 0x81419041cf8666 0x8ec0f2871f0552))))) (q (q (q (q (w 0xb0600882c1002a 0x140a194c2ff197d 0xbfc265432d805a 0x4fc2ac81e90777) (w 0x16bc317885e888b 0x2bc00684a501da 0x12c2a544cb88ba 0x7cc0a183890aea)) (q (w 0x166c2a585590996 0x132e42f85ae8097 0x10045e484dd81d2 0x152c2ac804b0282) (w 0x3b4265404b8c5e 0x156420084df801a 0x18bc26f44eb8c5e 0x137631784dd09bf))) (q (q (w 0x144e22e80af08a9 0xcec1c28b0906b9 0x11740578459069e 0x1564317851307ea) (w 0x13742898401001a 0xc452f44dd8ab2 0x5dc0bc88050fc6 0x117419c8177904a)) (q (w 0xd3c19d41798c5e 0x5e422a845907ea 0x4fc2ac845d015e 0x15642a588430282) (w 0x1fec2d741798c5e 0x340bc851381da 0x156426e813f0282 0x13220a0c62f0a96)))) (q (q (q (w 0x2c0f981438286 0x5062a585590282 0xe2416f82050aed 0xe142b2417983e6) (w 0x18fc57483f50676 0x107c0578179001a 0x5044e0854b0096 0x210a025c55908ba)) (q (w 0x12c222882502f6 0x152c0a080111162 0x4455c404b8c5e 0x50631788430c5e) (w 0x2ec0618369140d 0x152c05782e30992 0x30e2ac83850282 0x30c09f862f06b9))) (q (q (w 0x50a061c5590a96 0x152c0618a3d0282 0x14ca0a1c559015e 0x210c0c088b105f2) (w 0xfd419d815d0b5e 0x5040a1800d15d2 0x152c0618a3d0c5e 0x1fea0a1c559015e)) (q (w 0x152c3178559027e 0x50c48f85af0992 0x152c0618a3d0282 0xd720a1c559015e) (w 0x13cc31783a9124e 0x1564057854b0186 0x137c22c40c38286 0x2ba41fa833b069e))))))) (q (q (q (q (q (q (w 0x7cc00680af0ab2 0x132a0a1c0c30a96 0x2bc51e8143123e 0x50e317854b0ab2) (w 0x2bc51e85130019 0x30c2a581f30ab2 0x28f400681770c5e 0x152c0f98559015e)) (q (w 0x210c0a183390186 0x152c2ac813f0c5e 0x5de0578559096a 0xcd427584a50b15) (w 0x156451e800d15d2 0x2bc061854b03e6 0x107a0bbc14302ee 0x2ba40bb876d029e))) (q (q (w 0x15640578a3d001a 0x50c061854b03e6 0x6c44058216829f 0x12ec493882482ef) (w 0x1b544b882af031a 0xaac2cd88f502ee 0x1b6448988cf0792 0x12c0a7847b0b5e)) (q (w 0x13fc0ec8141110e 0x18bc2ac80af03de 0x53e0a180c30a96 0x107c12f85c31225) (w 0x5de53189190a46 0x5e64818d070ef5 0x606467817b95c6 0x21542e382810c26)))) (q (q (q (w 0xe340a0888711da 0x1b44366877f12f2 0x18bc0a1814f122a 0x93c3db8bd8831b) (w 0x116c1ee85d71086 0x14440c685ef01da 0xd4c36c891315ae 0x12c0bb88f50b36)) (q (w 0x2bc51e800d0282 0x30c0f9862f0ab2 0x53c48a8143066a 0x2464367878d0a96) (w 0x6041e041778da2 0x14ec36c853f1226 0x6c447a859b06a6 0x24643bf8177034e))) (q (q (w 0x23b442a86d10d9a 0x13fc0a088870096 0x2bc51e800d03de 0x30c0f9862f0ab2) (w 0x53c48a8143071a 0x1b642af404b8a96 0x23d42cd83530a76 0x50444381a70362)) (q (w 0x28f400681ef09fe 0x7cc3178559015e 0x53c0a183350186 0x202c46741438a96) (w 0x7640258143042e 0x152c31781ef09fe 0x12e3178abb0186 0x22c409f826b0ad5))))) (q (q (q (q (w 0x18bc2a5818917b2 0x50600485590282 0x60c40284d306d1 0x5040068a070802) (w 0xe142a581f3015e 0x18bc2ac804b0186 0xda2025c62f1086 0x126a061c4e1083a)) (q (w 0x188407b414194ba 0x11ac06881c10282 0x1c2528353088e 0x6da0a0c333005a) (w 0x1ec33e41438b36 0x285a0a7c1990102 0xa8c1d8804104fe 0x11a42308aa709d2))) (q (q (w 0x70a020c19907ce 0x21420bbc66506ca 0x6060ce81a30d3a 0xe7a0bbc1770029) (w 0x21ec05a85730ec2 0xd7c4f1800d03ca 0x12a4256840b0676 0x3dc15883850946)) (q (w 0x2d633283330a9e 0x1f1a07bc40b0639 0xd4c068418d89de 0x20f2013c141004e) (w 0x2802068c7dd030e 0x14ca0a0c7570e56 0x22aa0dbc2ff03d2 0x3a41b441ef8482)))) (q (q (q (w 0xefc11480a483e7 0x97e17282ce842f 0x9fe10f847d0635 0x168a151c1d909c9) (w 0x3120b4c83d02d2 0x66400240c587fa 0xaae0cc8688800b 0x1c521b4c1990d15)) (q (w 0x66433e43e78332 0x102e0cc868087eb 0x17e2222c199093d 0x66427a44478332) (w 0x11ae0cc8b8488c3 0x13ea23ec1991969 0x66467e449f8332 0x5ce0cc8172894b))) (q (q (w 0x2c62264c1990f2d 0x6643c344cb8332 0x137e0cc8d1289bb 0xe5a248c1990921) (w 0x6642c943978332 0x11c60cc847089d3 0xa621d0c1990741 0x66406b42998332)) (q (w 0x3760cc80dc81af 0x18a0ccc5010b9d 0x167426240638016 0x9a61348c2c898b) (w 0x55a0e1c59d0385 0x125c43941578b3e 0x8cc42044eb9112 0x8ce41e87c71076)))))) (q (q (q (q (q (w 0x6241ae81c51161 0xbdc25944f59086 0x3409c835c8967 0x139c27a80531702) (w 0xc44b5405385ee 0x1f8c2c1800d09f7 0xd740c387bd0272 0x139c0cc8a97123e)) (q (w 0x201442182f700a6 0x26a029c02d10be 0x22c40188069048e 0xd740c381890fc6) (w 0x57419d84e79086 0x217c4028441001a 0x2fc18e4513805a 0x406381630c1a))) (q (q (w 0xd740c387e300d2 0x2a5c22a833b08f6 0x210c289831d87fa 0xb442f88050882) (w 0xc7442143fd80a6 0xb442f88050882 0x1ad43bf817a863b 0x21b4392417b88e6)) (q (w 0x5ec31c84d112de 0x1acc0d8858d0452 0x23ec1e4802711ea 0x13fc4678001110e) (w 0x224034801101ea 0x61c0c487e31162 0x11ec1c6835d1202 0x29a400d845d123e)))) (q (q (q (w 0xff4036831d001a 0x217c402805311ca 0x210c42a88ed005a 0x2cc1c1845a8037) (w 0x22744b7833d124e 0x24b406b83b90976 0xce442a88ed0792 0x12c23f89730106)) (q (w 0x61c3f1818900d2 0x9342c2855c804f 0xee2016c33507aa 0x23ec1e48027159e) (w 0x6243f188b1005a 0x20c1ae84f5030e 0x12c23f89731086 0x5bc1518222804f))) (q (q (w 0xb4c1dc889d00da 0x2ca029c59d067a 0x22c4273800d060a 0x1a40c188050312) (w 0xd7442181870fc6 0x31c06081628167 0x12ec0598089001a 0x116c22c845d125a)) (q (w 0x9c27f824100a6 0x25cc1e4806909ea 0x22c401688fb08fe 0x1f8c0c188050312) (w 0x12c1ae8843030e 0x4444388cf0036 0x9e42181891162 0xaec22a85970c55))))) (q (q (q (q (w 0x22c4402802708f6 0x210c27a81890306 0xd3c006401b8036 0x9e06480b70676) (w 0xcec00f89f50019 0x11540138c790222 0x247c1ae84f508b2 0x2af442f88050036)) (q (w 0x1564239401b9086 0x33c34889f0804f 0xb624a8199067a 0x14e15285cb0765) (w 0x11e167804705a1 0x2822059c24503dd 0x1fb400681390716 0x19c19c816302d6))) (q (q (w 0xe7c2bf80c9032e 0x26ac15c8112816f 0x27bc27b87d508f6 0x3d665884970b1e) (w 0x135c21f824f0a2d 0xe7c2bf80c901ea 0x2c55d84c10c62 0xf6c07b40f58a92)) (q (w 0x1f54074844081ef 0x2bcc07b89ef022a 0xe7c2bf80c91616 0x5c41dc40f78792) (w 0x13dc4b98979196e 0x27d41b08625087a 0x44c19e83570536 0x3a423a83f908ae)))) (q (q (q (w 0x20bc07b858f0faa 0x152407a82e505d6 0xe7c2bf80c9066e 0x2aec26086310792) (w 0x18400640f58012 0xe7c2bf80a10b66 0x127a07bcb0b18be 0x1cec4138289077a)) (q (w 0x45423b844f0e56 0x5ee1a284650c66 0x7be585885701ed 0x1a5465b8311059d) (w 0x96421e843b12f2 0xa8e06782868447 0x11da167c5070b1d 0x13da168c3450892))) (q (q (w 0xd8c238418f831e 0xc760d3828085a7 0xd3e452812b1111 0x18521b1c4c10b91) (w 0xb9424b438b83da 0x8f411d8b0a871b 0xf6e65f801487ab 0x2c2c006823d032d)) (q (w 0x1ba1fec015073e 0x140419683fd0022 0x4d4117406f87b6 0x540378713073e) (w 0x544da836480df 0xf6e496873486cb 0x26d45858067073d 0x120c15f4441802a))))))))) (q (q (q (q (q (q (q (q (w 0x3d41ab87351372 0x247c27089b108ae 0x246048a6f065a 0x58405f80c10236) (w 0x3a43e280371736 0x170458580c706ca 0xff4280806f0882 0x3d600a89b5073e)) (q (w 0x76410d84e5031d 0xea41d182090142 0x170408d80bf01ea 0xff4063844102c2) (w 0xe7c0578501065a 0x544da85491616 0x363a037c36500de 0x5840fd83a3006e))) (q (q (w 0x21c3f680f701e6 0xd94037800b00c2 0x19944da839f1616 0x2734585406f802a) (w 0x32c44f740bf802a 0x2c2c11e80be81eb 0x9140f740bf802a 0x8bc04389b281ef)) (q (w 0x5433280bf060a 0x262427c40bf80de 0x7dc10f81a70a1a 0x2dc4191829b060a) (w 0x442ef82e50cca 0x520c7c01507aa 0x1bc0c78b0b047a 0x7be280832d015e)))) (q (q (q (w 0x25c260820307b5 0x3654522820509ea 0x44c22e847b123e 0xff407480c70076) (w 0x29bc05f80150cca 0x63c585839f1812 0x140419680af00de 0x63c185839e8077)) (q (w 0x1bc280832d015e 0x13d426089c4812f 0xb9423987af012e 0x2bc037818f14de) (w 0xc7204bc501065a 0x10ec12c821f0dde 0x13dc17f854903ee 0xa6c04b89ef0572))) (q (q (w 0x63c1cf81ef0076 0xcb4332801500de 0x15fa01dc0af0a02 0xee01d806f8396) (w 0x9645f780fd050d 0x125c1338428812f 0xb0c03240af84b2 0x4406b84f6817f)) (q (w 0x20940c2881e81fb 0x29c1b985a2830b 0x72e26585a2831f 0xc6c174810707c5) (w 0x5ac0858a6883df 0x80e01d8067001a 0xc40ae83e30f7a 0x292104c03b001a))))) (q (q (q (q (w 0x5843de810712b6 0x824031813d02ce 0xc6c1c5803b00ce 0x11e463c4107860a) (w 0x3a406384a10437 0x41e1c58305020e 0x1f14060810d08a9 0x31c03385c102c2)) (q (w 0x87e01d800b01d2 0xec22a841d04d1 0x2434609426785d2 0xba4133891f021a) (w 0x7bc0c58d7c84cf 0x324085845504d2 0xc6c10f803b04ce 0x18e031800c83df))) (q (q (w 0xc6c10f808d03dd 0x41e18281070716 0x80a0f7c011036d 0x3401883e30002) (w 0xbec305872503de 0x19c30581bb0412 0xe2c083872505f6 0x9642da4107848e)) (q (w 0x20dc22e802c83df 0xb631981210d6a 0x12c14c82f51961 0x6c40164203899e) (w 0x18ec10187eb1076 0x165427f883d104e 0x13dc01d86670b3a 0x4d41ae88070a1a)))) (q (q (q (w 0xa6c15d88411332 0x261c083838b0022 0x1cac4948a08805b 0x205424b847702de) (w 0x31f41df817d0a1a 0x13dc01682e50b2a 0x81417c82470022 0x2c7c183804b020e)) (q (w 0x7ac07e84fe8407 0x202440d8185103e 0x41c1c5817d0a1a 0x2c7c18382f9005a) (w 0x11ec22840fd8406 0x14b42a0833d1046 0x5b417b85110a52 0x6c449a82d90156))) (q (q (w 0x207427f8625087e 0x13dc01d82a90efa 0x5f440f838b0022 0x7dc102835d01a6) (w 0x5f428682e5060e 0x3f40168b1f020e 0xfca016cb1f05f2 0x72a016c02d01fa)) (q (w 0x6a40d7868509be 0x26b4109821503b6 0x3a403140ab8876 0x18e016822f0716) (w 0x247c088801f08b1 0x34e01d80ed00d6 0x1ac0a389d31481 0x134069800d0182)))))) (q (q (q (q (q (w 0xe2c01d816502d6 0x8bc182802d045e 0x3b401a404d805a 0xdb422c403588f2) (w 0xd4031811100d7 0xe2c01d87bd08f2 0xd6026802d045e 0xe401d847900d5)) (q (w 0xe6031802d0716 0x10e429e892d009d 0x12ec0c880010ab2 0x243422e829b006a) (w 0xc4c1d484791736 0x134088891f0576 0x18c01c810f045e 0x21ba027c38b005a))) (q (q (w 0x43c15d804f0aba 0x247c1d4890d08f2 0xe2c03180390222 0x24b4467404f809a) (w 0x3440008559077a 0xc4c5cd804f0492 0xa6c15d845d08f2 0x18c01c810f0222)) (q (w 0x12ec016822f0716 0x201cc035009a 0x7fc0b08d85036e 0x13418280350022) (w 0xc8401c802d045e 0xd6016822f060a 0x358a01cc03b0db1 0xec08b8459003e)))) (q (q (q (w 0x11ec15d8967011a 0x8bc1c58035018e 0x3b4031401f805a 0x61c119404d8716) (w 0x1ef42f2404f8fb6 0x1ae02582d700c7 0x1ac0c380630631 0x15a2025c63b0096)) (q (w 0x1cac52980730772 0x8bc19d804b08ee 0x19d4027404b867a 0x276448c8a630efe) (w 0x1cc2b483b90e4e 0x12c1ac834d14a6 0x32401d8459067a 0xa6c026801f0626))) (q (q (w 0x13fc01c80d10216 0xe2c01a89871222 0x2c7200fc02d045e 0x54c4c7404b8076) (w 0x12ec107404f8432 0x6644c787f70fae 0x1f643e487cf01ae 0x13c00884f7030e)) (q (w 0x11541ee84ff01a2 0x13401d8039136a 0x8bc184831f0216 0xd4016801f0a6a) (w 0xa432e40358716 0xc241908201006a 0xb400f8535045e 0x1434f80e4803f))))) (q (q (q (q (w 0x28c1d3809a800b 0xb621281428053 0x15fc58584fb123d 0x47c237801f0b06) (w 0x1ef423c857e806b 0x7c1cf846f006a 0xe7c0ae87bc806b 0xe600f803b0afe)) (q (w 0xebc2bd83c907fd 0x13601d8b81095e 0x13420f8bf70e69 0x1dfc012802318a6) (w 0x30245c084af08e6 0x8a409f8035084e 0x29401c809d0076 0xc41cf891f00d2))) (q (q (w 0x8e00f8b0b0afe 0xebc01185b110dd 0xe401d8b81095e 0x1a404e80a508f6) (w 0x15fc018839f123e 0x59a011c01f1616 0x294011803583fa 0xe7c01c891f00d2)) (q (w 0x7c2bf8b0b0062 0xe601a80a48047 0x19c026ca690139 0xe7c58580310046) (w 0x8e00f803b0afe 0x2c2c01d80310099 0x13600f857f003e 0x2c2a027c01f0afd)))) (q (q (q (w 0xe7c00f804d00ce 0xc42f4404d803e 0x7c585839f00c7 0x16dc0a5803880d7) (w 0x1a404e8009000e 0x1b4201ccb0b073e 0x6c400182150ac6 0xe03685410a62)) (q (w 0xc046c1430d2d 0x1ac39a803909ee 0xec5c085550202 0x11ec4f780230012) (w 0x22427f80a50452 0x247c0348031013a 0x13400f8b0b073e 0x2c2a001c01f0afe))) (q (q (w 0xc42bf4023803e 0x1702011c01f0046 0x15dc237836f05b6 0x25ac57480070b4e) (w 0x7f40fa83a5074e 0x29a40ae833b0052 0x8c07681110192 0xec001839f0afe)) (q (w 0xcec080801f1616 0x2401d815d15d2 0x8c07681110192 0xe600f839f0afe) (w 0x4a432b84b109a1 0xa434b82290a82 0xefc01283530886 0x11ec4f7890d0046))))))) (q (q (q (q (q (q (w 0x1cd448f83a51276 0x15fc01c847510ae 0xec00f80031616 0x7c509857e8047) (w 0xbdc26840258076 0x1c00d832b084a 0x27bc48f845d01da 0x215c39a8c0908f6)) (q (w 0x2c2c2bf803908ea 0x50a014c01f0006 0xa434b84750706 0xc48683a50cae) (w 0x247c01180250012 0x13600f857f0072 0x130c288859b1679 0xb402685830bda))) (q (q (w 0x195c00d80290d2e 0x1c011802507ba 0x11ec4f7890d01da 0x215c48f83a51276) (w 0x2c2c2bf803908ea 0x1832011c01f0006 0x11ec1cf80230616 0x7c2bf803908ea)) (q (w 0xcac0e786968047 0x1cd423d89ef08ba 0x24ec5858c0910ae 0x6c001803908ea) (w 0x1c2bf80ed0606 0xa600f839f0046 0xa434b85ad168d 0x6c53786310656)))) (q (q (q (w 0x1c0118ca30606 0x1174076839f0012 0x24ec23d89ef121a 0x11d442b87351812) (w 0xc585857f0072 0x73a011c03b003e 0x1a5c1a9845b0706 0x6c53786310656)) (q (w 0x24003865d1946 0x11ec4f7845d01da 0x215c39a83a51276 0x2c2c23a8c090076) (w 0xc48f890d0046 0x7c2bf8039073e 0x13dc0f7830c8053 0x314c01281c107ba))) (q (q (w 0xf1c34b853f06a6 0x1e7c1de85ed0656 0x109c32f84730036 0xa42e085830896) (w 0xe9460487350046 0x27bc42b893b074e 0x243423d8475123e 0x2c2c076803908ba)) (q (w 0x1c001857f073e 0xe7c4bd8003803e 0xd346294007803e 0x2e4429886970aa6) (w 0x29427f806d0452 0x18442b80f7013a 0xdc1cf8003001a 0x9e400f8b0b0afe))))) (q (q (q (q (w 0x103419e837a8047 0x29403682290772 0x69c6294025813a 0x7c29882150d2e) (w 0xa8a014c43b135a 0x229c0b98459041a 0xec118882f1096 0x308c4aa805e805b)) (q (w 0x184016802900da 0x1bbc00f8b0b073e 0x8f450640298876 0xd9c01484ff051a) (w 0x1cd41e4802506e2 0x11dc3bf872b0046 0x1842a482590932 0xdc1cf8003001a))) (q (q (w 0x7c6048b0b0afe 0x7d410084f28047 0x13dc077895b014a 0x247c26a803b0046) (w 0x1ef401b806109b2 0x1c1bc8b0b0afe 0xe7c001800d027a 0x247c63c4023803e)) (q (w 0xa607480c70f7a 0x15fc00384d90046 0x1e00f8b0b073e 0x100409c89230035) (w 0x15fc01d800b01d2 0x12d200dc01f073e 0x3409e8abb09b6 0xc01d80070036)))) (q (q (q (w 0xd2003c01f073e 0x1364014402380c2 0xe2400680c70456 0x2c2c1cf857f0006) (w 0xe7c003897d003e 0x852003c003003e 0x1cac4d683b9042e 0x125a014c4770876)) (q (w 0xc4405f402d9312 0x222c1c14035892e 0xe619c83a3074e 0x1362d080c11345) (w 0xe601c80c10705 0xd9c001804b06ad 0x17e01d845a8097 0x2aec39a832b0119))) (q (q (w 0x15fc23d89ef08ba 0x17c01c8b8d003e 0x2c2c42b890d073e 0x15fc48f83a508ea) (w 0x8a40794039803e 0xa94172818b062e 0x40c27b82e902c6 0xe408280ef01d2)) (q (w 0x12c604839f000e 0xe9c486847b13de 0xe600f857f123e 0x17e01d83cd08a1) (w 0xd2035c03b0911 0x1144067841d12ea 0x32402f803b08b2 0x1ac27b885700bf)))))) (q (q (q (q (q (w 0x2c2c1cf80610afe 0x8a410e408d803e 0x62c02c83170516 0x1c04174816305ca) (w 0x6bc26e40a388e6 0x4a427f851d03a2 0x34e01f8229047a 0x21c27f8b1d02a1)) (q (w 0x28c07f80d30136 0x1842a4857f0e6a 0x69c2148b0b073e 0x33c4f782a5050a) (w 0xefc21d86ef09ee 0x88415481c88147 0xf640b183a500b2 0x8f404d803701fe))) (q (q (w 0xe7c030857f010e 0x105c16940d39616 0x8c409482af0afa 0x20f45c7867909da) (w 0x34c27f80211072 0x183c11b8abb05d6 0x1d4c3bf86930146 0xefc218847308ee)) (q (w 0x1ac07d8c0914de 0xc006808d0afe 0x119c22c80cf0a92 0x7c01c845104d2) (w 0x86003804b0076 0x82046c0590a49 0xc006806100be 0x13dc2a48b0b073e)))) (q (q (q (w 0x15fc025803900d6 0x3a422c4021803e 0xec02580390042 0x58a010c01f0afe) (w 0x26419d83a30dea 0x3a401d85a118f2 0x50400c4039818e 0xcf41ab82b709d6)) (q (w 0xd3c60483bf0006 0x11e4010882f000e 0x24340b582e502c6 0x15fc063891f074e) (w 0x30422d801f073e 0x247c48683a702c6 0xec07480c70072 0x7c585839f0afe))) (q (q (w 0xb941a0865e8033 0x2c8426084eb1576 0x29bc01d85ad125a 0x11744178007069e) (w 0x7c2bf847b08f2 0xf4c15486968073 0x62c02c80f30452 0x15fc17481fb0212)) (q (w 0x12e585839f00c2 0x9f434985dd09b9 0x11dc26b812903a6 0x6cc2a086b509ee) (w 0xb9424d89ef0d2e 0xefc01d80390096 0x1c1a788a70a92 0x8442b88ab105e))))) (q (q (q (q (w 0x64006803f1812 0x11e422e8b0b0006 0xe9423d89ef121a 0xe600f857f123e) (w 0x50427f81f10b4d 0xe419e8357090a 0x11e449d891f074a 0x20bc604857f077e)) (q (w 0xc00c800d0042 0x7341434039803e 0x10ec13986ef03ba 0x9640c784e500ca) (w 0x33c07784f709d6 0x229c01d838308aa 0x7c4178007069e 0xcec1cd83a5090a))) (q (q (w 0xe7c2bf836706ae 0x3401f80210a92 0xe400f80030032 0x308c06984fe8097) (w 0x422c80cf0b46 0x20bc003834f0076 0x340108b0b10ae 0x12c03580030032)) (q (w 0x119c00f857f0072 0x1c01d80390096 0x2c01582e88033 0x7c003839f0076) (w 0x341fc8a408073 0x1ac27582e50072 0xd3c001803b06ae 0xce419b882f000e)))) (q (q (q (w 0xe7c2bf80c908ea 0x17745534039803e 0x27bc06783ed08da 0x30c3868257055e) (w 0xec25d85910906 0x25c4349801f14de 0x115407784ea8097 0x15fc01d870d07ba)) (q (w 0x16600f882f0a92 0x164260830b1575 0xd3c53782e905ca 0x7c1cf882f000e) (w 0x164025848080b3 0x229c4258a6f0a92 0x7c4178007069e 0xec01c89f50686))) (q (q (w 0x11d420783391812 0x7c1cf857f0192 0x2aec0e3842e8073 0x23c1e689f505d2) (w 0x3241ec80390002 0x6419b833908ea 0x15fc1cf8a6f0042 0xefc003801f0076)) (q (w 0x142c0d583a08033 0x3c425340219846 0x8415284f701de 0xc01d859d09fe) (w 0x862f6801f0d2e 0xe1c00684d317c1 0x15ec01085710e46 0x34a4485829b06c6)))))))) (q (q (q (q (q (w 0x13c00185bf0a82 0x1e7c537839f083e 0x298c00380270f5e 0x27bc2f68697087a) (w 0xd5c2334021803e 0x165439183350672 0xc01d80210e6a 0x2aec1b1857b083e)) (q (w 0x7c0038a6f13de 0x1cd412581908043 0x11741e385bf0a7e 0x17b458580190042) (w 0x2aec4f783630af6 0x29bc34b80270f3e 0x114a010c01f000e 0x342698357009a))) (q (q (w 0x15c43918387066a 0x2c2c1cf80030076 0x15045d74039803e 0x54406b882e8097) (w 0x147c3ac83c909ee 0xec2ce84ff0096 0x9c3bf85490006 0x27bc2a0890b000e)) (q (w 0x1a5c604843d14c6 0x15ec571404b803e 0x107c2a0804b0072 0x1a5c013877f13de) (w 0x13c00f80211812 0x9e00f8735000e 0x247c5cd858908bd 0x1644013847508f2)))) (q (q (q (w 0x13c00f839f0042 0x9e07480748043 0x161455d832b0e69 0x27bc1c383af0b12) (w 0x18434b845d123e 0x8a01cc01f1616 0x12e052809d0316 0x13622c835706da)) (q (w 0x400c803b0072 0x340308c09000e 0xe7c001804f004e 0xe600f8b0b0042) (w 0x8f4036853109fd 0x3fc052809d0452 0x130411c405980c2 0x7c55d8a6f07ba))) (q (q (w 0x17c08286aa80bf 0x62c04e80370616 0x1640b1816b0236 0x18401c80ef09ee) (w 0xec5858697001a 0x7c1cf80190006 0x8401380070002 0x2fc27b4021809e)) (q (w 0x18b406780ef0536 0x119c0a38a370aae 0xac3b58335006e 0xe7c001803b0002) (w 0x7c2bf847b1616 0x8943ad89688057 0x3bc27b80bf0536 0xc01d8557019e))))) (q (q (q (q (w 0x31e4203403988f6 0x3a406389f517a6 0xe7c001803b0072 0x7c2bf847b1616) (w 0x1c010801f0a92 0x7f40c580a08073 0x13e03082e90e96 0x134077805909ed)) (q (w 0x9c0068061009e 0xc01d802b0072 0x1524585839f000e 0x642bf847b0d2e) (w 0x12a010c021003e 0x7dc279402780c2 0xec22a80c102c2 0x10e2015c0c701d2))) (q (q (w 0xe64f7845d0536 0x283c2e985110ae1 0x64429f83c70f3e 0x1174496404b88ba) (w 0x1cd4122804a809b 0x2f6c27b8259009a 0x17b460484bb0b3e 0x12e00f89ef1576)) (q (w 0x308c1e380ab0ef1 0xbac3cf882f1096 0x11cc114851f05da 0x2841de85c91962) (w 0xe402584ff0122 0x117423d89ef0bda 0xea41ce80010056 0xcec2a48abb00d2)))) (q (q (q (w 0x1c001801f1736 0x3a400580fb0032 0x12ec01d802113ea 0x1cac3a481e28017) (w 0x8141d7837d0902 0x116c604833d056e 0x5ac08d80c114de 0xcec005806902c6)) (q (w 0x64003801f0436 0xec01089f501d2 0xe7c00f8b0b018e 0x3d455d400b803e) (w 0x18b43d684b68057 0x13dc077806b0572 0xac0fc84970073 0x2e6c25d800b0a92))) (q (q (w 0xec00380010916 0x4ac00f839f0042 0x2aec2a482eb14de 0x1c000848b1736) (w 0x7c1cf80210076 0xdf41ad89068057 0x1cac2f984f308e2 0x24b40ec857b0afa)) (q (w 0x1584326847709da 0xe41758cb104b2 0x32c44f781f90e6a 0x3ec175802b1072) (w 0x2c6048a6f0a92 0x122c5cd8abb0976 0xec21880070002 0xae00f839f0042))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510666362994),(1,1761415),(2,212935963733464875089856118790),(3,120410953171066),(5,968376184734900346),(7,986393881107906624),(8,1581239),(10,14966702233),(12,118211527262330),(13,120410952851580),(14,16711630971),(15,1761473),(16,126458267123834),(17,8117364615888246022283),(18,500951143757960956654757307846507830575183),(19,4462669917531501434969803916927112),(20,2941296056848471346223556885528590),(21,66801121495524289163509825),(22,8043483040905179914295),(23,1585317102519705677),(25,12618608874393092939858),(26,47454581463777563367391254),(29,1827031),(30,138555110105305),(32,258938448263633569249675328956752809397218535773716486),(35,11585104750433446281227),(37,12656157510733356118024814540049659834668375589250584303001659),(39,4462669917531501434970903495712907),(40,990903531337842827),(41,7626953570371634206016490975977494),(45,549486988798509078),(46,1121499123901980838),(49,8892267478572428566663),(55,1826968),(56,4787193425973211725245750300614796),(57,9664061455),(69,563016481592795165),(70,1040442575000002674),(74,4243215057748501389391),(75,11437499272096353927193),(79,864793393506508915),(83,302092128379910232181995421718),(87,58335172319906239241994262),(89,797233351043711040),(90,616563963258436372492788818034),(91,71939203793835153656504465),(92,127008157302898),(98,64986330538815023928729714),(101,16980123694),(102,1103506163989913714),(104,16107307120),(106,31435871780642546117820438),(107,284760364879656133860633362463),(108,7018560560293046684669151216394259),(110,68623768606604394096004108801540743202),(117,119859250684024),(121,864787895008985224),(138,563016479982411856),(142,981886983817388059),(144,563012631691485213),(148,549501283926147120),(152,2332724718724998253256490438705158),(153,36876702119267169246715969),(154,12953542801),(160,58032940707387591113433119),(161,15503908978),(162,1666451723256750181),(164,138550948356126),(167,14351922699557398528015),(168,614090803521092526210875400239),(171,9150666051479267565703),(180,8854986656110929461270),(186,1288046537603203086),(187,1035950522728104089),(188,307045703770658260524204482594),(189,2765553771718065055210284061900426859281604663),(191,2474709017520099769701938954944518),(192,1612415116274950179),(194,9298276037809067155484),(197,981886983751221391),(198,100950619064033360115785758),(201,12550791233),(202,37783396492999086022819928),(203,6494042130202483630215),(208,247723820377620494),(210,1819509228529057826),(217,9150666050929243381894),(218,8486322008206566809616),(220,10847144907794660253702),(221,6936818031167041331340),(225,126456052449455),(226,14966857885),(234,616563963221529386191005606041),(235,16980123832),(239,163831125205002),(245,1121502421832638609),(246,12953297048),(249,67103537417881881115041939),(252,76171514199764863985188979),(253,990897483755503756),(264,11142342363015744405542),(273,36876480542149558088843286),(278,103366958025213128301256783),(279,1278096),(282,1540279456911474758),(284,549489738181656602),(287,1139547610090487922),(299,12765696388745191309338),(302,131954280898624),(303,11585406525693340565546),(304,1067421837338091579),(305,4501523521824589799509),(306,100617327632498),(308,995415378645115026),(309,100067571810419),(310,8486340044604436758643),(312,9335052420824390131869),(315,13208332681419567013961),(317,616564568016507608981965299865),(319,52177026525944089354936520763112906802),(321,767611684168065468537604784168),(324,1116998272918429726),(325,11806425149670160793647),(327,11745239179),(328,12618117938602933084182),(330,76170813119880326979903527),(341,1823976541990764550),(342,74055451198996003905839258),(343,193520221225040),(344,124259512213643),(346,138546720235598),(350,911198831170329078187952701488),(352,9150657039879751802994),(354,91276150149420264703877134),(355,93693927983656080322551830),(359,517963990900072474),(360,4501469472580807770126),(362,1010262439420710375717817466898),(363,138553095839774),(366,66497856896849515814010995),(376,6936818045460960985222),(377,12618036865563303231567),(379,120410953375858),(382,139102583791803),(384,134155586912370),(393,16644178040),(395,549474892694093872),(402,16175030487),(403,1657386792259280944),(404,102816082534547),(405,37783433413508831071895631),(407,67103463626397585247453299),(408,1099002566376079474),(409,15504007282),(420,8486506676690668044441),(421,842271545871089778),(423,8043645209524696244251),(424,8195009662498782592096818029805607),(426,8523413698179507732623),(431,124258908258418),(432,127008559784000),(433,563016481593196635),(436,1841990940500246534),(437,1957934),(442,71334740861516985543000203),(443,72846488535438319966085290),(449,981901281160478835),(454,851243555451494426),(455,1540278906820018198),(457,981890284366291008),(458,999920078253432971),(459,63140865403076392988656523148029206600),(463,1573020),(469,1540279456911474710),(470,139104933027954),(472,12765696388194831515674),(473,1693419988130136120),(474,97863179329587),(475,26297162157928486757777430),(477,842273747042017394),(478,563016481593032760),(480,1693419987324829752),(481,13245271208861257801798),(483,1693419988130267224),(487,1657393389933232205),(491,139103187984561),(495,16174817437),(496,1004405533053411494),(499,1824012830304206920),(503,963886882650996851),(504,12953542810),(506,1751918947952836614),(507,120410684416114),(509,36876037883342183842832395),(513,1657386792527921232),(514,14020088513050675347516),(516,14020088513050675216444),(517,1769933346462318598),(518,1657386792259289136),(520,986406529451376754),(521,37783175023969513712836634),(524,2547834),(525,126456723374182),(527,15436898419),(529,11437373171306787553299),(531,102265118482547),(532,549469944556175382),(533,299616552525258930575983132742),(534,1657452763560935472),(539,1612345298024603689),(540,549505682778030136),(541,3539066),(542,3440762),(543,3407994),(546,1012735900393213761052850970642),(547,36272091640008665385730100),(550,1040455773099319471),(551,4501401918585793077279),(560,6774572422831445352318307389734982),(565,15089702383366206349318),(569,3383418),(571,3506298),(574,511805451490984386646572047264783700131874),(575,3473530),(576,28723535963),(581,69823657419017042332819571),(582,297135834935421606908727148568),(583,828762948696744074),(584,558506283419467848),(587,517946946456313882),(588,27716902971),(590,8191345281052122964082),(591,465561775529117575924051373723523234783266),(594,1837537374155546696),(597,102262836715550),(601,8191345281056015335538),(606,6899902034917157068915),(607,9298280537015010918515),(610,11745239182),(612,14942074387581001416719),(614,9335052420824926757018),(619,549472143847866394),(625,986406529921523826),(626,4501523500381562552346),(628,71946493673768975580257750110984880142),(629,58035302350015978734583834),(630,68727262109756),(631,12322888959833657434129),(632,2454456318477427859907135211257862),(634,16913260668),(635,1490998),(638,12617969311018801094687),(639,1425454),(642,11143175525098584399910),(646,12483526714),(647,1139547609419415666),(650,23757471843),(652,9298280541413661147251),(658,127007150391410),(661,28991971419),(664,4501469454986541129742),(666,16912613500),(668,36573843430029008950460454),(676,12886425658),(680,549505681972723768),(684,14630740083),(685,67103463626397587461988467),(686,9150670557826466250928),(688,562985691509047338),(692,1179726),(695,4501469454986473979918),(703,1573016),(704,119859250683934),(707,139104932307058),(712,2072817),(716,4501469473131100495894),(721,549456198714441742),(722,129755929501866),(724,12322888959833724805134),(733,1121520566325100658),(734,108202698242195238399959087),(738,986406526431354994),(740,563016481593196636),(744,119856431841311),(746,16624574865262352122691598),(750,10551893411576601034759),(753,65591900248760962237186188),(755,93698613726890970654892070),(760,1135033564565299302),(763,4501550551669362319416),(765,13872496536164938293303),(766,503638508551674704137137611096170661478434),(806,563009333223759931),(807,63475173277808086433841299),(820,1504313883555913798),(828,13577312604387052888111),(829,11437499272096353927190),(834,1747451634491129890),(835,282280554242613596177530372114),(839,31435871731116696058249230),(841,3514655),(842,3547451),(843,15436611686),(844,255041945181199821217651351566),(849,8855473083357954695207),(850,103367400792108542871592982),(854,3547423),(859,14020088513050675347485),(876,1974494),(877,12322934004626561294410),(878,11437526296992653131814),(879,119859653853307),(884,16624574905800796888285198),(887,3547447),(888,108208011521560239841525790),(891,3416379),(895,1121528814340046993),(898,9150621010532909899910),(899,16106790942),(907,106115221397649),(912,31131869222130632009891854),(917,3514703),(920,26297162157915291007500302),(922,16107700336),(923,132503701790865),(925,3514711),(928,16980541633),(931,119859250683982),(932,3514715),(933,8117274542246028517515),(934,100953866267447237009530894),(935,127005338419345),(938,3121505),(945,1914087023150120998),(955,2028471242300489109506482273075206),(958,1818799),(961,11142090152090762821673),(966,3416435),(967,3449203),(970,1121528813870252208),(972,121510599155912),(973,33798608175557174692179405292448497319086209163298),(977,126455515504777),(978,1067474068503216268),(981,136905372786896),(984,11142698173774585741350),(986,549505681167409232),(989,126449676247070),(990,121510733349021),(997,15973761226),(1002,1753174),(1013,15503081502),(1018,4462667441652123926058495919726737),(1022,15436284006),(1040,1071959527396614283),(1076,122607359090854),(1077,1585335794150318160),(1083,616563963369134864528970277043),(1085,124259780763823),(1086,10551893420373029634070),(1095,1062972119417757726),(1131,15532703509397612847191),(1136,129757540114602),(1150,1080983769819603056),(1160,12953444509),(1164,3449209),(1168,136903761952921),(1169,9335052420824927043738),(1170,8486484160886587252763),(1174,549501283120906319),(1176,136902151110809),(1178,3481959),(1184,27918860410),(1185,1135033562417815654),(1187,11142297321521979711530),(1188,828762948495417479),(1192,1292558934397468686),(1196,1540278906014588953),(1200,1121502422637977753),(1206,1035947773545898086),(1208,3514721),(1209,3481935),(1212,3449143),(1225,3481903),(1227,1697887849535553558),(1228,16980123793),(1230,3449175),(1232,3383639),(1238,3547439),(1239,26599578134329822517215302),(1242,12953551023),(1243,16980123823),(1247,3416445),(1249,12322934004626561294350),(1250,14020088512500852293692),(1260,3383631),(1266,2941271),(1268,1035945574924869696),(1271,16644571256),(1273,8080597228530393317516),(1275,9150670558927857172656),(1276,1035930179346415643),(1281,3481969),(1288,8486484158686758821927),(1294,1135043453391888414),(1299,1135009368933523471),(1304,13651694121256531943474),(1321,16107307089),(1325,106115489980561),(1329,3449191),(1330,129757540073547),(1335,14631305306),(1349,12550815898),(1356,999919527894032538),(1371,2028466291749516060052333485178886),(1373,16913006716),(1376,11437526317883373985814),(1393,1657386792527921231),(1412,8191340768109532520602),(1413,1573008),(1422,1892574),(1452,71939166783244619765596315),(1465,16174817467),(1479,138553095594014),(1485,139103053611165),(1489,1504264403250921486),(1497,132504104698001),(1524,1346631267655155746),(1527,11437499272096421175334),(1540,1572942),(1542,27381350499),(1553,105557411618831),(1564,8191340768108727459987),(1569,139104194674875),(1570,16980394159),(1580,2028466291749516073564784185065478),(1583,96217066512527),(1592,16175087791),(1601,8191345281055680061597),(1621,136903225057464),(1624,563016481593065532),(1627,11437499272096421175318),(1632,1035927975088218151),(1633,139104932995265),(1638,999917878962176023),(1648,11437373169657520111647),(1660,1139531114798768285),(1665,837770698042949747),(1667,15089981642828732096546),(1668,11585325462549315379253),(1682,27381252195),(1695,1085481869942857870),(1705,108202661326189092844003375),(1706,130857051857066),(1715,1071959527396614286),(1721,139104395952285),(1733,1139531662541144209),(1741,166029410197518),(1744,7674552679528794251400),(1746,16980336797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570227 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1a4c1ee8ccd02e9 0x13c4240823900fe 0x212c417803b13de 0x15da01cc01f114e) (w 0x11441be857b0a5e 0x1dfc1ee82570806 0x11cc11c81d90e92 0x9ec27b84e508ee)) (q (w 0x1cd412e84bf0a7e 0x20bc1a7803903f2 0x42458b9b0056 0x15241cf803b0976) (w 0x7c604800714de 0xae40ea402b8042 0x8f427f40398076 0x7ec0c580d70142))) (q (q (w 0x229c1a784eb05ca 0x152400c882f1096 0x2c0068061000e 0xac585839f0006) (w 0xe0a026c4f7003e 0x33c0b584550192 0xec24b803505ca 0x9c07f8454806b)) (q (w 0x46c3a580c90706 0xe427b804d006a 0x1842a48019000e 0xe7c001800b001a) (w 0xec39a802b1616 0x12013c021003e 0x4ac096819d002e 0xa9401a86dd196e)))) (q (q (q (w 0x10c427b804d04b2 0x18401f854901f6 0xe7c001800b001a 0x14ac377802b1616) (w 0x1600f800714de 0x11541c180c9009d 0x64003803b01de 0x2c0068b0b073e)) (q (w 0xd6015801f0006 0x1cd4013800513dd 0x1e92002c035003e 0x92c69f855d0316) (w 0xd608d838c804f 0x6400287ab004d 0xc005800d00c2 0xac00f8b0b073e))) (q (q (w 0x8401d80070916 0x58c028808c800b 0x2c00680610042 0x7c585839f0006) (w 0x1492013c0050056 0x3fc04e805700aa 0x3403080210032 0x1458580030016)) (q (w 0x1600f839f004e 0x7f410283750141 0x1422c834d0676 0x184010803b0032) (w 0x2c2c001800b001a 0xe7c01380c90056 0x8040384005803e 0x27405080370676))))) (q (q (q (q (w 0x32400281fb0316 0x34030802b004e 0xc00f839f1616 0x160058019000e) (w 0x7ec0b5818b0bc5 0xe5a013cb0b073e 0x20bc0a083c9078a 0x147c17589bf07ca)) (q (w 0x172465889410472 0x12c19e811b09fe 0x424086845b02c2 0x12ec585803b020a) (w 0x302423a833b0752 0x2e6c55d85ed0f32 0x11ec4f7839f08f2 0x5c014402b803e))) (q (q (w 0x212c1a7887d09e2 0x1a4c175833d105e 0x1204658845b0a3e 0x13fc0b081030b92) (w 0x27403680870316 0x302400082690056 0x9c25d8b9b1576 0x11d401080190076)) (q (w 0x1c537854908f2 0x34030847b13de 0x2c2c1cf80030016 0x2aea00bc01f000a) (w 0xe7c25d8b9b138a 0x9c01187f4804f 0x2c2c1cf8941137e 0x1540c585250047)))) (q (q (q (w 0x1c010801900ae 0x27bc23a84790676 0xc005800d08f6 0x5c172801f000a) (w 0xa62bd8362804f 0xe7c0308051075d 0x564011402b9616 0x2aec0a180290056)) (q (w 0x9c04e81090616 0x27bc030801705ca 0x2c2c537800d0676 0x11d423c847b073e) (w 0xc00f800b000a 0x15fc0108019000e 0x109c04f4005803e 0x6c2e2800c800f))) (q (q (w 0xe7c2a486df0c66 0xc00f8005000e 0x138c02b8da0800b 0x7cc3de800d006e) (w 0xbdc25984111532 0x15fc001803b027e 0x1400f8b0b073e 0x18400081668017)) (q (w 0x312000c0050276 0x341a58137018e 0xe7c2bf80050006 0xbfc0004017803e) (w 0xe7c00b8b0b0016 0xb82000c005003e 0x4ec0f382f104d6 0x19c17f81bb001a)))))) (q (q (q (q (q (w 0xe7c2bf80050006 0x6000801f1616 0x17d41e783e70349 0x1ed432084028007) (w 0xa7c1e3800307a2 0x15443bf879f054e 0x1a12001c46508e6 0xa8414e84e9029e)) (q (w 0x9d42044005862a 0x1e0a005c48d04e6 0xec281401783a6 0x6e1d687408033) (w 0x354c143824f0769 0x303413b401f8362 0xeaa010cc5906d2 0x24644bc899d00a6))) (q (q (w 0x2d443b833a8047 0x12a405c85bb06be 0x199419987cb070a 0x20cc04a8836804f) (w 0x70a014c8351076 0x340a015c0110476 0x1bc15c81bd00ba 0x1e5412287c68073)) (q (w 0x20cc1df87070796 0x1e409385a2807f 0xa9c0dc86bf0816 0x1bbc12c8cb7050e) (w 0xca4006404b8876 0x14fc193404d837e 0xf8429d82290166 0x152409f84bd009a)))) (q (q (q (w 0xcf41a383eb0096 0x21cc070844f09fa 0x11940c4884b06c2 0x1bc00a820b0cca) (w 0x1dfc585839f0a46 0x1f5423b873b08e6 0x12e01d85031812 0x54027c1bd0e9d)) (q (w 0x12c4f7405180de 0x102c17280468097 0xa0c26d86bf0cb6 0x36c07185eb143a) (w 0x9645f7843903a2 0x13dc14485fb0046 0x64c2328549009e 0x27bc0258827105e))) (q (q (w 0x148c03780150416 0x1e7c21e8b0b073e 0x1bbc21f86f708e6 0xec28187d50876) (w 0xa1c0d3874e8047 0x38421d86ef04b2 0xf82025c03b0faa 0x4fc25e804d047a)) (q (w 0x1bc00a804b0a92 0x14427b803b0a06 0xd52025c39f1616 0x69c31582271462) (w 0x88c143829b03b2 0x10fc3c68665196e 0x96401d843b0dde 0x111469285d8809b))))) (q (q (q (q (w 0x134219843501b6 0x11dc395852308ba 0xec3ea843f0f1a 0x10b4316404d84b2) (w 0x1cd42f3829b062a 0x2dc43486ff034e 0x11cc3bf8665047a 0xec3ea843b0dde)) (q (w 0x27ca027c03f105e 0xd6034816b006a 0x42411e8c5f0135 0x24840348035018e) (w 0x13415784bb009e 0xe401f854909ee 0x12c413882f0326 0x5460485030046))) (q (q (w 0x1d4c585839f00de 0x1522011c03b08e6 0x18bc31b84f519f2 0x541cf80230ab2) (w 0x38433d402380de 0xe633487ca806b 0x302463883450e6a 0x1bc00a86650d2e)) (q (w 0xec3ea8023083e 0xe7a011c4770e56 0x18dc27a854919f2 0x1bc00a85590c5e) (w 0x7941bb40238046 0x8bc1218bb3040a 0x2444117403f9222 0x26640be81848097)))) (q (q (q (w 0xfc02581eb1222 0x1bc00a802300de 0x296c0fb8348807f 0x54008804b0482) (w 0xfe01f802300de 0x27144478755055d 0x210c1028465099e 0x7ac4db82e51082)) (q (w 0x201c02589b50482 0xec01187d51222 0x8e0378015007e 0x44a01fc5410005) (w 0xf4006835f0176 0x12a415f8c45019a 0x31c419882b102ae 0x199419987cb089a))) (q (q (w 0x1bc00a80230076 0x5401180270032 0x183201ec01900de 0x15cc25684a3055a) (w 0x1134198887b188a 0x199419987cb03ca 0x1bc00a80230076 0x8c013803d0032)) (q (w 0x9e00c806f002a 0x99407381390c9d 0xa3c0cb800d07ee 0x541cf8b0b047a) (w 0xf6011801900de 0x1bc00a83d70385 0x136013803d0032 0xd244fb85670601))))))) (q (q (q (q (q (q (w 0xecc12283dd0bd6 0x1e7c41e82890066 0x11cc195844f0e76 0x18cc232834508ee) (w 0x27bc27b8c090d2e 0x8c3328b0b0a92 0xec3ea806f002a 0x13427a803d004e)) (q (w 0x34132848e8067 0x1bc4a48023051e 0x2c2c03782b9002a 0x5dc03740338066) (w 0x2a2a013c033004e 0x8f40448b590696 0x19940f088211ace 0x6403780150046))) (q (q (w 0xc8a00cc0271616 0x199411782410582 0x6403780150046 0x8c0e280188047) (w 0x8c0f5804a8047 0x5600c806f002a 0x6628a83690ecd 0x1df2011c2b51185)) (q (w 0x2f407c4027802a 0xce08c81130062 0x2c7201dc0150db1 0xaac365403d802a) (w 0x13601384fe8097 0x174c131825508f9 0x1e3c24c879f0bda 0x147c202404f887a)))) (q (q (q (w 0x37c02040518a42 0x2541a280d90d4a 0x1d2439d872b0d26 0x11a455b404188ee) (w 0x5c403f80790b32 0x43ea83b105a2 0x1f54234813280a7 0x842d440558002)) (q (w 0x16641c0817101be 0x298c23b872b0302 0x43ea83e9087a 0x2c41b482d48043) (w 0x5d42ee838f00f2 0x14a02bc73b0d26 0x10401782f30042 0x1d4c00087d508ca))) (q (q (w 0x11dc3a4873b08e6 0x22941a783931812 0xf445488a71096 0x972010c189115e) (w 0x16a438283bf00c6 0x113c395817109ee 0x15fc45484770b32 0x1f5445784651616)) (q (w 0x5400089e91142 0x14e26d8d72805f 0x1dfc3c080dd11ad 0xf74491405988ca) (w 0x19742f581550856 0x136c00087d50cae 0x8a42bd80f3002a 0x150402c82bd0806))))) (q (q (q (q (w 0xc402988ab04ba 0x136c24e8395001a 0x1c319800f1576 0x212c45089e9005e) (w 0xf4454839f1112 0x22bc2328b0b0afe 0x121c00087d50312 0xc8a006c0150042)) (q (w 0x97c18d400f8476 0x1dda010c229041a 0xcfc1a384fd0722 0x11dc39d844f125a) (w 0x1d9c1a8402f8092 0x11c091846b0556 0x10f43c78259092e 0x67431b843b0d2a))) (q (q (w 0x5bc1624031835e 0x26b40108031014e 0x10a414d843b0d2a 0x25e401a825901c2) (w 0x43ea8637087a 0x1742010c01109ee 0xb3437440318256 0x1f54070816f0596)) (q (w 0xb244a840478002 0x9fa024c5d502ea 0x10a4143829b034e 0x10ec34a843d12f2) (w 0x840d8803480bf 0x4400087d509ee 0x18607080ae8043 0x1d8c00cc1a30031)))) (q (q (q (w 0x1504143807d0dd6 0x23f40758a110e42 0x1064010406392da 0x2e8a032c02b09fe) (w 0x23cc4638465005e 0x19e473885111de 0xdc655815b0049 0x12d4584845d0066)) (q (w 0x2e8c1be802f0972 0x231c3ed82bb0792 0x239c47787fd13f2 0x1dfc0c384f70faa) (w 0x423b872b08e6 0x5bc08d803d0022 0xb1c2b74025802a 0x94033402f8362))) (q (q (w 0x11dc39584f70faa 0x5bc01e80110002 0x3840b781a1005e 0x25e427f84f70faa) (w 0x440008027087a 0x10dc2a082b2804b 0x132400c86f30a52 0xa1c142842304a2)) (q (w 0x5a4463884d1982 0x298c4bc8011061e 0x11dc349887d087a 0x3842d1807700fa) (w 0x9c27f80250067 0x1f5401e818300ca 0x9600884f70002 0x18402f82410061)))))) (q (q (q (q (q (w 0x96401084ff0b3a 0x9427b87d501c2 0x44000843d12f2 0xbc48884fe8043) (w 0x3840b7811d124a 0x25e401284f70faa 0xf40088001087a 0x401f87d4804b)) (q (w 0x9c01984fe805f 0x1f5401e8021004a 0x60c00884f70002 0x9601e802a8043) (w 0x27e44a184db1b15 0x11c3908063036a 0xf40c3802509fe 0x13dc00087d501c2))) (q (q (w 0x46c31c86370022 0xb2c091812702de 0x2072013c021059a 0xf446e89431b4a) (w 0x1d1c6d288148063 0x6c40248083144e 0x1f54070817d0062 0x9c00884f70002)) (q (w 0x8431c802509fe 0x1c5a010c0150db2 0x10f44bc82850536 0x3843e784ff0362) (w 0x1f540c3850d1222 0x21c401e88950002 0x1a1a012c0210022 0xa1c14280ad04de)))) (q (q (q (w 0x1ab4377887d1582 0x6c444682910e7a 0x2444070842709fe 0x224c00087d50a1a) (w 0x21c401e88951092 0x9400e889b0022 0x102c34d40218042 0x9e0098025810a)) (q (w 0x210404583df100d 0x63427f40319086 0x1f9c4988243049a 0xc943ea87bb12b2) (w 0x11dc395873b0062 0x20b425588331076 0x16a018c5910042 0x108c00c80e3003e))) (q (q (w 0x6c41a28d5307f6 0x10f4531843b0dde 0xfe00a84b48067 0x320a023c0150971) (w 0x5461c4049802a 0x18600a8b0880bf 0x1332031c0150365 0x542ad4065802a)) (q (w 0x1a600a832e80cf 0x48200ac01504e1 0x201c1778837005a 0x1ae2bd8a64805b) (w 0x242036c1bd09fd 0x82c136406f8416 0x1d647084fe80e3 0x13fa03bc20b0f45))))) (q (q (q (q (w 0x317c27f40798e9e 0x2162d284fe80fb 0x13fa043c4c509fd 0x3c27f402b8056) (w 0x22600087d4801f 0x134045c1b10de1 0x4255843d14c6 0x5e2046c0211076)) (q (w 0x6c42de85390786 0x1eec02c8ae30196 0x20e4413863b1066 0x20f42a0808908ca) (w 0x234243883b1082 0x524017408d8042 0x23e41c88271086 0x298c14d808b001d))) (q (q (w 0x2342c0843d0bee 0x20ec000883d011e 0xec04480211082 0x2fbc14d81d68117) (w 0x8441d81b1105a 0x10ec37780cb0036 0x2a00dc08b003a 0x15142a18369094a)) (q (w 0x16f40408bef0846 0x1f9c15d800f0362 0x270c36d8959008a 0x209c18788330f76) (w 0x1ebc307883b1072 0x267421d86ef08e6 0x11dc395843d14c6 0x3e421883d0112)))) (q (q (q (w 0x134022c0331065 0x20ec416801b001e 0x22c00e80890042 0x2240228031001f) (w 0x8400e883b105a 0x15a200dc08b0056 0x1abc0cd809309de 0xa1c09780e307ea)) (q (w 0xc3c12c8413012e 0x108c23b872b104e 0x1bbc41d802b0362 0x53441b801d0876) (w 0x210c416801b005a 0x224045800f1986 0x7401580450042 0x20ec41680890116))) (q (q (w 0xbc467400f8042 0x231446488cd109a 0x20ac01e800e8037 0x222007c0210022) (w 0xae25580218bee 0xabc044822d093d 0x1e9c4ec89a112e2 0xb62a083c10f3e)) (q (w 0x18e401684650111 0xac41987070042 0x2104413882d107a 0x3c00682891076) (w 0x16e2010c59104f2 0x5ec1df850904c2 0xbcc29f8439082a 0x22411485fb08ca)))))))) (q (q (q (q (q (q (q (w 0x11dc18b879f0e76 0x20f42ca883308e6 0x52442182eb011e 0x20ec41782890042) (w 0x3413c882d1082 0x108c0024021801e 0x148428d85d28057 0xc607183f4805b)) (q (w 0x3c34b81b10bcd 0x2a402540458112 0x10c009819f03be 0x251c5f78281050a) (w 0x1e6a009c1b10a62 0x214412c8bef05ce 0x8c41458013112a 0x228461189c28097))) (q (q (w 0x1cac00788a91156 0x22e010801d08ee 0x1b6a009c2310025 0x1ae446867900d6) (w 0xb414380310d09 0xa7403582590846 0x67c0ec80130542 0x6c429889470086)) (q (w 0x8c420f8021003a 0xa8414e85fc8063 0x214447382590096 0x743078031112a) (w 0xc6044863b0042 0x1a8c464802b17dd 0xc442988e9112e 0x1dfc38082790116)))) (q (q (q (w 0x10ec37789ad08e6 0x10f43c784770e56 0x224010801d009a 0x3c6a98c088057) (w 0xc6044843d14c6 0x3c01885870835 0x9e411f8511003a 0xae026802b0042)) (q (w 0x11dc39580391155 0x193425d81fa8063 0x1d46aa857b040e 0x158424b81d90236) (w 0x30241a2803105d6 0x96455d836b0112 0x7400786970a92 0xe620f802b0042))) (q (q (w 0x302404588270009 0x96401a8423005a 0x1a5c2a480450362 0x10ec3778089001e) (w 0x7401c843d0f1e 0x2c21440058042 0x141c2968057035a 0x127c070851102de)) (q (w 0x20bc01889c310d6 0x1d4c45388ab04ba 0x1cec39584730f5e 0x2aec21e8a6308ee) (w 0x30241a2857f01f6 0x1182005c4870112 0x141c231864d0afa 0x1cd4383886b093e))))) (q (q (q (q (w 0x14404483450312 0x183c243800b05d6 0x1cac23987af0ea6 0x1a5c55d84770e76) (w 0x10f45318c090302 0x1fc0bf400b8112 0x22ac41789c301c2 0x11dc3958089114e)) (q (w 0x2146848446805b 0xdf41bf857b08c6 0x1b6c326892d10d6 0x1cd45c7870709da) (w 0x11cc3a980890312 0x11dc395843b0d2a 0x2c537802d05d6 0x152455d8c090302))) (q (q (w 0xac307800f0d2e 0x10f45318089000a 0x2e1b58021003a 0x1a5c2a480331811) (w 0x740448005001e 0xf401d800b0042 0x108406383ee800b 0x2e26d806502ca)) (q (w 0x21a010c74d0429 0x162015c00900fa 0x54420680070c72 0x1c1c031802b0462) (w 0x1427b80891616 0x20cc4178827105a 0x34420883b0a82 0x1b403c402b801e)))) (q (q (q (w 0x1242016c00509ee 0x14dc2888263009e 0x2040988235067a 0x14fc2a6802100f6) (w 0x8c433c81290732 0x264c4b9873b005a 0x11dc02a87b50efe 0x1fac003849908fe)) (q (w 0x20e4413882d0b36 0x1c1c419800f105e 0x34420808908ca 0x3c585802b001e) (w 0x1e007800d107a 0xae4002807109ed 0x1427b800f0afe 0x502006c04d000e))) (q (q (w 0x3c604882f04ba 0x124c0238a6e8043 0x2aec17584d70236 0x16c22e83dd0a1e) (w 0xa4c067824f0b32 0xd142bf82b9052e 0x19e2015c37d0112 0x76428885770af6)) (q (w 0x30241a287b10a5a 0xaa016c089001e 0x1b6c1be802d034e 0x24d4026800d0042) (w 0x11fc501899312e6 0x30242a48697068a 0x1427b8089001e 0x1cd401e8007003a)))))) (q (q (q (q (q (w 0xb0c002c03b001e 0x360f48004800f 0x12007c13f0009 0xb84002401d85be) (w 0xae18180048043 0x12016c2e30009 0x2dcc002403185fe 0xd61f880048067)) (q (w 0x1201cc0490009 0x17c002404592c2 0x12e00385048093 0x12027c2f90009) (w 0x4d400240518e6e 0x15e033800480ab 0x1202ccc430009 0x1c343405b80ba))) (q (q (w 0x17e17e800480bb 0x77a031c2dd0009 0xeec0024007800e 0x1600a800480cb) (w 0x5647186311201 0xa02003cbe9000d 0x692033c253053a 0x264c2b780170992)) (q (w 0x764016401788fe 0x93c12d8253002e 0x229c0d88ce1050e 0x10f44bc88a91096) (w 0x13dc044818901c2 0x10c0034017809a 0x19c10882150542 0x20bc0d880130462)))) (q (q (q (w 0x5c41388391076 0x11fc4c9873509ee 0xd4026843d12f2 0x15fc015800a8027) (w 0x2aec005c001073e 0xd400985590c5e 0x17342ea40138076 0x7e00f838e802f)) (q (w 0x1adc403800f00c5 0x3c1cf402d809e 0x154117400b8016 0x13c02281ec809f) (w 0x6c400b8730808b 0x308c45489e90b46 0x3c027401781c2 0x1ca031c03d0026))) (q (q (w 0x18c2ac85a300aa 0x13404484f701c2 0x18e01e80130236 0x13dc0008189002d) (w 0x4c08d804d0112 0x16a00bc063007a 0x1dc08b405b8572 0x33c22e82b900b6)) (q (w 0x104352809513de 0x1a5c604857f14de 0x51423b873b0022 0x2242ac843d0f1e) (w 0x57c04e40418002 0x24024803700de 0xfc034805700c2 0x50416883bf06fa))))) (q (q (q (q (w 0x15fc55d800f0c5e 0x2241a28001073e 0x1a5c026800b0106 0x446048b0b007a) (w 0x366c0204009802e 0x242ac843b135a 0x4401e8c090106 0x82004c04d002e)) (q (w 0x238a00bc00d0062 0x213c46e88df005e 0x20dc16780288043 0x224000811b001e) (w 0x7401585188053 0x4e00982b9001a 0x18bc2ac800b1085 0x4c0a8400b8012))) (q (q (w 0x2c41787070052 0x134004857f073e 0xb2005c03b007a 0x12ec5c784c708fa) (w 0xef40ca854d053e 0x11cc3cf87af0006 0x4427b8839104e 0x17c50e88430c5e)) (q (w 0x11442084650002 0xcc41e40038112 0xe004800b0006 0x20f2004c345003d) (w 0x24026400b8076 0x4e00185868013 0xc199859b00b1 0x9744f489ae803b)))) (q (q (q (w 0x14c1ee837d1812 0x426d8039000a 0x4c4f7808908ca 0x265c1e04005873e) (w 0x1ab409281748053 0x14a406a877100ba 0xa9c68387670a2a 0x15040148003053e)) (q (w 0x384232804d0362 0x14a44f284fc8057 0x1d9c264851507d2 0xa9c0018d07034a) (w 0x1340d88029053e 0x11942a0802b01c2 0x7434b800514de 0x27bc044884b114e))) (q (q (w 0xe7c2c887350026 0x92002c4f70312 0x26b410a89470086 0x1ea407180db068a) (w 0x15042fd80290a72 0xa2411884650362 0x209c41787eb1076 0x27bc2c88735000a)) (q (w 0xc1cf804d0026 0x22427b8b0b0126 0x2674531801e800b 0x270c39687270dde) (w 0x1346048c2313d2 0x38434b80890002 0x4e27b803d0112 0x624009803b0e69))))))) (q (q (q (q (w 0x25cc33480468027 0xa1c1db86eb07ba 0x741278016803b 0x3c026883b0362) (w 0x5e00187eb0f76 0x1b2c3b889ad0095 0x36c00c82ab1aa6 0x1a6403d8081002e)) (q (w 0x22439a87070462 0x20ec0d8882f104e 0xe7c02684f70fd6 0xe7c60480510006) (w 0x6200bc0131616 0x246a9808101b6 0x1a004c003009a 0x9a003c2a1053a))) (q (q (w 0x24003828501b6 0x8c410885310086 0x2c02681b10112 0x25e44ce8a631326) (w 0x5c16b843d08fe 0x1427b8b0b0126 0x20ec4178839104e 0x1600180130fd6)) (q (w 0x14001800d00c9 0x402f4003873e 0x11400140018006 0x1e01a8002800b) (w 0x1c007804f0005 0x2602a8002800f 0xa5400a85410d1d 0xc008804d0be2)))) (q (w 0x231c011801a8017 0x2c46d8020801b 0xc4c006811501a2 0x1404484f70a6a) (w 0xc0088a53007a 0x2403980070002 0x3b009a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h48 h55 h59 h79 h84 h86 h90 h95 h97 h103 h112 h117 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3937,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u86 (R u82 Z1115 82) 86),Z2103,Z2994⟩,⟨⟨Z319,Z4046,Z319,Z319⟩,(R (R Z1363 u31 31) u59 59),(R Z2270 u112 112),Z3319⟩,⟨⟨Z594,Z4167,Z594,Z594⟩,(R u86 Z1535 86),(R u127 Z2420 127),Z3614⟩,⟨(R u16 Z783 16),Z1867,(R (R Z2778 u22 22) u53 53),Z3828⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1178,(R u98 Z2152 98),Z3111⟩,⟨⟨(R Z403 u80 80),(R Z4067 u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1399,Z2303,Z3441⟩,⟨Z628,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3670⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),Z2859,Z3860⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3979 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1216,Z2197,Z3194⟩,⟨⟨(R u65 Z450 65),(R Z4103 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1444 u84 84) u90 90),(R u48 Z2332 48),Z3503⟩,⟨Z663,Z1752,Z2652,Z3733⟩,⟨Z963,(R u48 Z2013 48),Z2912,Z3886⟩⟩,⟨⟨⟨Z275,Z4023,Z275,Z275⟩,Z1273,Z2226,(R u63 Z3232 63)⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,(R Z1498 u125 125),(R Z2376 u112 112),Z3559⟩,⟨(R Z718 u80 80),(R u34 Z1811 34),(R u117 Z2727 117),Z3765⟩,⟨(R u86 Z1051 86),Z2067,Z2958,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 Z1126 86),(R Z2112 u97 97),(R (R Z3015 u90 90) u114 114)⟩,⟨⟨Z332,Z4050,Z332,Z332⟩,Z1369,Z2281,Z3325⟩,⟨Z606,Z1542,(R u48 (R u16 Z2450 16) 48),Z3633⟩,⟨(R u48 (R u16 Z787 16) 48),(R u117 Z1898 117),(R u117 Z2787 117),Z3832⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3963 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R u98 Z2160 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4073,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1404,Z2313,Z3464⟩,⟨Z633,(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3684⟩,⟨Z922,(R u98 Z1948 98),(R Z2881 u55 55),Z3864⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3985,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u86 Z1223 86),Z2203,Z3199⟩,⟨⟨Z498,(R Z4110 u103 103),Z498,Z498⟩,Z1465,(R u48 Z2342 48),Z3521⟩,⟨(R Z668 u79 79),Z1765,Z2656,Z3739⟩,⟨(R (R Z967 u81 81) u84 84),(R u48 Z2019 48),Z2920,Z3898⟩⟩,⟨⟨⟨Z288,Z4030,Z288,Z288⟩,(R (R Z1282 u81 81) u90 90),Z2231,(R u63 Z3265 63)⟩,⟨⟨Z542,Z4145,Z542,Z542⟩,Z1503,(R Z2381 u112 112),Z3575⟩,⟨Z722,(R u98 Z1827 98),(R u117 Z2736 117),Z3784⟩,⟨(R u117 (R u86 Z1058 86) 117),Z2077,(R (R Z2964 u123 123) u125 125),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3946,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3085⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4055,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R Z1388 u95 95),Z2285,Z3335⟩,⟨(R Z613 u80 80),(R u16 Z1618 16),Z2488,Z3641⟩,⟨(R u48 (R u16 Z792 16) 48),(R u34 Z1910 34),(R u86 Z2794 86),Z3840⟩⟩,⟨⟨⟨Z172,(R Z3967 u79 79),Z172,Z172⟩,Z1191,Z2170,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z426 1),Z4078,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1415,(R Z2323 u125 125),Z3473⟩,⟨Z639,(R u34 Z1723 34),Z2624,Z3703⟩,⟨Z935,Z1959,Z2898,Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4005,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1236,(R Z2217 u123 123),Z3220⟩,⟨⟨Z518,Z4116,Z518,Z518⟩,(R Z1470 u31 31),Z2354,Z3539⟩,⟨Z703,Z1782,Z2678,Z3756⟩,⟨(R u18 Z974 18),(R u48 Z2028 48),(R Z2933 u59 59),Z3903⟩⟩,⟨⟨⟨Z307,Z4034,Z307,Z307⟩,(R u18 Z1293 18),Z2247,(R u63 Z3269 63)⟩,⟨⟨Z554,Z4155,Z554,Z554⟩,Z1513,(R u63 (R u48 Z2390 48) 63),Z3582⟩,⟨(R u16 Z729 16),(R u98 Z1837 98),(R (R u117 Z2747 117) u125 125),Z3792⟩,⟨(R u117 Z1065 117),Z2088,Z2969,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1161,(R u34 Z2134 34),(R Z3092 u59 59)⟩,⟨⟨Z392,Z4062,Z392,Z392⟩,(R (R Z1393 u95 95) u123 123),Z2297,Z3352⟩,⟨(R Z617 u80 80),Z1643,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3654⟩,⟨(R u48 (R u16 Z797 16) 48),(R u34 Z1922 34),(R u127 Z2841 127),Z3848⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z3973 u79 79),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R Z1203 u22 22),(R Z2191 u59 59),(R u63 Z3140 63)⟩,⟨⟨(R u65 Z443 65),Z4091,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1430,(R Z2328 u125 125),Z3493⟩,⟨Z651,(R u98 Z1739 98),(R Z2642 u123 123),Z3721⟩,⟨Z940,(R Z1982 u55 55),Z2908,Z3882⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4018,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1248,(R Z2221 u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,Z1490,Z2364,Z3550⟩,⟨Z707,Z1799,(R (R Z2695 u84 84) u114 114),Z3761⟩,⟨Z1023,(R (R Z2058 u103 103) u112 112),(R Z2938 u59 59),Z3910⟩⟩,⟨⟨⟨Z315,Z4039,Z315,Z315⟩,Z1341,Z2258,(R u63 Z3273 63)⟩,⟨⟨(R Z564 u79 79),Z4163,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u86 Z1528 86),(R u63 Z2398 63),Z3595⟩,⟨(R u16 Z779 16),(R u98 Z1841 98),(R (R u117 Z2752 117) u125 125),Z3816⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2094,Z2989,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3938,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u86 (R u82 Z1119 82) 86),Z2106,Z2997⟩,⟨⟨Z320,Z4047,Z320,Z320⟩,(R (R Z1364 u31 31) u59 59),(R Z2271 u112 112),Z3321⟩,⟨Z595,Z1536,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3619⟩,⟨(R u48 (R u16 Z784 16) 48),(R Z1877 u53 53),(R u117 Z2781 117),Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1179 u95 95),(R u98 Z2154 98),Z3112⟩,⟨⟨(R Z404 u80 80),Z4068,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1400,Z2304,Z3445⟩,⟨Z630,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2594,Z3680⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),Z2871,Z3861⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3980 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1217,Z2198,Z3195⟩,⟨⟨(R u65 Z452 65),(R Z4104 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1447,(R u48 Z2333 48),Z3506⟩,⟨Z664,Z1754,Z2653,Z3735⟩,⟨(R (R Z964 u81 81) u84 84),Z2014,Z2917,Z3895⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4024,(R u86 Z281 86),(R u86 Z281 86)⟩,Z1274,(R u48 Z2228 48),(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63)⟩,⟨⟨Z532,Z4131,Z532,Z532⟩,(R (R Z1499 u95 95) u125 125),(R Z2377 u112 112),Z3560⟩,⟨(R Z719 u80 80),(R u34 Z1813 34),(R u117 Z2729 117),Z3771⟩,⟨(R u86 Z1052 86),Z2068,(R (R Z2959 u123 123) u125 125),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3943,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,(R Z2114 u97 97),(R (R Z3016 u90 90) u114 114)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4051,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1370,Z2282,Z3327⟩,⟨Z607,(R u86 Z1546 86),(R u48 (R u16 Z2453 16) 48),Z3635⟩,⟨(R u16 Z789 16),(R (R Z1900 u97 97) u103 103),(R u117 (R u86 Z2788 86) 117),Z3833⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3964 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1187,(R u98 Z2161 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4075,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1407,Z2315,Z3465⟩,⟨Z634,(R u34 (R u1 Z1668 1) 34),(R (R Z2619 u55 55) u59 59),Z3686⟩,⟨Z924,(R u98 Z1949 98),(R Z2883 u55 55),Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3987,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u86 Z1224 86),Z2207,Z3200⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z4111 u103 103),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1466,(R u48 Z2343 48),Z3524⟩,⟨(R Z670 u79 79),Z1770,Z2664,Z3741⟩,⟨(R u18 Z971 18),(R u48 Z2020 48),Z2922,Z3900⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4031,(R u86 Z293 86),(R u86 Z293 86)⟩,(R (R Z1285 u81 81) u90 90),(R u48 Z2235 48),(R u63 Z3266 63)⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,Z1504,Z2382,Z3577⟩,⟨(R Z723 u80 80),(R u98 Z1828 98),(R u117 Z2738 117),Z3787⟩,⟨(R u117 (R u86 Z1059 86) 117),Z2080,Z2965,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3947,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3086⟩,⟨⟨Z353,Z4057,Z353,Z353⟩,(R (R Z1389 u95 95) u123 123),Z2294,Z3337⟩,⟨(R Z614 u80 80),(R u16 Z1620 16),(R Z2511 u53 53),Z3644⟩,⟨(R u48 (R u16 Z793 16) 48),(R u34 Z1911 34),(R u86 Z2795 86),Z3841⟩⟩,⟨⟨⟨Z174,(R (R Z3969 u79 79) u103 103),Z174,Z174⟩,Z1192,Z2174,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z437 65),(R Z4079 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1420,(R Z2325 u125 125),Z3488⟩,⟨Z640,(R u34 (R Z1729 u2 2) 34),Z2630,Z3706⟩,⟨Z936,Z1962,Z2904,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4009,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1239,Z2218,Z3222⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,(R Z1471 u31 31),Z2361,Z3540⟩,⟨Z704,Z1792,Z2679,Z3758⟩,⟨(R u18 Z981 18),(R u48 Z2031 48),(R Z2934 u59 59),(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z308,Z4035,Z308,Z308⟩,(R u18 Z1299 18),Z2252,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z558,Z4156,Z558,Z558⟩,Z1516,(R u63 (R u48 Z2392 48) 63),Z3586⟩,⟨Z735,(R u98 Z1838 98),(R (R u117 Z2748 117) u125 125),Z3794⟩,⟨(R u117 Z1069 117),Z2089,Z2971,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3953,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,(R u98 Z2145 98),(R Z3093 u59 59)⟩,⟨⟨(R Z400 u80 80),Z4063,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1394,Z2299,Z3384⟩,⟨Z618,(R (R Z1653 u80 80) u95 95),(R u34 (R u18 Z2551 18) 34),Z3661⟩,⟨(R u16 Z798 16),(R u98 Z1932 98),(R u127 (R u117 Z2843 117) 127),Z3849⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z3975 u79 79),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u86 Z1210 86),(R Z2193 u59 59),Z3177⟩,⟨⟨(R u65 Z446 65),Z4095,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1439,Z2329,Z3495⟩,⟨Z652,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2645 u123 123),Z3722⟩,⟨Z960,(R Z1983 u55 55),(R Z2909 u128 128),Z3883⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4019,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1251,(R Z2222 u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R (R Z1495 u95 95) u125 125),Z2365,Z3551⟩,⟨Z715,(R u34 Z1801 34),(R (R Z2696 u84 84) u114 114),Z3762⟩,⟨Z1037,(R (R Z2059 u103 103) u112 112),Z2946,Z3912⟩⟩,⟨⟨⟨Z316,Z4040,Z316,Z316⟩,Z1343,Z2259,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,Z1529,(R u63 Z2399 63),Z3596⟩,⟨(R u16 Z780 16),Z1850,Z2753,Z3817⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2096,Z2990,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3939,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u86 (R u82 Z1120 82) 86),Z2109,Z3003⟩,⟨⟨Z322,Z4048,Z322,Z322⟩,(R (R Z1366 u31 31) u59 59),(R Z2275 u112 112),Z3323⟩,⟨Z600,(R u86 Z1540 86),(R u48 Z2446 48),Z3620⟩,⟨(R u16 Z785 16),(R u117 Z1886 117),(R u117 Z2782 117),Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3960,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1180 u95 95),(R u98 Z2157 98),Z3113⟩,⟨⟨(R Z405 u80 80),Z4069,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1401,Z2306,Z3460⟩,⟨Z631,(R (R Z1658 u80 80) u128 128),Z2597,Z3682⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z1943 98),Z2872,Z3862⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3981,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1218,Z2200,Z3196⟩,⟨⟨Z455,(R Z4106 u103 103),Z455,Z455⟩,Z1455,Z2339,Z3510⟩,⟨(R Z666 u79 79),Z1763,Z2654,Z3737⟩,⟨(R (R Z965 u81 81) u84 84),(R u48 Z2016 48),Z2918,Z3896⟩⟩,⟨⟨⟨Z282,Z4026,Z282,Z282⟩,Z1277,(R u48 Z2229 48),(R u127 Z3260 127)⟩,⟨⟨Z534,Z4132,Z534,Z534⟩,Z1500,(R Z2378 u112 112),Z3572⟩,⟨(R Z720 u80 80),Z1824,(R u117 Z2732 117),Z3773⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2070,(R (R Z2960 u123 123) u125 125),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3944,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1130,(R Z2115 u97 97),(R (R Z3017 u90 90) u114 114)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4053 u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1375,Z2283,Z3328⟩,⟨Z611,(R Z1549 u90 90),(R u48 (R u16 Z2454 16) 48),Z3637⟩,⟨(R u48 (R u16 Z790 16) 48),Z1905,(R u117 (R u86 Z2789 86) 117),Z3835⟩⟩,⟨⟨⟨Z139,(R Z3965 u79 79),Z139,Z139⟩,Z1189,(R u98 Z2163 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4076,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1412,Z2317,Z3467⟩,⟨Z637,(R u34 (R u1 Z1669 1) 34),(R (R Z2620 u55 55) u59 59),Z3688⟩,⟨Z926,(R u98 Z1950 98),(R Z2884 u55 55),Z3868⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3993 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1228,Z2209,Z3201⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4112 u103 103),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1467,(R u48 Z2344 48),Z3536⟩,⟨Z671,Z1780,Z2665,Z3745⟩,⟨(R u18 Z972 18),Z2021,Z2931,Z3901⟩⟩,⟨⟨⟨Z300,Z4032,Z300,Z300⟩,(R (R Z1286 u81 81) u90 90),(R u48 Z2240 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z547,Z4151,Z547,Z547⟩,Z1507,(R u63 (R u48 Z2385 48) 63),Z3578⟩,⟨(R u16 Z725 16),(R u98 Z1829 98),(R u117 Z2739 117),Z3789⟩,⟨Z1063,Z2083,Z2966,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3949 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3087⟩,⟨⟨(R u16 Z361 16),Z4059,(R u16 Z361 16),(R u16 Z361 16)⟩,(R (R Z1390 u95 95) u123 123),Z2295,Z3339⟩,⟨Z615,(R u16 Z1623 16),(R Z2513 u53 53),Z3649⟩,⟨(R u48 (R u16 Z795 16) 48),(R u34 Z1916 34),(R u127 (R u117 Z2834 117) 127),Z3842⟩⟩,⟨⟨⟨Z176,(R Z3970 u79 79),Z176,Z176⟩,Z1200,Z2179,(R u63 Z3136 63)⟩,⟨⟨(R u65 Z440 65),Z4081,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1426,(R Z2326 u125 125),Z3489⟩,⟨Z643,(R u98 Z1735 98),Z2636,Z3716⟩,⟨Z937,Z1971,(R Z2906 u128 128),Z3880⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4015,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1242,(R Z2219 u123 123),Z3223⟩,⟨⟨Z522,Z4120,Z522,Z522⟩,(R Z1473 u31 31),Z2362,Z3542⟩,⟨Z705,(R (R Z1794 u97 97) u103 103),Z2681,Z3759⟩,⟨(R u18 Z985 18),Z2053,(R Z2935 u59 59),Z3907⟩⟩,⟨⟨⟨Z310,Z4036,Z310,Z310⟩,(R u18 Z1303 18),Z2253,(R u63 Z3271 63)⟩,⟨⟨(R Z559 u79 79),Z4157,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1519,(R u63 Z2394 63),Z3589⟩,⟨(R Z750 u31 31),(R u98 Z1839 98),(R (R u117 Z2750 117) u125 125),Z3810⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2091,Z2977,(R Z3928 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1176 u95 95),(R u98 Z2148 98),(R Z3094 u59 59)⟩,⟨⟨(R Z401 u80 80),Z4064,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1395,Z2300,Z3424⟩,⟨Z621,(R (R Z1654 u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3665⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),(R u127 (R u117 Z2847 117) 127),Z3854⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),(R Z3977 u79 79),(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,(R u86 Z1211 86),(R Z2195 u59 59),Z3183⟩,⟨⟨(R u65 Z447 65),Z4099,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1441 u84 84) u90 90),(R u48 Z2330 48),Z3496⟩,⟨Z653,Z1746,(R Z2646 u123 123),Z3724⟩,⟨Z961,(R Z1984 u55 55),(R Z2910 u128 128),Z3884⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4020,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1259,Z2223,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z529,Z4127,Z529,Z529⟩,(R (R Z1496 u95 95) u125 125),Z2374,Z3553⟩,⟨Z716,(R u34 Z1802 34),(R (R Z2697 u84 84) u114 114),Z3763⟩,⟨(R (R Z1046 u22 22) u53 53),Z2064,Z2947,Z3914⟩⟩,⟨⟨⟨Z317,Z4042,Z317,Z317⟩,Z1344,Z2265,Z3317⟩,⟨⟨(R u16 Z571 16),Z4165,(R u16 Z571 16),(R u16 Z571 16)⟩,Z1530,(R u63 Z2401 63),Z3604⟩,⟨(R u48 (R u16 Z781 16) 48),Z1852,Z2767,Z3823⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2100,Z2991,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3940 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 (R u82 Z1121 82) 86),(R Z2111 u97 97),(R (R Z3013 u90 90) u114 114)⟩,⟨⟨Z329,Z4049,Z329,Z329⟩,(R (R Z1367 u31 31) u59 59),Z2276,Z3324⟩,⟨Z605,(R u86 Z1541 86),(R u48 (R u16 Z2448 16) 48),Z3632⟩,⟨(R u48 (R u16 Z786 16) 48),(R u117 Z1888 117),(R u117 (R u86 Z2783 86) 117),Z3831⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3961 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1181 u95 95),(R u98 Z2158 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4071,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1403,Z2307,Z3463⟩,⟨Z632,(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3683⟩,⟨Z917,(R u98 Z1944 98),(R Z2880 u55 55),Z3863⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3983,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u86 Z1222 86),Z2201,Z3198⟩,⟨⟨Z486,(R Z4108 u103 103),Z486,Z486⟩,Z1464,(R u48 Z2341 48),Z3517⟩,⟨(R Z667 u79 79),Z1764,Z2655,Z3738⟩,⟨(R (R Z966 u81 81) u84 84),Z2017,Z2919,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4028,(R u86 Z287 86),(R u86 Z287 86)⟩,Z1280,(R u48 Z2230 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z541,Z4141,Z541,Z541⟩,Z1501,(R Z2379 u112 112),Z3574⟩,⟨(R Z721 u80 80),(R u98 Z1826 98),(R u117 Z2733 117),Z3774⟩,⟨(R u86 Z1057 86),Z2076,(R (R Z2961 u123 123) u125 125),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3945,Z88,Z88⟩,Z1141,Z2117,Z3071⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4054,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1381,Z2284,Z3333⟩,⟨(R Z612 u80 80),Z1606,(R u48 Z2456 48),Z3639⟩,⟨(R u16 Z791 16),(R u34 Z1906 34),Z2793,Z3837⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z3966 u79 79),(R Z163 u2 2),(R Z163 u2 2)⟩,Z1190,Z2166,(R u63 Z3125 63)⟩,⟨⟨(R u1 Z424 1),Z4077,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1413,Z2320,Z3469⟩,⟨Z638,(R u34 Z1719 34),Z2623,Z3697⟩,⟨Z934,Z1955,Z2897,Z3873⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3997,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1235,Z2214,Z3203⟩,⟨⟨Z512,(R Z4113 u103 103),Z512,Z512⟩,(R Z1469 u31 31),(R u48 Z2345 48),Z3538⟩,⟨(R u16 Z674 16),Z1781,Z2670,Z3749⟩,⟨(R u18 Z973 18),(R u48 Z2025 48),Z2932,Z3902⟩⟩,⟨⟨⟨Z306,Z4033,Z306,Z306⟩,(R u18 Z1290 18),(R u48 Z2242 48),(R u63 Z3268 63)⟩,⟨⟨Z548,Z4154,Z548,Z548⟩,Z1510,(R u63 (R u48 Z2388 48) 63),Z3579⟩,⟨(R u16 Z726 16),(R u98 Z1836 98),(R u117 Z2745 117),Z3791⟩,⟨(R u117 Z1064 117),Z2086,Z2968,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),Z3091⟩,⟨⟨Z386,Z4061,Z386,Z386⟩,(R (R Z1392 u95 95) u123 123),Z2296,Z3341⟩,⟨(R Z616 u80 80),(R Z1628 u31 31),(R u117 Z2525 117),Z3651⟩,⟨(R u48 (R u16 Z796 16) 48),(R u34 Z1917 34),(R u127 Z2837 127),Z3847⟩⟩,⟨⟨⟨Z185,(R Z3971 u79 79),Z185,Z185⟩,Z1202,Z2185,(R u63 Z3137 63)⟩,⟨⟨(R u65 Z441 65),Z4083,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1427,(R Z2327 u125 125),Z3491⟩,⟨Z650,(R u98 Z1736 98),(R Z2641 u123 123),Z3719⟩,⟨Z938,(R Z1979 u55 55),(R Z2907 u128 128),Z3881⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4017,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1247,(R Z2220 u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z524,Z4121,Z524,Z524⟩,Z1479,Z2363,Z3543⟩,⟨Z706,(R (R Z1795 u97 97) u103 103),Z2690,Z3760⟩,⟨Z995,Z2056,(R Z2936 u59 59),Z3908⟩⟩,⟨⟨⟨Z314,(R Z4038 u103 103),Z314,Z314⟩,(R u18 Z1306 18),Z2257,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R Z561 u79 79),Z4162,(R Z561 u79 79),(R Z561 u79 79)⟩,(R Z1521 u22 22),(R u63 Z2396 63),Z3591⟩,⟨(R u16 Z778 16),(R u98 Z1840 98),(R (R u117 Z2751 117) u125 125),Z3813⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2093,Z2978,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1177 u95 95),(R u98 Z2151 98),(R Z3096 u59 59)⟩,⟨⟨Z402,Z4065,Z402,Z402⟩,Z1398,Z2302,Z3427⟩,⟨Z622,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u34 (R u18 Z2560 18) 34),Z3668⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),(R u127 Z2850 127),Z3858⟩⟩,⟨⟨⟨Z194,(R Z3978 u79 79),Z194,Z194⟩,(R u86 Z1212 86),(R Z2196 u59 59),Z3184⟩,⟨⟨(R u65 Z449 65),Z4101,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1442 u84 84) u90 90),(R u48 Z2331 48),Z3500⟩,⟨Z654,Z1751,Z2647,Z3726⟩,⟨Z962,Z2011,(R Z2911 u128 128),Z3885⟩⟩,⟨⟨⟨Z244,(R Z4022 u103 103),Z244,Z244⟩,Z1260,(R u48 Z2224 48),(R Z3228 u125 125)⟩,⟨⟨Z530,Z4129,Z530,Z530⟩,(R (R Z1497 u95 95) u125 125),Z2375,Z3555⟩,⟨Z717,(R u34 Z1810 34),(R (R Z2699 u84 84) u114 114),Z3764⟩,⟨(R (R Z1048 u22 22) u53 53),Z2065,Z2948,Z3915⟩⟩,⟨⟨⟨Z318,Z4044,Z318,Z318⟩,Z1349,Z2269,Z3318⟩,⟨⟨Z593,Z4166,Z593,Z593⟩,(R u86 Z1534 86),(R u63 Z2402 63),Z3613⟩,⟨(R u16 Z782 16),Z1854,(R (R Z2776 u22 22) u53 53),Z3826⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2102,Z2992,Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
