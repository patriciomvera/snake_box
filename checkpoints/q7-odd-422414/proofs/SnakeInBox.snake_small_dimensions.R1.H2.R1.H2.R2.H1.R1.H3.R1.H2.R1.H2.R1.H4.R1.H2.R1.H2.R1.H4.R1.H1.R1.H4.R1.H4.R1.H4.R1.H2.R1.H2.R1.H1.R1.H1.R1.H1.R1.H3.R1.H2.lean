import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2253289 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16643981342) (lf 155655) (lf 155655)) (lf 88859811120682653817520134) (lf 63227757748243) (lf 136905574121688)) (node (node (lf 1171471) (lf 136353267253326) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 136903762043093) (lf 3244321)) (node (lf 117110136348821) (lf 1414163272302936090) (lf 729121) (lf 3490135)) (node (lf 119857170497674) (lf 15638143177) (lf 139104396091565) (lf 3539327))) (node (node (node (lf 10134560903) (lf 548910) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 981902380739747986) (lf 139104664395965)) (node (node (lf 79174434898054) (lf 138553095848026) (lf 79174434898054) (lf 79174434898054)) (lf 16241811602) (lf 12765570287955625000986) (lf 3211569)) (node (lf 47832446984199) (lf 1135011022027194524) (lf 1908841) (lf 3408231)) (node (lf 121508719730829) (lf 113813212455051) (lf 1990771) (lf 136349106503696))) (node (node (node (lf 900812294115631238) (lf 827446) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 16443449557) (lf 3195139)) (node (node (lf 792721505079378056) (lf 136355548954736) (lf 792721505079378056) (lf 792721505079378056)) (lf 12685058197) (lf 68725718605853) (lf 3359035)) (node (lf 119307280507017) (lf 1745101) (lf 136905372803273) (lf 3309933)) (node (lf 18144022470681) (lf 14832738507) (lf 68727329415221) (lf 133051108442136))) (node (node (node (lf 13624270987) (lf 16643981370) (lf 13624270987) (lf 13624270987)) (lf 25841409253391) (lf 118761685926086) (lf 3277077)) (node (lf 10403111059) (lf 11511025036863824265240) (lf 1135028616763703452) (lf 3162439)) (node (lf 50029725442067) (lf 127008023109831) (lf 68727060930667) (lf 3408249)) (node (lf 434217) (lf 113813011087502) (lf 1135043461982863540) (lf 133051376877596)))) (node (node (node (node (lf 1204363) (lf 475171) (lf 1204363) (lf 1204363)) (lf 3288670247) (lf 102158438020455122562727954) (lf 1121530463204868280)) (node (node (lf 43433863553039) (lf 126458199326806) (lf 43433863553039) (lf 43433863553039)) (lf 32439284441139) (lf 136903762043033) (lf 3260709)) (node (lf 17044108140563) (lf 68723570860085) (lf 1982694) (lf 3440987)) (node (lf 33537319477269) (lf 1663051) (lf 1135039063399170220) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 827438) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 5973385299) (lf 139104597278908)) (node (node (lf 1187857) (lf 16241279077) (lf 1187857) (lf 1187857)) (lf 7852171315) (lf 121510733439131) (lf 3309875)) (node (lf 117657945956498) (lf 1515697) (lf 66527500754985) (lf 3539303)) (node (lf 8117414157133615939724) (lf 129207314800843) (lf 1666395641519685682) (lf 10200834072))) (node (node (node (lf 1812062219) (lf 16241279030) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 9003002018649834406036) (lf 3326211)) (node (node (lf 1812111379) (lf 138555109113976) (lf 1812111379) (lf 1812111379)) (lf 31339772796967) (lf 6241755165) (lf 3178813)) (node (lf 119309428007049) (lf 56630687899719) (lf 1117024664621465800) (lf 3441009)) (node (lf 2214830105) (lf 14832738445) (lf 112434676543674628493180980) (lf 10469269532))) (node (node (node (lf 7453250302387237781643) (lf 14630469699) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360112928808026126) (lf 118761685827734) (lf 3522841)) (node (lf 14161240211) (lf 136901614280857) (lf 778327) (lf 3293515)) (node (lf 50029859659795) (lf 1035941177416278150) (lf 68727060930637) (lf 3187075)) (node (lf 1482925) (lf 647185) (lf 2039929) (lf 376862)))) (node (node (node (node (lf 2617319431) (lf 15435874339) (lf 2617319431) (lf 2617319431)) (lf 7046832169) (lf 133605361361107) (lf 68727329235005)) (node (node (lf 25840603750407) (lf 136353804124246) (lf 25840603750407) (lf 25840603750407)) (lf 63225610002451) (lf 977398781112287384) (lf 3211559)) (node (lf 47830836387863) (lf 11658900734476825231388) (lf 958565) (lf 3244381)) (node (lf 86322065875085) (lf 58829979639883) (lf 7584194609) (lf 113259361976336))) (node (node (node (lf 7305658333200028598407) (lf 16241279022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 7852499029) (lf 8658067577)) (node (node (lf 79724190736521) (lf 133056342933606) (lf 79724190736521) (lf 79724190736521)) (lf 93091568025198314593337364) (lf 120960977617050) (lf 3424567)) (node (lf 31338296188951) (lf 581699) (lf 108807751456828358694338600) (lf 3342697)) (node (lf 18144022454287) (lf 1053955576194228362) (lf 134706483585203) (lf 10201096216))) (node (node (node (lf 5033385995) (lf 13825065018) (lf 5033385995) (lf 5033385995)) (lf 12685025453) (lf 12617996333166656897094) (lf 3514795)) (node (lf 3422773267) (lf 1396146674501828646) (lf 121510733455517) (lf 3350935)) (node (lf 7969822186296669536392) (lf 98530627489893313900199942) (lf 1925227) (lf 3424627)) (node (lf 88521223381137) (lf 5302214727) (lf 136905641320629) (lf 10469531676))) (node (node (node (lf 95118293049483) (lf 16241279043) (lf 95118293049483) (lf 95118293049483)) (lf 62125695688721) (lf 5973401673) (lf 3490077)) (node (lf 15944596496403) (lf 136901614182553) (lf 6376087631) (lf 3162451)) (node (lf 50031738707987) (lf 7047028807) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 56628003282983) (lf 598033) (lf 13872528070710125199448) (lf 13825064990)))) (node (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 120410953375891) (lf 14020102025498824769596)) (node (node (lf 81605370651179753903570950) (lf 128657491050586) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 133602810945683) (lf 1794139) (lf 3440943)) (node (lf 47832446984211) (lf 16980091053) (lf 1612345848116068390) (lf 3490145)) (node (lf 103914654638221) (lf 99740291179273090748661770) (lf 132506990739632) (lf 126453501706256))) (node (node (node (lf 92919001391241) (lf 548918) (lf 92919001391241) (lf 92919001391241)) (lf 90068884532266470469812234) (lf 14832804051) (lf 1056889)) (node (node (lf 6493974569610265067656) (lf 133056611369066) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443154611) (lf 6241869909) (lf 3178809)) (node (lf 84122774184073) (lf 696397) (lf 132506789404841) (lf 3457387)) (node (lf 10551960966121102983182) (lf 7315497035) (lf 68727597867123) (lf 10201374744))) (node (node (node (lf 11476770955) (lf 15435874362) (lf 11476770955) (lf 11476770955)) (lf 15906218125) (lf 119311441748167) (lf 3244303)) (node (lf 10134659219) (lf 1515577) (lf 139103053717661) (lf 3227973)) (node (lf 17044376608787) (lf 127007486189767) (lf 199018785882154) (lf 3309941)) (node (lf 319523) (lf 13893189830) (lf 139104933028021) (lf 10469810204))) (node (node (node (lf 112711552868493) (lf 126457662455886) (lf 112711552868493) (lf 112711552868493)) (lf 16174686381) (lf 5973385241) (lf 3473695)) (node (lf 117108257235091) (lf 33539064422427) (lf 6375989279) (lf 3359063)) (node (lf 120407060603019) (lf 7047028745) (lf 132507057873069) (lf 3408255)) (node (lf 56628003266567) (lf 63227757764691) (lf 136905641238745) (lf 15435874334))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449566) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11275657350) (lf 63228026183699) (lf 136905574121656)) (node (node (lf 17043571204107) (lf 138552290541646) (lf 17043571204107) (lf 17043571204107)) (lf 16174686353) (lf 119311441764505) (lf 3178789)) (node (lf 954862087250813074) (lf 1414162721943142426) (lf 12987084340327049003040) (lf 3539287)) (node (lf 1286173) (lf 14564270217) (lf 132507057627309) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 13825065006) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 1089988771796639890) (lf 139104127525053)) (node (node (lf 113259362508938) (lf 15435874405) (lf 113259362508938) (lf 113259362508938)) (lf 1482805) (lf 12765570287955624935450) (lf 3309873)) (node (lf 118207768879251) (lf 1548473) (lf 66528037642343) (lf 3424615)) (node (lf 6936696433977169445004) (lf 129207314784459) (lf 64329148424243) (lf 138548129792016))) (node (node (node (lf 900812294652502150) (lf 15435874358) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 14564368533) (lf 3227907)) (node (node (lf 792721505079361672) (lf 138554572243056) (lf 792721505079361672) (lf 792721505079361672)) (lf 16443220149) (lf 8389369941) (lf 3391803)) (node (lf 101715094446217) (lf 14228750536) (lf 136905372803241) (lf 3342701)) (node (lf 2214846493) (lf 15906480331) (lf 68727597867093) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 16912449594) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417126) (lf 972895731106496662) (lf 3375385)) (node (lf 12013723795) (lf 11511308765289616048152) (lf 1135028616763637916) (lf 3211591)) (node (lf 32437539397643) (lf 118211393151111) (lf 62129722712109) (lf 3424633)) (node (lf 10773348927599370633250) (lf 647245) (lf 1117027414004367540) (lf 136349911810076)))) (node (node (node (node (lf 9799024774) (lf 13825064995) (lf 9799024774) (lf 9799024774)) (lf 3825541159) (lf 120410953392339) (lf 2072701)) (node (node (lf 25840603750411) (lf 128657222615126) (lf 25840603750411) (lf 25840603750411)) (lf 63225878454323) (lf 136903762026649) (lf 3309861)) (node (lf 30238247673875) (lf 33539064438813) (lf 1982698) (lf 3473755)) (node (lf 51131384569877) (lf 50033081294923) (lf 1974385) (lf 9664053264))) (node (node (node (lf 13355835527) (lf 15435874350) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 6241820755) (lf 139104060407996)) (node (node (lf 2214731791) (lf 16912449637) (lf 2214731791) (lf 2214731791)) (lf 4094107701) (lf 121510733373595) (lf 3424565)) (node (lf 117657945956486) (lf 1515681) (lf 66528037642313) (lf 3178857)) (node (lf 8117414155484147122316) (lf 120410416439435) (lf 203417369329714) (lf 10200924184))) (node (node (node (lf 2885804043) (lf 16643981366) (lf 2885804043) (lf 2885804043)) (lf 11879686315) (lf 1761367) (lf 3350935)) (node (lf 3422724115) (lf 31339772796951) (lf 8389369885) (lf 3244349)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 1080992019110232232) (lf 3482023)) (node (lf 2214830097) (lf 15906480269) (lf 112434676557187076642734132) (lf 10469359644))) (node (node (node (lf 86321394720907) (lf 15435874371) (lf 86321394720907) (lf 86321394720907)) (lf 1450033) (lf 118211594469526) (lf 3244315)) (node (lf 14161436819) (lf 12416524441) (lf 778319) (lf 3342667)) (node (lf 32437673615371) (lf 1035945575462789254) (lf 68727060930605) (lf 3219847)) (node (lf 12081004712) (lf 925773) (lf 66528306077785) (lf 442398)))) (node (node (node (node (lf 1543626759) (lf 15704342563) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 120410819158163) (lf 68726792364093)) (node (node (lf 43432789794823) (lf 138552827412566) (lf 43432789794823) (lf 43432789794823)) (lf 92484965266054652776169490) (lf 1117012018962530456) (lf 3309863)) (node (lf 47832447000599) (lf 12685058205) (lf 1892455) (lf 3318163)) (node (lf 103914386186389) (lf 50033081278475) (lf 13577380161132188991536) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 16643981358) (lf 84122371432583) (lf 84122371432583)) (lf 32438747488267) (lf 6241820693) (lf 8658067569)) (node (node (lf 97316511015053) (lf 136354877866086) (lf 97316511015053) (lf 97316511015053)) (lf 12416622771) (lf 120960977551514) (lf 3473719)) (node (lf 48932092846103) (lf 614467) (lf 108807751488355205353373736) (lf 3359083)) (node (lf 18144022421519) (lf 1053962173263995018) (lf 16309182643) (lf 113259898847256))) (node (node (node (lf 5033517067) (lf 14362001466) (lf 5033517067) (lf 5033517067)) (lf 11879686285) (lf 12617996333166656897046) (lf 3547567)) (node (lf 5570256915) (lf 1396146674501828630) (lf 139103053766861) (lf 3547567)) (node (lf 7969822190145161576584) (lf 98531217785703672605851654) (lf 199018853261386) (lf 3506547)) (node (lf 10805813401) (lf 5302214671) (lf 139104664576213) (lf 113260167282716))) (node (node (node (lf 112710479093899) (lf 117661569302606) (lf 112710479093899) (lf 112710479093899)) (lf 11215841098488869093392) (lf 8120901719) (lf 3359007)) (node (lf 46731190542357) (lf 1116994424494424216) (lf 6376087583) (lf 3277139)) (node (lf 50031738707979) (lf 729161) (lf 110016824881924623227781164) (lf 3539325)) (node (lf 56628540153895) (lf 925713) (lf 13872528070710125199416) (lf 14362001438)))) (node (node (node (node (lf 4764917767) (lf 16912449571) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 133605092909203) (lf 14020102025498287898684)) (node (node (lf 81605370723237347941498886) (lf 131956025983066) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12081062034) (lf 51133398278219) (lf 3457327)) (node (lf 30238650327047) (lf 16980091037) (lf 196819494158374) (lf 3514795)) (node (lf 103914386137229) (lf 99740291233316286277107722) (lf 16175169712) (lf 128652524994576))) (node (node (node (lf 110511187435657) (lf 13825065014) (lf 110511187435657) (lf 110511187435657)) (lf 11544125578) (lf 16443416787) (lf 1056881)) (node (node (lf 720655664502898824) (lf 136355146301546) (lf 720655664502898824) (lf 720655664502898824)) (lf 12685090997) (lf 6241869901) (lf 3211577)) (node (lf 101715094462613) (lf 11953940565911115726914) (lf 136904835915977) (lf 3539307)) (node (lf 10551960966121102950414) (lf 761933) (lf 66528306159701) (lf 126454038577176))) (node (node (node (lf 13624254603) (lf 15704342586) (lf 13624254603) (lf 13624254603)) (lf 8707709976289488486540) (lf 119311441748119) (lf 3326223)) (node (lf 10403094675) (lf 66524279136309) (lf 139103053652125) (lf 3260741)) (node (lf 32437673631771) (lf 113812943986823) (lf 15906726091) (lf 3342709)) (node (lf 352291) (lf 113813011087502) (lf 136905641074869) (lf 126454307012636))) (node (node (node (lf 112711552966797) (lf 128656685744206) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833297) (lf 8120901705) (lf 3490079)) (node (lf 99516339626131) (lf 32439015923739) (lf 761945) (lf 3408215)) (node (lf 85772310036618) (lf 14564270279) (lf 139104127639757) (lf 3441023)) (node (lf 56628540137479) (lf 63228026200147) (lf 136905641238713) (lf 15704342558))))) (node (node (node (node (node (lf 1138823) (lf 376867) (lf 1138823) (lf 1138823)) (lf 15436406918) (lf 102157552558725185994768402) (lf 136905573990584)) (node (node (lf 25840603766799) (lf 119861129461846) (lf 25840603766799) (lf 25840603766799)) (lf 1080961228892078224) (lf 136903762043081) (lf 3195173)) (node (lf 954862087519248530) (lf 1548349) (lf 16309379303) (lf 3359067)) (node (lf 33537319477275) (lf 15638012041) (lf 1080994218401956012) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 14362001454) (lf 13355786375) (lf 13355786375)) (lf 12416524425) (lf 1089990970819895442) (lf 139104597410012)) (node (node (lf 113259362508934) (lf 15704342629) (lf 113259362508934) (lf 113259362508934)) (lf 3825639475) (lf 12765570287405265141786) (lf 3326257)) (node (lf 118207768879239) (lf 1548465) (lf 62129454243881) (lf 3457383)) (node (lf 8117288054694580748428) (lf 120410282221707) (lf 203417436708946) (lf 85772107743256))) (node (node (node (lf 1138699) (lf 15704342582) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 16443482325) (lf 3260675)) (node (node (lf 1204243) (lf 136355683172466) (lf 1204243) (lf 1204243)) (lf 16443154581) (lf 6241820701) (lf 3506491)) (node (lf 119307280490633) (lf 1630279) (lf 132506789159081) (lf 3285391)) (node (lf 2214846489) (lf 13758980237) (lf 68727597867061) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 13825065027) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417102) (lf 118761685926038) (lf 3424537)) (node (lf 14161207443) (lf 12416622745) (lf 1135028616360984732) (lf 3342663)) (node (lf 50031738724379) (lf 127007486173319) (lf 68726792478797) (lf 3449251)) (node (lf 1417385) (lf 647241) (lf 1135041812513849524) (lf 138548935098396)))) (node (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 7046766631) (lf 133605092925651) (lf 68727329366109)) (node (node (lf 43432789794827) (lf 131955757547606) (lf 43432789794827) (lf 43432789794827)) (lf 32439284424723) (lf 136903761928345) (lf 3326245)) (node (lf 17044108140551) (lf 68723570860077) (lf 860261) (lf 3490139)) (node (lf 85837127663781805736280084) (lf 58829174317131) (lf 7584194665) (lf 9664118800))) (node (node (node (lf 11208417415) (lf 15704342574) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 7852433491) (lf 1056863)) (node (node (lf 3288473615) (lf 128658296356966) (lf 3288473615) (lf 3288473615)) (lf 7852204085) (lf 120410684874907) (lf 3359031)) (node (lf 117657878806662) (lf 1450145) (lf 66528037642281) (lf 3211625)) (node (lf 8117414157133615890572) (lf 129206509461643) (lf 16443662547) (lf 10200989720))) (node (node (node (lf 5033287691) (lf 16912449590) (lf 5033287691) (lf 5033287691)) (lf 12684992683) (lf 48934106587207) (lf 3449251)) (node (lf 1812127763) (lf 31339772698647) (lf 105181121517887267174711324) (lf 3277117)) (node (lf 7969714099905612644488) (lf 47834057990151) (lf 1117020816129196200) (lf 3359091)) (node (lf 2214797329) (lf 1062970472097464460) (lf 139104933028083) (lf 10469425180))) (node (node (node (lf 95117487743115) (lf 15704342595) (lf 95117487743115) (lf 95117487743115)) (lf 62125695688749) (lf 1777753) (lf 3375389)) (node (lf 7748434236364146507923) (lf 16711622825) (lf 778271) (lf 3457359)) (node (lf 50029859659787) (lf 1646665) (lf 68726792233005) (lf 3375485)) (node (lf 1368103) (lf 630801) (lf 66528306077753) (lf 475166)))) (node (node (node (node (lf 2617368583) (lf 16107044899) (lf 2617368583) (lf 2617368583)) (lf 7046766601) (lf 133604958691475) (lf 14020102025498824900700)) (node (node (lf 43433863536647) (lf 14630559834) (lf 43433863536647) (lf 43433863536647)) (lf 92487031301390908245950482) (lf 1117012018962432152) (lf 3309867)) (node (lf 30238650327059) (lf 16980091061) (lf 196819561537606) (lf 3375457)) (node (lf 103914386186381) (lf 58829979607051) (lf 132507057856689) (lf 119856431841296))) (node (node (node (lf 92919001325703) (lf 16912449582) (lf 92919001325703) (lf 92919001325703)) (lf 58827831894059) (lf 7852433429) (lf 1056893)) (node (node (lf 97316511015049) (lf 138553901154406) (lf 97316511015049) (lf 97316511015049)) (lf 12685058227) (lf 120410617757850) (lf 3506487)) (node (lf 84628054252200188107210772) (lf 680003) (lf 136905372803303) (lf 3391851)) (node (lf 17044242358287) (lf 1679437) (lf 134156727763122) (lf 117657945423896))) (node (node (node (lf 9597722763) (lf 14630469690) (lf 9597722763) (lf 9597722763)) (lf 15906250925) (lf 12617996333166656798742) (lf 3383707)) (node (lf 5570453523) (lf 1396146674501730326) (lf 121510733389981) (lf 3178821)) (node (lf 7969822190145161560200) (lf 98531217821732469624815622) (lf 199018853261354) (lf 3539315)) (node (lf 10805813393) (lf 5302181903) (lf 139104664576181) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 119860592590926) (lf 95118293082253) (lf 95118293082253)) (lf 11216124826914660876304) (lf 5973401625) (lf 3408159)) (node (lf 10182981059645553156114) (lf 33539064487979) (lf 6376054863) (lf 3293523)) (node (lf 85232590831888008332066826) (lf 860233) (lf 139104396091627) (lf 3359103)) (node (lf 30239724199943) (lf 1728595) (lf 13872528070710125068344) (lf 14630469662)))) (node (node (node (node (lf 4765048839) (lf 442414) (lf 4765048839) (lf 4765048839)) (lf 15637749927) (lf 133605361344659) (lf 139104664527069)) (node (node (lf 113809185431691) (lf 133055537627226) (lf 113809185431691) (lf 113809185431691)) (lf 16241819827) (lf 51133398278171) (lf 3522863)) (node (lf 47830836371463) (lf 139100905971869) (lf 15638257863) (lf 3539297)) (node (lf 121506572181645) (lf 120410416455883) (lf 16175136944) (lf 131951059927056))) (node (node (node (lf 110512261177481) (lf 14362001462) (lf 110512261177481) (lf 110512261177481)) (lf 1417261) (lf 14295916693) (lf 3162371)) (node (node (lf 792713258540826760) (lf 138554169589866) (lf 792713258540826760) (lf 792713258540826760)) (lf 12416622741) (lf 8389369947) (lf 3277113)) (node (lf 119307280507029) (lf 1679561) (lf 136904835915945) (lf 3178861)) (node (lf 10551960965571011592206) (lf 893005) (lf 66528306159669) (lf 128653061865496))) (node (node (node (lf 10403045515) (lf 16107044922) (lf 10403045515) (lf 10403045515)) (lf 26941189349415) (lf 119311441649815) (lf 3490067)) (node (lf 12013707411) (lf 66524279136297) (lf 1135028616763703500) (lf 3293509)) (node (lf 50029859676187) (lf 127008023060679) (lf 129758144315562) (lf 3252619)) (node (lf 417827) (lf 13893189774) (lf 139104664330421) (lf 128653330300956))) (node (node (node (lf 918828891648401546) (lf 131955220676686) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879653521) (lf 5973286937) (lf 3522847)) (node (lf 99516339658901) (lf 1414163272303001642) (lf 6241853473) (lf 3424599)) (node (lf 119857237680274) (lf 15638012103) (lf 139104127639725) (lf 3473791)) (node (lf 88858040197222780681601030) (lf 63228026216531) (lf 136905641107641) (lf 16107044894))))) (node (node (node (node (node (lf 1204359) (lf 442403) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 102158438002440724053245970) (lf 136904768684216)) (node (node (lf 43432789811215) (lf 14362124374) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 119311441666201) (lf 3227941)) (node (lf 1237015) (lf 33539064504349) (lf 1917158) (lf 3391835)) (node (lf 51129237069845) (lf 1044953874296258696) (lf 1135037413930401964) (lf 9663922192))) (node (node (node (lf 10134610055) (lf 14630469678) (lf 10134610055) (lf 10134610055)) (lf 15637881001) (lf 1744981) (lf 139104597409980)) (node (node (lf 113259295359110) (lf 16107044965) (lf 113259295359110) (lf 113259295359110)) (lf 4094074931) (lf 121510733439179) (lf 3162419)) (node (lf 83573018345606) (lf 1548449) (lf 66527500755017) (lf 3506535)) (node (lf 8117414157133615939732) (lf 129206375243915) (lf 203417436708914) (lf 10200793112))) (node (node (node (lf 1006739467) (lf 16107044918) (lf 1006739467) (lf 1006739467)) (lf 7315267629) (lf 14832803989) (lf 3293443)) (node (node (lf 1543675923) (lf 138554706460786) (lf 1543675923) (lf 1543675923)) (lf 9002857885867424759956) (lf 8389369933) (lf 3522875)) (node (lf 119309428007061) (lf 47834058006599) (lf 136904835670185) (lf 3375473)) (node (lf 2214846481) (lf 15906611405) (lf 112434528969722038816768052) (lf 10469228572))) (node (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (lf 1360113478899384334) (lf 972895731106496662) (lf 3490073)) (node (lf 12013756563) (lf 16711622837) (lf 778331) (lf 3162443)) (node (lf 32437673615379) (lf 127008023044231) (lf 68726792478765) (lf 3506553)) (node (lf 1482921) (lf 925775) (lf 1135043461982617780) (lf 286750)))) (node (node (node (node (lf 1006706695) (lf 14630469667) (lf 1006706695) (lf 1006706695)) (lf 3825606697) (lf 118211795902611) (lf 68727329366077)) (node (node (lf 43433863536651) (lf 133055269191766) (lf 43433863536651) (lf 43433863536651)) (lf 63225878470707) (lf 1117012018962530504) (lf 3162407)) (node (lf 30238650343447) (lf 68723570860061) (lf 893029) (lf 3539291)) (node (lf 85837127663781805736280076) (lf 58829979623499) (lf 62129722695729) (lf 9664151568))) (node (node (node (lf 13355901063) (lf 16107044910) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 7852466261) (lf 25636634718)) (node (node (lf 3288604689) (lf 131956831289446) (lf 3288604689) (lf 3288604689)) (lf 7852236853) (lf 120960977617098) (lf 3408183)) (node (lf 1253401) (lf 103366442483872) (lf 108807456308923179341512744) (lf 3309929)) (node (lf 18144022454295) (lf 129207314768011) (lf 16443662515) (lf 10201022488))) (node (node (node (lf 2885902347) (lf 548922) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 48934106587159) (lf 3482023)) (node (lf 5570224147) (lf 30239992635415) (lf 139103053766869) (lf 3309885)) (node (lf 7969822190145161576596) (lf 56630687883271) (lf 1117024664621220008) (lf 3391859)) (node (lf 10625473221738958618640) (lf 1695823) (lf 136905641320661) (lf 10469457948))) (node (node (node (lf 112709673787531) (lf 16107044931) (lf 112709673787531) (lf 112709673787531)) (lf 62125695688745) (lf 5973401685) (lf 3391773)) (node (lf 1220629) (lf 16711622809) (lf 6376087639) (lf 3490127)) (node (lf 50031738740763) (lf 598087) (lf 110016382146554406048989228) (lf 3391869)) (node (lf 30239724216359) (lf 925769) (lf 66528305946681) (lf 548894)))) (node (node (node (node (lf 4764852231) (lf 16241279011) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 133605361377491) (lf 14020102025498824900668)) (node (node (lf 43433863667727) (lf 126458467762266) (lf 43433863667727) (lf 43433863667727)) (lf 92487031319405306755432466) (lf 1117012018828214424) (lf 3408175)) (node (lf 47830836371475) (lf 12684992669) (lf 196819561537574) (lf 3408225)) (node (lf 121506572230797) (lf 99739700883462732043010058) (lf 16175169768) (lf 9664503824))) (node (node (node (lf 110511187370119) (lf 475190) (lf 110511187370119) (lf 110511187370119)) (lf 58827831861259) (lf 14564368595) (lf 8658034801)) (node (node (lf 97316510998665) (lf 131957099724906) (lf 97316510998665) (lf 97316510998665)) (lf 12148170901) (lf 1810525) (lf 3522871)) (node (lf 84628054252200188107210760) (lf 696393) (lf 132506789404873) (lf 3441003)) (node (lf 10551960966121102983190) (lf 630859) (lf 2007157) (lf 119856968712216))) (node (node (node (lf 10403029131) (lf 827450) (lf 10403029131) (lf 10403029131)) (lf 15906349229) (lf 12617996332616565440534) (lf 3211535)) (node (lf 82814444134824463330082835) (lf 1396146124410372118) (lf 139103053766813) (lf 3195205)) (node (lf 1269787) (lf 118211393167559) (lf 1630362445917274154) (lf 3277173)) (node (lf 10805780625) (lf 12322848423038629232654) (lf 139104933028053) (lf 119857237147676))) (node (node (node (lf 112710479126669) (lf 13825253454) (lf 112710479126669) (lf 112710479126669)) (lf 11879686289) (lf 8120901717) (lf 3440927)) (node (lf 86321931657363) (lf 33539064487963) (lf 6376054815) (lf 3342675)) (node (lf 120407060603027) (lf 598025) (lf 132507057873101) (lf 3383707)) (node (lf 56628540203047) (lf 50033618231379) (lf 13872528070709319761976) (lf 827422)))) (node (node (node (node (lf 9597689991) (lf 475182) (lf 9597689991) (lf 9597689991)) (lf 12416589993) (lf 1089990970954121427) (lf 139104664527037)) (node (node (lf 113809185431687) (lf 136354072559706) (lf 113809185431687) (lf 113809185431687)) (lf 133052988022930) (lf 12765570287955625001034) (lf 3178801)) (node (lf 47832447049751) (lf 139100905906333) (lf 127558852591782) (lf 3359079)) (node (lf 121508719730837) (lf 129206509478091) (lf 132506990739632) (lf 133050571571216))) (node (node (node (lf 110512261243017) (lf 14630469686) (lf 110512261243017) (lf 110512261243017)) (lf 3288703019) (lf 14832836821) (lf 3187075)) (node (node (lf 792721505079378060) (lf 133057014022256) (lf 792721505079378060) (lf 792721505079378060)) (lf 16443187381) (lf 6241869853) (lf 3309881)) (node (lf 101715094462601) (lf 1745097) (lf 128108608430249) (lf 3244397)) (node (lf 1318945) (lf 630797) (lf 68727329415253) (lf 131951596797976))) (node (node (node (lf 11476787339) (lf 16241279034) (lf 11476787339) (lf 11476787339)) (lf 26941189349391) (lf 118211661586583) (lf 3178773)) (node (lf 14161191059) (lf 66524279136281) (lf 995415378645057692) (lf 3342661)) (node (lf 32437539397651) (lf 118210990497927) (lf 1941613) (lf 3375481)) (node (lf 368681) (lf 13893157006) (lf 1135043461982863572) (lf 131951865233436))) (node (node (node (lf 918828892453707914) (lf 133054732320846) (lf 918828892453707914) (lf 918828892453707914)) (lf 16174686377) (lf 8120901657) (lf 3178785)) (node (lf 117108525703317) (lf 1414163272303001626) (lf 761889) (lf 3473751)) (node (lf 119857237680266) (lf 13490512009) (lf 139104396091597) (lf 3506559)) (node (lf 88859811084653856798556166) (lf 50033618214931) (lf 136904835801273) (lf 16241279006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c2465c41708c1 0xcc428a45718a1e 0x233e0ec8516919b 0x1c7a468c08504c9) (w 0x1ddc339471f8eee 0x234e3b286988ce7 0x1efa46ac05f07b9 0x6da46bc8c108fe)) (q (w 0x17c05048d982de 0x23763b2876291b7 0x1d263b187650e91 0xd0a3b1c02707bd) (w 0x148c2f848df890e 0x225c0b7885891c3 0x2396339871491c7 0x239e32a87750c5d))) (q (q (w 0x1c52474c08107b9 0x1ddc3ba48eb8eee 0x23be317871511db 0x1b02478c71f0ebd) (w 0xfcc3c346c18eee 0x1a2a47ac7fd11e7 0xcec0f186dd0e26 0x23e6327872491ef)) (q (w 0x23b43af48fb8a36 0x238447ec62f11db 0x24061d484ae91ff 0xf62481c34507b1) (w 0x1841ef490586c2 0x24261d08342920f 0x12cc485c05d07b9 0x243e1cf83dc921b)))) (q (q (q (w 0x194c33e49118686 0x245604f83de9227 0xf7a48bc1f704c5 0x1dfc31749198052) (w 0x18bc32987809237 0x1d2c33c467d8cfa 0xd141ef491d8d36 0x494234491f8102)) (q (w 0x248e0b781b89243 0x249627384ed0fe9 0x1fb4493c23504c9 0xd843cc49298fd2) (w 0x1da4353492b8f26 0x78c14a86830d4f 0x24b615f85e6852b 0x18c42e283090c2d))) (q (q (w 0x71408781ba925f 0x24ce159829a9263 0x93e126824f0c4d 0x6a249ac5750b2d) (w 0x122430349378636 0x24ee2e685b49273 0x1c5a49ec31b10c5 0x180249fc76f0ee2)) (q (w 0xbac0aa49418a82 0x195632a876c9287 0x1c624a2c31b1005 0x1d2c37647198e36) (w 0x1bbe38d86ee8ddb 0x1fd24a3c64d0d61 0x5e4005494989de 0x1ddc382494b82ee))))) (q (q (q (q (w 0x1b124a6c7150e0b 0x1dc4361494f8ca2 0x1c324a9c67512a3 0x252c42a494f929e) (w 0x255e3bd862e92ab 0x2566269839d0965 0x1a6a46fc48311bd 0x240be495b8c9e)) (q (w 0x1ddc356417d82fe 0x257614382fe82ff 0xb544afc6510d69 0x1d9437e49618cf6) (w 0x11544b2c67712c7 0x25a63bb86f892cf 0x4b24b5c9470ced 0x1d2c3be496d81c2))) (q (q (w 0x1a6e317869b12df 0x194c34e497184ce 0x25ce26983428d3b 0x25d641e84731095) (w 0x1dba4bbc9690e29 0xbbc0aa49798ee2 0x1946328867a92f7 0x1a124bec4890c09)) (q (w 0x25fe0f186bb0ed6 0x1a324c0c6d50675 0x1812325c1e30c96 0x2544357468d8b9a) (w 0x1c1a4c1c2d705fe 0x261e37d89858ee2 0xf7a4c4c36107bd 0x1c8c28c498b86ae)))) (q (q (q (w 0x263e2e68600931b 0x26324c8c6ed0cf1 0x14d4444464d8c9a 0x18e4400498d911a) (w 0x26562bf859a9327 0x1ac24cbc6391095 0x67c08246b191a6 0x2820cfc2c1088e)) (q (w 0x234e1ef83d900c2 0x1fca4ccc9670375 0x13cc44249499292 0x12ba4a4c94909ee) (w 0x148c28c499b8756 0x13a427687f2933b 0x268627687f8933f 0x6ea4d1c6391165))) (q (q (w 0x11924d2c267123a 0x1672207c483081e 0x1f6a10ec217043a 0x269e42c87f902b6) (w 0x19ec3bfc71b0efd 0x26a633e81ba8cf7 0x26ae31d86391181 0x142a4d6c3810b39)) (q (w 0x20ca4d7c0650aba 0xe1a4d8c82508e6 0x95c2ae49b38a6e 0x1ddc39949b5849a) (w 0x26de1b283de8e67 0xc024dcc5210b39 0xbca4ddc30f046a 0x1d424dec1e503d2)))))) (q (q (q (q (q (w 0x157c2cd49bf8eca 0x270e1b183de9383 0x225a4e2c40b08c5 0x1aba4e3c83f03ee) (w 0x272e3a789c98ee2 0x17da32ac6550e99 0xbc1ef474d8ebe 0x18544bc8760939b)) (q (w 0x1ac413447618be6 0x273e3b4863c8d63 0x27460f180030d06 0x17d24e9c5bb0be9) (w 0x16e440049d588fe 0x1d3e3b8874e93af 0x272e2d389cb05a5 0x165a4ecc23504d1))) (q (q (w 0x2d40a549db8abe 0x277e1c1804093bb 0xa4ebc9d71005 0xf7231ec63f0c7a) (w 0x16e42d4463f8756 0x278e3b8869693c3 0x8d441946c38d86 0x38400549e590c2)) (q (w 0x1b1a4f4c02713cf 0xc3c30c46538ca6 0x2752363c62d0996 0x7dc28d49d585be) (w 0x27b6360876c93d7 0xf82327c64f0d65 0xea41ee49ef8752 0x27ce1f9887c93e3)))) (q (q (q (w 0x1fc23a6c5230e99 0xea44fac4eb09da 0x16dc31249f7924a 0x16dc182862893f3) (w 0x27f62ba862493f7 0x1ff24ffc4ed0f4d 0x13b43f54a0187e6 0x281614785aa9407)) (q (w 0x12bc4b9c4cf12e5 0x28261ab83d8940f 0x118a505c4410bc5 0x1a0a231c8df0246) (w 0x28360f186f10ed2 0x27e62d2855f13f1 0x18a2507c4ed0fd1 0x284e25b8a118b6e))) (q (q (w 0x1fea50ac35712e5 0x1d2c39c4a1789da 0x18ac16186249433 0x193e32787249437) (w 0x1cd250ec28f05fd 0x28863578a1f8ee2 0xf7a511c27d0171 0x157c3154a2586b2)) (q (w 0x1d443b28736944f 0x28a632982fc8ea3 0x1cd2515c5370b2d 0x1114315473593c6) (w 0x1bc63b486f093c7 0x1da43734a2d8daa 0x28be2dc88828dcf 0x18a2518c3a90969))))) (q (q (q (q (w 0x7b416a4a338bae 0x28de2b0861a946b 0x1c8a51cc4170969 0xd841f04a3b8eca) (w 0x28fe21f8342947b 0xda4520c37b08c9 0x29161ce83429487 0x165c2cd82230a99)) (q (w 0x29261b1846a948f 0x292e1a1843f0961 0x1c1a526c37b0685 0xf0425849c99392) (w 0x294621c8342949f 0x180430382bf0bc9 0x27e64fc855294a7 0x1464327c64f05a9))) (q (q (w 0x1814113854a94ab 0x28642ab4a578c02 0x296e01383da94b3 0xcec00189cf0da9) (w 0xa2414689d08dab 0x297616185e6939f 0xc5c0d14a5f8c42 0x11043124a6180e2)) (q (w 0x299621b84ae94c7 0x299e41184f51049 0x29a641284ef104d 0x208a01ec03d0685) (w 0xd0427144eb89d6 0x105c23244e189c2 0x134c1d184b289c7 0x248646f892094d7)))) (q (q (q (w 0x208c536c3a907b1 0x1804113860494df 0x2906520846a94e3 0x29ce40e80850f19) (w 0xf0c12b855b0b09 0x140a53ac6290c4a 0x12dc0db8a7791ca 0x105c51c84af02ae)) (q (w 0x293e52784b494f3 0x29ee27b8111036d 0x17d253ec7710ce9 0x16e4476c62f11da) (w 0x2a06477850294ff 0x127c541c9850ef1 0x18d425e8a858c5e 0x27241694a8789ce))) (q (q (w 0x27261fe828f0942 0xe2e1c583930da9 0xec24a9c9530601 0x2a2625884af00ca) (w 0x2a2e169896b0375 0x161a546c25703d5 0x16dc2f84a8f878e 0x9fc2cc4a918a42)) (q (w 0x2a562b085529527 0x2a5e012837f0085 0x14d42ce4a99844a 0x29f653e87069537) (w 0x2a760b784a311b2 0x45c54fc3f70da9 0x2a7a550c45508a2 0x9ac4dc4a9f87fe))))))) (q (q (q (q (q (q (w 0xe440ae84a29547 0x165c12a8a8e954b 0x1c6c48d4a8f8b3a 0x1d2c3854aa78e1a) (w 0x56c0db47398e72 0x44423a89668e97 0x7c0214a7b94f6 0x11aa554c0c3017e)) (q (w 0x12f42514aab86c2 0xf7c01488d2955b 0x242e032890a955f 0x12844a6c94d0a05) (w 0x18bc33d81b89563 0x192436886ea8cf7 0x1e2a559c0030732 0xe741ee4ab587e6))) (q (q (w 0x257e4af8700956f 0x7aa55cc96b05a5 0x44c3d54abb8af2 0x2afe1f3882e957b) (w 0x6da560c8350aea 0x12f4560496792ce 0x2b0e0e187ca9583 0x1f2a562c1c50f55)) (q (w 0x1dfc38041ab8356 0x2b1e22a877f8c5e 0x18ba564c67d11b1 0x132c5404acb8ef2) (w 0x1fa4564881e959b 0x2b4625e8a80959f 0x1dbe3b787710ef1 0x2b5630a8ad38c5e)))) (q (q (q (w 0x16dc2e98835097a 0x1b7e36f833a95af 0x52a560cac10a05 0x1db430b4ad98066) (w 0x18bc4b7872495b7 0x25be29187258a2a 0x2aec52b4add905e 0x24cc3024adf94e2)) (q (w 0x2b8e23280e315c3 0x173c2408ae58b6a 0x157c2738ad695cf 0x145447885f695af) (w 0x23c6415882f0a46 0xb4c28188eb0d59 0x1ab63f4810f038a 0x23c42ba8835097a))) (q (q (w 0x139c143846b068a 0x38c09348eb85be 0x120c3d588eb11e3 0x2b5c2da881d08da) (w 0x2ba604e83dc91d7 0x1fa456781c70f16 0x2c232810709ce 0x16d4475846501c6)) (q (w 0x209c573883315ae 0x23ac1b583d891d7 0x120c47885b491d7 0x23c623584610882) (w 0x11b42458abd08a9 0x1c8c28a85210c02 0x18bc3bd87650dfa 0xd2c2788abd903a))))) (q (q (q (q (w 0x1c02567c5cf1056 0x47c56347018e36 0x2b5e40e87e9158f 0x186a573c34b09e2) (w 0x2b9a3b7c62f0ede 0x208a575c8251362 0x18ba573c82b15ce 0x2b74415477d8efa)) (q (w 0x20945678aea95bb 0x23ac411836911e2 0x1e02475c82b104e 0x18bc18188f18ca6) (w 0xbfc4f6861a959f 0x55c143881f061e 0x20d42da894b0f96 0x12bc25b84cf088a))) (q (q (w 0x23ae2af88eb096a 0xda407183ad0015 0x20ba575c46108ca 0x156c4754aed91fe) (w 0x2bbe1f3882291d7 0x1e0435bc6d30d6d 0x1fa2578c62f05a6 0x2bd65408af3838a)) (q (w 0xbc2324af7897a 0xb7c3564af988c2 0x20cc24187ab103a 0x16d414384bd0902) (w 0x11b42738af90882 0xac1ec46ad95f2 0x20945738afb87ba 0x2b9e47588270d5a)))) (q (q (q (w 0x173c2da85cf15c1 0x23ac35680071362 0xb642f946ad88da 0x209c3568ae695fb) (w 0x29241b18a5a8d5b 0x20bc57d8aee94b7 0x1ab441a88eb0aea 0x140bd46ad8ab6)) (q (w 0xc3c17f4ae7800e 0x12bc2688ae695ff 0x156c35688eb096a 0x23ae35b82d68d5b) (w 0x20ba356c5050d59 0x18d441a4ae78c76 0x1ab63568ae70aea 0x2c0657c836908c1))) (q (q (w 0x6aa581c5b715a9 0x1fa407380dd0386 0xc143c5809d0016 0x1ddc3b6861b07e6) (w 0x18cc3178a810eea 0x3742368a5681bb 0x25bc41940dd905e 0xf641ee834501ba)) (q (w 0x20ac417863314b6 0xdaa06ec82f15de 0x2bbc0d5c3d915f6 0x37641780dd12df) (w 0x2ad2472c8e50371 0x37255ac00b013a 0x37625e84e70b5e 0x157c06e8b030b69)))))) (q (q (q (q (q (w 0x18cc1e583c70786 0x12f42738577105e 0x1ab41a1857b106a 0x2c0e02f823a81bb) (w 0xf0c06e84af104d 0x14143568343078e 0x6ac20d8ab481bb 0x2bbc06e83dd15f6)) (q (w 0xb9c56f46ad905e 0x69c3e54ab58c0a 0x6fc1828157030a 0x1c24560861b0942) (w 0x1ddc3b287150eda 0xd2c22886f90dfa 0x2ad44d881ab1046 0x10dc21d8439104a))) (q (q (w 0x18d425e840d087a 0x15d42bb88350686 0x3741fa855f0d5a 0x1ab62ad84e71056) (w 0x25ba37cc11f036d 0xf0c2bb882f082e 0x1ab441384110686 0x1dfc22840dd81ba)) (q (w 0x70c0d287ca8d5b 0x1c4c3ac477f837e 0x2ad619d85c90dba 0xcea560c5230a29) (w 0xfac19d46d98db2 0x171c3ab87450db6 0x2b7e3b68615055e 0x372582c5350c01)))) (q (q (q (w 0x173431240dd8a0a 0x2c2646a855c960f 0x12243004b0b873e 0x71430a87ab0b6e) (w 0x14543f485210b1a 0x1db439183d9068a 0x1dd43bd87770eca 0x20ac25e8a810c5e)) (q (w 0x8ea3bac4e7105e 0x1dd441a85cd049e 0x93e1cf855d1616 0xf7404089a90fd1) (w 0x2b143f447758a02 0x2b1600581230eef 0x1dd2585c1c70fd1 0x1194083839f09ce))) (q (q (w 0x93e06e824f08da 0xd0c1278aef105d 0x29e408787aa849f 0x70c2368489103a) (w 0x27a43f48a0f08ca 0x1f2c57783dd1216 0x293c1d184af09aa 0x20bc1a1824f104e)) (q (w 0xc0e0b78302849f 0x2bbc3bac39f0355 0xd0a4f4c82f0686 0x93c4f44a798eea) (w 0x128a127c82f0c76 0x474550838b02da 0x114422a83ff07ee 0x1bf43bc87710e0e))))) (q (q (q (q (w 0x128a37ec77b0eca 0x240c28a49e982de 0x18bc3bd87650e46 0x2a862738343073e) (w 0x2c3641985230c6e 0x8ec2da81e90bcd 0x293c031800b01ce 0x296c2ae8b0d104e)) (q (w 0x182c1a180dd073e 0x2c3e36e833a961b 0x2bba588c3a3095d 0x93c417882b161a) (w 0x23f647e85f6961b 0x29e4411834b0e49 0x20cc291863709de 0x2094127882b105e))) (q (q (w 0xe8c4b74725961a 0xd0c5868725104e 0x2a845774725905e 0x93c41985230c6e) (w 0x281a127c82b105e 0x93c413496f8746 0xd0c392883512de 0x166c1258b02849f)) (q (w 0x1c961cf855d07ba 0x12244b7caf50f55 0x2c04550c46d14f3 0x12f431a882309e2) (w 0xf9437e87e895df 0x13c441488051042 0x83429946fd897a 0x1c4c39785150a36)))) (q (q (q (w 0x11c4237833b0dba 0x1dec3b287230dfa 0x2bbc412834b0c5e 0xed441488210c6a) (w 0x13c441585e90b16 0xd0c12787251046 0x48c3d5420d81ba 0x1b76236847f08ca)) (q (w 0x83412780dd148d 0x165c2a181ea841b 0x189c1e082b5136a 0x291c2e68b070b6a) (w 0xd0c06e820d106a 0x5bc40f420d849e 0x8ec125859a8dfb 0xe8c2ae8a4f00c6))) (q (q (w 0x1dee516833a8e47 0x93c1068723104d 0x2a106c0dd0686 0x2c040718aeb1612) (w 0x1204127c46515f2 0x1eac57b88348e47 0x11b421f848b160e 0x28b62e78ae714ae)) (q (w 0x71c573c2830f15 0x1812577c7e915d7 0x2bbc568846d0652 0x29a451685cf0b36) (w 0x1812516c0dd0932 0x14842cb4aef8916 0x1c6c3864af78a2a 0xbfc4a784a28e1b)))))))) (q (q (q (q (q (q (q (w 0x207c4da81650712 0xad453887cb03d6 0x12dc21f84d9060a 0xa1c2e78b070c4e) (w 0x20d431a8a2c929f 0x126453480dd129e 0x173c2da80dd0e46 0x12045714723841a)) (q (w 0x39c21f8ae0929f 0x2c1a4dac4b5095e 0x18d455e4a2d899e 0xea4411834b14ce) (w 0x20ac4a78825136a 0x23c6478862e929f 0x209c516894f1069 0x173c2da80dd0e46))) (q (q (w 0x148428a4723841a 0x26d608f82d2929f 0x208c1f38a47105d 0x299e5238adc945b) (w 0x29a64198461068a 0x291c55ecaed1055 0x20cc06e8a691362 0x83422085b70e46)) (q (w 0x2b86480882694d3 0x2b82534ca0f14d1 0x1eac5168af315a2 0x11b4391834111be) (w 0x83421f8625106a 0x2a7a570c0dd14d2 0x2a1c55687e902da 0x1c1c1f581ab0712)))) (q (q (q (w 0xd241a787790ee2 0x20844178add0c5e 0x20944158829100a 0xd3e41980dd148e) (w 0x20d45708901104e 0x29a406e843f0c4a 0x20ca383c20d0e46 0x1de6415834b14ce)) (q (w 0x1c1c411834b14cd 0x20cc06e8ae1104a 0x207a383c82b0e46 0x3fc2244a6782ca) (w 0x1de41a7882295c3 0xd3e412872301ba 0x299c3bcc8f105fd 0x136418287cb103e))) (q (q (w 0xd3c41a86250c4e 0x16d4143820d01ba 0x16d406e824f14d2 0x5ea127c70714d2) (w 0x157425a806301ce 0xd3e48083a909a2 0x3741278827145a 0x29a42da8723041a)) (q (w 0x209c27987e8849f 0x16d412784eb069e 0x83610680dd14d2 0x93e4158ac1105d) (w 0x6aa1a7c3ad1611 0x47c40e44eb8752 0x20cc31c820c8e0f 0x2a0c250420d8e46))))) (q (q (q (q (w 0x14842cc47238c5e 0x28b61b0846091e3 0x165a534c9ed0c31 0x14141064a838a6a) (w 0x21e04381b8841b 0x238252fc44514bd 0x143429748e18c6e 0x172628885c88a5f)) (q (w 0xe6a1aac33106a9 0xccc1cc439b8666 0xe5e19983968733 0x14c211cc1db0471) (w 0x143429945318a1a 0x172e28885ca8a67 0xa5a2e3c5110b8d 0x774149429783ba))) (q (q (w 0x7f60ec81fc8527 0x15ba2b9c50f0ae5 0xcd4204456f8a1e 0x101619a84048813) (w 0x802203c335080d 0x7640ff420183b2 0xd4e198835283ff 0x24c21a8c33106a1)) (q (w 0x48c207493189da 0x26ce1ac89b2881f 0x23624eac63913a9 0x139c55648d989e6) (w 0xa560ee8294955b 0xe2a559c3331565 0x139c568438b8666 0x29ee2768a7a95a3)))) (q (q (q (w 0x2ac254fc335153d 0x191c0014ab189ce 0x192632480028c8f 0xa320c6410005) (w 0x191400146438c86 0x35e32e80d68007 0x78a322c68303c5 0x1a1c0f1465d8d0a)) (q (w 0x1a1634481e28d07 0xac20f1c68b03c5 0x1b5c19d42b18d56 0xcee36d833a8d0f) (w 0x19ba317c7810c5d 0x1d94332466f8ee2 0xac63b282b08ccb 0x19c2333c71b0ccd))) (q (q (w 0x1c6c06b46718e36 0x19a6369866881af 0x1a3a344c7690dc1 0x1dac320468b8ed2) (w 0x19763b5865c8c83 0x190a343c76b0d0d 0x1d7434146438eba 0x1a3e3ae86d88d07)) (q (w 0x1a12001c7450005 0x1d1419d46858e8a 0x1aae38986e88677 0x191a369c7130de9) (w 0x1c4c58746478e26 0x196e368865a8daf 0x1922352c6d10d49 0x13dc37c46498da2)))))) (q (q (q (q (q (w 0x1b662798a9c8da3 0x2b4236dc063135d 0x71453d46e18c6a 0x1bd627b8ac68dd3) (w 0x2a37cc4ef1391 0x1672389c3dd00be 0x161c12a81e50a9a 0x1d160b28afe8e37)) (q (w 0x166a3aec3c107b9 0x14a447b4765878e 0xbe42ab47698a4e 0x1dc632386a88ed7) (w 0xbfa3c0c3a50965 0x1adc16949af82b6 0x29ee0ae86d09393 0x26461eb89910371))) (q (q (w 0xeca54ec1b90fd1 0xf7c1ec8ac780c2 0x167412a858695a3 0x28643be4ae38b2e) (w 0x20b44178a9515db 0x47408b864895ff 0xe241ee4b038376 0x2abe557851e9613)) (q (w 0x208a586ca191529 0x2c3e1c48391120a 0x1bda589c67d036d 0xfd42da4b158c92) (w 0x165a58cc287162f 0x15843b74a919522 0x2a3a3b7c82d105e 0x287c2a94b1b8a6a)))) (q (q (q (w 0x1c1e38387e8963b 0x2a58fc3c30c55 0xe5a590c46b06ce 0x12c2591c55500a6) (w 0xe2a592c15707ea 0x2b4c30c4b278806 0x2cae2af86149653 0x2cb617382ed03d5)) (q (w 0x18643a285a30941 0x2cbe2bc859a8e8b 0x2cc6565874f0b49 0x1fa2599c43b0c51) (w 0x44c2294b35836e 0x15bc36b8740966f 0x2a59dc2491673 0xea42594b3d80c2))) (q (q (w 0x119457c89e6967f 0x207c147881c9683 0x384032800a9687 0x119457c84af0962) (w 0x2a5a3c40b168b 0x2d26256890b15f6 0x2d2e08881c11625 0x23de2b5856911ed)) (q (w 0x15f45a6c2bb03d5 0x29c430286250c52 0x1b941a94b4f8bae 0xe242574b518c92) (w 0x2d561fa846496a7 0x1d1626081650e89 0x40a5abc2c30bc5 0x2d660d681a901b6))))) (q (q (q (q (w 0x18aa5adc02b08d5 0xd525abc62516ae 0x90c2b943558dc6 0x165a5aec5590aa6) (w 0x2d860f58b5f8a72 0x7aa5b1c31b0c51 0x14e41288b65862a 0x15fc31385970b36)) (q (w 0x2da63bd840696cf 0x127a542c3911509 0x258c4c2845107a2 0x18aa5b5c9571596) (w 0x84c2974b6d8636 0x23b45b8c5f116df 0x1a3c39f8b5c96e7 0x287c1c88a8507f6))) (q (q (w 0x136c1a14b5d9596 0xc6c3158b7589b2 0x166a5bbc1c30f96 0x127a5bcc3e915ce) (w 0x10345704b7b8712 0xa0c2cd4ae18ba6 0x298e21f8a6296fb 0x2c761c88b1d1595)) (q (w 0x7aa5bfcaf30a05 0x298c5ab4b8184f6 0xf941f18b5c9707 0x1184072842496bb) (w 0x2e1e1ae8b8588d2 0x1664197852115f9 0x15d45bc4aeb95d6 0x1864124856e95fb)))) (q (q (q (w 0x2bf441a85b90c2a 0x20a41f1868f0e7e 0x2b2c4bc882f1042 0x20b4419847708f6) (w 0xf5c04986488adf 0x11843f4834502da 0x128c37788051042 0xfd448d870d0722)) (q (w 0xf8c36f8a850806 0x26c423d84770ade 0xf9c410882908da 0x2bf441a456f9066) (w 0x185429089da8e7f 0x237439f85b90be2 0x1cfe565897912ae 0xaac109856703c5))) (q (q (w 0x1b5c2f886150c32 0x2d741fd85b914fe 0xf8c39f882d150a 0x23744bc856f07ca) (w 0x208441489571596 0xf9c4178833100a 0x1cfe08384648adf 0x16844edc5750a15)) (q (w 0x15bc25e8b79106a 0x101a2b7c3e7105e 0xcec3f481690de6 0x2b2c4c283e30946) (w 0x20844148391150a 0x2d76069840695fb 0x14541e88a87155a 0x17ac1f1833b0de6))))))) (q (q (q (q (q (q (w 0x28ec4c289790c2a 0x208441489571596 0x20ac2ba88350abe 0x11dc57e882d0a0a) (w 0x2bf6418847b08e6 0x2de25c4c37d0b2d 0x20cc2b78abf15fa 0x2ab45ae849e95fb)) (q (w 0x2e2e141859c96bb 0xf4428a8b8d8a42 0xcec3c586f316ba 0x18542e183e307d2) (w 0x2b2c51d898512f2 0x20d4415836d12ae 0x20a42ba850501ba 0x157c22588311042))) (q (q (w 0x2d7458e882c96bb 0xf9c4178b790abe 0xf5a58ec8330ade 0xe2c31e84a30092) (w 0x260422a851b0032 0x28ec4c286ef07c6 0x255c565891b12c6 0xd2c5b583f707fe)) (q (w 0x661b685051056 0xd3422a801307ad 0x20a400c820c8717 0x20c400cc8051042) (w 0x15625aecb6b07ea 0xe2c31e8b8f809e 0x128c1f283e31302 0x258c4c28a1f0dde)))) (q (q (q (w 0xe444ab8acb1236 0xffc1fb8b5d105a 0x20a458e882516d6 0x2bf42b788051042) (w 0x172257ec4fb0adf 0x2c762f885f7055a 0x20d447685b716c5 0xa0c18d832e96bb)) (q (w 0x1e2c5ae82d903aa 0x12fc3e584b707d2 0x20cc55f84bd106a 0x2a222b7cafd0ade) (w 0xd2c56b4afd8afe 0x20cc548862495af 0x26c456b88249523 0x84c2e488ec95af))) (q (q (w 0x1d6458e852f03c2 0x237434386d70e5a 0xf442a9452f92ae 0x2e4618a862896bb) (w 0x14e42f881eb0b6e 0x12dc141859d0a42 0x237441585810f16 0x14145714b9392ae)) (q (w 0x10225cac33d0a6e 0x2e5e2288455019e 0x374416855307a2 0x157c4158831172a) (w 0x16e45b88a7e972b 0x260439686f1172a 0x2e4c41a84c30d0e 0x20a41f283e307d2))))) (q (q (q (q (w 0x20942b788331042 0x258c56b858b1362 0x2b2c50f895711ba 0x2dc608b87e895af) (w 0x1fa25c9c1c30fd1 0x154c4164b958366 0x1bc45cb83d10a0a 0x208441483e51302)) (q (w 0x2e66418855f1056 0x2dce4ab88dd16e5 0x12ca56bcad716f1 0x2e5a5cdc179075e) (w 0xdb419d477b8ef6 0x2e5c1fa86f3041a 0x20c4410882908a2 0x17c45b785f4973b))) (q (q (w 0x1cb6343872d16df 0x13325cfc1770015 0x2afa266c68f0e22 0x354202468f95ae) (w 0x2d02388c5a70b4a 0x12c41d783a311be 0x11045a34ad7895e 0x2d1e2ba89fd16ae)) (q (w 0x1e2a5d0c31303d5 0x2e961f48ba39716 0x23742dc85f10a42 0xf1405d4ba792ae) (w 0x1eac0e888df1753 0x19242358109004a 0x6dc040808d020e 0xf9427f86df0372)))) (q (q (q (w 0x131c40288211052 0x3426587cb0986 0x2c5a083e90f16 0x55c03281770fd2) (w 0x12dc20b84af0962 0x20ba5d5c4cb0f96 0x2eac41883e7174e 0x1a3c2b788271066)) (q (w 0x2a425d3c62f1226 0x255c46e84b713b6 0x2afc2d08ba7106a 0x2eb6141859e93b7) (w 0x148449a8a890afe 0x20a436b8759163a 0x20d441384b71042 0x940e880ba975f))) (q (q (w 0xcf41e2846b092e 0x6dc5448081020e 0x2c3f489350372 0x1f2c2f881770a42) (w 0x2ebc21384c50862 0xfa427f882f0f16 0xf3c1f283e707c6 0x1945a081571066)) (q (w 0x20d425b84b1095e 0x2d064138831082e 0x1dde56281250eed 0x23745d389db1681) (w 0x1a3c31789571226 0x41c59a468f8ade 0x2b161a2846893b7 0x2d12347c4fb0d1d)))))) (q (q (q (q (q (w 0x14e45c04b35882e 0x2d16141832e9683 0x2e9e30c82d9060a 0x207a5d7ca7f0b72) (w 0x20a436f8649046e 0x16925d8c8051042 0x155c5b88bb10b76 0x1144229834d07a2)) (q (w 0x15fc4168a8907ea 0x20d4548855f0aea 0xf8c1f4878b175e 0x287c4bc81bf07ca) (w 0x2a044b189bf11ba 0x20cc1e789571596 0x20bc412856f104e 0x1f2a5b8c68f07ce))) (q (q (w 0x20d45d8c4d71726 0x6fc1f4878b175e 0x2dc45658a8112f2 0x20bc2b788271066) (w 0x20c25b8c68f07ce 0x192a5d7c82b0a0a 0x84c39885670556 0x2dcc30a86190be2)) (q (w 0x25e44ab88dd11da 0x2e645be4b739596 0x2ebc4168b730b86 0x15bc41988051052) (w 0x2dc41f3882f104a 0x2b2c50f895712c6 0xfa43c583e307ca 0x2e9c4764b738d1e)))) (q (q (q (w 0x2e9e0df8acb12f2 0xd2c5d385c30ef5 0x20cc410882916e6 0xf9c41788250ade) (w 0x255c4b18a8116e2 0xfa43c583e307ca 0x2e342f84b738d1e 0x2d725d7c95711ba)) (q (w 0x10b431284510abe 0x14144168baf0b6e 0x2084414882b0a5e 0x287c4ab89631062) (w 0x1e2c1f183e51596 0xf9c417883507d2 0x2e545a983d68a5f 0xd2c228845507ea))) (q (q (w 0x255c4b18a810a5e 0x20d45d8891b0dde 0x20945b88a8116e6 0x1a3c2b788271066) (w 0x39c3bb8b208a5f 0x2a2425784b1074a 0xf2402e80ba9643 0x237c3bb8141149e)) (q (w 0x2a3c28e846108d6 0x141457987ab1642 0x13925a9c417037e 0x2b5c5aeca3902f2) (w 0x2bcc3bb87ab075e 0x83419e833f1482 0x105c2da8b530a0e 0x2e9c2db85b91062))))) (q (q (q (q (w 0x2a4256bca810c16 0x15d45be4a9195fa 0xfd45a185aa95fb 0x26fc57e8bb11522) (w 0x165a548c95711ba 0xd742304b438c3a 0x2d9c4b988df16a7 0x2bf42da85071642)) (q (w 0x20c420b8baf0b6e 0x20d457987ab1522 0x2a041f4878b15ae 0x20cc1e783e7105e) (w 0x15bc413852f0d1e 0x186449f85028a5f 0x13440ac87ca927f 0x293c04983430c7a))) (q (q (w 0x55c1eb80450962 0x276c1a2800b0fd2 0x1b74232846115f2 0x56623688051042) (w 0x25e430a855f16f1 0x276e41885b91596 0xebc19e833f16b9 0x562548c417041a)) (q (w 0x119408381bb07a6 0x2baa0acc46d0fd2 0xc144c08159037e 0x185430c855f0aca) (w 0x11dc23d88211052 0x237431789130fd2 0x1bbc565897912ae 0x11b4230835d1236)))) (q (q (q (w 0x16d41438af082b3 0x141a56bc5b70bde 0x2a444168ad702b2 0x2be4083800b103a) (w 0x105c59a86dd08ca 0x11b4347860b13b6 0x14bc2b788271362 0x85c10141599066)) (q (w 0x14dc2cd89210a3e 0x2d1c4b984d306ba 0x93411d468f8aea 0x142c3478508849b) (w 0x14bc23f87ab1362 0x20d42b788271066 0x2b9c2cf468f82b2 0xd7449a850693b7))) (q (q (w 0x2cd4230897306fa 0x56441a868f082e 0x15bc41389b108da 0x5e451c41598a5e) (w 0x5660ac8abe8a5f 0x11a22b7c5ad13f9 0x24d455f468f86ce 0x2b5e5c4846093fb)) (q (w 0x2b5c573c3811269 0x16b43134ad78aea 0x494091800a95d7 0x12cc07484229643) (w 0x16d40ab895c968f 0x163c2f94b5d8962 0x1dae3b584a296e3 0x1022595cb2b0b2d))))))))) (q (q (q (q (q (q (q (q (w 0xcfc5c34b738dee 0xcf429b8ae296f3 0x2e260838b54970f 0x12c45cac3f50b51) (w 0x2ebe1c484b2974f 0x12ca5abc57f16ad 0x108c00480e90762 0x3640824bb19512)) (q (w 0x12825d9c15302aa 0x13441a14bb59712 0xe244fc4bb789aa 0x27e625884b307ea) (w 0x2ee61f38b1b105d 0x2eee1ae848508d1 0x165a5dec46d0c09 0x15dc2cb4bbf8ab6))) (q (q (w 0x2f0e2a083429783 0x12041a14bc594a6 0x122c1a14bc7890a 0x2f2e3d58bc9891a) (w 0x2f360ac85351749 0x14d4582844514a5 0x2afc5e68508979f 0x2d1e5a384ae979b)) (q (w 0x12c25e8c2ef0c0d 0x23431e4bd382ee 0x2f564d48b1301a2 0x16725ebc3f5149d) (w 0x15e40f58bd9843e 0x2ed40db4bdb8b2e 0x2f7616185e4976b 0x15f45efc31f0c55)))) (q (q (q (w 0x2f8e290893497c3 0x2afa5f2c5d903d5 0xc7c0f54be78a6a 0x1bf43f44be9863a) (w 0x2c9e1fd8b2697d7 0x11824edc1cd13b5 0x1e2a5f6c20d06fa 0x2fbe1f4859b04f6)) (q (w 0x2c1a5f6c41717d9 0x2fce06e8bf192e6 0x7aa5fac58303d5 0x141a5fbc2bb0632) (w 0x2fe61f3882f0a6a 0x12ba5fdc10f036d 0x2c1a5fec3c70786 0x41c2354bff89a6))) (q (q (w 0x105c5fe8bc69803 0xdf45dc8b009807 0x1b825dcc461079e 0x1eac2368c0595e6) (w 0x30143d54c078912 0x301623681590912 0x2dac1fa80191799 0x2e3c54f401988da)) (q (w 0xe2c55683e507c6 0x1bbc380870d143e 0x20b41c8891b1596 0x30144128b6b0032) (w 0x11b44028829097a 0x2fe44ed882e8033 0x19445d583e71502 0x300c10687ab1236))))) (q (q (q (q (w 0x56420b84850912 0x2f3400c882708da 0x1bfc47c85148033 0x1414415834b08a2) (w 0x2fe41c5c20d07ea 0x11b40ac85210702 0x6600c8825179a 0x641f38ba5105d)) (q (w 0x276e3b68b2a8033 0x2a0200cc0191069 0x12dc26d87cb0392 0x12242bd87ab160e) (w 0x640ac846d178e 0xe041c54b2b979a 0x27f4412846d0a42 0xe2e5958bcd0032))) (q (q (w 0x17341f38b67105d 0x27f65e6801902b2 0x2cae5e38c0317fd 0x27f45408af31795) (w 0x180a4fec15908da 0x95c5f38b6b965a 0x27f425b8b070c52 0x5645e680190b9a)) (q (w 0x276a00cc38b0a0e 0x2c142db88e7097a 0x5641f3882f0a6a 0x2fbc596438b8032) (w 0x141c0ac8bcd01ba 0x20bc1c580190c0a 0x2fba1c5c15907ce 0x174430a81eb0abe)))) (q (q (q (w 0x150c2a0838b0b6e 0x2f340ac83e7105e 0xe2e473876d097a 0x20d24edc3d10a29) (w 0x87c5c0438b8716 0x20bc1f4859f0f16 0x174430a855f07ce 0x27f630086070b6e)) (q (w 0x2f34473876d0716 0x20d425e801902b2 0x2cd45f68bb88717 0x2f544c04b81882e) (w 0xf8c3f4847903f6 0x140c3d582d305aa 0x2c841b6882b103a 0x2a4410685050eee))) (q (q (w 0x251c40288211052 0x11940838b3512ae 0x2e0430382d9082e 0x1c5400c838b104e) (w 0x2e3e0ac8bcd11ce 0x20bc58dcb1b0a0d 0x18545c7882d0ac2 0x2cd45c086010b6e)) (q (w 0x209c41a801902b2 0x239c3b68bcd0716 0x20ac1a585149703 0x56455f85210a6a) (w 0x2e0441289571476 0x2e0617787aa957f 0x2afc4fe4b8f88ea 0x5645e688e70eda)))))) (q (q (q (q (q (w 0x1dea4fec8350032 0x20ac1a583e509f6 0x20a41f3882f0a6a 0x246c38085a11042) (w 0x209441a84c70986 0x5644fe84b7166a 0x645e6838b104e 0xd2c5cc85968ef7)) (q (w 0x13ec19d86f3172e 0x1dec1f3882f07ca 0x130c2638b35104a 0x27f43808a1f096e) (w 0x2084414891b1596 0xe2c41388350b42 0x2e21c5cbcd0032 0x17445ed477b80ea))) (q (q (w 0x189a4fec6010c0e 0x2cb45fb8abf8b02 0x189c5f78b4c9733 0x20bc29a85070aea) (w 0x18143008a7107ce 0x2f3400c838b0b9a 0xe7c1ec401982b2 0xe2e1c4890282b3)) (q (w 0x2e961fe8a8708a2 0x127a3a2c30f0e89 0xf625d5c4510716 0x2ee61d481ab0a3a) (w 0x209448d87011749 0x2f2e26a8ac2974b 0xfd425a81571539 0x244c4b48bcd88a2)))) (q (q (q (w 0x204281871d0e2a 0xd0c5e58b4697ab 0x2bcc3d5848b0fd2 0xf741a2837b17aa) (w 0x11b400c882307b2 0x301c5d24bcb904a 0x2e9623680191046 0x2f2c3d5839d1791)) (q (w 0x2a0400c882315e6 0x20d45d288271542 0x6aa5d2c46d1062 0x24025e5c3d906f6) (w 0x11b457a4bdb886e 0x1c345d54af58f56 0x64411891b0e02 0x20945f3c3fd1757))) (q (q (w 0x2a8623688311542 0x2a725f6c39d1209 0x244c1ef8a9d8102 0x2bcc22c85030e3a) (w 0x25643d584af02ae 0x2f1c24484d3073a 0x2fbe23680191046 0xd0c5fcc39d168d)) (q (w 0x2bd4246848b12e6 0x208c550882717de 0xd0a550cba50032 0x2bd6246848b073e) (w 0xf741a280811799 0x24142844ba587b2 0xd1428a882a979b 0x2ffe1ec890517df))))) (q (q (q (q (w 0xfd45168bef08c1 0x208c5ff8389150e 0x255c51d85210032 0x2ffe2ed860497df) (w 0x300e13c8b2d03d6 0x30161b1876308d1 0x14225f7cbef1069 0x10ec00c8823145a)) (q (w 0x2fbe5f7860114a6 0xd5c1a184d9169d 0xfd453384610f96 0xe241cf849f0946) (w 0x64411850b179a 0x299e48d870d17de 0x2fbe04f809d0015 0xe62533caa114cd))) (q (q (w 0x1fa2603c9810dce 0xf641a28457035e 0x15441db8c069813 0x302e02888211052) (w 0x30240408b030fd1 0x208c402882107ba 0xaa42e54b038032 0xd0a604c5a50b56)) (q (w 0x2c0c36f4c0d8bae 0x20a4605882d071e 0x11bc23880191042 0xe245f387010ca2) (w 0x1c3424f84a100a2 0x2c0e41883fd1236 0x189a5bfc47516fd 0x2cb45fb8c0b8afa)))) (q (q (q (w 0x299c581882497ef 0x2c0e1d583d894cf 0xd84285801914dd 0x29be00c8823104a) (w 0x2d3e4b98b4f168d 0x294c222843b1201 0xd645a78bb90c02 0x2cda5a7c3a907b2)) (q (w 0x2d3c4114b3788ea 0x209c537844b0032 0x2fba533caa114ce 0xf745a384af0826) (w 0x2a861a08bf894df 0x2a02533ca670a15 0x300c2cd4b4f8eee 0x299c2844bb98686))) (q (q (w 0x301459e83de94cf 0x1fa25fcc361120a 0x2edc2594c038376 0x30460838c02981f) (w 0x1c1424f83f508d6 0x140c38e87151226 0x20446f87ab15e6 0x24141ef8389073e)) (q (w 0x11b400c882306c2 0x114400d83529827 0x3942344c1588a6 0x2fe6516836117f2) (w 0x244c40f816f0379 0x11443f487030e0e 0xf641ee83450102 0x20944d88be6982f))))))) (q (q (q (q (q (q (w 0x30460408c109833 0x1eac46f839f1799 0x2f9c540882515e6 0x20c400c882308da) (w 0x645e6882297cf 0x119436e8b4e9837 0xeb424f800b07ea 0x208c6028c1b0712)) (q (w 0x1b7648d870d0032 0x30625a7c77708d1 0x299c4198be70dba 0x2fe236ec8271062) (w 0x2f9e00c88231826 0x15d45738a63091d 0x208c1d48bcc9827 0x10fc5ed4bcd8032))) (q (q (w 0x30661ac83d897b7 0x29bc3f48bb71585 0xd645ea8b0b0f16 0x208c1ec83dd068a) (w 0xea44d888250032 0x142453380191046 0x1eaa36ec6dd179a 0x11b423f84691642)) (q (w 0x29be0748b4894cf 0x2b0e1d489010966 0x186236ec6dd0a15 0xfd42354b498b72) (w 0xe24030849f0eee 0x2d3a3bbc3d907be 0xf641ce83ab11be 0x1b8a5a7caf30f56)))) (q (q (q (w 0xc645b24bcd8d0e 0x2f5619f84de96cb 0x7ce29481f30a2d 0x2d8a60dc11f0375) (w 0x18a25b1c7cb09ae 0x2fbc5844c1d96ca 0xfd420d8a87183f 0x30863bb8357041a)) (q (w 0x105c611c3570419 0x1c346108827169e 0x208c41a86dd1236 0xfcc3c585030032) (w 0xf7a612c82f11de 0x1f2c07b8c2797de 0x2f440e1815506fa 0x12340df87e905de))) (q (q (w 0x2dfc614c7ab0076 0xfd410683f30f16 0x140c00c88231756 0x2bcc61481aa9857) (w 0x209461588270752 0x1e2c2828503184a 0x1b74477882f07e6 0x80a612c0191046)) (q (w 0x12243d54c298052 0x171a615caf317f2 0x141a2e3c6d70eb2 0x644118c2b9856) (w 0x114c08f87e8985b 0x185415785c7085a 0x239c48d876d0e02 0x2084414881d0ede))))) (q (q (q (q (w 0x2094417882d0ac2 0x140c1f583ef185a 0x168441a8c2511de 0x3096419882f0dba) (w 0x2fda616cc1107bd 0x305a5fbc60514e2 0xd0c41383f5073e 0x122c4128bf3041a)) (q (w 0x1eac5fb8489091a 0x208c477850315e6 0x140a5f9c5cd0032 0x6441188ef1856) (w 0x1b744198c2517e6 0x30ae04083de982f 0x247e22a891f0375 0x5bc0de801706a5))) (q (q (w 0x246c328811f0dea 0x30be1e08a3e86a7 0x1a1c37183530fd1 0x20844148bab07ee) (w 0x207428983ef07d6 0xd4e00c881f105e 0x209c3f481c316c5 0x23bc28185cd06a6)) (q (w 0x1ab61a286ac86a7 0x305c41283530a0d 0x1b744198c2517e6 0x186c587876a86a7) (w 0x1c5c382873312f2 0x1c2a399c5610e2a 0x140c5878777161a 0x6441183610e66)))) (q (q (q (w 0x1c343bb470b905e 0x20b4385881e8e67 0x2a02385c83517ce 0x1c2c3b5c827169e) (w 0x1c2e00c882306c2 0xd1422a811d0fd1 0xe541ec86490eef 0xfbc36f8a950712)) (q (w 0xffc3808a1f07d6 0x2eac48d8acb07ee 0x20844148505105a 0x208c41a882f100a) (w 0x2bfa586c8250032 0x170c4c086e71646 0x287c30a83eb07de 0x15844738acb0eda))) (q (q (w 0x1c2c5868505105a 0x20bc00c88211052 0x1c2e36e8353106a 0x164c122820f04e5) (w 0x1a94416876f0ac2 0xfbc3c586df1842 0x1c342fb83f307d6 0x246c2e187470ebe)) (q (w 0x20a43708abd11ce 0x148c00c88231042 0x1392139c82f1056 0xcf419f8a91173e) (w 0x8344808a5b096a 0x141c352c4170752 0x644118273104e 0x1c2c36e8353106a)))))) (q (q (q (q (q (w 0x186c122859284e7 0x1b5c10588f703c6 0x17dc1f583ef0a2e 0x1d1c3af876d1476) (w 0x239c4ab83f70b8a 0x20844148bab157a 0x20bc4158523100a 0xf641a28b9c9523)) (q (w 0x246c2e1870107d6 0x209c1d4882f157a 0x2c362d080191046 0x17dc122820f0c95) (w 0xfac1f786df0b26 0x17142e187470ebe 0x158455e88e70ede 0x20945488b0d105a))) (q (q (w 0x1c2c415852304e6 0x20144108829106a 0x9ce1a9882f0dba 0xd8448d87331501) (w 0xd843b580191046 0x2a7a385c0191046 0xe241ca83d90eee 0x1d5c58e858d0aa6)) (q (w 0x287c1f583ef0676 0x2b2c1fb875f0e02 0x20b45d588e71236 0x201441088290a0a) (w 0x208c305882f0b42 0x2f4a399c8250032 0x1fa40e187cb09ae 0x12c23b5cbef083a)))) (q (q (q (w 0x2a462da877781ce 0xd0c00585d30822 0xd641d5839d12e6 0x1dac1ef83dd06ca) (w 0x23bc28183f30f16 0x208c3858733104e 0x9cc1a9882f0032 0xd1456e470b8dba)) (q (w 0x240e1d489028e67 0x1c5438f8507049e 0x246c38684a2849f 0x1fa440f871f82de) (w 0x6441183d90712 0x93c4114abd8e66 0x1ccc1ef424f8032 0x140c1f9878b0ed6))) (q (q (w 0x20bc00c8823049e 0x9cc3858abd104e 0x2b7a127c6dd06a6 0x20b42b0876f11ce) (w 0x168441088290a0a 0x20942378471105e 0x208c236883517f2 0x10bc2e342738032)) (q (w 0x18541f58353855e 0xf72385c3ef0c36 0x2fbc0058733875a 0xfcc602878b157b) (w 0x186c1a9861495bf 0x2c36611846086a7 0x2094586841b15bd 0x20bc36e80191046))))) (q (q (q (q (w 0x209a56fc24f08da 0xf641c483a9150e 0x163428a8345089a 0x208441483eb06a6) (w 0xd6c55e444d88e2 0x1132587cbef07be 0x239c4ab876d1476 0x208c415882f0b42)) (q (w 0x20d41398adf0032 0x1c2a139c6dd049e 0x20b42b088e70eda 0x2084414883504e6) (w 0x93c41786dd0b42 0x9cc2e68bf684e7 0x20cc127846d0dba 0x645fc8822889b))) (q (q (w 0x1812385c24f08da 0x1c2c412846d171e 0x1b7413985cd049e 0x9ce22685071066) (w 0x11b42f48bf91361 0x2b7a226c0191046 0x1c2e127827308e6 0xd4400d80171805)) (q (w 0x78c37182090a32 0x9142e286d70d0e 0x164c30a850107d6 0x1d1c3b686511476) (w 0x239c48d89570ede 0x20d4385882d0ac2 0x11ec40288211052 0x148c00c847708e6)))) (q (q (q (w 0x20bc127844d1056 0x2fbc488468784e6 0x7ec04d470b961e 0x207402285190376) (w 0x41c59083450fd2 0x127a04dc46508c2 0x26c1fa841b183e 0xfac3c586df0cb6)) (q (w 0x2084414850107e6 0x11ec23b882b0a46 0x246c3868651105e 0x11fc3d589571476) (w 0x208c23685e91362 0x2cd204dc44d0032 0x209a0fdc8cb142a 0x26c434381fb0136))) (q (q (w 0x93c23682730bd2 0x26e36e80191046 0x24140fdc3c30b2d 0x11641ec424f8a6a) (w 0x147a139c39f041a 0x180c1a282d9146a 0x124408985cf08aa 0x832226c8250f56)) (q (w 0x113440e4687886e 0x1c544b4871d0d6e 0x20460d881c889b 0x165c1e183dd0fd2) (w 0x244c226848b0686 0x6441185030e3a 0x1b7429a8a79104a 0x2c2c5d1444d8136)))))))) (q (q (q (q (q (q (q (w 0x14145c3844d0edf 0x113604d85350dba 0x20162a08bbf1795 0x11441a1834502b1) (w 0x201410683f5086e 0x2016412871512d2 0x2dfc3d58af51795 0x208c2838825100a)) (q (w 0x1b742268a790032 0x16b4516444d8136 0x29dc4914805960a 0x157460287129057) (w 0x1c4e586841b01ba 0x1c1424f83891412 0x1e2c58585030e2a 0xfd4206841b0e16))) (q (q (w 0x141c3528b0d104e 0x208c04d86dd100a 0x1dd2352c44d0032 0x3745dc470b867a) (w 0x1c2c4fe85410a86 0x1dd600c88230a0a 0x2b8c2e8821f17e9 0x2c1430385970b3a)) (q (w 0x87e3ba85070a6a 0x26c36e844d0d4a 0x15041d68712889b 0x106c60289fd0016) (w 0x11b44028507161a 0x87c00c88231066 0x1b74226883308da 0x189a10fc09b1066)))) (q (q (q (w 0x2f1c2bf859b064a 0x2d9c3858506889b 0x2b9c53183428d4b 0xca430147758aea) (w 0x180a402c541135a 0x141c0f5853517b2 0x18a42da8581056a 0xd0c21f843714c6)) (q (w 0x173422686a50eea 0x6441185cd100a 0x18145388b98889b 0x20cc10f844d0b9a) (w 0xf7a10fc09b0dba 0x11361b08905158e 0x1e2c38b81c70a05 0x127c5f789850fd2))) (q (q (w 0x209c55583f50836 0xe241d0839d1642 0x11b41b0890507be 0xd0413984970a0e) (w 0x6441186dd067a 0x832139c21f0bd2 0x25ba402c343081a 0x9ce236827311be)) (q (w 0x244619e8341091d 0x2a024b7c11f11b1 0x1ddc5f749fd88da 0x16d428e83df15a2) (w 0x1dde220843f086e 0x1e2c3bb8b87091d 0x24442828ae31616 0x1a1e343848e8eef))))) (q (q (q (q (w 0x141a50ac3810edd 0x27f43bb8a150d0e 0x26c36e80191046 0x9ce139821f0bd2) (w 0x1a1e389839f1009 0x30141ef8b3d07b1 0x2c3420d868706ae 0x644118bf90a0e)) (q (w 0x1c4e1e1871a8d0f 0x37438dc505148d 0xad414d47778bd2 0x5dc12c877e900b) (w 0x3dc5688587176e 0x70c2cd87cb0786 0xf645f787e90506 0x14745c5458787be))) (q (q (w 0x7ee0fd8ae28eff 0x161c585877f0f15 0x2c2c579878b0f56 0x26c400c88231502) (w 0x291a2c3c7770bd2 0x208c2c381ab0e26 0x6ae3bb85e90032 0x247a2c3c38907c1)) (q (w 0x209a389c7e90e0e 0x2041d481b90dfa 0x2a0237ec3df07b2 0x1dfe2f487779362) (w 0x29f40de491f8d0e 0x207c4fec16f0946 0xea43f488270e0e 0xf7c1ec80810712)))) (q (q (q (w 0x28541be876e942b 0x1eac01d89b30a0e 0x247c5858af30f16 0x9cc34388250356) (w 0x64411809b0dba 0x2fac54e41ab843e 0x11ac20b882704e7 0x140c38e89131822)) (q (w 0xf7c1ec806114ce 0x141a343c0191046 0x1a1c1b08a4701ba 0x3762f480191046) (w 0x18a2343c5750e35 0x3743bb471b89b2 0x48c23540dd8bd2 0x1dbe1ef8bef0836))) (q (q (w 0x1dbc3bbc3610a0d 0x15fc5bb476f8d0e 0xf7c3b58ad10fd2 0x291c2ea8b40923f) (w 0x15fc35285970b36 0x1f2c15a871a8d4b 0x16041408b9303d6 0x16d428e85970b3a)) (q (w 0x26145bd471b8ba6 0x2fbc41386fb07ba 0xfd420a841108a2 0x105438d8506882b) (w 0x247c1a286a50686 0x1a1c3b788251362 0x2bcc58587ab0f16 0x6441185e901ba)))))) (q (q (q (q (q (w 0x1dd420b8ad081bb 0x244c60884691482 0x18453385030e3a 0xcf41ab83df07b2) (w 0x1dfc00c882301ba 0x1a1e2ba859a882b 0xf7c3b58afd15a1 0xdf45c546a5867a)) (q (w 0x1054585878b0d4a 0x26c10f81ab01ba 0x26e36e80191046 0x1d6206ec3c114a1) (w 0x148457141ab8dae 0x105625b8ac2843f 0x208c04d84bd104e 0x1a9641a850b0032))) (q (q (w 0x6441184150135 0x17c41ba872c8dbb 0x1d8c52446fb8ebe 0x12c40bb800b06c6) (w 0x1f2c25b84171336 0x1a9400c88230996 0x26c41a84bd104e 0x2e941c48afe8e37)) (q (w 0x1c0432880191046 0x10745e9472d9236 0x14dc48c851e8ed7 0x1044005834306ca) (w 0x12cc25883ab073a 0x16dc3088b5c8edf 0x254429a88330df6 0xa433a86730a3e)))) (q (q (q (w 0x20a41ef8a6f153a 0x55c2c585131042 0x5e40058365103e 0x209436e872d0ede) (w 0x1dac26184c70e36 0x209c26587cb0d4a 0x26c25b8835097a 0x141a352c0191046)) (q (w 0x12f441386a50dba 0x26c27d809b106a 0x1bee21b84248d4b 0x28b238dc923103d) (w 0x1cb61b0846901ca 0x2043f4867d0e35 0x208c412836107be 0x2aaa38dc8270032))) (q (q (w 0x270a3b7c0e901c2 0x14223bfcabd17de 0x13ec04d471b8e36 0x12dc2ad8b6c903f) (w 0x17c2414c4bf0f96 0x20a41ec49198ebe 0x1a9441380191046 0x1c6c1fe86ad0136)) (q (w 0x1d4a356c8271062 0xd045ab471b8e02 0x1ab6356850a8ea7 0x20a629e82f10c0d) (w 0x1ab604d84fb0d59 0x1ab635686dd0a15 0x246c32887010e25 0x1c4e28286ac8dbb))))) (q (q (q (q (w 0x8341ab8c2d1481 0xfcc2b7882e923f 0x247c20d877f0f16 0x2b74419456f896e) (w 0xf7c53a83450b9a 0x64411827307ba 0x26c35286ad096e 0x165c2a28be88f17)) (q (w 0x8343c585750c56 0x1f2c35286ad096e 0x1fa2106c09b097e 0xfd422883450dfa) (w 0x1c042b78825041a 0x64411891b0ca2 0x1c4c35286ad0136 0x157c5b6420d904e))) (q (q (w 0x9cc1ee83890aa6 0x246c5658651143e 0x1a9425b80191046 0x20b404d84bf0f96) (w 0x83640f8827041a 0x2aac3b787630015 0x2404283827386c2 0x12dc20b899b0962)) (q (w 0x208c10686ad0136 0x1b74411420d8032 0x6610688250032 0x18122b7c35b07bd) (w 0x26c423a85cd1702 0x83400c882508da 0x26c27f86a50d5a 0x26e1fe84528033)))) (q (q (q (w 0x1182106c3fd08a1 0x1d32352c3570836 0xc4c0d146ad91ce 0x1bf61ab84608dbb) (w 0x3072389c5d90c09 0x18a23a6c5430bf2 0x9fc0f58b650bb2 0x1d342cb859d0b02)) (q (w 0x2d941e386268e9b 0xe042a185f90686 0x16045b54763887e 0x1d343b185970c3a) (w 0x18ec41786391066 0x30323a6c635106a 0x2d9431586290afe 0x18223b1c5410a86))) (q (q (w 0x9fc59681eb0bb2 0x18262cb859d0b02 0x166c313827917c9 0x2cb4302478b96ca) (w 0x1d8c3c5861d0b02 0x20cc3a686090a86 0x20d431d882f0c72 0x176431346098c6a)) (q (w 0x6630480188e9b 0x2a2a304c32b0c0d 0x17543144763821e 0x1f2e2ea86268f17) (w 0x165a40fc6530601 0x2f2a411c343078e 0x20b61e388279506 0x15fc2cb85f90c49))))))) (q (q (q (q (q (w 0x20ce1768606905f 0x179248fc2550c4d 0x26c6301899b8882 0x26ce1c082230a9d) (w 0x28562e285c311ed 0x128251ac3c500f9 0xfa441d4a5182ca 0x20fc1d4884494c7)) (q (w 0x29be1f9878c94cf 0x211a53ac3e71075 0xf9c4234a7987e6 0x2a762da884894fb) (w 0x1b82531ca630f19 0xf7c41d4abd88fe 0x2b76187861a958f 0x23da56fca75108d))) (q (q (w 0x2a72579c52b0a5a 0x211a54ec5b70b72 0x5ac3244af594de 0x5b43234aff82ce) (w 0x13645194b0b82d2 0x110421b8a909467 0x2aaa548cad1087e 0x125c24781230836)) (q (w 0x2a461a08a90961b 0x12fc5584b0d961a 0x12cc07484ae961f 0x266608889989643) (w 0x1252591c5770b35 0x2c72249c493067e 0x242c00541ab8356 0x2fc1108a96892b)))) (q (q (q (w 0xc5c5d04b358176 0x6a406d81ac967b 0x8a41c28aa881b7 0x38424a4b418186) (w 0x2d3e17581ea892b 0x13cc0dc4b5785ca 0xd641a14b6382ba 0x141a5bbc95916cf)) (q (w 0x2dfe4fb8b7b8a26 0x12b45bf82730ff1 0x24944fa899f0756 0x24144cf427389da) (w 0x72c3e34b8193ea 0x2e4e05083dc971f 0x15442834b999216 0x12d404e89e6973b))) (q (q (w 0x11944fa892507ba 0x12ba4f3c99f15f2 0x24941a189e7087e 0x2e7e257892493cf) (w 0xc3c18085b714d1 0x2c07387ed0b6a 0x15744858509045a 0x12d40ab8b9d142e)) (q (w 0x12dc5db83c70f8e 0x281c40189e7173e 0x296c48289250c5a 0x267c504899f13ea) (w 0x2ba44fa462d93ea 0xd8c04f83da93cf 0x1b043b686c694d3 0x8b42da83010b6e))))) (q (q (q (q (w 0x18b2363c55d0a12 0x18b64cf89250832 0x29a431689e70015 0x2452316c9f5133e) (w 0x25cc258491586c6 0x16d40f385e693cf 0x29a628f850b0406 0xb52574c75f13a9)) (q (w 0x147c0f685591442 0x283c3f682350a0e 0x41c4fb8a170712 0x283e316899f08d6) (w 0x283a510c0e30015 0x11845e3880105be 0x27d4316839d133e 0xe044ff8a03124a))) (q (q (w 0x27d41ab8461090e 0x1d3c4fc4a0f933e 0x245400549f9943e 0xeac4cf8a0f0832) (w 0x283e31689f5124a 0x102c5cec2730961 0x267c507834312e6 0x27d4492862d073a)) (q (w 0x27d43bb899e941f 0x18b23bbc62d13ee 0xe045344b7f96fe 0x38c2858a91161a) (w 0x1064396846b178e 0x27d44cf89150016 0x2dfc4d04a69924a 0xeac507877714d2)))) (q (q (q (w 0x27d431689f7073a 0xa3c2d3462d924a 0x268620b85088eef 0x1b1a507c925133e) (w 0x10fc187834317fa 0x38407384650fda 0x2edc3e3890b0016 0x12d40ab8a6d06ae)) (q (w 0x27dc507890114b6 0x27d44cf880316f6 0x281a363c513124a 0x27dc4d08a6d06ae) (w 0x268649289f5133e 0x2432507c3d913e9 0xd8c1ab800b12e6 0x106436389f5141e))) (q (q (w 0x24a2486c925133e 0x301404089ad04d6 0x1a5c1f987fd07be 0xd0c005835713f2) (w 0xe741d584ad094e 0x105c20587ff121a 0x1e1c4fa899f0832 0x268450b89250c5a)) (w 0x256c5130d8e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(12,770094),(30,954875282531164297),(67,86441664446133808216096785),(77,103367400751576146292432918),(107,129660319644891343849947155),(109,8117414157133615882380),(110,121510196502728),(172,129206509478086),(190,14631010459),(191,3383607),(207,121508719665298),(213,4192714342501109059612010883309064809450373186),(241,14905419600110310195234),(249,1612355193964781609),(253,1135039612953886923),(254,10846928735012546469894),(255,10847144907794660253702),(256,10847144912192706764806),(262,103367400751576146292432966),(270,16174620839),(271,1135039612953657449),(284,10994736881380184383498),(294,12684976266),(295,9187564043225576104141),(313,13624369247),(329,11289668611578937106450),(330,282280554095039643588122443794),(331,11289920815357093109778),(344,127243722429311588778786836),(385,11584965138294637936671),(413,14794739153262386675778),(423,129758144356491),(424,12027664488512367419398),(425,4237315833064303522959802078134545244209348674),(426,14462706768234112671750),(453,13892149319),(459,12175256455500821782538),(460,12175328513094859710474),(461,12175328519691929477130),(514,12470404365078758055954),(515,12470512451469814947858),(516,12470512453668838203410),(519,118211795427475),(522,129207314800733),(550,8634116677871190270156),(561,7933045819780329840787),(585,136354006220952),(586,113809856585862),(598,116005389721630),(614,2515266406971510306941989988876316),(624,138553297944732),(625,1094495120471548054),(629,8671005662968670707912),(663,8966104026352293486731),(664,13282196222757367775272),(665,13282196226605859799080),(695,113812943519879),(696,13429788191944845393964),(697,13429788193594314162220),(707,113812742193227),(739,2434178864865468816033824912195636),(740,13724936101522781667380),(741,13724936103172250435636),(772,136904768684193),(790,9731563550),(791,28992077918),(798,14351864145614343323654),(799,120410415939723),(800,14499438098204019736582),(801,14647012050793696149510),(802,14315123789751604543522),(803,14942159955973048975366),(804,15089733908562725388294),(805,15089887040847405711394),(806,1896072624640409638),(807,1616823056242884630),(808,3514655),(809,3547451),(810,3121523),(813,3350799),(814,14499591230488700059682),(818,3449113),(819,3514649),(820,3547417),(823,3416349),(824,3514653),(825,3383583),(829,4722789838828884672526),(830,19261292638),(833,14647165183078376472610),(834,14794739135668052885538),(835,139104396075184),(836,3187015),(837,3186983),(838,1139547611231617208),(839,1040450275608019079),(845,20335034462),(846,3547439),(850,8966090515553747280019),(851,3186995),(853,3318091),(854,38690090848697360352739384),(856,1400645325454360590),(859,3547447),(864,3383611),(865,2580783),(867,138545378091038),(872,10551929453568162258970),(873,3318099),(874,2028448957264014187361744988487686),(875,14942313105852063088706),(876,27808651491856696322809878),(877,133056745922699),(878,6678442016945235722380),(879,15052993570294320398402),(880,68725584363552),(883,3187019),(884,391851652568793113),(886,3481935),(887,3514703),(888,3187027),(890,4722762847470307696671),(892,2332704912893443004169322554933270),(893,1089990971155439762),(894,972895731106570441),(896,3514711),(898,3383643),(899,5838848023),(901,1058472370632253645),(902,3514715),(904,111838108835827811051290708),(905,1139547609419415733),(908,3514721),(909,3039575),(911,38689094629935189449990175),(913,4722789871818260496410),(914,1085497268340646093),(918,1040450275608486035),(921,129206508961931),(922,2973999),(924,2974043),(927,118761685925911),(930,63145348290971402350547985950191345693),(932,3088753),(933,86441664356061815668711446),(934,1139547610761625781),(935,3416435),(936,3039595),(937,9335169527061703000269),(942,121509928083598),(944,316950433453554850310979813432),(945,232749654376493142173167067150),(946,132505983885488),(948,20106703344301110340738612848971055138),(949,1094495670428213395),(951,1040449725315375251),(952,11326598117525976858630),(954,1139543212648243404),(955,1666395641519497271),(956,4722789854223926706202),(957,53199119357155448965939336),(958,28455207006),(959,1058464123824783505),(960,990912328303329419),(965,1139544311153000629),(997,1139544312226742453),(1026,12685041810),(1039,1950091627960025114),(1041,1085495068377907400),(1043,75264524664623017563381962),(1044,1121523315305160857),(1045,2596381189803451020664020305960974),(1046,616566985499189437667938509002),(1047,9335174030110165246157),(1049,136904768684201),(1125,1094495120471548102),(1126,196819561537603),(1127,196819561537571),(1128,11142049619144025038865),(1129,113812742209670),(1130,113813010866315),(1131,1117024659184681049),(1132,10551947470165694996502),(1133,94017909022854),(1134,3449209),(1135,119311441690777),(1136,13872496542763753201752),(1137,1035947767907999771),(1138,13023824671998182899726),(1139,27717009502),(1140,13893189647),(1141,1950088878576943126),(1142,4722911482202540408888),(1143,23690477662),(1144,132506990280809),(1145,9664602142),(1146,16107307038),(1147,20771479616325677961960456857401491490),(1148,3481959),(1149,233653133688870),(1150,4722911475605470642232),(1151,38690090862213657397018712),(1152,1058466873409683663),(1153,129207314800711),(1154,127008023109834),(1155,113813078196363),(1156,954876934080757899),(1157,13892804747),(1159,129206509478030),(1160,136354006221005),(1161,3547423),(1162,118211392708743),(1163,11142297321521979711530),(1164,15200693644017212915800),(1165,28723642462),(1166,2482463),(1167,1139544858761240749),(1168,968386083359498375),(1169,86441664500191847218667534),(1170,1785951),(1171,11142315338119512449038),(1172,1360145914559447054),(1173,7637848342013284106256),(1174,1135043461982617785),(1175,14020088512500382261301),(1176,1288059732078305294),(1177,12416606354),(1178,139104396075240),(1179,9335043381186522202252),(1180,1121523864993988761),(1181,1139547611231568050),(1182,103914385932346),(1183,316950433268988321584915120160),(1184,1121530463808848073),(1185,7969754636150751002760),(1186,103914385932318),(1187,3449143),(1188,14631485535),(1189,120407060603014),(1190,12802616899589953486880),(1191,196828218581062),(1192,3416379),(1193,1292566082363932698),(1194,707150362641645626),(1195,28186771550),(1196,1139531116141191322),(1197,3481903),(1198,1414228693312036890),(1199,2810167),(1200,1292563883072208918),(1201,3449175),(1202,2810143),(1203,232759326963731751916523438102),(1204,3383639),(1205,2547999),(1206,117658147283078),(1207,86441553801713007995387935),(1208,4722789847626051534862),(1209,139103053766856),(1210,136353803870262),(1211,2892119),(1212,3416445),(1213,9187451414198067822728),(1214,1121530462063755417),(1215,11548112178695171801122),(1216,14315123807345938333762),(1217,18136064257745605194104854),(1218,3416411),(1219,2842967),(1220,127008023109774),(1221,118211393167502),(1222,9187528005075795230806),(1223,1139547611231748312),(1224,232756606401022273084432007182),(1225,16644055070),(1226,139104395829424),(1227,16644055094),(1228,232759326963731751916523429902),(1229,1135041812513890484),(1230,13208413754460270542886),(1231,1753183),(1233,136354877939814),(1234,232747236229651964539936358414),(1235,126454307012635),(1236,4722789838828884639758),(1237,16644964481),(1238,132505715417264),(1239,11584825526706189361181),(1240,76171514204269013099806900),(1241,1117024664621359281),(1242,11437373169657520209951),(1243,127007485706375),(1244,16174678121),(1245,94905289007684416478355482),(1246,136351858401432),(1247,3449203),(1248,16174678125),(1249,118211392684167),(1250,8080646800016091431062),(1251,1035947767102824487),(1252,1950089428668399638),(1253,4280162569847780556822),(1254,113809588076679),(1255,16616688732438838669006218255830958086),(1256,2028404384168011861222355525255174),(1257,113643749955256794804297784),(1258,1693419988129865753),(1259,1135043453391888414),(1260,11142315338119445266446),(1261,1612345848116142155),(1262,455615435328185125307208048783),(1263,977373487780929670),(1264,13651153631026661179442),(1265,1139545411738575036),(1266,136347495784491),(1267,1139531116342476954),(1268,104575551798932479471476767),(1269,1612345296145539119),(1270,3121467),(1271,1058466322848465038),(1272,129207314800782),(1273,131955220398097),(1274,1687647),(1275,15772246111),(1277,139102985822269),(1278,232760536037143348377290981390),(1279,10201325592),(1280,16106373137),(1281,778294),(1282,1666395089549090871),(1283,1139531116342493384),(1284,118211393175753),(1285,1117027414004408500),(1286,12507342870528068485154),(1288,139102986403957),(1289,139100838338653),(1290,20771641895413477735266988153133924386),(1292,3481963),(1293,139104060407989),(1294,11585073225236054728730),(1295,3416427),(1296,98416425255046),(1297,6235720152578331345032),(1298,127007486189710),(1299,139102986403949),(1300,1950091627960090666),(1301,132506990731465),(1302,1040450275608510671),(1303,9298086821201158496334),(1304,1058466323049865370),(1305,1139547609218121885),(1306,914325292021031050),(1307,114852675792884724251983932),(1308,1094495120404332698),(1309,3449191),(1310,1040449725315760270),(1311,121510599164104),(1312,118211594494102),(1313,69521167673662057454157958),(1314,986404880519880904),(1315,1117025214578606280),(1316,968389382498336903),(1317,8080651300866335768730),(1318,119311240364231),(1319,120410617782426),(1320,104575551798932480008347677),(1321,9298280542513307254996),(1322,31435871654542306642804758),(1323,9187577558973267247304),(1324,1914089222441615402),(1325,968389382498762887),(1326,1135043461982617789),(1327,136355885326525),(1328,6383294111765882896523),(1329,13825605686),(1330,990912329109119178),(1331,932356730410188854),(1333,1139539913039519898),(1334,129207314800838),(1335,9664602166),(1336,136905573990569),(1337,79168461332495),(1338,13825351734),(1339,10589007610744807292960),(1340,16106569745),(1341,86441553801710807428620317),(1342,16106774582),(1343,38690238458685344117882936),(1344,576512435524665376),(1345,136905372827879),(1346,38689574254288856049926223),(1347,68725584314442),(1348,8634067138824709456076),(1349,232749654376493142173167042574),(1350,130304812941480),(1351,1135039612953886941),(1353,132506990739625),(1354,1630371792169033802),(1355,109412682498185),(1356,109413823348873),(1357,136905372786864),(1358,7748434220419281494070),(1359,2028466291749516060052333485178886),(1360,8929215044004330725581),(1361,16174096433),(1362,856686849419560108616812060701),(1363,23287824478),(1364,60452784991338113027678348),(1365,1040449725517127830),(1366,1558314196654440474),(1367,1044962121036120208),(1368,38689020838453646253621274),(1369,262466865186225991416331452422),(1370,2515308503280075497729613917339700),(1371,120410416455822),(1372,1292563883072307222),(1373,1085497818096238760),(1374,563016479981961241),(1375,1139544862318100653),(1376,1612355194636263494),(1377,129207382008015),(1378,118761685434439),(1379,108861181247542),(1380,38689094625413994817773590),(1381,27918336094),(1382,4722929484506018873373),(1383,4722789853673566847002),(1384,1053962173465329862),(1385,25569525854),(1386,4722929496601989464156),(1387,9335137998014275797193),(1388,55616491349509745386070151),(1389,15200693646216236204092),(1390,114852675792881974466011165),(1391,16107814966),(1392,626471110239484295984830455961),(1393,1135039612953886924),(1394,9187577560621595156690),(1395,1139543212648243401),(1396,1855549574715203609),(1397,1139544312226930876),(1398,24361566302),(1399,1121530461929537689),(1400,4722789852024635015190),(1401,20771641885508748347590385332159676450),(1402,16107307062),(1403,1612421173588320326),(1404,118761685926023),(1405,13893189767),(1406,139104396075153),(1407,123615100291544634567647238),(1408,8486475169637500305608),(1409,120410416398475),(1410,1121530463808970968),(1411,1139547611231781084),(1412,13892698187),(1413,122407096840658888262115334),(1415,38688983931451398062055450),(1416,1058466873409683661),(1417,4722789838828884672534),(1418,12507189738243388162054),(1419,134156727500883),(1420,134156726722611),(1421,1135044011470176477),(1422,7627107077052457967525339046019156),(1423,1139531665762771132),(1424,120960977551507),(1425,132506923409584),(1426,120960976576539),(1427,2332724719933924086383570313297926),(1428,4722929496601049923644),(1429,9335174031209609765079),(1430,16711622828),(1431,132506923172013),(1432,576524531696123986),(1433,1139531666299707580),(1434,7342524800849396482188),(1435,12617996332616565317657),(1436,2271899778577775247328590166507564),(1437,2271899778577775247328590166507581),(1438,12684951709),(1439,1058466873409659034),(1440,8596975459854200217740),(1441,1139545412074275037),(1442,1085470876638642321),(1443,8929215044004330766538),(1444,114852675792889122835365948),(1445,38689094607384202944135193),(1446,103916265373864),(1447,101716906573977),(1448,2068998919981883390543564107759622),(1449,1040450275608510665),(1450,118761685434451),(1451,12416549017),(1452,544757697290793403921059741836),(1453,968389378673074311),(1454,777500098112323837167787278395),(1455,132506990731433),(1456,1085497268071989420),(1457,10551947455322220896270),(1458,16980091048),(1459,1040448076048335047),(1460,2312442308819152052944432278290450),(1461,136905574121644),(1462,139104060407965),(1463,7627077366491404415415201427030088),(1464,930969599633468180381940777009),(1465,15053056623988175429650),(1466,139103053611165),(1467,76473081472792229632860314),(1468,8929264583050610270409),(1469,1917031),(1470,16175169681),(1472,15503802463),(1473,9335169527061367455961),(1474,8929206035155875692742),(1475,1135039612953878729),(1476,118761684885527),(1477,16175136913),(1478,16174424169),(1479,85764121804817),(1480,139104597278901),(1481,932356183204905094),(1482,1666447868389384242),(1483,6937420966373282454330931436748870),(1484,932356183943151750),(1485,1058466873409249419),(1486,990912328639275103),(1488,103915392925853),(1491,111833755868118619438080050),(1492,7564079388915934544008),(1494,132506990739601),(1495,120960977158219),(1496,599233709292125307270466224332),(1497,534854176828936409132123234440),(1498,57494912121699336083321736398595416090),(1499,121510733349021),(1501,1121523315238314134),(1502,136905573728345),(1504,132506923630797),(1505,1121528814004502732),(1506,76171514204273960835252428),(1507,136903762043084),(1508,136903761952921),(1509,1035947225669820618),(1510,12064621030353373036610),(1511,76171514204273961841959128),(1512,136904768684185),(1514,995415378108162204),(1515,120410281820243),(1516,132506721919145),(1517,1058466323519676623),(1518,1135041812513849533),(1519,1139540462862180509),(1520,1139539913106366621),(1521,139104396075113),(1522,1139547611365474472),(1526,1040451924875927757),(1527,113809252556943),(1528,9335174031210750632136),(1531,1139547611298881752),(1532,127008090284239),(1533,86441664338047417159204889),(1534,130306826453197),(1535,1121515068766748853),(1536,118211594469399),(1538,118761685901447),(1539,2150183031385254387290908018622474),(1540,112443752373287390525685842),(1541,1139544861915447469),(1542,1139547611365736648),(1543,986399382491603098),(1545,9335169526511544508630),(1546,6937391252185562137352696987500616),(1548,127007486197961),(1549,86441664482175249685929998),(1555,113812742226065),(1556,11275657359),(1557,13893156879),(1559,121510599155912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253289,get4 s2253289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24364928b9d095d 0x29041ef802711a5 0x25cc48649a186ae 0x18b44fa899f1342) (w 0x12b625686c7124a 0x2ba2316c9f70a15 0xb542da817f0b6e 0x147c00581ed01c6)) (q (w 0xf7c16f8381004e 0x27fc21f8a030686 0x237c25881071002 0x232c5558273178e) (w 0xe741d5862d082e 0x12b43fc8361124a 0x1fe45c0899f13ea 0x185a0bfc4ed095a))) (q (q (w 0x290c23542738ace 0x18b612089d0895b 0x2742363ca4f1495 0x10dc234490d83ea) (w 0x12ca492c3631492 0x2904363499f89aa 0x1b0c17e46c788ca 0x26861c0851e8d87)) (q (w 0xd0a4fac3450a35 0xfd42d549f786ba 0x7e40f889d093f3 0x189c1e384de83e3) (w 0x9c43c749ff8c52 0x283e14785a89407 0xd4250bc45d07bd 0x16a2521c331179a)))) (q (q (q (w 0x1a741314a4b8e9e 0x2a4614782d094d3 0x156222cc45907bd 0xd8428f4ae98712) (w 0xe041be8468961b 0x1c8650f872096ff 0x14625c0c62117b9 0x1b0c1344b9d86de)) (q (w 0x2b162368ac48d87 0x108a5bfcb7f0a91 0x10444f344238872 0xdf41ef4b9f8686) (w 0x133c59989e69747 0xc2417e4b33867e 0xd644d04ba58512 0x253e4a786009757))) (q (q (w 0xdaa5dcc37d06d5 0x3c40c64bbf86f6 0x15042cb40f182c2 0x22404b878682c3) (w 0x1fc40428790979b 0x25c4d44bcd979a 0x2f9e08f845297a7 0x1fc25f4c0770185)) (q (w 0xf9c4574beb87ce 0x1fc40ad87d297e7 0x132c2814bf590a2 0x30465f587fc9807) (w 0x18ba545c11f1515 0x166c4234a299452 0x30761f387fc982f 0x307e42883e90f1d))))) (q (q (q (q (w 0x1092610c3e710a1 0x178a611c4a90872 0xdc0a649e393c6 0x17864f185e0984b) (w 0x1f924f1c3e913e5 0x30a4f9c4bd097e 0xf9c3e9407980f2 0xf9c44d4c2d8fbe)) (q (w 0x1eda619c8751863 0x1f3a61ac89f08fe 0x15d42cc4c37897e 0x12b620d84ac9873) (w 0xec261dc3e70f39 0x167a1d8c4b5149e 0xf9c3d94c3d8bf6 0x1f5c26588a0987f))) (q (q (w 0x28bc43f49f393e6 0x31061f9879e945f 0x1612621c5cd0c4d 0xe40604c45878e) (w 0x2c5e2db8b16988f 0x278e4f18c3b0f21 0x18a261dc5610ff5 0x49a622c627188a)) (q (w 0x2a624c46515f2 0x148c2c94c4b813e 0x313e01d814c989b 0x85c1974c5183ae) (w 0x14d42cc42178432 0x314e032817a8433 0x16aa62ac2e70c09 0xb9c3014c57937e)))) (q (q (q (w 0x150c5ec4c598bb2 0x316e1f4878697b3 0x150c5ec8b430c05 0x2f662a188329687) (w 0x315262ec5750c4d 0x317e5ec81eb0bb2 0x189a5c8c5f91721 0x10fc1a1857f062a)) (q (w 0x15042fc81eb1722 0x7aa5c8cc5f0a86 0x2d0e5c88c591686 0x8d45658a1f0aa9) (w 0x317e13f859c98b3 0x180a630cb9103d6 0x31842ec86290576 0x2b425a1cb911686))) (q (q (w 0xe443fa4b9186b2 0x318e1c884a298c3 0x1552632c3810a9d 0x12f43fa4c67846a) (w 0x15dc29b834298d3 0x31b6353864498d7 0x602637c53b0685 0x18e44644c7180ca)) (q (w 0x23ec3be4c738c6a 0x31d612b859a91f7 0x31de23984750f85 0x1e9a63cc47f0f69) (w 0x3ac14f4c7b88fe 0x224214fc2b90b62 0x21ca2d8cc7718f2 0x2c0263bc7b308ea)))))) (q (q (q (q (q (w 0x1ef263cc46106fa 0x11d43e04c7d88ea 0x32061f387be98ff 0x320e16d828915e1) (w 0x9fc642c27903d5 0x322628287fe990f 0xff404d871b0b55 0xcf41d983dc9917)) (q (w 0x323e2a1859c991b 0x140a5fdc1c117f5 0xdfc0204c9192ea 0x2dc46f81549927) (w 0x25b40d34c9580ee 0xf741bd802f185e 0x52c1f3883b07be 0x2dc64a884702aa))) (q (q (w 0x25b264ac2830166 0xe0c0a580bb004e 0x27741ee4c97891e 0x237c48a83c1092a) (w 0x68c0d6843f192e 0x125264bc32f192a 0x32660a781550042 0x6041ee80e113b9)) (q (w 0x242c5e484d50782 0x68c0d68c99192e 0x29d44eec32f192a 0x211c0f580fd192f) (w 0xcb4141827704fa 0x209a64cc3250652 0x20b2413c3c50796 0x20ec41381ad185e)))) (q (q (q (w 0x12341f983e9108e 0x29e2413cbc90912 0x1e3441380fd190e 0x209e192832d1932) (w 0x20b60e184bf1501 0x2ec41d83c507b9 0x2074040809714e6 0x32662bd862a94f3)) (q (w 0x12dc2658845109a 0x1c541328503046a 0x6e433c867312b6 0x326e0e1815b08da) (w 0x20404b8ab71075 0x11b4416883f1936 0x15fc3a68c86905b 0x18d431d884d108e))) (q (q (w 0x5fc41387cd105a 0x2074192826b1792 0x2132413c8370fd6 0xe8c417883f155a) (w 0x15dc2ae83890782 0x9941168235108a 0x19d433c898512b6 0x9ac1418a730372)) (q (w 0x70441b815b103a 0x20b641387ad0fd6 0x20ec13e8a9707bd 0x20404b8a7314f2) (w 0x20be3f5881d065a 0x20b4423863b1935 0x1fac40e832504d6 0x20b6413882f106e))))) (q (q (q (q (w 0x213441f86351055 0x20ae25b8b75176e 0x2c2bb8afb15bd 0x12cc590855d02f2) (w 0x12f441f4a798746 0x213431a850314f2 0x8b411a88451932 0x19cc4ad871504ca)) (q (w 0x6a253cc46d0cf2 0x55c41f84b3078a 0x20ac53c81b91246 0x20bc41687cd038a) (w 0xc94196826b067a 0x11b441b87eb103a 0x2c4a415c8270f5a 0x21340d3863502ae))) (q (q (w 0xcb41a18a330886 0x128a416c7eb064a 0xe240b78a9f0976 0x20ec4808bcb107e) (w 0x2664229834b07ea 0xdec28f884303f2 0x2114416836d0702 0x256c1328233046a)) (q (w 0x19e40f6898512c6 0x6ec4d286750cee 0x20741358841100e 0x20f4088846d106e) (w 0x1eb441581c5178e 0x2a0fcc7eb104e 0xb1c2a580e7136e 0x11042218603034e)))) (q (q (q (w 0xdec59a805b0686 0x9f41ef83dd03d6 0x29cc41d828304ee 0xcb40fc8081012e) (w 0x1fac40e83250652 0x2b1a0fcc82b104e 0x1fac40e8081012e 0x21345738846905b)) (q (w 0x8d431a863b108a 0x256c38a82650a06 0x20b40dd86790ce6 0x12dc21f834306f6) (w 0x11b441b87eb103a 0xe2425f84a2905b 0x20ec4808bcb107e 0x2664229834b07ea))) (q (q (w 0x26140ad846d1086 0x1d2c33b89630cea 0x20f408881c5106e 0x18ec60149998fd6) (w 0x14d43148847109a 0x2932519c46d0bf2 0x28cc301851f0882 0x7b411a88451332)) (q (w 0x20b440e89a504ca 0x19cc38a867912b6 0x4440e288370e96 0x26663f58bc7107a) (w 0x2cd4519c05b00fd 0x20ec13b83df07ba 0x2664040809714e6 0x71441681f90f9a))))))) (q (q (q (q (q (q (w 0x20ac5e3883d0222 0xc94194832d04d6 0x209c3d687eb103a 0x9dc53741f982fe) (w 0x1422413c5db03d6 0x2bd2415c1eb0ba2 0x14ec415882d84ee 0x181442388270686)) (q (w 0x7e419486070446 0x15042ed8342904f 0x181c3028827190e 0x7c22edc32903f2) (w 0x6e4119822f02ce 0x256c328826504ce 0x213431a877d1236 0xa8c2ec8843038e))) (q (q (w 0x321c29a8a730f1a 0x210440388390506 0x69a0f8c81d04d6 0x56c41f87cd176e) (w 0x209e0dc892302ae 0x2774083874b0f99 0x25c417883b029e 0xcf440e8325104e)) (q (w 0x7a414282c50bb6 0xcb40bf81f10446 0xca40fc86050c0e 0x19f2415c7eb106e) (w 0x25c0de49998c76 0x68c083883b02ae 0x1eb403b814f13ba 0x20ac0e181c50f9a)))) (q (q (q (w 0x7a416282851332 0x211c11185db064a 0x181c196817f03e2 0x20dc19481f90c0a) (w 0x7aa2edc81d0fd6 0x7c42ed882b905a 0x1814303822302fe 0x20dc3f5832903f2)) (q (w 0x7e6643882a83e3 0x211c0fc827d14dd 0x9f40f541f9990e 0x1eb2415c2770bb7) (w 0x102416c83d1696 0x3f40aa49998042 0x293604b883a93bb 0xe2453cc3dd1075))) (q (q (w 0x6e42518081012e 0x1c7438a89130e0a 0x20ec06e83dc956f 0x41c040809708ca) (w 0x29e206ec1b70372 0x1fac40e8081012e 0x211c141878c94f3 0x372563c3e707d2)) (q (w 0x2adc28189750cfa 0x12dc3f5817f103a 0xb1a55bc1f1132e 0x3bc1438b4b8b6e) (w 0x25e40c682ff0c32 0x19be187866f12a2 0x19d438b80dd1921 0x25cc3e6884d0cde))))) (q (q (q (q (w 0xca455b883f176e 0x7e441b881d064a 0x265c25b87eb02fe 0x29e447240dd83e2) (w 0x3742368c2f0a06 0x265c25b87eb02fe 0x3945f740dd83e2 0xf7c230846911a6)) (q (w 0x25d441d8357180a 0x5fc2818ac708da 0x23960f88997096e 0x20f40a981110f59) (w 0xf7c1ab837b06fe 0x41c04080971076 0x1c7448981b70372 0x207419480dd11ca))) (q (q (w 0x37619687eb02fe 0x239255bc35914d9 0x20fc3e68bb711de 0x20dc06e816f02b6) (w 0x7c44cb87eb02fe 0x3f464b884681bb 0x1e343d687cd0506 0x3740e381c50386)) (q (w 0x1fac0fc83250652 0x32544cc40dd865a 0x3f44ee81ad029e 0x2bec5c948e583ce) (w 0x4045228c7091df 0x23bc51a81ad01b6 0x1e341f4883b1216 0x20bc33d499983d2)))) (q (q (q (w 0x55c0e281010686 0x7e40f889970f5a 0x1922417c7eb02fe 0x4340dc86df0116) (w 0x244c1dd83ef0212 0x7143178a811626 0x1dc1a18109884e 0xa0c423882f035a)) (q (w 0x201c41c81571332 0x11fc4cb881d1082 0x5fc0fc88e50f5a 0x37419483250fd6) (w 0x20be0f8884b065a 0x1dc03988ef14c5 0x6a40808343078a 0x7e4192882f034e))) (q (q (w 0x125a080c32d01ba 0x211a221c44301fa 0xa0c3d684970212 0x6b40ab8999192a) (w 0x4042368443034e 0xca442088071072 0x5fc0fc881d064a 0xcb406e89970fd6)) (q (w 0x1194416410183e2 0x299a084c17f029e 0x11b44ba89bb176a 0x1b043828a791076) (w 0x19b40dc8ac70a06 0x19bc0c686750e2e 0x18a442684cb061e 0xc9419480ef058a)))))) (q (q (q (q (q (w 0x265c0bf81f9103a 0x70c41b815b03e2 0x1eb2221c0dd0fd6 0x41c236847f029e) (w 0x19d438b81b70a06 0x70c0ad84cb0cde 0x246c32888268cdf 0x17741a183c314f2)) (q (w 0x19bc426862b0c52 0x4043e681c30886 0x212c41b83250652 0x265c3f5817f03f2) (w 0x4060f8832d01ba 0xdec1d4841f0211 0xa0c1ef858506ae 0x25c5398a791076))) (q (q (w 0x6dc0dc81070102 0xcfc19e81e9103a 0x18ac0e1815b0202 0x19bc42686290baa) (w 0x212c0bf81f9132e 0xcb419487eb03e2 0x19f441b832501ba 0x4260f8899702fe)) (q (w 0xd141ab86e91079 0x1eb453a841f87be 0xa0c0598c95108e 0x6b40ab805700fa) (w 0xca408487cd034e 0x1fac0fc81e9064a 0x40419e832d01ba 0x107c040867a8213)))) (q (q (q (w 0x4044cb8ac71076 0x3f43d681c503e2 0x5fc0fc84430f9a 0x29d20f8c7eb0212) (w 0xa0c05988470ade 0x12cc02d800b00fa 0x55c0b781a9107e 0x110c3e680fb03e2)) (q (w 0xc94080833d0212 0x1fac0fc81e9106e 0x277206ec0dd065a 0x55207dcbc905d2) (w 0x4062a68381070a 0x308a084c4451701 0x16c51a41f181d2 0x107e27989e883f3))) (q (q (w 0x28da221c6311691 0x13dc5f3466f8c66 0x26e277809a8cf7 0x2b82374c4f11549) (w 0x13e404347178906 0x209e2798922810f 0x2da2416c4f71835 0x14442e3482f866a)) (q (w 0x23961998c068b8f 0x29fa477c63711fd 0x143c47b48ff8c62 0x248e2868af291ef) (w 0x1da24ccc50f1429 0x1405247698a1a 0x1c09540a38146 0x136438b40a58252))))) (q (q (q (q (w 0x4ae2748b368253 0x27f2106c4ef0419 0x13c454244e989e6 0x19425583b28e2f) (w 0x27a60e187e48767 0x12c24fec02716b5 0xfa43d14a15896e 0xd2c28c4a359106)) (q (w 0x197435d82e0946f 0x2e7c4b9878085c3 0x1e060ea88f28d77 0x2002479c349153d) (w 0x291629085230c06 0x298e44785b91125 0x166a533c3a915f5 0x10ec2324a738b02))) (q (q (w 0x29fe070812694f3 0x1562542c3cb00fd 0xff42d247398e72 0x16042f08abe954b) (w 0x179621d85e4958f 0x2be2570c5b91095 0xfbc4cc4af3882e 0x11ac1bd8a3e966f)) (q (w 0x10fc3024b4988ca 0xd6c1ed4b5b8bae 0x1c6e38d85a896d3 0x1e1a5c0c5830b35) (w 0xfd450a4b9384e2 0x2ed632a8442942b 0x2b4e3188ad30885 0x2c5e2508b170c31)))) (q (q (q (w 0x246c473870d0eda 0x301e13f859a97cf 0x9fc60dc5390b39 0x31c61a587f09847) (w 0x32463ff85050ff5 0x14f4301899b0c0d 0xa3c169499b85da 0x18c0338a38992b)) (q (w 0x21e40fb883a992f 0x327613f8c8e9937 0x327e2eb89950685 0x18a42bf8b5b0685) (w 0x16742a08c9f0c4e 0x189c2ca860296b7 0x32860ad87d6993f 0x2d6a651c1b9104e))) (q (q (w 0x1d442d34c9f993e 0x327a3a8c28f18ce 0x2d6c13c8c9d17ca 0x19da64ecb6516b7) (w 0x167a64fc5a7137e 0x2d6c2a186030c3e 0x180a5adcc9d04fe 0x5bc6504c9d8b9a)) (q (w 0x17ee2fd86269943 0xbb4173858103d5 0x9e42cd4ca596b6 0x47c08787b4994f) (w 0x2d6c61e86269953 0x32945a1831904f2 0x29560fb8a5496b7 0x30f641b82351089)))))))) (q (q (q (q (q (q (q (w 0x6b40d3805700f9 0x5940b787c6994b 0x1eb4088883c9957 0x24744134ca99952) (w 0xe242ab4cad84ca 0x2146564caf8abe 0x29a6534862e9963 0x105c3634cb383ee)) (q (w 0xdf41c088ca996b 0x2c1d58c78996f 0x232c2da851d01c6 0xd0c617844515e6) (w 0x293c65a8a39196e 0x264265cc4170962 0x18cc3be499189f2 0x32f608f82d49977))) (q (q (w 0x99c131804b0c59 0x32fe16c832e8c5b 0x6e44a381bf05a2 0x330618282f912ae) (w 0xb5a5fdc15b17f5 0x33160668cc3851a 0x78a663c3cb0b11 0x3326288820b055a)) (q (w 0x20ca665c1250015 0x28ac5ba48338a7a 0x333e22085de999b 0x69c0d1807709b9) (w 0x334e0f7826699a3 0x2ef2507c3fd141d 0x7dc4564bbd8b6e 0x33561338927108a)))) (q (q (q (w 0x6e266bc56118cd 0x1b5a66cc16f010a 0x183c2f94cdb8986 0x337e263876899bb) (w 0x338626384c30dbd 0x15c266dc4c719b5 0x15c62c983eb0486 0x338e16e82db0c95)) (q (w 0x145a672c08113e1 0x33a62918ce783ee 0x1dde4478a630eed 0x1552531c09f136d) (w 0x28342024ceb9432 0x33b60b5863c941b 0x1672677c5350c05 0x18ba4c6c88d131a))) (q (q (w 0x2704446481f903e 0x22140b78aac99e3 0x1572679c3890752 0x33de2bb8cf5873e) (w 0x33e62bb83a30ab9 0x1de267dc55f1505 0x1fcc442894902de 0x25e44c28b169293)) (q (w 0x33f618b81ea962f 0x167262ac5d118a9 0x5dc5184cff8a6e 0x340e08d863c9a03) (w 0x31c00983730da9 0x18641df8047086a 0x6340dc81b70a06 0x194438c876d031e))))) (q (q (q (q (w 0xbfc36286c10ce2 0x13b4187815b0996 0x15142ce40478c6a 0x63e1c2859c818f) (w 0x2bc21dfc0f70259 0x32641a1467185ee 0x341610885f28d8b 0x172a683c4bf14a1)) (q (w 0x55c5d345cb885a 0x252456587790e9e 0xad415c8628974f 0x2e562db8b949a13) (w 0x2b3a685c5410b39 0x17343144d0d82e6 0x344618586449a1f 0x145c28d83710a65))) (q (q (w 0xa34662877886e3 0x1912299c62f0d6e 0xd0a662c63d03e6 0x344e2cd89ad078e) (w 0x191c0f185c10b4d 0x32540fa81ef019a 0x27422e0c28f1522 0x45408d8d1585ba)) (q (w 0x7bc12389d09a2f 0x994134861b03ea 0xf742598081096e 0x55c0b7816b110a) (w 0xbf45d28301051a 0x3466406888710ce 0x24bc28b85c319bd 0x157c0fb86170c36)))) (q (q (q (w 0x8bc282855d1112 0x219c6798d19045a 0x222266fc635101a 0x9a40fb8d1b8a0a) (w 0x6f408d8cc49a3b 0x3452662c28905f6 0xb5c168811b05b6 0x19440fb8533198a)) (q (w 0x28ec31786b71236 0x346c117823312ae 0x337c43980971a3a 0x20f4406888710ce) (w 0x246c3868891104a 0x1db431786530d3a 0x5fc4ab8a3b11ce 0x9a2662c8930c6a))) (q (q (w 0x20f444481f711d2 0x345c16848e9904a 0x7dc11982f505ae 0x33cc282888911d2) (w 0x20f4406888710ce 0x224c184830d104a 0x347441e48e990a6 0x7bc1684cdf904a)) (q (w 0x18f43228d1585ba 0xbd40de81150236 0x25c66f823305f2 0xc3418488e910e6) (w 0x20344438867198a 0x19444488825107a 0x1adc34e891b0e1a 0x224c31a817f0c5e)))))) (q (q (q (q (q (w 0x2ba468c48e990a6 0x2ba644582351126 0x18f4322824718cd 0x249c13481f503de) (w 0x5ac5748873012e 0x221c433830102ce 0x222c11a8ba5101a 0x33c46334cc59126)) (q (w 0x1a74493826b19ae 0x18d43178acb143e 0x319c1088cdc99bf 0xb44146863d0c8a) (w 0x98c135832f05b2 0x33761868305046a 0x33c60b3828d159d 0x19140ea81ef19b9))) (q (q (w 0x244042863d0f26 0x1f546788cdf0116 0x2e94662830f061a 0x219c474888b046a) (w 0x209441e880d110e 0x194c35b869d1122 0x239c3b6875f0c5e 0x224c31a8acb143e)) (q (w 0xb5a474c85302fe 0x2e9a662c269036a 0x23a43bb4ba7896e 0x20f44488957137e) (w 0x18d40bf87f310a6 0x33cc1ee47779126 0x23a6040809710e6 0x18f4322826d1319)))) (q (q (q (w 0x7dc4c6c1f503de 0x23a4132826904d6 0x2034443886702d6 0x84428b4cdd9126) (w 0x22c048863d0c8a 0x337e0fb826304d2 0x346a68cc2cf0379 0x3374180830d19be)) (q (w 0x2094406888710ce 0x1a7448d870d19e2 0x194c5d289571476 0x224c41e86350c5e) (w 0x9ac4c64cdd90a6 0x21cc04b892704d2 0xc040b58b7b15d2 0x18d4406888710ce))) (q (q (w 0x26364458893174a 0xcbc16a82ef1951 0x1e4c32281d5041e 0x22c04880850c7a) (w 0x219c131826904d6 0x2ba641e880d110e 0x5ac0458d19159d 0x7d40f786450c7a)) (q (w 0xc3c18687d515d2 0x2e9466e898d060a 0x1adc329876d143e 0x2b2c67886510d3a) (w 0x219c48d862f11ce 0x209441e880d110e 0x2636449863510a6 0x2cf2574c16719d9))))) (q (q (q (q (w 0x273c19787d5040e 0x6e408d81bf0386 0x221c43382fb037a 0xdc266ec17f101a) (w 0xab430b85170b1e 0x83c31e872b0c8a 0x337416b82d10236 0x99c3da826b05de)) (q (w 0x203444388671262 0x194411782330bd2 0x18bc35b869d1236 0x255c51d88e70eda) (w 0x18d40bf81f70a66 0x20f4282888911d2 0x246c38682351116 0x334a66ec63502fe))) (q (q (w 0x18f4197864504d6 0x45408d81bf05de 0x24c40de81b90f6a 0x334e406888710ce) (w 0x222431682130a2d 0xb5c1688505022a 0x334c12f809104c2 0xc1418482f905ea)) (q (w 0x1a7435b8a3b19ba 0x246c31789570ca2 0x20f4406888710ce 0x8bc11988930c6a) (w 0x5fc4c682351116 0x19124c6c82510a6 0xc340fa81ef15d2 0x2b3c17e8ba5198a)))) (q (q (q (w 0x18bc32986b70d3a 0xab45d38618998b 0x83c08d8ae90c8a 0x1a7454882d704ce) (w 0x8bc473876d0d6e 0x221c406828f198a 0x18bc3298a1d10ce 0x33242d34ba78fe6)) (q (w 0x2e9c0fa85c10c8e 0x1c3450e816711d2 0x18bc32986b71236 0x8bc1198957137e) (w 0xa3c66282351116 0x221c40687f30c6a 0x16242ae45c190ce 0xcbc1418277121e))) (q (q (w 0x2a4467981d505b2 0x21413088730f26 0x1f546698081012e 0xc14187830905f2) (w 0x8cc117888b0b82 0x1adc662822d046a 0x18bc328870d0d3a 0x2634447828f1236)) (q (w 0x219c0bf86350eee 0x209441e880d110e 0x16263f988531126 0x273a2e0c1151a05) (w 0x8bc11981f503de 0x224e13c8b2e8eef 0x146a474c2351451 0x7cc4e7498d802e))))))) (q (q (q (q (q (q (w 0x180c290851683e7 0x255c51d81f70b9a 0x30e44464a29907a 0x169c2e585aa974f) (w 0x1d6e32585cb8eb6 0x101432382331a19 0x169c2d585bb019e 0x334e3698acb0e9e)) (q (w 0x22142ab84d7144d 0x1fca513c17300a2 0x56c3f94cdd836a 0x33b618d8cdf8faa) (w 0x33b419781d319bd 0xb5416c82df0f6a 0x98c134826b19ba 0x33b60fb87b58602))) (q (q (w 0x9ac2908523174d 0x4c00d82670a32 0x99c1358c388037 0x14842918017111a) (w 0x8bc0f985170a36 0x219c4458ced0466 0x7ce0fb880d110e 0x27423dac2350f69)) (q (w 0x8cc11782db0036 0xbf468a82d105ae 0x7dc406888710ce 0x28ec3da888b03e6) (w 0x14cc4a8869d0d6e 0x7dc565862f12ae 0x7ce282888a8037 0x2b2c4a8869d0f6a)))) (q (q (q (w 0x6c444862f0d6e 0x17043f947b58c72 0x2e9e16d864513a3 0x158c3158ccd1119) (w 0x289c4e78c670abe 0xc044458cdf0636 0x221c43387770a0a 0x7bc0fa8889101a)) (q (w 0x158c47481f28ac7 0x254400d88890f6a 0x6e31c8acb143e 0x219c5488ba705ad) (w 0xa3c68a880d110e 0x78c2de85a68ac7 0x191c0b387f28f6b 0x8bc2b181f50f6a))) (q (q (w 0x287417e8d150466 0x1adc00d888f051e 0x2b2c31789510e9e 0x214c406888710ce) (w 0x5fc2c48825107a 0x30e200dc8910c72 0x1484291888d04fe 0x7ac2ba87ca8ac7)) (q (w 0x148c2b1888d16ca 0x223413c8c388ac7 0x158e29085230ac6 0x1fca5d3c1bd0fe5) (w 0x15f42834c3995fe 0xbb45b281eb1886 0x14242898a2905ce 0x2d6c446863b0a26))))) (q (q (q (q (w 0x333629e8b6a9453 0x33b618c8cdf96ca 0x33b4633855f1885 0x222c5768cf18b9a) (w 0x2d6c446863b0a0a 0x16240bf8a291112 0x2bb600d8853104a 0x16ac156842d1419)) (q (w 0x9bc4a484990b4e 0x14cc16b8cdd04ce 0x1de440688871522 0x18bc35b869d0e9e) (w 0x2b2c4a882fd045e 0x2daa299c28f0c76 0x1d042be85710a42 0x34c67686470c4e))) (q (q (w 0x219c2d385ab0b6e 0x223431d860b101a 0x7d412e888b16b6 0x1d1c17e82330a66) (w 0x23a43bc89510e9e 0x223c1478acb11ce 0x214c514888915da 0x18ec412817f107a)) (q (w 0x162400d8b5b111a 0x24404586468037 0x1d060f187f30a67 0x98a4a4ca3b19cd) (w 0x2522506c245045e 0xb743a045638ac6 0x1d06406888710ce 0x224428985630a0d)))) (q (q (q (w 0x2b3c66e82688ac7 0x18e42b189569293 0x32722b1c17f1122 0x15f428b8521165a) (w 0x18ec4ab8a3b0a0e 0x158c5ad8c43111a 0x6c182817f0b12 0x209441e81f70a26)) (q (w 0x18bc34e89488ac7 0x252411989d09293 0xb5c68a82db0c8a 0x1adc5068a9113a3) (w 0x224431c862f0d3a 0xa3c406888710ce 0x1cf434483509453 0x14642b883e707de))) (q (q (w 0x42c1714aed8c76 0x1494342862d0d7a 0x7dc133801315da 0x33043f9410b8556) (w 0x8d4085826b04be 0x283454882d71292 0x1a7435b8a3b0e8e 0x18bc4ab88e70ca2)) (q (w 0x2d6c446863b1236 0x223c1478a290bd2 0x221c43381f70ac6 0x209441e8853101a) (w 0x6c0bf85890c16 0x273c2db8d048217 0x15642af804d0c4e 0x4c282888b18ce)))))) (q (q (q (q (q (w 0x9a4131874105aa 0x219c144828d05ea 0x287c182880d110e 0x255c46e86b71596) (w 0x18e4317869d141a 0x2224514888f1122 0x20940bf801b0216 0x97e2c48853107a)) (q (w 0x283412f89d105a1 0x20f4406888710ce 0x1adc34e801b104a 0x5fc44886390c5e) (w 0x924633425f90a6 0x249c2db8b708a4b 0xee402686270ae6 0x1d0c63385590abe))) (q (q (w 0x222c29289cf0c96 0xa2417a82c90a0a 0x182c406888710ce 0x7bc0fa8889060a) (w 0x158e2e9862885eb 0x1d0c2f9858f0ae5 0x14431386490b6e 0x319c2ac855f0772)) (q (w 0x289c3ea43b98c16 0x14941dc457382c6 0xb4c66e80cd124e 0xee6182880d10ce) (w 0x18f4366815f0621 0xb6c29286450d0a 0x141444585730772 0x20344438867159e)))) (q (q (q (w 0x287c44483050c16 0x18bc35b869d1596 0x7ca1dcc95711ba 0x222417a83b9046a) (w 0x18bc34e8acb143e 0x7bc0fa895711ba 0xbd666987b483e7 0x219c66e8265048a)) (q (w 0x2b2c3a7880d110e 0xa3c567862f0d3a 0x135c59f43b98c72 0x5bc04b888510e6) (w 0xc2c13287d50fe6 0x1012292c157048a 0x16ac0b2815f0b76 0x1b4c36683110b4e))) (q (q (w 0x320c29287b50d0a 0x182c40688870772 0x18bc34e8acb0e9e 0x142c31c828f159e) (w 0x1d3c17a43b9911e 0xbe41308ba71596 0x223c14783b9045e 0x97c0fa81ef03e6)) (q (w 0x224431c891b0ca2 0x214c406888710ce 0x5fc2c48825107a 0x222a0f9c10b0036) (w 0x223c12fc50519e2 0x214a17ac83d051e 0x7cc2c4882504be 0x26212fc10b1112))))) (q (q (q (q (w 0xfcc39e80130b82 0x84c133857107ce 0x172c32d864b041e 0xaac4a482350466) (w 0x219c50682d105ae 0x2b2c3a7880d110e 0x1d1c31786b70d3a 0xcba1dcc63b11ce)) (q (w 0x1fcc65482ef03ae 0x99413582710f26 0x219c61c440599ba 0xdd42984525901a) (w 0x14c612282490b26 0x19c415585250b95 0x182c41e8acf080a 0x2d6c44685e9060a))) (q (q (w 0xbd4317869d0e9e 0x10164448acb143e 0x1d6c157c2af0b4d 0x7d40f78405045e) (w 0xbd412f888f0772 0x221c5658a1f0e9e 0x182c41e8853101a 0x17a4444801b02fe)) (q (w 0x223431d88250216 0x6e2c481f316b6 0x344a085cca90fe5 0x2f8c28b41f3887e) (w 0xbd648e826484bf 0x257425e816f162d 0xe4420f43b982de 0x92c12a855c880b)))) (q (q (q (w 0x16742c18bc28a4b 0x8d417e45718b36 0x343c1c08b748ae7 0x24d22c4c68d193a) (w 0xdec28f45cb8446 0x19c62ec8c448cb7 0x1a165658a1f0ab1 0x2ea366c097104d)) (q (w 0x1d40d646d38282 0x1d062dc87e48e7b 0x7740688771052d 0x47c55c86d08e87) (w 0x1e4e48986d08ee3 0x21ec406c3e7116d 0x20f61408c8e904b 0x219e12b82510431))) (q (q (w 0x102439c3f30fbd 0xfa43cf4889870a 0xe04248488d90fe 0x22463028603087e) (w 0x220a48ec4bd1651 0x1faa4a4c8c307ce 0x44c3d3495d949a 0x6ea4e8c44b1952)) (q (w 0xba43024a0d812e 0x15ec67a42e98bb2 0x29ec25f8a76944f 0x1c3422784a09453) (w 0x25c60fb8970949b 0x2a0448d8a4d1625 0x1c0424e8452949b 0x127648d8a811626))))))))) (q (q (q (q (q (q (q (q (w 0x29de0fb834b11f5 0x1e5253dc5430b2d 0x200a55cc7a3097a 0xda42334aed98d2) (w 0x132426286de86d3 0x2c5e4898b6288cf 0x1de2526c16f1499 0x5943e94b29850e)) (q (w 0x14342f84b3f90ea 0xbe41324b638a22 0x2e9e29a860696e3 0x2216442811f107d) (w 0x185430c83bd1675 0x26141db84a29677 0x6a25f1c4bb1596 0x27405d4c3980ea))) (q (q (w 0xe405c4c6980d6 0x323e0a180c29907 0x602660c2b903d5 0x20da669c005000e) (w 0x1dc0d24cdd82de 0x33c622284dc99db 0x33ce26880ff0349 0x69a67ac0fd0295)) (q (w 0x22ea681c0fd063a 0xf9467049e593ca 0x34361408c1a9a0b 0x1de2358c6b105ad) (w 0x9642cd4d13851e 0x346e01c814a9a33 0x181268ec3e710b9 0x7dc51b4d1f8ba2)))) (q (q (q (w 0x3486102822a946f 0x348e43d856110f9 0x2142692c3e70fbd 0xff42d54d279a3a) (w 0x12f444c4d29851e 0x9445394d2b917a 0x29ce1f3887e84a3 0x34b60b881730c8d)) (q (w 0xb8a697c58f04e9 0x1744301497f92fe 0xa1c6718af09a63 0x34d61fc86d49a67) (w 0x23ce22988f308a9 0x1ba2181c2350605 0x1ce420f46e9897e 0x6bc2504739846a))) (q (q (w 0x54a69bc3fd0136 0x92c0f54d3986fe 0x34f60e187ce9a77 0x1c3a563c319158d) (w 0x1ba637481c3162e 0x22f445b8b5b1175 0x25c0e18ca2962f 0x215443a87f50fae)) (q (w 0x70c0e387849a7f 0x7a418a8c448f0b 0x2e4e5c987fc9a83 0x1f8c400815b1375) (w 0x1e3a464c8611192 0x18d44614d43838e 0x249c43d4d458c76 0x27a44014d4790a2))))) (q (q (q (q (w 0x352605380be93d3 0x352e42e8235116d 0x353643188271005 0x1e163c28b8f0f0d) (w 0x2e3e42880970fd9 0x2172361c2350d85 0x70c3a54a039406 0x30b60e18c2c9a9f)) (q (w 0x70c5144d519822 0x11d4088849c9453 0x12763c087fc8223 0x1e060e281c30f49) (w 0x1e043d381c90f8d 0x354e2ba8b5e8f4b 0x22026aacbf51625 0x235c1f387b308fe))) (q (q (w 0x2174366889a91af 0x227c0b788609aaf 0x1f4c26588829ab3 0x235e46b85029ab7) (w 0x35760e381cd0f4d 0x35743c381c50f05 0x357e10482009abb 0x35860ea8277065d)) (q (w 0x237456a858d0be1 0x2fcc43c4d6392ae 0x35565e98d5497e7 0x2b1a0d5c4310355) (w 0x35344504ac783d2 0x358618b8d609acb 0x35423c847d105d 0x1c5418184a10a06)))) (q (q (q (w 0x19cc1db8951130a 0x71446c86d90cea 0x228206ac16f097a 0x166a36cc86302de) (w 0xa0c22689050786 0x35a604e83de9acf 0x10c54c838308d1 0x1e540b7878e9533)) (q (w 0x35ae0dd81b7010a 0x22ea6b6c341092d 0x23fc45f48c99192 0x8d445e4d6f9186) (w 0x35bc4604d7190c6 0x35ce1b084689adf 0x25c5c7816f10e9 0x31126bac1bb036e))) (q (q (w 0xc64605491f923e 0x11ac1bd84969817 0x17846054c4588ca 0x21522f0c3190afa) (w 0x29e42f14c37986e 0x7540d34a0b9416 0x166c1e18ad094f3 0xfac1f781aa9aef)) (q (w 0x239c54088ef0ebe 0x2cf419741ab8a46 0x21526bdc1d31af3 0x21ea0aec7cf02ba) (w 0x23643eb4d7d87ce 0x8d42ac4d7f8e96 0x360e13b80be9b03 0x214a63ecc7d1115)))))) (q (q (q (q (q (w 0xeca6c2c7af08ea 0x96454243b38782 0x331e12c8cc6950b 0x341a664c1d91991) (w 0x13b46a74d0789ce 0x2b1e5ad8ac689db 0x266a2f0c1e90bc1 0x18dc626499b83ce)) (q (w 0x2ce62878b38989b 0x1dda27bc4f71515 0x139c514477783ba 0x11e0e180469453) (w 0x273a0efc1df0a61 0x18d448e453183ba 0x13e627c8bd2923b 0x34da27ac4f514ed))) (q (q (w 0x13bc47949cf89de 0xee627383b891e7 0x3362278c4f118c5 0x13bc64544f389e6) (w 0x139e273891c89df 0x2c3a1dcc6350771 0x31c43fc491d82ca 0x352c138879a94ef)) (q (w 0x7043a54a8b846a 0x2c3e189832e8383 0x1d26626874911c1 0x214a5e9c3dd13c5) (w 0x74521485388e6 0x9c43cc401d8a2e 0x2c645284c63915e 0x1b06360870505fe)))) (q (q (q (w 0x26ba58cc417095d 0x2d4c1a149af861e 0x2d562368b5498e3 0xa5434880010401) (w 0x319a000c1dd0cba 0xa9c10480010a1e 0xc0c1808269048a 0x287c4ad8235124e)) (q (w 0x5bc33a867912a2 0x80649487fa8003 0x1fd214ac85310c1 0xcba181ccab1942) (w 0x66405e495b84fa 0x11142da41998182 0x23bc59b8c4c9917 0x1d1c29188cd119e))) (q (q (w 0x23364ab8a3b11ce 0x303a399c09d0e65 0x7440a548cf82f2 0xe40f54b3781ee) (w 0x34de20685b499b3 0x12c26a7c1d10345 0x277c0a54d8789ae 0x2d5425049df829e)) (q (w 0x41c48d870d1502 0x11b439f4b559626 0x36260ee85aa8e7f 0x23526c5c1d1017d) (w 0xf0c523406780ce 0x235656883d9067a 0x36363fd84f10fe1 0x1da26c7c3a5181d))))) (q (q (q (q (w 0x17142e18aad076e 0x2b2c47688fd130a 0x34d62008d349b23 0x364e4f783650a11) (w 0x1c49284251491 0x34de2e98d36924b 0x241e1ab890707b1 0x36561a083c3168d)) (q (w 0x2142396c72d0015 0x26be3f887d3135e 0x42a4e4c9c90e75 0xeb4396410b93a2) (w 0x80a396cc05120a 0x147c1c3821d0046 0xf0422640238a6e 0x3014093421d920a))) (q (q (w 0xd042088a88870f 0x36664fb88ca9b2f 0x40a6cdc5610aad 0x331c2ae410381be) (w 0x220c27888a0998f 0x2a9c2784d9d917a 0xac01384689b3f 0x18c431988c08057)) (q (w 0x1fc438b87fa9b43 0x5bc2504da38fea 0xf9c4614da582fe 0x13c417c866e9b4f) (w 0x2864386876d0aae 0x18cc65d891b11ce 0x2a026d4c17f0ac2 0x9f40614dab82fe)))) (q (q (q (w 0x10143fe4dad8072 0x2ca45f344059136 0x36be0b28b2982fe 0x13726d8c9bb0f8d) (w 0x2c126d9c33d067e 0x5fc3424b058ba2 0x8b41358cb29b6b 0x36de28e84609967)) (q (w 0x9a26dccaa71b49 0x36ee0bf81f70d36 0x2aea6cfc16f1b3d 0x2aee2ce859b0a86) (w 0x36f626e84391601 0x1fec3f482350d09 0x1fc43fd839102fe 0x321c5968d1e8d0b))) (q (q (w 0x5fc5aa4d1f84f2 0x625aac4b702de 0xa1c0bf8acf046a 0x137421c84450b6a) (w 0x21ec3c882830eca 0x111449985b49b7f 0x1d9419784dd081e 0xfd43cd87bd0506)) (q (w 0x26141828da509e2 0x5bc25b8acb1652 0x7140e38dbf02fe 0x2d560b78b55037e) (w 0x1a126dfc3c7148d 0x36f2342c63516aa 0x14146d98dbd9b7e 0x2aea6e1c6851b83))))))) (q (q (q (q (q (q (w 0x1374222860505ce 0x1a146e18d1f0eca 0xf0429287649a3f 0x1c07183689b87) (w 0x137421c8db686d3 0x2a3c3ca82830eca 0x36de283887507d2 0x36da6e2c2830ec9)) (q (w 0x2df26dbcd1f1b82 0xd4c3ca8dc18abe 0x2a041f183e507d2 0x2b2c4bc889510d2) (w 0x18121a9c17f0c6a 0x1e541778dc519e2 0xd4c0e281c70f6e 0x1fd443a8db70bd2))) (q (q (w 0xd4e2d084b71a3e 0x31cc25b8aa71b39 0xda4499486982fe 0x21a42828dbc86d3) (w 0x2284401816f1b66 0x371451a486986a6 0x1812678c4dd146b 0x10e422285b506d2)) (q (w 0x21a458d850519e2 0x36a21a9cdb306a6 0x1ff43fd83698722 0x33c61878dae90d3) (w 0x6268fcda51b45 0x287c691887b18ce 0x36760bf8da11596 0x20341b4c3690809)))) (q (q (q (w 0x368456589851b3a 0x30cc1a984b702fe 0x3694608440586a6 0x36cc25b8b0107ea) (w 0x10142828acb130a 0x10160bf83531b42 0x1fc43d981c511ad 0xd4c61948d782fe)) (q (w 0x38c4994405880a 0x36864a883b89b3b 0x3526d1c51d0c01 0x1ecc41d80d5821e) (w 0x5fc43b87f110f6 0x1ce61c887389b53 0xbbc6d48869101a 0x1e426d7c5a10c0a))) (q (q (w 0x36a41f982ef1ac2 0x367a6d4c87d03d6 0x36a4434880d02fe 0x112c00c8daf0ba2) (w 0x138441985a1096e 0x30ec3fe480d82fe 0xd4c282880c90d3 0x36e460e480d880a)) (q (w 0x5fc6dc87f0983b 0x295c2d68b009877 0x10141a9880d1b66 0x10161a98c330c6a) (w 0x101444183531b4d 0x16d42e08d3286a7 0xfd41f789810dbe 0x36942db85c3072a))))) (q (q (q (q (w 0x26141868d63083e 0x2d545658b2910fa 0x21ec3f8883b02de 0x21dc432880b1102) (w 0x18d421f84dd076a 0x5fc25b835308da 0x26141b488b6880b 0x5fc31a8acb07ce)) (q (w 0xda625b84050d0a 0x226c0e38b7d0f29 0x21d43fa83e71502 0xf1c23684b706d2) (w 0xd4c31a843f09ba 0x43c41d436982fe 0x140c38e8913036e 0x1ecc3f881c502de))) (q (q (w 0x5fc31a846d096e 0x244c4138c5a880b 0x642818bcd0e3a 0x5fc25b8dc51aba) (w 0x229c06a88468d0b 0x18d43df88b70ffa 0x168400c83e702fe 0x112c202868502fe)) (q (w 0x18d421f84dd08da 0x71454040d58912 0x3543db87f5080b 0x12dc31a83690912) (w 0x3560bf835308da 0x9ac14188cd10f9 0x364416c82dd065e 0x71c182830d0f22)))) (q (q (q (w 0x202c4328a811652 0x21e441d817f02de 0x6f21b4c8810fe2 0xe4c1e98d911a2e) (w 0xee420f8309061a 0x21bc457884702de 0x1ff446088a7102a 0x26144a8836907ce)) (q (w 0x5fc48d86511596 0x31cc0e98a471866 0x2a021b4c46d092e 0x11b425b8dc51aba) (w 0x10143f843b982fe 0x1ff2202c17f0f66 0x2a041f387bf038a 0xee61dc868582fe))) (q (q (w 0x11b42448635080a 0xf1c2828369096e 0x10fc2708db309ba 0x35606a84b706a6) (w 0x14141f38a471185 0xe4438f880286d3 0x5fc44188a1117a 0x220c25b8c7306d2)) (q (w 0x13741e380d51b66 0x25321b4c353087e 0x12dc401841f038a 0x220c45088bd0722) (w 0x28d46a2440582fe 0x12243e2846d080a 0x11b425b83b8880b 0x32b440143b99106)))))) (q (q (q (q (q (w 0x20d40e68089045a 0x7cc3d1855d04d6 0x30bc1dc8d451b8a 0x101444187c5078e) (w 0x36cc26e83690912 0xd4c21f80d51142 0x1c5c52887dc8113 0x5fc565898502fe)) (q (w 0x7361ae802281ab 0x239a1a9c35f1241 0x7345ba436982fe 0x5fc61a8a80839b) (w 0x13c40b28d248773 0x10160bf8acb130a 0x138643a8d070fa5 0x73604481cd0a0d))) (q (q (w 0xfd438fcc710a0d 0x5fc56589851a3e 0x22426c84db096e 0x20bc067874a901b) (w 0x5fc43b87d30fe2 0xf4c65187fa902b 0xdcc214881509e2 0x347c251850317c6)) (q (w 0x246c4c286510e32 0x20560bf8cab1596 0x20d60bf8961036d 0x21be07b81230299) (w 0x137a460c33d17a9 0x23365808dbf0872 0x1c345288d2509c1 0x19f2473c17f1236)))) (q (q (q (w 0x5fc44f8d3f0c72 0x19f42d088148cfb 0x220439c8b16902b 0xcba39cc6391326) (w 0x103c499829b062a 0xa0c3b284df1a6e 0x20540df87850f4a 0x12dc225867d0e72)) (q (w 0x5fc00c858b0c16 0x1ce444f49218112 0x48c14d47398c72 0x250a4a6c4650b6a) (w 0x4144ff8b650072 0x1e944a6841b0872 0x112c40a81bf0f0a 0x35044d58019096e))) (q (q (w 0x4160bf80891242 0x26ac40641cd839a 0x2262406c1cd020a 0x26ac00c880d18b2) (w 0xc6c313855f039a 0x4160bf8089020a 0x13820e6c6391101 0x3552270c17f154e)) (q (w 0x5fc3e987f10386 0x1fec27687dc901b 0x5fc48d84050ca2 0x6433e89ab101a) (w 0x10160bf8465020e 0x138461889ab01a9 0x12dc4d5840507ea 0x18e44f240d59242))))) (q (q (q (q (w 0x138631c889e880b 0x136c2e985ad0e3d 0x356082808901aa 0x2332082c32d0d0d) (w 0x239a33ec5051182 0x2c041fa8c331356 0x12dc33e88c10a0a 0x2b5c1a1467d81aa)) (q (w 0x1fe2406c57515d6 0x205640087fd1582 0x220443e8ac110f1 0x20540b781bd012e) (w 0x246c4ab86511476 0x41c1a28c3302fe 0x26ac00c846508c2 0x136418d8505101a))) (q (q (w 0x354044867d09b6 0x307461d481582fe 0x2772466c17f1356 0x30ca473c29b1266) (w 0x203440a83f5119a 0x19f426d84d90636 0x35604480d5096e 0x118233eccab05fd)) (q (w 0x14ec28e83430872 0x302c6218507078e 0x29c417381eb16ca 0x3542e6868d0c02) (w 0x14146df40d58112 0x30b46c648159182 0x2b2c54089851956 0x12dc49089ab02fe)))) (q (q (q (w 0x3572466c0d508da 0x11b425b8a811716 0x5fc21f84970702 0x35430584b70e72) (w 0x5fc04480190b16 0x233404484db11be 0x1a1446b449781aa 0x5fc4d5891b0e32)) (q (w 0x136c46f84970d0b 0x35423684b7119a 0x354454044978112 0x137c40a817f1356) (w 0x35421f846d096e 0x237c3424739892e 0x125c39c84db0eea 0x3542368089096e))) (q (q (w 0x2a040e187f4892f 0x227c31c846d096e 0x5fc06a84970fae 0xee40e287f48d0b) (w 0x237c3db889f0c72 0x35425b868509b6 0x1b021dcc4970112 0x2d6c618449782ca)) (q (w 0x1b043e9468590ea 0x125a360c17f167e 0x125e3608d2502fe 0x3cc4c2882f1b49) (w 0xf940c680f10cea 0x229c3ef87bf1aae 0x140c31d8c1110fa 0x19b438a87a51956)))))))) (q (q (q (q (q (q (q (w 0x640bf85a1092e 0x1734236844b16b6 0x1a140bf83050912 0x12dc26f89ff076a) (w 0xee404485cd087e 0xee42428b7501aa 0x1e32044c08901aa 0x322a06ac79903ee)) (q (w 0x1a6a078c3430872 0x15942a940f382fe 0x1d9426e8427105e 0xf9460f80d30506) (w 0x2b2c4c28a1f09e2 0x168425b844b150e 0x214442d839110ae 0x5fc04488630c62))) (q (q (w 0x220a0c6c08910c2 0x2c6c0c643b98c6a 0x15520c6c08910aa 0x125e441887b1a46) (w 0x6360c680891a4d 0x159621c843f1601 0x19b645781f7108d 0x1d942ae8cb30031)) (q (w 0x34740bf83c1078e 0x218c42c88370c6a 0x159426e808910a2 0x6360c68db30a0a) (w 0x21443f68b8f0dd1 0x1f3c42d88550032 0x1fb226ec08902fe 0x2a04342c7af038a)))) (q (q (q (w 0xfd438f846d11be 0x218431c885b0e2e 0x137426d84d902fe 0x2244288855096e) (w 0x2d6c68e44dd831a 0x224428818d0d37 0x205468e44dd89ba 0x137a360c08910a2)) (q (w 0x230428286c10aca 0x4ec0d1456589ba 0x21444068d1c8d83 0x22426c84db09ba) (w 0x1a6c0c685650636 0x2260c6808910a2 0x1cea0c6c17f12ad 0x5fc39144dd9226))) (q (q (w 0x1a6e63087fa8acb 0x110a374ca2f1101 0x6da38bc2ff13da 0x5fc0dd41b782fe) (w 0x11460bf84508377 0x6e2281c17f0a05 0x5fc0de41b982fe 0x128e0bf84a2837b)) (q (w 0x127a250c17f0941 0x5fc22a449f82fe 0x115e0bf845688ab 0x1292229c17f08a5) (w 0x5fc1eb44a582fe 0x1c7e0bf89a887af 0x23fa391c17f1349 0x5fc3a5473982fe))))) (q (q (q (q (w 0x20360bf8af08e97 0x18ba40ac17f11d9 0x5fc565462f82fe 0x23060bf891a914f) (w 0x2b3a3bec17f0ef9 0x5fc5cb48cd82fe 0x23b60bf8b1291af 0x623a2c17f0e89)) (q (w 0x5fc60a401982fe 0x246e0bf8a5091ff 0x2cc247dc17f11f5 0x5fc477492182fe) (w 0x250e0bf8ad491df 0x2b4a4a6c17f1945 0x5fc3bc495782fe 0x25860bf8be68ef3))) (q (q (w 0x32ea4d2c17f17f5 0x5fc47449a982fe 0x27960bf8cc491d3 0x29324f6c17f14d1) (w 0x5fc4b84a2f82fe 0x28d60bf8be292e3 0x44240fc17f103d 0x5fc3b1411182fe)) (q (w 0x29360bf8d128ec7 0x1ab20d5c17f0355 0x5fc6b746ad82fe 0x295e0bf8d7e94a3) (w 0x702534c17f1ad5 0x5fc60141c182fe 0x23f60bf88fc9503 0x35d2553c17f1aa9)))) (q (q (q (w 0x5fc5664acb82fe 0x24fe0bf893e959b 0x2b224b3c17f12cd 0x5fc5064ac982fe) (w 0x22fc5ad88c682ff 0x2ffa506c63b0c6a 0x26c45ec4acf85ce 0x2d6c0f3854305da)) (q (w 0x2b4e38084549363 0xe9c1e680590ab9 0x32a408587ea95ab 0x2041ef8bcc8217) (w 0x2bae0fb86b095af 0x115a2b8c2790ae1 0x2cbc2834af192ca 0x127e1c4849e9627))) (q (q (w 0x1b7a58dc0850375 0x6e223cc47908fa 0xbd40dd447d82b6 0x34c36a42f5810a) (w 0x82c1314b298856 0x10cc06486d49663 0x2a0c12a8a9a8193 0x10ce2bc821884ab)) (q (w 0xc4c0ca8a2303d5 0x8444f64a23862e 0x238411a851905c6 0x10a42168ab306a2) (w 0x1bcc2038339066e 0x190400186bf0dc6 0xb5414682890a66 0x28f445881f705ae)))))) (q (q (q (q (q (w 0x128c04b809110fe 0x1adc3af88f9037a 0x1df422586510e1a 0x1594460862f06d2) (w 0x205c438884912da 0x18ec0ab87ff020e 0x2e46b085da8423 0xcde09c813b01fa)) (q (w 0x84418984b70359 0xa0c13e88bf03d6 0x8463e0833704ee 0x2e401c813f1af5) (w 0x217c44e88310422 0x1ac02e817900ca 0x1e7c3e08005008a 0xce617281ea8423))) (q (q (w 0x22c21a8c3df14e5 0x2e0c2af851f0e92 0xb1c2db84410bbe 0x231423689b30542) (w 0x7ac17280fb02aa 0x9ac141827d117e 0x65c03b80751446 0xcba0cbc7e10322)) (q (w 0x1d40cb840796ae 0x840178a230176 0x8440058027005a 0x1f843cf87c101c2) (w 0xc4c62381ea805f 0x65e03a8b57065e 0x10fc1a1837b06a1 0x3f418989dd14f2)))) (q (q (q (w 0x9f405b88bf03d6 0x1dc5ab81970506 0x320a0cbc7e100ea 0xc5c18981eb04fa) (w 0x1f840cb83370346 0x84632888c0832f 0x22740b78337837a 0x68400580e50962)) (q (w 0xe431a80c300aa 0xc4c18d81eb118e 0x204083832f10be 0x1b721a8cb57004e) (w 0x2cc13e81eb01fa 0x1b046b0435186a2 0x65c1a88075062e 0x1f043cf87e1005e))) (q (q (w 0x1ffc0e281c70386 0x323c0d1402f837e 0x1d418b8d61032f 0x36b40f5435184ee) (w 0x1b061a880fd0bb7 0x52c0d180391741 0x1b061a88b570d82 0x3f40cd895b03d5)) (q (w 0x2c3c0f546dd96ae 0x1b740a58039016e 0xd461a88b570d82 0x71c0e1879f0fc2) (w 0x1b0601781bf0ffe 0x64419780b70295 0xf7453946dd832a 0x1152371c0b5185e))))) (q (q (q (q (w 0x258c3a4c3d9068a 0x13a405386770712 0x2fc040805d037a 0x223c08f847302ae) (w 0x5245db8465113a 0x7c406180330076 0x231464781ad096e 0x1d418b8d6105de)) (q (w 0x13a642f884904ee 0xc4c0c98d1b03d5 0xec371483196ae 0x3f40a5814f035a) (w 0xa0c13e88bf03d6 0x2d5c36e8831065e 0x70c3cf87e109d2 0x1b0401781bf038e))) (q (q (w 0x7143ff402f8ffe 0x30a017c02f0f82 0x10a274c1a5028a 0x8d446640438706) (w 0x1b7623f85028d83 0x2342371c37b14d9 0x2834462479f84e2 0xff42b248318c72)) (q (w 0xa3c0ad877091a3 0x25b61fe84a492b7 0x200215dc2bb0c51 0x16c54249b39686) (w 0x7aa02dc3dd017a 0x2a0c385425184a2 0x9420b0c1610686 0x2a128c62b1436)))) (q (q (q (w 0x25942294a0d9642 0x92412183009447 0x92614782d68487 0xf5a180c5a10a15) (w 0x16045ef4a3d8712 0x54c01683be94e7 0xe449c822b02aa 0xb62a1828105e2)) (q (w 0x20da1dfc0850371 0x2a1666a885912e2 0x2bea3aec75d0685 0xecc0764ab38782) (w 0x26fc0c640ed894e 0xd2428a44a78b4e 0x13062608cf0961f 0x229a59fc70108ad))) (q (q (w 0x25c0de4a4b9496 0x296652c877c9687 0x5325aac4bd0a05 0x30c0608191004e) (w 0x67406141918066 0x2e861738d30972f 0x1584319836915b5 0xa601482048c67)) (q (w 0x1422102cbc90d19 0xe745b34adb8b42 0x128a5b3c3dd07be 0x7a43384bd5897e) (w 0x29661c88a588ce3 0x10e425480e90841 0xe461c884a48953 0x19ec64a85ef141d))))))) (q (q (q (q (w 0x258c38786b7023e 0x12961fe8709137e 0x280a384c1bb0fd5 0x1c3e13382691516) (w 0x33c214804d0da9 0x1c3451a891b083e 0x230432881b90026 0x36ac1b9815b11da)) (q (w 0xe5e1db83968dab 0xede23784710dbd 0x2f52545ca09181d 0x2b4c4604bd582ca) (w 0x250a5efc34b15a7 0xfc44c04be38b72 0xdec6174be787da 0x12c25fdc3dd07be))) (q (q (w 0x20b25ffc4af18a6 0x300e42487ff005e 0x305644d816f10b9 0x233260ec8eb0c5d) (w 0x257c64a48cd851e 0xd84284495f88aa 0x10a45b94c1f87be 0x22c0b384570c92)) (q (w 0x1bd44b7811f0122 0x643ff8c030da2 0x18bc4b189131092 0xbc40b8871031a) (w 0x223c1ef834510be 0x10a42044817983e 0x632438c45508ae 0x148445881f70c9a)))) (q (q (q (w 0x31fc1778bd1174e 0x193600c884908da 0x20c432684731189 0x5862bb81608c9b) (w 0x6e2458c211104d 0x154428548c58422 0xd0c5ab8d3892df 0x135c5f081d308d2)) (q (w 0x1b1c3f088df0816 0x22740ab815b14d6 0x1f0444786cd0372 0x41c087811f1226) (w 0xbc41884f90c5e 0x643ff80971092 0x223245cc96f1172 0x56c3f081d306a2))) (q (q (w 0x244c3e081b902ae 0x13e43178107021e 0xf3c424802f0c6a 0x231c00c87ff012e) (w 0xd44620488d9172 0x56c3e087e103a6 0x6e4498810702ae 0x21243ff802f0e3e)) (q (w 0xd46418862f1226 0x22fc1a88081102d 0x20c442f888d10fe 0xd1432686f486a3) (w 0x20460f83df111e 0x223443f88490ffe 0xd461a8883110be 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,14794586003383372562438),(12,46),(13,1753174),(14,59485062437019639497666484753062756423),(17,1085494518286459078),(20,15436406927),(21,118761685377159),(22,616566985314505794458559389841),(23,16241279009),(30,954875282531164297),(33,977373488317800582),(35,309515235402071392051897032733),(45,71636492556932600411832456),(51,13892935819),(60,7563957798873827778696),(67,10551893412126692425745),(68,1094496220117393614),(77,12618090910408166268950),(81,13825605775),(82,14362542231),(99,132504641470633),(100,16617236399593237087901235419493253126),(106,1035907082286850064),(107,129660319644891343849947155),(109,8117414157133615882380),(110,1450038),(118,579422739617679909790434885779),(120,1094496219177746610),(121,2482304),(125,75263159357832243644145800),(128,614088687900872197106937569428),(129,954879131560116373),(130,139104396075169),(132,134706416558269),(133,14362542103),(136,4722776358266639474713),(148,9335146994218279608473),(149,1540278906819895321),(172,129206509478086),(174,981870484566302747),(176,75264524660117768534352077),(190,14631010459),(191,10551893420373096783894),(198,3440768),(199,132504641470601),(200,534843295611012576391082418311),(203,3813551096499689358700880822673548),(204,6973661979718022447240),(207,121508719665298),(213,21270163250965454835942612282177503264),(219,1288047087694594070),(220,1288047087694594062),(221,1288047087694561294),(222,1288046537603203086),(224,10551803339584254976022),(230,136353267327054),(239,911232676960712175905661231149),(241,14905419600110310195234),(248,133055739748507),(249,132505983983792),(252,111611974123661),(253,1135039612953886923),(254,10846928735012546469894),(255,10847144907794660253702),(256,1360215733547810830),(258,9335174031208602861721),(262,12618090910408166268998),(264,2351232),(267,103365435777184),(268,1121528814205984944),(270,8634116679520659103951),(271,1135039612953657449),(284,10994736881380184383498),(289,1414190210337841178),(292,11437499272096353927190),(294,12684976266),(295,9187564043225576104141),(296,1139543212715376808),(298,136905372786861),(303,13209008299988686266406),(313,114852675792886373519163437),(329,11289668611578937106450),(330,136353803870266),(331,11289920815357093109778),(335,16443400371),(343,1666395088139755570),(344,127243722429311588778786836),(349,1139544860908789941),(368,247605237042488134778759692312),(372,1139547609419391129),(378,14508844018487257410486289),(384,1917043),(385,119857236893723),(411,576477796478664718),(412,101716369670297),(413,14794739153262386675778),(423,129758144356491),(424,16241278991),(425,968386083560824967),(426,14462706768234112671750),(436,3383424),(440,108816532174566936610668582),(451,7969961827572066214034),(453,13892149319),(456,12765628834200420999194),(459,1486237360290619402),(460,12175328513094859710474),(461,12175328519691929477130),(472,8634062630277010899082),(473,128657693171867),(475,15052993573043837698114),(476,138552290582606),(479,10551749296938616569873),(491,1504245711217672206),(514,136355146375211),(515,846773498512933017),(516,12470512453668838203410),(519,118211795427475),(522,129207314800733),(527,12765561280205473407007),(529,1089992620221554834),(537,9187564045425672847533),(545,14020088512500852293692),(550,8634116677871190270156),(552,1540279456911474758),(553,1540279456911474710),(554,1540279456911376406),(555,1540278906820018198),(556,977399330801049742),(561,7933045819780329840787),(563,15052993575241854238749),(572,15052993573043099418649),(574,10551803340134145040398),(585,136354006220952),(586,113809856585862),(587,109417084915129657179357226),(590,131952201146398),(591,1558357077675171922),(592,1558296054712647706),(593,1558296054712582170),(594,859166961513258265664530341919),(595,70376529748018),(596,121510397894811),(598,73450730012249808406995078),(608,8965694149300729634845),(614,2515266406971510306941989988876316),(622,2973983),(624,136354072633434),(625,1094495120471548054),(627,68727262109756),(628,4462667431979057076604786407776396),(629,8671005662968670707912),(630,1288061931101593622),(631,4243161012903638089750),(632,12765628834750780792858),(633,86441553675605619815735313),(634,4722830401465322233903),(635,26296202859679909463449614),(636,4722722293080878473238),(641,1585337443753328672),(658,129206173704365),(663,8966104026352293486731),(664,2028404386284037923462673126735878),(665,122406174417886809864421391),(689,1139544311153205436),(690,576511335945879578),(695,113812943519879),(696,136905372631213),(697,11585037196439035723823),(707,113812742193227),(708,9335174031207529119901),(728,136353804386393),(736,117570471175457090184601610),(739,297140974714950986839901093940),(740,13724936101522781667380),(741,1139543212647915689),(749,6641602573642545373324),(752,1139547061408850093),(754,1135041812513841332),(765,9335174027362258354361),(772,136904768684193),(790,3367548648892260790728930442054176270729756678),(791,3539072),(793,563013732679901244),(798,14351864145614343323654),(799,120410415939723),(800,14499438098204019736582),(801,14647012050793696149510),(802,14315123789751604543522),(803,14942159955973048975366),(804,15089733908562725388294),(805,15089887040847405711394),(807,1616823056242884630),(808,3514655),(809,3547451),(810,3121523),(813,1044962121707233446),(814,14499591230488700059682),(818,3449113),(819,3514649),(820,3547417),(822,1080990361922691111),(823,14020088508102268911676),(824,9335174029561348718773),(825,3383583),(829,12617969311018801094687),(830,11585257889863274291250),(833,14647165183078376472610),(834,10201022497),(835,139104396075184),(836,3187015),(837,3186983),(838,1139547611231617208),(839,1040450275608019079),(845,1053962164874338334),(846,3547439),(850,8966090515553747280019),(851,3186995),(853,3318091),(854,4722911480553876947000),(856,16624574905800796888285198),(859,3547447),(861,9335146996416430424203),(864,4722848400468722704410),(865,32340979549720044529565710),(866,9335110968169972957372),(867,986406529988247702),(870,86441553765684210439553055),(872,10551929453568162258970),(873,65590129361330985631858828),(874,21269676401327491859645459886298619933),(875,14942313105852063088706),(876,1135026961186545691),(877,133056745922699),(878,12987084355170455519257),(879,15052993570294320398402),(880,68725584363552),(881,1058466323519627465),(883,3187019),(884,9298276038911934242894),(886,3481935),(887,3514703),(888,3187027),(890,4722762847470307696671),(892,2332704912893443004169322554933270),(893,1089990971155439762),(894,972895731106570441),(896,3514711),(898,3383643),(899,5838848023),(900,1288059182389575694),(901,1058472370632253645),(902,3514715),(903,91282754871981364071415822),(904,111838108835827811051290708),(905,1139547609419415733),(907,309521584070553912365539541018),(908,3514721),(909,1544798451580682290),(911,576478346570022926),(912,2974055),(913,14508844000472858901004302),(914,1085497268340646093),(918,1058472920522350799),(921,129206508986507),(922,2973999),(924,563016481593032760),(926,66497856833787026402869393),(927,118211593576471),(928,9297861641219789971484),(929,282270278373146871828672757766),(930,7708172398800220013494626989596701),(932,12618505302596779696150),(933,10551803340134145040406),(934,1139547610761625781),(935,3416435),(936,35063092006408786851323951),(937,9335169527061703000269),(941,61479310120983581664321861974965420066),(942,995412079774597262),(944,316950433453554850310979813432),(945,16926990841650492131713038),(946,132505983885488),(948,2454431560583041301546289728946210),(949,1094495670428213395),(951,1040449725315375251),(952,26296202859679909463449626),(954,1139543212648243404),(955,247607957310063223079140941863),(956,576493741612089370),(957,53199119357155448965939336),(958,3473536),(959,1058464123824783505),(960,85772107784223),(962,10470162465),(965,1139544311153000629),(969,15975272211238770434074),(975,11142342353119804121105),(978,10470228001),(986,8195009592078595277545054084071458),(997,1139544312226742453),(1026,12685041810),(1030,576491542320398358),(1034,576527280542253112),(1039,576493741612023834),(1041,1085495068377907400),(1042,131957100494954),(1043,10551947470165694996494),(1044,1121523315305160857),(1045,12081045649),(1046,10551929453568162258958),(1047,282280555275775397087943393298),(1048,16241401970),(1049,136904701575337),(1050,16926990787607296603275286),(1054,136905372278929),(1065,117655865073722),(1075,1121528813870096557),(1076,1080992561818869790),(1079,65289927079803932852248712),(1080,846853145309220564801958363154),(1081,131951864545297),(1090,981902372550991895),(1092,1049431081818857606),(1094,133048558018619),(1096,9187577548526832779416),(1097,16175161517),(1107,3408000),(1112,4722776342873476685838),(1120,3506304),(1122,576478346570055694),(1124,94909975115782900746747951),(1125,1094495120471548102),(1126,4722884429266077171738),(1127,986399382491603083),(1128,4722884447410435317786),(1129,113812742209670),(1130,74962293200719308108980422),(1131,846853145309220565352855535686),(1132,10551947470165694996502),(1133,94017909022854),(1134,3449209),(1135,119311441690777),(1136,13872496542763753201752),(1137,1035947767907999771),(1138,262473514573395310948597170186),(1139,65288598914230625764524168),(1140,4722848401019082522671),(1141,1950088878576943126),(1142,576478346570055702),(1143,544999334170386520),(1144,132506990280809),(1145,465523393786755840861655188370248951742470),(1146,16107307038),(1147,2535581007851665260734022372622370),(1148,3481959),(1149,70375656964134),(1150,576527279736946744),(1151,846849518089030855946956030024),(1152,1058466873409683663),(1153,129207314800711),(1154,127008023109834),(1155,118211393167499),(1156,954876934080757899),(1157,13892804747),(1158,136123914015001899112730726362450023825418),(1159,129206509478030),(1160,136354006221005),(1161,3547423),(1162,118211392708743),(1163,11142297321521979711530),(1164,15200693644017212915800),(1165,12765561280206010277917),(1166,38688983931451399874019357),(1167,9335151511563211866289),(1168,70376529748050),(1169,2535600816102142132265419658395682),(1170,8929206034605582499975),(1171,11142315338119512449038),(1172,1360145914559447054),(1173,7637848342013284106256),(1174,1135043461982617785),(1175,14020088512500382261301),(1176,1288059732078305294),(1177,12416606354),(1178,139104396075240),(1179,9335043381186522202252),(1180,1121523864993988761),(1181,1139547611231568050),(1182,103914385932346),(1183,38690238436154701194428448),(1184,1121530463808848073),(1185,576529479565672540),(1186,103914385932318),(1187,3449143),(1188,138554572914812),(1189,120407060603014),(1190,86446239585456102966550542),(1191,13208990287238169157702),(1192,3416379),(1193,1292566082363932698),(1194,707150362641645626),(1195,563016481593065532),(1196,1139531116141191322),(1197,284752505349182113926925770781),(1198,113253321924623),(1199,284752808613717738307371589654),(1200,601692661014597148005957599258),(1201,3449175),(1202,2810143),(1203,26599578080260235488083990),(1204,3383639),(1205,2547999),(1206,12765664862997775466522),(1208,4722830383871055749134),(1209,139103053766856),(1210,136353803870262),(1211,2892119),(1212,3416445),(1213,9187451414198067822728),(1214,1121530462063755417),(1215,297135834677144667480610062360),(1216,14315123807345938333762),(1217,18136064257745605194104854),(1218,3416411),(1219,2842967),(1220,127008023109774),(1221,118211393167502),(1222,1612345293997727751),(1223,1139547611231748312),(1224,23879015370781403396653070),(1225,16644055070),(1226,139104395829424),(1227,16644055094),(1228,2535600817311215543840439949131810),(1229,1135044011537260713),(1230,13208413754460270542886),(1231,986401031893262490),(1232,1040450824424702118),(1233,136354877939814),(1234,10551803352778528759833),(1235,126454307012635),(1236,28455182449),(1237,16644964481),(1238,132505715417264),(1239,11585483105583132950578),(1240,136905439977641),(1241,1139543208419590174),(1242,11437373169657520209951),(1243,127007485706375),(1244,16174678121),(1245,94905289007684416478355482),(1246,136351858401432),(1247,3449203),(1248,16174678125),(1249,118211392684167),(1250,8080646800016091431062),(1251,1035947767102824487),(1252,1634837454752464918),(1253,4280162569847780556822),(1254,113809588076679),(1255,7018560508610361091499881717309471),(1256,83568722632727),(1257,113643749955256794804297784),(1258,1693419988129865753),(1259,1135043453391888414),(1260,11142315338119445266446),(1261,1612345848116142155),(1262,65288783476248604570755208),(1263,455612715245090992391564951686),(1264,13651153631026661179442),(1265,16107815056),(1266,174245343079359018887799839951105105870879),(1267,1139531116342476954),(1268,138548935098401),(1269,1612345296145539119),(1270,576487143736950822),(1271,1058466322848465038),(1272,129207314800782),(1273,138553096110173),(1274,196825936879654),(1275,1040449725651321031),(1276,203423812050994),(1277,139102985822269),(1278,118211594018951),(1279,9335151499467107565724),(1280,16106373137),(1281,1080943079298834479),(1282,1666395089549090871),(1283,1139531116342493384),(1284,118211393175753),(1285,9150688575523980214422),(1286,990912328101871750),(1287,111829918476942290041921591),(1288,139102986403957),(1289,139100838338653),(1290,120406858768467),(1291,977399330532155534),(1292,3481963),(1293,139104060407989),(1294,11585073225236054728730),(1295,3416427),(1296,98416425255046),(1297,1292581477406097430),(1298,127007486189710),(1299,1139539912234213546),(1300,38688983931454148384645149),(1301,132506990731465),(1302,1040450275608510671),(1303,38689020838453094954303519),(1304,1058466323049865370),(1305,918845935957803149),(1306,70374851715098),(1307,108202698242195238399959087),(1308,1094495120404332698),(1309,3449191),(1310,1504313881274138638),(1311,121510599164104),(1312,118211594494102),(1313,247614002861602096447494873094),(1314,9002839832431151603742),(1315,1117025214578606280),(1316,968389382498336903),(1317,576524531696025650),(1318,4722884429816101527578),(1319,120410617782426),(1320,76171477310785256679997496),(1321,9298280542513307254996),(1322,31435871654542306642878486),(1323,86446239585456102966550550),(1324,4722852930459380867114),(1325,968389382498762887),(1326,1135043461982617789),(1327,136355885326525),(1328,6383294111765882896523),(1329,127007485730951),(1330,990912329109119178),(1331,129207314800775),(1332,86446239531406310368337942),(1334,129207314800838),(1335,9664602166),(1336,136905573990569),(1337,1139543211641249949),(1338,13825351734),(1339,1035941169831927838),(1340,8117414155484147122321),(1341,136905372827817),(1342,16106774582),(1343,85222352937094),(1344,12987084357369210339357),(1345,136905372827879),(1346,91282533493029285021474830),(1347,68725584314442),(1348,8634067138824709456076),(1349,8080642292017679016090),(1350,130304812941480),(1351,1135039612953886941),(1352,11437499272096421175334),(1353,132506990739625),(1354,1630371792169033802),(1355,109412682498185),(1356,64986588856281901023961222),(1357,136905372786864),(1358,7748434220419281494070),(1359,2028466291749516060052333485178886),(1360,8929215044004330725581),(1361,16174096433),(1362,1666395641519759447),(1363,62265435670790992851886102),(1364,60452784991338113027678348),(1365,1040449725517127830),(1366,1558314196654440474),(1367,1044962121036120208),(1368,38689020838453646253621274),(1369,121509928083591),(1370,2515308503280075497729613917339700),(1371,1058472920723611849),(1372,1135026962529230864),(1373,1121528814138458288),(1374,563016479981961241),(1375,1139544862318100653),(1376,1612355194636263494),(1377,129207382008015),(1378,118207567044679),(1379,139104463233197),(1380,4722776342873476685846),(1381,86446239810629487265308694),(1382,576529477686001693),(1383,136903694917813),(1384,1053962173465329862),(1385,576509136654090262),(1386,1062978719441330315),(1387,108861315211279),(1388,55616491349509745386070151),(1389,1884275),(1390,114852675792881974466011165),(1391,16107814966),(1392,1116961434917298230),(1393,1135039612953886924),(1394,9187577560621595156690),(1395,1139543212648243401),(1396,117570471193471488694116358),(1397,31131869222130632009891854),(1398,138553095594014),(1399,1121530461929537689),(1400,1292580927314640918),(1401,1094495120471548039),(1402,16107307062),(1403,1612421173588320326),(1404,118761685926023),(1405,13893189767),(1406,139104396075153),(1407,123615100291544634567647238),(1408,8486475169637500305608),(1409,120410416398475),(1410,9187573055923462799541),(1411,1139547611231781084),(1412,13892698187),(1413,122407096840658888262115334),(1414,1044962121573064870),(1415,1612345848116207689),(1416,1058466873409683661),(1417,132506587627693),(1418,12507189738243388162054),(1419,1053910490579599466),(1420,1094495670428688586),(1421,10551749296938616537105),(1422,7627107077052457967525339046019156),(1423,1139531665762771132),(1424,120960977551507),(1425,132506923409584),(1426,120960976576539),(1427,2332724719933924086383570313297926),(1428,16617236416925606785221221818539524102),(1429,9335174031209609765079),(1430,16711622828),(1431,132506923172013),(1432,11142090152090762821673),(1433,1139531116543705242),(1434,7342524800849396482188),(1435,55616380669045303061651592),(1436,277331515939597768003812868140),(1437,517250467903347459517702984790224400875586),(1438,12684951709),(1439,1932092074401251350),(1440,8596975459854200217740),(1441,10551893420373029634070),(1442,1085470876638642321),(1443,8929215044004330766538),(1444,995413729243398294),(1445,6936804533563976482933),(1446,103916265373864),(1447,101716906573977),(1448,2068998919981883390543564107759622),(1449,1040450275608510665),(1450,12987084357369412124704),(1451,12416549017),(1452,544757697290793403921059741836),(1453,16980582641),(1454,777500098112323837167787278395),(1455,132506990731433),(1456,1085497268071989420),(1457,1693423836756484184),(1458,16980091048),(1459,1040451924674601102),(1460,932356187030143111),(1461,136905574121644),(1462,139104060407965),(1463,7627077366491404415415201427030088),(1464,91276150149420264703877134),(1466,139103053611165),(1467,76473081472792229632860314),(1468,8929264583050610270409),(1469,1917031),(1470,16175169681),(1471,9150666052579047956630),(1472,132504909906093),(1473,9335169527061367455961),(1474,8929206035155875692742),(1475,1135039612953878729),(1476,118761684885527),(1477,16175136913),(1478,16174424169),(1479,113253590360079),(1480,8634116677870653374665),(1481,1080943078694838302),(1482,1666466566462398514),(1483,66799645508284469707153544),(1484,932356183943151750),(1485,1058466873409249419),(1486,1612345848116092966),(1487,9335146996416699236506),(1488,136905507012789),(1489,128106997817486),(1490,11585118260682304167978),(1491,1121528813870317752),(1492,7564079388915934544008),(1493,1040450824827379878),(1494,132506990739601),(1495,120960977158219),(1496,599233709292125307270466224332),(1497,534854176828936409132123234440),(1498,13688047119174080364604),(1499,121510733349021),(1500,1049465171377447046),(1501,1121523315238314134),(1502,136901546647641),(1503,1035947225669755014),(1504,132506923630797),(1505,1121528814004502732),(1506,76171514204273960835252428),(1507,136903762043084),(1508,136903761952921),(1509,1035947225669820618),(1510,113259361722383),(1511,76171514204273961841959128),(1512,136904768684185),(1513,131954952503438),(1514,1558295503815794717),(1515,120410281820243),(1516,136905372663977),(1517,1058466323519676623),(1518,1135041812513849533),(1519,4722830402015615115286),(1520,1139539913106366621),(1521,4722929499351238410332),(1522,1139547611365474472),(1523,1747451636638826513),(1524,7563957791726800871560),(1525,13825351710),(1526,1040451924875927757),(1527,113809252556943),(1528,9335174031210750632136),(1529,131956832059494),(1530,113260167282715),(1531,1139547611298881752),(1532,127008090284239),(1533,121510599188622),(1534,130306826453197),(1535,990912328638890130),(1536,118211594469399),(1538,118761685901447),(1539,16175169705),(1540,112443752373287390525685842),(1541,139104597401773),(1542,1139547611365736648),(1543,986399382491603098),(1544,16107814942),(1545,9335169526511544508630),(1546,1080983764852793371),(1547,129754184155190),(1548,127007486197961),(1549,132506654736553),(1550,576490992228941846),(1552,13825351738),(1553,16175128745),(1554,65289410570967669760229511),(1555,113812742226065),(1556,11275657359),(1557,13893156879),(1559,121510599155912),(1561,131956026753114),(1563,119857237172282),(1564,66497856833787026402918545),(1566,128646484713515),(1567,113259899133976),(1569,1139547611231781052),(1570,9150553451042148909206),(1572,972895731106119826),(1573,932325396946477194),(1574,13577348635934797389872),(1575,65289410570967669760229521),(1576,7969898747490334834833),(1578,136905506881717),(1579,231454915838002),(1581,9664323614),(1582,1139544862318485692),(1583,16175136937),(1585,8855473062466562695215),(1586,1117024664621359272),(1587,1630362445917151279),(1588,7637672708777528352904),(1589,8892398125847945208020),(1590,11326751249810657181730),(1591,1121524415823773900),(1593,16913465473),(1594,132503836164269),(1595,963883580156223566),(1596,8597218685024632193230),(1597,83571004612638),(1598,1053959970750283865),(1600,131951596527640),(1602,132503232192680),(1603,16174710961),(1604,129208119345182),(1606,8634058125027780444298),(1607,55919313131750608111542412),(1608,127001244287006),(1609,896308694488260742),(1610,11437499272096421175318),(1611,1094495120404078731),(1612,1139539913106628796),(1613,1035941169227751463),(1614,1139547611231748280),(1615,157787704156210),(1616,981870484633411611),(1618,544755279439118145865691332752),(1619,16175169709),(1621,85768014356507),(1623,1630433370859986986),(1624,225322920576877649162462814225),(1626,1094495120403939478),(1627,1094502817254269129),(1628,1094502817254269082),(1630,11437373169657520111647),(1631,103365905481785),(1632,134702188298408),(1633,11437247068317056942099),(1635,9298240006266356580493),(1636,1819518574713471015),(1637,968358042658816138),(1638,1121530463137398953),(1639,1135043461982863577),(1640,5111707026057354508643886771110033),(1641,14631002247),(1643,13356005721448724783151),(1644,810742501195522185),(1645,14942425704639981224002),(1646,50031403196443),(1647,9335174031760170655916),(1648,15053106169082238533698),(1649,123617129618052973334986786),(1650,129207314800655),(1651,1612345848115945519),(1652,13208413754460270420015),(1653,233653469536298),(1654,66498483964537087903039633),(1655,1121530463808970936),(1657,66196547657538609962229900),(1658,55617266144289887205113992),(1659,1085496716705767594),(1660,1085496717511073962),(1661,136905372786797),(1662,103915929796765),(1663,132506654941360),(1664,8670956118424497135763),(1665,76472675473257231524511897),(1666,15053106169082238591042),(1667,1558295504352665629),(1668,139102986346675),(1669,136905372541104),(1670,132506654679185),(1671,1139547611231649980),(1672,960671695881713977011655163933),(1674,11437526291494759424041),(1676,132502963724429),(1680,70126183868681498328629382),(1683,16107814970),(1684,13651108578535833821239),(1685,1135035763588415581),(1686,122407096840672632358789126),(1687,91882384153824787821821968),(1690,19109680895795185690677187267669344262),(1691,1139544310817661106),(1693,98967926169768),(1694,85765799551007),(1696,1139544862251368629),(1697,79168729784351),(1698,16913399937),(1699,91282533384915406173888526),(1700,62266173684723012628201606),(1701,1080992560945946667),(1702,10552672585443788980238),(1703,56825306493165181198278796),(1705,1139543212648358057),(1708,1117012562408628251),(1709,1135020366264770638),(1710,10201727009),(1711,10847144912193310744582),(1712,101166680875153),(1714,10552672637123050078222),(1715,72846414748459278966317201),(1716,113812742217867),(1718,1117012018358452376),(1720,1135035757279698987),(1721,1040450275608486038),(1723,72846414689906435691167920),(1724,828759099735015581),(1725,828759099734991001),(1726,128656685801578),(1728,1630361893946744879),(1729,779210706197266572),(1730,117657945448506),(1731,1139531116342124698),(1732,203417369329699),(1733,6493961063209630810252),(1734,104580717400684026562592794),(1735,8080597252170094690443),(1737,8929282597998270988423),(1738,8929291605748087439565),(1739,8966171583096624423118),(1740,73450766923757856256327884),(1741,13356005721448724906026),(1742,12416606359),(1744,126039482375444899532595231),(1745,1121530463137759431),(1746,12765561280206010277919),(1747,138554572243023),(1749,70374918914080),(1752,777473497390351719200727482394),(1754,70375925432362),(1757,4722830383870988599310),(1759,9150670554528803823816),(1760,16174424173),(1761,1085496717645291693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2253289 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac46f8c050015 0x1b1c20c8a8b073a 0x43c08f87c1111e 0x22743f0871f020e) (w 0xbc0ab816f02b6 0x20c41a888c50ffe 0xbc424888d10fe 0x1fa017c85f0ffe)) (q (w 0x304061835180aa 0x1f060878ac88c9b 0x1a1a3f0c1d1189d 0xcf41a945cb8b96) (w 0x1ffe01d815486a7 0x52c0a78383147d 0x205e04b83d68707 0x20b2418c1d70185))) (q (q (w 0x114a424c11f15e2 0x18ec3fe471b8e36 0x1fe40e287ba90bf 0x36ac50a845290ff) (w 0x23ca446c18d12c6 0x21a42c9488f87d6 0x28ca44ec7fd1006 0x10ec21248b9878a)) (q (w 0x231e1148bb2917f 0x22fe37d88bf0c09 0x7360e68b5b0771 0x28ba479c6351005) (w 0x40dc496f897a 0x8405d400182de 0x11d408984548043 0x28ce2e6891e942b)))) (q (q (q (w 0x1d4a535c6390f41 0x11cc2814a8b89a6 0xcfc20589e695e3 0x174c20885b493cf) (w 0x9f4175832e96e7 0x18d45404c0383ae 0x2d5631a8b549503 0x2a6260fc3c71b29)) (q (w 0x18d449f4a99844a 0x30b619e8dbe927f 0x4420c8c1d10321 0x18d45664111838a) (w 0xb60e8802c959b 0x2ca2618c57f0c55 0xcd469a4b29866a 0x1ab631b86ac986b))) (q (q (w 0x310a318c63117c5 0x9ca5f1c629078e 0x1cd41344273861a 0xc543c54c3b8aae) (w 0x31062e78da28f17 0x1b764c986dd1001 0x2002623cd0903d5 0x1e9c3fa8803157a)) (q (w 0x1edc087883e957b 0x5f402b81ac989f 0x75c020417d8302 0x20520a8c151029e) (w 0x5bc4284c5385be 0xe4262cc7f110ea 0x5740dc439182de 0x1740c0494d929a))))) (q (q (q (q (w 0x31c6152874298c3 0x207a36ac4bf0da9 0x11042f34c7f9956 0x343c12b8b069907) (w 0x21443e087b29917 0x1f063f888751076 0x21ba59bc123166d 0x12f4441486f91be)) (q (w 0x1ff404b887c9947 0x5f60be81a69953 0x1142651cca310e9 0x108c25a4cad8696) (w 0xeac46744238966 0x2f40e88a96919f 0x15ec5e340bd817e 0x10dc0318b470aba))) (q (q (w 0x2a5e1d784af0966 0x15ec315824d0ab9 0x9362698a970746 0x149254bcbc917a1) (w 0x10fc4114cb3985e 0x14be1d7852e9047 0x29ea4bbc97708a1 0x34142814a7b8aee)) (q (w 0x2dd461883429977 0x14842af8760998b 0xcba3b0c59d0b36 0xaf40a64cd585ca) (w 0x32840ae42bd82a6 0xd461a880c082bb 0x193613e803d0c99 0x1e32650c5cd14e1)))) (q (q (q (w 0x47c328883b010e 0x207a043c8ed1182 0x27ec5074cf1846a 0x34163a78951143a) (w 0x145266eccdd107d 0xafc15d401d803a 0x26c4c3891a8577 0x28e4044451587fa)) (q (w 0x12b600384ac9237 0x23e119808f1b75 0x145a08cc1191985 0x5824c3c2130416) (w 0x342c1a141618682 0x214108847c9987 0x2a43c288731402 0x32845a642119a8a))) (q (q (w 0x2fa439cd0f0d1a 0x120c2324a01837e 0x13642b14b4d881a 0x342e6118c848ac7) (w 0x245a4a1c6351285 0x2a2c3ba4d13846a 0x2f6c37183429a2f 0x346e1bb80c88dc7)) (q (w 0x8e268ec40f0015 0x105c4fe42398d2a 0x21ce64588728d2b 0x347e3be88f90a2d) (w 0x8162e682051121 0x3692444c2291111 0x283a252c3fd094a 0x2a944434d238b72)))))) (q (q (q (q (q (w 0x221e28888951152 0x22a63ce80850ff9 0x2f8a4e6c0271399 0xf1c0d44aa58b9a) (w 0x2c5a12dc07b04b6 0x167a58bc6390c6a 0x19c0344be3878e 0x27448583a100de)) (q (w 0xd14040884880df 0xe14114854e8743 0x34c636b87b49a4b 0x1f3a699c58d0c61) (w 0x185c155864b061a 0x84c3e487d90b1a 0x1f642f8852b19c2 0x1db43af85b90fa2))) (q (q (w 0x1f322c6c63706d2 0x13ec2c64ce399c6 0x1f3c1868ce28b1b 0x1f8a671c7c90fb2) (w 0x1f8c2c684fb0e72 0x248c15387b489f7 0x16e431b85f30a5a 0x1b7c36b8ce30ad6)) (q (w 0x255c31889bf0ad2 0x1f443e487d9031a 0x11ec1b4875f0c6e 0x13ec3f1863708ee) (w 0xda46998918854f 0x16e431b84fb054e 0x297c2da42a78fc6 0x141410e44fb900a)))) (q (q (q (w 0x173c572421d8112 0x15a61a1852d881a 0x16365e383ad1412 0x9ee13d80751b15) (w 0x118231bc10f11b1 0x23665e383431882 0x16d428e80e308d5 0x28262398a809233)) (q (w 0x5fa52fc42d0811 0x7442744a81821e 0x2b9630785a689d3 0x2d720dec16f0379) (w 0x2d7601785b7082e 0x3252620c30f12ad 0x157c6334ce3928e 0x34d6282802e9a67))) (q (q (w 0x34e625c84bb1301 0x15a269fcaa5005d 0x1dc59a4569978e 0x135c49b4b3587be) (w 0x354611a89e4926f 0x1f1431a8c570319 0xbc1fa828f126e 0x5e40938cb50d8e)) (q (w 0x1eb4002800900d6 0x27e44fe49378f5e 0x29c20c8a3098af 0x2fa62bcc570016) (w 0x1b1c06c81a3064a 0x8436340d98832 0x315c06c800b13f2 0xbc3d687af051e))))) (q (q (q (q (w 0x1eb414789f88043 0x2e2c3df40d98f5e 0x2edc1c08d5587ce 0x1c06c84b11892) (w 0xb645a287be81b3 0x41c0d0880d07ce 0x2c20c86c70962 0x27c43d9802101b2)) (q (w 0x6344df893718ae 0x18d43d7802f051e 0x12ba010c7ad0f8a 0x11ac5db8345147a) (w 0x25c19b81071482 0x1eac4fe8d930f66 0x55c0bb800b13f2 0x63437789bf0042))) (q (q (w 0x1eb4017828f1182 0x18d449b87a70f5e 0xbec6dd40218f8a 0x41c04b82d7066e) (w 0xd144f7846b0f66 0x14143dd81f70a36 0x105c3d787ad0d2a 0x1df447c862f0d6e)) (q (w 0x28c46aa87b281b3 0x36400581771972 0x8420b87c50c6a 0x8649b87a70f56) (w 0x33fc1c48bb71631 0xa3c01785070ab2 0xa0c3be8d511432 0x286466b40d9846a)))) (q (q (q (w 0x2f1c6cc45598efa 0x8234ac4d509a2 0x1b1e283855b16da 0x1ef449bc5590f7d) (w 0x1f140108ae30c6a 0x2edc26a84d7196e 0x14243d787ab0d8e 0x27be58c85088d8f)) (q (w 0x27bc26b80210a0d 0x36449b46c78d8e 0x1f1401086350f7a 0x1eb43dc87b10f52) (w 0x863d387af0f56 0x2c640ab88cd005d 0x28642ab83890966 0x2d6c3df40d98efa))) (q (q (w 0x1ec631c863b0f86 0x292a06cc23501b1 0x24de14788cd164a 0x129a4f7c9bf0b4d) (w 0x1ef4282802f051e 0x157c2db87b101b2 0x135c18d862b0c52 0x1e946ae86c70042)) (q (w 0x6fc3d687ab0f5e 0x36628087388043 0x129e31a87b10f89 0xba363c2ab0c89) (w 0x18ec42347ab9b42 0x20040e387a08f63 0x2b8e31d889a947b 0x10145ad863b1a95))))))) (q (q (q (q (q (q (w 0x18ec58b44058032 0x101431a8d70962f 0x2c9631a88b4880b 0x2132624c6350f45) (w 0x47c4794c578c6a 0x43c4794cb798ae 0x32dc00d897d094e 0x7dc34c894705ae)) (q (w 0x33bc5928c57122e 0x31cc0f582e70572 0x9e413f826b050e 0x43c1c184a69a97) (w 0x311c31389930afe 0x265c13c827f065a 0xadc15c810716b6 0x7ac15984051a96))) (q (q (w 0xbd2623c27f04f2 0x10143d08993147a 0x352c623863916b6 0x1e861358283080a) (w 0x28cc4d54c479a8a 0x311c48f82b9053a 0x42c4e447a18f42 0x81416c82ef0aaa)) (q (w 0x38c075855f1692 0xa6c6878aa51886 0x26ac3d88671053a 0x141a075cb17050e) (w 0x2afc338c1eb1846 0x16040638cc0923f 0x247c2e983430b36 0x31e20280eb0f42)))) (q (q (q (w 0x87439d87930035 0x2dd40ae85070aaa 0x14dc28345d392e6 0x157c2e987938b3a) (w 0x34241978627037e 0x265406382b30572 0x264c4cb8b170f42 0x142c20280eb16b6)) (q (w 0x155c1a28586818f 0x14842af8b2514aa 0x2e2c2cd8a191536 0xb4c1dc8c490d66) (w 0x43c0408097010a 0x315c6398d450ec6 0xb6417784a7038a 0x31cc58b8287080a))) (q (q (w 0x3ae3d080c711e6 0xae667785af0a15 0x12244be829f08c9 0x43c08f84a70036) (w 0xae45928aeb020e 0x3514143840501d6 0x31c4798c5718e6 0x1464390855681d7)) (q (w 0x2c941a2838903ee 0xf7c1ee855f0a42 0x31242cd8b8b1536 0x20404b80850772) (w 0x31cc62b88f301d6 0x1e842028d45162e 0xc6433840c7818e 0x166a075c0c7056a))))) (q (q (q (q (w 0x3124141883d151a 0x3ac63988f3010a 0x218214fc0c7056a 0x219c59242b98c72) (w 0xc14361832103ee 0x218a2d7cc5718e6 0x308c0f545d38c6a 0x7dc18b8b250c73)) (q (w 0x315c2e986c30b5e 0xc14143829f01d6 0x3ae58b80c7056a 0x17342838ccd03d5) (w 0x351418c829d053f 0x31c07582b51356 0x14d45d0850a818f 0xa76685859c81d7))) (q (q (w 0x1f922b8c57103d5 0x3ac14e45af8c6a 0x2dec592429d8a6a 0x18a2338cc73053a) (w 0x7ac1a183150bba 0x142a2eec5810afe 0x1604361c1eb0f16 0x1552390cc2304a2)) (q (w 0x9fc12887a18abe 0x14641c58c3a84a3 0x16742cd85210abe 0x1a6450f8a3b04a2) (w 0x268c0fb82690d2e 0x265c58b84050e42 0x9460e6867116b6 0x2d6c4c98a6b010a)))) (q (q (q (w 0x16dc3a8438b8ce2 0x2c5c3c58629005e 0x166c15c855f132e 0x19c418a8b5b0506) (w 0x75402d46978716 0x8a412880810182 0x166c2c0869703d6 0x19c41c582831716)) (q (w 0xdf446a405b839a 0x329c0f542518a9a 0xd645c58aae8717 0x15fc21c83430a6e) (w 0xe2a2a6c6270b6a 0x141c2a6861d0baa 0x31c5b28301005e 0x16e02d8671039a))) (q (q (w 0x2e2c53580851325 0x28ec1348ce70a42 0x155439d87370d3a 0x157c61189a303ee) (w 0x16c5ad8997162e 0x16c60384050ce2 0x153604b899280b7 0x155234bcc1b1345)) (q (w 0x7dc13486998e6a 0x301c2af854d0d2e 0x2c5c02d840504fe 0x1a5e3388b5b132e) (w 0x1674135869904c9 0x141c58b84050a6e 0x265407885dc8d33 0x1a74132826b0b36)))))) (q (q (q (q (q (w 0xc0401785550e76 0x2c5c06384050d32 0x29aa078c6710d2e 0x16c5ad828307d2) (w 0x3c42af859b0ce2 0x16c3388b5b0a9a 0x1fd46558d8c80b7 0x153631d885c81e3)) (q (w 0xbf22eec63b0fbd 0x18ec45446718a62 0x18ee31d88ae8d2f 0x11b4242867b0035) (w 0x14ec39b860112c6 0xfd421c83430aaa 0x343c55285070abe 0x142c62185cd1276))) (q (q (w 0x16c063840510be 0x16c3d840c7962e 0xa7c28540c7818e 0x31e06383150632) (w 0x350214fc29f005d 0x31c4d544058baa 0x16e02d8d4500b6 0x31e183828b05fd)) (q (w 0x23e41338aa3146d 0x7dc38186ff0d3a 0x1a6625b8d048a17 0x15741e08c6f0a11) (w 0x188419782231a76 0x35142ec868d0c3a 0x1876302844500b6 0x7ac310cc550a11)))) (q (q (q (w 0x2e9c2a083431b86 0x16c222861d17b2 0x18841c5461d8c0a 0xd0a1c5cba717b2) (w 0x15e42bb81eb159e 0x16c5ec85410716 0x7ac111832e8717 0x351402d857d0c3e)) (q (w 0xc6c46381ea8c3f 0x175c30f862b0632 0x18741c58d450bb2 0xe2e1778bd10c0a) (w 0xf24385883113c5 0x88c29e82290c4a 0x2f242bd84890bf2 0x2b8a111cd4500b6))) (q (q (w 0xbc126828f09de 0xbbc0f58223193a 0x217c08f854d08da 0x2f24244801b0f62) (w 0xcba111cd4500b6 0x93618c862b1966 0x93411183150e99 0x16c6a28bc90af6)) (q (w 0x88e1c5848d05de 0x9361a5850b08a9 0x25c1268a831649 0x47c2bb81610772) (w 0x2d6c4798c571792 0x11b4244801b0446 0x2c92111c05b0716 0x2a6c4b383b90696))))) (q (q (q (q (w 0x32dc5e4815b02c2 0x2d6c47985d30b5e 0x74c19681bf00b6 0x122400d846d0446) (w 0xbc28a8ae282c3 0x326455284b712e6 0x217c2ee8bc9023e 0x5843d88d450a9a)) (q (w 0x11b424684890036 0x88c0e9832700b6 0xa3c3a785a682c3 0x1a3423e802f0cea) (w 0x153442f86970bba 0x75c0df87b11a8a 0x18142db822303a6 0x145a1c5c2ef02c2))) (q (q (w 0x11f40fb86771476 0x31242d78b25010a 0x2e9c4798c570ba6 0x2f44290838b16b6) (w 0x6fc0eb81d302c2 0x2f120b0c2ef0446 0x88e5ad8c55159e 0x16c111889303d5)) (q (w 0x18842b8438b97b2 0xe2c1a08bd90a26 0x141429a8a528a17 0xd042858b250ae3) (w 0xe2e02d8b5b0716 0x181c2db82d91395 0xc8c2fd450b8c02 0x6fc64f8a568b5f)))) (q (q (q (w 0x326430e8b7512e6 0x1c4c2db81eb0632 0xcf42bd85af0c0a 0x1534147850b1066) (w 0x351402d8505005e 0x584253885f021e 0x7aa2d7c38b0f62 0xd0c2eb8acf1816)) (q (w 0xa3c28585af0a76 0x16c2828833005e 0x217c087854d1a8a 0x584253838b0f62) (w 0x35145fb805a8a17 0x16bc2e685088b5f 0xe2e1c58d450a16 0x358426b81c514d1))) (q (q (w 0x1d5448989a50bba 0x18ac017828f0b4e 0x15f42db85fd0b9a 0x16c0f583191816) (w 0x43c2a68d450716 0x58425387b110be 0xe042bd8a3e8a17 0x176430186270c52)) (q (w 0x2222bec2e7062a 0x1574284823b069e 0x2f1c61789730af6 0x180c44883810a7a) (w 0x196c5ba45af83ca 0x269416b85dd03da 0x169c3aa89130d6e 0x1734017828f0a12)))))))) (q (q (q (q (q (q (q (w 0x15342d785b70bf2 0x129c3d8885f021e 0x15f428582ed02c2 0x16be02d838b1a8a) (w 0x17743aa89130381 0x3514315831b0b4e 0x1534147885f021e 0x2d1c57141c18f62)) (q (w 0xbc02d855b09de 0x7042bd8bc70036 0x11042e6802f051e 0x43c2a6846d0b6e) (w 0x58425387b110be 0x16bc02d838b1a8a 0x13be49d802e8383 0x10dc4c18287051e))) (q (q (w 0x17741a181f702b6 0xc1418d857b0c76 0x18a431283810a7a 0xbb42d781c10c06) (w 0x217c087857d0a16 0x16c3d88d450a9a 0x7061c58161094e 0x73427586351141)) (q (w 0x23e43808a370136 0x7dc16b86b30d6a 0x180c59285210702 0xa3c0f582e719de) (w 0x174c236802f1362 0x2d6c62b88f3021e 0x6c2bc8161094e 0x7041c58577178e)))) (q (q (q (w 0x25c12641cd80b6 0x2c942ad8bcb0772 0x2f1c00d81cd0a0a 0x16c1c5846d0aee) (w 0x2d6c62b88f3021e 0x7360b084a70382 0x9360df8b451ab9 0x105c0e28b7d14d1)) (q (w 0xa1c2da84370922 0x1ca448986b705ae 0xe2c29083810a2e 0x58425388f3021e) (w 0x141459281f7039a 0x7045ad8c5700b6 0x180c19485988773 0x14d41dc85088923))) (q (q (w 0x7360e081cd0922 0x7b40fb851f1649 0xdec1268ad70e46 0xd0c13583250506) (w 0x17e42cb85770b3a 0x43c0e685fd0882 0x7045ad88f318ae 0x16c0b084a70716)) (q (w 0x70604b81bc82c3 0x1e141168cb10571 0x30bc270855d1326 0x9ac5738d17198a) (w 0x29ac3158c5d088a 0x9e40f587cb0506 0x354c5b285750d0e 0x584639805b1356))))) (q (q (q (q (w 0x47c234801a839b 0x264c3c282f5020e 0xa0c535826b132e 0x147466281cd0d0e) (w 0xf042ae822d126a 0x18ac62e84450686 0x26ac2ba8d5316ca 0x28ac02d816118e6)) (q (w 0x26ac02d8c730aea 0x172c5b241cd82c2 0x5844d5805b18e6 0x1a1c3e58c868573) (w 0x15d40e685090572 0x16c0b089ab18e6 0x58648289e280b7 0xba02dc05b0031))) (q (q (w 0x2c140f541cd895a 0xf4c251425584aa 0x16c04b88c48573 0x1fac67187ec85eb) (w 0xc9602d84f9031a 0x1944043882d19b9 0x1ac2043c05b1182 0xe2e0ed81dd03b2)) (q (w 0x30721dcc05b1b69 0x16c466828f04c2 0x3f4244814e87a7 0x47c087801b0f66) (w 0x77c17e4491820e 0x7dc13087310c8a 0xb5c57f8ae90416 0x21f424883d3192a)))) (q (q (q (w 0x24443288771016 0x17a41518c11012e 0x1d1c4ae828f05ce 0x6344a38b8f06d2) (w 0x77e02d862f0ca6 0x47c2ec897d0035 0x26941e988830f66 0x1f4c3f88bf5135e)) (q (w 0x12464ae8b8f051e 0x194c24880971821 0xb9c46086510c5e 0x2a9a0efc05b03be) (w 0x304404b87b3021e 0x77c0df81d503ae 0x16c017828312ba 0x16dc62e41df979a))) (q (q (w 0x314c5098daa8923 0x2002253c05b08fe 0x105c01744ad98f6 0xa6614c802e882f) (w 0xba270c5d1005d 0x16d401744eb8baa 0x14262d085de8a0b 0xba285c5a10bc5)) (q (w 0x16b4017454d8b66 0x10962d084248af3 0xba281c05b0a05 0x16c2fa457d8b9a) (w 0x16be02d85f68b5b 0x17ca2d9c05b0be1 0x103401745b580b6 0x1046208802e881b)))))) (q (q (q (q (q (w 0xba20ec41d005d 0x16c30a441b8836 0x173602d861a8b97 0x185a2c9c05b0b25) (w 0x16c30c45d180b6 0xa862d082a08ba7 0x1c7a2e7c5cf005d 0x168436d45d580b6)) (q (w 0x177651c802e8bb3 0x36aa2efc05b13a5 0x16c40645e380b6 0x17ce583802e8be3) (w 0x1bd22fac05b1561 0x16845c245f780b6 0xda602d83688bf3 0x2dba2fdc05b1029))) (q (q (w 0x4a401745fd80b6 0x185602d862e8253 0x229a0c6c05b0319 0x16c460461780b6) (w 0x186e02d877c8c33 0x23b230ec05b1639 0x16c3a2461f80b6 0x189e2d08bce8c4b)) (q (w 0xba317c5a116f1 0x16845d846359196 0x196e595802e8c77 0x2e0a34bc5a1168d) (w 0x16843a946b18b42 0x1a96352802e8d67 0xba36dc76b005d 0x16845ee46f5973e)))) (q (q (q (w 0x4262d081088dff 0x23ea0f8c5a103e1 0x16c490470380b6 0x1c7e579802e8e27) (w 0xba35dc6bb005d 0x16844cd47219886 0x1cd664b802e8e47 0x1de239bcbf1005d)) (q (w 0x2584017473b80b6 0x32e4017474580b6 0x1d4665a802e8e9b 0xba3a9c05b11d1) (w 0x1a3401747559a1e 0x16262c4802e8d1b 0x27b23b5c05b13c9 0x16c517477980b6))) (q (q (w 0x1ec602d8a288efb 0x25c2406c05b16c5 0x16c59d481580b6 0x13e602d84f890bf) (w 0x207a432c05b1469 0x16c27a481f80b6 0x44602d811089eb 0x6aa433c05b1499)) (q (w 0x168452841ab80b6 0x224e2d08a0a9123 0x24722f0c5a10bc1 0x168456348a780b6) (w 0x230602d88fc9153 0x2a9a462c05b15b9 0x34dc01748c780b6 0x23a602d8ac89197))))) (q (q (q (q (w 0x2a2a476c5a1183d 0x168449248f38b42 0x23f62d08d9291f7 0x36ea044c089005d) (w 0x365c017491d80b6 0x248658c802e923f 0x1592492cd99005d 0x16c260456580b6)) (q (w 0x168437444c1805e 0x24ee2d089b08dd3 0x2a12468c05b11a1 0x263c017496180b6) (w 0x25c662a802e92cf 0x3ca2f2c5a10bc9 0x16c46640f380b6 0x260e02d8bde919b))) (q (q (w 0x29624c7cba1005d 0x16c36a499380b6 0x265e2d08aa08dab 0x22324cdc05b15e1) (w 0x16c19b488d80b6 0x268e02d8ad2866f 0x333a4b7c05b12dd 0x168445f49a58b42)) (q (w 0x227602d889c917f 0x292a37dc5a10df5 0x2dcc01749ab80b6 0x9ce02d8272935f) (w 0xba211c5a10845 0x246c01749b19916 0x1e2e3c5802e9237 0x1b023b0c05b0ec1)))) (q (q (q (w 0x16c62946c180b6 0x22c602d88b09393 0x32ea4e5cca1005d 0x16c3e049d380b6) (w 0x14be297802e8f83 0x23a4f2c05b18fd 0x874017408f80b6 0x158e2b1802e843b)) (q (w 0x33c2102c205005d 0x246401749ed80b6 0x13ee27d802e9233 0xba46cc8d9005d) (w 0x1684443458d8b1a 0x21ce439802e910f 0xba296c52d005d 0x2d3401744e389c6))) (q (q (w 0x284e02d8d1e9417 0x35422b4c569005d 0x16c2ac4a2980b6 0x1a5634a802e8ab3) (w 0xba02dc05b126d 0x101401747cb8f96 0xbe12a802e880b 0xec20efc5a103bd)) (q (w 0x157c2e64255882e 0x16864dc85b48763 0x227a49bcceb0c35 0x319c3fd4a2f88e6) (w 0x36c0c081a89467 0x28de61b85e2946b 0x1fea51cc28f0be1 0x1b0251fc7dd0386))))))) (q (q (q (q (q (q (w 0x1cf45ab4a4b851e 0x16dc2fd473d8636 0x5944684a4d8a0a 0x29460e187ea82cb) (w 0x11b425b8a538bc6 0x7245664a558f9a 0x296623685e294af 0x20ec3c68361184d)) (q (w 0x35b2535c3e707e6 0x1da44ed4a85867a 0x8dc11885bd072e 0x210c49b87110aa6) (w 0x6344df8a3b100e 0xcec379861b1432 0x20e442089810dce 0xe5e2a88300846f))) (q (q (w 0x21143ba8a6d15bd 0xe5e41f837b072e 0x16f65ed877515bd 0xe242de85531089) (w 0xe5c1a1840b140e 0x20fc358855f150a 0x286442684b7097e 0x11b430d8a570bc6)) (q (w 0xe5e3e681c9025e 0x1d5c25783f51811 0xfbc41d833b073a 0x2d6c41f884707ce) (w 0x213425b84bf098a 0x63452b85e3137e 0x72423688391082 0x2f1c1da85e90f9a)))) (q (q (q (w 0x132c62041c9872e 0x154e5288502872f 0x2c8453583ef046d 0x157c2bd83c3108a) (w 0x20fc47988470d62 0x29542a984bf098a 0xda438a8397109a 0x237c24483b51096)) (q (w 0x112c41b81c90f5a 0xc020e4c7cd08da 0x20ec4cb82378dc6 0x12fc41f84b707ce) (w 0x621dac1c90f9a 0x21141c48557187a 0x299434b45538abe 0x72430d8a190aa6))) (q (q (w 0x2d6c6098b5b0d62 0x12dc0e483b5108e 0x7263e684bf107e 0x7243e6846d14a5) (w 0xe8c26986968393 0x294456643b58682 0x72442687cd08da 0x154e06e832e8393)) (q (w 0x26c2dec9630319 0x1ac6026896c8137 0x154a373c1071889 0x1c460e287ad05de) (w 0x20c23abc4b714b1 0xc4c59e882b0072 0x1c443d6878d0342 0x7243ab81c5038e))))) (q (q (q (q (w 0x110c42647578fd6 0xb82479c3050636 0x16cc109830d0612 0x2104570873912ae) (w 0xb86425846d100e 0x20fc24389cf0035 0xb8442684d716ea 0x1c0438681c50f5a)) (q (w 0xda430c85e30ebe 0x72423684b70eae 0x1cf23abc8370fd6 0x1e344268553028e) (w 0x7140e387ad05c2 0x72423685e311e6 0xda43b6875f1096 0xb6450885fa85c3))) (q (q (w 0x23ce236831b0aa6 0x14ac2b5828b1a61 0x157c54988471246 0x154c1828b3d0ba2) (w 0x148441c88071082 0x130c2d982d90426 0x21345708739098e 0x72423682e111e6)) (q (w 0xda43b6875f1096 0x20dc3f5818d137e 0xf9c60b42138eae 0x2f2403b883085c3) (w 0xbbc1978b3d0072 0x5540cd88308ad7 0x1f3459e80390ad6 0xbbc19787eb0386)))) (q (q (q (w 0x7143f5456b837e 0x71c3f549238f5a 0x265e03a883092db 0x154c1728b571056) (w 0x25b43c6803b0636 0x248c52887cd16ea 0x50c4cb49db837e 0xb9439e8b571056)) (q (w 0x276c0df831b0aa6 0x265e68181ea8e7b 0x1cf44edca510f99 0x25b43c6473d9246) (w 0x30a39ec73d12db 0x111c1c14a119056 0x3f44154a518682 0x6fc06e80c094a7))) (q (q (w 0x6fc0cd832e94ab 0xc4c4154a5793b6 0x276c0df80c31a9e 0x29963d5861694b3) (w 0x1cf442681bf0426 0x12c441f856b0fd6 0xcbc18281a1106e 0x3940708a590166)) (q (w 0x9c0aa89db0016 0x296652a81bf0296 0x4b40d287571235 0x1ac04e806100ba) (w 0x52c0138a590012 0x29544ed81bf02aa 0x6fc52b80c280c3 0x294c4ed491b80c2)))))) (q (q (q (q (q (w 0x2842030c0611236 0x141248dc1bf05ca 0x1d448d4a1181ce 0x18603089db16ae) (w 0xd0c005805f04b5 0x6fc0d180ff01ee 0x96e4ed8b3d13b6 0x7ac07e83131a9d)) (q (w 0x179a12dc9db04b6 0x1c144e78505088a 0x25d42d6875f12d2 0x12dc2328a9d0036) (w 0x20fc16c814905ca 0x39c59e832f035a 0x3dc07080e902ee 0x96c02e87eb0016))) (q (q (w 0x1cf442681bf1096 0xe4019803b13b6 0x15ac03080b1016a 0x276a058c061016a) (w 0x96e0308039167a 0x96c0df813f0aa5 0x360c5ab456b80c2 0x2c43ab814f0e0b)) (q (w 0x1c123abc1bf0ad6 0x29442474705837e 0x123e0df870502a2 0x123c0448a0b0eb9) (w 0x2c401c80330eae 0x96c0df87eb0e22 0x18401d89db176e 0x2d5c1c140b18ad6)))) (q (q (q (w 0x2c403b8075091f 0x2c62b589db037e 0x3f40a1882b065d 0x101a2b5c9db037e) (w 0x2c40d68075016e 0x6fc030825b0ad6 0x1412030c96d13b6 0x18449140b1850e)) (q (w 0x41c6b9810a80c3 0x15ae489861484b7 0x329a382c31b0ea9 0xa3c4d545818b02) (w 0x1d5e04288148e23 0x215442987b10fd9 0x17323aec01b0f9e 0x22c43f5456d8ada))) (q (q (w 0x3023d8c837107e 0x15141c28251014e 0x1a1c6628cff1716 0x2d6c00480070506) (w 0x38424742518636 0x357403e80f70346 0x136c18d858104a2 0x240df84d909ae)) (q (w 0xd0c01d883084a3 0x129428243858506 0x48c07287d50f9e 0x1f8c00480071442) (w 0x3e424744a596b6 0x111426787d7094a 0x2425b807f070a 0x1f561418994894b))))) (q (q (q (q (w 0x1f543d281c30949 0x1cf42c081bf0f0a 0x145428244a584a2 0x48c00d875d08e6) (w 0x123c3fa81071442 0x3e421c8445099e 0x26cc3e387a5070a 0x16043ea807f094a)) (q (w 0x2412887850e7a 0x1fe25b81bf000e 0x9465ab803302a9 0xcbc0aa831519b1) (w 0x123e21f844716ae 0xd0c1c2803b06a1 0x1f5414187a5091e 0xd462c081bf0f0a))) (q (q (w 0x16640f5822902a9 0x188c0cf831503e6 0x101a0f9cb57065e 0x9fc19743858506) (w 0x68c07e8b5703d6 0x6fc0c0838500fa 0xc6c26d84d700fe 0x17e203ec58106a2)) (q (w 0x241c0aa808906fe 0x3f41c1812d11be 0x7cc1a1827f03d6 0x6fc03e800516ae) (w 0x136c26b84d900fe 0xd0a03ec58106a2 0x1a1c26d84d90f26 0x1f41a88d5d0506)))) (q (q (q (w 0x1a6c5c887f080fb 0x1fec0fb87f90772 0x5cc6468d8c80ff 0x2040098531008a) (w 0x9b44ec82d105aa 0x1a7435b870d04de 0x1fdc30a86190ef2 0x1fec11a87f50fde)) (q (w 0x1de4135832f05b2 0x6fc03f87fb046a 0x643fd8235096e 0x1ff418d873d0fda) (w 0x135c26c84db0686 0x11cc356404580fa 0x42c177880080ff 0x1fe16c82d500fe))) (q (q (w 0x162440085231425 0x7dc18d801b00fe 0x1fe39e86150d6e 0xcbc1358c2b1029) (w 0xfd424f41f38636 0xb540838b4907b2 0x2241ab81f305b2 0x186435b870d00fe)) (q (w 0x1fe43f481f70c2a 0x1cf425b81bf1912 0xd0c3fe84d70fea 0xe0a03fc4d909b6) (w 0x29043d3842501be 0xb5c16c81070262 0x185435b81f71522 0x7ce1478343037e))))))))) (q (q (q (q (q (q (q (q (w 0x298c10bc2170405 0xf9c6ae851f0fe2 0x6fc2fc84870702 0xd0c0f987f906ba) (w 0x34a400d41f38ffa 0x26fc3fa87ed03e6 0x11403f87e9031a 0x135c26c873d00fa)) (q (w 0x49a022c31b09b6 0x1fe5a4862f090e 0x7aa0f9c37b1341 0x349429f85e1057a) (w 0x2d5c0a942bd8a76 0x147c5e8837f0bc2 0x1eba15ec1f3057a 0xaf41a8c7b71a52))) (q (q (w 0x109403f801b025a 0x6fc0028009042e 0xd0c0c689bf038a 0x1cf426b831b008a) (w 0x1fe26c84db00fa 0x32543ca82d90ffd 0x25ec14a42bd9a52 0x21543c789cf0076)) (q (w 0x47c1a880f7057a 0x7cc31781bf0036 0x7140df800b042e 0x2c9c3d941f3838e) (w 0x7cc20f800d122a 0x1adc380870d137e 0x18640c6807f0aca 0x1edc1b6816f0c2a)))) (q (q (q (w 0x1e94010831b16ea 0x1ea43dc87af1aba 0xcda03fc301096e 0x1fc39e41f387a6) (w 0x159203fcadb038a 0x1edc3d783fd02de 0x135c03f801b038a 0x249a03fc4b70f02)) (q (w 0x1adc30a42bd8156 0x1e9403f804486a3 0xe060e187d680ff 0x19140f7826f04cd) (w 0x9921c2c1b30b82 0xbe41558311048a 0x127e66485a6891f 0x1b3c24782fd045e))) (q (q (w 0x6c40b381f50c8e 0x7cc2f882d702d6 0x194c35b869d051e 0x123e0c689bf0c2a) (w 0x8bc11982af0709 0x123c0d78867119a 0x18540c6869d137e 0x1f7c00c81af851e)) (q (w 0x1f243ec87d10f9e 0xabe39e860b0386 0x1fd426784d30c99 0xc6418a867d03d6) (w 0x2432247c7ed060a 0x20042f882d705ba 0x1fdc0a982e9020e 0x185435b87e70fde))))) (q (q (q (q (w 0xf9c5fa44a58546 0x134c01d84a50dc6 0x57c11787fb12e6 0xbf43a987f502c6) (w 0x1fb43e3867d0e76 0x137a267c6150ca6 0xf9c3f88a270dc6 0x7d416b44d9887e)) (q (w 0x6c2328647020e 0x15940b283f50806 0x8cc30a86b7051e 0x2d4c00d4165919a) (w 0x7dc1fa84010ff2 0x54c08382d701ae 0x1fd44b9803b094a 0x200468a81e302ca))) (q (q (w 0x8b411984d905d2 0x62436088cd0ff6 0xb94267830b030a 0x1fbc3fb84b70546) (w 0x1adc30c87c70fce 0xa3c00c87fd0c2a 0x1cf403e82af0fda 0x35e0df807f0f0a)) (q (w 0xcbc17785e10601 0x300c06b81eb04ee 0xa3c30a8653091e 0x1f439e82af0fda) (w 0x1fe3c2807f037e 0x211a06bca230375 0x156c5e383e7148e 0xd9c41d85070746)))) (q (q (q (w 0x105c2358a4906be 0x1faa0b2c71f1242 0x59408380610c3e 0x59620b84b102ae) (w 0x20ec4c8895d0031 0xdec2208343073a 0x11ac2718505068a 0x2c07080e70fd6)) (q (w 0xe240ab806502ca 0x105c03089210962 0x2c62db80b082cb 0x20dc187893f05fe) (w 0x134c3e6884d00c2 0x6dc0838b4909aa 0x244c20b81570fd6 0x184281871d0ca6))) (q (q (w 0x6260b284b708da 0xfa4247cb8b0f19 0x2b7c41d81890e9a 0x1d4408387088313) (w 0x140c38e89130956 0x59425b846d00c2 0x6e43f544a58102 0x20425285dd02ae)) (q (w 0x140c38e891317f6 0x59425b846d00c2 0x125451841898312 0x1c7c20b8a2d0a0e) (w 0x29f224ac18909c6 0x25e4462884d126a 0x15743a5855f0cea 0x1cd441b87eb0f9a)))))) (q (q (q (q (q (w 0x12ac070800b0a5e 0x1c7c0b284b700c2 0x31e441d84e3020e 0x105c0c484951a6a) (w 0x2343248478894b 0xf5c28183e30126 0x19e433986ed0e2a 0x11e40bf881c88f3)) (q (w 0x18441c88071082 0x41c1a28165096e 0xe2424a86351076 0x1fac09187ad018a) (w 0x12942ee83af0016 0x5fe0c4871f09c6 0x1dcc489874b0fd5 0x41c25b80610ba6))) (q (q (w 0x2edc3e6830f09c6 0x141c1ae8973109a 0x11e60b281890c6a 0x141414380470fd5) (w 0x210441b84790b6e 0x1f3420b8839100e 0xd744b9884d176e 0x5940c486350a0e)) (q (w 0x25940dc404782fe 0x1924378808d11ae 0x47436f898115fe 0x25d41f283e3022e) (w 0x18441c88071082 0x596023801b0932 0x59424585cf129d 0x28ec023810b084e)))) (q (q (q (w 0x15dc57b417f831a 0x266c2158cac8313 0x184425897502ca 0x1c6438080470036) (w 0x150454b41658c32 0x5fc0c4834302ca 0x210c085818d1476 0x11c1f388471a6a)) (q (w 0x34d44214165906e 0x11c00d81650696 0x2bec4678a0c82cb 0xe740e484d5067a) (w 0x2b8410f85b282ff 0x182c2368bc71096 0x17f20c4c18d11ba 0x5fc11b421f8e5e))) (q (q (w 0x1b8441f883b084f 0x260a23cc06108da 0x11b400d88430216 0x122c1418a9a8917) (w 0xf9c4238bc9178e 0x11e623c83e90f1a 0x211c245c7750601 0x1faa24ac84d07ce)) (q (w 0xc04371883f0222 0x2f243d68bc70036 0x11e623c84951076 0x12561fc84310e25) (w 0xa4a252c375161d 0xa94200876904e6 0x1aa438985a70b66 0x133436b8ae10e72))))) (q (q (q (q (w 0x21044218495094a 0x7240c18839100e 0x11b403085e30776 0x6344df8a3b11ba) (w 0x2114425861712f2 0x12561fe88fe8527 0x210466d8ae1043d 0x20fa10fc84b1072)) (q (w 0x18441d86e1046e 0x744479423788da 0x7241f9878d0926 0x212c2f184b7109a) (w 0x12962368061108e 0x4340b6863d1a71 0x1b8c2ea81b9107e 0xc0406280810fd6))) (q (q (w 0x237c53583df0f5a 0xfbc11b84a506c2 0x178c30c84790ca2 0x20e4403884108da) (w 0x436423883b00c2 0x8dc086848b1099 0x13cc00a81fc821b 0x20dc3d885290e06)) (q (w 0x210c46a801d068a 0x20ec086868b0eea 0xfa41f88be7108e 0x1eb43c6811107e6) (w 0x210447981d303aa 0x12e425b81c91072 0x63451d85e30976 0x11e442586190ca2)))) (q (q (q (w 0x11b441f86e1109a 0x1c4a00ec7eb00c2 0x62426684310856 0xfc4423883b0dc6) (w 0x7543c683f307d2 0x60c41c88410426 0x11e400e84990392 0x18423685e30776)) (q (w 0x7f623c82128313 0x20ec08686e30525 0x7f40e8878d07d2 0x7240c4801b0926) (w 0x7623c801d0932 0x2a140e481d10425 0x1acc423410d803a 0x136c086878d07e6))) (q (q (w 0x211a086c01d0392 0x286c0f583f314f6 0xc0426d857b17c2 0xa041704189909a) (w 0x15fc315831d03d6 0x136c1f3884714e6 0xee20fec01d0392 0xe241cf8845187a)) (q (w 0x24da109c81d003a 0x157c2bd8845187a 0x7f441d8213079a 0x4340c4878d00ee) (w 0x207442681c909b6 0x564180410d803a 0x740bf8a7482b3 0x18408686e1107e))))))) (q (q (q (q (q (q (w 0x15dc1e6417f88da 0x1e3403b83010746 0x211c213883b07d2 0x178c41f84b702fe) (w 0x724030846d0dc2 0x1ce200ec10d003a 0x228444f810d85be 0x26aa0bfc1130136)) (q (w 0x26c2dc87390596 0x1edc3e287c307fa 0x26fc0c641898f5a 0x7f65da8d228393) (w 0x26aa01ac0350295 0xff443388d10c22 0x25e430b4213851e 0x1d5a140c66f046f))) (q (q (w 0x16f4229427184e2 0xa4e3f9880108e6 0xb2e483890907b1 0x1862170cc2b0ba9) (w 0x2734096431d967e 0x1e6a213c0e507e3 0x2a215c7fb1636 0x117c07289151ad2)) (q (w 0x71c3ca4479884e 0x49423c88d28917 0x3941c3842708be 0x6921c3c42708b6) (w 0x574250442783a6 0x7143db445b93e6 0x2142ea445f8fea 0x1e8a23cc799038e)))) (q (q (q (w 0x124e3c7879b0ab2 0x12863c78da50f29 0x10861a0839d0841 0x12961d581790969) (w 0x1182255c3870df9 0x13ec0d144cf870e 0xd0c2c680ff084e 0x15456d850719ee)) (q (w 0x28b40e9805f00ba 0x22840de886280ab 0x19443b685d11006 0x350a0dec61906d2) (w 0x1840fb82d7051e 0x1864328847914d2 0x92223cc18d128e 0x1fe43f587ed03ee))) (q (q (w 0x11e60c6894708f2 0x7ca02ac05507b9 0x210c44b885902de 0x267443044d38ff2) (w 0xa3c5e8885d09b3 0x7dc28c82d70a42 0x20dc47487ea89bf 0x134c26f8061107e)) (q (w 0x41c0c68a3b128e 0x129451683450032 0x140968127070e 0x179c473850489a7) (w 0x68c223813901fa 0x157c0de44478352 0x19c034855d0102 0x14142db831b060a))))) (q (q (q (q (w 0x1646634067900a 0x164485806680b3 0xf1c1a740678636 0x242c22381a90ad2) (w 0xe1c516850700b2 0x2dd409486c480b3 0x134c283806700b2 0x28b40e9810700aa)) (q (w 0x133c1c384a50956 0x156002812d024e 0x28b402a83ad0a0d 0x156002812d070e) (w 0x15422e84830595 0x1560028127025a 0x278c02e80730175 0x20c202cc8df03a6))) (q (q (w 0x7ac4f1806784fa 0x1640d18313062e 0x4f40a088df00e6 0x1409381d3025a) (w 0xe44f1405980aa 0x1409380550253 0x135c28482c6827b 0x2220a0c6350542)) (q (w 0x1ac14241bd884a 0x35ec59e81a300e2 0x49c0e9813f027a 0x29845ab413d800a) (w 0x49c0e9813d02aa 0x11e209ec059000a 0x141a142c0890c5e 0xa141d78301124a)))) (q (q (q (w 0x6a403483c10686 0x92c6b080190146 0x1a60e9832f00e2 0x7ac125cc0313c5) (w 0x154096810700d2 0x3fc07e813b00b2 0x1a60028127027a 0xa16336825d0f3d)) (q (w 0x19c165c05513c5 0x4e40348b3d0336 0x19e0028127027a 0xcdc034cb930401) (w 0x185434e8019179a 0x2d5c09481548273 0x74c18b8b3d0326 0x1fac03085d48253))) (q (q (w 0x17c414787ec827b 0x4ec0be8089066e 0x2e21a7c10705b2 0x22721d6c13f0652) (w 0xda43a381df066e 0x1574290801904d6 0xd0c28483c717a2 0x22415082c7088a)) (q (w 0x3f401d817d16ea 0xcbc6b081eb0176 0x55c0e982cb075a 0x4a4125805700ba) (w 0x19c032817900c6 0x4b4093805500b2 0x24e202cc107000a 0x10f40aa40638a86)))))) (q (q (q (q (q (w 0x19646f83431602 0x30b42bb83a70799 0x8a4032850700e6 0x18c62f85390a8a) (w 0x222032c1d305d6 0x68c0d685d902f2 0x16544ee88df00e6 0x19e07e80051112)) (q (w 0x237c41180730359 0x3f4002804113ba 0x11840a081bc8177 0x121c652815506fe) (w 0x24e405d833d067e 0x9e40f580fd00ce 0x2cf40e98d7b0506 0x2f341a7813c80cf))) (q (q (w 0x55c02e81790172 0x2d5c13c80710346 0x2cf4033813b027e 0x15402c801900ca) (w 0x14096812703a6 0x1666658055820e 0x96428284a90345 0x196268859b125a)) (q (w 0x28f431883371005 0x71c30f4067864a 0x157c03387910fe2 0x60425b80650b36) (w 0x34640d181ad02ae 0x16043bd8d9d179a 0x4b40138b57062e 0x154083801900b2)))) (q (q (q (w 0x4fc09d81d305b2 0x1961728c8505de 0x1540328ccb07e1 0x7541418be880cb) (w 0x1c613c8b8080cf 0x18442686e1107d 0x1a5a05dc18902fe 0x2af2093c3410746)) (q (w 0x16c405d41298c3e 0x30b43108c868177 0xbbc5ac413d8eca 0x7ac18b807b065e) (w 0x2f641a08621190e 0x15dc19e8a47027a 0x1c42bb8b60827b 0xf1451a4071827a))) (q (q (w 0x15dc11d8cf90aba 0xc4c0f4857715aa 0x17e405d801a8283 0x5060a080708177) (w 0x147405dc3410175 0x3f44ef417f85ca 0x2ec002800900aa 0x5fc2ae851d0476)) (q (w 0x50426d84d50782 0x166c1418d350b2e 0x4f45af807103d2 0x2d6c2b840718aee) (w 0x1c61a0813d00e2 0x136c61840bb8602 0x35c149413d8636 0x50600d85b10216))))) (q (q (q (q (w 0x41c2ea86351579 0x14141fa814108d2 0x5fe07e82b71aba 0x39c2a684af02f9) (w 0x6b40d382c703f2 0x42c094417f82fe 0x334c02089dd1aba 0x69c0fc8157095e)) (q (w 0x15e41628461035a 0x165c28e8ad702fe 0xca40f5833d0032 0x4f413c828304fe) (w 0x3f40d140bb8176 0x21c5a18d5d02ae 0x1a741008d47023e 0x6c30c86150ca2))) (q (q (w 0xf0410e8ad707b2 0x2ec06e84d50792 0xc4c00c828304d6 0x165428e897100e2) (w 0x2af2043c0710a0e 0x242c12687c105ea 0x6a451a80fd02ae 0x6405d83cb035a)) (q (w 0x2f340a041298626 0x3f4005824d15f6 0xfd420b81ad02f2 0xf0c1e586db0966) (w 0x2a3c05d812917fa 0xa0c28380870652 0x4f403883130032 0xc1c688408792e2)))) (q (q (q (w 0x58c0af87530c7a 0x7bc0fa8a4b051e 0x4a616685b48177 0x10a40698b150811) (w 0x24c1a58983063a 0x34e2ea861f0092 0xeec09a8d1b026d 0x5063c2899a827b)) (q (w 0x23d20bfcab7176d 0x3ac685418183ae 0x8d41dc40eb8432 0x213c19980190313) (w 0x166c1e188de837b 0x2fe2100cbf9120a 0x5dc0d34219978e 0xcd4502421d976e))) (q (q (w 0xcc44f541c98392 0x7260e4884e8453 0x28ec1148d3510d5 0x21b40e48821031a) (w 0x29fc52741bd837a 0x8a61e183428393 0x11420dec1bd1071 0x5b40dc424b8b7a)) (q (w 0x14dc28f4279811a 0x12cc590817a84ff 0x11ac1ab81cc82f7 0x1b743d341cd8836) (w 0xb2e23f85e2856f 0x114a166c953036d 0x12463843079652 0x1b4441682d7197a)))))))) (q (q (q (q (q (q (w 0xc960de89130d6e 0x6f425d84b91569 0xd842fb801a8663 0x7144014333868a) (w 0xd062068464866b 0x2d421a5c5870945 0x11c40248169002e 0x26c2ea861f063a)) (q (w 0x34e218ec1bd07fa 0x19441f282790b82 0xd3e0de86190bc6 0xf5c32083e506a9) (w 0x18642ea86ef0236 0x25ac0db4355837a 0x70c3fe43ad85a6 0x122427143af8fbe))) (q (q (w 0x16dc11b85d2878b 0xf5e0408b66879b 0x29b21f8c3d51345 0x12c21d0c9f10742) (w 0xc1417e4409976e 0x49c2098342888f 0x6222ecbb70962 0x32a419b44a585ea)) (q (w 0x12dc2b244ab8ffa 0x11145ba85e68973 0xaa41ba8330899f 0x16b42d7850316aa) (w 0x19dc33988dd0e2a 0x190a269c1b7075a 0x6f400144df837a 0x13ce0de86468007)))) (q (q (q (w 0x133227dc1bd0c91 0x6f419d44cd837a 0x14260de86d68677 0x1b7a28ac1bd1301) (w 0x6f431e4529837a 0x14e60de86408a6f 0x23da29fc1bd0b8d 0x6f45854543837a)) (q (w 0x15a60de89988a9b 0x2ce22b8c1bd15fd 0x6f466d457b837a 0x161e0de862c8aff) (w 0x1daa2c6c1bd19c1 0x6f42994595837a 0x165e0de85c08a67 0x2ba2298c1bd0a61))) (q (q (w 0x6f43bb45b1837a 0x119e0de84668b7b 0x1d0a2e0c1bd10bd 0x6f469645c7837a) (w 0x6ae0de81aa8bb3 0xeda064c1bd0191 0x6f436a43b7837a 0x18860de89d28bf3)) (q (w 0x34e2311c1bd0ce1 0x6f4514462d837a 0xe160de83848c7b 0x2ea0d7c1bd035d) (w 0x6f406940bb837a 0x4f60de813c81a7 0x17c20dec1570c3d 0x152058c5fb0162))))) (q (q (q (q (w 0x70c2fc40558012 0x2fe437d8aaa8bf3 0x190e02e863e8c83 0x191e040809d0e1d) (w 0xf6a249c4930f39 0x47c40043db977e 0x115c300897508e6 0x6c1a28bb908a2)) (q (w 0x19260e388f488af 0x92a326c4d70f09 0x54c1778a3d08e6 0x4b400d81bf1aba) (w 0xfd41bf8bbf068a 0x274002836b0012 0x2c0c1d584b50c7e 0x1e1460c88ce8497))) (q (q (w 0x18fc04e83ab0496 0x12cc4838bb68497 0x92c31f809d0f0a 0x241456d424b8756) (w 0x352336c3ab0bba 0x2743238b93050a 0x194c0a088c881ab 0x6c30c86150e32)) (q (w 0x1e3410888368283 0x3cc42480688423 0xf1c0a08a830422 0xd141ac88cf0686) (w 0x274040801907b2 0x19b400d824b0c7e 0x12cc21c84b707ea 0x1672034c3ab096a)))) (q (q (q (w 0x9ac06a83d91772 0x1430a869d12c2 0x19b431f80810032 0x2ddc034409d8756) (w 0x12cc21c809d07b2 0x115a034c3ab096a 0xd1428d87270e02 0x1fac3fc81f707b2)) (q (w 0x25dc4cd409d8032 0x2ee4300884b12ea 0x6c1ec83a1068a 0x15e41e386e3013a) (w 0x1a402f855d1a6a 0x12d41fa84b3096e 0x92c33680090846 0x190c00283ab0c7e))) (q (q (w 0x1a620b84b080bf 0x177c14885370a29 0x149c5ce409d85a6 0x2c0bb89e881e7) (w 0x105c3a8805d13fa 0x2c0198ba88283 0x2edc0bb87a31242 0x290446f89e9038e)) (q (w 0x105c0a0875109c6 0xcd43e28803037e 0x7ac5ab8cf48283 0x1dc05c827d04ee) (w 0x27a40e387a30066 0xd4c1a18803037e 0xcd43e28a0b0016 0x109c52e8a108423)))))) (q (q (q (q (q (w 0x222125c0f7035a 0x1dc125828597f6 0x12244f481c70f46 0x106c52084650686) (w 0x282c40181bf0422 0x8460a083350f8a 0x1ca4116869d04d1 0x7dc283851b0aba)) (q (w 0xf1c55588b50032 0x92c42680890782 0x27a40e387a300ee 0x11941a183450912) (w 0x6fc20d8a4108d6 0xcd43e28a0b1006 0x19c4a4424b8102 0x27a40e387a3013e))) (q (q (w 0x2c015801f11be 0x1f140a082110496 0x2c8a00fc803066a 0x71c3d18da70506) (w 0x1dc50041419006 0x27a440181c70f46 0x220c0a083008423 0x6bc4314141803e)) (q (w 0x22ac14188c30032 0x1192125c84d1036 0xcbc0d1814903e2 0x2c07b8b3d01b6) (w 0x844061809f0072 0x70c00f81bf0496 0x7143e289e900ee 0x50440181c70f46)))) (q (q (q (w 0xd0c1af800a803f 0x34720a0c0ff01be 0x1f840a68343004a 0x27a423484650282) (w 0x1f1400f88df037e 0x71c3d1401f866a 0x267200fc803003e 0x26720a0c6ad158a)) (q (w 0x138c1a281070c9e 0x15dc39241f18c6a 0xdbc1dd8b288423 0x178c02480170497) (w 0x19440e289310da2 0x1864380811308a6 0xa461f885d48227 0xcd617e804f05fd))) (q (q (w 0x90e18682430b99 0xddc00784bb0191 0x1c6409b81350a06 0xeb402486b50cce) (w 0x43c0e2876305a6 0x3c0b6813c8193 0x4dc0db89310a06 0x71433386510e32)) (q (w 0x168c2fa400f821e 0xcec14b816d0976 0x197c33086a70a6e 0x44065843501ea) (w 0x71409b813506f2 0x2742e340cb8552 0x5b400a84bb06ea 0x1c740db89310a06))))) (q (q (q (q (w 0x32c33186690ce6 0x27542d782d50552 0x32400787670d6a 0x3e23f81c5021e) (w 0x27644082df0f65 0xb74065c5370c89 0x90c1c980cf0236 0x7046d288c1125e)) (q (w 0x14842af816f083e 0x16742cd87a70d0a 0xfa43c182830032 0x194438686530eda) (w 0x1efc30c861506d2 0x1f0c3d487b907ce 0x1f143db84bd00c2 0x1e740e387fc85a7))) (q (q (w 0x8e1ac802286bf 0xc7e03a831f0359 0xbc61788bc902a9 0xe4e25b862b15d9) (w 0x9e41f285970c59 0x12f440d88ab0ca2 0x145423b85e28743 0xd3c23b85148783)) (q (w 0x186432882790b2e 0x108e2bb834287e3 0x200221acd3d0fd9 0x304222bc7c3038a) (w 0x357446085211716 0x71422b84ad05be 0x8cc06544bb80c2 0x149e20c8d008197)))) (q (q (q (w 0x1ab42908b8b0ff9 0x163c3bc45779182 0x2a4464882350aaa 0x2e2c58687fd03da) (w 0x1adc50c852110fe 0x185430d88c10aee 0x1fa43428d5d00c2 0x12ec22b84ad05be)) (q (w 0x2fba22bc1c500c2 0x2fc55480430d4a 0x14b2021c9150186 0x17fc58644818902) (w 0x7b40fb887f17f2 0x12ec1a88a908977 0x1d413b87e90086 0x18416c82ed165a))) (w 0x21c1bf1aba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,1805962143481282566),(7,20106601902529836385319151595296096281),(12,46),(13,1753174),(14,14563565622),(15,9298127369542132793377),(16,986406526094942232),(17,1085494518286508233),(20,15436406927),(21,118761685377159),(22,75264524574524632911257745),(23,9187564043225642893426),(26,55616823422429918951276679),(30,954875282531164297),(33,5050852368094895816594112859349022),(34,1139532212295966750),(35,120410952581174),(42,10537328779),(44,968360241816330386),(45,66499000275189672045895722),(47,14698537099),(48,442401),(49,9187564034427402395801),(50,72844606683779739640062098),(51,1085480220675416200),(52,990912328974418034),(55,113813211979915),(56,8892389108201450373277),(60,7563957798873827778696),(62,139104395960353),(63,1139532212229529633),(67,596752388493792801547799994482),(68,995415378846400626),(71,3800385095994014294027),(77,517963990832963606),(78,9150512885651294593079),(81,13825605775),(82,14362542231),(88,63473070155292609173970966),(93,2332742053813671624023010051375133),(94,60150553536432805996773516),(99,11585073224685896048666),(100,2028466292050751296188323660554265),(101,16616546738238034447419776886573776902),(105,2312449737668424247267662166745110),(106,6125881982252308332617481857671215),(107,26599578134303431016497166),(108,563016481592770593),(109,8117414157133615882380),(110,1450038),(117,1121528814206009575),(118,579422739617679909790434885779),(120,856725237389638849465598566430),(121,1612355193964929062),(125,75263159357832243644145800),(128,614088687900872197106937569428),(129,954879131560116373),(130,139104396075169),(132,134705007009907),(133,14362542103),(134,4612231017210124361753),(136,50033617788953),(137,247614607435160831459525386265),(140,11437373171306787553299),(147,8670960626972396986483),(148,113643491678315715204800535),(149,1540278906819895321),(156,8855491110952751022102),(158,3122240456195116056904715727660354541403062278),(160,886430053425704782943010357286),(168,534850550051423518200377278598),(172,113813212414067),(174,119857236664347),(176,1080990918591987856),(178,71032472089717540651261975),(189,990912328102019210),(190,66498963705985443386523794),(191,8671010167668145250461),(192,131952201113630),(196,58828838625327),(198,420),(199,132504641470601),(200,65288488220254285113467015),(203,3813551096499689358700880822673548),(204,6973661979718022447240),(207,121508719665298),(213,307045703955184262902748741664),(215,168799163937384777097687824325432559525916),(219,1288047087694594070),(220,1288047087694594062),(221,1288047087694561294),(222,85214298890262),(224,86441553765684210439544854),(228,8080619772916675043462),(230,8486470658337264525426),(239,75263233144817881511747599),(241,14905419600110310195234),(248,36391997917437251886676763812888502310),(249,34758794277445106609111062),(252,111611974123661),(253,1135039612953886923),(254,2535600816705977789725482202652727),(255,10847144907794660253702),(256,8892371093253319426201),(258,76473745564587181741637746),(262,12618090910408166268998),(264,132506923425997),(265,37783175023969513712836634),(267,103365301502086),(268,1121523315238363340),(270,66196068168295132548989075),(271,62478746148992522211933150871177199670),(273,1121528812863586485),(276,130306356633800),(283,381),(284,14905446625006609326090),(289,114859537981668596111482906),(292,11437499272096353927190),(293,247616118444861385610975330310),(294,1085470876638576673),(295,9187564043225576104141),(296,65288340659811394471993479),(298,70730241089747271422132338),(301,1040450275071164439),(303,13209008299988686266406),(312,4169428061659701960721),(313,14020088509751536082989),(316,10551947481160811274251),(317,8892109852585470599310),(319,1085494517279801510),(320,563012083009683516),(322,8154442784609829765234),(328,3247018813573319352342),(329,1117010360835227670),(330,136353803870266),(331,11289920815357093109778),(332,99517816004722),(334,136905372811495),(335,9335174026259189825650),(336,12013682803),(339,9150287690829002579996),(343,9335133450977226792991),(344,127243722429311588778786836),(347,12987624804168170209310),(348,12765561280205808680975),(349,139102986379445),(350,91277847249875045982674961),(357,66526627758105),(358,18136064199188913963876374),(361,623996741244112777222528704536),(368,932353976664580118),(372,1139547609419391129),(376,75263159303789047847223432),(378,355810211233259546),(384,1917043),(385,119857236893723),(387,3813563557349565451057300626683036591835922438),(398,2332729671694228797331117286088726),(399,76472675437228434505498769),(402,71946777681972486200700469567958466566),(408,307044495029306095980255969332),(409,8523328116583991533599),(410,1414163272303001611),(411,17044175241230),(412,101716369670297),(413,1805998431794724936),(416,972895731307430002),(421,104579721240502737086144538),(423,2028466292051599846406918072688663),(425,118210990121095),(426,138849496507191171376971297960972481839114),(431,131951059927073),(436,413),(440,108816532174566936610668582),(448,981870486713802783),(449,66800678634040638034854036),(450,3367566349224437967156998745190006599064936458),(451,14161666199),(453,247723820377620494),(456,104576031409769848825667615),(457,1062969371444092958),(459,563016481592795165),(460,12175328513094859710474),(461,12175328519691929477130),(464,8701777669857249412808072690393111),(470,16926990841650492131721238),(471,131951865233441),(472,1711498158918041660),(473,128657693171867),(474,9335110967620351402099),(475,1837523629521952844),(476,7181254698),(479,10551749296938616569873),(480,117270269065095413030780960),(482,9187464955233519714418),(486,134698563764284),(489,34758794277445106273533967),(491,1040451924674600975),(493,69521241478653300758921350),(504,164713282785576419195440857789105092943895),(514,1139542662825025650),(515,846773498512933017),(516,986403780538114202),(518,118211795902578),(519,118211795427475),(520,120410819158130),(522,129207314800733),(523,120410953375858),(525,118211661160562),(526,120410684416114),(527,12765561280205473407007),(528,7896156836882275721362),(529,1085497818096500936),(530,981901281160478835),(531,8117274542246364086412),(533,86446829827249105673650198),(537,9187564045425672847533),(538,10469457953),(545,14020088512500852293692),(547,1414234190802993194),(550,8634116677871190270156),(552,1540279456911474758),(553,1540279456911474710),(554,1540279456911376406),(555,1117010915288686617),(556,977399330801049742),(557,104581381537549060007411743),(558,581898015048859899945064489075),(559,119856968712225),(561,7933045819780329840787),(563,1837523629790265373),(572,8486484137797715615766),(574,10551803340134145040398),(576,136903627808882),(581,981863889644036127),(583,132506720845840),(584,1139543212648005749),(585,9298240005712707444752),(586,6937391256114866212516770131591240),(587,109417084915129657179357226),(590,131952201146398),(591,122115158889637388298321959),(592,104580126825650490355998736),(593,1558296054712582170),(594,43432857034778),(595,9334899244551123501081),(596,121510397894811),(597,8855364958479628582934),(598,136349643120670),(604,121502142447642),(608,563012631691485213),(614,307039356319764441765379637276),(615,9150688563978101489821),(617,164715609117140443418213485426012663791638),(620,108208010949533258513596454),(622,2973983),(623,1787947744971800582),(624,136905640812658),(625,986407080079573106),(627,68727262109756),(628,544759208005242478348265988236),(629,139104664068210),(630,1288061931101593622),(631,1139547609016713330),(632,12765628834750780792858),(633,1823976541990764550),(634,463918595677020207),(635,26296202859679909463449614),(636,355810211233259542),(637,1841990940500246534),(641,193520221224992),(642,134154512908402),(644,1824012830304206920),(645,1117027411990839411),(650,1747451636638908488),(658,129206173704365),(659,8670956121173276205203),(660,1837523629186318408),(663,8670956121169920614514),(664,247605841542286926641138581510),(665,14942074387581001416719),(667,1751918947952836614),(668,1769933346462318598),(671,36272091640008665385730100),(673,309519165997517732022256468002),(678,14942272545964605792262),(681,103366442352694),(684,563012083009413167),(689,1139527816330846322),(690,50583642456090),(692,309521584144435491191459741730),(693,287),(694,14020088496555383291949),(695,113812943519879),(696,15089702383366206349318),(697,11585037196439035723823),(699,5350100773561436667934),(700,16443400306),(701,33853944816845430664527916),(702,139104933027954),(703,1824026575273435208),(704,16980517037),(707,411077715827796721407849408258558233034758),(708,9335174000970690699378),(710,1837537374155546696),(713,1657386792527921200),(714,2535548806298001085418097323819039),(715,14351814606019314769930),(720,13873037007704923471928),(726,1693419988130136120),(727,1693419987324829752),(728,14351832620417824284678),(729,1693419988130267224),(730,1693419988130267192),(734,30225322453892447301099559),(736,7707625169460437423101979533148232),(739,34456525915544701768908806),(740,13724936101522781667380),(741,1711436585663037532),(742,1711436585126035516),(743,136905641074802),(744,1711436585663037500),(745,1711436585662906428),(746,17594266599438),(748,14942272559708702466054),(749,6641602573642545373324),(750,986406529451376754),(752,1139547060938580083),(753,6174736416),(754,1135041810433212531),(760,30790016974870),(761,1139547610761887858),(763,396364600662482975),(764,3689758674745876013085),(765,66528238829624),(766,931039717331005828323848421448),(772,136904768684193),(778,432),(779,416),(780,428),(782,931043344219167655751412547668),(783,17594266632214),(784,123323420671525002253295648),(785,52174227224088951577941800193437548550),(786,940939013525403965817992208413),(787,76171514199764863985320051),(790,1747451637243011144),(791,8523377665534265466995),(792,563016481593196636),(793,563013732679901244),(794,986407080079966322),(795,86441553675610017862246425),(796,132506654769324),(797,579422437386274564424498511987),(798,2535566149850188328264132368547871),(800,69823509831548701609443443),(802,14315123789751604543522),(804,131951059279889),(805,15089887040847405711394),(806,1139532216457625633),(808,3514655),(809,3547451),(810,3121523),(813,9335174018015335997554),(814,14499591230488700059682),(818,3449113),(819,3514649),(825,3383583),(829,12617969311018801094687),(833,14647165183078376472610),(834,10201022497),(835,139104396075184),(836,3187015),(838,1139547609419415666),(839,1040450275608019079),(842,75264155662188648540119154),(844,8458391237142673787398800298926106),(845,1053962164874338334),(846,3547439),(853,3318091),(854,544997684231733304),(856,104576326557677773400432651),(857,9335169526510537777267),(859,3547447),(861,9335038899576925937778),(864,481917599077490714),(865,1139539363350544552),(867,117269494126184688160931874),(870,86441553765684210439553055),(872,10551929453568162258970),(873,65590129361330985631858828),(876,1135026961186545691),(877,990912325082046578),(880,68725584363552),(881,1058466323519627468),(883,9150553451042148909079),(884,9298276019114752237646),(887,3514703),(888,3187027),(890,9335038901779036323954),(892,2332704912893443004169322554933270),(895,1135041810500395123),(896,3514711),(898,1139547609687629938),(899,5838848023),(901,1058472370632253645),(902,3514715),(904,522480784196984887),(905,7785570386),(907,309521584070553912365539541018),(908,3514721),(909,35063091916325800731099158),(911,986407080079450226),(912,1139547610761625714),(913,1135044010798555251),(918,1058472920522350799),(921,129206508986507),(923,9335174027361318928498),(924,563016481593032760),(927,118211593576471),(928,9297861641219789971484),(930,53801811172330366824841242),(932,12618505302596779696150),(933,10551803340134145040406),(934,1049459124130234482),(935,3416435),(936,986406526230118514),(937,481918149437308975),(938,1139547609687883890),(941,61479310120983581664321861974965420066),(944,72844274448711835198390328),(946,132505983885488),(951,1040449725315375251),(952,26296202859679909463449626),(954,1139543212648243404),(957,53199119357155448965939336),(958,3394610784961363705887),(959,1058464123824783505),(962,10470162465),(965,139102986346610),(976,199027510304810),(978,10470228001),(981,126035128894303908177338399),(986,8195009592078595277545054084071458),(997,1139540460714762354),(1008,65289410557456870878118033),(1026,12685041810),(1030,206716307021912),(1034,463901001410535438),(1035,12322780866295170981919),(1039,32989308600346),(1041,1085495068377948360),(1042,131957100494954),(1043,10551947470165694996494),(1044,1121523315305160857),(1046,10551929453568162258958),(1047,282280555275775397087943393298),(1048,792717656788664456),(1049,136904701575337),(1050,16926990787607296603275286),(1054,136905372278929),(1074,6107537434),(1075,517946946456313882),(1076,1080992561818869790),(1079,64987289796530653948436616),(1080,846853145309220564801958363154),(1081,1139547609688113266),(1087,126454038577185),(1090,981902372550991895),(1091,1666451723256750181),(1092,128102769434758),(1094,8080367507011749019670),(1095,465525055382620084644889773984579441475590),(1096,76171477301709337948520504),(1097,9150688560678224183411),(1107,3357703783266283421725),(1108,139104395567219),(1112,409860003831472142),(1116,111611974221965),(1119,9187460449436949430387),(1120,66527433523256),(1122,14020088505352482938909),(1123,7600761145750876053526),(1125,1139528917520367730),(1126,517946396431958042),(1128,517964540790104090),(1129,113812742209670),(1131,846853145309220565352855535686),(1132,75264155635162102235725938),(1133,94017909022854),(1134,3449209),(1135,119311441690777),(1136,13872496542763753201752),(1137,1035947767907999771),(1138,262473514573395310948597170186),(1140,409860003831472150),(1141,1950088878576943126),(1142,1067473522573025395),(1143,544999334170386520),(1144,132506990280809),(1146,16107307038),(1148,3481959),(1149,8043748803866770071667),(1150,8670956116770867437683),(1151,846849518089030855946956030024),(1152,1058466873409683663),(1153,129207314800711),(1154,127008023109834),(1157,13892804747),(1159,129206509478030),(1160,136354006221005),(1161,3547423),(1162,118211392708743),(1163,11142297321521979711530),(1164,73753072219680453824766066),(1166,463901001343385614),(1167,8634067138824910782578),(1168,990912328974811250),(1170,69823546729544850863652978),(1171,11142315338119512449038),(1172,1360145914559447054),(1173,7637848342013284106256),(1175,14020088512500382261301),(1177,12416606354),(1180,1121523864993988761),(1181,136905372278899),(1182,103914385932346),(1184,1121530463808848073),(1185,68727262249052),(1186,103914385932318),(1187,3449143),(1189,120407060603014),(1190,10552519480644684996622),(1192,3416379),(1194,707150362641645626),(1195,563016481593065532),(1196,1139531116141191322),(1197,284752505349182113926925770781),(1198,113253321924623),(1199,284752808613717738307371589654),(1200,11142887389280432676878),(1201,3449175),(1203,1139547610493419634),(1207,4612095893826194112543),(1208,136903694655602),(1209,139103053766856),(1210,136353803870262),(1212,3416445),(1214,1121530462063755417),(1215,297135834677144667480610062360),(1218,3416411),(1219,196819494051881),(1220,127008023109774),(1221,118211393167502),(1222,1612345293997727751),(1223,136904768397426),(1225,486447589735653418),(1226,139104395829424),(1227,626464157144917877768517271705),(1229,1585333595462623264),(1230,13208413754460270542886),(1231,986401031893262490),(1233,48384350666774),(1234,1135043461982658675),(1235,126454307012635),(1236,28455182449),(1237,63779392602162),(1238,132505715417264),(1239,1139531116543623282),(1240,1139547609687761010),(1241,1139543208419590174),(1242,11437373169657520209951),(1243,127007485706375),(1244,16174678121),(1245,94905289007684416478355482),(1246,136351858401432),(1247,3449203),(1248,16174678125),(1249,118211392684167),(1250,8080646800016091431062),(1251,1035947767102824487),(1252,544999332492271641),(1253,1139547609419292786),(1256,83568722632727),(1258,1693419988129865753),(1259,1135043453391888414),(1260,11142315338119445266446),(1262,65288783476248604570755208),(1263,455612715245090992391564951686),(1264,13651153631026661179442),(1265,16107815056),(1266,702611573675876394),(1267,1139531116678127770),(1268,138548935098401),(1269,1612345296145539119),(1270,481918149437284378),(1271,231454983217202),(1272,129207314800782),(1273,138553096110173),(1274,196825936879654),(1275,1040449725651321031),(1276,203423812050994),(1277,139102985822269),(1278,118211594018951),(1279,9335151499467107565724),(1281,1080943079298834479),(1283,1139531116342493384),(1284,12987070844371237863453),(1285,968391028141899890),(1287,111829918476942290041921591),(1289,6980165670),(1290,1540278906014588953),(1291,977399330532155534),(1293,139104060407989),(1294,11585073225236054728730),(1295,3416427),(1298,127007486189710),(1299,1139539912234213546),(1301,132506990731465),(1303,1117012560395837527),(1304,1058466323049865370),(1305,13356496611056107773982),(1307,981870486579789856),(1308,517946396499173398),(1309,3449191),(1310,136349106503713),(1311,128653330300961),(1312,118211594494102),(1313,247614002861602096447494873094),(1314,9002839832431151603742),(1315,1117025214578606280),(1317,4243233054552609906714),(1318,7748434218219788238904),(1319,120410617782426),(1325,968389382498762887),(1327,12470525977662262501394),(1329,127007485730951),(1330,4612199478816714219551),(1331,129207314800775),(1332,86446239531406310368337942),(1334,129207314800838),(1335,9664602166),(1336,136905573990569),(1339,1035941169831927838),(1340,8117414155484147122321),(1344,86441110935733452277014553),(1346,136354006147224),(1347,68725584314442),(1348,8634067138824709456076),(1352,11437499272096421175334),(1354,1630371792169033802),(1355,136904768585881),(1356,7932933201199121899654),(1357,136905372786864),(1359,2028466291749516060052333485178886),(1364,60452784991338113027678348),(1365,1040449725517127830),(1366,1558314196654440474),(1369,121509928083591),(1372,1135026962529230864),(1373,1121528814138458288),(1374,9298276025714170134558),(1376,1612355194636263494),(1377,129207382008015),(1381,86446239810629487265308694),(1382,68725382578205),(1383,136903694917813),(1384,1053962173465329862),(1387,108861315211279),(1388,55616491349509745386070151),(1389,1884275),(1391,16107814966),(1394,13651153627727723470898),(1398,138553095594014),(1399,1121530461929537689),(1402,16107307062),(1404,118761685926023),(1406,139104396075153),(1412,13892698187),(1414,1044962121573064870),(1416,1058466873409683661),(1417,132506587627693),(1423,1139531665762771132),(1428,2028471242300489109506482273075206),(1430,16711622828),(1431,132506923172013),(1432,11142090152090762821673),(1433,1139531116543705242),(1434,62569475050789542951002254),(1435,64986551913254707258335368),(1438,12684951709),(1440,8596975459854200217740),(1441,10551893420373029634070),(1445,6936804533563976482933),(1447,101716906573977),(1450,1585335794418778144),(1451,12416549017),(1452,544757697290793403921059741836),(1453,16980582641),(1454,777492843671939859775008243771),(1458,16980091048),(1459,1040451924674601102),(1460,932356187030143111),(1461,136905574121644),(1462,139104060407965),(1464,91276150149420264703877134),(1466,139103053611165),(1470,16175169681),(1471,9150666052579047956630),(1475,1135039612953878729),(1476,118761684885527),(1477,16175136913),(1478,16174424169),(1479,113253590360079),(1481,1080943078694838302),(1482,1666466566462398514),(1483,66799645508284469707153544),(1484,932356183943151750),(1485,1058466873409249419),(1489,128106997817486),(1490,11585118260682304167978),(1491,1121528813870317752),(1493,1040450824827379878),(1494,132506990739601),(1495,120960977158219),(1497,534854176828936409132123234440),(1499,121510733349021),(1501,1121523315238314134),(1502,136901546647641),(1504,132506923630797),(1505,1121528814004502732),(1507,136903762043084),(1508,136903761952921),(1510,113259361722383),(1512,136904768684185),(1513,131954952503438),(1514,1558295503815794717),(1515,120410281820243),(1516,136905372663977),(1520,1139539913106366621),(1521,1085495068377850032),(1522,1139547611365474472),(1524,7563957791726800871560),(1525,13825351710),(1526,1040451924875927757),(1527,113809252556943),(1529,131956832059494),(1530,113260167282715),(1532,127008090284239),(1534,130306826453197),(1535,990912328638890130),(1536,118211594469399),(1537,103365435662481),(1538,118761685901447),(1541,139104597401773),(1542,1139547611365736648),(1543,986399382491603098),(1544,16107814942),(1546,1080983764852793371),(1548,127007486197961),(1552,13825351738),(1553,16175128745),(1554,65289410570967669760229511),(1556,11275657359),(1557,13893156879),(1559,121510599155912),(1561,131956026753114),(1562,2332724718724998253256490438705158),(1564,66497856833787026402918545),(1566,128646484713515),(1567,113259899133976),(1570,9150553451042148909206),(1573,932325396946477194),(1574,13577348635934797389872),(1575,981868287690530839),(1576,7969898747490334834833),(1580,119860592492571),(1581,9664323614),(1584,119857170497679),(1585,8855473062466562695215),(1586,1117024664621359272),(1587,1630362445917151279),(1588,7637672708777528352904),(1589,8892398125847945208020),(1590,11326751249810657181730),(1594,132503836164269),(1595,963883580156223566),(1598,1053959970750283865),(1600,131951596527640),(1601,1135043461982658740),(1603,16174710961),(1604,129208119345182),(1607,55919313131750608111542412),(1608,127001244287006),(1609,896308694488260742),(1610,11437499272096421175318),(1613,1035941169227751463),(1617,1135026966689980494),(1618,544755279439118145865691332752),(1621,85768014356507),(1623,1630433370859986986),(1631,103365905481785),(1633,1121528812595151024),(1640,5111707026057354508643886771110033),(1641,14631002247),(1642,846776247560437913),(1643,13356005721448724783151),(1646,119850391560219),(1647,9335174031760170655916),(1650,129207314800655),(1651,1612345848115945519),(1652,13208413754460270420015),(1654,66498483964537087903039633),(1655,1121530463808970936),(1657,66196547657538609962229900),(1661,136905372786797),(1662,103915929796765),(1663,132506654941360),(1665,76472675473257231524511897),(1667,1558295504352665629),(1670,132506654679185),(1673,91277847448039477437923375),(1674,11437526291494759424041),(1680,70126183868681498328629382),(1682,136355549880457),(1683,16107814970),(1684,13651108578535833821239),(1685,1135035763588415581),(1687,91882384153824787821821968),(1689,1630433364417142831),(1690,15772475506),(1695,1139547608681250930),(1697,79168729784351),(1700,62266173684723012628201606),(1702,10552672585443788980238),(1703,56825306493165181198278796),(1705,1139543212648358057),(1708,1117012562408628251),(1709,1135020366264770638),(1710,10201727009),(1711,10847144912193310744582),(1712,101166680875153),(1714,10552672637123050078222),(1715,72846414748459278966317201),(1723,72846414689906435691167920),(1724,828759099735015581),(1726,128656685801578),(1728,1630361893946744879),(1730,117657945448506),(1731,1139531116342124698),(1732,203417369329699),(1735,8080597252170094690443),(1741,13356005721448724906026),(1746,12765561280206010277919),(1752,777473497390351719200727482394),(1760,16174424173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2253289 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fc1b081590431 0x4c416b415983ee 0x1adc098c28f1522 0xec20acc1590c2a) (w 0x1574182894515da 0xcbc293839f144e 0x20544ec826b0ff6 0x1bc0408bef0476)) (q (w 0x1db43fc8d61166a 0x1be30a869d06d2 0x7ac2e785470685 0x2f1c4b886050c0e) (w 0xa6427085048477 0x1fe40fb806e8533 0x30c5a0821b161a 0x106c14c81eb04fa))) (q (q (w 0x8ec03b8b3517de 0x10c6b087e902b2 0x6fc6ae87a50d0a 0x10e22b81c500c2) (w 0x10c59e824d1821 0x115c0e28b2d0f4a 0x1adc0fb813080df 0x18439186150ff2)) (q (w 0x1ff42c785d082b3 0x14843018bc10b6e 0x20544ec87fb0a2e 0x185434e83690eda) (w 0x86e0fb818d1476 0x1ff430185b70c65 0x21fc54d853d1922 0x6fc05f80810436)))) (q (q (q (w 0x8ec3d28d5d00ee 0xc1418d894502b2 0x2cb4037827d065e 0x1e943f4868500c2) (w 0x7140df84571aba 0x14bc38f8d4880df 0x1a5426a8507178e 0x5662408b590112)) (q (w 0x7dc43f8bbb1551 0x185408386b70262 0x358416c81591472 0x79418b807504ee) (w 0x1a143f4806f03d2 0x115c0218d5d0f4a 0x10e03081bf038a 0x1a7418482330709))) (q (q (w 0x7cc30a8867119a 0x1efa037c061035e 0x292c3de806f165e 0x9dc00c87af02de) (w 0x1ea43dc8061047a 0x9320f2c1830f6e 0x24ec0f582e70626 0x1bc18688668437)) (q (w 0xcba037c061035e 0x1ba11dc27d05da 0x1efc00c87af02de 0x1ee40f2821b0533) (w 0x1e9c6ae87b70f52 0x15643de41e58306 0x1f143df854b1a6a 0x1ebc2c4824d090a))))) (q (q (q (q (w 0xb9c189898f12e2 0x843d281e503ce 0x1f1210dc0190086 0xc1418d87af14ca) (w 0x86c0f5823b05cf 0x1e9c6ae87b7037e 0x10c01087a503ca 0x2a6408383368437)) (q (w 0x245405f80c30102 0x35843d7816f02b2 0x7a418b807504ee 0x1edc0df81e50436) (w 0x1e9c3d28d5d0042 0x26f46b041598086 0x9f4173832e83cb 0x10b42b2421b8f6e))) (q (q (w 0x5c52181b111c2 0x140427f83e707d6 0x148c28c881501e6 0x28ec1b4875f03ee) (w 0x2a1422640f3831a 0x1eec61f8d3517f2 0x1edc3dc844b01e6 0x1efc197801904d6)) (q (w 0x86c0f58313049a 0x843d380610f86 0x35740ac81e5037e 0x3112079c0430f4a) (w 0x70431481070af2 0x158c3db87b30112 0x7063d7831b0032 0x20420d86e7066d)))) (q (q (q (w 0x89463480c10016 0x14141fa85648437 0xafc15d82b3096e 0x70448a821b05e6) (w 0x5bc19486190ca2 0x6fc18d85630f5e 0x1e946ae80210f6e 0x3cc02181590f4e)) (q (w 0xafc15985048383 0x1efc67487ba8437 0x7ac1138b8b161a 0xfd452d82170436) (w 0x1ebc20f8da50712 0x35743d281e50f4e 0x7043e284bd01e6 0x1c3400c80210f6e))) (q (q (w 0x6fc0c68a3b0c32 0x18402181590f86 0x1ecc28082d283cb 0x840e0815903ca) (w 0x3ce07983230086 0x5bc14784bd0e2d 0xc1418d87af0f8a 0x79603780188383)) (q (w 0x1ea43dc824d0531 0x1e943d381c10306 0x1ee40f241c180c2 0x3cc3d281830f52) (w 0x1e9c01087b702de 0x16e43b041e58086 0x1ef434387c5097a 0x1efc14180191496)))))) (q (q (q (q (q (w 0x1e9c6ae816f03ca 0x3cc0e082d900c2 0x843db81590f86 0x1912010c6850086) (w 0x8cc2d385370a22 0x10e0ed828f045e 0x207c11782330a61 0x3ce30a865305fe)) (q (w 0x19120acc8eb0c29 0x1bc2ca85b1045e 0x70603081af051e 0x7963f282a70fbd) (w 0x86e0f98b8f066d 0xcda112c0550015 0x66c27442278b2e 0x52c0c98153033e))) (q (q (w 0xe41758b3700b2 0x6fc010827d1806 0x5f40a180c0833f 0xc7c0f54299865e) (w 0xd5c05342a781ee 0x6a403b806b0686 0x4ec0158c6108d2 0x5f414c80ff028e)) (q (w 0xc6c19782e5054e 0x6b40a3802a814f 0x2cf2015c0750016 0x67c0f5413b833e) (w 0x6fc09d832f05ca 0x2edc01542a78042 0x2c01983530ef6 0xac0bc81968057)))) (q (q (q (w 0xcbc01082a700ea 0x3142015c1bf0276 0x48c07b821d090e 0x6fc010813b0056) (w 0x3a40a484648057 0x7ac03a8d4f0186 0x2f209dc12301ee 0x2dd403b8cd118c2)) (q (w 0x11a43f084390686 0x2fa205ec17d08ca 0x2f605e88df0292 0xa646308c3903d5) (w 0x4ec05e8143172e 0x4ec02c832f05ca 0x6fc010832f05ca 0x67c59e802b033e))) (q (q (w 0x2f60928ad88057 0x39c16389a50509 0x87406d81a309b6 0x2d405b848911be) (w 0x48c59b814f0076 0x242c044413b81fa 0xa844d282c68287 0x121c0bc8b750286)) (q (w 0x53c0d181ad0912 0x4ec005805500d6 0x7ac17280fd017a 0x9dc0cf81bf0042) (w 0xae0cf8b3d0056 0x1e646f814900f1 0x2c09f806d0185 0x17ea036caf908ca))))) (q (q (q (q (w 0xb6428285b70a02 0x1ce439f8c94817b 0x2f649980bc8277 0x34542e2811b0195) (w 0xa1c2fd80b10b2a 0x179c232850508da 0x2f4062840f0246 0xb6411e80610276)) (q (w 0x6fc13b832f05de 0x185435b860b0042 0x4ee3a087108197 0x4ec20b845b0701) (w 0x186438680cb07ea 0x1f643e480610c16 0x9dc19782ef0fc6 0x7ac0df87cf0032))) (q (q (w 0x70c01580211806 0x16dc27e85fa8197 0xe044ff815d0aca 0x4ee1fa8417081a) (w 0x4ec232812300d9 0x1f942c08079055e 0xbbc3f182d90196 0x7ac0df8277065e)) (q (w 0x70c01580211806 0x1fd423681f080db 0x1fe40fb84c10d5a 0x36418782811922) (w 0x41c16a40cb8996 0x2ffa06cc1f70282 0x138c1ae812312e6 0x1fd209dc4170c6a)))) (q (q (q (w 0x1fc409d869b17aa 0x3643fc8c8917f2 0x63438686b71476 0x4ee3e386190c2a) (w 0x17c431481071125 0x1e409d828f00fe 0x1f1c16c80cb13d2 0xcbc177880100c2)) (q (w 0x6fc21a801904ee 0xac0108c0303d6 0x24642cc407980da 0x157c2db8b13017a) (w 0x1fd446285d3082e 0xe5c1b484c10eda 0x16044f484cb061e 0x200421a80790ffa))) (q (q (w 0xcbc177806d0f8e 0x6fc60181eb04ee 0xc8c036c02b0042 0x110c32a85a680f3) (w 0x118205ec80113ae 0x2f444be851d0bca 0xa3c56d80bd0912 0x39c0918750817b)) (q (w 0x105c2db8505100a 0x13043b687f50ba6 0x2f409dc30506d2 0xc644f484350996) (w 0x1b4182802100c2 0x2f603c802b0f8e 0x201209fc4891395 0x2ecc0aa88cb01f2))))))) (q (q (q (q (q (q (w 0x50e5bf8d208283 0x22e45f789050246 0x304441889150182 0x26540cbc03904fa) (w 0xe409f814111be 0x6fc0f5827d0642 0x1e405e806d0056 0x65c0f5419f8042)) (q (w 0x1e405e802b037e 0x354c56d41978042 0x29c42eb8bb283e3 0x1fec0f881970912) (w 0x1fa40cf828f0ea6 0x7ac01c8321086a 0x1840df8079017a 0x1b4182802b0042))) (q (q (w 0x1e4157832080f3 0x10d205ec02b00da 0x2ffc0ae8a3f1496 0x2ecc0aa80f9087a) (w 0x1fc4ca81f111be 0xbac05e80190642 0x6fc0f5827d0072 0x1b4015802100c2)) (q (w 0x18f400c40bd80f2 0x10d43e487d9051e 0x65e51f80610386 0x2f412b82770b35) (w 0x2ffc0ae419f80da 0x1794084806f081e 0xbbc4be80190dfe 0x1f243ec81e50fbe)))) (q (q (q (w 0xac01081c3086a 0x1b405e831900f2 0xa406040bd833e 0x1182014c5490456) (w 0x148c1a287e30912 0xe0420b85170a36 0x185c0fb88f90f56 0x34d43ed80191352)) (q (w 0x70c3ef802100c2 0x12dc5ae89f28213 0x185414086330ca6 0xc644f48109147e) (w 0x70c3ef8435060a 0x1aec4ac82548213 0x28fc4f6815702ba 0x121c46f80291a6a))) (q (q (w 0xbac0a0813f0032 0x7ac190827d0072 0x840df84350212 0x1e403683050056) (w 0x31d40364029817a 0x50203cc0290506 0xe4175899511be 0xa0c03c81eb0642)) (q (w 0x6fc03680bd0052 0x1732014c02b0042 0x166c036c55f046e 0x1e6282841713e6) (w 0x1f1c40084cb0c61 0x157c0808c6b032e 0x25f403c859b0b3a 0xb0c16082b513d2))))) (q (q (q (q (w 0xc5401581e7060a 0x841728283065e 0x112203cc029037e 0x2f625b89f30816) (w 0x2f42cd806d13d1 0xb0c16080790906 0xa0c1978305062a 0xa4172802b037e)) (q (w 0x1eac1c0406d8042 0x7942828617082e 0x1e64f481c3086a 0x200426583970275) (w 0x8403c87c70fda 0xad44be89e9060a 0xcbc03cc3150586 0xa4172802b037e))) (q (q (w 0x1e205ec06d0042 0x1b4010802905ca 0x33a43ed40798056 0x156451d8a3f1a6a) (w 0x4060f287e3031a 0x1b41d7806112fa 0xb940e184350032 0xac4f480210052)) (q (w 0xebc08080608213 0x4064f481c3086a 0x55c0ae8bd70685 0xa3c037803b1356) (w 0x122456784e102aa 0x4242db82c50202 0x6403683af00c2 0x70c3ec87c9086a)))) (q (q (q (w 0x8401482e50056 0x1cb43e9406f837e 0x1d1c62683e70fb6 0x157c46f87e306d2) (w 0x1f2c20283c712fa 0x1bc157878b09d6 0xa417281c300f2 0x1b41d7826b0042)) (q (w 0x150a037c0bd0056 0x170c06582dd07de 0xda43b685cd0ba6 0x132c18787e71002) (w 0x1e41e6897c80f3 0xa8c030830f0996 0xba203cc02105ca 0x16dc2d340cb8912))) (q (q (w 0x184147807f0c52 0x322462687f88203 0xc543e584050abe 0x1d1c4df81010213) (w 0x32c4008369031a 0x1fb403c89e9062a 0x9ac00c806f0f8e 0xebc0108029017a)) (q (w 0x89a014c02b00da 0x7bc0fa86450b62 0x9941338233045e 0x1e3c015c6150d3a) (w 0x1b60e387970f12 0x3142d382a11695 0x7d42de86450a6e 0x8cc1178c9103de)))))) (q (q (q (q (q (w 0x26fc132892704ce 0x1fe430a818d0d3a 0x1b43fb87e70fda 0x1b61518061102a) (w 0x3014037c1230449 0x1e607e82e5029e 0x1e450b89c313bd 0x6407e8081179a)) (q (w 0x6403682e503ce 0xc4c197826b01fa 0x8417280290f0a 0xd40f5406d837e) (w 0x8201ac12516ae 0x1be014878500de 0xbac0a58221065d 0x21bc649846280f3))) (q (q (w 0x3a403c81eb00f6 0x15c669806f0016 0x840df81a7035a 0x15e03680290f0a) (w 0x7e41e5859f17a5 0x219c6a18aec80f3 0x39c28280bd92ae 0x1e40d2815701d2)) (q (w 0x122446f8c83147a 0x2841758221029e 0x1840048b3d003e 0x2224037831b060a) (w 0x1e1402b8317006a 0x6fc010806d0052 0x2bb405e874480f3 0xc6c18289450fea)))) (q (q (q (w 0x1eaa05ec0610f0a 0x1e3c3d1879510ce 0x55c30b80bd038e 0x237c51e8073034a) (w 0x20145ab814f0912 0xc1403080790016 0xc5c01a806f0636 0x1b4014878500ae)) (q (w 0x52a039c1bf0042 0xd403780730646 0x840df8057062e 0x15e03680290f0a) (w 0x303a039c94b0f09 0xfc039842703f2 0x1bc19189df0296 0x840df8317006a))) (q (q (w 0x15c03680290f0a 0x944e28342807f 0x1ec46f814d006e 0x6b40398125006a) (w 0x6fc02b803f034e 0x1b401487850042 0x121c0928c24807f 0x1ce1bf846880af)) (q (w 0x121c02b806f029a 0x1e1401081bf176e 0x1ca03cc03f0052 0x3544b04073890e) (w 0x20446d80a10aba 0x1a744f183dd120a 0x641e38be30c2a 0x8840a78383185e))))) (q (q (q (q (w 0x2224039804105d6 0xfc0148021037e 0x30bc5cc407380de 0x237c1e481a3090e) (w 0xc8c3c2803f029a 0xa403780730296 0x1ba203dc1bf0042 0x2242fd889107ce)) (q (w 0xb6403c859f00f6 0xf1c2438b7508da 0x53446f82ef147a 0x1cc0a58785007e) (w 0x8401481bf00de 0x1ec2cd8c6480f7 0xf1c0a582ef05d6 0x6fc039814d11be))) (q (q (w 0xca401f802100de 0x6fc03780730296 0x334c0d140738042 0xd418b807904a6) (w 0xa43c281bf00da 0x11a203dc02100e6 0x4941b18ab311be 0x1cc01f89e3017b)) (q (w 0x16e43b080290042 0xbbc51e80bd0112 0x7c03d832f05b2 0xd402b831716ea) (w 0x1e40398005024a 0x840df803f096e 0x1603680290f0a 0x321c1b4875f0b41)))) (q (q (q (w 0x71c55c401f80da 0xa6c282841715da 0x1e14010800501ee 0xd6305806d0052) (w 0x2c4c234858313ed 0xbac032814703d6 0x157c2e68305065e 0x3fc1b4876d0b36)) (q (w 0x1407b81bf190e 0x1b401487850042 0x7c01ac5b9006a 0x1407f860b0bce) (w 0x17a401487850042 0x179c01a401f80da 0x17a4010800501fe 0xa43c2806d0c16))) (q (q (w 0x157c47885b2806b 0xd42e985d109fa 0xc141b4875f0eda 0x321c00f82d9065e) (w 0xcba00fc1bf00da 0x6fc18d8581169e 0x200a01acc870f0a 0xcba01fc7a3038e)) (q (w 0x28f4177806319fa 0x321c01a803f003e 0x1e14010806d037e 0x94444401f8052) (w 0x16401ac15308d2 0x6fc24482ef17a2 0x1e14010800501ee 0x49403740578052)))))))) (q (q (q (q (q (q (q (w 0x2ae425040598042 0xa046484063838e 0x2b040318aed0ff2 0x18640c6870d1476) (w 0x363c212860b06be 0x88419783050326 0xd141bf83430082 0x3fc232846907ea)) (q (w 0x54c02b8a3d003e 0x3dc00581bf00b2 0xa43c28021000a 0x10401284688083) (w 0x16401081bf02a6 0x171418482b0804b 0x25841cf85248083 0x7b4018851f0146))) (q (q (w 0x2b5c30a869d04ce 0x278a018c01904d6 0x237c02c803106c6 0x94243854f028a) (w 0x6fc1978057003e 0x1b400281eb062e 0xc601080290f0a 0x124a031c3a70a49)) (q (w 0x182c03180658c92 0xcbc018800b0032 0x1b40df81eb062e 0x7c3c2800501ee) (w 0xa4010802511be 0x14141e9878e8063 0x11640e381b30362 0x18e0408bcd11ea)))) (q (q (q (w 0xac2de82db0081 0x99c0c687870f1e 0x185434e826503b6 0xd7c031802b87e6) (w 0x9ac1b4875f101a 0xaa020c46d147a 0xd7c1b4875f101a 0x16e469a402b80c2)) (q (w 0x18e2908b7f0b66 0x145c2dc8d3518c5 0x15fc0f1406f8b66 0x163c49785cd00e7) (w 0x8ac0f6806f0a56 0x1d7c3b68a3b00c6 0x9b43cb87890926 0xd7c0e38369031a))) (q (q (w 0xcbc182820700b2 0x1040158a031726 0x3fc2f380f70536 0x514030806d0c16) (w 0x15c51e802508da 0xa43c2800501de 0x6fc01080310032 0x26240a1402b803e)) (q (w 0xac0408bcd1386 0x18414d80190082 0x16400f80f701de 0x1e1407f80570bce) (w 0x514014806d0c16 0xc40028021004a 0x278c324892a804b 0x63435b8a3b01b2))))) (q (q (q (q (w 0xd7c51e844b0c2a 0x16402b806108d2 0x6400f814705b2 0xa40108005004a) (w 0xa400f88f4800b 0x105c5fe88de804b 0x5843cc402b89c6 0x11b446f88ef0786)) (q (w 0xfd427f84a08063 0x1c34015803108ca 0x18ac31485b70c32 0x6bc02c8057147a) (w 0x7c1af87970f1e 0x60c01281c70f12 0x1e1418d801900c2 0x840148005007e))) (q (q (w 0xd4c1ab88d28063 0xc43268b750112 0x1e5c3c4878f035e 0xd7c00c8025038e) (w 0x60c00f8005007e 0x8403080290f0a 0x7e4dc88c0800b 0x219a010c46d17f1)) (q (w 0x122443940258606 0xc6105897e8053 0x33b201fc1571199 0x103c232834301d2) (w 0x11aa020c12301ee 0x173202bc46908b2 0x164c0f184ff048a 0x170c1f585690a12)))) (q (q (q (w 0xb7416d85b307de 0x23044bc87470ebe 0x166239861706d2 0x176a013c0270259) (w 0x18e0df83170626 0x141444c8d2b03f9 0x9c0cc406d8962 0xc4c0f5827d000a)) (q (w 0x394036406f862e 0x22ec641806f01c6 0x1dc0aa814b05e2 0x18c0d0819b032a) (w 0x22f40f582eb0072 0xc6c189831710b6 0x1400d81bf060a 0x2eac43d4039908a))) (q (q (w 0x23bc1a183e7115a 0x80c16385b70882 0xa0c45b800701c6 0x277423680fd0296) (w 0xcbc05b80fb1176 0x1d40f581bf05ca 0x1e03b80391806 0xf9c1a1856f10f5)) (q (w 0xf7c43d4063887e 0x69c0ab8b4300db 0x1c00587fb00c6 0x19443808455068a) (w 0x52c30c846d020e 0x2dc00c88b713ba 0x3f419782830166 0x1dc03a81eb05ca)))))) (q (q (q (q (q (w 0x1400d81bf00d6 0x1b4a003c0391806 0xccc1ef4027804e 0xcc05a87fb07b6) (w 0xecc42280270296 0x944096814e804f 0x9c6be40639ac2 0x353c0d6806308da)) (q (w 0x7ac14180fd116e 0x140df8d61065e 0x9e00380391806 0x2a031c1491061) (w 0x18c05f819100ba 0x9dc00381bf1a9e 0x300c01382e503d6 0x7ac13b8c8f0072))) (q (q (w 0x300c0df802705ca 0x133a013c0070072 0x9dc03185050fc2 0xbbc17286f903d6) (w 0x12dc601884505b2 0x1766a781570952 0x2444163809b09c1 0xe0c0a781eb08da)) (q (w 0x226408f805d1ac2 0x5dc07380e10ff6 0x3dc06d8d4f10b6 0xe46018007004e) (w 0x2114002801b037e 0x1ef40e287fa800f 0x17140394007800e 0x1e6c0e387fa804f)))) (q (q (q (w 0x2e9a003ca3f000e 0x2e9c412403985de 0x141c24482ef17f2 0x187c5c4856480bb) (w 0x2c02a87dc80c7 0x2be408381230e96 0x23a41f183f080ab 0xe74413889880d7)) (q (w 0x262448288df0102 0x1c1f3887b17f2 0x194442d85070ff6 0x1e2c0f5406f8c32) (w 0x300203bc58100e7 0x55c0fd861f0a3a 0x34ac20b80691242 0x178c25b8c2300ee))) (q (q (w 0x141c18087fb000e 0x105c02a84e280ef 0x2fe443d806b1132 0x22dc03b846d08f6) (w 0x204c30c865100de 0x1fec4228007114a 0x141c180805d1176 0x23a442d405590b6)) (q (w 0x154445811f000e 0x17644c87fb108a 0x187a035c4f90031 0x154445811f000e) (w 0x1612037c8450ff6 0x9641e5850b16b6 0x6a4315862901fe 0x74c18d8d03034e))))) (q (q (q (q (w 0x1bc0ab815b0fba 0xc203bc85b0ff6 0x31c16b899b0616 0x25444a38715143a) (w 0x256c33a86770ce6 0x135c3ee815b09da 0x22944098077096e 0x222c08f812f000e)) (q (w 0xa3c02e87fb00aa 0xc203bc84510b6 0x90c16b899b0612 0x25e44a38715143a) (w 0x19d433b867312a2 0xa3c08f86d10ee2 0xc342b6833a8063 0x1e6171897f0d7a))) (q (q (w 0x1e415582ad0ba5 0x82c237847100f3 0x325416b899b0a06 0x19cc4bc89470e2a) (w 0x1ee14786750cee 0xfe42df846f0e35 0x1c23885e28147 0x562059c0551116)) (q (w 0x8dc05980790416 0x1dc45e80a3025e 0x222c08f885b051e 0x229442287fb00aa) (w 0x5427940799026 0xc3435b81e305ae 0xb7416d84430e3a 0x20b411b80791336)))) (q (q (q (w 0xc40b3816b00f6 0xa3c03b88bd025e 0x154445811f10b6 0x229400388450ff6) (w 0x216c14785f11026 0x222c3fd8845023e 0x24400c403180aa 0x229440983b70ae2)) (q (w 0x1e63fd80551116 0x1ee1b780171651 0x12408f895f0cf6 0x1ad4380877109ee) (w 0x1dc403c828f136a 0x1c452881309ee 0x1fec422885b051e 0xc426380551116))) (q (q (w 0x1b42051c077117a 0x1fec422800700f2 0x15ac03cc0551116 0x22f401884c710b6) (w 0xf5403640b380ee 0x19dc4b18455068a 0x1ec22a406d8102 0x5ac30c87010cf6)) (q (w 0x1c059806d0da2 0x1fec02a888b023e 0x211442d88a51026 0x1dc45e8031098e) (w 0xedc1b7845480f7 0x62059c4c70b1a 0x192a05ac84503ea 0x15c450e830d0612))))))) (q (q (q (q (q (q (w 0xb5c10580b3016a 0x19dc4a8894712c6 0x28c03d882d0cea 0xa3c03b88bd0062) (w 0x1c452881310b6 0x211402a888b023e 0x15c430f40318ff6 0xd0c006836d0b1a)) (q (w 0x21ec1d584210016 0x6427c84b10966 0x204c0d380ff01ee 0x222c08f8007114a) (w 0x74c3fd884500aa 0x12dc26587dd10b6 0x1b4368407780ba 0x1634236857101ae))) (q (q (w 0x3401b836d02a6 0xeac210800b0686 0x21ec1fa8411070e 0x13e436d84b10966) (w 0x1c45288130032 0x1f7425b888b023e 0xc4c0f582eb0996 0x1fec4228077062e)) (q (w 0x1f7442d81d300aa 0x6f402e80310996 0x154445811f000e 0x2232006c7fb108a) (w 0x1c037803782ae 0x1743fd8845023e 0xc6c3aa88bb08e6 0x12dc00688bd0062)))) (q (q (q (w 0x1ba006c0551116 0x216c00687dd02b6 0xef403c400d8ff6 0x18642ea89430ca2) (w 0x211408f800710b6 0x16dc45e800d0ff6 0x11cc45d82ef0c0a 0x1b623680551116)) (q (w 0x1b42037c4fb076d 0x140c38e8913006e 0x154445811f000e 0x3402e87fb108a) (w 0xbbc346806c801b 0x15444584731176 0x36006846d0062 0x17da018c0930ae1))) (q (q (w 0xb7c00f40558226 0x34ac1e185f2803f 0x140c25b8bed120a 0x43c0dd86730e2a) (w 0xf7c04083010ff6 0x2fe41b0821908da 0x343de8845000e 0x1543fd405d8a0e)) (q (w 0x1ef442288a51026 0x3402e8c7d1116 0x194454087fa80ab 0x1ef442280070c32) (w 0x6402a887b001a 0x5bc14784d280ab 0x1fec087800f0192 0xb7c00388a51026))))) (q (q (q (q (w 0x15445d847f108a 0x1332007c00d0f7a 0x10c41ba83bb0c22 0x1c544ea85af0a06) (w 0x19dc33982cd11ba 0xeb441a81b70b7a 0x176087847f05be 0x15445d847f1391)) (q (w 0x1b600687bd108a 0x3d409a83690cc5 0x204c04885b10cbe 0x11fc16f8019000e) (w 0x211408780551176 0x1de0b3800d0f7a 0xb5428180110279 0x19944a38715026e))) (q (q (w 0x11fc16f86770ce6 0x17142e180768023 0x440dd88bd00da 0x64007805d02d6) (w 0x204c45280551176 0x1ef442287fb021e 0x29e203bc007001a 0x361c26b8b330206)) (q (w 0x4421580770636 0x204c02e815702d6 0x22ec00c8007114a 0x3c44c87dd00aa) (w 0x1ef442287fb021e 0x207a007c85b001a 0x8bc07a85f101a2 0xcec01386110cc2)))) (q (q (q (w 0xeec2188215099a 0x140c4ea85af06ee 0x1c543af8135026e 0x4623f82df0cc6) (w 0x2294409849906d2 0x15445d8019000e 0xa8c422800d0f7a 0x18dc3fd4027801e)) (q (w 0x343de80070ce6 0x1760138899108a 0x16bc1bc8a390661 0x4dc5aa850313aa) (w 0x17433187150ebe 0x1c45280271132 0x22ec23f884505be 0xa8c00687bd00aa))) (q (q (w 0x1fea007c85b001e 0x21140078027821e 0x2112007c00d0f7a 0x9e00687bd004e) (w 0x1d642e482a90be1 0xb7c46083750a12 0x15445d802708fe 0x2294422800d0f7a)) (q (w 0x3c26584c9098a 0x15445d847f1392 0x178c422800d0f7a 0x1ef402a88bb08fe) (w 0x22ea02ec007001a 0x343de80550596 0x62c50e4077800e 0x199c4a88135030e)))))) (q (q (q (q (q (w 0x216c64a86b50d5e 0x3c013805d00ee 0x15445d82df08fe 0x1c422800d0f7a) (w 0x3e0b4861e801b 0x25ca013c20f1661 0x17643989670a76 0x5c02483bb060d)) (q (w 0x17542f1870106de 0x225430c89a30c3e 0x92a03bc09b101e 0xa442f188771016) (w 0x187c2ea8049002e 0x268c30c870108a6 0x1254344862c802f 0x178c380820d06de))) (q (q (w 0x1bc428a40798c32 0xeec26183e511ae 0x1ee0c685e312c6 0x28e37081111005) (w 0x1f12059c57d1815 0x13cc34940b58dc2 0x1d3c69440b783fe 0x5ac19b40bd8c2e)) (q (w 0x7fc3488539011a 0xa3c64a82d705ba 0x92205fc6150d6e 0x47427d40c5823e) (w 0xc7443283b7022e 0x764134407980f2 0x1ac445840c783b6 0x1c3441b8cdd00f2)))) (q (q (q (w 0x185c3a78d890c32 0x47c18e407987fa 0x1d3c4438d8900f2 0x1e600d83fd0c2e) (w 0x201c41b85f90f99 0x187c08f88851082 0x212a064c15d0036 0x32e42188410356)) (q (w 0x20ea06acb87176d 0x220206bc11f02ca 0x11cc40c88b301a6 0x5b454f4017802e) (w 0x3662ac889881a7 0x20dc3e685f9107d 0x7aa06dc841100e 0xf941f840e19436))) (q (q (w 0xf8c42b8861106e 0x12f41d0884c81c7 0x19440dc861f0572 0x39409640e98c32) (w 0x3960aa814f0066 0x21c2010c0210035 0x10f40be40ef868a 0x11943178041084a)) (q (w 0x2fe400d404183a2 0x30aa07ac46d08e6 0x11dc31040fb8666 0x4061f183e50a52) (w 0x1a2081c4d7175d 0x178c30f84b702ae 0x11b455581070223 0x62089cbf9082e))))) (q (q (q (q (w 0x46c0dd412393da 0x4b63a8801a824b 0x4be11885670aa9 0x11cc01bc0370c3d) (w 0x1754018861e826b 0x46c08a84fa8063 0xbec16b40318062 0x4ee1c48188826f)) (q (w 0x175209ec4650035 0x225432240fb81f6 0x6e209fc16f0b62 0x33940dc408d811a) (w 0x1c340b780e88283 0x11ec2e040e98c32 0x1db425e86e108ee 0x91c2aa414386d2))) (q (q (w 0xfac1db41458462 0x41c08f812c828f 0x5264c58342825b 0xd5c3ba83410685) (w 0x52e28380570422 0x243c3dd8a0b0291 0x5360838843021e 0x18a0aac4151335)) (q (w 0x18e25e86e108da 0xa2017cbd9005d 0x24c09240298112 0xa403188828127) (w 0x49632d805c8053 0xcf419f84851249 0x5860bc8d8e82b3 0x19440b4cacb0031)))) (q (q (q (w 0x6c08f816d8c32 0x82c0ec80b682f3 0x1d544d88cde816f 0x2a6c693417d8afa) (w 0x25c441981eb04ee 0x1c744898168830f 0x1e3c0c3846d16aa 0x218c42a885107d2)) (q (w 0x1e3a0b4c08902fa 0x1ebc1f48489030e 0x5a64288169021e 0xe44627851d17a1) (w 0x1c34232846907ea 0x313a0c3c1070c32 0x2d62368489016a 0x21d444184bd1b49))) (q (q (w 0x2d4232818707ea 0x41c69a810f00aa 0x5a430c870d02da 0x5a60bc808902fa) (w 0x40401885710119 0x227c40788951142 0x19441b4871501d2 0x300c05340318c32)) (q (w 0x1e54135831b03aa 0x1b34493894d189e 0xfa40188019012e 0x194408d8d35001a) (w 0xc630a869d0c32 0x18ac2af8c670031 0x18c3e988830636 0x202c62c887b0bf2))))))))) (q (q (q (q (q (q (q (w 0x5a4018887510ee 0x185c50f8d350112 0x38c428403182da 0x5b4018880910aa) (w 0xa4443a403182d2 0x2142044c8e9145e 0x47c04482950522 0xc60b480310036)) (q (w 0x22641d8cdd0949 0x5bc03140318062 0x18141778c4f0f8a 0x11941fa85a90b6e) (w 0x41c0c689bf016a 0x19443668018811b 0x2d6c61980a78c32 0x2d6147810f011a))) (q (q (w 0x2dd40e980410069 0x122449c87d3060a 0x1ecc2fc886705de 0x21d443b880b18b2) (w 0x6c5dd808d016a 0x5b4083811f021e 0x22fa01ac031051e 0x1194347815101be)) (q (w 0x11b45dd82ef1066 0x43c1a7801b0f5e 0x21440358107023e 0xd442b880910aa) (w 0x5405f40358062 0x356462c8167101e 0x187c4748acb05ae 0x251c30c86510baa)))) (q (q (q (w 0x1ed2020c28f031a 0x17e4031831103c2 0x1b24053888110ee 0x904025859709e6) (w 0x22c4466886703b6 0xa3c0c689bf02de 0x17f2025c11b022a 0x14a423b85bb07ce)) (q (w 0xbd41f185710e62 0x225443a83e50032 0x6c025889f101e 0x144c020811f0236) (w 0xd401883690ebe 0x14dc31683c08063 0x24c13c80e3001e 0x215442883e507c6))) (q (q (w 0xc442b880910c2 0x3e30c8651006a 0x2b7c1f48535091d 0x3c04440319076) (w 0x9141f38274801f 0x1d4c4ec892703de 0x1bac34f83550736 0xf8c2b885b102d6)) (q (w 0x6404b80c705ea 0x18541f4869d006b 0x47c24c8513051e 0x4a2020c11b022a) (w 0x13c5c582690a42 0x4042dc84fb1a4e 0x2eba025c80910ae 0xd141ae881712e6))))) (q (q (q (q (w 0x349c4b986b28113 0x224234848711be 0xbd40ab804b10c6 0x1a743c78019171e) (w 0xfa438a875f0dde 0x4541b486190c2a 0x1ebc43081070236 0x3c08f801b0082)) (q (w 0x102c4fb4041821e 0x1aa025c46508d2 0x1ba42d340418082 0x2260c689bf051e) (w 0x6e411785330f69 0x26fc30c8651119a 0xa3c0c689471a2a 0x18a4681850a811b))) (q (q (w 0x279c18d81d309ae 0x224046815717ea 0x43c00d87b30032 0x2204007811f022a) (w 0x104405885110ee 0x135c6018996811b 0x7fc0448bcd0636 0x74c3228691047a)) (q (w 0x27400a85370a72 0x59c5fa82dd05b6 0x17c416b804902ae 0x251c04685d50c3e) (w 0x2144405828f031a 0x144c020888110ee 0x55c2524041801e 0x6c020800f0ea2)))) (q (q (q (w 0x48a044c107023e 0x12dc6ad862b060a 0x1ecc4a585e30056 0xd9c044885110f6) (w 0x138c235815708da 0x43c00d84170ea2 0x1040838d35023e 0x226035802b801e)) (q (w 0x293c23684d11249 0x6c20b811100d2 0x187c0ab8bf5026a 0x10401580891102) (w 0x2e54232402b801e 0x106177848912fa 0x1264289828f0069 0x194404986150d3a))) (q (q (w 0x349a01ac3e90c32 0x1ebc1778489174e 0x454087801b006a 0xd6015800f023e) (w 0x32540b380b705ad 0xd40354089851e 0x6c02087b2806b 0xa3c083811f021e)) (q (w 0x77c0f5404190a2 0xbf4182832f0476 0x2f341308d6103aa 0x2fd416c80150112) (w 0x187c64a82d70092 0x214414780410baa 0x251c4df8653006a 0xac289818d0c2a)))))) (q (q (q (q (q (w 0x12240758c80806b 0x56446c84e317fa 0x47c087801b082e 0xac00781071a6a) (w 0x6404b85d5006a 0x6c1e287b28083 0x226083811f021e 0x8d40db84dd092d)) (q (w 0x2ff402a815701d6 0x56446c8d35149e 0x214400c8417024a 0xbbc6b081ea811b) (w 0x31dc5e689711052 0xdc2ea88c708da 0x104044808d0036 0x3c01580350032))) (q (q (w 0x55c4cf87cc8057 0x644ae82f508fa 0x119420c800b074a 0x7441d868f0096) (w 0xd608386190ca2 0x2a245ab843d01c9 0x22a457e81d70c76 0x12dc426878d0d66)) (q (w 0x266c2c5821f07d2 0x6c56f89750216 0x20dc0078513006a 0x1c541f2875f003a) (w 0xac425883b06d2 0xc4015883b00d6 0x30f43d040358056 0x287c38380dd0b36)))) (q (q (q (w 0x5944228adf0c2e 0xd4023801b1076 0x25d4148800f0056 0xd4023801b1076) (w 0xac018800f0056 0xc6c2dc8d64801f 0x12dc0508a790b4a 0x6e44a68d590bc6)) (q (w 0x1dbc06f8651137e 0x23ec30c818d0012 0x2aac1fa846d0c82 0x6c4c4808117f2) (w 0x260078107023e 0xd840048a6d0601 0x26007811f0036 0x262400d847300ed))) (q (q (w 0x175430f80811ab2 0xb82015c009001e 0xb8a018c00f06c2 0x9c29982ab0d7e) (w 0x59c11a88190ea6 0x11cc23a828f192a 0x3407d801b052a 0x251c34e808113e2)) (q (w 0x63430a85d50c3e 0x240158031001e 0x209c3d740098032 0x26242448081189e) (w 0x47c087801b17f2 0x15c40a3889a804f 0x31416c8015174e 0x2154407846d192a))))) (q (q (q (q (w 0x6c443807900ee 0x175430f80811312 0x3c1e78513004e 0x26fc4a386190ca2) (w 0x2f1a00ac009031a 0x47c00d8bf917da 0xae00a8009001e 0xaac29b86b905c5)) (q (w 0x3143a981d90416 0xc61478c9502ce 0x1814222843b0961 0xc46c282ef16ce) (w 0x11b423a80190122 0x262400d805501f6 0x204024815713e2 0x5401585d50c3e))) (q (q (w 0x242f4818d128e 0x1e441f4009801e 0x75c041878c802b 0xb641ba814f186a) (w 0x11242db85ad0b66 0xd0c228841301f2 0x2c1ce834506b2 0x2044db83dd07be)) (q (w 0x17c00e88071082 0x249c6af89d88057 0x14e434887070063 0xeec01581b902d6) (w 0x5544cd8845096e 0x45c12d801512ea 0xf3c2898107023a 0xda43af8715100e)))) (q (q (q (w 0x18643808651106e 0x2fe400d86150d3a 0x24425800f003a 0x268c1a282e08057) (w 0x6c0158975006b 0x24007801d17f2 0x2cf40e985528057 0x21342eb8b66806f)) (q (w 0x113c3894041959a 0x1f3423e80810082 0x5430285b7006e 0xf3c289825b05de) (w 0x6c30c8651106e 0xac419800f17f2 0xda00ac009003a 0x11d401a403785de))) (q (q (w 0x1d2c3e680370f5a 0x19440158833002a 0x745fc801b0c32 0x260078009106e) (w 0x104447f836d0685 0x12c4372839d07ea 0xf3c0ab85710966 0x28244d7884c802b)) (q (w 0xd0c25887cd01ce 0xe741ac841d0db6 0x26dc1ee83df0016 0x12dc00a81b90102) (w 0x201c28984731336 0x1c0432883690e2a 0x8a200ac05f0c32 0xc6c315856306b2))))))) (q (q (q (q (q (q (w 0x12dc42683dd07be 0x3c06d899b12de 0x2041b487150012 0x5441b883f1162) (w 0x212c41b8009001e 0x6200ac01b023a 0x20fc42280810002 0x540238d351312)) (q (w 0x20dc004800f0a26 0x187c09a8cdc8003 0x20fa00ac84b0036 0x54023801d91d2) (w 0x641b80090002 0x1a440188d3500a9 0x144c0dc816b0a72 0x19440048807106e))) (q (q (w 0x430a869d0c32 0xae2e78aee802b 0xbbc01583d70029 0x1c1c00780090002) (w 0x42c00d8117023a 0x213418d8552802b 0x20dc06d896f03a6 0xbbc00a8031907e)) (q (w 0x56000801b0216 0x106c4238bef14dd 0x8644c48aab049e 0x240078107002a) (w 0x10243e640018002 0x55c0ad833f0822 0x3c2ea861f07ae 0x7400088370012)))) (q (q (q (w 0x32000c001106e 0xf744f883890312 0x4007882d0102 0x5600c856b0036) (w 0x47c00a813510c1 0x44a00ac0010036 0x5600a800f0012 0x47c007847301f5)) (q (w 0x23a444f8001003b 0x400d811f002a 0x400e801a806b 0x6200ec03510c2) (w 0x3448283891b02 0x2430b8a1f1a6a 0x2b4201ac00f003a 0x218c49e8905163e))) (q (q (w 0x1b8451b8d35096e 0x2fe423683610bc6 0x21540078009003a 0x15200ac035002a) (w 0xee200ec3890312 0x74192885b04c2 0x2441ee89f10712 0x47c2ea86150102)) (q (w 0x5400c8001001e 0x27f40e4401d8012 0x105c24489891556 0x7400d8bf90432) (w 0x7600a8009001e 0xbbc6b08a690031 0xde3db803583d6 0xdc0b780351b09))))) (q (q (q (q (w 0x11b423a89711066 0x18640ae865101f6 0x3c00d811f0c3e 0x7400a80010012) (w 0x175432880268013 0xd841ef80810c32 0x540048001003a 0x35dc1ec4001801e)) (q (w 0x123441181268013 0x2f42007cbd11792 0x249c00340158912 0x28c4021803e803b) (w 0x7bc1fa8401055a 0x3142d585a703ea 0x6342f88947137e 0x23f2013c11f051e))) (q (q (w 0x70c0e04035813e 0x34a42d3889b055a 0x32540ec81f503de 0x251c08f828f018a) (w 0x6c0c689bf110e 0xde0008061000a 0x1400d80270601 0x9e00c800100c2)) (q (w 0x3064607803512a9 0x71c3c783010752 0x12640008027086a 0x9c01b8018804f) (w 0x2154280809a806b 0x6c030811f006a 0x9e0138001000a 0x99201ac4d700fd)))) (q (q (q (w 0x1a740c689bf0086 0x111c19740378c2a 0x169a01fc26b04ba 0xfc01bc037055a) (w 0xb6406281f503de 0x59c4a389bf0ca6 0x63430a85f10362 0x47c0df828f0436)) (q (w 0x4002801b00c2 0x640138d27004e 0x8bc279849e804f 0x219c19a82fd02ce) (w 0x194c0c689bf051e 0x1060fa81d90c2a 0x1040f981b116e1 0xb640628019007e))) (q (q (w 0x17c44a3869d0ca6 0x47c0df818d0c2a 0x18414780050036 0x117a021c0010083) (w 0x5bc0f58b3d19aa 0x2cf410e404b837e 0x3434531800b01ee 0x1561418cff00be)) (q (w 0x10f4679807504a1 0x12c41a1800b086e 0xc045cd812708ba 0x1544288b4302ae) (w 0x6408f81bf176e 0x1e3c1418cff0d0a 0x18643288027038e 0x1400d8043086a)))))) (q (q (q (q (q (w 0xa52035c00100c2 0x215201cc46d0072 0x18408f806b0136 0x10c34280390036) (w 0x9e0008005004e 0x12c42088c4b16cd 0xce2021c05f0db6 0x68403a832f1806)) (q (w 0x2d0201dc03b0186 0xa1c28f80ed033a 0xb6419185f1042e 0x68401e80c280d7) (w 0x294035832f167a 0x29b404f800b0076 0x13541ac8a251832 0xee02f8bb709a2))) (q (q (w 0x2e43bd8195080d 0x624036403d8066 0x1ae49985050b6e 0xcbc18289ed000d) (w 0x34d4257838900d6 0xcdc0408b670822 0xec36d804302ae 0x6c030811f037e)) (q (w 0x9c00c8001000a 0x1b6c531800a8077 0x2045b384d100d7 0xec34e826b003a) (w 0x6402f80010c2a 0x26d201dc0271a6a 0x14c431185b10d8e 0x1f64104826d03ea)))) (q (q (q (w 0x5ac1c5826513b2 0x251c08f81b102b6 0x1854329869d031a 0x1b611a80050036) (w 0x2d9c4d78cd713d1 0xcdc3608081050e 0xec1d78a3f00da 0x185c50f8019023e)) (q (w 0x1400d80271a6a 0x62201dc00100c2 0x55c00380650206 0xf72032c7850032) (w 0x2143cd80778276 0xec03283370102 0x18408f80191a6a 0x9c00080050036))) (q (q (w 0x305406c86d88077 0xb644da406582de 0x9b40fa832f0a62 0x225418d826b04de) (w 0x3054032801d13b2 0x6fc0d8816f02d6 0x185434e818d128e 0x1c03080050036)) (q (w 0xcdc040807680f3 0x18408f807900ef 0x6401d80050036 0x1da03fc001000e) (w 0x47c003807f02ba 0x1400d80190076 0x9c69a800100c2 0x1fe0b7848a8077))))) (q (q (q (q (w 0xe34287846f0a29 0x125c63383470cf6 0x1bdc25a887107ea 0x6242d885710712) (w 0x59c1c589d903ea 0x8d408f81570362 0x1a7430c8701000e 0x6c30b8a1f0c2a)) (q (w 0x220a041c499000a 0x2362558b430ab2 0x1944003811f0106 0x20e002801b0c32) (w 0x12cc26b806d075d 0x1b60ab81890712 0x300c188823d03d5 0x71429b87b30d92))) (q (q (w 0xc14144828d0386 0x1b04048808b1016 0x4e419b8b4313da 0x182c202806d0127) (w 0xec013811f0106 0x186432880070032 0x403080050036 0x47c032808c80db)) (q (w 0x1400d86190ca2 0x24c03c815c80cb 0x1b4032860b080a 0x47c00386190ca2) (w 0x4002801b00c2 0x34d400c803b004e 0x1d94272403b804e 0x12d42598c0f0822)))) (q (q (q (w 0x9ac0c483891832 0x1c0ab81b1003a 0xf82032c6150d3a 0xc1c486f301de) (w 0x22c0ee828d0312 0xcdc36080810122 0xe30c8701023e 0x1bd413589ad0045)) (q (w 0x6c40328959003a 0x6424c800302ae 0x1a74003803b004e 0x184002801b0c2a) (w 0x8f429840038002 0x18f410481f50096 0x744ec88950506 0x57403f86d90716))) (w 0x47c0d8816f02d6 0x6c30a869d000e 0x1da032c061000a 0x6d823e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15502409759),(1,8634116678420408000543),(2,1761313),(3,15704342561),(4,8892384605701469159600),(6,1917034),(7,616566986015765828475464917107),(8,37635016492483163026571268779859542700362907721750),(10,136904768675993),(11,5030607096387571513239377558102038),(12,46),(13,1753174),(14,91282532722869768208785422),(15,8892123343588780597273),(16,127007485272150),(17,1085494518286508233),(18,8043483040905179914295),(19,15503089695),(20,338957463277367990893971323345172145889306),(21,1121513417552896114),(22,75264524574524632911257745),(23,1121528813870317682),(24,65893246259914990504116255),(26,1139532216457388065),(27,4125794401421161615326981405875242908505980934),(28,8892371092699939020858),(29,131956897964063),(30,435803256654214223140893081735),(31,777481961162144929034837286951),(32,63225878290463),(33,571994797150530727337652265074),(34,1139532212295966750),(35,120410952581174),(37,4422001100479901662812665498820635),(42,596756922482242274715334025361),(43,968387732626915470),(44,2535600816101957642308332955123745),(45,66499000275189672045895722),(46,9335174024612539990130),(47,14698537099),(48,442401),(49,7932662951678455308314),(50,41875570507361161090140806614364708891),(51,1085480220675416200),(52,990912328974418034),(53,571994797150530727337048227954),(54,512539518239821336581861793818),(55,247614909666638241569009909766),(56,8892389108201450373277),(57,1139531663547891826),(61,2535583481011882170359681764605984),(62,139104395960353),(63,8043428966921513721883),(67,596752388493792801547799994482),(68,616560335853315289457579253783),(71,3800385095994014294027),(81,9297568889100055085081),(88,63473070155292609173970966),(89,1139547610694393970),(93,2332742053813671624023010051375133),(94,517963990765625399),(100,981902376980185119),(101,614087777295482460293313249312),(105,16617195862012035563948715911994892294),(106,76171219020334487240925341),(107,71032472504067950037426199),(109,119857236852767),(112,1139540462862172328),(117,1121528814206009575),(120,856725237389638849465598566430),(121,247606143921333798935885725702),(122,127007485534297),(130,139104396075169),(132,7464553204345920561662355428474910),(133,14362542103),(134,4612231017210124361753),(140,11437373171306787553299),(149,1540278906819895321),(150,8080367521303252688919),(151,1630371791765987373),(152,93695994037013331371630617),(155,93693927983656080322551830),(157,111607611351087),(158,118761349890134),(159,4421711386238358975924283461820422),(160,86446867058562749476102170),(161,309521584107537497797025292320),(162,1630361892940029997),(164,968390482010407054),(165,626470506145504862142532272242),(166,4766935774263614220460717638934551),(170,106394143082204136831901728),(174,119857236664347),(176,986401031759044747),(178,71032472089717540651261975),(189,990912328102019210),(191,8671010167668145250461),(192,131952201113630),(196,58828838625327),(198,420),(199,132504641470601),(220,1288047087694594062),(230,8486470658337264525426),(241,14905419600110310195234),(248,1139543212647850099),(256,8892371093253319426201),(258,76473745564587181741637746),(264,132506923425997),(265,37783175023969513712836634),(267,103365301502086),(268,1121523315238363340),(273,1121528812863586485),(284,14905446625006609326090),(285,1121499672650973329),(294,1085470876638576673),(303,13209008299988686266406),(312,4169428061659701960721),(313,14020088509751536082989),(317,8892109852585470599310),(319,1085494517279801510),(329,1117010360835227670),(330,136353803870266),(331,11289920815357093109778),(334,136905372811495),(335,9335174026259189825650),(347,12987624804168170209310),(350,91277847249875045982674961),(378,355810211233259546),(384,1917043),(385,119857236893723),(409,8523328116583991533599),(411,17044175241230),(421,104579721240502737086144538),(436,413),(440,108816532174566936610668582),(453,247723820377620494),(457,1062969371444092958),(459,563016481592795165),(460,12175328513094859710474),(474,9335110967620351402099),(475,1837523629521952844),(476,7181254698),(479,10551749296938616569873),(514,1139542662825025650),(520,120410819158130),(523,120410953375858),(525,118211661160562),(526,120410684416114),(529,1085497818096500936),(537,9187564045425672847533),(538,10469457953),(553,1540279456911474710),(563,1837523629790265373),(572,8486484137797715615766),(576,136903627808882),(584,1139543212648005749),(590,131952201146398),(593,1558296054712582170),(595,9334899244551123501081),(597,8855364958479628582934),(598,136349643120670),(604,121502142447642),(608,563012631691485213),(620,108208010949533258513596454),(623,1787947744971800582),(625,986407080079573106),(627,68727262109756),(631,1139547609016713330),(632,12765628834750780792858),(633,1823976541990764550),(634,463918595677020207),(636,355810211233259542),(637,1841990940500246534),(642,134154512908402),(660,1837523629186318408),(664,247605841542286926641138581510),(665,14942074387581001416719),(667,1751918947952836614),(668,1769933346462318598),(671,36272091640008665385730100),(673,309519165997517732022256468002),(678,14942272545964605792262),(689,1139527816330846322),(690,50583642456090),(696,15089702383366206349318),(697,11585037196439035723823),(699,5350100773561436667934),(700,16443400306),(701,33853944816845430664527916),(702,139104933027954),(704,16980517037),(707,411077715827796721407849408258558233034758),(708,9335174000970690699378),(713,1657386792527921200),(715,14351814606019314769930),(728,14351832620417824284678),(730,1693419988130267192),(739,34456525915544701768908806),(741,1711436585663037532),(742,1711436585126035516),(743,136905641074802),(745,1711436585662906428),(746,17594266599438),(748,14942272559708702466054),(750,986406529451376754),(752,1139547060938580083),(753,6174736416),(760,30790016974870),(761,1139547610761887858),(763,396364600662482975),(765,66528238829624),(766,931039717331005828323848421448),(772,136904768684193),(778,432),(779,416),(780,428),(782,931043344219167655751412547668),(783,17594266632214),(786,940939013525403965817992208413),(787,76171514199764863985320051),(790,1747451637243011144),(796,132506654769324),(805,15089887040847405711394),(808,3514655),(809,3547451),(814,14499591230488700059682),(829,12617969311018801094687),(833,14647165183078376472610),(834,10201022497),(844,8458391237142673787398800298926106),(846,3547439),(853,3318091),(859,3547447),(864,481917599077490714),(865,1139539363350544552),(872,10551929453568162258970),(877,990912325082046578),(880,68725584363552),(881,1058466323519627468),(890,9335038901779036323954),(896,3514711),(898,1139547609687629938),(901,1058472370632253645),(902,3514715),(908,3514721),(912,1139547610761625714),(913,1135044010798555251),(921,129206508986507),(923,9335174027361318928498),(924,563016481593032760),(932,12618505302596779696150),(934,1049459124130234482),(937,481918149437308975),(938,1139547609687883890),(941,61479310120983581664321861974965420066),(946,132505983885488),(958,3394610784961363705887),(959,1058464123824783505),(962,10470162465),(965,139102986346610),(978,10470228001),(1034,463901001410535438),(1047,282280555275775397087943393298),(1054,136905372278929),(1074,6107537434),(1075,517946946456313882),(1076,1080992561818869790),(1080,846853145309220564801958363154),(1087,126454038577185),(1090,981902372550991895),(1094,8080367507011749019670),(1095,465525055382620084644889773984579441475590),(1107,3357703783266283421725),(1112,409860003831472142),(1120,66527433523256),(1122,14020088505352482938909),(1123,7600761145750876053526),(1126,517946396431958042),(1128,517964540790104090),(1135,119311441690777),(1137,1035947767907999771),(1138,262473514573395310948597170186),(1142,1067473522573025395),(1146,16107307038),(1152,1058466873409683663),(1153,129207314800711),(1154,127008023109834),(1159,129206509478030),(1160,136354006221005),(1163,11142297321521979711530),(1166,463901001343385614),(1167,8634067138824910782578),(1168,990912328974811250),(1171,11142315338119512449038),(1172,1360145914559447054),(1182,103914385932346),(1184,1121530463808848073),(1185,68727262249052),(1186,103914385932318),(1187,3449143),(1189,120407060603014),(1194,707150362641645626),(1196,1139531116141191322),(1201,3449175),(1207,4612095893826194112543),(1210,136353803870262),(1218,3416411),(1219,196819494051881),(1220,127008023109774),(1222,1612345293997727751),(1225,486447589735653418),(1226,139104395829424),(1229,1585333595462623264),(1230,13208413754460270542886),(1235,126454307012635),(1239,1139531116543623282),(1240,1139547609687761010),(1241,1139543208419590174),(1245,94905289007684416478355482),(1247,3449203),(1248,16174678125),(1251,1035947767102824487),(1252,544999332492271641),(1256,83568722632727),(1259,1135043453391888414),(1260,11142315338119445266446),(1264,13651153631026661179442),(1266,702611573675876394),(1269,1612345296145539119),(1270,481918149437284378),(1271,231454983217202),(1272,129207314800782),(1274,196825936879654),(1276,203423812050994),(1277,139102985822269),(1283,1139531116342493384),(1284,12987070844371237863453),(1287,111829918476942290041921591),(1289,6980165670),(1290,1540278906014588953),(1295,3416427),(1299,1139539912234213546),(1301,132506990731465),(1304,1058466323049865370),(1305,13356496611056107773982),(1308,517946396499173398),(1309,3449191),(1312,118211594494102),(1314,9002839832431151603742),(1315,1117025214578606280),(1317,4243233054552609906714),(1318,7748434218219788238904),(1327,12470525977662262501394),(1329,127007485730951),(1331,129207314800775),(1334,129207314800838),(1339,1035941169831927838),(1347,68725584314442),(1352,11437499272096421175334),(1354,1630371792169033802),(1355,136904768585881),(1365,1040449725517127830),(1366,1558314196654440474),(1373,1121528814138458288),(1374,9298276025714170134558),(1377,129207382008015),(1382,68725382578205),(1389,1884275),(1394,13651153627727723470898),(1398,138553095594014),(1402,16107307062),(1406,139104396075153),(1412,13892698187),(1414,1044962121573064870),(1416,1058466873409683661),(1430,16711622828),(1431,132506923172013),(1433,1139531116543705242),(1438,12684951709),(1441,10551893420373029634070),(1450,1585335794418778144),(1451,12416549017),(1453,16980582641),(1458,16980091048),(1459,1040451924674601102),(1460,932356187030143111),(1461,136905574121644),(1462,139104060407965),(1470,16175169681),(1475,1135039612953878729),(1477,16175136913),(1478,16174424169),(1479,113253590360079),(1489,128106997817486),(1490,11585118260682304167978),(1494,132506990739601),(1499,121510733349021),(1502,136901546647641),(1505,1121528814004502732),(1507,136903762043084),(1508,136903761952921),(1510,113259361722383),(1514,1558295503815794717),(1520,1139539913106366621),(1522,1139547611365474472),(1525,13825351710),(1527,113809252556943),(1529,131956832059494),(1532,127008090284239),(1534,130306826453197),(1537,103365435662481),(1542,1139547611365736648),(1543,986399382491603098),(1544,16107814942),(1546,1080983764852793371),(1548,127007486197961),(1552,13825351738),(1553,16175128745),(1556,11275657359),(1575,981868287690530839),(1576,7969898747490334834833),(1581,9664323614),(1586,1117024664621359272),(1587,1630362445917151279),(1590,11326751249810657181730),(1595,963883580156223566),(1603,16174710961),(1604,129208119345182),(1608,127001244287006),(1610,11437499272096421175318),(1613,1035941169227751463),(1617,1135026966689980494),(1618,544755279439118145865691332752),(1621,85768014356507),(1623,1630433370859986986),(1631,103365905481785),(1633,1121528812595151024),(1643,13356005721448724783151),(1646,119850391560219),(1651,1612345848115945519),(1655,1121530463808970936),(1661,136905372786797),(1663,132506654941360),(1667,1558295504352665629),(1670,132506654679185),(1673,91277847448039477437923375),(1674,11437526291494759424041),(1682,136355549880457),(1683,16107814970),(1684,13651108578535833821239),(1687,91882384153824787821821968),(1689,1630433364417142831),(1690,15772475506),(1695,1139547608681250930),(1702,10552672585443788980238),(1705,1139543212648358057),(1708,1117012562408628251),(1710,10201727009),(1712,101166680875153),(1715,72846414748459278966317201),(1724,828759099735015581),(1741,13356005721448724906026),(1752,777473497390351719200727482394),(1760,16174424173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2253289 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3434025858100c9 0x1b40ae807f0506 0x184002801b0006 0x400380190076) (w 0xd1413f83428007 0x12cc43884110eca 0x15c41c486f7096a 0x9ac0f681f50312)) (q (w 0x59c1c5801d13b2 0x1c08f81570362 0x185434e86190e02 0x12e24c80050036) (w 0xe24607803d1295 0x33fc0c487d30f66 0x2f340e181c50506 0x12c19b8b430102))) (q (q (w 0x9c00c811f037e 0x186432880070076 0x403080050036 0x51413a403d8006) (w 0x8240fa85b10d3e 0xe2c00e89d9038e 0x1a74003811f0362 0x6c30b8a1f0c2a)) (q (w 0xfd4526401d800a 0xbbc1db88810cf6 0xcbc3d9838f05b2 0x714141818909f6) (w 0xa1c146887710ea 0x244045830503ba 0x27b43608b43179a 0xc01e801d066e)))) (q (q (q (w 0x1c30c86510e02 0x6c030811f037e 0x162c0138001000a 0x9c69a80190076) (w 0x30641c48a948007 0x287c26b8bb710c6 0x1e42d86170086 0x12640038a6312a9)) (q (w 0x1e3c21a80271842 0x1e0008003038e 0x19ec2f683f50161 0x47c430829500b2) (w 0x1864380880910ae 0x164a00ec0050036 0x180c197852104d6 0x16dc182801d05de))) (q (q (w 0x158425e89430b9a 0xc3428027037e 0x1841b4876d0e8e 0xccc28f401d8002) (w 0x298c06182171a4a 0x1d417782951a4e 0x300c0f58d6104ee 0x74431893d080a)) (q (w 0x6fc42e800710aa 0x1e3c0138061000a 0x216c21a8685038e 0x2a003c0010006) (w 0xd0c0b080670066 0x1545db891f0db6 0x2d0a00ec28319fe 0xf8c1a3834d01a6))))) (q (q (q (q (w 0xd1433d800910a2 0x18642fb86510e02 0xe4141801d10aa 0x18408f81bf000e) (w 0x215c01380050036 0x1e3c34284351012 0x640018001038e 0x2db2000c0271a6a)) (q (w 0x2fbc5b4400389ae 0x12d4607841d0016 0x32bc259400780be 0x14c2004c4d70006) (w 0xb5200ec26f04da 0x344c0fb826b197e 0xe60008506804f 0xee44b80631169))) (q (q (w 0xf642389750195 0xb5a021c6510281 0x2b6a025c4f91936 0x7448b40558002) (w 0x21dc43e805985f6 0x2444f8804b10f2 0x4b42ea84f90102 0x6344a3815702d6)) (q (w 0x1eca025c6150d3a 0x12dc4808b1111be 0x138c20b846d0bc6 0x1b44083810f0036) (w 0x194402582f50c3e 0x148400a404b8c32 0x4fc16d85171ab2 0xbec117826f05a2)))) (q (q (q (w 0x2214627891d102a 0x28ec4a381b50236 0x44e388e3031a 0x16200ac16f101e) (w 0x542ea82d70122 0x238c60a89c7112a 0x6344a3816f02d6 0x5600086150d3a)) (q (w 0xa643a80290f65 0xa428b85231101 0x28ec43c887d1936 0x27d202cc2f5031a) (w 0x534032c05703ee 0x43c040801b00b2 0x187c0dc86d1020e 0xe402a804b002a))) (q (q (w 0x28ec30c86510032 0x2bd200ac001031a 0x13e2003c3a9000e 0x6c003883b01ae) (w 0x56c66e87cd008e 0x10c30c400782ae 0x522021c1651076 0x2134487831b0ac6)) (q (w 0x22c4031883b0102 0x20fc00c82f501b6 0x6400380430097 0x16600a803900aa) (w 0x12dc42687050079 0x6c064877d12de 0x1c021883f00b2 0xe400c801500aa)))))) (q (q (q (q (q (w 0x154003861f0002 0x1e00c8039002a 0x247200ac00117e5 0x2a01ec1f7026e) (w 0x27c4518809f083a 0xf43cc801500be 0x6c08f81570362 0xe402081c700c2)) (q (w 0x140c689470032 0xb8a00ac001000e 0x1afc28b89870a46 0xb5408c82890a66) (w 0x21e44058c9b05ae 0x63451d89470956 0xcdc30c86511686 0x2044f88059823e))) (q (q (w 0x71400c8015066e 0x6c08f80010072 0x560038061000a 0x6c08f81b10079) (w 0x1040034063800a 0x238c01e801880cf 0x18400d811f0362 0x140c68947002a)) (q (w 0xd0a036c001000e 0xbbc0158a971746 0x18b4295861c80eb 0x14cc29b84bd0eb2) (w 0xd141ff83f70696 0x22cc23985f708a6 0x21fc44b890f00ea 0x1d7c4518811115e)))) (q (q (q (w 0x1864386870106d2 0xcdc04580910102 0x184002801b023e 0x1e6122858680ef) (w 0x261c28680f30a62 0x4640ee82891426 0x1dc0fb82d705aa 0x6402c80910116)) (q (w 0x1a74033806d066e 0x63430a89471476 0x6c08f80010072 0x71400a8061000a) (w 0x247444b4007800e 0x560ab81b5025a 0x16614583090ea5 0x261c0f182db06e1))) (q (q (w 0x6344a38a3b05a2 0x13cc17d822f0e56 0x225c44a80150b2e 0x5ac09689c7101e) (w 0x46c08a815702de 0xec0328028802b 0x2040c68a3b05ea 0xa630c86510372)) (q (w 0x138c0448211178d 0x43c0838b5b0052 0x417a811f0036 0x156c52340298032) (w 0x29042f184b71242 0x196271841708da 0x15c2368ca30bc5 0x7dc28d834508d2))))) (q (q (q (q (w 0x63451d82f50076 0x186432881b90102 0x52c5be8bcc8077 0xa4032803b0aea) (w 0x186432881b90102 0x408f801b020e 0x400a80298032 0x2f3200ac0190b16)) (q (w 0x27c43a6855b175a 0x145a01dc0810bba 0x271c3ca8057971a 0x21401d806591c6) (w 0x40c685d51476 0x9ec0f5403b82ae 0x75401680710446 0x231c00b846d18ee))) (q (q (w 0x44f8888d179a 0x1754040801b09f2 0x28ec0428065002f 0x55c000818d0baa) (w 0x5400c816f0076 0x187c003803900aa 0xe40038055002a 0x303c4a0884a802b)) (q (w 0xea40aa86e30af2 0x35c38a82111462 0x11c00d801706d2 0x56c0b78cdd0f9a) (w 0x5456d801902ae 0x5e01c8001000e 0x5456d80470095 0xb600b80390002)))) (q (q (q (w 0x1e345ab8283165d 0x42c02183bf0062 0x6c30c861f0ca2 0x5456d8017005a) (w 0x1c00080390032 0x9d200bc041002b 0x16c445a869f025e 0x238c0f781f50012)) (q (w 0xe2c13289d9134e 0x47c0ab81b100c6 0x251c11a80610036 0x287c30a869d031a) (w 0xb600080050c2e 0x9c0c48b0910f1 0xcdc5a183050102 0x251c34e802d13da))) (q (q (w 0x18640c686150ca2 0x1c2c5800d0032 0x6c08f8001037e 0x540e38061000a) (w 0x166c2a08422804f 0xa0c177802b0b3a 0x1bdc52f85fc805b 0xd1c2d885710e56)) (q (w 0xc60b3816f069a 0xfd40188a3110f1 0x22cc23985f708a6 0x21fc4718799005a) (w 0x1d7c380894700c6 0xda430c818d0716 0x1400d811f0b16 0x400c81c700c2))))))) (q (q (q (q (q (q (w 0x55c0038017004e 0x3ca00bc0150362 0xb644c3832f060a 0x21dc64d828305aa) (w 0x28ec4a38bcd10f2 0xcc1b54027831a 0x2e2c1ef80c106fa 0x6fc43f87990506)) (q (w 0x1e4079402d800a 0x284c299850d03c6 0xb540ee8289130e 0xb40fb811905ae) (w 0x20404b8091004e 0xcdc4a38a3b0d3a 0x47c0df818d0c2a 0x5c03080050036))) (q (q (w 0x1c00081c70032 0xa942e34007802a 0x122426c401585aa 0x5e2358465068a) (w 0x5c20d877f1a4d 0x21640fb82710f1e 0x6c0c68a3b10ba 0x20dc08787af023e)) (q (w 0x1c01c8019020e 0x5416b40178002 0x6402481f70122 0x5c30f85d5002b) (w 0x442c818d128e 0x8e200bc007106e 0x2154027823f0a9a 0x6d4096891d102a)))) (q (q (q (w 0x46c00c802902ae 0x20dc00088591012 0x5c01c8551000e 0x17544a38014802f) (w 0x442c818d0c3e 0x5600b8007106e 0xa5c11f826f18d9 0x6c4068891d102a)) (q (w 0xa544478854802f 0x2e3c487807513e2 0xcdc040808b0122 0xb5c16a82a5002e) (w 0x2164404885703ee 0x6c08f86850072 0x217400a8837000a 0x6344a386190e02))) (q (q (w 0x5e00c8001000e 0x9e0c68a3b00ad 0x1e3c00b801903ee 0x442c8015038e) (w 0x456d8007106e 0x2fbc56d841c8003 0x1732003ca3113e2 0xc6c4a28aed0b22)) (q (w 0xbe416882d9065e 0x205448e826b05f6 0xda43b686150d6e 0x563fc81f70606) (w 0x5e04c85390cad 0x2bb42e640138026 0x166c57e855f1a9a 0x5413582f90ffa))))) (q (q (q (q (w 0x640098815123a 0x1fb43fc87f502e6 0xf3c00080cd0fce 0xda43b686190ca2) (w 0x263400e40158152 0x7dc16b82fb122e 0x1ff40b98019007a 0x1fdc3f687f90fea)) (q (w 0x185435b869d0002 0x1fb2014c18d1476 0xbdc16b402d8002 0x200c57681f70b9a) (w 0x166c57e80190abe 0x401487f90506 0xda43b686150d6e 0x55c0038015005a))) (q (q (w 0x564fc8a30800f 0x34a400d89f91555 0xda014c28f020e 0xfc26f86590132) (w 0xb5c16c820b03ea 0x5cc00c8029192a 0xa3c00a87f502e2 0x1adc2a880071922)) (q (w 0x6344df86150ca6 0x1f9c1e780a9005a 0x4a003c00102ae 0x141a018c049019a) (w 0x1446cd4033800e 0x78c35084f304ea 0x306201bcba50cba 0x256459983430276)))) (q (q (q (w 0xc1412280371006 0x8240fa82cf0ae6 0x334018892913b2 0x1854329869d079e) (w 0x55c0548617143e 0x8d400087e70fee 0xb6401f40398032 0xee30a86530be2)) (q (w 0xec068812f006d 0x24a44ec820903ea 0x287c30a86530d3a 0x43f387f70c2e) (w 0x26201bc019046a 0x7bc0fa865d0cae 0x1adc2b982d7061a 0xf63298235174a))) (q (q (w 0xf414784110961 0x2040248b6709a2 0x18540048803006e 0x1f9c3fb8617143e) (w 0xb400c82350002 0xde1e780a902ae 0x7d401d81450a61 0x1a7449489d90412)) (q (w 0x1fdc30b8a1f0c2a 0xfe00c803b8002 0xf41828b331005 0x1f9c3fb86530ae6) (w 0x12c42228504807b 0xf4143828f0822 0x58c01f808116ce 0x6401c80370f8e)))))) (q (q (q (q (q (w 0xf3c054802d0c2a 0xde0ab80010ff6 0x91413a859118cd 0xb3c2ec85730d46) (w 0x24a44ec820903ea 0x194c34e83cf0062 0x1f9c30b8a1f0c2a 0xc600c80010ff6)) (q (w 0xe600c81730075 0x10bc1de83730a7d 0x2d5427385cd0bde 0xcbc18d894515da) (w 0xbdc147828905b2 0x98c16b82d504d6 0xc401c801703ea 0x5c40b98019046a))) (q (q (w 0xcc01b87f50606 0x186438c80070ff6 0x1db430a86b70d3a 0xf3c054802d06d2) (w 0x1f1a003c0010fce 0x266c50484b700d6 0x23b454b401780be 0x28542ae88010f4e)) (q (w 0x233400d822d02aa 0x1fe464883610a3a 0x1c64380801913d6 0x15440c68a3b0c32) (w 0xd1400087ed0752 0xc60038a6d005b 0xd6c62880f70015 0xf7c1a1810b06f6)))) (q (q (q (w 0x1ccc083890f0292 0x74090801a8067 0xb641a182d1039a 0x8b4119832f144e) (w 0x2fbc40a891d04d6 0x2bf43fe80330102 0x1adc18d8adb0ac6 0x7dc3f687f70c2a)) (q (w 0x41c00087f90032 0x11b4227813c803b 0x341c25f83f50bc6 0x1864386801d0f8e) (w 0x7608380010fda 0x239441782331199 0xdcc2278429019e 0x2bb45568b550aca))) (q (q (w 0x1c341e7801d1006 0x1fdc2a886190e32 0xc43fa88650fda 0x760008019000e) (w 0x20043fe810903d5 0x1624135828304fa 0xce18d8d61065e 0xd14400899d0ff9)) (q (w 0xfd41ec84ef15fa 0x1f1c5ea8d070712 0x1d1c30c870d0066 0xce0c68a3b06d2) (w 0x239404082331239 0xdcc1c4842907ba 0x2bb45568b550aca 0xa3c16c80331006))))) (q (q (q (q (w 0x7416b82d5050e 0x1c341e787f903ee 0x185435b86190e32 0x21943f687f70aa2) (w 0x6400380310fea 0x229c188401d8002 0xa3c3ad85a70bde 0x2a1c15586830d96)) (q (w 0x1aac27983990806 0x7d410582ab03c6 0x8cc01482d7192a 0x219c14788cd045e) (w 0xf3c00c801d1922 0x6344df86150d6e 0x1fb43f387f70aa2 0x401887f510ca))) (q (q (w 0x34bc2da401d800e 0x16dc40086a118ce 0xb2428284ef0cba 0x276420e82450412) (w 0x2d9c0408bef1252 0x1d7c30a869d135e 0x2a430b8a1f06d2 0xa1c3f387f70032)) (q (w 0xa600087ed0512 0x2764009804d0771 0x185434e83cf059e 0xc614682350152) (w 0x1ff43d382830401 0x5c66b80110036 0x287c1b486190e32 0x1f9c3fb84990c2e)))) (q (q (q (w 0x21a2008c0010fda 0x319c401855f01d6 0x44019c801002f 0xa440189bb0062) (w 0x1b044f682890a0e 0x43f387ed1496 0x185c50f86150ca6 0x7400c800d000e)) (q (w 0x155c2af83928023 0x4c1ca84a30063 0x1fd43f382cf13b2 0xc2009c28d046a) (w 0x6c149899b0936 0x2c32018c8010fea 0x359c4c48c651852 0x1e9c601803117f2))) (q (q (w 0x40068801094e 0x1d541fa84b88063 0x186438c803109de 0x43fa8617143e) (w 0x192c0f789d88063 0x10a41ee85290102 0xc342b2838906e6 0x200c5768aad16aa)) (q (w 0xc1428380130062 0x1b044f682870512 0x1fd44328a4b046a 0x43fb87e70fda) (w 0x186438c870d079e 0x185c50f86150d3a 0x4400c800d0152 0x282003c01d000e)))))))) (q (q (q (q (q (q (q (w 0x4602f89f114ce 0x5542ba86271001 0x2414371801b11ea 0x16ac1fa890117fa) (w 0x2334116855d15b6 0x26fc30c8719051e 0x761d487ed031a 0x2ec4ec80ad04c5)) (q (w 0x6411a80090f8e 0x185c50f86150d3a 0x55c3c387e70fee 0x28ca018c0010fda) (w 0x200c00c857315ca 0x1854329828f0062 0x185c50f818d137e 0xc600680010fda))) (q (q (w 0xe668980ad1239 0x8d43c3803b8ff2 0x8a01ec0010fda 0x8e2f188f508da) (w 0x48414989b1053d 0x1e2c27d83f50036 0x12dc23384b100d2 0x58c0af803d0046)) (q (w 0x6411a80090f8e 0x1a744ac86f506da 0x1fdc30b8a1f0c2a 0x4400087ed0fce) (w 0x1a7401d402382ae 0x185400087ed046a 0x178c4cd8020807f 0x23d2010c6190e32)))) (q (q (q (w 0x10441ce8343170e 0x8425b84b10966 0x6401f80330083 0x287c0ab80310046) (w 0x343c387ed0c2e 0x8e00380010022 0x82018ca4b0fd1 0x1c843158801096e)) (q (w 0x27b401e83051a66 0x287c30a869d0032 0xf600087ed0c2e 0x2c1c4836507b1) (w 0x10430981770aae 0x17c30b8a1f0042 0xcc40187ed046a 0x27b44dd803f0f8e))) (q (q (w 0xc401e88030032 0x1e1c008800d0046 0x185432980010fda 0x2e0038617143e) (w 0x20045b283930041 0x15d45ad81f115b6 0x63a008c00111ea 0x3fc07e8343190e)) (q (w 0x4cc3d38153029e 0x7dc0838a9105b2 0x43f687f908f2 0x2f400d402388da) (w 0x1f1c038802317f2 0x2d5431287fd08da 0x64008880307e6 0x1adc30c87190e1a))))) (q (q (q (q (w 0xda43b686150ca6 0x1e1c00587f50fda 0x23d2008c0070002 0x7dc0c68a3b04be) (w 0x8e0008c890ff2 0x28ec0a185eb0a2d 0x1c645aa83f3031a 0x321c55d40318c32)) (q (w 0x84401888010446 0x200c5aa88f508da 0x1fe400c81f70046 0x1c642a880111912) (w 0x2c3fa87f70c32 0x4600380010f0e 0x8e3f682350075 0x8425b878b0c71))) (q (q (w 0x2d6c2c088010046 0x1e1c30a869d11ea 0x8d401c40238002 0x8401788008063) (w 0x23d423680310ff2 0x8c4018aed16aa 0x4400683010032 0x43f687f50f0e)) (q (w 0x185434e86190e32 0x43f5800b000e 0x2e0008c10800f 0x4600080071821) (w 0x354c5b284910b4d 0x26fc4eb85a68047 0xca4219402f831a 0x169c2db8cef16d6)))) (q (q (q (w 0x44011802f0a6a 0x1fb4147818d137e 0x46180800115b6 0x28ec1f480570f0d) (w 0x1fe40fb800b031a 0x43f887e91912 0xe245158a068047 0x141c63383b90abe)) (q (w 0x185c50f8235082e 0x7ac2a28342805f 0x1e2c14189951716 0xfa425b8787123e) (w 0x2004017801b1336 0x1fc43f48b5b0b02 0x43f686190e32 0x3540ab8db0805f))) (q (q (w 0xee41c489210bba 0x194c3f682350a0e 0xc600088030c2a 0x11cc03d83d10771) (w 0x46404a806e8067 0x7dc047891d00f6 0x1f9c3fb87f914ee 0x1fc41f186150d6e)) (q (w 0x6c0198801002e 0x126401788030062 0x1fa411a87f10fee 0x43f68617143e) (w 0xfa45be8786805f 0xbc3fa89930abe 0x8c00682350016 0x443f487ed0fe2)))))) (q (q (q (q (q (w 0x43f580070002 0x55c0ea801c800f 0x17c00084b302f6 0x55c01640118752) (w 0x6344df8a6d002a 0x5600087ed051e 0xfbc02983fb11c9 0x2f5468388cd10ca)) (q (w 0x1c343fb87c71956 0xf3c003849d0c32 0x1fd43fe87ed0aa2 0x12743e3401d8002) (w 0xc0400a801c805b 0x7626588c4802b 0x54005402f8ac2 0x1d4c4fd805a802b))) (q (q (w 0xc61478019046a 0x15da019c0010301 0x1e9c3fc88f505be 0xcc6448801095a) (w 0xce00a80070002 0x1ff43fc8a4519cd 0x6343f4832b1476 0x40198d350afa)) (q (w 0x174a01cc015000e 0x132c1878acd177a 0xcac01683690eda 0x1c00087ed1006) (w 0x1e9a019c0330072 0x200419384a70302 0xb201cc001000e 0x1fb43fe8803005e)))) (q (q (q (w 0x1db4006802d8002 0xcc003803906d2 0x34fc10c8204805f 0x2c193832b0eaa) (w 0xbc01980070a0e 0x1db4016400b802a 0x34005800706d2 0x414003400b8066)) (q (w 0x270400e40158016 0x200c14181d50f8e 0x432016c3690eda 0xbe3d38801095a) (w 0x1fd425b80110fe1 0x437085e307d2 0x12dc56187f08023 0x1c6455e82b707d2))) (q (q (w 0x1b8c3fa40338c32 0x6c30284750146 0x84466184810b9e 0xcc196832b0046) (w 0x5401687870f4e 0x4003800b0fda 0x8bc48b402395b6 0x10bc135857b0032)) (q (w 0xfb42af85d30b36 0x132c1878acd06e6 0x8c0e987c7003a 0x200c2a8858b0ff2) (w 0xda43b686150d3a 0x1fb400a802d0f0e 0x8e00080070016 0x4429a846d0c11))))) (q (q (q (q (w 0xb43c38803005e 0x1c00587ed002a 0x4600080231912 0xe5c00e8cfb1001) (w 0x322400881d30f8e 0x200c1b4876d0046 0x1fb40058007002a 0x5628380118002)) (q (w 0x8425b8c230d85 0x7a00ec0011366 0xa0c0eb87a7095a 0x743f8801f98b6) (w 0x2d6c00a8011000e 0x400585811366 0x643068c66803b 0x1f1c0e987a71392))) (q (q (w 0x200401080f50996 0x74401800d000e 0x4400a8617143e 0x5414e80010fda) (w 0x200200ec00b0022 0x743f8829d003e 0x4400a80070002 0x1a6446840078016)) (q (w 0x1fd401284c08017 0x6a008c7c7061e 0x7dc5094015800a 0x1fe43fe85230032) (w 0x283a00dc0011002 0x1484509401d93ae 0x2bc0558266803f 0x8401387868043)))) (q (q (q (w 0x185434e801903ee 0x43fc80070036 0x2cb45228a128037 0x27aa011c57d0166) (w 0x6427a87f11206 0x40c68a3b0ff2 0x18a2012c007002a 0x16dc1818945008a)) (q (w 0x1fd400a8a0f0016 0x7dc011800b8c16 0x6344df86170032 0x1a041f981ce8047) (w 0x7dc16b812109be 0x4ac0b981710032 0x5414783fd0426 0x2a5a013c1830fce))) (q (q (w 0x1fe4002870b003e 0x14fc2a185ca803f 0xd241fb8289130e 0x4ac16b82d507d6) (w 0x7c3d389d1142a 0x640fb84f50fe2 0x200c5768011004e 0x1ff401287f50046)) (q (w 0x17a43fc87e70fda 0x185435b83690eda 0x40c68a3b12c6 0x7e00d8007002a) (w 0x14dc33f8021039d 0x4c416b81730242 0x1a743f3828f0426 0x1fe400c81f70232))))))) (q (q (q (q (q (w 0x60c3fa86150d6e 0x200c3f680250022 0x5400d801f16b6 0x2a5a010c001000e) (w 0x8e177802b1786 0xa0c41e82d91af1 0x8c4e88d5d05aa 0x8427a87f10422)) (q (w 0x640fb80250022 0x1adc00f8b5b1006 0x540df801b0c2a 0x43fc87ed000e) (w 0x2e3446040118a0e 0x27e4480401b85b2 0x2c01a8beb003f 0xa3c0c68617137e))) (q (q (w 0x40088c890fda 0x1f40704021800e 0x843fe857503e2 0x4464480070bc2) (w 0x27bc0c640218002 0x1fb401089d7051e 0x8600080111912 0x2f8411d8be50c51)) (q (w 0x1812011c60b128a 0x2a5c5e4853b181a 0x8c3d2402585de 0xed401a80251aba) (w 0x63430b89bf0016 0x8e6448005037e 0xa3c608817f003d 0x32240c689bf0fda)))) (q (q (q (w 0xe8c5e4401f8002 0x8b42db855d0c0a 0xbbc2af82fd0ba6 0x1e9426588c5061e) (w 0x194c00f80258f8e 0x200c1b4876d0c2a 0x1c3f68023051e 0x4401080011912)) (q (w 0x93416c8a38803f 0x7c29a800f13a2 0xa3c0028025167a 0x1fb401187231006) (w 0x194c1b4876d0042 0x40088c890c2a 0x1fd2007c007002a 0x6344df800f1a52))) (q (q (w 0x443f68c89002a 0x249a007c001000e 0xcbc0ba826b0092 0x1a0c20082d90cd6) (w 0x16413989e10e72 0x1264004880313ae 0x1db411a87f70fce 0x26fc30a869d06d2)) (q (w 0x200430b8a1f031a 0x1f1c3a9830502ae 0x1fd4005801c8013 0x1d4c68a81850012) (w 0x340df828f1496 0x26fc30a86b70c2e 0x544008473031a 0x3469980028013))))) (q (q (q (q (w 0x1fb40078617143e 0x1d4a00ec0010032 0x27b200fc6c1030a 0x43f680370052) (w 0x160403e80728043 0x7c0108c111846 0x6fc00e87c70f0a 0x3c004800d0022)) (q (w 0x400380190fda 0xa0c00d832e803b 0x12cc1c483b88037 0x319c30785fa8043) (w 0x287c643832f05b2 0x8e40188010c2e 0xcbc6528911010d 0x8c0f482e501fa))) (q (q (w 0x8d4010815713da 0x2cf400d8d5d01aa 0x308c2398005037e 0x244018cd70ffa) (w 0x185c50f800d1002 0x37044624005802a 0x143e387850996 0x744018cd70ffa)) (q (w 0x287c1b4876d001a 0x643f6800f0c2e 0x160088001000e 0x25140228d330c55) (w 0x263058617143e 0x4c1c4874901e1 0x12fc00f84f1060a 0xc0c4f281cb17aa)))) (q (q (q (w 0x1a7400682350f8e 0x26140c689630c2a 0x542398617143e 0x2bc15e40138fea) (w 0x308c59e801b0f0e 0x244018cd70ffa 0x200423980050026 0x343f68011037e)) (q (w 0x185c50f86150d3a 0x54000800f0032 0xd40184005800e 0xc24687a48013) (w 0x174633855f0e6e 0x343f680110012 0x1c0008617143e 0x287c3f6800d002e))) (q (q (w 0x400780190c2e 0x185a001c011000a 0x260c689bf0016 0x1c84022830513c9) (w 0x24633855f0be6 0x287c3f6800d046a 0x1c00780190c2e 0x400187f5000a)) (w 0x185c50f8005002e 0x43f6800f001a 0x1faa001c0190022 0x30002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h40 h48 h55 h59 h61 h95 h96 h97 h112 h113
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2253289 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3979 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z941,Z2080,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z300,Z4112,Z300,Z300⟩,Z1227,Z2252,Z3471⟩,⟨Z504,(R (R Z1471 u31 31) u61 61),(R u48 (R u40 Z2453 40) 48),Z3722⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z1839 98),Z2794,Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4020 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),(R Z2112 u97 97),Z3222⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4132,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R (R (R Z1287 u81 81) u91 91) u93 93),(R Z2299 u61 61),Z3546⟩,⟨Z532,(R Z1551 u93 93),Z2647,Z3786⟩,⟨Z717,Z1882,Z2912,Z3916⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4042 u91 91),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),(R u98 Z2157 98),Z3319⟩,⟨⟨(R Z404 u104 104),Z4163,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u82 Z1331 82),Z2339,Z3589⟩,⟨Z600,(R u98 Z1739 98),Z2690,Z3816⟩,⟨Z778,(R u98 Z1936 98),Z2972,Z3937⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4063 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1141,(R (R Z2217 u111 111) u123 123),Z3417⟩,⟨(R u65 Z443 65),(R Z1415 u32 32),(R Z2378 u112 112),Z3642⟩,⟨Z625,Z1789,Z2755,Z3859⟩,⟨(R u18 Z891 18),(R (R Z2010 u111 111) u119 119),(R Z3013 u114 114),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3985 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z971 18),Z2089,(R Z3123 u128 128)⟩,⟨⟨Z310,Z4118,Z310,Z310⟩,Z1236,Z2259,Z3493⟩,⟨Z513,Z1507,(R (R u113 (R (R Z2538 u81 81) u97 97) 113) u114 114),Z3737⟩,⟨Z683,Z1852,(R Z2805 u114 114),Z3898⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4026 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1012 82),(R u34 Z2119 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,(R u18 Z1297 18),Z2309,Z3560⟩,⟨(R (R Z561 u79 79) u91 91),(R u96 (R u95 Z1637 95) 96),Z2656,Z3792⟩,⟨Z721,Z1892,(R (R Z2935 u59 59) u61 61),Z3920⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4047 u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),Z2166,Z3327⟩,⟨⟨(R u1 Z411 1),Z4167,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1343,(R u48 Z2344 48),Z3598⟩,⟨Z611,Z1754,(R Z2694 u114 114),Z3828⟩,⟨(R u48 Z790 48),(R u98 Z1949 98),Z2990,Z3941⟩⟩,⟨⟨⟨Z244,Z4083,Z244,Z244⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3439⟩,⟨(R u65 Z450 65),Z1436,(R u63 (R u48 Z2388 48) 63),Z3668⟩,⟨Z631,(R Z1795 u97 97),Z2767,Z3866⟩,⟨(R u82 Z910 82),(R u48 (R u40 Z2020 40) 48),Z3071,(R (R Z3963 u79 79) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4005,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z983 18),Z2096,Z3196⟩,⟨⟨Z317,Z4122,Z317,Z317⟩,Z1251,(R Z2271 u112 112),Z3500⟩,⟨Z519,(R Z1526 u32 32),(R u34 (R u18 Z2561 18) 34),Z3745⟩,⟨Z702,Z1866,(R u40 Z2875 40),Z3906⟩⟩,⟨⟨⟨Z139,(R Z4031 u87 87),Z139,Z139⟩,Z1032,(R u34 Z2134 34),(R u63 Z3265 63)⟩,⟨⟨Z380,Z4155,Z380,Z380⟩,Z1311,(R (R Z2325 u111 111) u125 125),Z3575⟩,⟨Z571,(R u34 (R u1 Z1663 1) 34),Z2671,Z3800⟩,⟨Z726,(R Z1901 u97 97),Z2948,Z3926⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4053 u93 93),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1113 82),(R Z2191 u59 59),Z3337⟩,⟨(R u1 Z423 1),(R (R Z1363 u31 31) u59 59),Z2362,Z3613⟩,⟨Z615,Z1768,Z2700,Z3837⟩,⟨Z814,(R u40 Z1959 40),Z2995,Z3947⟩⟩,⟨⟨⟨Z281,Z4097,Z281,Z281⟩,Z1192,(R u48 Z2228 48),Z3456⟩,⟨Z460,Z1440,(R u63 Z2396 63),Z3697⟩,⟨Z637,(R u34 Z1802 34),Z2778,Z3875⟩,⟨Z924,(R u48 (R u40 Z2029 40) 48),(R Z3092 u59 59),(R Z3969 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),Z2103,(R Z3200 u61 61)⟩,⟨⟨Z322,Z4128,Z322,Z322⟩,Z1271,Z2276,Z3539⟩,⟨Z528,(R u96 Z1541 96),(R (R Z2619 u55 55) u59 59),Z3762⟩,⟨Z711,Z1875,(R (R Z2907 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨Z184,(R Z4036 u91 91),Z184,Z184⟩,Z1048,(R u98 Z2148 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z400,Z4159,Z400,Z400⟩,(R u82 Z1323 82),(R u48 Z2330 48),Z3581⟩,⟨Z593,(R u34 Z1723 34),Z2680,Z3806⟩,⟨(R Z748 u31 31),(R u34 Z1911 34),Z2966,Z3932⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4059 u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1121 82),Z2198,Z3385⟩,⟨(R u65 Z434 65),Z1394,Z2374,Z3635⟩,⟨Z619,Z1778,(R (R (R Z2726 u49 49) u55 55) u61 61),Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3004,Z3953⟩⟩,⟨⟨⟨Z289,Z4108,Z289,Z289⟩,(R u96 Z1223 96),(R u48 Z2236 48),Z3464⟩,⟨Z489,Z1455,(R u63 Z2402 63),Z3716⟩,⟨Z653,(R u34 Z1815 34),Z2783,Z3882⟩,⟨Z936,Z2067,Z3111,(R Z3975 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3980 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R Z964 u81 81) u87 87) u91 91),Z2083,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z302,Z4113,Z302,Z302⟩,(R u96 Z1228 96),Z2253,Z3488⟩,⟨(R Z509 u66 66),(R (R Z1473 u31 31) u61 61),(R u48 Z2458 48),Z3724⟩,⟨Z671,(R u98 Z1840 98),Z2795,Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4022 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),(R Z2114 u97 97),Z3223⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4141,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,Z1288,(R Z2300 u61 61),Z3550⟩,⟨Z542,(R u96 (R u95 Z1633 95) 96),Z2652,Z3787⟩,⟨Z718,Z1886,Z2922,Z3917⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4044 u91 91),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),(R u98 Z2158 98),Z3321⟩,⟨⟨(R Z405 u104 104),Z4164,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u82 Z1332 82),(R u48 Z2341 48),Z3591⟩,⟨Z605,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2691,Z3817⟩,⟨(R u48 Z781 48),(R u98 Z1937 98),Z2977,Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4064 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2218 u111 111),Z3432⟩,⟨(R u65 Z446 65),(R Z1420 u32 32),(R Z2379 u112 112),Z3644⟩,⟨Z626,Z1790,Z2757,Z3860⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 (R u40 Z2013 40) 48),(R Z3015 u114 114),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3993,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z972 18),Z2091,Z3177⟩,⟨⟨Z314,Z4119,Z314,Z314⟩,Z1242,Z2265,Z3495⟩,⟨Z515,Z1508,(R (R u113 (R (R Z2539 u81 81) u97 97) 113) u114 114),Z3738⟩,⟨Z690,Z1854,Z2859,(R Z3900 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4028 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u40 Z362 40),Z4151,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u18 Z1299 18),Z2311,Z3566⟩,⟨(R (R Z563 u79 79) u91 91),(R u96 (R u95 Z1638 95) 96),Z2664,Z3793⟩,⟨Z722,Z1893,(R (R (R Z2938 u49 49) u59 59) u61 61),(R Z3922 u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4048 u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1103 82),Z2170,Z3328⟩,⟨(R u1 Z414 1),Z1344,(R u48 Z2345 48),Z3601⟩,⟨Z612,Z1763,(R Z2696 u114 114),Z3830⟩,⟨(R u48 Z792 48),(R u98 Z1950 98),Z2991,(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z275,Z4091,Z275,Z275⟩,Z1182,(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨(R u65 Z452 65),(R u96 Z1437 96),(R u63 (R u48 Z2390 48) 63),Z3670⟩,⟨Z632,(R Z1796 u97 97),Z2768,Z3868⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 (R u40 Z2025 40) 48),Z3085,(R (R Z3964 u79 79) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4007,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),Z2097,Z3197⟩,⟨⟨Z318,Z4123,Z318,Z318⟩,Z1256,(R Z2272 u112 112),Z3505⟩,⟨Z522,(R u96 Z1538 96),Z2594,Z3756⟩,⟨Z703,Z1867,(R Z2881 u55 55),Z3907⟩⟩,⟨⟨⟨Z172,(R Z4032 u87 87),Z172,Z172⟩,Z1037,(R u34 Z2135 34),(R u63 Z3266 63)⟩,⟨⟨Z382,Z4156,Z382,Z382⟩,(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3577⟩,⟨Z575,(R u34 (R u1 Z1666 1) 34),Z2673,Z3801⟩,⟨Z729,(R Z1903 u97 97),(R u113 Z2958 113),Z3928⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4054 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1114 82),(R Z2193 u59 59),Z3339⟩,⟨(R u1 Z424 1),(R (R Z1364 u31 31) u59 59),Z2363,Z3620⟩,⟨Z616,Z1769,(R (R (R Z2721 u49 49) u55 55) u61 61),Z3840⟩,⟨(R u96 Z815 96),(R u40 Z1962 40),Z2997,Z3949⟩⟩,⟨⟨⟨Z282,Z4103,Z282,Z282⟩,(R Z1203 u32 32),(R u48 Z2229 48),Z3460⟩,⟨Z472,(R Z1444 u91 91),(R u63 Z2398 63),Z3703⟩,⟨Z638,(R u40 (R u34 Z1810 34) 40),Z2779,Z3879⟩,⟨Z926,(R u48 (R u40 Z2031 40) 48),(R Z3093 u59 59),(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4015,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),Z2106,(R Z3201 u61 61)⟩,⟨⟨Z323,Z4129,Z323,Z323⟩,(R (R (R Z1282 u81 81) u91 91) u93 93),Z2281,Z3540⟩,⟨Z529,(R u96 Z1542 96),(R (R (R Z2620 u49 49) u55 55) u59 59),Z3763⟩,⟨Z714,Z1877,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3913⟩⟩,⟨⟨⟨Z185,(R Z4038 u91 91),Z185,Z185⟩,(R (R (R Z1070 u81 81) u87 87) u93 93),(R u98 Z2151 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R Z401 u104 104),Z4160,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1325 82),(R u48 Z2331 48),Z3582⟩,⟨Z594,(R u34 (R Z1729 u2 2) 34),Z2681,Z3809⟩,⟨(R Z749 u31 31),(R u40 (R u34 Z1916 34) 40),Z2968,Z3934⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4060 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1126,Z2200,Z3390⟩,⟨(R u65 Z437 65),Z1398,Z2375,Z3637⟩,⟨Z621,Z1779,(R u113 Z2732 113),Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2006 u104 104) u111 111),Z3007,Z3955⟩⟩,⟨⟨⟨Z293,Z4109,Z293,Z293⟩,Z1224,(R u48 Z2240 48),Z3465⟩,⟨Z491,Z1464,(R u48 (R u40 Z2446 40) 48),Z3718⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z1827 98),Z2787,Z3883⟩,⟨Z937,Z2070,Z3112,(R Z3976 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3981 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z969 u81 81) u87 87) u91 91),Z2086,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z308,Z4114,Z308,Z308⟩,(R Z1231 u87 87),Z2257,Z3489⟩,⟨(R Z510 u66 66),Z1500,(R u113 Z2525 113),Z3733⟩,⟨Z674,(R u98 Z1841 98),(R Z2802 u114 114),Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4023 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1010 82),(R Z2115 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4143,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,(R u18 Z1290 18),(R Z2302 u61 61),Z3551⟩,⟨Z547,(R u96 (R u95 Z1634 95) 96),Z2654,Z3789⟩,⟨Z719,Z1887,(R (R (R Z2933 u49 49) u59 59) u61 61),Z3918⟩⟩,⟨⟨⟨Z194,(R Z4045 u91 91),Z194,Z194⟩,(R u18 Z1087 18),(R u98 Z2160 98),Z3323⟩,⟨⟨Z406,Z4165,Z406,Z406⟩,(R u82 Z1334 82),(R u48 Z2342 48),Z3595⟩,⟨Z606,Z1746,Z2692,Z3823⟩,⟨(R u48 Z784 48),(R u98 Z1938 98),Z2978,Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4079,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3434⟩,⟨(R u65 Z447 65),(R u96 Z1432 96),(R Z2381 u112 112),Z3651⟩,⟨Z628,Z1791,Z2761,Z3861⟩,⟨(R u82 Z906 82),(R u48 (R u40 Z2016 40) 48),(R Z3016 u114 114),Z3960⟩⟩⟩,⟨⟨⟨⟨Z88,Z3995,Z88,Z88⟩,(R u18 Z974 18),Z2093,Z3194⟩,⟨⟨Z315,Z4120,Z315,Z315⟩,Z1247,Z2269,Z3496⟩,⟨Z517,Z1509,(R u34 (R u18 Z2557 18) 34),Z3739⟩,⟨Z694,Z1855,(R u40 Z2871 40),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4029 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨⟨(R u40 Z363 40),Z4153,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u18 Z1303 18),Z2320,Z3572⟩,⟨(R (R Z564 u79 79) u91 91),(R u96 (R u95 Z1640 95) 96),Z2665,Z3794⟩,⟨Z723,Z1894,(R u113 Z2946 113),(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4049 u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1107 82),Z2172,Z3333⟩,⟨(R u1 Z417 1),Z1349,Z2354,Z3602⟩,⟨Z613,Z1764,(R Z2697 u114 114),Z3833⟩,⟨(R u48 Z795 48),(R Z1955 u104 104),Z2992,(R Z3944 u91 91)⟩⟩,⟨⟨⟨Z276,Z4093,Z276,Z276⟩,Z1186,Z2223,Z3451⟩,⟨Z455,(R u96 Z1438 96),(R u63 (R u48 Z2392 48) 63),Z3684⟩,⟨Z633,Z1799,Z2773,Z3873⟩,⟨Z917,(R u48 (R u40 Z2026 40) 48),Z3086,(R (R Z3965 u79 79) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4009,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z986 18),Z2100,(R Z3198 u61 61)⟩,⟨⟨Z319,Z4125,Z319,Z319⟩,Z1259,(R Z2274 u112 112),Z3524⟩,⟨Z524,(R u96 Z1539 96),(R (R (R Z2615 u49 49) u55 55) u59 59),Z3758⟩,⟨Z705,Z1872,Z2898,Z3908⟩⟩,⟨⟨⟨Z175,(R Z4033 u87 87),Z175,Z175⟩,Z1038,(R u34 Z2137 34),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z385,Z4157,Z385,Z385⟩,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3578⟩,⟨Z588,(R u34 (R u1 Z1668 1) 34),Z2678,Z3803⟩,⟨Z735,Z1905,(R (R Z2961 u123 123) u125 125),Z3929⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4055 u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1115 82),(R Z2195 u59 59),Z3341⟩,⟨(R u1 Z426 1),(R (R Z1366 u31 31) u59 59),Z2364,Z3632⟩,⟨Z617,Z1770,(R (R (R Z2722 u49 49) u55 55) u61 61),Z3841⟩,⟨(R u96 Z817 96),(R u40 Z1965 40),Z2998,Z3950⟩⟩,⟨⟨⟨Z287,Z4104,Z287,Z287⟩,(R Z1208 u32 32),(R u48 Z2230 48),Z3462⟩,⟨(R Z484 u2 2),Z1452,(R u63 Z2399 63),Z3704⟩,⟨Z640,(R u40 (R u34 Z1811 34) 40),Z2781,Z3880⟩,⟨Z934,Z2064,(R Z3094 u59 59),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4017 u87 87) u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1000 82),Z2109,Z3220⟩,⟨⟨Z330,Z4130,Z330,Z330⟩,(R (R (R Z1283 u81 81) u91 91) u93 93),Z2283,Z3543⟩,⟨Z530,Z1545,(R u113 Z2623 113),Z3764⟩,⟨Z715,Z1880,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3914⟩⟩,⟨⟨⟨Z186,(R Z4039 u91 91),Z186,Z186⟩,Z1076,(R u98 Z2152 98),Z3317⟩,⟨⟨(R Z402 u104 104),Z4161,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1328 82),(R u48 Z2332 48),Z3585⟩,⟨Z595,(R u98 Z1735 98),Z2682,Z3810⟩,⟨(R Z750 u31 31),(R u40 (R u34 Z1917 34) 40),Z2969,Z3935⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4061 u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1130,Z2205,Z3408⟩,⟨(R u65 Z440 65),Z1403,(R Z2376 u112 112),Z3639⟩,⟨Z622,Z1780,(R (R Z2750 u119 119) u125 125),Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3010,Z3956⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4110,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1225 96),(R u48 Z2241 48),Z3467⟩,⟨Z497,(R (R Z1469 u31 31) u61 61),(R u48 Z2448 48),Z3719⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1828 98),Z2788,Z3884⟩,⟨Z938,Z2076,Z3113,(R Z3977 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3983 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z2088,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z309,Z4116,Z309,Z309⟩,Z1235,Z2258,Z3491⟩,⟨Z512,Z1506,(R (R u113 (R (R Z2537 u81 81) u97 97) 113) u114 114),Z3735⟩,⟨Z678,(R Z1850 u104 104),(R Z2804 u114 114),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4024 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1011 82),Z2117,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4145,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R u18 Z1293 18),Z2307,Z3553⟩,⟨(R (R Z559 u79 79) u91 91),(R u96 (R u95 Z1635 95) 96),Z2655,Z3791⟩,⟨Z720,Z1888,(R (R (R Z2934 u49 49) u59 59) u61 61),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4046 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1089 18),(R u98 Z2161 98),Z3325⟩,⟨⟨(R u1 Z408 1),Z4166,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1337,(R u48 Z2343 48),Z3596⟩,⟨Z607,Z1751,Z2693,Z3826⟩,⟨(R u48 Z786 48),(R u98 Z1948 98),Z2989,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4081,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2220 u123 123),Z3437⟩,⟨(R u65 Z449 65),(R u96 Z1433 96),(R u63 (R u48 Z2385 48) 63),Z3661⟩,⟨Z630,Z1792,Z2762,Z3863⟩,⟨(R u82 Z907 82),(R u48 (R u40 Z2019 40) 48),(R Z3017 u114 114),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3997,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z981 18),Z2094,Z3195⟩,⟨⟨Z316,Z4121,Z316,Z316⟩,Z1248,(R Z2270 u112 112),Z3498⟩,⟨Z518,Z1510,(R u34 (R u18 Z2560 18) 34),Z3741⟩,⟨Z695,Z1860,Z2872,(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4030 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,(R u34 Z2131 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u40 Z373 40),Z4154,(R u40 Z373 40),(R u40 Z373 40)⟩,(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3574⟩,⟨Z565,(R (R u96 Z1658 96) u128 128),Z2670,Z3799⟩,⟨Z725,Z1898,(R u113 Z2947 113),(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4051 u93 93),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),Z2174,Z3335⟩,⟨(R u1 Z421 1),Z1355,Z2361,Z3603⟩,⟨Z614,Z1766,(R Z2699 u114 114),Z3835⟩,⟨(R Z798 u32 32),Z1958,Z2994,(R Z3945 u93 93)⟩⟩,⟨⟨⟨Z277,Z4095,Z277,Z277⟩,Z1189,(R u48 Z2224 48),Z3452⟩,⟨Z459,(R u96 Z1439 96),(R u63 Z2394 63),Z3686⟩,⟨Z634,(R u40 (R u34 Z1800 34) 40),Z2776,Z3874⟩,⟨Z922,(R u48 (R u40 Z2028 40) 48),Z3087,(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4011,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),Z2102,(R Z3199 u61 61)⟩,⟨⟨Z320,Z4127,Z320,Z320⟩,Z1260,(R Z2275 u112 112),Z3538⟩,⟨Z525,(R u96 Z1540 96),(R (R (R Z2616 u49 49) u55 55) u59 59),Z3759⟩,⟨Z706,Z1874,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3910⟩⟩,⟨⟨⟨Z176,(R (R Z4034 u91 91) u93 93),Z176,Z176⟩,Z1043,(R u98 Z2145 98),(R u63 Z3269 63)⟩,⟨⟨Z391,Z4158,Z391,Z391⟩,(R u82 Z1322 82),Z2329,Z3579⟩,⟨Z590,(R u34 Z1720 34),Z2679,Z3805⟩,⟨(R Z747 u31 31),(R u40 (R u34 Z1906 34) 40),Z2965,Z3930⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4057 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1120 82),(R Z2196 u59 59),Z3384⟩,⟨Z429,(R (R Z1367 u31 31) u59 59),Z2365,Z3633⟩,⟨Z618,Z1777,(R (R Z2724 u55 55) u61 61),Z3847⟩,⟨(R u96 Z820 96),(R Z1984 u55 55),Z3003,Z3951⟩⟩,⟨⟨⟨Z288,Z4106,Z288,Z288⟩,(R u96 Z1222 96),(R u48 Z2235 48),Z3463⟩,⟨Z486,Z1453,(R u63 Z2401 63),Z3706⟩,⟨Z651,(R u40 (R u34 Z1812 34) 40),Z2782,Z3881⟩,⟨Z935,Z2065,(R Z3096 u59 59),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4018 u87 87) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1007 82),(R Z2111 u97 97),Z3221⟩,⟨⟨Z333,Z4131,Z333,Z333⟩,(R (R Z1286 u81 81) u93 93),(R Z2297 u61 61),Z3545⟩,⟨Z531,Z1546,(R (R Z2645 u119 119) u123 123),Z3784⟩,⟨Z716,Z1881,(R (R Z2911 u104 104) u128 128),Z3915⟩⟩,⟨⟨⟨Z187,(R Z4040 u91 91),Z187,Z187⟩,(R u18 Z1077 18),(R u98 Z2154 98),Z3318⟩,⟨⟨(R Z403 u104 104),Z4162,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u82 Z1329 82),(R u48 Z2333 48),Z3586⟩,⟨Z599,(R u98 Z1736 98),Z2683,Z3813⟩,⟨Z777,(R u40 (R u34 Z1918 34) 40),Z2971,Z3936⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4062 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1132,Z2211,Z3412⟩,⟨(R u65 Z441 65),Z1404,(R Z2377 u112 112),Z3641⟩,⟨Z624,Z1781,Z2753,Z3858⟩,⟨(R u18 Z890 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3012 u114 114),Z3957⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4111,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1226 96),(R u48 Z2242 48),Z3469⟩,⟨Z498,(R (R Z1470 u31 31) u61 61),(R u48 (R u40 Z2450 40) 48),Z3721⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1829 98),Z2793,Z3885⟩,⟨Z940,Z2077,Z3117,(R Z3978 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
