import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s1093859 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1666395090623021106) (lf 1138823) (lf 1138823)) (node (lf 1417385) (lf 3391859) (lf 1417385) (lf 1417385)) (lf 101167352135846) (lf 5704933397)) (node (node (lf 13624270987) (lf 16712114409) (lf 13624270987) (lf 13624270987)) (node (lf 15637815465) (lf 10200793112) (lf 15637815465) (lf 15637815465)) (lf 102816351084699) (lf 8120901657)) (node (node (lf 100615582834835) (lf 3482023) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906349229) (lf 15704342558) (lf 15906349229) (lf 15906349229)) (lf 532511) (lf 1089999767986790562)) (node (node (lf 2214846481) (lf 3375457) (lf 2214846481) (lf 2214846481)) (node (lf 133603213631667) (lf 16241279040) (lf 133603213631667) (lf 133603213631667)) (lf 128656552321162) (lf 1630361895557480490))) (node (node (node (lf 1335435) (lf 133605831098546) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 3375481) (lf 1368103) (lf 1368103)) (lf 1515577) (lf 16443449557)) (node (node (lf 96216999387275) (lf 2072701) (lf 96216999387275) (lf 96216999387275)) (node (lf 102816082665643) (lf 286750) (lf 102816082665643) (lf 102816082665643)) (lf 102816283967642) (lf 14765605018)) (node (node (lf 118209782145159) (lf 3326245) (lf 118209782145159) (lf 118209782145159)) (node (lf 96768768688294) (lf 524323) (lf 96768768688294) (lf 96768768688294)) (lf 11806208974138999439392) (lf 1892455)) (node (node (lf 2214797329) (lf 3359079) (lf 2214797329) (lf 2214797329)) (lf 12416622771) (lf 1504246261309063182) (lf 1941613))) (node (node (node (lf 11208351879) (lf 139104664576181) (lf 11208351879) (lf 11208351879)) (node (lf 127005875314855) (lf 3539321) (lf 127005875314855) (lf 127005875314855)) (lf 136901614297269) (lf 1540279456911376406)) (node (node (lf 10403111059) (lf 1711436585126035516) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 12482723870) (lf 129205167055019) (lf 129205167055019)) (lf 139100906021045) (lf 12839492372788570325020)) (node (node (lf 102814874558611) (lf 3227973) (lf 102814874558611) (lf 102814874558611)) (node (lf 1450033) (lf 12482773050) (lf 1450033) (lf 1450033)) (lf 56630151028807) (lf 127558852821158)) (node (node (lf 352291) (lf 3457387) (lf 352291) (lf 352291)) (lf 12685090997) (lf 5436465169) (lf 1135037413527748780))) (node (node (node (lf 13356032135) (lf 1693419988130267224) (lf 13356032135) (lf 13356032135)) (node (lf 3825606697) (lf 3441021) (lf 3825606697) (lf 3825606697)) (lf 1116994424494424216) (lf 1777753)) (node (node (lf 14161436819) (lf 2072825) (lf 14161436819) (lf 14161436819)) (node (lf 11879686315) (lf 14362001438) (lf 11879686315) (lf 11879686315)) (lf 1135011022027194524) (lf 1859683)) (node (node (lf 12550627467) (lf 3440975) (lf 12550627467) (lf 12550627467)) (node (lf 97318323159184) (lf 827456) (lf 97318323159184) (lf 97318323159184)) (lf 5973352521) (lf 8121032807)) (node (node (lf 1859747) (lf 3482023) (lf 1859747) (lf 1859747)) (lf 101717107957911) (lf 133605092909203) (lf 202317119488048)))) (node (node (node (node (lf 1204359) (lf 134706483585203) (lf 1204359) (lf 1204359)) (node (lf 1482921) (lf 3424627) (lf 1482921) (lf 1482921)) (lf 101167352135830) (lf 14832804051)) (node (node (lf 11476885643) (lf 16712016057) (lf 11476885643) (lf 11476885643)) (node (lf 15637881001) (lf 10201071640) (lf 15637881001) (lf 15637881001)) (lf 103366643826858) (lf 1117012018828214424)) (node (node (lf 100615582834823) (lf 3547567) (lf 100615582834823) (lf 100615582834823)) (node (lf 1433647) (lf 16241279006) (lf 1433647) (lf 1433647)) (lf 483359) (lf 1876195)) (node (node (lf 4362346527) (lf 3440993) (lf 4362346527) (lf 4362346527)) (node (lf 133602945163411) (lf 16643981376) (lf 133602945163411) (lf 133602945163411)) (lf 6241755211) (lf 129758144512170))) (node (node (node (lf 1335443) (lf 2007157) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 3424633) (lf 100617059377319) (lf 100617059377319)) (lf 66524279136281) (lf 16443482325)) (node (node (lf 96216999387271) (lf 1711436585663037532) (lf 96216999387271) (lf 96216999387271)) (node (lf 96218878664843) (lf 1335326) (lf 96218878664843) (lf 96218878664843)) (lf 1548349) (lf 14094516378)) (node (node (lf 963853893275631750) (lf 3309867) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 96768768688270) (lf 1335360) (lf 96768768688270) (lf 96768768688270)) (lf 11953940565911115726914) (lf 1612345848116297798)) (node (node (lf 4362346521) (lf 3408231) (lf 4362346521) (lf 4362346521)) (lf 12685058227) (lf 1504246261309030414) (lf 8389501035))) (node (node (node (lf 13355835527) (lf 9150688575524852891828) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 3375485) (lf 100617059360903) (lf 100617059360903)) (lf 101717107875993) (lf 118761685926038)) (node (node (lf 12013723795) (lf 16980353213) (lf 12013723795) (lf 12013723795)) (node (lf 129204361715851) (lf 524318) (lf 129204361715851) (lf 129204361715851)) (lf 103916399599773) (lf 193520221224992)) (node (node (lf 102814874558603) (lf 3293509) (lf 102814874558603) (lf 102814874558603)) (node (lf 4362477585) (lf 548928) (lf 4362477585) (lf 4362477585)) (lf 56630687899719) (lf 127558852591782)) (node (node (lf 1368227) (lf 3375473) (lf 1368227) (lf 1368227)) (lf 16443187381) (lf 663625) (lf 202317388120144))) (node (node (node (lf 1138699) (lf 1693419988130267192) (lf 1138699) (lf 1138699)) (node (lf 12416524455) (lf 3383707) (lf 12416524455) (lf 12416524455)) (lf 103916399648939) (lf 8120901719)) (node (node (lf 954862087519248530) (lf 2064632) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992683) (lf 827422) (lf 12684992683) (lf 12684992683)) (lf 532539) (lf 63229100089443)) (node (node (lf 51131384569877) (lf 3359063) (lf 51131384569877) (lf 51131384569877)) (node (lf 1466419) (lf 1876032) (lf 1466419) (lf 1466419)) (lf 14564270279) (lf 7047274569)) (node (node (lf 10773348927599370633250) (lf 3506545) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 101717107859607) (lf 1089988771796639890) (lf 1990771)))) (node (node (node (node (lf 1335431) (lf 134156727894194) (lf 1335431) (lf 1335431)) (node (lf 1482925) (lf 3473779) (lf 1482925) (lf 1482925)) (lf 101167352037526) (lf 16443416787)) (node (node (lf 13624369291) (lf 16711884985) (lf 13624369291) (lf 13624369291)) (node (lf 1400875) (lf 10469228572) (lf 1400875) (lf 1400875)) (lf 103366643826842) (lf 14832787611)) (node (node (lf 118209782161559) (lf 3383707) (lf 118209782161559) (lf 118209782161559)) (node (lf 97318524510375) (lf 16643981342) (lf 97318524510375) (lf 97318524510375)) (lf 450591) (lf 1941733)) (node (node (lf 35736342732817) (lf 3490145) (lf 35736342732817) (lf 35736342732817)) (node (lf 4094107701) (lf 16912449600) (lf 4094107701) (lf 4094107701)) (lf 6241787981) (lf 129758144315562))) (node (node (node (lf 89070240874630) (lf 68727597867123) (lf 89070240874630) (lf 89070240874630)) (node (lf 96218610196615) (lf 3449251) (lf 96218610196615) (lf 96218610196615)) (lf 66524816023577) (lf 1761367)) (node (node (lf 79174434898054) (lf 1711436585663037500) (lf 79174434898054) (lf 79174434898054)) (node (lf 102815948431499) (lf 11677319198) (lf 102815948431499) (lf 102815948431499)) (lf 68723839311931) (lf 1810525)) (node (node (lf 84628054252200188107210772) (lf 3522881) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96768768655502) (lf 11677466670) (lf 96768768655502) (lf 96768768655502)) (lf 1745101) (lf 1612345848116297766)) (node (node (lf 4362346513) (lf 3359083) (lf 4362346513) (lf 4362346513)) (lf 12148170901) (lf 663631) (lf 7315742797))) (node (node (node (lf 11208417415) (lf 9298262528114529304756) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 3391869) (lf 127005875364007) (lf 127005875364007)) (lf 136901614297257) (lf 118761685827734)) (node (node (lf 14161207443) (lf 139104664395965) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 548894) (lf 1417261) (lf 1417261)) (lf 139100906021037) (lf 193519952724000)) (node (node (lf 12550643867) (lf 3342661) (lf 12550643867) (lf 12550643867)) (node (lf 97318524526737) (lf 639040) (lf 97318524526737) (lf 97318524526737)) (lf 56630687948871) (lf 127008761233574)) (node (node (lf 1400995) (lf 3408241) (lf 1400995) (lf 1400995)) (lf 16443220149) (lf 663569) (lf 202317388120112))) (node (node (node (lf 10403045515) (lf 1693419988130136120) (lf 10403045515) (lf 10403045515)) (node (lf 15637749927) (lf 9663922192) (lf 15637749927) (lf 15637749927)) (lf 103916399648923) (lf 5973401625)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 1875998) (lf 12685025453) (lf 12685025453)) (lf 532535) (lf 1053968771944571042)) (node (node (lf 2214846493) (lf 3244381) (lf 2214846493) (lf 2214846493)) (node (lf 102816619602099) (lf 15435874368) (lf 102816619602099) (lf 102816619602099)) (lf 1663051) (lf 1630362445917470794)) (node (node (lf 1384611) (lf 3539313) (lf 1384611) (lf 1384611)) (lf 100617327796375) (lf 1744981) (lf 1666395641519816786)))) (node (node (node (node (lf 1204363) (lf 134156727763122) (lf 1204363) (lf 1204363)) (node (lf 1026919682631073954) (lf 3252619) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 100617260679318) (lf 14295916693)) (node (node (lf 1171471) (lf 1121530463204868280) (lf 1171471) (lf 1171471)) (node (lf 90067113590792198824411146) (lf 10469507100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 103366643761306) (lf 14765670554)) (node (node (lf 118209782145171) (lf 3522841) (lf 118209782145171) (lf 118209782145171)) (node (lf 792729753094504590) (lf 16912449566) (lf 792729753094504590) (lf 792729753094504590)) (lf 385055) (lf 2007269)) (node (node (lf 35736342700049) (lf 3514795) (lf 35736342700049) (lf 35736342700049)) (lf 7852204085) (lf 14832738507) (lf 129207784521898))) (node (node (node (lf 10134610055) (lf 66528306159701) (lf 10134610055) (lf 10134610055)) (node (lf 127005338443943) (lf 3506553) (lf 127005338443943) (lf 127005338443943)) (lf 101717107974297) (lf 1540279456911474710)) (node (node (lf 12013707411) (lf 1711436585662906428) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649227) (lf 12214255646) (lf 102816082649227) (lf 102816082649227)) (lf 68723839311901) (lf 8389369885)) (node (node (lf 7969822190145161576596) (lf 3547567) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 96218677297294) (lf 12214337590) (lf 96218677297294) (lf 96218677297294)) (lf 1630279) (lf 1612345298024710182)) (node (node (lf 10805805200) (lf 3441003) (lf 10805805200) (lf 10805805200)) (lf 16443154611) (lf 5436465169) (lf 7315742765))) (node (node (node (lf 13355901063) (lf 9298276040562678857908) (lf 13355901063) (lf 13355901063)) (node (lf 1384489) (lf 3416479) (lf 1384489) (lf 1384489)) (lf 136901614297241) (lf 118211594469526)) (node (node (lf 12013756563) (lf 1139544861982818492) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 639006) (lf 4094042157) (lf 4094042157)) (lf 139100906021021) (lf 1585317652275527712)) (node (node (lf 12550627475) (lf 3359055) (lf 12550627475) (lf 12550627475)) (node (lf 97318524493969) (lf 14362001472) (lf 97318524493969) (lf 97318524493969)) (lf 126457260597382) (lf 1908841)) (node (node (lf 1466531) (lf 3457393) (lf 1466531) (lf 1466531)) (lf 101717107957927) (lf 1728595) (lf 202317387923504))) (node (node (node (lf 11476787339) (lf 1693419987324829752) (lf 11476787339) (lf 11476787339)) (node (lf 12416589993) (lf 9664200720) (lf 12416589993) (lf 12416589993)) (lf 103916399583387) (lf 66526426882073)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906250925) (lf 15435874334) (lf 15906250925) (lf 15906250925)) (lf 532527) (lf 1089997568963535010)) (node (node (lf 2214846489) (lf 3318163) (lf 2214846489) (lf 2214846489)) (node (lf 102816619585683) (lf 15704342592) (lf 102816619585683) (lf 102816619585683)) (lf 15772246155) (lf 1630362445917470762)) (node (node (lf 1417379) (lf 3359091) (lf 1417379) (lf 1417379)) (lf 828762948696850582) (lf 5973385299) (lf 1666395641519816754)))))
set_option maxRecDepth 65536 in
private def p1093859 : Prog := (q (q (q (q (q (q (q (q (w 0x932134c29b04d1 0xa3414542438486 0xa2c1468262849b 0xa22173c1b504c7) (w 0xa6c13942e984d2 0xbb605880ce85d7 0xbbe02180930209 0xaca178c0e10245)) (q (w 0x1140a2c2cf028a 0x68416b82a30326 0x85a179c1990336 0x840f242f581e6) (w 0x2540e842f78196 0xbee133826485f3 0x952165c2cb0019 0xbf6124814b047a))) (q (q (w 0xa2412dc29b04b5 0xaca17fc21d0322 0x32a09dc13b0286 0x96c13040ab8156) (w 0xa5614b82948287 0x8f603d823d0491 0x3dc006801d019d 0x2a40938123006e)) (q (w 0x4f609e82ae8493 0x792157c0b10191 0xa6c12b43018162 0x5ac182c2610607) (w 0xc2604a81d2860f 0xab2185c095019d 0xb3209fc2b3027e 0x4fe09f8141028e)))) (q (q (q (w 0x51e16181bb0581 0x40a01dc0ed0075 0x10602080ed81be 0x7e4120c24104ed) (w 0xab614d826c84ef 0x9fa141c28d0505 0xa36139827f8536 0xa6214dc289043d)) (q (w 0x8fe145822f047e 0xa2e07480f10249 0x9aa14cc20d0589 0xb1a135c281052e) (w 0x9b40ef42818532 0xa5413a4245848a 0x1e40e181be84db 0x7c01081e6837f))) (q (q (w 0x6dc131821e84eb 0xa560ec821e836f 0x7e212bc2eb04ad 0x15c0d3429782ea) (w 0x9c613c82708533 0x9e605d80bd0195 0x6de0ba81d9036d 0x7da118c1eb0461)) (q (w 0x41416742cd83d6 0x462085c1090216 0x6ec16f42cf8102 0x8d407a821685d7) (w 0x1f603e800c81eb 0x4a210bc0e1020d 0xbf403d423581c2 0x6f60e181bc80f7))))) (q (q (q (q (w 0x9ea17ec1750369 0x59c0d3426784ce 0x38410441678356 0x3bc1018212861b) (w 0x7760f581dc81df 0x50e0c881430369 0x7640d082e7043d 0x84e13382648407)) (q (w 0x5ce0ed817303e5 0x87a0edc2550295 0x9560ec81cb05d2 0x52a048c09103a1) (w 0x94c0a5425184a2 0x94e13182188297 0x6aa131c3070369 0xbc01d426580b2))) (q (q (w 0xee03c81bc805f 0x7020dec1c70429 0x71c17a407980f2 0x7160e281f08383) (w 0x3d2077c1c701dd 0x1c405340f58316 0x29e086810a80e3 0x91a03fc07f0491)) (q (w 0xa1c128410b849e 0x52e12f814a8317 0x32039c0730019 0x1dc006407580ea) (w 0x36155800c80ef 0x21a002c005010d 0x2c04340098012 0x1e60e180788017)))) (q (q (q (w 0x3d2043c18501dd 0x1403b40ef838e 0x56403d40f58012 0x8140c2820880f7) (w 0x7dc136822c82b3 0x5a41418258830b 0x90c0a441c383fe 0x7c60088072838f)) (q (w 0x72a10ac23f0439 0x4c0cb421d82aa 0x8461088204847f 0x62e0c5825d0361) (w 0x49a0d8c25b031d 0x5840d4405380a6 0x9260708100848f 0x50a127c25703ed))) (q (q (w 0x41a128c05f007e 0xbec0da425981be 0x97e10981f684bb 0x64a117c20d045d) (w 0x6d2133c179008e 0x6d2109c1f30426 0x97c17e425384a6 0x83410a425f82ea)) (q (w 0x5401a8072842b 0xaae0578126850f 0x4a2173c1ad0351 0xac06642e98162) (w 0xa6e12d829a85eb 0x5a2183c18f03ae 0x23c0644305860a 0x49c01b8122811f)))))) (q (q (q (q (q (w 0x9ae13581fe806f 0x3ae05e80eb0271 0x55a09cc03300ed 0x55e0cb819302b6) (w 0xa12187c0950209 0x4c0ea427784ee 0x60c0d443118022 0x81a132c26502f6)) (q (w 0x5c40fc4313806a 0x84e0b6821283f3 0xc160b683050369 0x1861598061053d) (w 0x1403a80730191 0xaf400443158012 0xc6615e8004862f 0xc5e18c83170019))) (q (q (w 0x32c064801d03e1 0xc5218cc03703e3 0xc6409343158016 0xc6615e83150152) (w 0x4f60a281410279 0x6640cd81930571 0xc6e02b81f0828b 0xc7606480f70252)) (q (w 0x4fc18c83150176 0x4ec1588113021e 0x1fa05dc2bd027a 0xc56001800b017a) (w 0x5ac1888155057d 0x9840f2830300f2 0x1b418282fd02ba 0x9c0cb82b9028a)))) (q (q (q (w 0x51615b81710026 0x21c0d282370475 0xa7407080cf028a 0x35409180930086) (w 0xb1405c80bf00fe 0xac405d82b3022e 0x49c09f813d0276 0xc5418b80b9017a)) (q (w 0x44c087813f0176 0xaf409d82b1027a 0xaf400583168087 0x2e609a807e810f) (w 0xb2a05dc0570251 0x2bc00281458016 0xbaa17ec2db0152 0x6fc05f81ff03c6))) (q (q (w 0x86c144827f03e2 0x36c09381c903b2 0xb8416d803701ea 0xbae17e812301c2) (w 0x5c40ff81d704ed 0xa7c16a81b903a6 0x34406a83110026 0x7c406780b904ef)) (q (w 0xb8c08482eb05ba 0x3dc06d8127022e 0xb8416d803701ea 0x44c17e812301c2) (w 0x4ec168813f021e 0xc560218141027a 0x1840ae82f30609 0xb5403c81a50602))))) (q (q (q (q (w 0x3540138311046e 0x7c406780b9017e 0x3840938037027e 0x4ec168812301ee) (w 0xbcc0db40b9827a 0xa7c0d681a500c2 0x4fc05f80d5046e 0x82c05c82dd0192)) (q (w 0x49c07b80f5062a 0xb6c0848123006e 0x44c17e811705c6 0xb4409f813d021e) (w 0x18609d80430282 0xb6c00280090289 0xb4409a80608173 0x10c0a080b90276))) (q (q (w 0x18609e810f0226 0x7c4067827700fd 0xb8410682eb05ba 0x49c06d80e101ee) (w 0x45c17181090246 0x4fc09d82d105fa 0x4f408781130172 0x10c0a0806105ca)) (q (w 0x4ec16882fd006e 0x4f40878113027e 0x70201bc0430282 0xc72030c20502b2) (w 0xbf405c8037017a 0x44c021814105a2 0x4ec09f813d021e 0x6e40ae81c2806f)))) (q (q (q (w 0xb5a021c1e303ca 0x48a05cc2dd02aa 0x31a074c0e901e2 0x98a087c09f0136) (w 0x5d4101411382de 0x59c0b0406980d2 0x24c08341178356 0xa4c0a38244828b)) (q (w 0xec0f582310412 0x4a417480a50582 0xafc01880350066 0x5660f483008067) (w 0x15c0d580390249 0x564160403982ba 0x5860f582c082b3 0x1d4043808d05e9))) (q (q (w 0x1ca046c0a9015e 0x32c064802b0052 0x5640fb408d811a 0x540664159859a) (w 0x21418c4167801e 0x5be06080bf0102 0x48c09480bd0635 0x59403d417581c2)) (q (w 0x7cc05b809901ca 0x1ee0fa822d0456 0xac204cc1cd057d 0x4bc09682a500aa) (w 0x3961118104816f 0x322096c03b0411 0x2cc17b401f803e 0x7e00f80cc8167))))))) (q (q (q (q (q (q (w 0x276050809d0199 0x4e2097c1550285 0x50e0928127015e 0xa720d2c1ad034d) (w 0x3d2036c06300da 0x1240a240f58016 0x6760ce8250828b 0x6420d3c00f047d)) (q (w 0x5540ec81ab8536 0x4be0b6812e836f 0x53c0aa8309057d 0x7060f5825e8373) (w 0x1820e1c0450205 0x37407a406181c2 0x7fc14681f481eb 0x10a0f9c1bb03b2))) (q (q (w 0xa7416182b702e2 0xafc0a3821c8087 0x35404341f58572 0x41406e808b011a) (w 0x164094420d8206 0x104177800c843b 0x3d409981268447 0x8c413682cc8267)) (q (w 0x4ce0998128846f 0x40c11fc0310251 0x92400a8102848b 0x84006425181c2) (w 0x6fc187830b001e 0x5bc18081e302ea 0x5be09d82b10162 0x21c07a81110201)))) (q (q (q (w 0xc0403c4175857a 0x5a40a7815d03aa 0x33c05f802702d6 0x1fa0b4c0a90192) (w 0x2a418581d30026 0x95c0b4407f812a 0xa74068816d03f2 0x32405e82f101aa)) (q (w 0x4ec15880a9012a 0x1fc0eb8169856e 0x2a404a80c9017a 0xac408a8111010e) (w 0x2dc0e3407f8276 0x2de0b882cd04fa 0x2dc0e3c239058d 0xdc08c82a100ce))) (q (q (w 0xb0400781050212 0xacc00e81e3005a 0x49c016c2b7053a 0x2a40408085019e) (w 0x35417881bf016f 0x2a406880bd017e 0x5a60b4813b0562 0x3220e9c01d0019)) (q (w 0x75c09f80a902d2 0x1ea0b4c13b0562 0x86410d81fd02fe 0x93414182730526) (w 0x7640ef826f055a 0xaec15482b5028e 0x1ee16182c103d6 0x28c03e80df0201))))) (q (q (q (q (w 0xbfa03ec1d10622 0xb14184819f029e 0xec04381150146 0x81c104828b0416) (w 0x11c01a80310572 0x85c01e8167001a 0x2a4058813d01c2 0x4ec158813f015e)) (q (w 0x5fe01b82a10212 0xf415c819f0355 0x5d412c8047058a 0x1f40eb800d029e) (w 0xac40e8831103aa 0xdc15081090276 0x34018828a80fb 0x21c07a810702ce))) (q (q (w 0x4f405480af057a 0x6ae09f813b0562 0x96c0e8c2890529 0x6e415b41e3858a) (w 0x67c0f1819103fb 0x964023803d0572 0xafc01b82a10212 0x2bc066807900fa)) (q (w 0xac4058813d0152 0xb140bf813f0276 0x44a0c8c1ab0146 0xadc09f813d0372) (w 0x6e60bb81968227 0x6e4100827f03a1 0x51406680db0026 0x2bc00681670126)))) (q (q (q (w 0x42409f813b0562 0xac20b3c13d058a 0xa5201cc13b0072 0x74616281b98212) (w 0xa24156803903c1 0x22c04380f103a2 0x2a405281670322 0x4ec15880b10582)) (q (w 0xafa01cc13d027e 0x1e409e803905f2 0x4ec15880b103f6 0x9a404c4039827e) (w 0x6ac1448089012a 0x4f40eb80a3043e 0x2661628109027e 0x21c01d80f30409))) (q (q (w 0x3840bf808b012a 0x4fc05480b1027a 0xe20bfc13b0562 0x22c04381110132) (w 0x25415f81470152 0x4ec15880b1027a 0xb140d081fb027e 0x2a404580870222)) (q (w 0xa8409f813b0562 0x59a01cc13d006e 0xa8416281910342 0x1f415f8147006e) (w 0x2bc01c8079019a 0xac4058813d0152 0x1f60fd813f0276 0x1f40b3c11502e9)))))) (q (q (q (q (q (w 0x4fc054813d0072 0xac201cc13b0562 0x44a03ec13b02ce 0x28c046829d00ce) (w 0x6ac0c8819f0106 0x334013807d058a 0xa84054813d0566 0x4fc09d82b1006e)) (q (w 0x73a033c0390572 0x744144826903fa 0x51c162819f0132 0x25404382bf0222) (w 0x4f403380890116 0x4ec15880b10152 0x7ec01b82a1027e 0x3201cc0390572))) (q (q (w 0x56c0d1406780ae 0x1ee140807a811b 0x8b406d812b0245 0xab4141829303fe) (w 0x2660dd81df04de 0x19a089c0590019 0x4a409d82b1003a 0x9e4064801101ee)) (q (w 0x3c404380a9017a 0x19e09f813b0562 0x2fc06a80f7016d 0x6fc18c812301a2) (w 0x2a408c82f100fe 0xdc09d82b1010a 0xb0a05bc067027e 0xafc01d806100f6)))) (q (q (q (w 0x2c405282c50452 0x18609f813b0562 0x1ee14481770361 0x75c03c821f040e) (w 0xae418481d5033e 0xc40068145002e 0x18404a8107007a 0x48c09280af0162)) (q (w 0xa84084813b0562 0x3cc162813f006e 0x2dc07a80870222 0x4ec15882bd00ce) (w 0x5fc01c82c280c3 0x48c08380c50073 0x19e09d82b1027e 0x34405f80d50059))) (q (q (w 0x49c06e8319019e 0x4fc15e80f50152 0x21a016c13b0562 0xb205bc0f1026a) (w 0x3dc08c807f037e 0x4fc01b80e101ba 0xac403082c7016e 0x6040c5402d8276)) (q (w 0x63c0d9816500b6 0xbec1018149009a 0xa3c121810b04b6 0x7440a982910512) (w 0x75415f814704aa 0x42415d82b500f2 0xa8403582c5033e 0xc1c184404d806e))))) (q (q (q (q (w 0x844103803b02ee 0x3340cf80d1009a 0x3c00b82c50572 0x3403e80f3028a) (w 0xc401e80fb010e 0x19c05480af0162 0x2dc0168123024a 0xacc09f8061058e)) (q (w 0xa84084813b0562 0xe4064402d806e 0xb409f809f0136 0x67c0aa8254805b) (w 0xb6016813c8073 0x46008800f0209 0xa413d806d04b9 0x344010816d02b2))) (q (q (w 0xac415b801f019e 0xacc09f800d0276 0x1360cc8239058e 0x16e07080dd0379) (w 0x186094801d04f1 0x19e09d821d0561 0x1b416080d30381 0x3d4106816f053a)) (q (w 0x22c159806701fa 0xaf4006804d027e 0x4f4016813b0562 0x1360cc8239058e) (w 0x4fc033c093019d 0x4f4016804d0022 0x51c13581cc809b 0x1b606d80e10586)))) (q (q (q (w 0x4f4016801100cd 0x186030812280fb 0x77411581630295 0x904138829302e6) (w 0x1c4142827f0496 0xafc0a3809903fe 0xb0c03c817d05f2 0x18406d80e100b6)) (q (w 0xac415d82b50442 0x3400d80c30276 0xb040f580b500fa 0xb1c09e802d02de) (w 0x1b415f401b8472 0x75c044809500c2 0xac400d822702d2 0x13403e800d0276))) (q (q (w 0x6e09e802d02de 0xa7413980d3052d 0x51c0e6820d04d2 0x18415f80e101fa) (w 0xacc0eb8089012a 0x6c105822702d2 0xb409d82b102de 0x13403e800d027a)) (q (w 0xaf407a821c8037 0x6c09d82b1027a 0x58200dc07d001a 0x4ac0e281850086) (w 0x6f40b88127029a 0x89c14e801d0416 0x28406b82b7001a 0x324013800f01a2)))))))) (q (q (q (q (q (q (q (w 0x13411c82c7019e 0x4ec15882490102 0xb408080db020a 0x6c041813d0116) (w 0x37c122401b827e 0xb409d82b10036 0x37c05d401b827a 0x10e09d82b1027a)) (q (w 0x44a026c00f03a5 0x4f40808103002a 0xac40948043005a 0xa414e405b8276) (w 0x18606880d3018e 0xa82036c27505d9 0x5240fa810d008a 0x9f4139824304d2))) (q (q (w 0xa414e806503f2 0xadc030806d019e 0x4ec15882b3054a 0x7640df813d0116) (w 0x19600d82c5057e 0x43415b81470071 0x12415082ed0572 0x19400682230022)) (q (w 0x10c00d82c5057e 0x41409d82b10566 0xe609e808b005a 0xc040b581e9049d) (w 0x8403c814f02e2 0x3417c8309053a 0x34405080d7056e 0xc2c0478027001e)))) (q (q (q (w 0x4ec15881050072 0x4f40458043005a 0xaf409b813501ea 0x16c09e80e10256) (w 0xb0201cc13b0562 0x6140f481eb03ca 0x84014829d02e2 0x32030c2b700c2)) (q (w 0xacc03080658022 0xa04163812b005a 0x6c07082c30072 0x4ec158813d00b6) (w 0x7ac0f940618086 0xbb415f80d10582 0xb14030830b018e 0xe414082c701b6))) (q (q (w 0x4f402d80e10586 0x18600d813b0562 0x9fc14981af045d 0x5bc152814703fe) (w 0x25407a8133057e 0xb1c14080610116 0xb1401682bd0072 0x36c09580430036)) (q (w 0x16c07082c3023a 0x4fc09d82b1027a 0x3400880ce8073 0x79c07a80250116) (w 0x4f401682bd02de 0x4ec15881270086 0xc3a012c13f0072 0x4f4016830b009a))))) (q (q (q (q (w 0x74032404d8086 0xa5a02dc13d005a 0x834134829d04e6 0x33c04480fd039a) (w 0x51c0f880d100b6 0xafc0df81d9004a 0xb14016813f009a 0xbc409181270086)) (q (w 0xac409e80390036 0xc4006401b8276 0x4840808103002a 0xb409d82b10046) (w 0x3d200ac01b027a 0x24c0088101013a 0x9606f81248047 0xb415e8023001a))) (q (q (w 0x4fc05780a9027a 0x5400d813b0562 0xac4012813c8047 0x71a012c0150276) (w 0xa1413881df03d6 0x45a01cc01b014a 0x2bc01c820102ee 0x4ec15880b10582)) (q (w 0x1a200ac0150036 0xa7400a82c5021a 0x33406d80f501ae 0x3404980110202) (w 0xbe415f8147004a 0xaf411182a10046 0x2a4159813d005a 0x2c403c82c3015e)))) (q (q (q (w 0x6c09d82b1027e 0xb404981008023 0x4408d813f027a 0x5609d82b10036) (w 0x47c09581a50065 0xa1c0e48015001a 0x4c41638103015e 0x46c080808b010e)) (q (w 0x4fc054813d005a 0x4ec15880110036 0x560238102801b 0x3415f80950201) (w 0x4f401680110236 0x4ec158801b027e 0x254143812c801b 0x3407082490206))) (q (q (w 0xac409f80af0162 0x6c09e802d0276 0x460988124801b 0x16005800500e9) (w 0x32005c1390625 0x384103401b8282 0x9604282ce8047 0x2aa016c0510249)) (q (w 0x5b410140338052 0x10e0dd82008073 0x72a026c0a30121 0x2bc029405182a2) (w 0x15602a813280a7 0x16e05480d50195 0x18606b808b0199 0x42002c0090009)))))) (q (q (q (q (q (w 0xb2032c00901ea 0x17c151402d81be 0x1ac150405f80c6 0x640ab406380c6) (w 0x65a00cc105032e 0xba034c193011a 0x70c0c9804f030e 0x354019402f808a)) (q (w 0xe001800a8067 0x91a005c02104c9 0x45c0bd8183029a 0x1ae01a8116809f) (w 0x8c2038c08b055d 0x37c00a407d85ce 0x12c0188142802b 0x1605480048097))) (q (q (w 0x11c103818900d1 0x1a60bc826701c6 0x17e02f80630565 0xfc031c12f05a9) (w 0x20600d82d080ff 0x76a041c0b905a9 0x83c11e826900a2 0x7b40f7826101ce)) (q (w 0x84c0da820304a6 0xb7c16a81bb02da 0x3f407a806d012e 0xb4c0a18129026a) (w 0x76416482d905b6 0xb5a028c059015e 0xb2c023806380c6 0xb52028c03d00a2)))) (q (q (q (w 0x22c05380398072 0x49c09a806480db 0x1b4043c059010b 0xe2036c2db015e) (w 0xb2c06f81030212 0x17c151805100da 0x4a400882fc8073 0xe416e401180ae)) (q (w 0xf402280628073 0x22c043403d85ba 0x14608280af05b6 0x37c07f808b0021) (w 0xdc01e80510596 0x14c01682ca8023 0x4401c402d826e 0x1bc01980088023))) (q (q (w 0xbc06e80770116 0xdc08181050082 0x68416b82a3008a 0xb416d81990336) (w 0xbe02e800c8013 0xb415380090022 0x872004c1bf05c2 0xb5a008c0e1015e)) (q (w 0x44165806900fe 0x6c16e82a3001a 0xdc01e8102801b 0x36070801b001a) (w 0xb5c15180370385 0x32008c19b0342 0xa9c0708011005e 0x4fc00d802d0012))))) (q (q (q (q (w 0x2609d80810476 0x3604280ad00c9 0x49c09280df00e9 0x2c406f81288023) (w 0xb8c0a082c4805b 0xaac00840098012 0x33c04f80048023 0x3c0ca4005819a)) (q (w 0x11c03a402f8026 0x33a019c107028a 0x37c07e8077001e 0xf600780668073) (w 0x27c026807100f1 0xc3c083802501ea 0xe40824025812a 0xe6058808b0202))) (q (q (w 0x8a020c1b705a9 0x75c03c821f00f6 0x10416e830903aa 0xb2c01f8107002e) (w 0xb8c02b82d7033e 0x444079828b0066 0x18400280af01ea 0xacc16d80cf00b6)) (q (w 0x42409f82ed027a 0x4ec16880370546 0x424020401781b2 0xacc01b82a3007e) (w 0xb7409e811105c6 0x4ec16882db000a 0x4440024023827e 0xb6c011819f05c6)))) (q (q (q (w 0x4f409f813b05a2 0x8fa011c0370546 0xc2405c403f81be 0xbf402a4041829e) (w 0x37c090804e808b 0x13602b806a808f 0x92405780470201 0xb4409e813f0116)) (q (w 0xf409e404f8276 0x2c0674051827e 0xfc02882cb00b2 0x4ec168808b0492) (w 0x41409f813d009e 0x13e09e813f0116 0x7a4180815f0071 0x5ac181827303ee))) (q (q (w 0xb54020829f02e2 0x9c06880a101ae 0xb4402782ed00e2 0x4f409f808b0276) (w 0x7dc12b816a8073 0xc240f48171029e 0x2840df8301053e 0x9c010802901a2)) (q (w 0x22c176807104ea 0x4fc09d82d105aa 0x8dc1724027827a 0x440d682330256) (w 0x8414f81710352 0x33c06880d7003a 0x2bc16a808b0192 0x4f409f813b05a2))))))) (q (q (q (q (q (w 0x54165802705be 0x12409d82d10492 0xe409f808b020a 0x3ac00f4021827a) (w 0x3400880fd003f 0xb6c02c80550252 0x2bc0008021027a 0x9e09f813b05a2)) (q (w 0xa609d821d05a1 0xe609d805905a1 0xb7c095807d05c9 0x3ac07a80c10166) (w 0x4cc01480010022 0xb6c09e800d015e 0x4fc09d82d10042 0x1040ae81dc8083))) (q (q (w 0xa1413f82710526 0x2cc16f81bb05ca 0x4407580f50182 0x2bc09980290002) (w 0xb4401082db001a 0x4fc18782dd0276 0x9e2020c2e1027a 0x8040bb80190016)) (q (w 0x2cc16f81bb0082 0x4cc00880eb0182 0x1c0008039001a 0x3d406d830f05ba) (w 0x2bc17080270052 0x8416d813d027e 0x872003c13b05a2 0xb44057800701c2)))) (q (q (q (w 0x1e09e813f0276 0xc4186802d0075 0x9241658095050e 0x124165400b84a2) (w 0x5609d82d1002a 0xb2a00cc1050279 0x1c00c809301da 0x4f409f813b05a2)) (q (w 0x15c016804c8033 0xbb4023803c8043 0x841658093001e 0x4ec168813f027a) (w 0x8416580930202 0x1c00c800b002a 0x4f409f813b05a2 0xbf40888008800f))) (q (q (w 0x24c003813b05a2 0x4f409f80950116 0x41c04980730176 0x4f409f813b05a2) (w 0x39400983088017 0x672009c025000a 0xdc15182b302e2 0xb54041829f000e)) (q (w 0xb6c00980230056 0x3dc06e80e1027e 0x4f400580df00ee 0xdc0c6813b05a2) (w 0x6e40034015800e 0x8616d80448033 0x2c06e80f70009 0xb4409f813d000e))))) (q (q (q (q (w 0x1a002c2db0276 0x10c16f4023844a 0x27c144807104fe 0x8c17181190032) (w 0xbc0d3819902ee 0xb7400a82d7000a 0x3dc03b82e10026 0x36c07080dd01be)) (q (w 0x4ec16882db0016 0x1c01b813d027e 0xb6c0128008800b 0x409e813b05a2) (w 0x1c01b8005027e 0x4cc07b801e8013 0x3400081290022 0x2bc11a8009022a))) (q (q (w 0xb6c09e8007027e 0x4ec1688005003a 0x3dc07580c68013 0x8400681290022) (w 0x409e82db00b2 0x2bc0748009021e 0xb44003813f000a 0x7416540018276)) (q (w 0x4ec168803f0252 0x1c09e800101f2 0x3ec09f803d019e 0x16003813d0002) (w 0xb44003828b05f9 0x4018813f0276 0xb9410a82e08013 0x6b407782330006)))) (q (q (w 0x67c025812b0532 0xd4004811505c6 0xa8c084800f0596 0x3ec01982d7006e) (w 0x4f4003800101f2 0x4ec1688005015e 0x27c00b4003827e 0x140548003019a)) (w 0x3ec09f813b05a2 0x6c003813d0002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1093859 : (runProg 5 (evenMask 217) (s1093859,get4 s1093859 0) p1093859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  intro h31 h48 h55 h56 h59 h61 h79 h95 h96 h97 h103 h109 h112 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1093859 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2938 u59 59) u61 61),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z906 82),Z3835,(R u82 Z906 82),(R u82 Z906 82)⟩,(R (R Z1389 u95 95) u123 123),(R u34 Z2126 34)⟩,⟨⟨(R u65 Z233 65),(R u128 Z3108 128),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1009 82),(R Z3919 u79 79),(R u82 Z1009 82),(R u82 Z1009 82)⟩,Z1490,(R u48 Z2242 48)⟩,⟨⟨Z541,Z3335,Z541,Z541⟩,⟨(R u82 Z1120 82),(R Z3976 u79 79),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u63 (R u31 Z1563 31) 63),(R Z2539 u97 97)⟩,⟨⟨(R u48 Z786 48),Z3758,(R u48 Z786 48),(R u48 Z786 48)⟩,⟨Z1274,(R Z4076 u96 96),Z1274,Z1274⟩,(R (R Z1901 u97 97) u103 103),(R (R Z2726 u55 55) u61 61)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2964 u123 123) u125 125),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z3858,Z917,Z917⟩,Z1394,(R u98 Z2157 98)⟩,⟨⟨Z329,Z3177,Z329,Z329⟩,⟨Z1051,(R Z3961 u79 79),Z1051,Z1051⟩,(R (R Z1499 u95 95) u125 125),(R (R (R u109 Z2326 109) u111 111) u125 125)⟩,⟨⟨Z558,Z3496,Z558,Z558⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z3987 u96 96),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R Z1632 u64 64),Z2594⟩,⟨⟨(R u48 Z795 48),Z3784,(R u48 Z795 48),(R u48 Z795 48)⟩,(R u82 Z1316 82),(R (R Z1982 u47 47) u55 55),Z2753⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2998,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z952,Z3864,Z952,Z952⟩,Z1424,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨(R u65 Z443 65),(R (R Z3201 u61 61) u64 64),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1064,(R Z3965 u79 79),Z1064,Z1064⟩,Z1533,(R Z2354 u45 45)⟩,⟨⟨Z650,Z3635,Z650,Z650⟩,⟨Z1182,(R Z4050 u96 96),Z1182,Z1182⟩,Z1752,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z3806,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u82 Z1325 82),(R u56 Z2021 56),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3092 u59 59) u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 Z981 18),Z3876,(R u18 Z981 18),(R u18 Z981 18)⟩,(R Z1446 u96 96),Z2223⟩,⟨⟨(R u65 Z452 65),(R u128 (R u127 Z3291 127) 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1103 82),(R Z3970 u79 79),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R Z1552 u96 96),Z2488⟩,⟨⟨(R u109 Z664 109),Z3683,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z4071 u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R u34 Z1810 34),(R u56 Z2652 56)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z3830,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1370,Z2106,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2948,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z907 82),Z3837,(R u82 Z907 82),(R u82 Z907 82)⟩,(R (R Z1390 u95 95) u123 123),(R u98 Z2148 98)⟩,⟨⟨(R u65 Z237 65),(R u128 Z3115 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1011 82),(R Z3925 u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R (R Z1495 u95 95) u125 125),(R Z2275 u112 112)⟩,⟨⟨Z546,Z3339,Z546,Z546⟩,⟨Z1129,(R Z3978 u79 79),Z1129,Z1129⟩,(R u63 (R u31 Z1569 31) 63),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R u48 Z787 48),Z3760,(R u48 Z787 48),(R u48 Z787 48)⟩,⟨Z1277,(R Z4077 u96 96),Z1277,Z1277⟩,(R u34 Z1910 34),(R (R Z2748 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2965,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,Z3860,Z948,Z948⟩,Z1404,(R u98 Z2160 98)⟩,⟨⟨Z332,(R (R Z3198 u61 61) u64 64),Z332,Z332⟩,⟨Z1052,(R Z3962 u79 79),Z1052,Z1052⟩,Z1500,(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨⟨(R Z560 u79 79),Z3524,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3988 u96 96),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u48 Z796 48),Z3786,(R u48 Z796 48),(R u48 Z796 48)⟩,(R u82 Z1319 82),(R (R Z1983 u47 47) u55 55),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3015,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,Z3873,Z960,Z960⟩,Z1428,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨(R u65 Z446 65),(R u128 Z3219 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1065,(R (R Z3966 u79 79) u96 96),Z1065,Z1065⟩,Z1534,(R (R u48 (R Z2458 u47 47) 48) u64 64)⟩,⟨⟨Z652,Z3639,Z652,Z652⟩,⟨(R u56 Z1202 56),(R Z4065 u96 96),(R u56 Z1202 56),(R u56 Z1202 56)⟩,Z1754,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z3826,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u82 Z1329 82),(R u56 (R u48 Z2028 48) 56),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩⟩,⟨⟨⟨Z194,(R (R Z3093 u59 59) u64 64),Z194,Z194⟩,⟨(R u82 Z998 82),Z3881,(R u82 Z998 82),(R u82 Z998 82)⟩,Z1478,(R u48 Z2229 48)⟩,⟨⟨(R Z510 u66 66),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u82 Z1107 82),(R Z3973 u79 79),(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R u63 (R u31 Z1557 31) 63),Z2499⟩,⟨⟨Z690,Z3716,Z690,Z690⟩,⟨Z1235,(R Z4072 u96 96),Z1235,Z1235⟩,(R u98 Z1827 98),(R u56 Z2653 56)⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z3831,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1375,(R Z2114 u97 97),Z2912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2960 u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z910 82),Z3839,(R u82 Z910 82),(R u82 Z910 82)⟩,(R (R Z1392 u95 95) u123 123),(R u98 Z2151 98)⟩,⟨⟨(R u65 Z238 65),(R u128 Z3116 128),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1023,(R Z3940 u79 79),Z1023,Z1023⟩,(R (R Z1496 u95 95) u125 125),(R u109 Z2309 109)⟩,⟨⟨Z548,Z3341,Z548,Z548⟩,⟨Z1156,(R Z3979 u79 79),Z1156,Z1156⟩,(R u63 (R u31 Z1572 31) 63),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z791,Z3762,Z791,Z791⟩,⟨(R u18 Z1299 18),(R Z4078 u96 96),(R u18 Z1299 18),(R u18 Z1299 18)⟩,(R u34 Z1916 34),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2966,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z949,Z3861,Z949,Z949⟩,Z1413,Z2170⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z3199 u61 61) u64 64),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1057,(R Z3963 u79 79),Z1057,Z1057⟩,Z1504,Z2329⟩,⟨⟨Z588,Z3619,Z588,Z588⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z4019 u96 96),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u48 Z797 48),Z3801,(R u48 Z797 48),(R u48 Z797 48)⟩,(R u82 Z1322 82),(R u56 (R u48 Z2019 48) 56),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3016,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z961,Z3874,Z961,Z961⟩,Z1429,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨(R u65 Z447 65),Z3222,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1076,(R Z3967 u79 79),Z1076,Z1076⟩,Z1535,(R (R u48 (R Z2460 u47 47) 48) u64 64)⟩,⟨⟨(R u109 Z654 109),Z3641,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1211,(R (R Z4067 u96 96) u103 103),Z1211,Z1211⟩,Z1763,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z3827,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u82 Z1332 82),(R u56 (R u48 Z2031 48) 56),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z3094 u59 59) u64 64),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u82 Z1000 82),(R Z3897 u79 79),(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z1479,(R u48 Z2230 48)⟩,⟨⟨Z512,Z3328,Z512,Z512⟩,⟨(R u82 Z1113 82),(R Z3974 u79 79),(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R u63 (R u31 Z1560 31) 63),(R Z2537 u97 97)⟩,⟨⟨(R u48 Z781 48),Z3745,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1262,(R Z4073 u96 96),Z1262,Z1262⟩,Z1852,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u82 Z901 82),Z3832,(R u82 Z901 82),(R u82 Z901 82)⟩,Z1381,Z2117,(R (R Z2933 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2961 u123 123) u125 125),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z3854,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R (R Z1393 u95 95) u123 123),(R u98 Z2152 98)⟩,⟨⟨Z300,(R Z3121 u123 123),Z300,Z300⟩,⟨Z1044,(R Z3946 u96 96),Z1044,Z1044⟩,(R (R Z1497 u95 95) u125 125),(R (R (R u109 Z2325 109) u111 111) u125 125)⟩,⟨⟨Z554,Z3439,Z554,Z554⟩,⟨(R Z1176 u95 95),(R Z3980 u79 79),(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R u63 (R u31 Z1573 31) 63),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z794,Z3763,Z794,Z794⟩,(R u18 Z1303 18),(R u98 Z1936 98),(R (R Z2752 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2968,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z950,Z3863,Z950,Z950⟩,Z1423,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨(R u65 Z440 65),(R (R Z3200 u61 61) u64 64),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1063,(R Z3964 u79 79),Z1063,Z1063⟩,Z1516,(R u48 Z2345 48)⟩,⟨⟨Z614,Z3620,Z614,Z614⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z4035 u96 96),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z1746,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z3805,(R (R (R Z827 u79 79) u96 96) u112 112),(R (R (R Z827 u79 79) u96 96) u112 112)⟩,(R u82 Z1323 82),(R u48 Z2020 48),(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3017,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z970,Z3875,Z970,Z970⟩,Z1430,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨(R u65 Z449 65),(R Z3228 u125 125),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u18 Z1087 18),(R (R Z3969 u79 79) u103 103),(R u18 Z1087 18),(R u18 Z1087 18)⟩,Z1536,(R (R u48 Z2461 48) u64 64)⟩,⟨⟨(R u109 Z663 109),Z3680,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1214,(R Z4068 u96 96),Z1214,Z1214⟩,(R (R Z1795 u97 97) u103 103),Z2647⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z3829,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1369,Z2064,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3096 u59 59) u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1007 82),(R Z3903 u96 96),(R u82 Z1007 82),(R u82 Z1007 82)⟩,Z1481,Z2233⟩,⟨⟨Z519,Z3333,Z519,Z519⟩,⟨(R u82 Z1115 82),(R Z3975 u79 79),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u63 (R u31 Z1562 31) 63),(R Z2538 u97 97)⟩,⟨⟨(R u48 Z784 48),Z3756,(R u48 Z784 48),(R u48 Z784 48)⟩,⟨Z1273,(R Z4074 u96 96),Z1273,Z1273⟩,(R u109 Z1898 109),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u82 Z902 82),Z3833,(R u82 Z902 82),(R u82 Z902 82)⟩,(R Z1388 u95 95),(R u34 Z2119 34),(R (R Z2934 u59 59) u61 61)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1093859 ok1093859)
