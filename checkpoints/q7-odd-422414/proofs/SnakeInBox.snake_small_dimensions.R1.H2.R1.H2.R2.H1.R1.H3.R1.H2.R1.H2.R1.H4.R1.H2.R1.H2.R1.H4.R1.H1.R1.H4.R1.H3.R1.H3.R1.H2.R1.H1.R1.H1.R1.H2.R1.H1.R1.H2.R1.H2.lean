import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15704342563) (lf 90119) (lf 90119)) (lf 1450033) (lf 114912791167120) (lf 139104597410012)) (node (node (lf 96216999387271) (lf 16107044931) (lf 96216999387271) (lf 96216999387271)) (lf 1396146674501828646) (lf 1558296054712582170) (lf 3162411)) (node (lf 3959660571) (lf 139100906021037) (lf 62129454243913) (lf 3490135)) (node (lf 1417379) (lf 7047028745) (lf 132506990543024) (lf 3383707))) (node (node (node (lf 2617434119) (lf 15436464230) (lf 2617434119) (lf 2617434119)) (lf 132503030833297) (lf 133605361361107) (lf 1056833)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 66524279136281) (lf 8389369933) (lf 3506487)) (node (lf 837755303000948874) (lf 105565600006318) (lf 132506789159081) (lf 3539297)) (node (lf 6715398561535624495238) (lf 99739700883462732043010058) (lf 134156727894194) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 133053121708086) (lf 900812294652502150) (lf 900812294652502150)) (lf 92487031319405306755432466) (lf 14832804051) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 16912449637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1531963) (lf 193522637078560) (lf 3547567)) (node (lf 157231907782670) (lf 630857) (lf 68727060930667) (lf 3178861)) (node (lf 15637815465) (lf 1695823) (lf 136905641320661) (lf 138548666662936))) (node (node (node (lf 13624500363) (lf 113262583201856) (lf 13624500363) (lf 13624500363)) (lf 4094074901) (lf 16711868629) (lf 3408159)) (node (lf 3691175943) (lf 35738222026805) (lf 57731273252903) (lf 3359055)) (node (lf 88521223381137) (lf 127007486189767) (lf 138554573168812) (lf 3277173)) (node (lf 3288702989) (lf 113813011087502) (lf 1693423836756607032) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 16241680498) (lf 1204359) (lf 1204359)) (lf 62126769446953) (lf 63227757764691) (lf 1139544861982818492)) (node (node (lf 113811198697607) (lf 119860592590926) (lf 113811198697607) (lf 113811198697607)) (lf 12416639155) (lf 120960977617098) (lf 3211569)) (node (lf 6107127827) (lf 106115557073053) (lf 66528037642313) (lf 3490139)) (node (lf 1482925) (lf 15638012103) (lf 64329148555347) (lf 3506559))) (node (node (node (lf 13355786375) (lf 16644423800) (lf 13355786375) (lf 13355786375)) (lf 132504104607889) (lf 120410953375891) (lf 3227907)) (node (node (lf 3422740499) (lf 14630559834) (lf 3422740499) (lf 3422740499)) (lf 94298575369917379513745432) (lf 139103053766869) (lf 3391803)) (node (lf 6936696433977169445004) (lf 35737953509409) (lf 58830516477995) (lf 3342691)) (node (lf 3825541159) (lf 120410416439435) (lf 68727597867123) (lf 11678187544))) (node (node (node (lf 2885804043) (lf 12482797626) (lf 2885804043) (lf 2885804043)) (lf 133602945163411) (lf 1745045) (lf 3522833)) (node (node (lf 117108257235091) (lf 138553901154406) (lf 117108257235091) (lf 117108257235091)) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3260741)) (node (lf 4362346525) (lf 1745097) (lf 68726792478765) (lf 3285391)) (node (lf 10994520700901422022666) (lf 43435743043599) (lf 134706483601589) (lf 102265050841116))) (node (node (node (lf 94567664820362) (lf 126456722931776) (lf 94567664820362) (lf 94567664820362)) (lf 12685058227) (lf 16711868569) (lf 3522847)) (node (lf 118207768879251) (lf 33539064504349) (lf 1612345298024710182) (lf 3178833)) (node (lf 105563922038928) (lf 127008023109831) (lf 62129722499121) (lf 3375481)) (node (lf 15906218155) (lf 7583965263) (lf 136905574121656) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 12215238710) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 63227757748243) (lf 8658067569)) (node (node (lf 114908697059469) (lf 131955220676686) (lf 114908697059469) (lf 114908697059469)) (lf 828762948696850582) (lf 120410617757850) (lf 3277107)) (node (lf 50031738707987) (lf 139100905906333) (lf 108807751488355205353373736) (lf 3342685)) (node (lf 56628540137479) (lf 1646729) (lf 1666395641519816786) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 32439150206995) (lf 1089988771796639890) (lf 3326211)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 106115288703129) (lf 138553297944788) (lf 3277117)) (node (lf 8117414155484147122316) (lf 11806492703664571285536) (lf 1630361895557480490) (lf 3506535)) (node (lf 3288670217) (lf 128656686538890) (lf 68727329415221) (lf 10201096216))) (node (node (node (lf 10403029131) (lf 12483076154) (lf 10403029131) (lf 10403029131)) (lf 8929061900174174208146) (lf 47834326425623) (lf 3375385)) (node (node (lf 1677910035) (lf 138554169589866) (lf 1677910035) (lf 1677910035)) (lf 1414163272302936090) (lf 133056343859362) (lf 3211591)) (node (lf 4362346513) (lf 56630687899719) (lf 110016824868412175078228012) (lf 3482023)) (node (lf 6862972516324592599178) (lf 1504245711217672206) (lf 1135043461982863540) (lf 117658213859356))) (node (node (node (lf 1140973575) (lf 136352327729216) (lf 1140973575) (lf 1140973575)) (lf 16443220149) (lf 117661972889752) (lf 3260709)) (node (lf 118209782145159) (lf 68723839311925) (lf 127558852821190) (lf 3162451)) (node (lf 811043) (lf 963883583378350214) (lf 13577380161132188794928) (lf 3506553)) (node (lf 12684992653) (lf 5436416017) (lf 14020102025498824900700) (lf 12886237248)))) (node (node (node (node (lf 2617319431) (lf 13825851470) (lf 2617319431) (lf 2617319431)) (lf 132504104607919) (lf 102158438020455122562727954) (lf 1056889)) (node (node (lf 7674638247921714299016) (lf 119861129461846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737953558569) (lf 8389369947) (lf 3359031)) (node (lf 120407060603019) (lf 1581231) (lf 136904835915977) (lf 3440993)) (node (lf 127005875314855) (lf 58829979639883) (lf 134706483716307) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 12214640694) (lf 84122371432583) (lf 84122371432583)) (lf 63225610002451) (lf 7852499029) (lf 3514795)) (node (node (lf 14161207443) (lf 15704342629) (lf 14161207443) (lf 14161207443)) (lf 136902151184553) (lf 193522637176912) (lf 3440961)) (node (lf 1812127759) (lf 614467) (lf 129758144512170) (lf 3342697)) (node (lf 12416524455) (lf 7315497035) (lf 112434528969722038816768052) (lf 126454038577176))) (node (node (node (lf 11476787339) (lf 133053390143546) (lf 11476787339) (lf 11476787339)) (lf 4094074931) (lf 1540278906820018198) (lf 3244315)) (node (node (lf 5838675991) (lf 136355683172466) (lf 5838675991) (lf 5838675991)) (lf 12550824107) (lf 893029) (lf 3162443)) (node (lf 4362346525) (lf 98530627489893313900199942) (lf 139104127639725) (lf 3424627)) (node (lf 4094009387) (lf 114363102478534) (lf 2039929) (lf 128653330300956))) (node (node (node (lf 5301723143) (lf 14630469699) (lf 5301723143) (lf 5301723143)) (lf 31339772796967) (lf 51133398278171) (lf 3211559)) (node (lf 10330428900450345598996) (lf 95507501207548606221221916) (lf 127558852591782) (lf 3359063)) (node (lf 1859747) (lf 5436416071) (lf 132507057660081) (lf 3375485)) (node (lf 11879702695) (lf 114912858284177) (lf 139104664527069) (lf 14362632278))))) (node (node (node (node (node (lf 548875) (lf 16107044899) (lf 548875) (lf 548875)) (lf 35737416605713) (lf 131955422724240) (lf 139104597409980)) (node (node (lf 113809185431687) (lf 16241279043) (lf 113809185431687) (lf 113809185431687)) (lf 1396146674501828630) (lf 1558295504352788506) (lf 3244331)) (node (lf 6107144219) (lf 139100906021021) (lf 62129454243881) (lf 3539287)) (node (lf 1482915) (lf 12101532530700077023240) (lf 132506722107568) (lf 3408255))) (node (node (node (lf 4764917767) (lf 15704899690) (lf 4764917767) (lf 4764917767)) (lf 106114751733905) (lf 120410819158163) (lf 3162371)) (node (node (lf 1812111379) (lf 133055269191766) (lf 1812111379) (lf 1812111379)) (lf 66524816023605) (lf 6241755165) (lf 3522871)) (node (lf 1286173) (lf 1581121) (lf 1117020816129196200) (lf 3162467)) (node (lf 8486322021408760414342) (lf 99740291179273090748661770) (lf 134156727763122) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 136351656640566) (lf 1138699) (lf 1138699)) (lf 133603213615283) (lf 16443416787) (lf 3211535)) (node (node (lf 46732801122323) (lf 131956831289446) (lf 46732801122323) (lf 46732801122323)) (lf 33539064487979) (lf 1859683) (lf 3178821)) (node (lf 1318945) (lf 696393) (lf 62129722712141) (lf 3244397)) (node (lf 1400875) (lf 44535523139655) (lf 136905641320629) (lf 10469269532))) (node (node (node (lf 9887797121271134789642) (lf 117660629778496) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7852236853) (lf 14430150809) (lf 3440927)) (node (lf 5838659591) (lf 35738222026797) (lf 1612345848116297798) (lf 3440975)) (node (lf 106113677893785) (lf 113812943986823) (lf 1974385) (lf 3309941)) (node (lf 7315267629) (lf 1712209) (lf 1693423836756508728) (lf 1425443)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 62126769446929) (lf 63228026200147) (lf 1139544861982818492)) (node (node (lf 1187857) (lf 13825253454) (lf 1187857) (lf 1187857)) (lf 12416639143) (lf 990912328639266970) (lf 3244337)) (node (lf 3959644171) (lf 139101174472877) (lf 66528037642281) (lf 3244381)) (node (lf 98967590600866) (lf 1712329) (lf 64329148555315) (lf 3539327))) (node (node (node (lf 10134610055) (lf 16912859260) (lf 10134610055) (lf 10134610055)) (lf 7084346957107568115856) (lf 133605092909203) (lf 3260675)) (node (node (lf 5570224147) (lf 126458467762266) (lf 5570224147) (lf 5570224147)) (lf 136901614297269) (lf 121510733455517) (lf 3506491)) (node (lf 8117288054694580748428) (lf 11806208974138999439392) (lf 1630362445917470794) (lf 3359079)) (node (lf 2751782921) (lf 129206509461643) (lf 66528306159701) (lf 100065759117336))) (node (node (node (lf 5033287691) (lf 113262180548666) (lf 5033287691) (lf 5033287691)) (lf 133603213598867) (lf 16443482325) (lf 3178773)) (node (node (lf 99516339658901) (lf 131957099724906) (lf 99516339658901) (lf 99516339658901)) (lf 11584825526706189451290) (lf 106994141370980030466244642) (lf 3293509)) (node (lf 270365) (lf 1736904) (lf 68727060930637) (lf 3375473)) (node (lf 10994736873683535806474) (lf 1504246261309063238) (lf 139104933028053) (lf 105563585773596))) (node (node (node (lf 94568470126730) (lf 128655746220096) (lf 94568470126730) (lf 94568470126730)) (lf 12148170901) (lf 16711852185) (lf 3178789)) (node (lf 118207768879239) (lf 68723570860085) (lf 128108608643271) (lf 3211601)) (node (lf 319523) (lf 118211393151111) (lf 62129454063665) (lf 3408249)) (node (lf 12685025453) (lf 5436465169) (lf 2072701) (lf 12482723875)))) (node (node (node (node (lf 89070240874630) (lf 12483674170) (lf 89070240874630) (lf 89070240874630)) (lf 97318524493969) (lf 63228026183699) (lf 1056893)) (node (node (lf 114908697059465) (lf 133054732320846) (lf 114908697059465) (lf 114908697059465)) (lf 1515577) (lf 1810525) (lf 3309875)) (node (lf 85232590957988797898440714) (lf 7084401006900703232156) (lf 136905372803303) (lf 3318163)) (node (lf 10846928731713944436742) (lf 1663051) (lf 1666395641519816754) (lf 102264245534736))) (node (node (node (lf 13355901063) (lf 113261912113206) (lf 13355901063) (lf 13355901063)) (lf 63225878454323) (lf 1744981) (lf 3350935)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (lf 136902151184565) (lf 121510666338460) (lf 3350935)) (node (lf 8117414157133615890572) (lf 11806492703664302850080) (lf 130307900334283) (lf 3178857)) (node (lf 7046832169) (lf 128657491845258) (lf 68727597867093) (lf 113259898847256))) (node (node (node (lf 11476770955) (lf 126456320278586) (lf 11476770955) (lf 11476770955)) (lf 8929061901273685835922) (lf 188022327492678) (lf 3424537)) (node (node (lf 47830433718291) (lf 133057014022256) (lf 47830433718291) (lf 47830433718291)) (lf 1414162721943142426) (lf 133056612294818) (lf 3293511)) (node (lf 270353) (lf 56630687948871) (lf 110016824881924623227781164) (lf 3506545)) (node (lf 8633913991695816810658) (lf 114912858300615) (lf 1117027414004367540) (lf 119857237147676))) (node (node (node (lf 43431850270727) (lf 138551351017536) (lf 43431850270727) (lf 43431850270727)) (lf 16443154581) (lf 136353670561944) (lf 3309861)) (node (lf 819738705199775878) (lf 35738221912093) (lf 127558852821158) (lf 3277139)) (node (lf 1368227) (lf 1035941177416278150) (lf 13577380161131920359472) (lf 3539321)) (node (lf 15906349229) (lf 7583965201) (lf 14020102025498824900668) (lf 548899)))) (node (node (node (node (lf 1543626759) (lf 14362722390) (lf 1543626759) (lf 1543626759)) (lf 132503030849681) (lf 120410953392339) (lf 8658034753)) (node (node (lf 7674638256168252850316) (lf 14362124374) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737953558553) (lf 6241869853) (lf 3408183)) (node (lf 120409073885339) (lf 1532087) (lf 136904835915945) (lf 3473761)) (node (lf 127005875364007) (lf 50033081278475) (lf 134706483716275) (lf 119856431841296))) (node (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 63225878437907) (lf 6241820693) (lf 3547567)) (node (node (lf 12013756563) (lf 16107044965) (lf 12013756563) (lf 12013756563)) (lf 136902151184537) (lf 193520221159456) (lf 3473729)) (node (lf 157232310468630) (lf 680003) (lf 129758144315562) (lf 3359083)) (node (lf 15637749927) (lf 6241787981) (lf 112434676543674628493180980) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (lf 7852171315) (lf 14430134471) (lf 3490077)) (node (node (lf 47832447000599) (lf 138554706460786) (lf 47832447000599) (lf 47832447000599)) (lf 12550824091) (lf 958565) (lf 3195211)) (node (lf 2214797329) (lf 98531217785703672605851654) (lf 139104396091565) (lf 3506547)) (node (lf 3020251149) (lf 936862535504150670) (lf 66528306077753) (lf 131951865233436))) (node (node (node (lf 9961593089371192508422) (lf 827459) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 31339772796951) (lf 51133398212635) (lf 3260711)) (node (lf 10330428900450345598984) (lf 95509714816837451367415836) (lf 127008761233574) (lf 3408215)) (node (lf 368681) (lf 7047028807) (lf 132506789224625) (lf 3391869)) (node (lf 97318524477583) (lf 132505178595473) (lf 139104664527037) (lf 14630469667))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107462768) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62126769446957) (lf 1728595) (lf 139104597278908)) (node (node (lf 113811198713999) (lf 16643981379) (lf 113811198713999) (lf 113811198713999)) (lf 1396146674501730326) (lf 121510733439179) (lf 3309867)) (node (lf 50031738724379) (lf 106115557138589) (lf 66527500755017) (lf 3359067)) (node (lf 1417385) (lf 14027399367) (lf 1085497268139327664) (lf 3441023))) (node (node (node (lf 4765048839) (lf 16107552880) (lf 4765048839) (lf 4765048839)) (lf 132504104607913) (lf 133604958691475) (lf 3187075)) (node (node (lf 3422724115) (lf 136353804124246) (lf 3422724115) (lf 3422724115)) (lf 66524816023593) (lf 8389369885) (lf 3211577)) (node (lf 51131384569877) (lf 35738222010417) (lf 1117024664621220008) (lf 3228003)) (node (lf 1384489) (lf 99740291233316286277107722) (lf 133605831098546) (lf 138548129792016))) (node (node (node (lf 1006739467) (lf 138550679928886) (lf 1006739467) (lf 1006739467)) (lf 133602810945683) (lf 1810645) (lf 3244303)) (node (node (lf 10182981059645553156114) (lf 133056342933606) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 33539064487963) (lf 63229100089443) (lf 3195205)) (node (lf 2214830105) (lf 696397) (lf 62129722712109) (lf 3309933)) (node (lf 58827831877675) (lf 44535523139599) (lf 139104664576213) (lf 11678220316))) (node (node (node (lf 86321394720907) (lf 119859653066816) (lf 86321394720907) (lf 86321394720907)) (lf 93091568025198314593337364) (lf 16711868617) (lf 3473695)) (node (lf 5838921751) (lf 35738222026781) (lf 1612345848116297766) (lf 3457359)) (node (lf 106113677893777) (lf 127008023060679) (lf 62129722695761) (lf 3342709)) (node (lf 7315365933) (lf 5436465229) (lf 16712114409) (lf 1425571)))) (node (node (node (node (lf 1204363) (lf 16644333688) (lf 1204363) (lf 1204363)) (lf 11215908654132547092496) (lf 63228026216531) (lf 3129472)) (node (node (lf 82209907429036952849072140) (lf 126457662455886) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12282388647) (lf 120960977617050) (lf 3326257)) (node (lf 6107127819) (lf 139101174472861) (lf 108807456308923179341512744) (lf 3277149)) (node (lf 1368103) (lf 15638077641) (lf 64329148424243) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 133605361344659) (lf 3285391)) (node (node (lf 3422773267) (lf 128657491050586) (lf 3422773267) (lf 3422773267)) (lf 136901614297257) (lf 139103053766813) (lf 3522875)) (node (lf 8117414157133615939732) (lf 11806492703664571351088) (lf 1630362445917470762) (lf 3424615)) (node (lf 7046766631) (lf 129207314768011) (lf 66528306159669) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 117660227125306) (lf 2885902347) (lf 2885902347)) (lf 6863008549520194945170) (lf 16443416725) (lf 3277077)) (node (node (lf 117108525703317) (lf 133056611369066) (lf 117108525703317) (lf 117108525703317)) (lf 1414163272303001642) (lf 133606435250403) (lf 3342661)) (node (lf 4362346521) (lf 1630279) (lf 68727060930605) (lf 3441009)) (node (lf 129204361732267) (lf 1504246261309063182) (lf 139104933028021) (lf 10469531676))) (node (node (node (lf 1171471) (lf 131954281152576) (lf 1171471) (lf 1171471)) (lf 16443154611) (lf 16711753881) (lf 3195173)) (node (lf 118209782161559) (lf 68723570860077) (lf 128108608413863) (lf 3244369)) (node (lf 352291) (lf 127007486173319) (lf 13577380161132188991568) (lf 3424633)) (node (lf 11879686285) (lf 7583965261) (lf 68727329366109) (lf 12483584058)))) (node (node (node (node (lf 1105927) (lf 12886327360) (lf 1105927) (lf 1105927)) (lf 132503030849705) (lf 102157552558725185994768402) (lf 8658067521)) (node (node (lf 114909770817679) (lf 136353267253326) (lf 114909770817679) (lf 114909770817679)) (lf 35737953558581) (lf 6241869909) (lf 3326259)) (node (lf 102814874558611) (lf 1581243) (lf 132506789404873) (lf 3375457)) (node (lf 10847144904496058220550) (lf 50033081294923) (lf 1666395641519685682) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 32439284424723) (lf 6241820755) (lf 3449251)) (node (node (lf 10403111059) (lf 138553095848026) (lf 10403111059) (lf 10403111059)) (lf 136901614280857) (lf 138553297895580) (lf 3375425)) (node (lf 2214813719) (lf 869298094524989600) (lf 130307900137643) (lf 3211625)) (node (lf 7046897705) (lf 5436448843) (lf 68727597867061) (lf 117657945423896))) (node (node (node (lf 13624254603) (lf 128655343566906) (lf 13624254603) (lf 13624254603)) (lf 1482805) (lf 188022327492630) (lf 3490073)) (node (node (lf 1677910023) (lf 136355548954736) (lf 1677910023) (lf 1677910023)) (lf 12685107379) (lf 827491) (lf 3342663)) (node (lf 532513) (lf 47834057990151) (lf 139104396091627) (lf 3359091)) (node (lf 8633913990596238000266) (lf 114912858300559) (lf 1135041812513849524) (lf 10469810204))) (node (node (node (lf 5301739535) (lf 13825065027) (lf 5301739535) (lf 5301739535)) (lf 9002857885867424759956) (lf 1794139) (lf 3326245)) (node (lf 963870385950048390) (lf 68723839311917) (lf 1044962122311188646) (lf 3293523)) (node (lf 1400995) (lf 1035945575462789254) (lf 132507057856721) (lf 3187075)) (node (lf 15906218125) (lf 101553901283135817486237712) (lf 14020102025498824769596) (lf 13825064995)))) (node (node (node (node (lf 2617368583) (lf 14631157850) (lf 2617368583) (lf 2617368583)) (lf 106114751766673) (lf 133605092925651) (lf 1056881)) (node (node (lf 7674638256168252850312) (lf 126458199326806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 66524816023607) (lf 8389369941) (lf 3424567)) (node (lf 120409073868947) (lf 1532079) (lf 136905372803273) (lf 3490145)) (node (lf 127005338427527) (lf 58829174300683) (lf 134706483585203) (lf 126453501706256))) (node (node (node (lf 110511187435657) (lf 128655075131446) (lf 110511187435657) (lf 110511187435657)) (lf 92484965266054652776169490) (lf 7852433429) (lf 3383707)) (node (node (lf 14161240211) (lf 16241279077) (lf 14161240211) (lf 14161240211)) (lf 136901614182553) (lf 193522637176864) (lf 3506497)) (node (lf 157232310468622) (lf 811075) (lf 129207784521898) (lf 3391851)) (node (lf 12416589993) (lf 7315529805) (lf 112434676557187076642734132) (lf 133051108442136))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 4094107701) (lf 14430036119) (lf 3522845)) (node (node (lf 3691175955) (lf 138555109113976) (lf 3691175955) (lf 3691175955)) (lf 12550758555) (lf 1892455) (lf 3244363)) (node (lf 4362346521) (lf 98531217821732469624815622) (lf 131957302050988) (lf 3539315)) (node (lf 7315234859) (lf 114363102478478) (lf 1693423836756607080) (lf 133051376877596))) (node (node (node (lf 96216999387275) (lf 15435874371) (lf 96216999387275) (lf 96216999387275)) (lf 31339772698647) (lf 1558296054712647754) (lf 3309863)) (node (lf 6789122479188201341064) (lf 139101174472891) (lf 1908841) (lf 3424599)) (node (lf 434217) (lf 7047094345) (lf 132506990739664) (lf 3416479)) (node (lf 11879702671) (lf 132505178546321) (lf 139104664395965) (lf 14631067738))))) (node (node (node (node (node (lf 1138823) (lf 16241279011) (lf 1138823) (lf 1138823)) (lf 35737416572945) (lf 50033618231379) (lf 139104060407996)) (node (node (lf 113811198697611) (lf 16912449603) (lf 113811198697611) (lf 113811198697611)) (lf 1396146124410372118) (lf 120410684874907) (lf 3326251)) (node (lf 3959644179) (lf 139101174472885) (lf 66527500754985) (lf 3391835)) (node (lf 1482921) (lf 1646791) (lf 1990771) (lf 3473791))) (node (node (node (lf 11208302727) (lf 16241770610) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 133605361377491) (lf 3195139)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 66524816023577) (lf 105181121517887267174711324) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 35738222010401) (lf 1925227) (lf 3309923)) (node (lf 3288670247) (lf 129207314800843) (lf 2007157) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 105565599039546) (lf 1812062219) (lf 1812062219)) (lf 133603213631667) (lf 2007253) (lf 3457297)) (node (node (lf 86321931657363) (lf 136354877866086) (lf 86321931657363) (lf 86321931657363)) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 2214830097) (lf 11953940565911115726914) (lf 68726792478797) (lf 3342701)) (node (lf 58827831861259) (lf 44535523106831) (lf 139104664576181) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 12885729344) (lf 95118293082253) (lf 95118293082253)) (lf 12416622771) (lf 14430052505) (lf 3490079)) (node (lf 84023517546404981246148614) (lf 68723839311931) (lf 1612345848116068390) (lf 3490127)) (node (lf 106113677861009) (lf 118210990497927) (lf 62129722695729) (lf 3252619)) (node (lf 12684992683) (lf 5436465225) (lf 136905641238713) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 16912449571) (lf 1335435) (lf 1335435)) (lf 11216124826914660876304) (lf 50033618214931) (lf 8658067577)) (node (node (lf 82209907429036952849072136) (lf 128656685744206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12282290327) (lf 120960977551514) (lf 3162419)) (node (lf 6107389979) (lf 139100905971869) (lf 108807751456828358694338600) (lf 3293533)) (node (lf 56628540153895) (lf 1908937) (lf 63228563054643) (lf 11678122000))) (node (node (node (lf 13355835527) (lf 105565330604086) (lf 13355835527) (lf 13355835527)) (lf 32439284441139) (lf 981902380739747986) (lf 3293443)) (node (node (lf 5570256915) (lf 131956025983066) (lf 5570256915) (lf 5570256915)) (lf 136901614297241) (lf 139103053717661) (lf 3244349)) (node (lf 8117414157133615939724) (lf 11806492703664571351072) (lf 1630362445917274154) (lf 3457383)) (node (lf 3825606697) (lf 119860593516682) (lf 68727329415253) (lf 105563317338136))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 8929061901273753084066) (lf 1761367) (lf 3211543)) (node (node (lf 1237015) (lf 136355146301546) (lf 1237015) (lf 1237015)) (lf 1414163272303001626) (lf 128658297348258) (lf 3162439)) (node (lf 270361) (lf 47834058006599) (lf 110016382146554406048989228) (lf 3457393)) (node (lf 129204361715851) (lf 1504246261309030414) (lf 139104664330421) (lf 113260167282716))) (node (node (node (lf 1140973579) (lf 133053792796736) (lf 1140973579) (lf 1140973579)) (lf 12685090997) (lf 136353804878024) (lf 3227941)) (node (lf 118209782145171) (lf 68723570860061) (lf 127008828350631) (lf 3260753)) (node (lf 417827) (lf 127008023044231) (lf 13577380161132188991536) (lf 3449251)) (node (lf 15906250925) (lf 7583965257) (lf 68727329235005) (lf 12885426211)))) (node (node (node (node (lf 1006706695) (lf 1425475) (lf 1006706695) (lf 1006706695)) (lf 106114751783057) (lf 102158438002440724053245970) (lf 8658034801)) (node (node (lf 7674566190327676371080) (lf 138552290541646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 66524279136309) (lf 6241869901) (lf 3391797)) (node (lf 120407060603027) (lf 1581239) (lf 132506789404841) (lf 3408225)) (node (lf 127005338443943) (lf 58829174317131) (lf 1666395090623021106) (lf 9664225296))) (node (node (node (lf 9740205152083657170950) (lf 119858981978166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 63225878470707) (lf 7852433491) (lf 3482023)) (node (node (lf 12013723795) (lf 15435874405) (lf 12013723795) (lf 12013723795)) (lf 106115288604825) (lf 6241787937) (lf 3408193)) (node (lf 2214780943) (lf 581699) (lf 129758144512202) (lf 3309929)) (node (lf 11879653543) (lf 6241755211) (lf 66528305913909) (lf 119856968712216))) (node (node (node (lf 10403045515) (lf 131953878499386) (lf 10403045515) (lf 10403045515)) (lf 3825639475) (lf 188022327394326) (lf 3522841)) (node (node (lf 3691192343) (lf 138554572243056) (lf 3691192343) (lf 3691192343)) (lf 12685107355) (lf 860261) (lf 3424585)) (node (lf 35736342732817) (lf 56630687883271) (lf 132507057873069) (lf 3391859)) (node (lf 3288703019) (lf 114912858267791) (lf 1135043461982617780) (lf 126454307012636))) (node (node (node (lf 5301723147) (lf 14362001475) (lf 5301723147) (lf 5301723147)) (lf 1499191) (lf 51133398278219) (lf 3162407)) (node (lf 1253401) (lf 68723839311901) (lf 1044962122311188646) (lf 3342675)) (node (lf 1466531) (lf 1646665) (lf 132507057856689) (lf 3219847)) (node (lf 11879702699) (lf 132505178595529) (lf 14020102025498287898684) (lf 14362001443)))) (node (node (node (node (lf 4764852231) (lf 1425509) (lf 4764852231) (lf 4764852231)) (lf 132504104607917) (lf 118211795902611) (lf 8657969217)) (node (node (lf 7674638256168252833928) (lf 128657222615126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 66524279136297) (lf 6241820701) (lf 3473719)) (node (lf 120409073868939) (lf 1499311) (lf 136905372803241) (lf 3514795)) (node (lf 127005875298439) (lf 58829979607051) (lf 134156727894226) (lf 131951059927056))) (node (node (node (lf 900812294115631238) (lf 131953610063926) (lf 900812294115631238) (lf 900812294115631238)) (lf 92487031301390908245950482) (lf 1745107) (lf 3326217)) (node (node (lf 14161436819) (lf 16643981413) (lf 14161436819) (lf 14161436819)) (lf 7084382990303170461848) (lf 1585337443753263136) (lf 3522881)) (node (lf 157232310435854) (lf 598083) (lf 1941613) (lf 3457387)) (node (lf 11879653513) (lf 7315628109) (lf 139104933028083) (lf 136349643374616))) (node (node (node (lf 13624369291) (lf 12885450816) (lf 13624369291) (lf 13624369291)) (lf 7852204085) (lf 118211594469526) (lf 3359007)) (node (lf 5838659603) (lf 1548349) (lf 57731273482311) (lf 3342667)) (node (lf 4362346513) (lf 118211393167559) (lf 138554371817644) (lf 3178869)) (node (lf 4094042157) (lf 114363102445710) (lf 13872528070710125199416) (lf 136349911810076))) (node (node (node (lf 113809185431691) (lf 15704342595) (lf 113809185431691) (lf 113809185431691)) (lf 11437233557518980268054) (lf 1558296054712647706) (lf 3326247)) (node (lf 1269787) (lf 139100906021045) (lf 66528037642343) (lf 3473751)) (node (lf 10773348927599370633250) (lf 5436416009) (lf 132506990739632) (lf 3359103)) (node (lf 792729753094504590) (lf 131955422773448) (lf 139104127525053) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20522a8c4d90aa1 0xfa41e548df8416 0x5ac0b884e491c3 0x23961c5834a91c7) (w 0x239e1f0838507b9 0x197a474c7810e55 0x23ae35a865f8f02 0x1e0435a48ed8276)) (q (w 0x23c6087813a91df 0x23ce459885b02aa 0x1af235fc63b0d7d 0x23d633383330c72) (w 0x1ae447bc76f0ed9 0x1db43b7874c91f3 0x23ee1c584728e9b 0xd2a47ec4cd09e1))) (q (q (w 0x197c3b448ff88ce 0x1db43b787189203 0x1784481c4c10edb 0x241e0aa84c0920b) (w 0x1c52484c4ff0bb9 0x1dfc306490b8cbe 0x1e043b4490d8c7a 0x24463c08714921f)) (q (w 0x1c54489c7810efd 0x245e26089158c1a 0x1a9a48cc8e90ed1 0x246e38a86a78f02) (w 0x13a448ec6370e5d 0x244e4898768923f 0x243c34c49218c1a 0x248e1d38488921f)))) (q (q (q (w 0xf7a292c1bb0a49 0x1e043a5492591ca 0x24a61fc834a924f 0x1f6a495c63b0cd1) (w 0x1832496c8af0936 0x18ec3c5492f8f12 0xf82334c6690c1a 0x3944784931869a)) (q (w 0x1f6a49ac1551267 0xd341ef493785ca 0x24ee1a684529273 0x130249ec3f907bd) (w 0x4f20adc3f302b6 0x25060aa893f821e 0x4a4a1c7150981 0x1a3a4a2c1770496))) (q (q (w 0x8fc335868f8eea 0xa74140494782fe 0xe2427685229293 0xcb6173832c9297) (w 0x183c2da82eb0be5 0x15b4493872a929b 0x53c06b813e8e57 0x253e133824c924f)) (q (w 0xb344a8c6a70d69 0x184c0aa82e7065e 0x25562aa857c92a7 0x13ca4abc43f11c9) (w 0x20bc43485130336 0x66e438886d102a 0x1c5a4acc5bf0b45 0x1c724adc77b0efa))))) (q (q (q (q (w 0x257e35e895d8e3e 0x1eba4b0c7510dc9 0x1c7c37349638c42 0x259631087ca8dcf) (w 0x12fa31ac6350d39 0x1df435b469d9216 0x46400946b78ef6 0x1e043824967822e)) (q (w 0x1aaa4b4c7150e0b 0x1df4354496b8c72 0x1c224b6c6610d53 0x1884423496b92d6) (w 0x25c6310886492df 0x4a3fec7fd0025 0x1fb400947f18fe2 0xd1c31986cc8fdb))) (q (q (w 0xda41ec49738cea 0x25de3c2860c92eb 0x1a6247fc46311fd 0x23e42f049798f02) (w 0x25f64bc86b492f7 0x1bf24bfc22d059d 0x260e33189818ede 0x1e0437c498588ae)) (q (w 0x262631a8662930f 0x1b8a3f4c7e90025 0xa7445246e39302 0x1c524c5c863106a) (w 0x1df43bd498d930e 0x18e631c8666931f 0x19c4120862d0d21 0x199e3fc818a8c5b)))) (q (q (q (w 0x19d23fcc6c3068d 0xcc2319c17f0c66 0x16fc2d0467592be 0x264e26685389323) (w 0x1c544cac7810dc1 0x26663be8706932f 0x19924cdc35f07bd 0x1864438499d92c2)) (q (w 0x145c27c499f8c42 0x12224d1c1971343 0xb943f049a58752 0x23bc3bf49a785ce) (w 0x139a4d4c60d0662 0x23d409f49ab89fe 0x26b63f2801291eb 0x26be0db81bb0b05))) (q (q (w 0x16042bf838d0a45 0x214c08087d69363 0x1e2638f87889367 0x160a4dac669027d) (w 0x100a4dbc38b071e 0x1d3a4dcc3df0716 0x7cc29d46378c6e 0xd2420149bb83ce)) (q (w 0x26fe3c0873a937b 0x1d362b6874d0bc5 0x1d624e0c36d07bd 0x1e043aa47598ede) (w 0x27161b583de9387 0x1cee19788ef0e75 0xd2a477c1bd0455 0x1df434d49c78836)))))) (q (q (q (q (q (w 0xdac1f049c98eae 0x27363b485e29397 0xb3a4e7c3e307bd 0x1dd431149d192a2) (w 0x5fc002866b13a7 0x275e2d585e093ab 0xfa3abc77d0ead 0xa74435403f8722)) (q (w 0x188c00249d9919e 0xe141ba46238c4a 0x276e01983de8c4b 0xf724eec5a90b29) (w 0x1efa312c3e10c4a 0xb424efc29b053a 0xa7440a49e192a2 0xfdc1a549e39022))) (q (q (w 0x18ee31d86ac93cb 0x13424f3c2a10bc1 0x1a9c3bc44d182f2 0x27ae1d383e093d3) (w 0x15fc2c0838d0801 0x16402d853c93db 0x273627f89cc93df 0x14e24f8c4ff0bc5)) (q (w 0x169c30049f38aaa 0x169c16f860493eb 0x27e62aa860093ef 0xd2a4fdc2370b2d) (w 0x27fe24489fd8952 0xa0a500c4470ba5 0x14fc4fa4a0392fa 0x169c30249f58b22)))) (q (q (q (w 0x1cfe3a8873e940b 0x281e30382710c01 0x1cf2504c237059d 0x15e42ae473d8efa) (w 0x283631d82cc9417 0x14aa507c5150af9 0x14fc2be4a118a7e 0x285610085829427)) (q (w 0x1bc250bc44b0c0d 0x286636186f18eea 0x1b0c36cc7750db1 0x124250dc3470742) (w 0x15042fb4a1d874e 0x28861508870943f 0x1242511c43f0695 0x1dbc3964a25884e))) (q (q (w 0x28a61b483e0944f 0x1f2a515c05707b9 0xd422f4a2d85de 0x11141a54a2f8062) (w 0xf62519c38b1463 0xe1c1b94a3586be 0x16040e08522946f 0x111c1a545238afa)) (q (w 0x111c1c8834a9473 0x28f61b5845e9477 0xd2c51fc4450919 0x18f43aa85909483) (w 0x21a4262886a8c7b 0x27d64fa852a8eab 0x1b0a521c73f0a5d 0x274e1a3800513a6))))) (q (q (q (q (w 0x2916117823513a9 0x17f62fe82710bad 0x16124b9c97302fd 0xb7c3034a478402) (w 0x292e22386009493 0x1ea2526c63b059d 0x21ca527c8110536 0xdc2528c6130c42)) (q (w 0x19d425e4a53870e 0x29561f984c08ceb 0x167a52bc71f0ea5 0x10842468a598896) (w 0x29761d383d894b7 0x20aa52fc38708bd 0x18b40bf4a618c0a 0x7cc299855c8c5b))) (q (q (w 0x298e30286010b3e 0x4ec532c90b0979 0x122407f849314cf 0x4ea534c427144a) (w 0x1df43304a6b81b2 0xb3c4b6813c94db 0x1782537c2e702a2 0x16a4489c60d1226)) (q (w 0x29ce48a84bc94e3 0x11f453ac9990f05 0x184c24c8a778c1a 0xe541cd89d294f3) (w 0x29f6266859e94f7 0x180253fc96d05a1 0x17c1d84a8183e6 0x4fa541c48d0912)))) (q (q (q (w 0xcba542c2831312 0xcba543c61505ee 0x165a4bdc61b12f6 0x1772544c5310592) (w 0x13c42cf84fd0b4e 0x2a36112857e9517 0x160a547c5410a55 0x26342604a918a26)) (q (w 0x29b43834a9388ae 0x43c24088f114db 0x103c20389d2952b 0x2a663c3860c952f) (w 0x1cbe3978a9b8ea2 0x178c10084fd0b05 0x120254ec2a70666 0x157a54fc3990206))) (q (q (w 0x2a862c1857d03de 0x2a8e384871f125d 0x2a9625e83270bc1 0x4f4553c90b0981) (w 0x2aae03a83eb1553 0xeba556c1010275 0x117a557c34b0836 0x12642404ab186d2)) (q (w 0x28ae02f8a2a9567 0x2a962d48aa50be9 0x25a623f89690979 0xe8c31886b30dbd) (w 0x295c38e4ab5800a 0x14041f7856c94af 0x13044cb83ca956f 0x26264c482829573))))))) (q (q (q (q (q (q (w 0x8a440a4abb8276 0x2afe553813a957b 0x29ca560c3e90ad9 0x261409d4ac38936) (w 0x1302562c0e5130b 0xfc42604ac787ce 0x125c3c083470e2a 0x1b343068a730efe)) (q (w 0x37c00286310d66 0x207c3f1881701c6 0x13041f488249593 0x1e0441587150aaa) (w 0x1834539877f0932 0x2b360a587c49597 0x1c02567c14f0f51 0x115c3c4c60d0f12))) (q (q (w 0x2b4e33488f095a3 0x29ca56ac7830c19 0x2b4c4094ad7894a 0x2b6e18187c495b3) (w 0x2b7624c849b1056 0x29ca530c49914c2 0x124c5304adf8932 0x1dec3be878294c3)) (q (w 0x17c4570c60d0ef7 0x1714415849915c7 0x1b341a34ae58b4e 0xf2c35983e50d9b) (w 0x14140c98a7b0cfe 0x138c274840f0a0e 0x1bf439686e508a6 0x1e1c261876f0ea2)))) (q (q (q (w 0x2b94306859f0f0a 0x10cc40f87e3102e 0x1de42f9467f86a6 0x2b62574c78115cf) (w 0x19a409d4aeb829e 0x2ad4551848295db 0x1bdc20b8969092e 0x34400286310d66)) (q (w 0x1ea4575814f01aa 0x149c3f1881708c6 0x204c087844f0866 0x138a06ac0430782) (w 0x1cbe41284ff0e5e 0x92412380d50025 0x161c3f284470b46 0x138c48c85e281ab))) (q (q (w 0x2466410882509fe 0x12f434cc9110d31 0x244606b814f0506 0x244235bc6b70bed) (w 0x24642aa882b0932 0xa84116845f069a 0x244405b80f29223 0x168c40884630f52)) (q (w 0x20a4223859f0986 0x35640e80d508c2 0x138a397c72f1041 0x244627f872b8e56) (w 0x2bac0a78a6114e5 0x246623587a901b6 0x2a8e408881b0b82 0x100c2ba82890bd1))))) (q (q (q (q (w 0x2a8c124801300fe 0xf843f285c10b46 0x17c2551c37507b2 0x20ac24c84b912b6) (w 0xa0a577c5a70b8a 0x39414987510d3e 0x24c2b680fd0e9e 0x209420184ff012a)) (q (w 0x29ca049c3e31042 0xb9c409469f82a6 0x126434f4af1902a 0xfec4158af38f1e) (w 0x8b429f80930aaa 0x3d605b80f48127 0x2cc57580930f51 0x3943f28013128a))) (q (q (w 0x1e3c0a989168127 0x3d41f1809300fe 0x24e414881b1022 0x1e3c0a98ac915b1) (w 0x91c009804300fe 0x1f942d180930492 0xf8c577881b0866 0xdd41ec83e10a7e)) (q (w 0x2a6c3a740939546 0x24a3a7c56d01eb 0x1d32049c81d01aa 0x2baa06ac4ff07d2) (w 0x1ea405b80f3048e 0x33c22384630b46 0x11ac3d4474d88be 0x36c0ae8a92928b)))) (q (q (q (w 0x2b2c0a789449537 0x13fc1f4872a928b 0x1c0638f87009547 0x2044564c0e515a1) (w 0x50256cc3531597 0x19fc33480e300f2 0x19fe409853f021e 0x1dee306877b0bed)) (q (w 0x2b6413b82470cfd 0x19fe29f8ae50b46 0x208456ccad91031 0x1dfc1738ae895cb) (w 0xc5c409860d102a 0x169c2e2882b0636 0xb9c5264ae98a7e 0x183440a878b021e))) (q (q (w 0x15544158a4d862e 0x8b412388130e5e 0x2ba42cf85a30986 0x2514414835315ca) (w 0x20641b9874d1036 0x24e410881d0126 0x1e2a1b9c3e30795 0x1834169874d8c76)) (q (w 0xb3c4f485f6928b 0x4c08f881305de 0x1f1407f822d0176 0x20ac2d187e512ce) (w 0x122424984a90896 0x24e29f80930922 0x20944b3c9211211 0x2b96223859e93d3)))))) (q (q (q (q (q (w 0x24e0498ae98a66 0x2bbe39086bf150d 0x1e2c351c6c10d45 0x205257ac60d0506) (w 0x53c5394af7953a 0x118c3d48af98932 0x2bf61f183d895f7 0x29344094aff869a)) (q (w 0x111c2d1822d048e 0xbc1ec4a4d903a 0x245425c4b0187ba 0x2c04582c3e31607) (w 0x20641a98ac8960f 0x29344088499160e 0x24c40e8afb1036 0xac1f04a4d9042))) (q (q (w 0x2bc257dca3d06d6 0x117a578c31b062e 0xa841a6881101e2 0x1ea441480d51546) (w 0x2bec23184611032 0x2464488882881ab 0x100c04183e1069a 0x208429f8b0107c6)) (q (w 0x204456c8555104a 0x36457549119042 0x1caa48cc46b0f52 0x100c04183e1069a) (w 0x1cae27f8b0107c6 0x20a4395867f1031 0x168c48882471232 0x167c26180d51036)))) (q (q (q (w 0x24c2aa88250b8a 0x2934415853f1042 0x1222049cae9103a 0x2ba404980d5888a) (w 0x15b452b84b88127 0x1cae2668ae48cff 0x187441240938126 0x1554309882a9223)) (q (w 0xdd2049c0931222 0x205248cc3d91602 0x24c1a54a4d862e 0x54c3c740939446) (w 0x2b66072813a9547 0x114a572c4210695 0x1dd43614ae98f12 0x1d8a361c3470e46))) (q (q (w 0xd1c2dd86cb0e26 0x2c1e27f84e295d7 0x2c2638c898108a9 0x2c0a363c6c7068d) (w 0xd41b84b0b87d2 0x2c3e2788b0d89e6 0xdb427d4b1189fa 0x2c560a184c09627)) (q (w 0x1496278852509f5 0xb4a58bc02d07bd 0x16fc3004b19821e 0x4c0748ace9637) (w 0x43c24047e58fca 0x115c4c684b8963b 0x1b2e3658346931b 0x169c58fc4c30b3d))))) (q (q (q (q (w 0x169413685d69643 0x24842f14b238b3e 0x2c963b685dc9243 0x1442593c14b0979) (w 0x2ca627184e9035a 0x43c0818adb1025 0x103c2038a7a95b7 0xf2c22985050042)) (q (w 0x1b8437c84e309d2 0x1c5438f87810e62 0x186425c898d0e3a 0x28641a346e186a6) (w 0x1ea457c882a8df3 0x2444222846b1636 0x204c18d88108e3b 0x244619888148e63))) (q (q (w 0x54c40a82290f1d 0x160456f8a1982aa 0x204a57cc0930e3a 0x8b40e182d91632) (w 0x2be41fd8af29633 0x15f2579c0930e3a 0x14ec27e839306e6 0x1cb43728b1909c6)) (q (w 0x1b043b787510d5a 0x18343c587850f0e 0x1c74579881906a6 0xdce04988211036) (w 0x2c6a29dc71f0e11 0x184c1b946ad888a 0x118404986ad1056 0x17042d1859f0986)))) (q (q (q (w 0x47c24843738696 0x1bf406c8456823f 0x1ea430687850ede 0x12a458d46ad88d6) (w 0xd4c30986ac8dfb 0x206c06a83a71032 0x183206ac82108c2 0x35441546ad8e9a)) (q (w 0x24c1b9881d0dfa 0x39414140d58696 0x1bf64f4882086e7 0x2072384c5231049) (w 0x1c760a78adf1246 0x13041f183e90e11 0x18343bf87810e2a 0x1ea438e8819029e))) (q (q (w 0x180441580d511fe 0x24c51c834b088a 0x2acc0868a968e13 0xfb448c839314f2) (w 0x1c5438384b907c6 0x1dfc3c187810efa 0x1cbc306835106ae 0x207c3f18817104a)) (q (w 0x1c1e24c881b1042 0x148c1fd869f0f1d 0x20a404984990e0e 0x167c2618923103a) (w 0x1114300882b0e12 0xd2c06a8a390126 0xf8c24c86e08d3f 0x1f8c40b872f0a46)))))))) (q (q (q (q (q (q (q (w 0x20841a98829103e 0xf8c37283ca8e0f 0x1cbc3c385230ea2 0x207424483930c1a) (w 0x1a7c40c83530e0e 0x180441587091036 0x20a41a58093088a 0x167c261882101aa)) (q (w 0x12a4300469f9472 0x12f448d82ce8953 0x1c1e0aa810f0dcb 0xeba384caef0979) (w 0xebe29c853700c2 0x2092356c6ad059d 0x20aa38ec821160e 0x124c24c872d8c02))) (q (q (w 0x1f8c40b86e10e9b 0x39440846e1903e 0x20a430c869e8eff 0x29d423f40d581aa) (w 0x13f42ee469f8c1a 0x3523c0c829161e 0x15f206ac34b0e56 0x1d409e472b8a26)) (q (w 0x1e1616888128f07 0x942267c179099d 0x5cc0d0425182ee 0x134e0bc84d28343) (w 0x74a0e8c17503a1 0x5d40ea41d382ea 0x68e0b981a283ab 0x93a129c17704a5)))) (q (q (q (w 0x5dc126424f82ee 0x1e1e0bb894e849b 0x72a2fec44b0bf9 0x185c48441cb82da) (w 0x143626b850c9213 0x241a2ddc4db0b75 0xcdc1ae49078c42 0xe9619c83a486bb)) (q (w 0xe821d1c3390745 0x135c28743a18672 0x144626b85108a1f 0x16e22dec4db0b79) (w 0x5bc12045b989b6 0x8fe0b7823e8483 0x64a11ec16f0479 0x13642a9419382d6))) (q (q (w 0x153e26c854e8aa7 0x105220cc33b0831 0xcec20b44158676 0x7260b681c8882f) (w 0xd6a0cac16b0329 0xcdc1ac435b866e 0x13260b884c886b3 0x132a263c171098d)) (q (w 0x18644f344cb82e2 0x56e30e815a9237 0x251a4a7c61d14a9 0xce455a494782de) (w 0x27a619c8a7a93cf 0x2a5a33ac6210ce9 0x187433f4a558676 0x250e30d89428cff))))) (q (q (q (q (w 0x12317c62f0009 0x189c00246318c62 0x18a631480048c4f 0x5fa002c62b0009) (w 0x19b40bf462b8cd6 0x19b6337817e8cd7 0x5fa337c67102fd 0x1a5c132417f8ce6)) (q (w 0x19c6362834684cb 0xe0a1a3c6c9068d 0x1e2c30643838dae 0x9963be82648c1b) (w 0xe0a329c76f0ca5 0x1d4432343838ede 0x195638f86548c8f 0x192232dc71f0cb5))) (q (q (w 0x1b0432b46498d82 0x1976360865c8caf 0x1b3a339c7750e45 0x1dd433b46978eea) (w 0x1a063ba86808cef 0x189a360c7770db5 0x1ddc33546278eee 0x19c63bb86708cd7)) (q (w 0x18a2362c7670e49 0x1d9c33646298ece 0x1b1e3b386c68cdb 0x1bba33dc7490cf5) (w 0x1d2400246c98e92 0x19be3a4866e800b 0x1b4a1a3c749068d 0x1c4c37a46cf8e26)))) (q (q (q (w 0x1b5e389870e8da7 0x1b2a317c7130c5d 0x1acc31f46cb8e26 0x1a1e35986868c7f) (w 0x1a52346c6b30d19 0x1acc31846958d66 0x5ce0b980128c63 0x4a0c1c1830025)) (q (w 0x5d4009417982f2 0x5de0bb801282eb 0x4a0c0c1810025 0x201400946b39012) (w 0x4e40680128db7 0x62a005c00b0315 0x440c5400f801e 0x62e19e84c88023))) (q (q (w 0x132a263c33d098d 0x13540c544c9867a 0x131e26a84c68317 0x252a264c4d50991) (w 0x185419644cb8376 0x1bbe0a98aaa865b 0x35237ac61315bd 0x1014574470f9446)) (q (w 0x1c7e37e88288e27 0xb3a391c34d07b1 0x133c2cf47258d52 0x3c00581768e93) (w 0x1d9e172832e8ea3 0x1dbe21780bf0b41 0x1dd6282850712e5 0xcc23bbc90d0d69)))))) (q (q (q (q (q (w 0x3d42b8477d8d7e 0x201631786928f17 0xb94404c101059d 0x1c963928660901b) (w 0x2b624a5c04714a9 0x110452c4a758206 0x168422185a494b3 0x26764ce813c94f7)) (q (w 0xc5c4084a9787a2 0x2ad602d83b29557 0x72256fc3df07b2 0x1cfc54c4aef8222) (w 0x2bce4118825151e 0x1fe43428aef0c45 0xd3c0ee83bf0d96 0x11f4241804906aa))) (q (q (w 0xf341e5852b0a62 0x24bc4b0873f0a76 0x1f8c40b881f1532 0x7cc2ae4aef8732) (w 0x18c258cc60515f3 0x2cb60718b2b81be 0xbd43194b2f827e 0xd541a789d29663)) (q (w 0x2cd61b689ac9667 0x14aa59bc405163d 0x1ddc1994b398986 0x1ade35b83309677) (w 0x18ca588c4c31621 0x101449d4b3d8366 0x4400589ac967f 0x10142d14b41801e)))) (q (q (q (w 0x25ca5a2c22d1687 0x40c5354b47838a 0x20942a0877a9693 0x144c5504b4b9046) (w 0x14fc10086b6969b 0x1ade289857d0b06 0x1e2a5a7c3170efd 0x3c44d64b518a82)) (q (w 0x15f44124b5381de 0x2d5e02783a096ab 0x46c4094b598a5a 0x2a1c19787c505ce) (w 0x2d6e202848c950f 0x27a25aec31b1025 0x2b842fa4b5f8826 0x2d8e35f832e96c3))) (q (q (w 0x2d9615982b91681 0xf7a5b3c777065d 0x2da602d800706ea 0x2db648c8b6b8766) (w 0x14925b7c58d0be9 0x1644261893b9276 0x2b5449787570e02 0x1f14226812c96e3)) (q (w 0x3fc56d81030c0a 0x2dce11b8aba889b 0x15825bac3030c09 0x14dc5bbc53d03d2) (w 0x2dee292882096f3 0x2df6300853f0ad9 0x142428581df12e5 0x15b42b885f3129a))))) (q (q (q (q (w 0x120a5bfc74b0ef2 0x27a25c0c3cd008e 0x1cda5c1c355069e 0x18c439c4b858d96) (w 0x164458885dc970f 0x2e262aa83ae9623 0x2e2e33587350a19 0x114c295873f0dfd)) (q (w 0x10341cc8353098a 0x115c0368938971b 0xd341a98b7a9273 0x1494262882096f7) (w 0xf4c41184d315e6 0x209c24489230726 0x28ac58089ac971f 0x3943984487890e))) (q (q (w 0x2e4e186812c9723 0x2e562a6854b12e5 0x18025cbc5410ad9 0x2e662e58b199632) (w 0x18025cdc0ff0919 0xe4c2444b9d8b96 0x2de25d0c405173f 0x16a43964b79874e)) (q (w 0x9c4303472d8b4e 0x2e9613885d29747 0x15f25d3c02f08bd 0x2eae2ee8ba989fa) (w 0x25dc3ac88f71621 0x2e943034b118dfa 0x24c57c4ba58c02 0x1714249874d0c0a)))) (q (q (q (w 0x12452a4af98696 0x14c447083cd06aa 0x1f8c40f839915de 0x1b9c56a873d07d2) (w 0xf8c2be4aef925e 0x62c1a88452975b 0x5fc33984050d96 0x130c151862b0b3e)) (q (w 0x14bc2958815038a 0x1f1429f8813061a 0x126c3a68a610c0a 0x205c40f8493092e) (w 0x14325d7c8270fc6 0x167c39a84cf09ba 0xdf41f284050ce2 0x17145d784b908fa))) (q (q (w 0x17740da834b0866 0x23dc4cc873d12ba 0x2b5449789131302 0x207c411839912ee) (w 0x209c40e8819102e 0xf8c3704baf8ac6 0x13342cc88210a46 0x35404988290986)) (q (w 0x2ebc370c093075e 0x209c40e88191052 0x4445994baf9036 0x8b420282cf08a6) (w 0x71c2618a7b0b3e 0xb7c297852b0696 0x2984302853f1026 0x124c24b84390e9a))))))) (q (q (q (q (q (q (w 0x169c3f18817103e 0x7742a941118732 0x2ece2988bb18a56 0x167c36384c30e86) (w 0x101420383e707ca 0x2574088847d0972 0x18ec4c089990e7a 0x18344bb8ad5125e)) (q (w 0x20ac40b881f0732 0x208a088c5a70ac6 0x206c5d781110dc2 0x209c415881d1032) (w 0x2ebe29f8b388dc3 0x105a33ac1590ce9 0x2b743034bb58df2 0x13345bd4bb78926))) (q (q (w 0x101422983531042 0x1cb45884b7b81aa 0x13405386309623 0x29e1cc852f0906) (w 0x2a44f48b810c61 0x14fc05384c70b2e 0x1b2c36687271622 0xd542498497092a)) (q (w 0x115425c8353069e 0x1cf4373895d08a6 0x24bc4c087591332 0x20941f4897715aa) (w 0x20643f18817103e 0x29da588c81b081a 0xf0c25c4a778732 0x26644ae845308fa)))) (q (q (q (w 0x25dc56a892f1302 0xd7600f835c9703 0x2ee61f483cd11c2 0x204c16f81d705a1) (w 0x16b4530860502fe 0x124c3f1881f0b4e 0x2eec23b85909777 0x2ee41cc847b098e)) (q (w 0x19c436586d10e4e 0x15c427f850b0a12 0x125c40b881f0ada 0x183431d83e9092a) (w 0x24bc37389770eb2 0x274a5dcc90d0e96 0xf441f3804900f2 0x13f4278834d0796))) (q (q (w 0x120c20985890bba 0xd2c2628821089a 0x207c29f852b0a5e 0x134c1cc87e3102e) (w 0x1432226c5870a4e 0x244c5ddc5dd036a 0x23dc2628589177b 0x1d0c5d98bbf92ee)) (q (w 0x102c33886c70e6a 0x2b5439e839914ee 0xe64262852a9767 0x2f0629f85551046) (w 0x20525e1c40d1701 0x12bc1a54bc5865e 0xc345e4c607178f 0x52c0aa87c5102a))))) (q (q (q (q (w 0x2f361c9847c9797 0x35426684050a6e 0x2f46202845e979f 0x1d1a5e9cb0b1049) (w 0x113c5884bd58c66 0x206441288291772 0x1d342238ba49623 0x124c2c38b110a7e)) (q (w 0x2c4457c88269623 0x2be6415881917a6 0x1cf425c83e50899 0x1b9c29d895d11ee) (w 0x1114497897715aa 0x15541a588230866 0x180a588c8291056 0x5642d387c5061e))) (q (q (w 0x13f45a088150bba 0x15f411382210452 0xf8c1f5878f0b02 0x29cc4ae88f70972) (w 0x2f5e415892f12ee 0x2f5a525c4451495 0x14aa588c8291622 0xe6456a873d163e)) (q (w 0x208c1a585c5087e 0x148a58fc53f0126 0x2f2c5394bd9979e 0x89c1108b4097b7) (w 0x209c58f8bda97bb 0x2be441588191622 0x11344114b11903a 0x14ec47b873d0aaa)))) (q (q (q (w 0x24bc4bb8ad50dce 0x2c7e5258ba4889b 0x11364148587089a 0x574153873b0a55) (w 0x23fc2cf87a90986 0xb7c18688150dc2 0xe642e2843f0c0a 0x14fc04988230696)) (q (w 0x209c40e88191052 0x292c1a546e19056 0x1f1422686e10e77 0x124c24b84950936) (w 0x207440c8af91622 0x2a24241444d9056 0xf9c1f28bb28dc3 0x5741974af98972))) (q (q (w 0x15cc0d785de9623 0x15042f84bb38a16 0x2f7e24c8b0a97b7 0x5fc2d682a31225) (w 0x142c28482050d96 0x18dc1f4856d0ae2 0x2f8624a84971532 0x2f7c23a83c10899)) (q (w 0x2f965a7881497c7 0x2ee45f0840d08aa 0x1c042c38ba50a7e 0x257458a8be30692) (w 0x2c2c24983e9125e 0x1f8c4148bdf1056 0x153a5dcc81f102e 0x14542784bdf8e86)))))) (q (q (q (q (q (w 0x2f5a5f1c36517c3 0x284a5ebc82b0aaa 0x17742f88be789fa 0x23dc5eb85a917d3) (w 0xf8c56a898f12ee 0x2f5e497895d0972 0x9740da854902fd 0x1b2c2ee85f10bea)) (q (w 0x2be420585a914e2 0xf945eb882314ee 0x23dc4c784b907ce 0x24bc4bb8ad512ba) (w 0x20a43f18817103e 0x1ea257ccbb9104a 0x1e3c0b0816515ee 0x50c26083e307d6))) (q (q (w 0x134c4108be3089a 0x11d41e085551782 0x24bc4ae882b0b0e 0xd245d24af79052) (w 0x50c5ebc44d1783 0x5845eb4beb9056 0x2fac26083eb0f1e 0x2af25ebc82b0782)) (q (w 0x1e3c55ec581153a 0x53c26083e307d6 0x11d457b8bd70f52 0x20a4497895d0b0e) (w 0x1554053882295ef 0x29e3f188170a7e 0x1e3c0b08abd0f51 0x50c26083e307d6)))) (q (q (q (w 0x1b340538bc1089a 0x11542298355069e 0x1cf457b881b081a 0x14ec4ae86bf11ee) (w 0x18344bb8ad50e02 0xf0440b881f125e 0x124c414858708ea 0x126c3e28495092e)) (q (w 0x209457c84991056 0xd9427840a79772 0x208a57bc4cd157b 0x13345f14af98732) (w 0x2f0605784169773 0x2f5e1c483850af9 0x2fae2c0838d0afd 0x11f25f6cbb90125))) (q (q (w 0xf2a5e0cab31782 0x160a1aec3cd06ba 0x2fc640a8bef8452 0x13f4283817f05ea) (w 0x2f0426483c309c6 0x1b2c3c786f30e4e 0xf8c1f283eb068e 0x17dc25c85b50b66)) (q (w 0x26644c7895d0be2 0x25dc56a892f144e 0x24c415882106ee 0x207c293855517da) (w 0x113c41387e3102e 0x10cc1a54bc18a7e 0x2fd623387a897e7 0xf945da8bf3029e))))) (q (q (q (q (w 0x120425c80af07ce 0x24bc539899912ba 0x208c1cc8a7715aa 0x113c40b881f1782) (w 0x12e41f18bd89783 0x2b54497899912ba 0x29c41388291782 0x15f25eccb0b104a)) (q (w 0x257425c83e3071e 0x20945e08bd9125e 0x2f6641480a71616 0xf945da84371755) (w 0x12e405783e307ce 0x23dc4cc895d0902 0x29dc4bb8ad5125e 0x2f045ec88230732))) (q (q (w 0x20a440b881f089e 0x29de5858825014e 0xf425d5c4cd1645 0x27a43118481008e) (w 0x132422b84e90042 0xf9436587f90e4e 0x2664373895d0972 0x2b544978981144e)) (q (w 0x2e04203840f12ee 0x2ed641089e986a6 0x24c1a483771756 0x205c40f85270aaa) (w 0x209405388270fc6 0x206c5c084051616 0x6c1e84bc194ee 0x29545ecc35508ae)))) (q (q (q (w 0x12e402683e707ca 0x1b9c4ae84810a5e 0x24bc4c089990e7a 0x208c1cc897715aa) (w 0x1f8c40f853f1782 0x2f0653b881b1702 0xebc4f484cd1041 0x207c29380d506ee)) (q (w 0x11d41e087e3102e 0x27a65c08405104e 0xf4429883530315 0x188c023804d17ef) (w 0x1b2c3fc872717b2 0x120425c83e707ca 0x266439e86e712ba 0x25dc56a892f1302))) (q (q (w 0x2f044f488230732 0x206c5c0840f080e 0x1f8c40b881f14ee 0x23f441149e9814e) (w 0x2f06266853694ef 0xe644118af70125 0x142433886d106ba 0x207c29f856d09fa)) (q (w 0x2bde410844f102e 0xf045fcc4cd075d 0x208457b835d15f2 0xfa422784751052) (w 0x207c33886d1104a 0x97c2dd4af7902e 0x13fc4848af98bc6 0xddc1a3876115ee))))))))) (q (q (q (q (q (q (q (q (w 0x257431b8b15089a 0x24bc54c88f70dce 0x207c41283e912ee 0x11d441483c1102e) (w 0x27a424c8495092e 0x167a57bc0a7104e 0xd2c2238b15883a 0xe6429584c317c6)) (q (w 0x2fb629f8bed1046 0xd945fdc19909f1 0x244c1a5851713c6 0xc3c2d385c51682) (w 0x181c3a68311061a 0x124c56a873d17da 0x1264415849b0f8a 0x2bdc05388271052))) (q (q (w 0x171458a4bed93d2 0x2be657c85dc962b 0x1814131830d1789 0x20ac48985a70b76) (w 0x2fd25e2c60d0d7e 0xcd25fac815054e 0x5941148bfd861a 0x1e3c5e2829317ea)) (q (w 0x137c1e583eb096e 0xddc1a3876115f2 0xe642958b150696 0x14fc2aa8823099e) (w 0x124c4138817103e 0x126c3e28495092e 0x25dc47b84991056 0x24bc3738ad50e7a)))) (q (q (q (w 0x2fd42264bc59042 0x291a226c8290286 0x1134260833107c6 0x205448985dd09fa) (w 0x1d3416f830d0b4e 0x23dc4ae8bc50c0e 0x18344bb892f0d7e 0x20a41e08af717da)) (q (w 0x126c3e2849308ea 0x29c4f484991056 0x114c23b88e0889b 0x62c5778a76948f) (w 0x1b2c39388271042 0x13f41a98817103e 0xd3c1a3876115f2 0x23dc3738a47069a))) (q (q (w 0x207c4bb892f1302 0x125424c8497102e 0xddc088878094ef 0x130c0c587270d96) (w 0x155441183990a56 0xf0440b881f0a7e 0x12644158495092e 0x29dc4128821104e)) (q (w 0x29c4f4844d1036 0x1cf44bb88f71052 0x2f5c5fd411195aa 0x244c1a5851713c6) (w 0xc3c2d385c51682 0x181c3a68311061a 0x126c3e284930222 0x208424c882b104e))))) (q (q (q (q (w 0x113440d8a77104a 0x44641480a713d2 0x14fc2aa852f1045 0x2edc16f878495df) (w 0x29540248aef0c0e 0x2f641e583d107ce 0x1b9c229847708f2 0x24bc31d89810e7a)) (q (w 0xd4c306897715aa 0x206c53b88250222 0x20a43f1881f089a 0x126441584970926) (w 0x13e2053c0a713d2 0x171c2d0411186ca 0x1e162aa8a82889b 0x9f40c949e98782))) (q (q (w 0x139c2f181ab002e 0xf9c2828383079e 0x205c40f867b068e 0x2f920d5c8f7144e) (w 0x974365817f05ea 0x17742f981b50a0a 0x1bcc20c85a914e2 0x27a441584a10356)) (q (w 0x1f8c40b881f0a7e 0x263c47b8493103a 0x101449786e715aa 0x114c22b80ab086a) (w 0xe0e1a989771302 0x139e1dd83b70795 0x15f42bf8bdd0801 0x177427e8ba50692)))) (q (q (q (w 0x181c30085a704e2 0x1cc318467b9052 0xf3c1e5878f0096 0x205c2be83e307fa) (w 0xf8c29140738fc6 0x6c3184a7789ba 0x2bde1e783cb0096 0x2ac57b807314ed)) (q (w 0x206c1a9845708a6 0x141436688170fc6 0x20ac2d485dd09fa 0x1bcc20c85870cf6) (w 0x2ac1c184e70356 0x1b9c2298457086a 0x25dc497898111ee 0xf0440b881f06a6))) (q (q (w 0x206c24980a71052 0x6d42dd891280e7 0x1d8c57c850d02fa 0x23dc33886cb0e6a) (w 0x2ce4278417d92ee 0x6ae28a834d0786 0x10cc21a834b08a6 0x158c40b881f02fa)) (q (w 0x1cf44bb89811042 0xa940bf438395aa 0xcc4199825505e6 0x8a411388151682) (w 0x16ee3f1881f0402 0x75c166858b0a59 0x205419882a5041e 0xb7c17f83071026)))))) (q (q (q (q (q (w 0x178c5a085a70c0a 0x160c27e85170bba 0x1a2438584a70b76 0x207c33886c70d96) (w 0x1e3c2b18493102e 0xd3427845bb8bd6 0x10d41a584530a2a 0x134c2dd8a778866)) (q (w 0x155441183830b0e 0x1afc41085eb0ab6 0x23dc4c0860d0c76 0x14fc56a873d12ee) (w 0x2cfc47e438387c6 0xd2428a8aa11756 0x115c05584188b77 0x14ac1e18b3988a6))) (q (q (w 0x62c2dd80931046 0xf8c29f8821104e 0x16a45dd8a708b77 0x1cd439386f10b76) (w 0x127433886cb0ff2 0xfac25b83831056 0x205c40f83e707ca 0x158c40d80a71052)) (q (w 0x25dc47b898100e6 0x27a21c1cad50e7a 0x5f41bb834b0842 0x17ac2b18817103e) (w 0x37c31745bb904e 0x130c39b852b073a 0xd340da84f10a1a 0x244c2ee85150046)))) (q (q (q (w 0x10e41a5845508a6 0x16ec2198343086a 0x158c24987e3102e 0x25dc47b89811042) (w 0x208c29f8ad50e7a 0x104457b43438aaa 0x1b1c1a7845308ae 0x1436253870b0e22)) (q (w 0xd0c2c384d314ee 0x20743f18817103e 0x1b9c4bb89811042 0x13040a585550bd6) (w 0x2be21a1c92f12ba 0x19cc278875f09fa 0x16ee26188210316 0x1c462088b87177d))) (q (q (w 0x16ec388813708a9 0x2bbc295834d0092 0xedc27383cd17b2 0x208c1a18341068a) (w 0x1f8c40b85eb0aaa 0x25dc47b89810ac6 0x14fc3738ad50e7a 0xd0e497895d0982)) (q (w 0x2ac20c8af70ded 0x14aa388c45308ae 0x2a2c2668823173e 0x1cf44bb88f7080a) (w 0xd34413881d15aa 0x24c28a88fc8ebf 0x208c1ce852a93d3 0x115406f863113d2))))) (q (q (q (q (w 0x1b34393818b0ebe 0xd341a783550d96 0x205c40f88270e22 0x25dc4c088210fc6) (w 0x24bc3738ad50e7a 0x286419a4a778a7e 0xa4c16f8327102a 0x29dc2d48a710be6)) (q (w 0xd0c41584a1093a 0x20a41c184c10286 0x1cc40d8493014e 0x24bc4ae8ad5131e) (w 0x14ac41143438a7e 0x2ce41a683c313d2 0x1fe439386f10316 0x205c40f83e70d96))) (q (q (w 0xe0e413853f1042 0x27a61f3834f0e21 0x177440a85ef0661 0x160427e82010452) (w 0xfac25b878f0afa 0x23dc30686bf07c6 0x23dc5de4a7792ee 0xe745954a8b92ee)) (q (w 0xf341c98bc11046 0x17b43af8455026e 0xd5453b84c11516 0x1c9c378818b1672) (w 0x1b343fc817d0e6a 0x124c40f86710d96 0x209c4ae88210ac6 0x260449786e713d2)))) (q (q (q (w 0x29de40b87e312ee 0x4dc2dd875f08a9 0x139c26083cd069a 0x12841df83bb076e) (w 0x2604410849314ee 0x2574373897711ee 0x1cd4545475f925e 0x4dc1e74a778ce2)) (q (w 0xf9c1a784c108ae 0x20ac25085a914ee 0x207c3af85870cf6 0x29c41483c1102e) (w 0x1cc2b1881b0926 0x1b9c4bb88f71302 0x1d7e1a1892f12ba 0xc3c27c81b71681))) (q (q (w 0xd3427e857f0622 0x20ac22985dd0c0e 0x127421a84390f8a 0x23dc1a1875f093e) (w 0x124c41489771302 0x1ce03988211036 0xd2c28b8bd711f9 0x79c13885c51682)) (q (w 0x155430386011326 0x4641d6848e84e3 0x1d7e37c8b388687 0x1bcc06a8377068d) (w 0x207c2298b39080a 0x352595c827102e 0x205259fc34b0842 0x1cd45de4aab9556))))))) (q (q (q (q (q (q (w 0x77c2f94b878ce2 0x95c0bf854d0ae2 0x1b2c39384c70b26 0x29c45d985dd0a12) (w 0x25dc47b87590b52 0x2a6431b8ad5131e 0x15b42f685dc8a9b 0x2cac1a688fc9767)) (q (w 0x207c293854d104e 0x25dc4c087e3102e 0x77c17c4bbb9042 0x17cc5bf832904ba) (w 0x72217cc5a914e2 0xe740eb817f129a 0xbe40c58af30a5a 0x2eec41185410ae2))) (q (q (w 0x24343f18817103e 0x18dc56a898f0e7a 0x13fc39388251532 0x1b1c36586830d5e) (w 0x2ecc27e850b0a12 0x207c25284a1093a 0x18dc4bb88f7102e 0x24bc4ae84c11532)) (q (w 0x20525bfc82507d2 0x15c4100832917fa 0x14345d9c3bf0653 0x207c149814b0f8a) (w 0x50c1f487e3102e 0x52c2864bbb9056 0x14363f18817103e 0x18142ac830f1681)))) (q (q (q (w 0x26b25dfc5a70e5a 0x6645df4bc5822e 0x1634141881109f2 0xf341a6813708aa) (w 0x128c1db84e70f8a 0x178c27e850d0926 0x18343518bbb1226 0x1b9c4bb88f71302)) (q (w 0x25742608a990c6e 0x2efe41583e9125e 0xd345bd838f09e1 0x2efc4138711099a) (w 0x25dc4c087e3102e 0x20941f4892f0dce 0x20a440d807316fe 0x162422a4b7b814e))) (q (q (w 0xedc1e6852b026e 0x2eec489850d077e 0x2b5439e89771302 0x130454c86370dce) (w 0x14361f4892f12ba 0x1c2e363870b094d 0xefc1db85bb0a55 0x205c40f814b0e16)) (q (w 0x2eee202859e8b77 0x27a4388834d0b75 0x20845bd88230a1a 0x23dc4c087e3102e) (w 0x1b9c56a873d12ee 0xfa4497895d0982 0x206c0398b7f104a 0x1c42286c0a71052))))) (q (q (q (q (w 0x242439784530b12 0x205c28684dd06a6 0x206c05388290fc6 0x25dc47b898107d2) (w 0x1cc412892f0dce 0x164426184f08a1b 0x2d3c48388148b77 0x2574286843508aa)) (q (w 0xfa44bb892f1302 0x1ce40d8073104a 0x164c2c880b10829 0x109c5dc80d48a1b) (w 0xdbc51784f896f7 0x12341d68117135a 0x26b25bfc9c70912 0x122424784290232))) (q (q (w 0x134c278836f177f 0xdec1e5839316fe 0x17741bb83e709fa 0x207c2c385a914ee) (w 0x1b9c4bb88f7102e 0x2dfe26e8563125e 0x2a0a5eec0eb08bd 0x2dfc413842716f6)) (q (w 0x1cc24988290782 0x127425080a7103a 0xcc25bdc4a50f8a 0x5fc17a85f303c6) (w 0x12dc3c78bf10546 0x1f8c40f83e307d6 0xf2c02583a496ff 0x137c2628be5879e)))) (q (q (q (w 0x1b743788b7f0a1a 0x141436386cb0ff2 0x16a42ee84fd0a0e 0x1afc40b881f14e2) (w 0x25dc47b87590c1a 0x24bc3738ad5131e 0x1ea25bfc49d0942 0x18c40688bed91fe)) (q (w 0x1b3409e813b00ee 0x205c40f83e7096e 0x5424e84a10fc6 0xd345ee87a897e3) (w 0x2fc426083cb029e 0x3fc02f8117135a 0x109c244848d0726 0x2f7625287c50926))) (q (q (w 0xfa453b8b7f1049 0x128440b881f07ce 0x208253bc5a9093a 0x113c4148b7b16fe) (w 0x1b9c4ae8bdd104e 0x1cc306892b125e 0x15c25bdc0a7103a 0x1b1c2a086af05f2)) (q (w 0x209448485090a9a 0x177453b84c116f6 0x12745ee88270b52 0x205c40f84a50942) (w 0x29c40e88290fc6 0x24ac4868073089e 0x263c4bb88f70c1a 0x24bc4ae86e715aa)))))) (q (q (q (q (q (w 0x4f217cca990c6e 0x3fc0a584c1078a 0xe4c1cb848f0e16 0x13142c8852b0b56) (w 0xd2c1bb8be31042 0x134c54184050836 0x19ec29f85551046 0x20a41e08817103e)) (q (w 0x183449580730926 0x1cf44bb88f70eb2 0x20ac497895d15aa 0x161c053881d05f2) (w 0x1f145d9870a8a9b 0x177414985090296 0x23dc40b881f1226 0x20ac54c863712ee))) (q (q (w 0x24bc4ae84c10286 0x13fc367835c8d5f 0xedc40a820502fe 0x52c3e2870b061a) (w 0x15b42b8850b0a12 0x16b439686050a7e 0x205c40f86af0b4e 0x18dc37384930fc6)) (q (w 0xfa4260882b1532 0xca21aec92f12ba 0x2e943e282930a7e 0xd74219849f13ae) (w 0x20941f484c10286 0x124c41485870a9a 0x25dc47b8073089e 0x2a6431b892f12ba)))) (q (q (q (w 0xca605382f91056 0xd7627e89551505 0x207c365876315f2 0x20ac40e8493102e) (w 0x10e41ae85dc8a13 0xfa41f288250a12 0x20a41e083e307ce 0x209c213882b0926)) (q (w 0x3ac567435d903a 0xd3422f85098fca 0x17c1ae84c10796 0x109c244848d0726) (w 0x257417c8329104e 0x25dc49788f70dce 0x29c40e80730926 0xefc1db852a80e7))) (q (q (w 0x2054114833485f3 0x2a94149832985be 0xd7653885a90bea 0x18140e383031025) (w 0x2e1c36685a70c62 0xc0e3f18817103e 0x16ac1a585150b75 0x14bc06f83030866)) (q (w 0xd4c1aa83c31042 0x10142298455069a 0x208c0a58a830f8a 0x20ac33d853f0aaa) (w 0xf941f5878f06ba 0x25740a184b907ce 0x1d6447b873d131e 0x2b544978a731302))))) (q (q (q (q (w 0x207441483c112ee 0x2c2c412881b014e 0x2b32181c58700e6 0xd74415850b895a) (w 0x50c25c83eb0f1e 0x29cc47b898f12ba 0xc0c4bb8ad5125e 0x2094053881d1052)) (q (w 0x1ce2181c0731616 0xddc5c5435d8c66 0x1e040f2825d036a 0x17c42fa85dd0bc2) (w 0x208441487e3103e 0x23f428a8b3e8a9b 0xd342d98b2a8cf7 0x20a4266867b0a9a))) (q (q (w 0x2084413881b103a 0x974319454d904a 0x17740da87390a92 0x244c54585f10bea) (w 0x2b544c7897711ee 0x178c15288148cf7 0x15f42c084fd0452 0xf0c295854902fe)) (q (w 0x1c9c378818b1672 0x16cc1c186cb0ff2 0x1534411867b0b6a 0xf043f18817103e) (w 0x209440d80a71052 0x23dc4c083031616 0x2b544c7873d12ee 0x1e3c1f283e707c6)))) (q (q (q (w 0x24bc4ae84b907d6 0xc9c194454d80e6 0x263c48985f50526 0x1d7a194c14315aa) (w 0x15341a983290b66 0x29c4148817103e 0xc0c58588251036 0xf9c4bb898114e6)) (q (w 0x12e41f5878f07ca 0xca6039892f12ba 0x13f42a6ca190b05 0x19ee4bb88f70bba) (w 0x114c1a5853f0355 0x19ec2d384370c02 0x5f413884331046 0x209c40b881f1042))) (q (q (w 0x1cf44bb898114e6 0xf941f383e315aa 0x20ac497895d0972 0xf420becb0b104a) (w 0x115c2028137173e 0x29cc0be835308a6 0x24bc37389771302 0x29cc194882b0a16)) (q (w 0x2074414881b0606 0x2fb2053c073014e 0x46425a417d829e 0x5f453941ab944a) (w 0x1ce053807304e3 0x29e2fa895b0979 0x352181c95f0979 0x13e2194cbab0692)))))))) (q (q (q (q (q (q (q (w 0xd9428a8a5f051e 0xeb41a481aa8a17 0x2f6a0d5c42701aa 0x464512467b8b52) (w 0x1b3e0ac87c48d5f 0x1e062668b771781 0x1f9627d838909e5 0x138a4adcb090979)) (q (w 0xb9433a4a779752 0x1f142528b268ceb 0x1dc4e94a8b8236 0x15441a28af8954b) (w 0x97c31987470eca 0x24242f181e3035e 0x1c6431b88f70ae6 0x13fc25c867f0e36))) (q (q (w 0x2b3e34e813a8aa3 0x2c261c5838f12a9 0x10c2593c3151029 0xcc25bbc48f017a) (w 0x2dee18b88150292 0x12342d180ff12fd 0x2e7e17389a896ff 0x2aaa5d4c38711f9)) (q (w 0x2aae3d482a1054e 0x114a5d5c35308a5 0x152c2b64bb3880a 0x2f0628a8aa08a97) (w 0x2f6e4c788f717d1 0x123a5eec393091d 0x10c400680bd0762 0x169c4894be99506)))) (q (q (q (w 0x244c4fb832e97db 0x2fc6235834a93ef 0x245a5fac95d0981 0x11b45f84bfd87d2) (w 0x53c5ffc7a917e3 0x300e255834a9803 0x17a2602c4650695 0xcbc2fa82930b4e)) (q (w 0x1c8438b86bf131e 0x1ade35b83e3097e 0x1a0e33686830395 0x12fa35bc5130d6d) (w 0x14744aa4c07922a 0x30261f183e9104a 0x14aa5c2cb850a1d 0xd40d04c0b8bda))) (q (q (w 0x10141c989f4981b 0x13c24fac48d091e 0x2092606c4f3181a 0x303e1f183e9169a) (w 0x294a608c49314e5 0x13cc01a89ad0852 0x255c2be4c1389e2 0x123c1d68c130a66)) (q (w 0xd2a4abc513091a 0x294c1c38c1388c2 0x305627884f3006a 0x111c19982930bd1) (w 0x80411488e5102a 0x257c299857f0afa 0x14cc2bf8a190982 0x10fc6028430982f))))) (q (q (q (q (w 0x305a602c489017a 0x1e3c6028533175a 0x255c60a80ff0dde 0x255e03983c10a26) (w 0xfa45d6cc010981 0x25740398957104a 0x37c22c4957925e 0x14741a54c058822)) (q (w 0xf9c1f28aa4982f 0x114c1e583d10812 0x2a961a98bd9180a 0x114a609c4651825) (w 0x206c1a98aa51742 0x1f8c40b881f1826 0x25844ab8821104e 0x1cc4bb8a991302))) (q (q (w 0x1740e84957903a 0x306628c84f09743 0x12e255ec5191579 0xe1c5874c1b893a) (w 0xb745d04b0f89e2 0xd2c50c89b685bb 0x24bc4ae8445097a 0x255c2498bd30926)) (q (w 0x2dde5bb848892af 0x26ee2ac89bb0c0d 0xfa4497895d1759 0x1df440a4ba180e6) (w 0x2d042608a8d0e42 0xb7c10081eb07c6 0x15fc2be85cd1796 0x27e42898b090c0e)))) (q (q (q (w 0xb7429e477d8aaa 0xcba16ec48f1376 0x6cc5c249bb85ce 0x2eb608b848c970b) (w 0x30525e9c2e70661 0x1cc1e08c158a26 0x13f45874c1d89a6 0x11a4486874b0ada)) (q (w 0x1cc1e0814f0f52 0x15045fe8c1f87d2 0x208c2698c1d104a 0x8cc2c94c1d9056) (w 0x1a1c31981c90b62 0x17c22d8c7e3103e 0x16c4366849d0b5e 0x15b42b881d70a06))) (q (q (w 0xe741cb8ab70a5a 0x209457983e90a82 0x1d2c2628817103e 0x25dc3ac890d0ef2) (w 0xe5e4118ad50e7a 0xd4c1e18c0b0a19 0x1fe439b86f11652 0xf9c1f2849d0d96)) (q (w 0x1c5426284c114e6 0x25dc3ac8a27121a 0x115a2d7cad50e7a 0x11a440d8353169e) (w 0x53c0aa87a9102a 0x1c041cb85630b5e 0x20ac60e8821125e 0x1cc2ec8817103e)))))) (q (q (q (q (q (w 0xe5e4ab8823104e 0x16be38086e71549 0x1f1429f830d0c0d 0x241c0a58c1f102a) (w 0x2df22d8c3e90982 0x17a2552c4fd0bca 0x16c25bec5cd0556 0xf0460a8825122a)) (q (w 0x18bc33e45b180e6 0xe740d680210326 0x13a46028ac908ae 0x207c1a985af09c6) (w 0x1c0426287e3102e 0x16be21a86cc835b 0x6b4602cc131035 0x20844978977144e))) (q (q (w 0x209c03983970b62 0xe5e4ab882309a6 0x124c0398c0f1605 0x1ea4234881a8b63) (w 0x29cc513814f035a 0x16c4410892f12ee 0x124c411882700e6 0x1f140a58c10835b)) (q (w 0x255c1cb81ad095a 0xbfc30241ad903a 0x2a6c40842ff8b9a 0xaf415688150f52) (w 0x7221cbcb4116ca 0x1d642c841c98d02 0x13f427845b192ee 0xc4430346818ada)))) (q (q (q (w 0x2d0254dc55912af 0x36c4084c0b8b9a 0x303e15682bd0f52 0x304618783111681) (w 0x1b840e384130c61 0x12545db86cd1026 0x1f8c40b881f092e 0x104e295853f0a62)) (q (w 0x3012205c40b16bd 0x126441380731786 0x33c09d46e1835a 0x1f14608860496bf) (w 0x1f125e1c4930936 0x2a6e249849b1536 0x1f14602cc110c15 0x15b4249849b0a7e))) (q (q (w 0x20943a583e91616 0x1794289851b121a 0x1b8441581ad09fa 0x28cc3be4c1580e6) (w 0x1cc5d0882512aa 0x1b86370882b182a 0x2c3a3becc1300e5 0x1b842698c150782)) (q (w 0x2e861f185828dc3 0x2eaa370c77d0dc1 0x1df440d4c15881a 0x20844978701182a) (w 0x6b641381ad0dc2 0x352370c7891829 0x13341c38b0f08b6 0xf8c2c04c1d91fa))))) (q (q (q (q (w 0x12f425c8a19183f 0x308e21685a49843 0x146628c809317f1 0x24c5fcc9fd1635) (w 0x309e1108584984b 0x2f0235bc2e70d6d 0xb6c1264c298716 0x168c13380bb0512)) (q (w 0x35c09d4c2b8bd2 0x1d4c0a58bf4985b 0x30441f48aa50f8a 0x1d4e289851b104a) (w 0x11a43d4814f0de9 0xf944a54aa580e6 0x2f6455983d107ce 0x14ec1a983990972))) (q (q (w 0x208c38a86e70e02 0x354486892f1042 0x1f8c40f838f0a26 0x2c2c41281ad00e6) (w 0x2a9440d8b81080a 0xddc5da494b8932 0x207c29380d5183a 0x161c1e087e3102e)) (q (w 0x2ed65c08405035a 0x134023872717ed 0xf9c1f28a550d96 0x1cf425c8bd91566) (w 0x1c5437387010a76 0xe64486892f15aa 0x101c4a58bb51046 0x1264552881b1702)))) (q (q (q (w 0x161c3f18817103e 0x2cfc40e494b835a 0x2e061f48b96954b 0x133c1a98bb30b3d) (w 0x2e0441285131042 0x2434497874b0e02 0xe3c2f28aa51046 0x6b44a5807309fa)) (q (w 0x1c42552c77d1036 0x2c2c3738701093a 0x2e5e1f48353125e 0x35423680d90f51) (w 0x1e242298457080a 0xf0460e882106a6 0x1df440d81ad00e6 0x27a45c24789954a))) (q (q (w 0x2c2c60d85710942 0xfa42a08b81172e 0x1b9c486874b0e2a 0x1dfa4f4c92f0e02) (w 0x1ea422a85e9055e 0x2a0c0a784050b32 0xf0425c84c10926 0x2fcc1c142af903a)) (q (w 0xabc1f183e50afa 0xf044108c29161e 0x1c42157c81b0b0e 0x284c2f843839836) (w 0x1dfe1f1890d0ef2 0xf943bf849d0ebd 0x167c2d3838307ce 0xd4c2678453080a))))))) (q (q (q (w 0x27a441282af09ba 0x1c5437387010e7a 0x208c486892f15aa 0x1df440d8aa50f12) (w 0x205c40f882b1296 0x6b42c385d90fc6 0x247427142af80e6 0x114c2d086ff0986)) (q (w 0x10fc2178353017e 0x146406a8821080a 0x16fc1e084fd071e 0x1c0452343839036) (w 0xd4c4978bb50dce 0x11d41c18c1d1042 0xf040d68073055e 0x209228cc77d1036))) (q (q (w 0x2ed428c849313f2 0xabc03985bf0706 0x11d43be881b035a 0x1b7c1a28be48707) (w 0x26544c38af70e22 0x12e44c6871501a6 0x1564137839681a7 0x34c2498b1b0c0a)) (q (w 0x17a460e882106a6 0x11b41c78c090f52 0x206c1c1881d184a 0x1f8c40b85270efa) (w 0x1cc2df85870782 0x69c1ad055e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1116972981198831736),(31,92368641532038),(57,136351119835215),(73,1094505017351143598),(83,4722929496600915443744),(105,129204294254671),(106,1094503916161794222),(122,3022976),(136,1044962121573015718),(143,986403780672577675),(173,193521629995025),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(190,14429831201),(191,14905419600110310195234),(192,95117554827398),(193,99515601338502),(197,194621209362531),(201,1324087979945549830),(202,1324114368224616454),(205,68311392898444387619962934),(208,819750800968704134),(209,1035927981128999046),(213,623995230714338377843613221003),(214,133052584951887),(228,1751932143837470730),(229,1342130966025822218),(232,837765199746654346),(233,1053944579064430763),(234,1053944578930204810),(286,11289668611578937106450),(287,11289920813158069854226),(288,11289920815357093109778),(294,837769598330101906),(295,1089973376620331187),(296,1089973376486105234),(297,1089973376620322962),(306,126034796609696959604080660),(312,118209177976924),(343,138550143090767),(366,76473229078274415552708782),(380,1630361895557636173),(383,1139547609687875765),(385,176480206946336),(404,76171477315286115515252910),(406,11806479192865622130736),(417,1058466873409249419),(419,14794739153262386675778),(428,12027664488512367419398),(429,12027736546106405347334),(430,13318999609771288756258),(441,1396163716999209010),(464,12175256455500821782538),(465,12175328513094859710474),(466,12175328519691929477130),(471,1062978719844090062),(517,2332724719933924086383570313297926),(521,33801262269150900209618390706170380411448702074886),(522,12470404365078758055954),(523,12470512451469814947858),(524,12470512453668838203410),(550,1139544311555596466),(579,66196474086762586370695314),(596,1139544861982810325),(611,194620672491619),(612,194621209395299),(613,136355079839911),(615,15705358563),(616,16242229475),(617,16242262243),(627,1504253408134668358),(644,968369587530842145),(645,8892371093253520957623),(646,916177787583101432530488442964),(647,13282196222757367775272),(648,13282196226605859799080),(657,9150670557827942711496),(658,9150666051479267770566),(669,3514715),(677,111225898334040836526440525),(678,1085495067505180705),(679,13429734148749316948012),(680,174245177351909006016152573797438061150242),(681,13429788193594314162220),(727,123314123368387317909225538),(728,576524531696156754),(732,13724918087124272185396),(733,111834198644043773251575890),(734,13724936103172250435636),(766,136355885326525),(774,3539072),(785,14351864145614343323654),(786,8486466158039661658246),(787,14499438098204019736582),(788,14647012050793696149510),(789,14315123789751604543522),(790,2312442300355490579888528234397714),(791,14942159955973048975366),(792,15089733908562725388294),(793,15089887040847405711394),(794,3449143),(795,3481969),(796,3514655),(797,3547451),(798,1860050425496748114),(799,3350793),(803,3481873),(804,3547409),(809,3449113),(810,3514649),(811,3547417),(813,3514653),(814,3547421),(815,3383583),(819,963869287847886934),(820,2351232),(821,14499591230488700059682),(822,14647165183078376472610),(823,14794739135668052885538),(824,14499591248083033849922),(825,3187043),(826,414366903805804573),(827,3186983),(829,940873120095347694268727517276),(831,508966138500841552),(832,911193692718942731579859763280),(833,262473513392650549699564290058),(835,3350827),(838,3350833),(839,3186995),(842,3350835),(843,3187015),(844,2892087),(846,1292603467974180896),(847,576511335945879578),(849,3547447),(851,3383611),(852,3416379),(854,576493741612089370),(855,8966104026352293486731),(857,1089951383434608754),(859,5050916748228390501083606751338528),(863,3547457),(864,3219787),(865,13097638698481107927106),(866,3252579),(867,14647165200672710262850),(868,3285329),(869,14942313105852063088706),(870,15052993570294320398402),(871,95667981131809),(873,3318099),(875,3318109),(876,3187019),(877,1080944184179867760),(880,4722884453457749270607),(881,2810191),(882,38689020698826112739049498),(883,3514703),(887,70374045990929),(888,3187027),(890,8389353504),(892,12507342888122402275394),(894,8855473078960982532212),(896,3514711),(898,3383643),(899,38689020838441000393728050),(900,38690238328053464582848541),(901,2515266406971510306941989988876316),(903,133606434996398),(905,116007067377734),(910,108207716328588271648784454),(911,9150666050926021705844),(913,114363102478407),(914,1292566082363998234),(917,1121528814205984976),(918,8707854090374562619507),(919,72544035462848368903733318),(920,11677417526),(925,16980476104),(926,3416427),(927,3481963),(932,1099011915446534354),(934,1099008063128182875),(935,576522881959002192),(936,810746350761476242),(937,5132066194291889115845591127031887),(938,8634112159971199967296),(939,3416435),(940,3449203),(947,96718788228419618752167965),(950,3088737),(951,73753441132045579415355603),(954,20106703344301110340738612848971055138),(955,2629760),(957,576529479028670524),(960,9298253519816232853706),(961,1288072926284955665),(962,76473450488742895968469198),(963,837771247731761298),(965,576522881958805552),(1010,127008761258150),(1012,819735405792378934),(1014,837749804301860922),(1016,864771402066083904),(1020,14315123807345938333762),(1022,981864992377716826),(1026,11326598117525976858630),(1028,1414163272303001629),(1030,1414166021082071069),(1135,864786793550454801),(1136,1504264403250921542),(1137,196819561537571),(1138,1736913),(1139,113813011112078),(1140,3383655),(1141,2629919),(1142,176473763954710),(1143,7084382987553988771984),(1144,1288079525166710806),(1145,86447346669393527330840598),(1146,38688024556625685391785998),(1147,3449209),(1148,3088705),(1149,136353670635672),(1150,1094503917638443206),(1151,1761433),(1152,3088671),(1153,207266532425760),(1154,4722911482201600622624),(1155,23622975553),(1156,1693419988130340967),(1157,2892063),(1158,3383424),(1159,3088695),(1160,96721149902591346377883680),(1161,70376865300536),(1162,2891904),(1163,8590589984),(1164,8486466158589753508040),(1165,1693419988129865753),(1166,3481959),(1167,1914086473058533414),(1168,70376865202232),(1169,1058466873409683663),(1170,116562125701262),(1171,157233853964302),(1172,116562259992721),(1173,3547423),(1174,1080983767806247005),(1175,3506304),(1176,113813010628679),(1177,10551947485560669921312),(1178,10551947485561072607287),(1179,8855139778499468304443),(1180,12618509808945118494735),(1181,846825949127493826192576536658),(1182,932355637073027214),(1183,1288079525166710798),(1184,1288079525569585166),(1185,1855549572299366432),(1186,576493191252230170),(1187,282280554095039643588122443794),(1188,11437526296992653131814),(1190,14020088512500382261301),(1191,193521630052369),(1192,2629947),(1193,4611978784842518511658),(1194,1139543212648366288),(1195,1139540462862180509),(1196,1139547611231568050),(1197,4722780861869622296598),(1198,3514721),(1199,2892097),(1200,3481935),(1201,105563317870616),(1202,105563586306076),(1203,576527280542457959),(1204,4722780864068645552154),(1205,2842939),(1206,2580767),(1207,105565599572026),(1208,119859653386330),(1209,2028448957264014187371642338213922),(1210,1040449725382910154),(1211,3440768),(1212,3383607),(1213,4464634519132641361952),(1214,2629943),(1215,1414228693312036890),(1216,3449175),(1217,2810143),(1218,391851652635901974),(1219,3383639),(1220,1292563883072307222),(1221,9150548936445525671993),(1223,3416445),(1224,1139547611231699122),(1225,1094504467595583658),(1226,3383631),(1227,2892111),(1228,3416411),(1229,968388282987126926),(1230,184170345349134),(1231,16644571265),(1232,1085494517078237350),(1233,1085494517078286505),(1234,990912328639307915),(1235,1134992872366907451),(1236,576496490458251296),(1237,13208413754460270542886),(1238,95667310641286),(1239,132505111175335),(1240,9150670557827942449320),(1241,1035930179346415643),(1242,70370891841550),(1243,16174882992),(1244,1080977723311128718),(1245,96718788498638895130804256),(1246,131955691233424),(1247,3383659),(1248,1040445877024571527),(1249,3383667),(1250,968388282986643591),(1251,120410953375944),(1252,3039543),(1253,968387732895285383),(1254,15200693644017011580984),(1255,113812742193233),(1256,1445688469694595098),(1257,2028448957264014187361744988487686),(1258,2028404384168011861222355525255174),(1259,13872528070710057934904),(1260,9150639008432972570679),(1261,936862532081139847),(1262,13651153631026661179442),(1263,1116976274834137143),(1264,1445688469694529562),(1265,864791195691196473),(1266,132505379938511),(1267,262466865186225991416331452422),(1269,1058466322848465038),(1270,1085497266394235024),(1271,129207784038539),(1272,13872528070709923864632),(1273,1139543212648317098),(1274,7505387898412236316570225952514146),(1275,792358097817877920940061818912),(1276,1139544862318485724),(1277,13651108582383788974135),(1278,139103053766856),(1279,1139531116342493384),(1280,136355885498548),(1281,1445686270402904086),(1282,139102986403957),(1283,139104060407989),(1284,11585073225236054728730),(1285,1067481768574460076),(1286,1950091627960090666),(1287,1085497268072218825),(1288,1630433364417462346),(1290,132506722107441),(1291,1139545411738575036),(1292,132503030841377),(1293,2028463814962558657141726528421898),(1294,1058466323049865370),(1295,114852675792884724251983932),(1296,9150449786876590481433),(1297,1728712),(1298,1094495120404332698),(1299,3449191),(1300,1040449725315760270),(1301,114363102093451),(1302,7084252354570109820987),(1303,118211594215559),(1304,1810632),(1305,1810641),(1306,968388282987135177),(1307,126457663250566),(1308,2007240),(1309,2007177),(1310,968389382498336903),(1311,120410819149978),(1312,120410617741466),(1313,1914089222441615402),(1314,16616688732438838669006218255830958086),(1316,139104060407869),(1317,16980476117),(1318,12282347584),(1319,819750799894126649),(1320,16913006721),(1321,117661570228358),(1322,2028466291749516060052333485178886),(1323,3023201),(1324,133605831188693),(1325,1094498968963555482),(1326,1058466322915647686),(1327,118211594494102),(1328,1098981125093302363),(1329,76473561196239931173388491),(1330,157788509274144),(1331,576511331985997846),(1332,73450324183877986296266774),(1333,1288077324331466777),(1334,2842911),(1335,37781330205426611501801486),(1336,576529479901274168),(1337,8590688288),(1338,10551947485560401297437),(1339,108207753249116707321823302),(1340,68725584314442),(1341,133605831123122),(1342,1099011915513651410),(1343,1292566082363932698),(1344,1139544860908822701),(1345,1053963273782313166),(1346,2066283061724913516558),(1347,6490913343499733752652221431349280),(1348,7505387856700126030729720984199195),(1349,106393552642260450390573181),(1350,1085497268139204777),(1351,13356005721448725102666),(1352,1121528813870252208),(1353,4722758340022389440534),(1354,3394610777814538125334),(1355,2914918868503589240846),(1356,3473536),(1357,9335110942878587396187),(1358,7626978365443625776623449991807001),(1359,12765628834750780792861),(1360,1135039612953886928),(1361,11678122017),(1363,157788509175840),(1364,576504734916231182),(1365,95667713155129),(1366,1288061931168702486),(1367,7933050324479804768394),(1368,1040449725517127830),(1369,1558314196654440474),(1370,128657491845263),(1371,13577380161132188983369),(1372,4722726814275510779936),(1373,2066283061724913549334),(1374,1121523315976626377),(1375,576504734916231190),(1376,13577380161132188991567),(1377,70374851346461),(1378,391851654179455002),(1379,1585337442880790560),(1380,70374583222327),(1381,819750798283694150),(1382,11678220321),(1383,4722780858017976107030),(1384,70374583222294),(1385,576510784042172438),(1386,3408000),(1387,70377133047837),(1388,1288077325875019802),(1389,1139514621251248155),(1390,851283145587925083),(1391,1053962173532463302),(1392,3121280),(1393,576529479565672540),(1394,133605361344712),(1395,15200693646216236204092),(1396,70374583320646),(1397,2515308503280075497729613917339700),(1398,70370891874326),(1399,109417121813123051345756202),(1400,100616991907901),(1401,72544183036800958848581706),(1402,576491542320398358),(1404,931043344366755122988932989012),(1405,968389382498762887),(1406,113813011087441),(1407,113813010128967),(1408,114363102478471),(1409,8590688336),(1410,14026801244),(1411,13208413754460270772294),(1412,139104396075209),(1413,70376328233039),(1414,70126220951341723301773511),(1415,1044962122311319758),(1416,11806492703664571351065),(1417,1040455772629418119),(1418,1139544311555875029),(1419,936862535235461255),(1420,1139544862251368668),(1421,1139547611231781084),(1422,1558296054712582203),(1423,1139547061408858332),(1424,133604756594787),(1425,9298276039463033012434),(1426,1589841045327085672),(1427,12550783040),(1428,7302553858654636807934968194465862),(1429,6937165968859814829976138262609990),(1430,15089828501748160061450),(1431,1012721393541574235948188811274),(1432,1012672734756945604285477224482),(1433,16617114724944771795730637837180223498),(1434,8523328116589763641482),(1435,134156726853715),(1436,103375628089504463476916294),(1437,576496490189815840),(1438,123616539322239865447612450),(1439,1094503916765773998),(1440,98967724851368),(1441,134156727500883),(1442,134156726722611),(1443,145657470096019569166547312004427082432546),(1444,10551947485558857768985),(1445,72544183036800958848532540),(1446,9298280541963685781712),(1447,106114549735447),(1448,4722929494952654798896),(1449,968374536876777610),(1450,1062977069368328304),(1451,12175256455500821782571),(1452,7343049349592778218679346689310795),(1453,120960977158227),(1454,12282347578),(1455,157240296472602),(1456,576529479565541436),(1457,15975456864322930016288),(1458,1121502422503899308),(1459,576496490458316832),(1460,69521130771167260804972683),(1461,579425459663930110651060019400),(1462,70730646931632093585334472),(1463,940873120095320660024565923891),(1464,5030631862747316604569720254554194),(1465,34758794281953104350101526),(1466,1139544860908806301),(1467,8929215044004330766538),(1468,9298240006267967594703),(1469,96720817861198019605954589),(1470,1139547610493149365),(1471,777500098112323837167787278395),(1473,2028466291749552967052931537059858),(1475,511805949951482805687534735418538844553282),(1476,9335137998015014060238),(1477,2271889873848535090615370251567138),(1478,34760602292582301121044559),(1479,2765621837830279283924554691233577315851042941),(1480,95663350562839),(1481,76472675527300427052957844),(1482,20771479616325677961960456857401491490),(1484,9335174029561348980949),(1485,120960977616923),(1486,1139547610761887957),(1487,4722929468561154244640),(1488,132506721845329),(1489,1139545411738632373),(1490,9335169527061367455956),(1491,968389378673074311),(1492,1094503917638443209),(1493,1540287703248683087),(1494,990912328638898323),(1495,1630433372470599754),(1496,7383693401798483610300883088785451),(1497,188030649032774),(1499,9335115453625107456091),(1500,8966203116541158547657),(1501,134156727894099),(1502,931039717589282765553613455432),(1503,66499000721093871629738118),(1504,9298244509318174605513),(1505,9335151475274898186331),(1506,8080457616942011859078),(1507,139103053611165),(1508,1139540461520126109),(1509,1139540461520011297),(1510,1558357077675171922),(1511,7018315433057865028918591479316571),(1512,118210788769875),(1513,96718788498638895130738720),(1514,13466573562360965169186),(1515,132506990485703),(1517,8539926957975572309476609511817308),(1518,120960977158219),(1519,14610325769466728251436),(1520,1085494518957547718),(1521,1085494518957662409),(1523,132505110683753),(1524,73148646153823890047664334),(1525,132506990485680),(1526,134698765328440),(1527,1085495067505336465),(1528,2039961),(1532,9335174031210750632136),(1533,1044962120432017577),(1534,70376328126496),(1535,16711532568),(1536,16711532577),(1537,121510733349021),(1538,76473561164703735578165405),(1539,70374918848544),(1541,9335174032306101125288),(1542,8560329705972183711912),(1543,9187311810307273973783),(1544,1139514621251879069),(1545,2040023),(1546,12618090917005437362255),(1547,136905372803284),(1548,1121523315976511686),(1551,132506990280785),(1552,12987593325155770695772),(1553,1094498968963268755),(1555,8892393620597372199057),(1556,1135039612953878729),(1557,9187577560622668857499),(1558,1288059732145422361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc1a2cc0114e5 0xa0c5a284548707 0xcbc35a8979130e 0xab43d4881102ba) (w 0x2d0440a82bd181e 0x17a4149826f16ca 0x181416f81f30ea6 0x16fc1c184931636)) (q (w 0x6b41578c131036 0x1c4c2cf42bd80e6 0xaf441084cf06a6 0x16fc0698c131036) (w 0x1ce03981ad055e 0x167a069c55b0c05 0x133455e41ad8ede 0xaf61c98722855f))) (q (q (w 0x12441c1c0ff0279 0x261c1cbc453080a 0x12f439087151256 0xda4278451980da) (w 0x1c460278a1a8ab3 0x1c4e1ec83871231 0x1802391c43f1245 0xf8c15e47539466)) (q (w 0x14ec25c845308fa 0x243449787150e02 0x103415ec0731032 0x1dbe036813c8ebf) (w 0xf741a6806d072d 0x7a40e8439787b2 0x83c33586888efb 0x20c03f89ac841f)))) (q (q (q (w 0x165c12d85bc8d13 0x1c9c263877f8b22 0x1e261a386cb0ec2 0x252e22584431245) (w 0x1a22145c28b0341 0xf745bb84890846 0x27a65cc834a931b 0x284e4fe8b9d0695)) (q (w 0x123a50dc0ff0edd 0x8c1ad4a479806 0x4fa552c45508a6 0x2bde0368abd819e) (w 0x1d7c539817d1035 0x1c625a2c81d104e 0x148a5c0c71717b6 0xf725c2c5551612))) (q (q (w 0xeac29e805980b2 0x2c24525846e972f 0x130c31e4b998aaa 0x12e429284050e2a) (w 0xf8c1c58a33171e 0x206437e836912ea 0x20a441385a900e6 0x18f60398819074e)) (q (w 0xe2c5198a231245 0xd7c4fe82dc971f 0xe9c4ba83d909a2 0x206431e882b171e) (w 0x1114391463d80e6 0x26346018acc8e47 0xd8428c81530f1e 0x20641ec83dd069a))))) (q (q (q (q (w 0x2c14566c81b00e6 0x209c2d486fd171f 0x114c3448930973b 0xd2c20280bd137a) (w 0xe9c4fe8923091e 0x1b4228813e976b 0xa9c152803697b3 0x1b54199808f0c7e)) (q (w 0x2d3c1ad881511be 0x14645ec84550046 0xf843c7806d02a6 0x2ed41bb836107f2) (w 0x1afc4958649130e 0xf8c25c87210e2a 0x206c41284dd159a 0x20641d38b9d1056))) (q (q (w 0xde1a2882900e6 0xf741a6814b0a31 0x19fc3e283e307b2 0x14dc16e853f095a) (w 0xdc41084d109fe 0x18f440d8b9d1056 0xe9c1a28829104a 0xde0398819168a)) (q (w 0x25d439188ff11f5 0x23e0398819074e 0x20ac28cc5a915c5 0x134429b853f0aaa) (w 0xd14414808f0c7b 0x20645a283a7104e 0x27e2047c03700e6 0xe9c5c7463f93fa)))) (q (q (q (w 0x23c31e80731032 0x20a45a283a7006e 0x1cc40c8827068a 0x107c55e8ab0806f) (w 0x23e03686890696 0x107e1d38a1b091d 0x123c243c0bd090d 0x24c231ec3a71246)) (q (w 0x101407f84530ede 0x19261d38923091e 0xda44ba8ab507bd 0x1cc40c80370dab) (w 0x16a4525882a91bf 0x156427e88fb8bba 0x1c6447b80731032 0xf8c41388290972))) (q (q (w 0xda4292834b0aea 0x156446f838d068a 0x1cc40c803709a6 0x106c0778ab091bf) (w 0xb41a589ad0342 0x25d41ef838f0752 0xd2a498c1bb06d2 0x1c642ba88f711f6)) (q (w 0xf8c1c684b90a4a 0x13ec27e88df1262 0xd1441483690ab2 0x206401b84d3104e) (w 0x1d7c40e48df80e6 0x209c40d8acd0ebf 0x55452681a091f7 0x13c41ef81bb005a)))))) (q (q (q (q (q (w 0x45c3674a4d89f6 0x10145a7848d102a 0x114c22b89ad13fa 0x29341a6836d06c2) (w 0x1de4380867b1056 0x2094539890d125e 0x1d7c03988191046 0x3fc06480c08cf7)) (q (w 0x205454e813d0f52 0xc5c35f892b11ee 0x1c64211828f051a 0xd2c4d681a10e42) (w 0x1454036802d097a 0x13c41ef8a4d0376 0x326039881909f6 0x17c4146c53f1841))) (q (q (w 0x2e042ee876b131e 0x20ac55085a909fa 0x78402289d4851f 0x49c19781af0466) (w 0x20541728675059e 0x4ec09e8b4f01c6 0x1afc495865d0c76 0x204c0a584bd0e42)) (q (w 0x3fc08b811d0f8a 0x108c14789fd091a 0xd844d6834b0142 0xea433d80c906da) (w 0x1f8c40b881f11f6 0x206c3af80731032 0x20aa064c82709a6 0x17742d4872d13fa)))) (q (q (q (w 0x17d2147c4fd0aea 0x2c14064465d8b52 0xdc1a2882911be 0x19d63b684bc8193) (w 0x19c401286d106b1 0xfbc1f685ab09ca 0x209439786fd09fe 0x20840398817103e)) (q (w 0x2f4233dc977144e 0xe4c02d847d0a12 0x14b2284c3d907be 0x5fc2a2856f03ae) (w 0x178c27286cb0352 0xfbc1f685ab0b5a 0x207c41286fd09fe 0x1d2c26287e3102e))) (q (q (w 0x25dc513890d0ed2 0x15164108ad50e7a 0xf641c9828d0a55 0xa3625c83e31046) (w 0x14b41da804f13a5 0x14142be853f0a56 0x1024208802109fa 0x13a4229845709c6)) (q (w 0xf8c2a2828d069a 0x207c138881b0972 0x1cc40c87e3102e 0x1c044868715098a) (w 0x1cf44bb8a27125e 0x208c414882115aa 0x19c4368428d904e 0xdc064828c8d9f))))) (q (q (q (q (w 0xc1c5a04037868a 0xd2425940c98616 0x8141048632851b 0x141c0c784e48ebf) (w 0x1db6072813e8ed7 0x1f14256830d0c09 0x114c1a685ba91bf 0x23ee06486048b77)) (q (w 0x2c9a54ec093179d 0xe4c1ee4ab582aa 0x10ac53c8689157b 0x14241af80d5080a) (w 0x2b361b080d494f3 0x26b406a84250695 0x2052571c36d06c2 0x2c9e18b8b0582aa))) (q (q (w 0x6825a2c3631359 0x2cdc23e4b81805a 0x1d8c2dc447d951e 0x2c541a54b378d96) (w 0xabe26682af171f 0xd6a57bcaf71249 0x237c1904b9d803e 0xd3457448df8296)) (q (w 0xd161a2882895d3 0x1ea41d4814f14d1 0x1cc40c80ed16a6 0x101415e40ed819e) (w 0x115a534c81b0652 0x18c45a9c34d01c6 0x11f41c9839f07b2 0xfb41f785a70d9a)))) (q (q (q (w 0x1cf425c85f107c6 0x1c543bc87010a76 0x24bc56a8407081e 0x208c2a082bd121a) (w 0x1f8c40b881f14d2 0x1cc40c882b104a 0xe9c3c0447d9036 0x62c5ac8af28f03)) (q (w 0x16cc3fc86730db2 0x12e42f883ed07de 0x2b5438a87790e7a 0x1e044118541121a) (w 0x1374138847d103a 0x1cc40c8817103e 0x20ac2ec88250b0e 0x83223ec037068a))) (q (q (w 0xc9c2b781df035e 0x1a344118b4b0a82 0xfbc3c786cd14f2 0x178c1f183f307da) (w 0x1d2c3b4853b0972 0x243449785b30e2a 0x205c40f86f50dfa 0x208427f80731032)) (q (w 0x2f1425a4327904a 0x2bec24883490356 0x109c1d380d51246 0x167c2d386fc8357) (w 0x207421381ab099e 0x20ac0398819064e 0x6ae23e8037068a 0x5fc2fb81df0add))))))) (q (q (q (q (q (q (w 0x139436581a9172a 0x178c26183ed07de 0x1de4513859f0972 0x16d438a874b0ed2) (w 0x25dc20284070b4e 0x207c15e86fd121a 0x208427f87e3102e 0xd345954327904a)) (q (w 0x12e41f183ed07b2 0x24bc2d987150e02 0xe9c41286fd121a 0x161c0398819103a) (w 0x77c0d7863294d3 0xfbc366856f0bc6 0x16cc3a5876907da 0x24345a5867f0b6a))) (q (q (w 0x29a441185410dfa 0x13fc0d5881b064e 0x207c415847d1042 0x209401b87e3102e) (w 0xe3c29241ab868a 0xda426688fd064f 0x10141a4893a88fb 0x2a7233fc59f035a)) (q (w 0x177427e88fd06c2 0x1c1447b867f0b4e 0x206438a8719130e 0x11d42ec881b00e6) (w 0x2b8c526467f899a 0x12f425c83e3172e 0x1cc40c84cd0cfe 0xf645a98a548cff)))) (q (q (q (w 0x15942958393073e 0x19cc3b0818b15f2 0xfb41f787f9068e 0x1c0439e84b907c6) (w 0x2b5420387150ed2 0x208c15e890d125e 0x1f8c40b881f0cfe 0x13742f588250b0e)) (q (w 0x19fe40d80731032 0xd8447e838d07b1 0x2eb249dc3a7167e 0x10b40a587c5095a) (w 0x2ec2464a698d12 0x171421085a314f3 0xea44fe834b135a 0xf7c1ee836d06c2))) (q (q (w 0xf8c1f9878f14d2 0x207448a84bd0972 0x1cc40c82710cfe 0xdc0d58345104a) (w 0x130c5dd847e8cff 0x14241a6872f021e 0x1bf449785a70a76 0x12e41f18ab51026)) (q (w 0x1cc40c8915097a 0xd3457e85508a13 0x133c38e8527074e 0x24242d3859f0986) (w 0x1c5438c88e911ee 0x20942c387e3103e 0x5f425e45519042 0x207421385eb0aa2))))) (q (q (q (q (w 0x142603988190a12 0x43c497853b0901 0x55440a83151026 0x1cc40c83d90726) (w 0x1bf4590872e8aa3 0xd3415e84050dfb 0x12f425c83e30aa2 0xaf6284881b122a)) (q (w 0x1bf42a8c7011765 0x29a41ef834d125e 0x12e41f183f30f1e 0x1cc40c8915097a) (w 0x2074284881b104a 0xd140d5867f057a 0xeac1ee41ab806e 0x167a15ec689135a))) (q (q (w 0xd8c15e45098b82 0x2cfc34483f907be 0x1c7621f80d48cff 0x1c3e47e83610e1d) (w 0xd2c1fb851d1541 0x28d61fb8a3491d3 0x1cee2aa8b090e75 0x13ea54ec1bd0b05)) (q (w 0x23c257dc9ad005a 0x11ba57ecab1019e 0x1c3c21f8b21871e 0x29e434443298652) (w 0x167c27583df15be 0x111c222843f0b46 0x1c3c614846e8e1f 0xca455081530f1e)))) (q (q (q (w 0x1c3e38e846e8653 0x1d222a6c38f0a99 0x11bc3878447087e 0x206453983290a9a) (w 0x17640d5803700e6 0x23c2194c271068a 0xb9c383470f969e 0x2042383c70f102a)) (q (w 0x2dfc07f8af115b2 0x1c1c40e470f891a 0x1c1e2d1822d0e1e 0xc5440889e306e5) (w 0x8b43838813048e 0x1a8c31d81530b46 0x1c84223843f1256 0x28cc25c878f08de))) (q (q (w 0xca41f183fb07ee 0x6ac01b82711036 0xd142ec80731032 0xd7c56f42479056) (w 0x109457d83de84e3 0x13345cb834b15c6 0x932194c52301aa 0x300c246446f84d2)) (q (w 0x20743e284050e0f 0x24cc556845501fe 0xc545a78ad91026 0x4fa387c3171022) (w 0x2e4238ecb4f1272 0x4f409f881d021e 0xf7c1ec806d074e 0x24e62678b8e8e93)))))) (q (q (q (q (q (w 0x1812194c5550651 0x3a422f4a79895e 0x2b8e1ef86890856 0xca457183691271) (w 0x29a456f493987f6 0x29e2571c3fb07be 0x52c5a087c504d2 0x15f42c1855b044e)) (q (w 0x17142d1859f09d6 0xf744cc8bcc89d7 0x114c344881d0df6 0x29e620284250842) (w 0x29e42cf84eb099d 0x2b8c1a6834b0b8a 0xfec19489391036 0x53c0a987a90f1e))) (q (q (w 0x1cc40c85d914e6 0x171c12285a28653 0x26bc0168b41135a 0x14542be84f90ab6) (w 0x24e62aa8bea89d7 0xca41fb854d14e5 0x20640d58345048e 0x1d8a01bc03700e6)) (q (w 0x295c26041ab8d96 0x24c41f182478ada 0xda42ac84fb09fa 0x14b455b87108653) (w 0x2a64579873d0c6e 0x205c40f84c515aa 0x208c412854100e6 0x115c5ce89b4868b)))) (q (q (q (w 0x4f22a6c9771302 0x71c085852f0096 0x1a5c596854c8e23 0x12741f786cd0ff2) (w 0x144c2ac454d8942 0x138c27e8aa094af 0x240a53cc3df069a 0x2a82571c5dd07c6)) (q (w 0x107a578ca9307c6 0xdac39083e11256 0xe9c1f18bbf0982 0x12943e284930c7a) (w 0x206401b8499103a 0xca44104afb80e6 0x208c26983450a82 0x1274039881915f6))) (q (q (w 0xdc24c881d0942 0xca64158825104e 0x1a2457dc36d07c1 0x2f408c89bd135a) (w 0x2de42478b7709a2 0x2cae31e8923074e 0x204c2298a8b16b5 0x4388869706b6)) (q (w 0x13041f7854d0ff2 0x124c3f18817103e 0x126440e84a1093a 0x1c542a08073006e) (w 0x24bc3808639121a 0x208c1a28ad50e7a 0x2094194881b1656 0x127424980731032))))) (q (q (q (q (w 0x1f1424c881d0942 0x20ac4138037094a 0x24ac4c386488003 0xf8c26087210e2a) (w 0x206401b84930c7a 0x1c8c1a5432980e6 0x124c31e835b87ee 0x206401b8499103a)) (q (w 0x16a4571454d80e6 0x13ec27e88291262 0x19261b4855914ae 0x3fc246841b11d1) (w 0x1c4653c806d027a 0x1774286837d0df1 0xf8c38888290b52 0x18e43ab8a270982))) (q (q (w 0x2b544bb87150ed2 0x2084262890d125e 0x124c40b881f0c92 0x126440e84a1093a) (w 0x206c411882b006e 0x2ffa286c0731032 0x13c41a68af101b2 0x2e1a324c4d30a26)) (q (w 0x130437cc5dd06fa 0x1232388c7150ed2 0xdb420289a5178a 0x177427e84f10b76) (w 0x3fc211848c8b77 0xb41a5813d135a 0xf7c27d851500da 0x10145d64a5789e2)))) (q (q (q (w 0xd341b68453135a 0xf8c1cb83a914ae 0x16ec3b8895d0982 0x207425287c50926) (w 0x197c03988190932 0x16a438889c3130e 0x1274250856309ba 0x20a440f8817006e)) (q (w 0x1534269850d0c92 0x16ee41380011056 0x138c311837d0ff1 0x4f407184510092) (w 0x101424680ff15da 0x17b42c985910162 0xe5c1c985310a56 0x1d5c51384c107c6))) (q (q (w 0x1c5431c87010e7a 0x24344978ad512ee 0x207c2dd8821098a 0x127424987e3102e) (w 0xdc24c881d0942 0x143441180731032 0x4415854d09a6 0x71c2984001904e)) (q (w 0x15364e78abe8a1b 0xdac51e802b019e 0x123407f8117135a 0x1f142498427134a) (w 0x40398819094a 0xdc4158499103a 0xe5c1c98af28b77 0x1cc40c84dd0316)))))))) (q (q (q (q (q (q (q (w 0x192649787010c72 0x13e2545c42d1759 0x1b0c3244ae386da 0x1c5426083e307de) (w 0x205c40f8825121a 0x145458b84f88c93 0x26b41a5836d07ee 0x123c24683a90842)) (q (w 0x169c2f78b7e8d87 0x1aa428988290e22 0xb4330865f09f2 0x207c1ef84870ede) (w 0x3fc2b184dd102e 0x26b41b6811b1026 0xca432486c30232 0x12842c385bb1036))) (q (q (w 0x1f140008a8b093a 0x20ac24c881d094a 0x1cc40c80370926 0xb3c12b823e95e3) (w 0x141738a870d22 0x4f4387806f102a 0x1afc495863b130e 0x1c8438a80e501be)) (q (w 0xfdc2608abf0f1e 0x5457883e307f6 0x46c08c8813135a 0xca432486c301fe) (w 0x128424e87e3102e 0x2a2c2dd881b0b0e 0x1f1403988190002 0x20ac24c881d094a)))) (q (q (q (w 0x2d7211fc0370926 0x39459788110216 0xf7c366806d0ede 0x1154229834d06a2) (w 0x19263f18817103e 0x1411680491289 0x2ce41a586f314f6 0x4f41a683630156)) (q (w 0x1dbc40983df0276 0x101424680ff0236 0xea44d680150c92 0x1c0426083e3072e) (w 0x243449787150c72 0x8fc4108329099e 0x128424e87e3102e 0x2a2c2dd881b0b0e))) (q (q (w 0x1f1403988190002 0x20ac24c881d094a 0x204a000c0370926 0x14cc57e860915ba) (w 0x2494292843f088e 0x1c8449584930716 0x1cc211fc36907c2 0x1ea42ddc93f124e)) (q (w 0xda41ef88ff00da 0xd2a324c0731032 0xe2c11f808f137a 0x1c8449586491826) (w 0x1cc40c881b006e 0x16ea047c001103a 0x1b447f87a90cd2 0x23c26083e307be))))) (q (q (q (q (w 0x1cc40c881b06d2 0xf8c36a408f903a 0x243438a84c1047f 0x206c0398819011e) (w 0x15fc0db84f8811f 0x15543038c110a2e 0xd2c223860a8c93 0x6ec60886d50aea)) (q (w 0x134c27d84f117c6 0x4249808f0c92 0xdc40e849b0f8a 0x206c039881906d2) (w 0x2f405a8ab0811f 0xaf434489c48c93 0x31c0b0812c857b 0x16ec09e87a915b6))) (q (q (w 0x23fc55545bb80da 0x118441484ff0bc6 0x16ec1ef835f0696 0x1f140008493057a) (w 0x1cc40c80370936 0x24bc31c87691042 0x253c3c784c107c6 0x1cc6412890d0e2a)) (q (w 0x1594272802509c5 0x1dfc23b852b0826 0x20842f584c50a8a 0x1d5c39e892f0a76) (w 0x1d8c4bb8a2715aa 0x207c41283ef0d96 0xdc24b8495102e 0x163c33d88288a8b)))) (q (q (q (w 0x120c1a582d308c2 0x18c41c9835f0092 0x1b400d83dd07be 0x3fc409813d11e2) (w 0xaf439880a1022a 0x1e3c36685451046 0x13044a783e307de 0x1c5431c853b0d52)) (q (w 0x2094486892f15aa 0x43f18817103e 0x126c3e28495092e 0x1cc40c881b006e) (w 0x14e41d581d0822b 0x155454d8bb70a6e 0x11ec3b783dc8a8b 0x15f429f852b0726))) (q (q (w 0x2b7c1a684e309fa 0x1cf451384c107c6 0x2b544bb87150c72 0x208c262890d125e) (w 0x208426881150a8a 0x440e8827011e 0x23e0398819006e 0x45628d85e51785)) (q (w 0x16445278b630eb9 0xc342d38199102a 0x181c3a682df1822 0x13c427c84c30a66) (w 0x1f142498bf1022a 0xc9c27841158936 0x169c3b485dc864f 0x6ec5528bc3130e)))))) (q (q (q (q (q (w 0x13ec278869709fa 0x2e941bb85330ff2 0x124c40b881f0696 0x209c2068495092e) (w 0x2dc223dc82909ba 0xd2429285330e5a 0x103401b849308f6 0x1cc40e8827011e)) (q (w 0x45423dc8290002 0x1034039881907b2 0x4413881d011e 0x2c94260467b806e) (w 0x11241c1812a8e5b 0x100c1a580950122 0x1f1424983e100da 0x1e241bb81150936))) (q (q (w 0x17ac40b881f0bb2 0xdc24a84970002 0x137403988190a4e 0x1a241c185ba8123) (w 0x1a5c552409580da 0x11ec1f041158ff2 0x124c1a589bd012a 0x440c849b0f8a)) (q (w 0x13744c3811506ee 0x1cc01b8497092a 0x270c048881f102e 0x1034390892b0e2a) (w 0x1304413881d011e 0x2442048c67b07c6 0x2421c1c2df061a 0x209c047840d15d2)))) (q (q (q (w 0x8041c14091903a 0x1d742bf86bf08f7 0x169c60885910a2e 0x15544fc84c30c0e) (w 0x1f1424980910a8a 0x23c20680370936 0x1cc40c881d104e 0x2541ef40918002)) (q (w 0x114c1f1878f069a 0x18e438084c1129e 0x2094486892f0e2a 0x206404884d10a8a) (w 0x1f14000849300e6 0x23c20680370936 0x452048c81d104e 0x1c5438084c107de))) (q (q (w 0x207c412890d125e 0x6822ddc073102e 0x6dc0f78b4116fa 0x13041f185830afa) (w 0xdb422989810e32 0x144c27884f3069a 0xe0c28b8a148cf7 0x1c442d386051786)) (q (w 0x114c38189870d7e 0x205c40f8adf069a 0x158c24d87c50926 0x13742dd867b1052) (w 0x134c01b8497092a 0x209c40e840d0122 0x1cc40c8001011e 0x6642ba8c048e63))))) (q (q (q (q (w 0x2d3c4f184fb09e2 0xdec2f185dd0b4e 0x11542298115069a 0x1c5438c898711ee) (w 0x205c40f83e30982 0x206433d882909ba 0x173c2ad8b408333 0x30445e1834b0c0e)) (q (w 0x1f1424985170a2a 0x664398467b8936 0x124c03984dd0b76 0x1f1424a84970002) (w 0x23c20680370936 0x244269881d104e 0x104c1cf86308333 0x8c1a880a90d9a))) (q (q (w 0x1d5c22a84530b2e 0x2b54380853b0e7a 0x66441084c5125e 0x205c40f80911046) (w 0x125424b80010fc6 0x209c047840d006e 0x2a9c20f4023903a 0x18f41d383e307c2)) (q (w 0x20641b480370926 0x3fc5af408f80e6 0x2a9c4e3848d1562 0x13ec49883e3071a) (w 0xda404784d30ab2 0x206401180370926 0xca4011408f80e6 0x3062048c08f1036)))) (q (q (q (w 0x26bc145419986c2 0x13cc2f4836d07a6 0xd2c28985cb09e2 0xb42145c19913d2) (w 0x18c440981c705ca 0x4ec40880e30636 0x1b34385881515b2 0xf8c1dd83ef0e3a)) (q (w 0x18e438086a90982 0x24344978ad50e2a 0x1f8c40b881f104a 0x24441184750bd6) (w 0x23c40d84110812 0x101424680ff104e 0x1cc40c80370926 0xb3a1cfc0010046))) (q (q (w 0x128c35487110b1a 0x1f14330865f05ca 0x45c09e88151026 0x6844d683170636) (w 0x205c40f806d005a 0x23c40d840909ba 0x123407f89a5104e 0x1014244828b1052)) (q (w 0xe7c2b180370926 0x13ec0dd80230002 0x134c039881909e2 0x240c14744138122) (w 0x145420983df07c6 0xa2c414882709e2 0x24426984050912 0x41cf80370926))))))) (q (q (q (q (q (q (w 0xa3e03988190046 0x95c0eb81c713a9 0xcbc16782d1035e 0x205407182e50662) (w 0x18ec4c3871d0276 0x1c8438a86bf1256 0x20643f18817103e 0x16344bd441380e6)) (q (w 0xb9414882cf0526 0x261c38e88150642 0x107e409865f0d4e 0x181414880c90641) (w 0x1c442f185a70526 0x13f4265841f0ed2 0x102426e8817103e 0x3fc413808f1036))) (q (q (w 0x244269828b1052 0x12241e9839f0ac6 0x128c05d80b5023a 0xdb44d681170f8a) (w 0x101424689a5051e 0x403988190926 0x1be2148c0370046 0x1a9c47b82cf0b1a)) (q (w 0xb945bd86b50d72 0x30341008317102a 0x205c40f82910b06 0xa2c414840909ba) (w 0x128c1cf856309a6 0x47440984130982 0x26944d681170f8a 0x122414783d306da)))) (q (q (q (w 0x124c202848d01fe 0x208c2088001006e 0x23c40d88270122 0xa4603988190046) (w 0xa4428b89af09e5 0x134c1cf828f07a6 0x206420284890122 0xdc249802300e6)) (q (w 0x15740f98a04851f 0xd243b48ba50bba 0x13c427e8525121a 0xde41dd81148523) (w 0x1c5421984530982 0x198c32f834b1302 0x20a41488a570a2a 0x205c40f84f10516))) (q (q (w 0x137400080370926 0x244269808f1036 0x20641ec83a9051e 0x682048c02300e6) (w 0x2ba4048428b836e 0x23e147808f1036 0x23c048c3e3122d 0x13f42b28b54811f)) (q (w 0xf7c29f834d09c6 0x130450d852b07c6 0x1c5431c873d144e 0x24344978ad512ee) (w 0x248c1c98823098a 0xdc2498489091a 0x208401180731032 0xb72147c827011e))))) (q (q (q (q (w 0xf8c2434291874e 0x1cf43ab84c113ea 0x13144868ad50e2a 0xdc24982911046) (w 0x1cc40c80230002 0x209c047882109a2 0xabc23e4023851e 0x101456683de811f)) (q (w 0xfbc3c78115012a 0x1c04260894f07c6 0x243449787150c72 0x125c2498817103e) (w 0x137424d87c5092a 0x8c2668545104a 0x1cc40c80370002 0x13c40dd8b40822b))) (q (q (w 0x167c1b087e504da 0xa3e26680d50b4a 0x151404781151035 0xdc0398819099a) (w 0x23e0008023103a 0xd241af8af714bd 0x16644fc411581aa 0x1e3c1f988250a8a)) (q (w 0x124c08a842b057a 0x1bf4414411587c6 0xf7c531834d0b7e 0x253c3c7809507ba) (w 0x124c0398819104a 0x126c3e280010046 0xa4626083e3006e 0x181c2be85211821)))) (q (q (q (w 0x124c06a82910aaa 0x126c3e280010046 0xabe26083e3006e 0x1014229834d0e91) (w 0xf8c08a881b055e 0x1c5431c87010982 0x1cc40c890d125e 0x4560008023006e)) (q (w 0x35429083f712a9 0x27e430385991822 0x1f1424985450aaa 0x23c08a40d58936) (w 0xe0c303408f903a 0xe4c295853f0ad2 0x25433983dd0316 0xf8c1f7878f0ff2))) (q (q (w 0x1ad439e84c1129e 0x243456a863912ba 0x205c40f8825125e 0x161c24980731032) (w 0x125424b80010046 0x208c01b849b0f8a 0x298457e8812822b 0x1c842e2841d1256)) (q (w 0xf8c1fb84c10696 0x45403988190daa 0x8c01b808f09ba 0x168a0c5c81d0002) (w 0x114c202847912fe 0x204c35a86a7130e 0x181453082df0706 0xd84100834b0b8a)))))) (q (q (q (q (q (w 0x206456f8583069a 0x126c3e2849300e6 0x23c26e81150cf6 0xdc000881d0046) (w 0x188a157c18b1036 0x24fc07180df00de 0x20a4151862b11e2 0xcbc10182930bd2)) (q (w 0x205c40f870f102a 0x694409892b0fc6 0x2f0c53082df0706 0x171435f89870c0a) (w 0x1e3c1a587210e2a 0xf8c1fd83f70982 0x19ec0c5881b055e 0x1cc40c84dd022a))) (q (q (w 0x1f1400080230926 0x23c01b881d0936 0x62e1af834a822b 0xd34229881b162a) (w 0x10143c7809507be 0x124c4128291129e 0x4011849b0f8a 0xf8c0398819006e)) (q (w 0x9c41a540958982 0x2db4138c4cf162a 0x9740ec86328523 0x80448981a50662) (w 0x20a45a084770a5e 0x114c29f855b0b06 0xe242d385bf0b8e 0x6b4366834d17ae)))) (q (q (q (w 0xa441a4837715be 0x9c440d871d102a 0x1cf426083e3012a 0x18e4380895d0d6a) (w 0x133c497890d15aa 0x1f8c40b881f022a 0x401180731032 0x208c01b8495092e)) (q (w 0x1c7a047c81d011e 0xcca04ac5a70b7e 0x1ad426085e30ad6 0x25dc486895d11ee) (w 0xac2a64115925e 0x2ac432480cf135a 0x246a0d2c0ff06d2 0x3b4408813b1202))) (q (q (w 0x169c1af845f019e 0x133c58a859f08e6 0x3fc47f87a9034a 0x269424689231052) (w 0xdc24984271826 0x206404780010046 0x24ec58c40ed80e6 0x12343348a1a834b)) (q (w 0x253c3c78689085a 0xd2c1b083df122a 0x23c01180370926 0x171404880731032) (w 0xdc2498825034a 0x206404780230002 0x67c4d041a580e6 0x26b41268b4106da))))) (q (q (q (q (w 0x168c16b80bb04d2 0x121a0cfc9a5091a 0x10b41a586c307ee 0x18142ad819f0842) (w 0x1664275419f8c02 0xf641ef84f10752 0x17141a583610a2a 0x6940cf85c513ca)) (q (w 0x23c00080370926 0x67e01180731032 0xc4c2c186b508f5 0x2d0418b8521121a) (w 0xb54134834b049a 0x167c2d08421085a 0x180430281f30aba 0x133c01b84930122))) (q (q (w 0x206c00080230652 0x2460cf808f01da 0x8c048819f0129 0x16bc22941a58002) (w 0x14ac0e284df0c66 0x13f42be853f15de 0x13042ee83930776 0x1cf415282a3072e)) (q (w 0x18e4380895d11ee 0x24bc4bb8ad51226 0xc6c18b8813102a 0x20643f18817103e) (w 0x206c194882300e6 0x169c410808f01da 0xd2c1bb85bf1052 0x67c0d280910b8a)))) (q (q (q (w 0x23e01b80010046 0x18e4380871d13c5 0x1cc40c892f1226 0x169c076881b011e) (w 0x8c04885bf1052 0x17140d289e50002 0x403988190122 0xd3456540018046)) (q (w 0x5f42788b271036 0x24343a5856d09fa 0x208c25b88250a82 0x126440e84930c7a) (w 0x1cc40c8001006e 0xd2c2118bac8047 0x26341d489ad011f 0x29340a9836d0f1e))) (q (q (w 0x2f0431e84d302fa 0x124c31e84d30046 0x207400084a50f8a 0x206401b882b0932) (w 0x2b2440d402380e6 0x13f42788559069a 0x1504486874b0ada 0xd2c391882309a6)) (q (w 0x2c9c3c7881107f2 0x207400084b702a6 0x1cc40c80370932 0x24641280231056) (w 0x1a24295811717b9 0x1cf42c08a790a7e 0x25dc56a8a19144e 0x208c4108345098a))))))))) (q (q (q (q (q (q (q (q (w 0x1274249863d0046 0x54c3c788270942 0x126440e84a50f8a 0x206400080371056) (w 0x1c8c1a2402380e6 0xfe4048834b1042 0x54c3c7802307f6 0x127400080731032)) (q (w 0x20ac24c881d0942 0x2cd2011c827006e 0x2461ee83df0752 0x2bcc3a584c30d01) (w 0x12241c983d3121a 0x2441fc834b0842 0x12dc0a9878f0d12 0x12943e28a8b0002))) (q (q (w 0x1e0441185410926 0x8c01b8499103a 0x20ac41280731032 0x67e3448aa281db) (w 0x24407683fb1545 0x1f140118a8b033e 0x20ac24c881d094a 0x206400080370926)) (q (w 0x27c441440ed80e6 0x25dc235829311ee 0xcc1a580cd01fa 0xea44d683630052) (w 0x1ea40a183dd07be 0x8c545819f029e 0x126440e84a50f8a 0x401b84931056)))) (q (q (q (w 0x209441080731032 0x1a3410641a581da 0x14bc28186cd03ae 0x1cf42b68571156e) (w 0x5544868ad50e96 0x150421084890726 0x19fc1fc88230696 0x12dc40b881f0f1e)) (q (w 0x2a2c00084a1093a 0x206425287c50046 0x20ac24c881d00e6 0x20940d280370926) (w 0x3b4410800102a6 0x69650c809c81db 0xf7c1d489ad0052 0x50c07683fb07ba))) (q (q (w 0x2a2c0cf81530f1e 0x1cc40c84930046 0x126440e84a50f8a 0x8e00080371056) (w 0x2802014c40d08a9 0x2d3c19040ed8562 0x25c0df8c10833f 0x28ac032812f0136)) (q (w 0x4be2068452812f 0x11520dfc4630695 0x5f440d840d033e 0x1c040008b27156a) (w 0x5f640e8827125e 0xf7c1a6819f15a1 0x23fc40d8b27156a 0x2064000814f0f52))))) (q (q (q (q (w 0xc442ae419f80e6 0x171430086050126 0x1572049c3f90696 0x4cc05e81f5051e) (w 0x31c1868607025a 0x67c0aa8689102a 0x40a1814f0f52 0x8c24d87c50126)) (q (w 0x1cc40c80370926 0x18141868b04833f 0x1f14249819f012a 0x8c00080370936) (w 0x2074000817d1546 0xcd415d80ec82fb 0x205418682290c0a 0x1f140a1849302aa))) (q (q (w 0x1ea401b881d0936 0x5f40008023029e 0xe2433d829081db 0x2b7c0aa881517de) (w 0x1e3c1fd80ed01aa 0x206440e817d02a6 0x8c01b800100e6 0xd84047809081ab)) (q (w 0x45c5a2408f87be 0x1cf441489f513d2 0x25dc56a872f0eb2 0xd340478821098a) (w 0x18f41ef80971046 0x40a180370926 0x8c06a80731032 0x252c0fa855c81db)))) (q (q (q (w 0xc345e588df0266 0xd2c0668b270286 0xfe4190814f0f52 0x206455a8b2701da) (w 0x124c01180d500e6 0x2e4a076c001006e 0x1a2440a8117018e 0x124c076817d82aa)) (q (w 0x1ea40118143006e 0x206406a8001029e 0x25458c40ed80e6 0x29a404980910cfe) (w 0x206407688271516 0x3540a587c500e6 0xdc24980010046 0x138c5f3852a8123))) (q (q (w 0x25dc56a8a270e7a 0xe4c1a68821098a 0x208c1ee83df011e 0x23e03988190c7a) (w 0x53c3d4814302f9 0x692049c14b0f8a 0x209c54589ad0072 0xfec0498097011e)) (q (w 0x53c3d481430122 0x52c3e280731032 0x124c000802301aa 0x60008aa3006e) (w 0x2732011c5a912f5 0x2c2456f4037921a 0x179447d4073870e 0x1734302408f8a3e)))))) (q (q (q (q (q (w 0x156c1128b410192 0x246047857d0b06 0x1114049c38f0695 0x156c5b285e8812b) (w 0x24404a857d0bf2 0x18644148621102a 0x184c415861d104a 0x181c54680c88123)) (q (w 0x32622385e8812f 0x25c2ad834b16ca 0x20541c58a33011e 0x209430c88290c42) (w 0x244309882b0c3a 0x25e06b8a848123 0xb42000c0910001 0x10fc54140918c76))) (q (q (w 0x25404740d58696 0x3b60f78602811f 0x2e520bec4470ba9 0x1c220cfc5b50b66) (w 0xa9c42141a5894a 0xa3e1d983e084e3 0xdac148c43f1249 0x42c31842af947a)) (q (w 0xbc419742bb820e 0x97c2fa42bd8546 0x18ba16ec2f1065e 0x1fa2189c109021a) (w 0x13e2194c011001e 0x7ec145434583f2 0x2c194428b805a 0x111c21f859e8653)))) (q (q (q (w 0x12321c1c4cd06c7 0x144c27884d31856 0xe7e02589e6872f 0xf4e24780bd0911) (w 0x13ca209c30f0c09 0xb9c011441f832e 0x11ee29f8c1e88e7 0x24ba0d5c1ab15f1)) (q (w 0x6ec0d1447d8c42 0xe0c0498b0e8347 0x170c2d04487899a 0x7ac2c042438486) (w 0x4b40f880688997 0xd841a541f18256 0x13ae48e8a7689bf 0xdae1b5808307bd))) (q (q (w 0x13ea281c9fd0919 0x15c2454545831a 0xea41ec83e11466 0x61410889b08a9b) (w 0x16be4f083308acb 0xd2a2ddc0b702ed 0x1106248848f0882 0x16942cf826d0499)) (q (w 0x17562a485f28b87 0x169231eca3708bd 0x9b42d2467b884e 0x169233fc4270b3e) (w 0x19fe213867f049a 0x13c427d81bb0341 0xb940ab83308d03 0x14f43be853682af))))) (q (q (q (q (w 0x1b0e1c784f88d1b 0x13ea37cca5f1481 0xe1422046fd86d2 0xd2a1c2c3e107ba) (w 0xda4340470986ca 0xcdc36783588e1f 0x1b3e11b828086b3 0xa461b482911561)) (q (w 0x116e21f845b1249 0x1c4619e84d513a9 0x28da38ec36909f1 0x2af238fc45f005e) (w 0x1084281472f87c6 0x144c27947318696 0x8bc17582cc8e93 0x1d364db834a85d7))) (q (q (w 0x164a3b7c38706e9 0x14742be477d898a 0x1e2660981ac8f03 0xb5429e8605090a) (w 0x16fc2cf85a105b2 0x1e1c04985e8890b 0x167c05f84850127 0x12161b185bf0b42)) (q (w 0x6140de85830ac1 0x23941c785e9057e 0xc5429c8bf10696 0x121404982d90486) (w 0xd8c2d0859f017e 0x18741f482468127 0x91e07284548487 0x1f6a16cc1530f29)))) (q (q (q (w 0x12f23c7c8570202 0x155c29c47a9894a 0x1f8e0728a848f8b 0x2b02409c3e90799) (w 0x283430648198c3a 0x2c3f6481d85ce 0x1fc23f6c011001e 0x207e005800f0022)) (q (w 0xdc233ac6750bc1 0x133427d47e58fca 0x21a41a988629043 0x174e50b85d29047) (w 0x1742412c55b0ac9 0x126c3e445d18ba6 0x20ae2aa857e8ba7 0x124231ec42b0c79))) (q (q (w 0x16fc30143b18762 0x23ee1a9883291bf 0x2952480c4c51075 0x2d0a481c39b072a) (w 0x157430149118b4e 0x2f1c4fe84b28abb 0x7343e249158896 0x1f161f484be839b)) (q (w 0x27e2498c4ff0add 0x181a49dc5551746 0x15fa48ac603122a 0x156c265494f8a26) (w 0x25ee02f81208997 0x2a724c6c4450965 0x155430149a18a3e 0x26f61fe834a935b))))))) (q (q (q (q (q (q (w 0x1d3a08dc11b0919 0x2ea23a7c6110a82 0x258447049c5871e 0x278628a834a939b) (w 0xf724f1c4930c0d 0x242c25d49e7874e 0x2a6225dc49b1692 0x942485c4c5123e)) (q (w 0x946136859d017e 0x4b4099805100d1 0x187c105878a80a3 0x247e0a28c2c8f17) (w 0x20ca343c6870dbd 0xd2a4fac83f07d2 0xc6440845cf8b9e 0x28cc51c8604940b))) (q (q (w 0x7bc5054a0d8716 0x1a2604286889417 0x12a216cc15505b1 0x18545e944a98b8a) (w 0x1d460088750942f 0x287a32ec60f0cb9 0xe2c0394a198c22 0xaf630782bc80e7)) (q (w 0x1f12388c1710e21 0x188458847c58c3a 0x287e26d8b369437 0x259a0a2c1450975) (w 0x183c53844bb8c2e 0x28ae30e8b0a92cf 0x67a16ec61505b9 0x135c3ba419f89b2)))) (q (q (q (w 0x1cb630c872c8eeb 0x2e7a51bc61d156d 0x185440e4a418c2a 0x1ade31086b6903b) (w 0x1ea526c2e51351 0x1682322c6290c8a 0x2e9a527ca7b0bae 0x240904a578056)) (q (w 0x124c2464121800e 0x23f42668b0c94c3 0x29a626284e494c7 0x68a538c3a70709) (w 0x132201ac03509da 0x18431244c98e52 0x19ac35282a889db 0x14dc03081d08553))) (q (q (w 0xd7428741d18a72 0x15862b0853886bb 0x2c00780110025 0x13ee3f284fa8d4b) (w 0x2623f2c3990a61 0x10342c84099810a 0x156c2e880d294ef 0x3c008817894f3)) (q (w 0x19bc3584a878016 0x2a360448afa8d63 0x47a54dc4270b3d 0x1d7c366411f875a) (w 0x17462e88602953b 0x2a8e22f83871461 0x1972530c40514c1 0x17d232ec60f15c2))))) (q (q (q (q (w 0x24622fac47f1222 0x8dc1414911874e 0xaac1568a86954f 0x2a0654086049557) (w 0x17ee2f485fb0afd 0x147c55aca0d0b05 0x23c55a4ab7844a 0x15dc2f4408f8632)) (q (w 0x4043e945778c06 0x15de2bb808e956b 0x15da55ec5131819 0x87c55b83191816) (w 0xc645a0408f811e 0x23c183830b0aef 0x2b062df85e8956f 0x17ea55ac10f1569))) (q (q (w 0x23c55b82250a3e 0xacc2ad8576811f 0x180a112c08f0572 0xacc2bb42fd85fa) (w 0x34a159c08f0572 0x87c047857f0bce 0x23e11282b30616 0x89607280d70f69)) (q (w 0x245a159c619180d 0x36441a42b98c32 0x160a112c2250f56 0x109c37c457787f6) (w 0x109c04a848c8bcf 0x17ee3088a98812b 0x247a55bc0e50509 0xa6c5884acb8202)))) (q (q (q (w 0x6a412f817e959b 0x17344cf4adb89b6 0x12c40964add94a2 0x1f44256860495c3) (w 0x2cea574c8a71132 0xd4c1e74aef853a 0x20d41128b7295e3 0x2bde24e86ca95e7)) (q (w 0x152a178c2f11661 0x1d7c3b2454b87da 0x128424e86cc95f3 0x97c57c85b895f7) (w 0x2bde2508af695f3 0x2c4a57ec1a70329 0x840ca4b05833a 0x2c3604289e69617))) (q (q (w 0x2702588c06d07bd 0x19dc0ca40838106 0x1cfc2964b138c56 0x2c961d383d2962f) (w 0x2c020dbc1b71819 0xea41ee4b01874e 0x42c311407f80fe 0x2cae28985e8964f)) (q (w 0x175a336c66d17bd 0x262c5b34b2d888e 0x218c0aa82e70c2a 0x246048860c9663) (w 0xb9c59ac15516cd 0x2fc43da4b378c2a 0x20d45988b370536 0xf8c4834b3190c6)))))) (q (q (q (q (q (w 0x1ad409a832e966f 0x2cfe48686ad15ea 0x10ba598cb311099 0x17d2217c5a514f6) (w 0x5fa2fac98f1332 0xc645984b4195ee 0x2d0e07086229663 0x6345a2c1c303fd)) (q (w 0x9fc166806d1693 0x197c4bc86a7027e 0x1264567427f8d6a 0x199a567c613021e) (w 0x20aa5a5c30f0622 0x2fac5e34b4f8a2e 0x22925a9c55b0c0e 0x6f45608b5595de))) (q (q (w 0x18844538b4b0382 0xad45aa41c18402 0x199c2e380cb04ea 0x32e1008211042a) (w 0x15c425f853f13c5 0x1aec35e863712ba 0x2d2e5f8898a856b 0x22841f982b50666)) (q (w 0x20d410081c10196 0x218c3108b31114e 0x7060f681288197 0x32e10d80cb0f31) (w 0x187c5778bf11149 0x20d410080cb1142 0xfb454e40cb90c6 0x22944c58bec83db)))) (q (q (q (w 0x218c30f88df0c06 0x187e5f589fc856b 0x169c2df891b1149 0x16fc48988a4953b) (w 0x23ac50d4b558b4e 0x286e172829b1596 0x2725acc06d1689 0x14ac44f4b5d807a)) (q (w 0x14fc26183930a66 0x43c2478898913f 0x18845b34b6381fe 0x2d2c43182df16cb) (w 0x262c30d891296e3 0x18142d385bf114a 0x101434f4b7b90c6 0xad44504b7f8b46))) (q (q (w 0x18845bf85f917d6 0x12b45e38899021e 0x32c5b88b7b0926 0x2cc44538863109a) (w 0x168444f86008197 0x23dc09d8b63153a 0x1ad435c865f137e 0xb7c5aa8604856b)) (q (w 0x89431082b5159a 0x229c41a87b50536 0x299215ac84d1662 0x12b444c88f10c42) (w 0x89415a889f8926 0x229c431884d0196 0x18844d440cb9662 0x18845a58b66856b))))) (q (q (q (q (w 0x1f4443182e510c6 0x262a4dfc0cb109a 0x286c3da4a9d88da 0x213406587d1137e) (w 0x16f2065c863106a 0x19dc31545bd886e 0x38402486228cef 0x23c449f894501ba)) (q (w 0xfcc3c549bf821e 0x85410988a10f32 0x181c29f81ef0cce 0x18ac4df8ae90b9a) (w 0x1afc45283330532 0x11f43068aef0c72 0x1fdc44d88770c42 0x20d44518237114e))) (q (q (w 0xb8c16f82010246 0x80415a886305c2 0x2d2c59f421390c6 0x20d4451823710c6) (w 0x199e42688630c42 0xa640ff818d0501 0x2514315806d0386 0x18e408789bf127e)) (q (w 0x1e2e30686a3125e 0x1c440c682990d9d 0x70c036804903fe 0x251409e80dd01c2) (w 0x226424680ff15da 0x164c2ca84050f16 0x18343ab86390d46 0x226c43b8ad5125e)))) (q (q (q (w 0x188445182370fee 0xb8c17086050b4e 0x2134109866705be 0x218c59888a7106a) (w 0x40435642138196 0xb9441a88a3046e 0x84c3e8862110c6 0x84e42680cb10c6)) (q (w 0x199e134826d0c09 0x20d4426898b167d 0x84c5f8822d10c6 0x1a2388c8630c42) (w 0x624096813102c2 0x93c00680bb0166 0x7d4034425384a6 0x2cc096813102c2))) (q (q (w 0x9442e1800d0176 0x94c30286070b36 0x1c4416f82e50fa2 0x2cc4453884d0426) (w 0x32c451406990c6 0x20d4426822d046e 0x804501832a8197 0x20d43da829b044a)) (q (w 0xa6c13f8acc8427 0x18843da8835044a 0x1c9456542138426 0x186c5aa42518202) (w 0x229c30285bf114a 0xb7c41a87b50536 0x32c03488630426 0x2bca129c84d1662)))))))) (q (q (q (q (q (q (w 0x169c2ca84051736 0x1d5c47888990c0a 0x2a9c350869b0c72 0x84c16f82531146) (w 0x1a43da82250536 0x2cc44538835109a 0x1b92034c0cb10c6 0x12b444c810f0c42)) (q (w 0x4044e842138926 0x384022862284a7 0x404556813d01ba 0x18e409381e10c56) (w 0xa5416786ab0cb6 0x21dc198832f0532 0x218c41a87f71136 0x94c31081010926))) (q (q (w 0x11643182130fa2 0x12c169896b1639 0x37407086230092 0x49e087813b027a) (w 0x22840b083fd16b9 0x18ac10382090f32 0x21dc09e812700da 0x80408787f71136)) (q (w 0xc0c54e833314ca 0x12b45e388990c42 0xb8c17282e10fa2 0x124c4318835008a) (w 0x1f441728250808b 0x1143da8225113e 0x20d442680cb00d2 0x5544318b31114e)))) (q (q (q (w 0x169c4fc404590c6 0x32e2df860480d3 0x49e35a86a71411 0x786473840307b9) (w 0x84e390863b1411 0x1442022c3190089 0x94627284e906f6 0x18ac129c107164d)) (q (w 0xc0e06e8b4284ff 0x165a022c0451035 0x131c195c5930b7a 0x18ac31986730eca) (w 0x121626684848807 0x5fc26385ad0b25 0x2fc12645118e4e 0x16f62e286048b37))) (q (q (w 0x15c42b7837d0a1d 0x1602287c1df03ca 0x11143a6465b8aaa 0x126408785f48ce7) (w 0x206c18f80448beb 0x27bc02e83848dcb 0x25fc2fa47118a7a 0x305c2c145f5821e)) (q (w 0xe3c5e34725937a 0x283a393cac10196 0x2f542a9478b87fa 0xee61dc85528f33) (w 0x1ed628a83fd0b05 0x2f221edc39307b5 0x1cf429847d18f16 0x1fde262853195aa))))) (q (q (q (q (w 0x2daa124c2491845 0x1bd4432481b80e6 0xa743e3483590e6 0x20164028240909b) (w 0x227e46e84991165 0x1da419785ef0bc1 0x18a432c81128bdf 0xcdc19d84588227)) (q (w 0x5bc05688048cb3 0x22961038332900b 0x262456c48a78532 0x1ac417d496b81ca) (w 0xa5431542fb84b2 0x1dc03c81128d63 0x7cc0f5894e92ff 0xd3c1f38a929313))) (q (q (w 0x20ec289883e869f 0x26fe0818a669317 0x17a4222838f08e1 0x280e24c8b6093a3) (w 0xfec28f82270b05 0x277c13887aa9437 0x277c51087ae84e3 0x6b62df81ac93bf)) (q (w 0x288653a849b14c9 0x11524dfc49b137d 0x29cc576870108f2 0xa743c84479925e) (w 0x13f45d04a678f46 0x2a761cc8ab294eb 0x1b32574c6230e81 0x218a251c4a3093e)))) (q (q (q (w 0x135c2ee4af38c42 0x39441b4b2789b6 0x134c27948999132 0x26641da84809663) (w 0x2cfe24b8ad5180e 0x1d425a1c3e3013d 0x43c4164b4b84da 0x2d76249893a96ab)) (q (w 0x39a5b0c5170b05 0xdf450f40e78c9e 0x89c29085768c9f 0x287e11b86ac8a43) (w 0x102e240840b08fd 0x2d8e310829d0bc5 0x18ba5b8c35309d1 0x21343ef4b7b8092))) (q (q (w 0x20cc14e8894909b 0xca414e86a496ff 0x2e3e2568606970f 0x3c00580110db5) (w 0x18840ac8a4c9723 0x22ec4408972949b 0x2ebc2bf49739006 0x2e560a587ca9727)) (q (w 0x2a7a5cbc49b0f95 0x2a7e42a87c90936 0x2e6e0a581530f19 0xc1e0c483070ab9) (w 0x2172217c751085d 0x52c5564b9d927e 0x28860a58a20973f 0x5763dd815d10d9)))))) (q (w 0x2e860aa814f0f5d 0x207a23cc0d908f1 0x2a1c2174ba3861e 0x2c3fe442f8022) (w 0x2e423fec011001e 0xcd25d3c21d0452 0x5d4c165043a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1116972981198831736),(17,37783396492972694723559456),(20,1540294300586926102),(26,128106460790951),(27,576527280341049400),(31,92368641532038),(34,117660227911766),(40,66497856829283426775498896),(44,936862535503929483),(52,1139543212648267893),(57,1139543211507310793),(63,986402681496150155),(65,1040445877024596103),(71,139104932995265),(72,576493741612023834),(73,9187577560622870315190),(74,1094502817254269082),(75,2066283061724913541134),(76,62871780364736984255660168),(83,4722929496600915443744),(100,136904768659640),(101,1139547611231649980),(105,1139544862318100653),(106,1053963273782280392),(115,118477903405421912725274630),(118,1139544858761240749),(122,3022976),(136,1044962121573015718),(137,1825580289944514897476308764278790),(138,4722911480551326548000),(141,990912328639144093),(143,1058466323049701515),(144,102265051635847),(147,11843327642267988451354),(151,1540294300586926150),(162,409875400215470105),(171,96718788228419618215272465),(173,193521629995025),(174,1080969473886650401),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(190,138554908754100),(191,14905419600110310195234),(192,95117554827398),(193,99515601338502),(197,118211728761031),(201,1324087979945549830),(202,1324114368224616454),(204,1121523315976560841),(205,68311392898444387619962934),(207,2535600817311215543840439949131810),(208,819750800968704134),(209,1049465169229701254),(210,4722929468560952786973),(213,511805950012342414503419297276739015213122),(214,76473745663672971553325268),(219,70126220951324129169359015),(223,14430044313),(224,56826044448500371395133588),(228,1751932143837470730),(229,1342130966025822218),(230,1085496717980590253),(232,8707921672960638042284),(233,1053944579064430763),(234,1053944578930204810),(240,1080977723579564174),(246,18777373889420711876228171802628988962),(248,66496823744058005491155082),(263,277328793864097631546246447120),(265,13023919262985399754778),(274,117659959230487),(286,11289668611578937106450),(287,8634116677871190270033),(288,11289920815357093109778),(289,508966138500735008),(291,188022327492663),(292,1094498968963309715),(294,837769598330101906),(295,1089973376620331187),(296,891425031574052344718489354278),(297,14351864159359312551942),(306,126034796609696959604080660),(312,1116992773347090489),(319,2028404386283927211470834052063238),(325,100067437764751),(326,121510666248348),(327,8634058125027579117706),(328,1040449725315334286),(340,2028399433919380983149711151349784),(343,968387729405624455),(345,66526628151328),(346,35738154827808),(348,8120827936),(349,15089733922307694616582),(350,11806479223652350337056),(364,12886081569),(366,114859759342597481028821024),(373,11585118260682304167978),(376,123617277192009961460531234),(380,1630361895557636173),(381,2515266397298923009767857142906908),(382,1139544861982597307),(383,1139547609687875765),(385,14351864157160289263626),(387,9335151511563211907253),(393,14942272563556993163270),(403,1117024664487215302),(404,819754099772031030),(405,921139219441970303187357696050),(406,11806479192865622130736),(417,1058466873409249419),(418,1044962120431968431),(419,14794739153262386675778),(423,4722758339472834953238),(428,247614002861602096447494873094),(429,1085496717511106767),(430,2434149150677748454006948261855266),(433,16309305557),(437,968388282986668167),(441,1396163716999209010),(449,133606435250389),(450,986402131404865678),(459,5050924178894851949597395089244358),(463,262466865186225991416331493382),(464,12175256455500821782538),(465,12175328513094859710474),(466,12175328519691929477130),(471,1062978719844090062),(472,8634062630277010899082),(476,13429788193594314154028),(489,120960977551507),(493,936862535235256395),(513,4125806661722910743014263376384913609589063714),(517,57491443542417847953778846112267059206),(521,1139544860908757149),(522,12470404365078758055954),(523,12470512451469814947858),(524,12470512453668838203410),(527,1044962122311000233),(535,8966099522201434030248),(544,120410080870554),(550,1139544311555596466),(557,118211661652110),(567,851282596369686674),(569,37783396492972694656450592),(572,576510785921220633),(573,132502963200081),(574,3506241),(578,9335174031210683621558),(579,1094503917571195086),(593,15052993575241854238749),(596,1139544312226996437),(605,66528239034471),(611,194620672491619),(612,224308023345251),(613,1139543210836074669),(615,15705358563),(616,16242229475),(617,16242262243),(623,127007821783239),(627,1504253408134668358),(629,128457260727661745998151750),(630,69521130766643865874161798),(637,8523413693231168536710),(641,1139531116342476954),(644,1121529913046376658),(645,8892371093253520957623),(646,13355924648406880313355),(647,7464818089662154145019176805572648),(648,549957784193497929607120731413282958934050),(652,4722929499351238410332),(656,1085481323140030609),(657,9150670557827942711496),(658,9150666051479267770566),(664,576519582752784426),(669,3514715),(674,127008761233447),(677,13577380167729594302541),(678,986403781008212107),(679,13429734148749316948012),(680,235859404841030),(681,13429788193594314162220),(684,1044962122311327951),(686,9335151511563211866284),(688,9298240006267967209642),(690,9150670557827942441133),(699,1085495067438088337),(717,950361788171845811),(727,316932297315501115712523730970),(728,576524531696156754),(732,13724918087124272185396),(733,98416425255046),(734,1139544311153205436),(737,8966135548799832473746),(743,139104664223925),(744,9335169527061367193780),(745,837755298839748666),(746,114852675792886373519163437),(755,1094495120403939478),(759,8357145077019869316715450512900128),(762,1032536902406541046956813680699),(765,28455182449),(766,136355885326525),(774,3539072),(783,9335137998564434337968),(785,14351864145614343323654),(786,8486466158039661658246),(787,14499438098204019736582),(788,14647012050793696149510),(789,14315123789751604543522),(790,2312442300355490579888528234397714),(791,14942159955973048975366),(792,15089733908562725388294),(793,15089887040847405711394),(794,3449143),(795,3481969),(796,3514655),(797,3547451),(798,73450730012249808406995078),(799,9335151512113035043016),(802,193138594659002634868287946758),(803,3481873),(804,1040449725315375251),(807,2434178864865653283477311055216692),(809,3449113),(810,3514649),(811,3547417),(812,188022327369750),(813,1139543212648169648),(814,563016481593065532),(815,3383583),(819,139102986346675),(820,2351232),(821,14499591230488700059682),(822,2271899778577775211286597128749090),(823,14794739135668052885538),(824,14499591248083033849922),(825,16175046832),(826,4722911482202405928992),(827,10884029392041627942946),(829,1094498968963571890),(831,73450582456316567458594962),(832,8523413684433464967302),(833,262473513392650549699564290058),(835,2711851),(836,113809252556943),(838,8670987639222433071242),(839,3186995),(842,3350835),(843,3187015),(844,2892087),(846,1292603467974180896),(847,576511335945879578),(849,3547447),(850,1116991675178483832),(851,3383611),(852,3416379),(854,576493741612089370),(855,8966104026352293486731),(856,960671696029278924051612762146),(857,1089951383434608754),(859,616566985867709920896671506464),(863,3547457),(864,3219787),(865,127007083511974),(866,3252579),(867,14647165200672710262850),(868,3285329),(869,14942313105852063088706),(870,15052993570294320398402),(871,11437499272096421175334),(873,3318099),(874,8634116677871190278351),(875,3318109),(876,3187019),(877,1080944184179867760),(880,4722884453457749270607),(881,2810191),(882,14362820694),(883,3514703),(887,70374045990929),(888,3187027),(890,8389353504),(892,986406529988247702),(894,1040455773166624934),(896,3514711),(898,3383643),(899,986403780538114202),(900,127008023150791),(901,2515266406971510306941989988876316),(903,69823804979453883109982342),(904,8670987648569691422859),(905,1035945575999725770),(910,1044962121573064870),(911,8486470663288824971407),(913,129207314849999),(914,1121528812594921617),(915,9335174031207529119901),(917,1121528814205984976),(918,544999333566218272),(919,113808983597131),(920,1139544311085990042),(925,16980517099),(926,3416427),(927,3481963),(932,1121528813870399654),(934,16174973104),(935,563012083009781840),(936,98968060395688),(937,139104597410001),(938,8634112159971199967296),(939,3416435),(940,3449203),(943,123616834470152191827386402),(947,96718788228419618752167965),(949,13208413748962376736809),(950,1288077325875019790),(951,126458200121478),(954,2454431560583041301546289728946210),(955,2629760),(957,576529479028670524),(958,13651113095330943262770),(959,921139219441970303187357958226),(960,1121528814205796553),(961,1288072926284955665),(962,76473450488742895968469198),(963,837771247731761298),(964,9187577560622266269908),(965,1085497268072161425),(967,1080966175620202523),(972,2515296122368525333366585419956258),(980,1585337445967462429),(986,1085494517279621265),(994,1585329197416046624),(1000,76473450484245341574242449),(1009,3209985700644520198158),(1010,13355924648408021327914),(1012,819735405792378934),(1014,837768498281513018),(1016,864771402066083904),(1019,4722884455657577725994),(1020,14315123807345938333762),(1022,981883686357368922),(1026,282270278373146871828672757766),(1028,1414163272303001629),(1030,1414166021082071069),(1033,1504264403250921486),(1036,1657386792527921231),(1037,5132046387553455102183249538572491),(1038,562985691509047338),(1039,864790096045736000),(1040,1094503917571063974),(1041,8486466149785069477952),(1042,9335169526511208620205),(1045,1139543212648366256),(1050,1135026965750218784),(1062,9150404801458388541468),(1100,981902378725490711),(1103,1135043460169924701),(1106,96718788228417968478093329),(1107,96718788228417418722279441),(1135,1139547611231781052),(1136,1504264403250921542),(1137,196819561537571),(1138,1736913),(1139,113813011112078),(1140,9298280541963685626063),(1141,2629919),(1142,176473763954710),(1143,7084382987553988771984),(1144,1288079525166710806),(1145,86447346669393527330840598),(1146,38688024556625685391785998),(1147,3449209),(1148,3088705),(1149,7600878270131204579382),(1150,1094503917638443206),(1151,1761433),(1152,8486321992267675230262),(1153,2028466291749516073564784185065478),(1154,4722911482201600622624),(1155,23622975553),(1156,1693419988130340967),(1157,4722884455657577693222),(1158,3383424),(1159,3088695),(1160,71032878391039350506381512),(1161,70376865300536),(1162,139104060244156),(1163,8590589984),(1164,8486466158589753508040),(1165,1693419988129865753),(1166,3481959),(1167,1288059731944095769),(1168,70376865202232),(1169,1058466873409683663),(1170,116562125701262),(1171,157233853964302),(1172,116562259992721),(1173,3547423),(1174,1080983767806247005),(1175,3506304),(1176,111225898316026438285582384),(1177,10551947485560669921312),(1178,10551947485561072607287),(1179,8855139778499468304443),(1180,1139543212648112304),(1181,1139543212648267957),(1182,932355637073027214),(1183,1288079525166710798),(1184,1288079525569585166),(1185,1855549572299366432),(1186,576493191252230170),(1187,282280554095039643588122443794),(1188,11437526296992653131814),(1189,1103511116020621519),(1190,14020088512500382261301),(1191,1121528814205984944),(1192,2629947),(1193,4611978784842518511658),(1194,1139543212648366288),(1195,1139540462862180509),(1196,1139547611231568050),(1197,4722780861869622296598),(1198,3514721),(1199,2892097),(1200,3481935),(1201,105563317870616),(1202,105563586306076),(1203,68727597850680),(1204,4722780864068645552154),(1205,3209985700644520198170),(1206,2580767),(1207,105565599572026),(1208,119859653386330),(1209,594245071879327059109264850984),(1210,1040449725382910154),(1211,3440768),(1212,3383607),(1213,914332989407846546),(1214,2629943),(1215,1825612478804273427330400673480719),(1216,3449175),(1217,2810143),(1218,391851652635901974),(1219,3383639),(1220,1121528813870096557),(1221,9187527987483609186358),(1222,14832844956),(1223,3416445),(1224,1139547611231699122),(1225,1094504467595583658),(1226,3383631),(1227,2892111),(1228,3416411),(1229,968388282987126926),(1230,184170345349134),(1231,16644571265),(1232,1121528812326559913),(1233,1085494517078286505),(1234,990912328639307915),(1235,1134992872366907451),(1236,576496490458251296),(1237,13208413754460270542886),(1238,1139544862318485692),(1239,132505111175335),(1240,9150670557827942449320),(1241,1035930179346415643),(1242,70370891841550),(1243,16174882992),(1244,1080977723311128718),(1245,96718788498638895130804256),(1246,132505379938449),(1247,576510782230208534),(1248,1040445877024571527),(1249,3383667),(1250,133606435250377),(1251,120410953375944),(1252,3039543),(1253,968387732895285383),(1254,1914091969341636678),(1255,113812742193233),(1256,9187577548526832779416),(1257,2028448957264014187361744988487686),(1258,2028404384168011861222355525255174),(1259,13872528070710057934904),(1260,9150639008432972570679),(1261,936862532081139847),(1262,13651153631026661179442),(1263,1116998270905163831),(1264,132506789404884),(1265,139104060145757),(1266,132505379938511),(1267,1058466322915647630),(1268,9335174029561348980936),(1269,1058466322848465038),(1270,1085497266394235024),(1271,129207784038539),(1272,13872528070709923864632),(1273,1139543212648317098),(1274,1080977172481056822),(1275,792358097817877920940061818912),(1276,1139544862318485724),(1277,13651108582383788974135),(1278,139103053766856),(1279,1139531116342493384),(1280,136355885498548),(1281,576529479565533244),(1282,12953501750),(1283,139104060407989),(1284,11585073225236054728730),(1285,130307833077937),(1286,16980254908),(1287,1085497268072218825),(1288,1630433364417462346),(1289,1139547610761879752),(1290,132506722107441),(1291,11806479192865622065184),(1292,14020088508102268911676),(1293,1121528812259319953),(1294,1058466323049865370),(1295,4722884429816101527578),(1296,576510785921409053),(1297,1728712),(1298,1094495120404332698),(1299,3449191),(1300,1040449725315760270),(1301,7584055375),(1302,7084252354570109820987),(1303,118211594215559),(1304,1810632),(1305,1810641),(1306,1085485721589465289),(1307,1657386792527913033),(1308,2007240),(1309,2007177),(1310,968389382498336903),(1311,120410819149978),(1312,562985691509030944),(1313,1914089222441615402),(1314,16616688732438838669006218255830958086),(1315,986399382491603098),(1316,139104060407869),(1317,16980476117),(1318,35738087718941),(1319,9298276039463032750258),(1320,16913006721),(1321,117661570228358),(1322,2028466291749516060052333485178886),(1323,118211594018951),(1324,133605831188693),(1325,1094498968963555482),(1326,1058466322915647686),(1327,118211594494102),(1328,120406858768467),(1329,73450914556265487358607560),(1330,157788509274144),(1331,9150404794861318774800),(1332,13208386729564038815782),(1333,1288077324331466777),(1334,2842911),(1335,37781330205426611501801486),(1336,1058466322848104590),(1337,8590688288),(1338,132502963167313),(1339,13651113095330339184727),(1340,76473708765689468830515373),(1341,133605831123122),(1342,1099011915513651410),(1343,1292566082363932698),(1344,139104597278893),(1345,1053963273782313166),(1346,2066283061724913516558),(1347,124806650757288),(1348,7505387856700126030729720984199195),(1349,1094495670428213395),(1350,1040445326933483655),(1351,13356005721448725102666),(1352,1121528813870252208),(1353,4722758340022389440534),(1354,3394610777814538125334),(1355,2914918868503589240846),(1356,3473536),(1357,1099011914909573335),(1358,12765709907790410670106),(1359,104580717310647218387673146),(1360,1135039612953886928),(1361,121510464995478),(1362,103375185313601849316196424),(1363,11437499272096421175318),(1364,576504734916231182),(1365,1121521114201645228),(1366,1288061931168702486),(1367,7933050324479804768394),(1368,1040449725517127830),(1369,1558314196654440474),(1370,119857236893723),(1371,1396163716999208998),(1372,4722726814275510779936),(1373,2066283061724913549334),(1374,75264524642109965081100456),(1375,576504734916231190),(1376,1139547611231748280),(1377,70374851346461),(1378,391851654179455002),(1379,1585337442880790560),(1380,70374583222327),(1381,1288061932712206361),(1382,11806492703664571342873),(1383,4612095889977903415318),(1384,70374583222294),(1385,576510784042172438),(1386,3408000),(1387,70377133047837),(1388,1288077325875019802),(1389,14905496164052754554914),(1390,134703060787329),(1391,1053962173532463302),(1392,623987674079266907793443209364),(1393,1044962121035858055),(1394,133605361344712),(1395,15200693646216236204092),(1396,13466420430076284846086),(1397,2515308503280075497729613917339700),(1398,70370891874326),(1399,4722911454162376327200),(1400,12322888959833724805134),(1401,117660630130774),(1402,576491542320398358),(1403,14942425704639981224002),(1404,19940793260981850140194676532354359330),(1405,15053106169082238533698),(1406,1324114368828596230),(1407,113813010128967),(1408,1058466322915647623),(1409,8590688336),(1410,1040455772629491847),(1411,13208413754460270772294),(1412,139104396075209),(1413,1324114368224616471),(1414,8670956117324985655441),(1415,1044962122311319758),(1416,114363102445583),(1417,252569993078367505851036745734),(1418,1139544311555875029),(1419,1914089222441812010),(1420,1139544862251368668),(1421,1139547611231781084),(1422,1558296054712582203),(1423,1139547061408858332),(1424,136355079962836),(1425,9298276039463033012434),(1426,1058466873409659027),(1427,206716776947813),(1428,7302553858654636807934968194465862),(1429,1121530463808970936),(1430,138555110105268),(1431,1012721393541574235948188811274),(1432,1089999768255258790),(1433,16617114724944771795730637837180223498),(1434,70373106745400),(1435,23624032321),(1436,103375628089504463476916294),(1437,576496490189815840),(1438,123616539322239865447612450),(1439,576510785250131994),(1440,2535548816574497813501294384840738),(1441,6493974569610130817105),(1442,792729752825872427),(1443,145657470096019569166547312004427082432546),(1444,792729751214448679),(1445,134702188298408),(1446,9298280541963685781712),(1447,9335137998015349260457),(1448,4722929494952654798896),(1449,9335137972173134995613),(1450,837769592356388891),(1451,12175256455500821782571),(1452,792729752825061391),(1453,120960977158227),(1454,1139543212647948381),(1455,157240296472602),(1456,1085494517749383337),(1457,1693419987324641335),(1458,35738154893344),(1459,576496490458316832),(1460,69521130771167260804972683),(1461,579425459663930110651060019400),(1462,70730646931632093585334472),(1463,940873120095320660024565923891),(1464,13208332681419566997542),(1465,34758794281953104350101526),(1466,1139544860908806301),(1467,8929215044004330766538),(1468,9298240006267967594703),(1469,122406174399872410482499590),(1470,1139547610493149365),(1471,9150512902143969075257),(1472,819750800968704143),(1473,2028466291749552967052931537059858),(1474,9335169526511544615120),(1475,74960116241692341310070841),(1476,9335137998015014060238),(1477,2271889873848535090615370251567138),(1478,34760602292582301121044559),(1479,1139540462795194525),(1480,1080962878159519856),(1481,109416679050727388246532170),(1482,105563585773601),(1483,864776896603971648),(1484,1139547061341741270),(1485,10470162465),(1486,86447494099196842124509198),(1487,157234122432534),(1488,12886147105),(1489,76471642491624498616574016),(1490,9335169527061367455956),(1491,7121253957702868148336),(1492,7121289990348513452177),(1493,1540287703248683087),(1494,990912328638898323),(1496,7383693401798483610300883088785451),(1497,188030649032774),(1500,8966203116541158547657),(1502,931039717589282765553613455432),(1507,139103053611165),(1515,132506990485703),(1518,120960977158219),(1520,1085494518957547718),(1521,1085494518957662409),(1523,132505110683753),(1524,73148646153823890047664334),(1525,132506990485680),(1528,2039961),(1532,9335174031210750632136),(1533,1044962120432017577),(1534,70376328126496),(1537,121510733349021),(1539,70374918848544),(1545,2040023),(1546,12618090917005437362255),(1555,8892393620597372199057),(1556,1135039612953878729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6aa346c3a70d19 0x15540e84baf8872 0x2e765ce88b483a3 0x22d25d4c3091751) (w 0x122a5dac85d021e 0xda419341198232 0x3b6076855c864f 0x2eba245c5d3109d)) (q (w 0x12ec3b483ed07de 0x13fc48682b914e6 0x2ebe1f487b28ba7 0x1f6a5dbc1750a79) (w 0x1aa3c6c78d07e6 0x5ac56d406b83ea 0x2b6e1118ba683eb 0x24c22a5c6110a95))) (q (q (w 0x135c1ae49318c2e 0x29e60c48a7886bb 0x1e62336c4d90cd9 0x1864482479989b2) (w 0x2cd63108b34920b 0x29120bdc17b0a1d 0x184c501450f82de 0x69630981a49407)) (q (w 0x2b1a0d5cb270355 0x186c5774a458c32 0x2bbe3088b50958f 0x26fa392c2210e49) (w 0x5640d249bf8296 0x2d461888b52834b 0x10022fac6130be9 0x173c3024b538692)))) (q (q (q (w 0x2e9e32c88768b9f 0x3c008817309f5 0x941ac400b8016 0x109c244400f89ca) (w 0x2026177880886b3 0x15825ddc49b1165 0xc7c000456182ea 0x1014249895a977f)) (q (w 0x3f24adc491091e 0x21925e0c0c702c2 0x5545ca4b97972e 0x2f0e0aa8860972b) (w 0x3f25e2c4ad0919 0x5543f8403f807e 0x5fc00d8b7a9793 0x4c6135813096f7))) (q (q (w 0x1f7a135c2e30c65 0xc7c4144bcb895a 0x16603080589053 0x29e2030c2a51149) (w 0x22960e889f303ce 0x60c0bb89f3149d 0x15920bac17902ea 0x1ad44fb41838aae)) (q (w 0x79c0e84557921a 0x17fc30f41d193e6 0x17fe411886083cf 0x251a30fc9e507b1) (w 0xa94107494783ae 0x293e0b4805093ef 0x2f3602f80570c49 0x2f3e05d80bd0b49))))) (q (q (q (q (w 0x110203fc3fb00fd 0x33c5584441874e 0x2f4e2108a8297a3 0xeca0c0c1810ac1) (w 0x5e40c04561800e 0x2f562898b0e8303 0x20ba4eecb5b13b9 0x184446a49df93be)) (q (w 0x43c23f4b5b8c1e 0x2f6603a87a488ff 0x21aa5edc2e71431 0x5544324bdf82aa) (w 0x2fb623487c097cb 0x23b656680d711d9 0x1e0a5f7c3490961 0x25f9c3eb0d3a))) (q (q (w 0x63c1424bf58632 0x1aa42fa4bf7853e 0x111425845f58cc2 0x2ffe18f882e8963) (w 0x22ba600cba114e5 0x1ed2602c88907d2 0xa8c31547b58436 0x302e03e8bc89813)) (q (w 0x303630e862110d9 0x267c24988ff1801 0x24de49b886c9803 0x572600cbf51801) (w 0x2f1c4c6415d87d2 0x12c660084650962 0x1fb24c6c6f510b9 0x2110c221044e)))) (q (q (q (w 0x1b143a14c01863a 0x36606c89848d8b 0x1d0e4378319104d 0x2144c2890f0d) (w 0x260c22c49858422 0x22743f1883a981f 0x227618b80448fc7 0x2608c075027d)) (q (w 0x2efc4204c1783fe 0x55c475813c9833 0xea43594c1b8202 0x12fc1df85708d67) (w 0x30761f687150e96 0x307e1f28497097d 0x274a610c1010279 0x274a611c435015e))) (q (q (w 0x2ac221dc43b0146 0x265c25f49d38852 0x1cac0f78a90932f 0x3e4051813a83df) (w 0x186458140a381a2 0x2c0e0aa874281a3 0x50204fca33013d 0x24ac09f4c258cd2)) (q (w 0x1061c880409857 0x6640dc80c90695 0x2ada064c51b09e6 0x297228dc6630c6a) (w 0x2192616c38b070e 0x1b8c1e84c2f8052 0x30c660781408dc7 0x120a619c23712d5)))))) (q (q (q (q (q (w 0x29b42414c35881a 0x2ba6574855294db 0x207a04cc21b0131 0x304c4cf4c378c42) (w 0x1c04384ec9873 0x21a20e9c1d303aa 0x188443544ed8c42 0x21bc619882e9877)) (q (w 0x14745b64c338c42 0x2db632d8a910b06 0x2944265826f186d 0x30fe0878c32987b) (w 0x181c50384cb186d 0x8dc42b4c4194a2 0x3116310886e9887 0x26dc0fec1fd0001))) (q (q (w 0xe1c1a48c0d124a 0x267c4d08c3c988f 0xf540dc8c169343 0x26840e98c370af2) (w 0x30e42f482d704de 0x140c3028a4b0ab6 0x29444fe843f072e 0xe9c623834b088e)) (q (w 0x1b416c813c85af 0x292c16b857507be 0x294421f850301fe 0x311216bcc470696) (w 0x1cf429584c506c6 0x133c27682d70cc2 0xe9c1c983971876 0x14fc21f844713fa)))) (q (q (q (w 0x2944623834b1496 0x3644b142d7933e 0x267c5f88af305b2 0x140c07f82d7069a) (w 0x311c61c834b087e 0x10c206ccc0d14a2 0x27fc1e9843f15ca 0x29446238c3913fa)) (q (w 0x7ec59840d981b2 0x2cac4d088ef0196 0x7bc1a58447088a 0xf745b685130e76) (w 0x311c4cf80d91232 0x10ba0fdca511872 0x32c2d1898904d2 0x13c427c84d30372))) (q (q (w 0x305a0dccb2b0a26 0x13bc144800d03aa 0x167c4c4857905aa 0x29440658b1b0b46) (w 0x18840cd42d79656 0x294417f896f0d9e 0xa4c26e85d90ac6 0x156c4c4860a8337)) (q (w 0x1c0c351819b186e 0x324279812f031a 0xf5c16b84d3188a 0x144c59581b9069a) (w 0x3644b88c3915e6 0x111c528873b1466 0x292a064c9e5087e 0x11520cdca510ab6))))) (q (q (q (q (w 0x281c61b43979306 0x29442f4851f0aea 0xb6461f896e87ab 0x30dc1568001063a) (w 0x18141498af304de 0x3644b8819b07aa 0x7ec4f284471466 0x167c4cf8a511872)) (q (w 0x111c21f80c9099e 0x267c0fd89e50e76 0x30320cdcc0d14a2 0x2daa0fdca510e76) (w 0x311c0cd80d91872 0x4ac3e5426f83f6 0x2f343d78169028a 0x11ac1d9800700aa))) (q (q (w 0x9bc1f188e50892 0x3644328c3910c6 0x7ec623819b1462 0x181206cc621133e) (w 0xd2c2238b2b1342 0x267c60680c91462 0x32606c8c4714a2 0x1fc03580990001)) (q (w 0x21410d81fe80d7 0x1ac0008041004e 0x304c38981d31036 0x155418782ff17e2) (w 0x2b7430289a11656 0x2944620855b186e 0x267c0648c0d1436 0x3241fd8c0c804f)))) (q (q (q (w 0x1ae10d80008083 0x32402080270ce6 0x15843894027981a 0x10656f8c130ede) (w 0x1fe013862110c1 0x305429f84eb0dfd 0x2662628353171a 0x3260e381c515d1)) (q (w 0x303404c8c1315e5 0x1e2204cc07f133e 0x26462285bf06c6 0x2664cf8a5112e2) (w 0x2fc144838f0bd1 0x16fc4c8859f15ca 0x30cc080896481b3 0x12b4000821b05b2))) (q (q (w 0x30f45be8af30c0a 0xa4c0de8c371826 0x15f42c185e90ab6 0x13b461d809901b2) (w 0x267c60682c1099e 0x27f406a414594a2 0x2fa42fc814481ab 0xd241c7878108ca)) (q (w 0x133c04c80d901aa 0x267c0138a511876 0x1cec16084ed181a 0x25ba04ccc0d14a2) (w 0x204cc0991802 0xd2c1c384f903f2 0x6f461e8605088a 0x2c3c26985bf1582))))))) (q (q (q (q (q (q (w 0x144c54889551826 0x267c0138a510132 0x2f542764099981a 0x2bcc03f853f171a) (w 0x2a0c4b88c3b08c2 0x31140138a330e76 0x26f421f84470b3e 0x29444cf8c0d0132)) (q (w 0x294404c89bd1496 0xbc16b407f981a 0x133c54181b906e2 0x118421f873b09a6) (w 0x29444de807f088e 0xe2c519899f004e 0xe2c2008c0d0132 0xb42013c0270132))) (q (q (w 0x277a03fc1e503ba 0x2efc417409984e2 0x3664c28bea81ab 0x160a0a2c99d0799) (w 0x1554509419b8a3a 0x7ee2ad895683a7 0x2452137c9fd0c09 0x1d644bb42898aaa)) (q (w 0x124c25f42c18b26 0xbfe0a688ec85af 0x21821b8c35109c5 0x1a1c0e543d596fe) (w 0x76402783b70746 0xb4c167847f0906 0x1d743ad863b0a76 0x1162218c10f0b2e)))) (q (q (q (w 0x11441e844eb8e02 0x1162228c6e70282 0x50624181410792 0x2721e4c3fb0b01) (w 0x227201cc0810072 0x13b60aa8863062a 0x12f2277ca431531 0x300402244f18932)) (q (w 0x18444868ae6808b 0x137c1ef451f8a82 0x96431644df9252 0x15861f484c084b3) (w 0x15722bac58f0905 0x2e2a2aec1890b9a 0x9e412845798366 0x9e6373892e84a3))) (q (q (w 0xa2e27a828b07bd 0x1232277c39909dd 0x120a16dc59d05b6 0x2c1c434459d8732) (w 0x6c0e289d48bf3 0x2bb409e82d10092 0x2b54354892f0c72 0x11c00f862e8c23)) (q (w 0x20ea343c8e11026 0x1c4e421861713e2 0x27523b7c35315a1 0x6c400b81df04c2) (w 0x3ec19980a301f2 0xb9c3bd41b1827e 0x80c1038c0884c3 0x114a3bdc331065e))))) (q (q (q (q (w 0x25ec246478994aa 0x5243b348138912 0x6c60d8832e8ecf 0x3be07780f10db5) (w 0x115a40dc02715a9 0x211a44ec12f1132 0x1db2470c85b053a 0x215a476c8411606)) (q (w 0x26c2477c8af021e 0x25124abc1850ab6 0x25b44044963846e 0x2a9c4be89ba9013) (w 0xcf4295887e92cb 0xa7408a496f8672 0x21bc0138b0311b2 0x304c18f88410632))) (q (q (w 0x7a429a81d492e3 0x68c02cc1ff00b2 0xf7c2c1858106d2 0xfec10d836b07ba) (w 0xc7c18e897111a6 0x7a600081a3810a 0x2c0c30e83f3122d 0x2f6a0f4c1e90f42)) (q (w 0x2f1424688db0926 0x1f744f38405119a 0x3fc08088b108b2 0x210456c893301ca) (w 0xf7c1a68b03063e 0x1ef414d8b3486d7 0xb9c18f884108d2 0x1166413831910de)))) (q (q (q (w 0xf8c1f48a9111a5 0x1c5450b82010982 0x1dbc462890d0d6a 0x210422c88a301ca) (w 0x209c18c831f10de 0x10e42dc44599606 0x1de417382610be6 0x2c0c5394535921a)) (q (w 0x16e62498323004e 0x10141a68c0f0275 0x123c24483e101fe 0x27a41c5836a8fbb) (w 0x1de4495870111b2 0x18344978ac711b6 0x1f741d38a41121a 0x2c0c18f884101ca))) (q (q (w 0x42b18323004e 0x26d23eec5b910b2 0x209c18f884101ca 0x9c58187dd00da) (w 0xfa42b847dd8646 0x1d2c16f86070a7e 0x290448689a911b6 0x9c42c8b031126)) (q (w 0x1f742b8c5b90646 0x7a60f485708b73 0x30622b8c5b91146 0x7a449588a315b2) (w 0x15c4458810f0c1a 0xc8c01388591606 0x228c59b836a83d3 0xdca0d1c1a3010a)))))) (q (q (q (q (q (w 0x94c287862b052a 0x23b456c807700f2 0x2c0c40388bd1106 0x1a1c0bf436b9082) (w 0x201c45e8883052a 0x18ac1818af48ae3 0x15c419782e1058a 0x42c083848f0726)) (q (w 0x201c45e888301fe 0x1b9c48686b51606 0x15c61918027125e 0xb3c2dcc2e102fd) (w 0x38403b850f0c5e 0x24ac576813d01ba 0xc8c013860d0c76 0x15c424987c48d0f))) (q (q (w 0x224c343810f1162 0x1de449587010346 0x2434306892f0e2a 0x2c0c40388bd1106) (w 0xc7c4208323004e 0x82c10288270f42 0x68e42c81e90412 0xf741ef803500b1)) (q (w 0x86c04285770792 0x401ac3fb063e 0x4f202cc1a311a6 0xa6417181e984fe) (w 0x26a449580e1052a 0x9c30689b51676 0x10a4359427f8646 0x3fc37c82af070a)))) (q (q (q (w 0x24fc09e88a31162 0x26d449580cf01ca 0xc8c0138b030c1a 0xb3c170862a8793) (w 0x1ac22b8c1390606 0x15c45768af504a6 0x9c306863b0a1e 0xb8c4d445718646)) (q (w 0x1ad445385710406 0x1c41918027121a 0x22f444183c900de 0x4f21e4cb03100e) (w 0x26d449580e104a6 0x80c170862b0c1a 0x22f44418333065e 0x9c58188a7100e))) (q (q (w 0x80c0f446b18646 0x26d413f892b01c2 0x22f444182950c1a 0xc8c0138b03100e) (w 0x9c58188a70d62 0x1ddc18f88410646 0xc7c42083c900da 0xc8c01388590002)) (q (w 0x14f202cc0590f42 0x115a0e7c3ab039e 0x116446c41e981ca 0x155452543ab853a) (w 0x14541a243c98696 0xf242aa8bd71272 0xeba1a2c9f309a2 0x15544a784d103a6))))) (q (q (q (q (w 0x18fc45841d39272 0xb442ef810f0b4e 0x1ad435c86a711ee 0x74c46c829d065e) (w 0x20ac27e828905be 0xd140e181f71272 0x210419180271606 0xeac4dd41d3863e)) (q (w 0xc8c0138b030d6a 0x21040e988db121a 0x234c1918027063e 0x2a0a0e9c0011126) (w 0x228c08788b10836 0x22f4441836b0d0e 0x24ac4498b03100e 0xc8c013860d0d46))) (q (q (w 0x2f7445843459082 0xb44277852f01fe 0x18ec0ef81d703c6 0xdae56a873d0c1a) (w 0xa6403b80790ae1 0xcc4199827f05c6 0xc8c013890d0d6a 0x236423487bc84ff)) (q (w 0x24cc2f180d71146 0x22c40d981af11e2 0x10fc1b58a83068a 0x24343b488cd088a) (w 0xc8c013860d1256 0x2c0c449884104fe 0xd1644188bd100e 0x6bc14082c3065d)))) (q (q (q (w 0xdae1918027034e 0x9fc10083450e99 0x74c413831f1082 0x68c46980591126) (w 0x2c0c40388bd1106 0x27e202cc74310b2 0xfdc4f289fd1296 0x74e1d387108347)) (q (w 0x2d7a0e5c6850395 0x35c56943459256 0xebe1d388e68757 0xf2614d80d711e9) (w 0x116614d814d012d 0xe4607e83911461 0x1db2277c3e31381 0xb0231fc0e5181e))) (q (q (w 0x298422a42c1898a 0x1a164bb898114e6 0x22b2343cc2f10c5 0x19a449f46b18efa) (w 0x1ace5df88428cd3 0x1704595846b057d 0xafe0c281890e4a 0x11c2235cbbf1059)) (q (w 0x11c65958447136e 0x1c461bc837b0ad9 0xf7a392c8091559 0xb044374743810a) (w 0xb06013886b10d2 0x9be1a485cb04dd 0x22e5c21b0b05 0x224000474d8102)))))))) (q (q (q (q (q (q (q (w 0x171421085a28eef 0x1e865e28b948efb 0x88e11182b70669 0x9a2cfc5bf0b3d) (w 0x3dc5d047bd97ea 0x88e0b382228fbb 0x26ea3d4c6130f51 0x184c27848078c2a)) (q (w 0x158630e856089e3 0x3072404c9a51505 0x5341e448418c3a 0x18630d80608793) (w 0x29a42ccb691231 0x54c5f940a78c26 0x19d630c867490df 0x306a341c16d0d05))) (q (q (w 0x135c2bc48838292 0x224e30a89648af3 0x2b5a23cc14f08f1 0xcec61146138c26) (w 0x2276227889c9147 0x32208ac6210229 0x188453940c982da 0x155e30d85568c43)) (q (w 0x186e19180270661 0x22c609f865f0d6a 0x146201bc617006d 0x185413045198c1e) (w 0x183e30e8bfc84c3 0x157a0dcc9f90371 0x175215fc94f057e 0x17d44a0455f85da)))) (q (q (q (w 0x35c41b45d585ce 0x43c42545f58f6e 0x43c2ce46179112 0x54c1f58c068c3b) (w 0x23360aa8870918b 0x2352469c8e11059 0x236641f886d053a 0x2c6a470c60f11a9)) (q (w 0x201a476c0cb03e6 0x246645988f5853a 0x3024a0c499112d 0xbdc42e496581d2) (w 0x104a17bc9a70f92 0x250444444138b8e 0xb9c11b88da9283 0x20ea169c2d105a6))) (q (q (w 0x57425c48db81ca 0x36c3dc415d897a 0x25c65d584551076 0x21824bdc0e50dc9) (w 0x1aba4bec86d07d2 0xfa442b43ad875a 0x199c51185a28d5f 0x29ec1a5499d8b8e)) (q (w 0x1d464ce8751150e 0x114c12388fb11b5 0xf9c57d48fb88aa 0x18aa4cec4bd0982) (w 0x6bc2fb82dd03c6 0x1a0a198c331065e 0xb34026899f83ae 0xc7c41f404d859e))))) (q (q (q (q (w 0x2a644b083d09343 0x40c08787c8934b 0x283a081cab5109e 0xb9443049a78ab6) (w 0x18e422849b18f9e 0x21c456687be88a3 0xa6c43249bb804e 0x2d5441b49d58f6e)) (q (w 0x27c610a8b4e93bf 0x138a503c1490fb5 0x238444a400f801e 0x283e38a84bc91c3) (w 0x14aa31ec0090c79 0x13921dec3b5077a 0x66a0d4c1b50352 0x2f3a0cdc34b13ca))) (q (q (w 0x12bc2de41b5899a 0x28bc28581a08b7b 0x171c30284b1084e 0x13e44d781f9150e) (w 0x14545f189b7134e 0x686506834b06ca 0xd9642a84c510a5 0xd2a285c9011079)) (q (w 0x211a480c723185a 0x24ac47889a7863a 0x35c3ee80270c1a 0x44a509c7af105e) (w 0xa14553801d008e 0x1a8c493813b0146 0x17843b9892b0cae 0x255443985a90f52)))) (q (q (q (w 0x217c01384c107c6 0x28e06b87dd0fde 0x35c3518aa7134d 0x1e541e986888227) (w 0x25f40ad83a713ce 0x124c27e80a310da 0x130425e85e307c6 0x219408987210ee6)) (q (w 0x20bc43880271426 0x28e3d787dd0132 0x2089c37f0875 0x3ac3f840a38146) (w 0x1b9c1e8415b81d2 0x9c41189a48d13 0x1bbc08789a68ee7 0x204044879510c2))) (q (q (w 0x1ea60008865004e 0x295a3eec0271551 0x1d343ca4823884e 0x218403687dd07d6) (w 0x1b8c5d547dd8eee 0x2bc2371c6df074a 0x42c37183e504f2 0x20bc18d88470576)) (q (w 0x1fbc42f80270c7e 0xf444ca8a0e84f3 0x124424683930926 0x1f7407f8279080a) (w 0x54013852700da 0x2184434886308ea 0x20843d488230bfe 0xb63bb802d005e)))))) (q (q (q (q (q (w 0x3082017c3930ee5 0xb6213cc60d1256 0x1fc2016c02d0e9a 0x1dca371c057022e) (w 0xe4c50e886100da 0x1d3601686e30922 0x18fc16c807d0001 0x113c2ff80d500da)) (q (w 0x21c000407d89ba 0x10b43f8807d0ee7 0x113c016874d080a 0xed4578407d89ba) (w 0x2a5c33283a512c2 0x1b7c5ca81011842 0x30c406f80e30c62 0x11d43f7885f0202))) (q (q (w 0x2e5431f43a58f96 0xe94423831b105e 0x10143b988610bfe 0x1b4021805b0922) (w 0x1f426e844f0a4e 0x124401788608637 0xc6c3f8842d143a 0x1374227802d00da)) (q (w 0x211c0138278805f 0x4743e5806d172a 0x1f401780570fe2 0x1a8c306402f805a) (w 0x8b4072818d050e 0x28742d2882f09f6 0x1fc421681b50492 0xbc43484cd13de)))) (q (q (q (w 0xbe0168027089e 0x1fc405b81b50bcd 0xb426689ef0cf6 0x26d203ec02f10c6) (w 0x33c02d815b1742 0x9c03685e7144a 0x29a02dc02f10c6 0x27f4249887305de)) (q (w 0x169c6168923172a 0x2d442385a30e3e 0x1fc43e5811d0176 0xb402d80570dc6) (w 0x1f40178863084e 0xbe0428000805b 0x15e2df8bf113a1 0x16e1c189c50695))) (q (q (w 0x248a03ec49901a1 0x29c421081211806 0x43c24140a78692 0x22f453b889a8243) (w 0x56e26d84d51152 0x276a13cc25314d5 0x279456f402b8056 0x3c60788a3c85df)) (q (w 0x98218dc1cf0001 0xe0e5208c070ad2 0x1c0c4c386bf0bdd 0x20e44188610874b) (w 0x95c0b680a904f6 0x2443568aed040e 0x18541738a4116ce 0x11bc2fe85a284af))))) (q (q (q (q (w 0x6de0db84f2876b 0x1c3c5c08031055d 0x10ac23740318dfa 0x13ce2df859f0b42) (w 0x11fa27dc0d711e1 0x11bc098447f880a 0x13cc0654131849a 0xc14184801089e7)) (q (w 0x16861f18be68023 0x5b40b887e51001 0x14d63b285348b4b 0x14b440e875f0b16) (w 0x17ec39f854105d6 0xb9c28f860d0c76 0x14d63af85348bdf 0x201c35681350505))) (q (q (w 0x1a8c35f8295045e 0x1b3209ac2e70c1a 0x9841dd875f07de 0x193c2b745fd826a) (w 0x14b440e85ef0b16 0x17ec39f863705d6 0x147c21c860d0c76 0x150413083bb05ce)) (q (w 0xbac1be8b4685d7 0x2bbc2b782990776 0x1afc2fd8637065a 0xb9c28f84390c1a) (w 0x1b92175c54104c2 0x114c44a832d864e 0x1b9c29485890796 0x6c22b45298e02)))) (q (q (q (w 0xe8420a862f079e 0x165c5478477015e 0xdec28088c70a52 0x22fc442880b0d9a) (w 0x1cfc49787010dce 0x2d6c56a87570bf6 0xb9c28f84390ac6 0x216c0e3854104c2)) (q (w 0xd72057c6f70dbe 0x2bc1a082f9098a 0x9842fd873f0ad6 0x2d6c2a085350ebe) (w 0x8140bf885b0ac6 0x2be45f82091016 0x134c05785fd0e9d 0x14d42c382371412))) (q (q (w 0x221440582eb0bde 0x2d6c306863b117e 0xb9c28f84390ac6 0x216c467854104c2) (w 0x216c2b18b5b026a 0x4ec0388252815f 0x15a43964135827e 0xc7402c42618ace)) (q (w 0x74e0e9868c80b3 0x42457680ab0905 0xf32175c92f0a76 0x12341c98493132e) (w 0xb5c244435d8922 0x51432f83930e2a 0x5161ae80ff027a 0x27e202cc059104d))))))) (q (q (q (q (q (q (w 0x24e414442d783ce 0x103c06f814086bb 0x147c12f8b668283 0x2d9a12fc75f05e2) (w 0x15e2178c2f1053a 0x2bdc539437b86fa 0x18410183f102fe 0xfc648686b5057a)) (q (w 0x2bb45b382c515e9 0x2d9a23bc323004e 0x9e19180270bb6 0xc5e18b831f1029) (w 0x2a22280c1050f95 0x101424785298726 0x14d607f8bc5095a 0x147a2b3cbbf0131))) (q (q (w 0x1d8c3bf45ef8b52 0x82c0a88a408bf7 0x185634182d08bfb 0x1622bbc21b0aed) (w 0x125c3fc464f9042 0xf9425c4665892a 0x19ec02c468d892e 0x1e4403a88328cf7)) (q (w 0x1e8c03a88948dbf 0x1eec06d883e8dc7 0x186630c84c081b7 0xb3a387cbeb1229) (w 0x162174c2e90466 0x18f402c471f92b2 0x24dc50389a88c7b 0x1cb63de885710da)))) (q (q (q (w 0x1ab434f877916dd 0x15ca3a6c7bd121a 0x19b207ac7bd01ea 0x16a42d8457383c6) (w 0x5023a7c7bd081a 0x17e443641418212 0x1d7e5c183cc8bf3 0x6bc11b82950099)) (q (w 0xfac34e8c10809b 0x300c08c469d8f7a 0x264c02c41198752 0x109e21380588ec7) (w 0x162122c24500b1 0x171c02c45c98b92 0x168e2d180588b8f 0x134a266c4cd00b1))) (q (q (w 0x166402c44d38b0e 0xcce3de83328b33 0x12f2260c7bd0981 0x16fc02c44bd8f7a) (w 0x17162e280588b7f 0x178a2f0c7bd0bc1 0x1ef42ee45e38f7a 0x177e3de85de8bbb)) (q (w 0x16220ec41d00b1 0x109402c44218842 0x10b62168058884b 0x15b2215c42b00b1) (w 0x1ef42f8456d8f7a 0x17de3de85f68be3 0x17ca2b7c7bd0add 0x1ef425f45f38f7a))))) (q (q (q (q (w 0x12e63de84b8897f 0x162127c587049d 0x92c02c45c18b82 0xcbe3de832e8497) (w 0x1623bbc7bd1369 0x161c268477f944a 0x1ea62c38a0089a3 0x2a4a3eec7bd13ad)) (q (w 0x1ef453948158f7a 0x208652d8058903b 0x2ae2413cb2300b1 0x1ef437748638f7a) (w 0x226e3de8af48ddf 0x2afa45ecb1b00b1 0x1ef44b449158f7a 0x25a63de8ac892b3))) (q (q (w 0x1624bec5871749 0x2ee402c4987962a 0x23f647e80589327 0x244a486c7bd1219) (w 0x1ef45de49138f7a 0x18363de860c932b 0x2b524bbc7bd12ed 0x1ef449749978f7a)) (q (w 0x26963de8a98925f 0x1624a2c7bd1289 0x29ec02c49a794b2 0x12a625480589353) (w 0x2fa24dac7bd15d9 0x161c5bb49c58b0e 0x275e572805893a3 0x2c7a370c7bd0dc1)))) (q (q (q (w 0xd8c02c49db8b0e 0x27be545805886c7 0x16233fc67f00b1 0x1ef448b40938126) (w 0x1cc63988058922f 0x55a0d5c7bd0355 0x121c02c41578f7a 0x242e3de890a890f)) (q (w 0x1622d8c7bd0b61 0x298c02c49919322 0x283e54d80589403 0x29e2509c7bd180d) (w 0x237c02c4a1b8b0e 0x1136226805891bf 0x1622e8c5870ba1 0x170c02c4a239582))) (q (q (w 0x28965fc80588b87 0x162356c7bd0d59 0x179c02c4095812a 0x5f62c3817c8bcf) (w 0x162065c0cb00b1 0x121402c47278e4e 0x5ee3de817a890b 0x28823fbc7bd0fed)) (q (w 0x1ef45934a218f7a 0x26fe3de89be9487 0x242528c7bd167d 0x1ef445340918f7a) (w 0xd3e3de834e914f 0x287a23cc7bd08f1 0x1ef42e94a1f8f7a 0x295653e80588ba7)))))) (q (q (q (q (q (w 0x162490c7bd1241 0x161c45242498492 0x295e3de8ad2914b 0x1624adc7bd12b5) (w 0x2f3c02c417582ea 0xbfe3de82fe94b3 0x162437c7bd10dd 0xd6402c4a5b97a6)) (q (w 0x1a7e3de869e86b3 0x162530c7bd183d 0x1ef459d442f885e 0x6b60d6805894c7) (w 0x1d9a2cfc59f00b1 0x1ef444147678f7a 0x258e3de89629107 0xeaa308c7bd0c21))) (q (q (w 0x1ef41e443ab8f7a 0x6c63de81b08793 0x1dba3bdc7bd0ef5 0x1ef4298476f8f7a) (w 0xb6e16d80588a63 0x1a12535c7bd1585 0x1ef461246858f7a 0x29de3de8ad094e7)) (q (w 0xb0215fc2bf00b1 0x1ef438842c18b0e 0x1df63be80588e23 0x1622afc7bd0abd) (w 0x1ef455445098a12 0x23b6476805894f3 0x1620aec7bd02b9 0x161c16944138826)))) (q (q (q (w 0x19a63de866885a7 0x1624cec7bd1339 0x1d4402c43ad875a 0x29963de8a648ea3) (w 0x162198c7bd0661 0x68402c45d58baa 0x13ce27980588343 0x1622dec5bd00b1)) (q (w 0x6d402c405780ae 0x16e02d8058836b 0x162016c02d00b1 0x1ef41c143b5876a) (w 0x23163de88c48707 0xe920adc58702b5 0x29c02c43a58f7a 0x1664118058814f))) (q (q (w 0xbaa0a2c7bd0289 0x1ef42d742eb8f7a 0x97e3de825e8b0f 0xfc2178c7bd05e1) (w 0x1ef434643f18f7a 0x1a3653387948b5f 0xb8c16581d70c35 0xa6414a827b0c56)) (q (w 0x215a165c63b0d7e 0x13143f247bd926e 0xec621383b09047 0x24de4d284c5162d) (w 0x29a2533c2e70be5 0x1b44e74a7b89fe 0x7b61f781ec939f 0x29f641782370581))))) (q (q (q (q (w 0x2a2642b860f1095 0x2d92545c2371135 0x304c47f809902b2 0x20b43e382e50646) (w 0x281441741599802 0x20fa0acc159140b 0x10fc4e24a938c1e 0x162422949c59506)) (q (w 0x13f425185dd06f2 0x8040eb85830c66 0xe4c30d852f0a56 0x10fc30289ff05be) (w 0x1da41f18349088e 0x1cfc4978701121a 0x155c15182a5134a 0xa2c285452f8926))) (q (q (w 0xe4c1c389b70a56 0x14bc4e8834b1642 0x269435f873f138a 0x14fc41e84d30c1a) (w 0x20e442189db1732 0x56402288310fce 0x1f1c24d88370926 0x2fd441784c107c6)) (q (w 0x1e042858a108517 0x27441a583930332 0x142a297c4d3107a 0x14ac149820108e2) (w 0x14fc5b2861b0726 0x10fc52582df13fe 0x1cfc297834904de 0x20f448689a50d6a)))) (q (q (q (w 0x9be0ac890117e2 0x20bc13781591389 0x20fc145873b17ea 0x126c41b84c107c6) (w 0xad2137c4930f8e 0x14fc2b4860705be 0x274428583930a56 0x158c4f483490332)) (q (w 0x269439f84d3107a 0x18cc17982b48517 0x45415282a303da 0x128c480828b1086) (w 0x9bc2b083ef1066 0x20e42608bf5105e 0x124c0ac88310fce 0x1f1c24d8837093e))) (q (q (w 0x564486871482b3 0x20720acc7c70296 0x5660ac87c70296 0x21143e3814b0c25) (w 0x26044bb415982b2 0x2812145c02904df 0x124c40e42f382aa 0xcb2251c2f308e3)) (q (w 0x10d42d88aa50986 0x19ac31986d10d9a 0x20ec419861b05c6 0x20fc25d85610ad6) (w 0x20b441887e71072 0x1c0448687150d6a 0xdf440e83bb125e 0x210c2ed82a50546))))))))) (q (q (q (q (q (q (q (q (w 0x1b34135861a865b 0x20da297c3ef03da 0xb34087858b0a6a 0x14d60e282e30122) (w 0x22742b0c8ff0dc9 0x1b34253837908ea 0x14d433786330e1a 0x14bc41f89f9107a)) (q (w 0x169c2d585a9108a 0x177404c82a3054a 0x20c43f388390bc6 0x210c41681590246) (w 0x24bc38087690d6a 0x183431d89770eb2 0xeec19189a50e7e 0x243438a8907103a))) (q (q (w 0x2cf4531432382aa 0x9c2ed86cd05c6 0x142a013c5ab0b5a 0x211426e85b112aa) (w 0x1b3457d8995086a 0x20e433586330e6a 0x24343b488310fce 0x285430d452f8ac6)) (q (w 0xa94196852f05c6 0xdf401389130546 0xf8c1dd832309fa 0x28140aa8907103a) (w 0x210c48686b50e2a 0x20b441887e71072 0xffa013c4a31802 0xe2c2138a830e76)))) (q (q (q (w 0xcb605d85a28647 0x295a1ffc22d0b45 0x1832297c2f3044a 0xb7c1ae45359256) (w 0x162624c8a128ad7 0x199c30282d50499 0x27f42ad80d885ab 0x27944de840081b3)) (q (w 0x181c0f58beb0996 0x162e2ad84a901b2 0x15fa1fec3fd184d 0x179454046138bca) (w 0x181c0f5857f01b2 0x276a06cc55b01b2 0x286c0f5855b03ce 0x286a06cc58b01b2))) (q (q (w 0xd2c1c7858503d6 0x2a042ad8a33088a 0x17420f3c1890f52 0x1c3a0c4c1890602) (w 0xb6410fc55b043e 0x1f4441280008603 0x181c06c83010966 0x79c2ad86030b8a)) (q (w 0xc441858b9483cf 0x23c5ca41e783ce 0x14741fe430183ce 0xc445e381fa8623) (w 0x23c18082d90ab6 0x84455e41e783ce 0x2f82180c185129e 0x26145a8431197ae))))) (q (q (q (q (w 0x87e185821e87fb 0x1143e48a21109d 0xb945b2430b84ee 0x147643087cf1096) (w 0xcaa2c2c4fd0bc5 0x18cc3b0873904a2 0x94614a82990cde 0x159430987530b01)) (q (w 0x15962ad80010422 0xad44268201129d 0x140443245d196ca 0xa2414686068a03) (w 0x156c180898909a6 0xc0624984be851b 0x25742ef85a70c02 0xcbc35c86bd11ee))) (q (q (w 0x13f442d88d3108e 0x257425f45e58afe 0x41410946138d7a 0xcbc43287cb097e) (w 0x41445942138c26 0x2824280884d053a 0x84c25f87210c76 0xf8c2f2849304ee)) (q (w 0x286c16f81eb0996 0x3641fe828d0312 0x156c0f3821f0aca 0x23e4197410584ee) (w 0x4144ed41898bbe 0x156c13b8565051a 0x622082c3fd01b2 0x2eec2e84189853a)))) (q (q (q (w 0x9dc5098b970312 0x87c1fe81e701b2 0x16041f1857f09fa 0x237a109c55b12ae) (w 0x23b4519855b0996 0x4164c281050426 0x16041f181e7122d 0x169c2ad80d303d6)) (q (w 0x112c25940d3820a 0x34c16f86070c06 0x34e2ad80d907fa 0xa02082c3ed0971) (w 0x20da0f3c2831616 0x19ca0f5c82d0cd2 0x84e5ca8b9b0452 0xb641a5806b136d))) (q (q (w 0x84e10984af17ea 0x87e00387090d01 0x4fa146c3870d85 0x2dc1da4397872e) (w 0x14fc2d182fd0c06 0x13fc48482430b4e 0x20ec38988330132 0x20fc02d890111fe)) (q (w 0x27f42138aa31612 0x124c25e871911ee 0x179a121c84305e6 0x19fc33d8a59016e) (w 0x19d418a809885fb 0xbcc47f8c131086 0x133c17e8a0f0b4e 0xc56213848d0926)))))) (q (q (q (q (q (w 0xbf433d82db141d 0x1c841a28aa285b7 0x124c21382f3097a 0x13dc1218314868b) (w 0x179c04a8a2f0066 0x109c4d38c13104e 0x47c10f83148067 0x109c01987e9063a)) (q (w 0x269c17e867b0496 0xcc07f83448067 0x148c41f403385b6 0x304c43183e307d2) (w 0xdbc41984cf0a66 0x117c51e834d06ce 0xe4c019842705e6 0xbcc4da403386b2))) (q (q (w 0x123407f8033019e 0xe1c51c4033884e 0x2d405d845f0b46 0x123402f80330fd2) (w 0xffa019c42706b2 0x128c019411f8b4e 0x2ce44c1813c8067 0xaec31886f100ee)) (q (w 0x37c07186cd0ff2 0x12a4188834a843f 0x121a121c4cd0aaa 0x87a125c3c10066) (w 0x210c48b8a4507ca 0xbcc41887e71072 0x2574019804508ea 0x10d45d5421f925e)))) (q (q (q (w 0x114179821f097a 0x24bc4ae87010066 0x92c41d822517e2 0x289210fc82d0066) (w 0x183a125c5551612 0x11bc30542db85e6 0xb6e16d883e8623 0x2d2c00481cd0d01)) (q (w 0x10844d48a550b86 0x6ec16d85150696 0x20ec266864f11fa 0x11410f834d06a6) (w 0x25545f741bb8066 0x245a10fca331462 0xc5617982db87c6 0xc540418bad0fd1))) (q (q (w 0x46448b83f30f22 0x124c0ac834b087e 0xe8208cc2f3103a 0x142c49b852b038e) (w 0x46c41681191076 0x11d40ac834b087e 0x124c480883d0a82 0x1fe436c89970e7a)) (q (w 0x20741dd849d07de 0x20e41e082f3122e 0x2d5c29541199062 0x20f441d850b126e) (w 0x1fe441f86d90a82 0xd241bb819911d2 0x20cc2f588311072 0x1fe21a2c4d3107a))))) (q (q (q (q (w 0x138c1a8835704f2 0x13f4289898b0a16 0x20fc08d882d1542 0xd141a58119087e) (w 0x1f9c41c88331202 0x124c18a81591062 0x25dc51389170776 0x24bc31c89970e7a)) (q (w 0x2fc43d58c13008a 0x20dc40e849d0bd6 0x1dba08cc2f30dea 0x11408dc83b044a) (w 0xa4c531882e84f3 0x2a4459582010452 0xc541a5844704f2 0xfa441f8bf11826))) (q (q (w 0x245c08c83eb0f22 0x1ed4408422985e6 0x20fc3c882290236 0x245c08c83e907d6) (w 0x2fc4609804505e6 0x3054204870a8233 0x20c441c883b12e2 0x20fc39d84d317aa)) (q (w 0x48c1e083e907ce 0x1145f883bb02b2 0x2caa08dc8451826 0xccc19482930b9a) (w 0x134c10081b7083e 0x2a440f78513105e 0x1ad418a808f0e76 0xbcc08c8845121a)))) (q (q (q (w 0x134c0cc89e8811f 0x240423c8836836f 0x124c04781b70453 0x2fc43d58c13008a) (w 0x46408d8833108a 0x207448b89771302 0x8a4022408f85e6 0x20cc5f887ab1826)) (q (w 0x25dc4c081190236 0x6de179881d122e 0x16c2020c4750081 0x17ea114c4090872) (w 0x8a438586cb081a 0x20e41f781b70a16 0xeec0ac81231062 0x1d641798917103a))) (q (q (w 0x304c02285d912ee 0xdc20dbc08f0232 0x8a4385827986fa 0x20fc39d80410a16) (w 0x20cc047883b036e 0x11408c88450236 0x48c41888391826 0x20741dd831502b2)) (q (w 0x289c4c082f3122e 0x1034552404192ee 0x9e0208026811f 0x20ca020c269049d) (w 0x25da08cc2f31526 0x26644cb411b8eb2 0xaac555800a82b3 0xa74197400b855a))))))) (q (q (q (q (q (q (w 0x131c362854e836f 0xbdc51688728453 0x28644c7899684d3 0x6dc4af84bc8557) (w 0xc5628385de855b 0x29b2194c29d0229 0x4aa1a2c8f1021e 0x24ba02fc05500be)) (q (w 0xbdc423412b89d6 0xc74424426984d2 0xd5e1c983e085ef 0x9321acc29d08ed) (w 0x118c492424d8cce 0x10e457c436788ba 0x147c1558b65056a 0x1d9c4758aac8557))) (q (q (w 0x1c7a0a4c14901ca 0x44c07d4371880a 0xf3a089c3bb01f2 0x3945d343878ebe) (w 0x11ec4b743b590ee 0x265c373873d0796 0x149c19c8337125e 0x24bc03a8688879f)) (q (w 0x86c3cb8339066e 0xf3e43a8001079e 0x1d6c38080e50cb1 0xcec19e82370b2e) (w 0x2b64162832e87fb 0xffe42f837302aa 0x111c22ecc290695 0x22142898b2b1446)))) (q (q (q (w 0x1a8c1ff8293053a 0x196438186bf1256 0x217c29383fd01ca 0xffe600884917ea) (w 0x15e447b85e31109 0x8bc10186631826 0x11641e489270f2e 0xcfc3f9806d010a)) (q (w 0xa6c00084dd0ac6 0xffc43b88ff0f62 0x217c1e78c011092 0x7c43e6433f97ea) (w 0x24540b480ff0202 0x111422483e307f6 0x116c49283df0a9a 0xd1443c8369067e))) (q (q (w 0x53419d833901ae 0xffc43b88ff0f62 0x217c1e78c011092 0x45c096416997ea) (w 0x2ab417b412d9806 0x39432c87031256 0x80c14a861483e3 0x55c453876705ca)) (q (w 0xc6435486b510be 0x40461086610cbe 0x1d40a3831d1092 0x2952001c00310f6) (w 0x62420d85a70b52 0x221427e89e1110e 0x21fc54885830cb6 0x118c4de414782d2))))) (q (q (q (q (w 0xb9417f87b1028e 0x86c0a5831910be 0x1f3418e88490202 0x21e424d869e828f) (w 0xc744248101028e 0x1f3400187970676 0x52c0f8887702d2 0xd8c1a540038f9a)) (q (w 0x217a0a3c4cd1326 0x13450b41578632 0x217c0f8c2e7100e 0x1d7435f863b0632) (w 0xcf40a382370b2e 0xc74424833b10f6 0x10020a3c16910fe 0x1cac10d81f9051a))) (q (q (w 0x15aa19fc555129e 0xa7419981b70402 0x2f1c0348188868b 0xd7449c84fd05be) (w 0x1d8a034c5550afe 0x270c03481f713f6 0xcfc44283450d6a 0x221c2aa831910be)) (q (w 0xcf418e8849028e 0xf040b4887f0676 0x5540ab40038006 0xcec19e89fa80d3) (w 0x22120c4c849028f 0x217c4de88f51522 0x90c18c8821110e 0x24cc43c8189099a)))) (q (q (q (w 0x86c07f831d1092 0x24ac3ab879715b2 0x1c0c37d80750d7e 0x21dc07286590c7e) (w 0xcec19b80690006 0x187a001c16910fe 0x21e41b483a70e46 0x8dc1fe843110ee)) (q (w 0x21fc19d833d00b6 0xbdc001887502d2 0xcec19c81208007 0xe001881680d3) (w 0xe9c4918a351805 0x24cc43c4121884e 0x3fc18e8a711092 0xcdc31f813b00da))) (q (q (w 0x27920b4c0e50676 0xe9c4f38625014e 0xc74424806910f2 0x2140a987968313) (w 0x24ac4cc81690312 0x3945d387030df6 0x1e5a0b4c8770006 0xf8c27e81898b96)) (q (w 0xf441e584e300ea 0x2e9c37f8961123a 0xcf419c833701ca 0x21d4001887d10ee) (w 0xf8c0c4416982d2 0x21d41e883cb00ea 0x1d9c43c87cd0242 0x183429d86bf00d2)))))) (q (q (q (q (q (w 0xcdc4d28961125e 0x212418c885f0672 0x48627e8169063a 0x138c0b4c91d1349) (w 0x21f419e83370242 0x46c0a341218006 0x48617b81210237 0x205a08dc11b1091)) (q (w 0xc7440b41218242 0x6262e0834a828f 0x13a413e8469174d 0x22143d88977144e) (w 0xcf419b829d0536 0x55c121c00310fa 0x48640b812104de 0x138c1e585a10a55))) (q (q (w 0x269451389610e7e 0xcf419c833712ee 0x48443f800310fa 0x90c0af833282af) (w 0x80430686bf1302 0x15f41fd87970afe 0x25dc51384e309fa 0x1cfc295853f066e)) (q (w 0x48443f833d134a 0x21d419c800310fa 0x86442f415782ae 0x13f429f857f02ae) (w 0x289c39f84e30a56 0xce419b8977134a 0x21f4090887f067a 0x217a001c8170006)))) (q (q (q (w 0x564034412182aa 0x1a20acc87902af 0xbf40ac415f8a76 0x9dc267831d1092) (w 0x240443c4159902e 0x5640a3884902ae 0x21dc072812a82af 0x55e19d833702ae)) (q (w 0x55c08dc1470235 0xcdc4e689a482af 0x22040ab88750672 0xb7c5c741578006) (w 0x5543b381b70f9a 0x205c18c885f053a 0xad42b48a1282b3 0x22f416f84930242))) (q (q (w 0x217c0ac888511be 0x1cfc4b783190a7e 0x212430689a50d7e 0xc4408817028e) (w 0x24bc0af88488243 0xbf41da4147863a 0x14ec380806910f2 0xc7442484cd125e)) (q (w 0x9dc40b81570236 0x4840a3887880d3 0x269439f8a8f110e 0xce408d806910fe) (w 0x205c0018881067a 0xc18f88308007 0x2abc2464003902e 0x46e0ce800080d3))))) (q (q (q (q (w 0x4f2090c4250a11 0x14c20a3c077021a 0x16020abc5270eaa 0x12bc3044159937a) (w 0x23ac197415f888e 0x54453142198276 0x23ac19941518416 0x16b42bc420b827a)) (q (w 0x28fa121c5e30bc2 0x106c4ff426f8836 0x261c1a5427d8696 0xcbe1d3877e85ef) (w 0x115219bca7f0275 0xd8c0d643399146 0x125c24a8aea835b 0x25a4022433b8006))) (q (q (w 0x215a19ec34d06d2 0x21b441f88d511ea 0x33c148433f91ae 0x12041f183da86c7) (w 0xf2628285dc876b 0x5ac0b88b710ffd 0x51c181866482e3 0x245c40e863907ce)) (q (w 0x2cca1e5c003125e 0xe3c08843cf8006 0xe3e1d98a288223 0x21b21e8c469064d) (w 0x2efc41f43db842e 0x21b43de8b6487fb 0x6bc5bd8c2087ff 0x1cb431c823303ae)))) (q (q (q (w 0x26d4356809107fe 0x215c45d8803125e 0x21b450387bd0fb6 0x240426744018006) (w 0x2ec05a867b0c7a 0x109607289b48837 0x1ab2218c14b0fb5 0x215c4da83ff04f6)) (q (w 0xc7c41f83ff8f7a 0x47407f8bf50002 0x1be208ec1170862 0x53c33a40ef81de) (w 0x124c23288d50542 0x168c2d3844b0696 0x179c07480b70f76 0x111e216811d091a))) (q (q (w 0x228408e80db0d09 0x11265f8883f088e 0x11240a78bf10f75 0x2e44033809e8893) (w 0x59415882b715b6 0x11be59685a288b3 0xc1419a82170001 0x11641c880b708de)) (q (w 0x5960b280c7007a 0x85e072814f0d09 0x5943cf81530d09 0x2f1460182170f76) (w 0x394216811d091a 0x2ab20b2c4471142 0x5943ed843114ca 0x10b408e848d0926)))))))) (q (q (q (q (q (q (q (w 0x111c45080e510ae 0xb9c5e288d682cb 0x21b40aa82ad0f7a 0x474246849302ca) (w 0x59646a8857085a 0xcfc1568bc50f79 0x1c8435f883f10da 0x592182c8d5097a)) (q (w 0x30045df883f0892 0x29dc1e3891682cb 0x124c437433f8eee 0x1e7c448878f091a) (w 0x80c1038b40888f 0xb9c458834f0d3a 0x235c43680e500ea 0x50c2238bc502c6))) (q (q (w 0x200c004879f007e 0x224442b811d1176 0x1f6a1a7c003107e 0x111e0a181610e4a) (w 0x11263ed84310e49 0x111c07e803d025a 0x342dd80b3045a 0x59c18240fd8012)) (q (w 0x11b421884930722 0x235c2818bc5091a 0x4741a780e501fa 0x2400685bb0166) (w 0x10441f8857017e 0x93c1338255030e 0x3f64508bbf02ca 0x12344ae849302b9)))) (q (q (q (w 0x21b414d82830d42 0x20fc06d80010632 0x224405f822d023a 0xc7c07e87bb1142) (w 0x16ec37c40db8002 0x47405f8009001a 0x47437c80da81fb 0x2fc004800d0b76)) (q (w 0x7d40c8862e81b7 0xc0728373050e 0x42c989a1025b 0x71c0e287570c6a) (w 0x1fdc262899712ee 0x8b440180a11186 0x59450e88cb10ae 0x2fc24883931142))) (q (q (w 0xc1c3de415d823a 0x58c1c84167978a 0x7d645082170f76 0x66443681550609) (w 0x215c2248c0303ea 0x20fc072848d0926 0x8620fac8a1177e 0x1e843c7886d11b2)) (q (w 0x2f142ae830702ce 0x99c07281f511ae 0x2efc41f8041049e 0x16ec059822d02ba) (w 0x28742698009001a 0x59405f811d01b6 0x1002020c0fd1142 0x13d446140b38f1e))))) (q (q (q (q (w 0xf7c262818d071a 0x18d41a68597050e 0x265c4bb812b0eae 0x10a4450840501ca) (w 0x47453884d31196 0x108c1a589a102ca 0x8dc18e8856817f 0x2fc18f883f01b7)) (q (w 0x59207ec16500da 0x2fe4d080bf01b6 0x1e7c07e81530eed 0x20fc07280bf010a) (w 0x421488a1063e 0x36e3548996817f 0xa1c00e81550eed 0x18ac12989770c6a))) (q (q (w 0x22ec4018299052a 0x2a2c001885710da 0x287446581c5046e 0x36c16782cd10ae) (w 0xb9c0b28237019e 0x2fc5e288d710da 0x224a06dc857023a 0x93a07ec0d7029a)) (q (w 0x1060b2804104da 0x31c3dd829b01f9 0x59443680db0182 0x235c13b804110ae) (w 0xc6408e80bf178a 0xc6405940bf8002 0x40b280a1017e 0x2fe000831d07fa)))) (q (q (q (w 0x1066008bbf0081 0x3060aa8bf510d9 0x39405f8891067e 0x25b440640db9142) (w 0xac45c840fd973e 0x36c1fe412b856e 0x47400680ee81b7 0x1c1a077c0db0852)) (q (w 0x1f6c15088d508ca 0x1eec06b8acb1136 0x20fc11b892f0c72 0x31c5fa80b2829b) (w 0x284077814d12ca 0x5946008857023a 0x10606d84290082 0x28649786e7070d))) (q (q (w 0x2ce42b88ef16e5 0x36e1cc8bb10fc9 0xb3c123822d06e1 0x32c5ba82df10ae) (w 0x24b424c88d70b7e 0x198435488af0926 0x1c5425e86631302 0x3be4508ad90cbe)) (q (w 0x2efc41f80410182 0x2e405b846e8183 0x88c01d830d1782 0xc34028403b830e) (w 0x12f4278849311ae 0x54c56c865f0e2a 0x14651087db0f3e 0x2b8405a8a3b1781)))))) (q (q (q (q (q (w 0x91413a85c70b92 0x14401d80111722 0x28843ed8163018e 0x20fc02088af0182) (w 0x70201dc8a1177e 0xc2401f8335016a 0x2401d81851752 0x28843ed8163018e)) (q (w 0x2efc41f8041115e 0x96c19d403b9142 0x1c542f084bd09e2 0x198c32f837911ee) (w 0x2b64562891512d6 0x2f1c2eb403f81ca 0x27c2d1803d0896 0x4cc09480bb017a))) (q (q (w 0x54c3cf821d00ce 0xac40958011007e 0x58c01d8293056e 0x1f6c06388d51176) (w 0x10445780c11442 0x464508bbf107e 0x21b446c8155007d 0xee46a883f1176)) (q (w 0x1eec0a782a1007d 0x30446a803b0022 0x10445788bb1142 0xcea008cbbf107e) (w 0x12f4278825b06fa 0x23dc38a85e10bc6 0x245455d86630cbe 0x1bc1fa40518276)))) (q (q (q (w 0x1b1c18186ed028e 0x19e00184950cca 0x35c04fc8ff0f75 0x10445788d500a2) (w 0x445df883f1176 0x2d4150809e816b 0x2efc46a8011107e 0x1eec47f8010813f)) (q (w 0x21b204fc09f029e 0x32c16f830d05fe 0x12f4278849311ae 0x26fc32f87db0e2a) (w 0x2d60a780d70276 0x2d605a84690f75 0x2efc41f8011013e 0x18a2008c041115e))) (q (q (w 0xc002409f8006 0x2de001862e800b 0x2cba05cc0030c61 0xc38540bb8006) (w 0x30600186c6817b 0x1b2a063c003068d 0xc3fc411d8006 0x4ae00186cc8253)) (q (w 0x188a099c0030ce1 0xc313414d8006 0x576001831282a7 0xaea0b1c003033d) (w 0xc0d541658006 0x616001877482cf 0x2bea0c3c00315ed 0xc181419f8006))))) (q (q (q (q (w 0x706001850e8357 0x20120fac00304a5 0xc4bf42178006 0x88e00185d2843b) (w 0x10ea064c0030191 0xc308422d8006 0x94e0018570849f 0x9fa0d8c0030361)) (q (w 0xc32242558006 0x7b600181ec84db 0x4d213ac0031339 0xc1f841358006) (w 0xac6001866484ff 0x12f2001c0030225 0x194c38a80f9024a 0xbfc48f86630cbe))) (q (q (w 0x44e0aa829b01ae 0x2ac421587730db5 0x21c36d41258522 0x244c08f889a856f) (w 0xd618e8034823f 0x2420a5c14b14d5 0x287c41742bb8202 0x28cc40442cf908e)) (q (w 0xf74473834b087e 0x21e48083a9010e 0x21ac42a88f5119d 0x2181c8d1107a) (w 0x2c945db4087810e 0xf4c0438179010e 0x98c0ef8578860b 0x248459a8a6307ce)))) (q (q (q (w 0x98e0aa89171226 0xc1e422829d101e 0x4a2184c4270919 0x1f7411c830d829a) (w 0x23fc3e042398506 0x5a60b48a688627 0xc661bc83bb1145 0xa742f0858d0505)) (q (w 0xcd65df8844863b 0x298c17a82a50c55 0x243435a82bd056a 0xd1e1ce850c8677) (w 0x16dc061823104c9 0x4cc33582e10546 0x30e0c9867902a6 0xb840c9c1ab0c55))) (q (q (w 0x8c640188bb10ae 0x26d2132c15510d9 0x186a13dc6ad04f6 0x1ef43c78a07024e) (w 0x942093c85710da 0x1314171891d0eb2 0xad44d2897714c6 0x22ec4658ac71482)) (q (w 0x35c059434f9006 0xa44372429b8536 0x2cc4b580cf06e3 0xe1e4778857046e) (w 0x19a417180490d05 0xa6411b86ad12c6 0x11a4372438d852a 0x94a1cecad90723))))))) (q (q (q (q (q (w 0x1ad435181c706d6 0x243430689630cd2 0x22ec461834f0753 0x9521a7c8cb1006) (w 0xd3c1e888910752 0x134c46588031176 0xea41718b648753 0x38414d87bb115e)) (q (w 0x23bc4b586e50166 0x215a059c857046e 0xe721d4c8ef143e 0x168a1cec8ef0a6a) (w 0x26643c3849308fe 0x4439380cb0b7e 0x1eec27d829b0cc2 0x1ef417388d7073a))) (q (q (w 0x23bc13b885710da 0x8b214dc2df115e 0x13041bf8017092e 0x257407d80f9097a) (w 0x2aec02386a10caa 0x35c0a780970506 0x5c0868002812f 0x4ec49384bd0982)) (q (w 0x195431c895d01f6 0x2562001c0d7029e 0x90408684970b1a 0x1934347814d018e) (w 0x29421e80c50c96 0x3ec07c83810032 0x85a00bc25b029e 0x7424b837d0472)))) (q (q (q (w 0x249c25e84c1021a 0x195c32f87210276 0xa1412d80170ca2 0x1dc4350891b0bc6) (w 0x53c06b80970006 0x1bc03b83f48007 0xac4099814d0dd6 0x18aa00bc495092e)) (q (w 0xe9c1824019829a 0x86c1ed40979602 0x2060408c0a814b 0x21ca062c155108d) (w 0x2efc17940c782aa 0xe40328bc881f3 0x2e545d081430136 0xb644de82d90102))) (q (q (w 0xd4c344892e8073 0x206621883e80cb 0x8dc15080d71575 0x28244a881b68137) (w 0x29140d582b081f7 0x230431c895d028e 0x177a099c499101e 0x2f1c2e7413b8af2)) (q (w 0x124c2ab414f861e 0xf341db8a12845b 0x8e649786e707ca 0x90609e80790815) (w 0x96e432810f108d 0x26d409e80670481 0x39e0a980e680cf 0x51c49f88f100f2))))) (q (q (q (w 0xa0e24c85188483 0xf941f383e900cd 0x19e497853b0c72 0xb8417181a7041d) (w 0xa860db8ac71292 0xa4201cc21b0071 0x61c0bf436786ce 0xcb6215832c86ff)) (q (w 0xe065fa88ff1741 0xd2a01cc0390001 0x2bc46e439d94be 0xb3e18b82ce815f) (w 0x4aa1dbc0350001 0x116c22f43cd8c66 0x12dc0ef85f687a3 0x4742b6856f02fe))) (w 0x4762d9854b02c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(1,2454419177554911668129779247448089),(2,1805962143481282566),(5,75264155630656302309892268),(7,59485062437019639940397353020015870024),(8,1080944732324888602),(9,1116972981198831736),(11,18611220412233540745869475321038888966),(12,247603725516224686323537100806),(17,37783396492972694723559456),(19,12214755382),(20,1540294300586926102),(21,114363102060679),(22,8670956108524597166144),(23,13892722831),(24,69823804979453883109982376),(25,986406528108871734),(26,132505044115601),(27,66528037625912),(28,8892285512211921772577),(29,5030631850959625717487836840255514),(31,2454453842597312377631396510040090),(32,131956093378672),(34,14362787926),(38,52174531574135881825911143057186021425),(40,2454453842597312238019256762187798),(43,9335174019114646044786),(44,986406525491798130),(45,15772475506),(47,8117481711128026448011),(48,11806461178465904492561),(50,463918595677175822),(51,2332724719933850299396277808660506),(52,544759813907219026735128592522),(53,16174686353),(57,1139543211507310793),(62,68727597654096),(63,1414190210337841178),(64,8855274924974552252467),(65,1040445877024596103),(67,14698537099),(71,846849518568709254457546358856),(72,32989308600346),(73,9187577556224219463794),(74,1049459124130234482),(75,1058466873409667279),(76,1116998272919207993),(77,36574249060222102464053273),(79,1787947744971800582),(80,2028466291749552971558727704526862),(81,74962071650612846535794752),(82,797233351043711040),(83,581898015011997952937150177394),(87,623996741834561727563032961079),(89,39881586497192807100286871427202080800),(90,616566683045909678281632178202),(91,1823976541990764550),(92,1841990940500246534),(93,123623216985037856403734538),(94,307039356319764441765379637276),(95,1080984320984899696),(96,1787984033285242952),(97,312047499297970129331924029042210458677167662586478598),(98,105565598990369),(99,138551351017505),(100,2515296122368783587787465577086982),(101,1139547609687883890),(104,8120926288),(105,139104395567159),(106,12885426230),(108,139104395944109),(109,7383693401798483610300884095459404),(115,212942008510136900825406062598),(118,9335151511563211866289),(119,5050914268422475807027588722065434),(120,968389382498607239),(122,62129386946608),(124,442401),(125,299616248522722925113529073690),(126,292766414727782422),(129,119859250954267),(130,193521630543949),(136,127008023060646),(137,292764214295216153),(138,544997681681334304),(140,131955221250102),(141,15503515783),(142,34714767393886764349222765445323781439835557085217),(143,7748177509188844838934),(144,1121520566324584562),(146,594281042256097556076757401712),(147,594269254159215454343223762992),(148,1747451636638908488),(149,1837523629186318408),(150,51509958133631061579194132508990128138),(151,1540294300586926150),(152,544749839051600474697813344396),(153,8701777678319803991143162963034135),(154,117578587760863920963895313),(157,511804786775564539324151757568452537450530),(160,104584702257691367991533587),(162,8080619704192298385422),(163,1288079526508888075),(164,3210026235240592629789),(165,745501),(166,1751918947952836614),(167,139101644169373),(168,62126769504273),(169,1769933346462318598),(171,69520318695538267999698986),(172,1085497266796888209),(173,1666451723256750181),(174,1824007879146037254),(175,1139540462392541341),(178,1842004685469474822),(179,930968390707639553604031447112),(180,517972787999858726),(184,1612415116274950179),(185,91819019944070),(186,74962293205176722878677106),(187,98416089710726),(188,124804368777350),(189,111234457600773039487164461),(190,138554908246131),(191,14905419600110310195234),(192,9298240006262598221958),(193,9150670557278186627245),(194,299613227610234533879222730786),(195,1824026575273435208),(196,136905640968306),(197,118211728761031),(201,247604632505755320172889169930),(202,1324114368224616454),(204,1121523315976560841),(205,1121528812595175600),(207,1837537374155546696),(208,76473450461718548955234418),(209,9335137998014544224463),(210,68723839270941),(212,1612345298024603689),(213,1751930493898776586),(214,9335174021863693795442),(216,435608955238972840653011360589239271211018),(218,1058472916428152946),(219,11806461178467179749408),(220,42041886290876859221802490538449584326),(221,581898014015761143379503005719),(223,14430044313),(224,247605841542286926641138581510),(228,1751932143837470730),(229,1819512526527094794),(230,1085496717980590253),(231,1058470171138973835),(232,76473450479738993235148974),(233,8670987648569691291822),(234,1053944578930204810),(240,1080977723579564174),(243,93702598165047054264844328),(244,188022327394359),(245,8043618185727237685262),(246,279804675123404139547209375778),(247,1121528813870252205),(248,53175488817531951890484530488921219104),(250,1751932692922064902),(253,1139543211641249949),(254,1450127),(261,2398328957551801221134),(263,277328793864097631546246447120),(265,139104395960353),(267,34456525915544701768908806),(268,2398346976348357214230),(270,222853085496281288740656267279),(271,1085496718383620314),(272,8892168412026620747834),(273,37481165033591828967620640),(274,117659959230487),(276,33853944816855327812714540),(278,9334597487983598174240),(280,39880612679051971493057484462653366282),(284,43435876941838),(286,11289668611578937106450),(287,8634116677871190270033),(288,47521746761534239977301491585189609490),(289,62476170258213150600646983293805625378),(290,99517816004722),(291,188022327492663),(292,1017933924591100018),(293,9335174030111171895410),(294,9335043395481851289746),(295,17780452833154253255857309269333590034),(296,276899572657911084732245871725231149004965029429477410),(297,136123747942639491146247041674997001175046),(298,247611886540355916106073128992),(299,450647957179637375412354629649),(300,2312442301262406305528384630046738),(301,981890284365807643),(303,67959316865511071794822338479277752352),(304,4464634545524208705568),(305,36574138573425640538046498),(306,131954281152545),(308,1135012671697158205),(309,1012665177679282912195445588002),(310,23575307942155871548686342),(311,120410953392282),(312,1116992773347090489),(314,15054128499942016802848),(316,13208332681419567013961),(317,2213875032562933694490),(318,1139531116678037704),(319,2535600812172100020686518409756689),(321,563016481593196635),(324,1139543212648104124),(325,63228026216470),(326,15503794342),(327,8634058125027579117706),(328,1040449725315334286),(333,5050914268421664474547519075311648),(336,3568541202006726980070526151502835983642263568),(340,2028399433919380983149711151349784),(341,20771621605576233774097302412956287008),(342,4464526432741584461856),(343,968387729405624455),(344,1747451637243011144),(345,66526628151328),(346,35738154827808),(347,72543186917134474973069424),(348,8120827936),(349,32989308600349),(350,11806479223652350337056),(351,41875732783973988881666786822137716850),(352,70730646814484620961644594),(357,589433529093262897542433812401564720250903),(359,7084387457061372788762),(361,777502511240898437642916806682),(362,9335151500564605853842),(363,76473561187229983072297136),(364,12886081569),(365,1712160),(366,114859759342597481028821024),(372,11585073224685896048666),(373,50032745381907),(375,8892384605701804777670),(376,8295815049477050233384640035700768),(377,12214255649),(379,1139534964968718450),(380,1630361895557636173),(381,2515266397298923009767857142906908),(382,8338914727845095194738),(383,292766964819116057),(384,193528878202912),(385,6490995069910369124448569723273248),(386,8670960626971927199878),(387,623976790499961651590985277505),(388,990912328974418034),(389,8043744288722672631863),(390,247613398103517339262421909510),(392,626471413061253008454340468882),(393,138552894521368),(394,13872496542763081728041),(395,1499200),(396,2028471242300673572443619741220870),(397,129207784562827),(398,931024605758256125914135322646),(401,76472675644424257424441458),(403,9150666051479267893455),(404,544997681681326112),(405,921139219441970303187357696050),(406,1098996516981465202),(407,8670956121173276180594),(408,64475265903537215234865257122017591328),(409,1441187618644951072),(410,16912449590),(411,2213875024315052933142),(412,465522895184270647144995823111639943692294),(413,960679253881880512021227913248),(414,1040445326732214327),(415,47834057670678),(417,1058466873409249419),(418,792358098593123057195991621664),(419,13355924648407215857675),(423,21925134060230659347520827065118335169569981939718),(427,113812742193227),(428,4464404832252774842390),(429,1085496717511106767),(430,1139543212648005808),(433,1040449725315268631),(434,8634112156672665083962),(435,1040449725315358862),(437,6491138615640113003696900110884896),(440,8523328109441327415382),(441,1396163716999209010),(445,277330306866190676790396420130),(447,309515236398254119927551426594),(448,1761313),(449,4612194975767178207264),(450,986402131404865678),(451,326709458124557071363288025790395789533216),(454,19109802622441666067871925993744891930),(455,70730683825120790692610186),(456,136901681160278),(459,391858249705635854),(462,118211728785558),(463,262466865186225991416331493382),(464,12175256455500821782538),(465,12175328513094859710474),(466,103670001262959565684015136),(468,72543592795026647973068855),(469,409860005374984217),(470,8670956121169920614514),(471,1058466322848489614),(472,70730241089747271422132338),(474,856717076402198422209696505882),(475,16174932113),(476,13429788193594314154028),(478,1630361895557537869),(484,1693419988130259017),(485,30226503153601753920045079),(486,247613398103517349159771635746),(487,2028456387322359838346022978994186),(488,968387732626915470),(490,9150512907648506642489),(511,594269254159215452690130927642),(513,4125806661722910743014263376384913609589063714),(521,1139531664151781490),(522,12470404365078758055954),(523,12470512451469814947858),(524,12470512453668838203410),(525,8486488680432690946162),(526,118211795902578),(527,1044962122311000233),(528,120410819158130),(530,47832447057946),(531,120410953375858),(534,120410684416114),(535,8043744285425212391538),(544,1058466322848481434),(550,1139534962686836850),(552,129660504260980009196535822),(558,1135039612953878740),(565,12482723894),(568,1810464),(569,37783396492972694656450592),(571,2398342472750273396758),(574,3506241),(578,9335174026812368273522),(581,981886983817895994),(600,14832845015),(604,23623073872),(605,66528239034471),(606,23623073824),(607,193520221159456),(608,23622975520),(611,194620672491619),(612,224308023345251),(614,129208120270962),(615,15705358563),(616,15436898419),(617,15705333875),(623,1040448076047851662),(627,1504253408134668358),(630,14362001441),(631,1040445322906624081),(632,193522435842080),(633,626472923849592661209804882034),(641,1139531116342476954),(645,8634112154473641828406),(648,549957784193497929607120731413282958934050),(652,563016481593196636),(653,1292580925569687590),(654,62266764097633004798017568),(656,1085481323140030609),(657,9150670557827942711496),(658,9150666051479267770566),(660,7505387883296789250697935456788507),(663,7896026202248860622902),(664,58830449360938),(669,3514715),(674,127008761233447),(680,235859404841030),(681,13429788193594314162220),(683,9335043359739870642208),(684,1044962122311327951),(687,14020088509751536082989),(688,12483502166),(691,136352327991353),(694,1657386792527921232),(697,277331515939561726011110653986),(698,104576326593708772664172570),(699,1085495067438080145),(700,277330306866150144393750085666),(706,206723823378488),(707,19647258443765338347929626),(708,68725584298016),(709,1139543211574141042),(716,134705409843314),(717,950361788171845811),(718,12765628834200420999194),(719,1139547610090717298),(721,134154512908402),(722,1630431714076123171),(727,193520154042445),(728,63779392733266),(732,1000285777286429109445917474850),(734,1139527816330846322),(735,139104933027954),(736,136905641074802),(737,8338874179505261527154),(738,139104664330354),(739,139104664068210),(746,4612199478817049763854),(750,206716307144808),(753,206716307046456),(755,986406526230118514),(759,4612231017211802509372),(760,1711436585663037532),(761,1711436585663037500),(762,981884784526180375),(764,886437612163876186140134916160),(766,563012080190840849),(767,8486466157489234174016),(774,432),(775,7583948832),(779,981897980947316763),(780,193522167316512),(781,1441187618913386528),(782,12765628834200420999227),(784,6174548000),(786,8486466158039661658246),(789,14315123789751604543522),(790,2312442300355490579888528234397714),(793,15089887040847405711394),(794,3449143),(795,3481969),(796,3514655),(797,3547451),(798,8486470661086043594866),(803,3481873),(804,1040449725315375251),(810,3514649),(811,3547417),(814,563016481593065532),(815,3383583),(819,139102986346675),(820,50031738748942),(822,277331515939561726010775109666),(826,544999332760715296),(827,10884029392041627942946),(829,1017933926738837618),(834,986372986628210710),(835,103371201321342812893478934),(838,9150449851753615007760),(839,3186995),(842,3350835),(843,3187015),(844,2892087),(849,3547447),(850,1116991675178483832),(851,3383611),(852,3416379),(854,32989308665882),(855,1080966170586767418),(856,916146359274931756155043266610),(857,16643981366),(859,616566985867709920896671506464),(863,3547457),(864,3219787),(868,3285329),(871,11437499272096421175334),(873,3318099),(874,8634116677871190278351),(875,3318109),(877,1080944184179867760),(879,927841588460568591),(880,517970588104056911),(881,1117005966950203407),(882,14362820694),(883,3514703),(887,5301813265),(888,3187027),(890,8389353504),(894,1040455773166624934),(896,3514711),(898,3383643),(904,1657386792527667271),(910,1044962121573064870),(911,1139547609016713330),(919,113808983597131),(920,1139531115671011442),(925,16980517099),(926,3416427),(929,936862535235526801),(932,1121528813870399654),(934,37783175028475312430604314),(935,4612231017210795745367),(936,9335043403177761505394),(938,8634112159971199967296),(939,3416435),(940,3449203),(947,1441187618846343197),(949,13208413748962376736809),(950,1288077325875019790),(951,56630687948822),(955,2147663886),(957,7870367244415686452791706793541649),(958,1139531116543623282),(959,986406529451376754),(961,1288072926284955665),(962,76473450488742895968469198),(964,56826525286096902824425371630515077126),(965,1085497268072161425),(966,1080949682140225564),(967,1080966175620202523),(972,307042983687456028022492430370),(976,9335038905077034336289),(986,1085494517279613073),(994,1585329197416046624),(1009,569517102317698549896393785358),(1012,819735405792378934),(1014,837768498281513018),(1016,864771402066083904),(1022,981883686357368922),(1027,11806479192865622130720),(1028,1053963273782313099),(1030,1414166021082071069),(1033,8117553796211801292946),(1034,391857152744226838),(1036,1657386792527921231),(1037,3408064),(1038,753696),(1039,864790096045736000),(1040,1017933926604423282),(1041,109412029908202684592807978),(1043,9298276030116244635762),(1044,16644497528),(1045,1139543212648366256),(1050,1135026965750218784),(1056,1855545174051389472),(1062,9150404801458388541468),(1068,8486466158589753491595),(1089,2398342468350481932302),(1097,309519768837001462063827255318),(1100,981902378725490711),(1101,30790016974870),(1103,1135043460169924701),(1105,2028471242300489109506482273075206),(1106,626472622171607639805522198643),(1107,11806208971389213605905),(1112,2398346971950310670350),(1118,1139547610761887858),(1122,6174662673),(1126,136352327729185),(1129,9150449853955188408377),(1132,9150666030035837517881),(1133,1035927976699158551),(1136,1117024662808625184),(1137,196819561537571),(1138,1736913),(1140,9298280541963685626063),(1143,1080983769819512859),(1144,1288079525166710806),(1145,86447346669393527330840598),(1146,96718677800160054364004384),(1147,3449209),(1149,12618608887593540706386),(1151,1761433),(1152,15772377295),(1153,2028466291749516073564784185065478),(1154,544999331955408928),(1157,517972787932479526),(1158,413),(1159,3088695),(1160,71032878391039350506381512),(1161,8121122872),(1162,43982612807702),(1163,655392),(1164,6490985157319089344654892337651744),(1168,8121024568),(1169,1058466873409683663),(1172,116562259992721),(1173,3547423),(1175,428),(1176,13577348635934797389872),(1177,10551947485560669921312),(1178,10551947485561072607287),(1179,517973337956999210),(1180,1139543212648112304),(1181,1139543212648267957),(1182,932355637073027214),(1184,1135026966689980494),(1185,1855549572299366432),(1186,32438948806682),(1187,2312442299146564760276648040136722),(1188,11437526296992653131814),(1189,1103511116020621519),(1190,14020088512500382261301),(1193,4611978784842518511658),(1194,1139543212648366288),(1196,414381199000338458),(1197,8080583716077746520086),(1198,3514721),(1200,3481935),(1201,517946396431958042),(1203,68727597850680),(1204,5839044663),(1205,3209985700644520198170),(1209,594245071879327059109264850984),(1210,1040449725382910154),(1211,420),(1212,3383607),(1213,117660226871319),(1214,9335169523761758765171),(1216,3449175),(1219,1139534964968824946),(1221,9187527987483609186358),(1222,1135009366786129952),(1223,3416445),(1224,1139547610090455154),(1227,416),(1228,3416411),(1229,968388282987126926),(1231,32040223802816536584192010),(1233,1085494517078286505),(1234,424),(1237,13208413754460270542886),(1238,1139544862318485692),(1239,132505111175335),(1240,7600923335263932358715),(1241,1035930179346415643),(1242,2147696662),(1244,1080977723311128718),(1245,96723216019005593306497079),(1246,132505379938449),(1247,6107144214),(1248,1040445877024571527),(1250,8634067138824977891443),(1251,120410953375944),(1252,3039543),(1253,968387732895285383),(1255,113812741693455),(1256,8117553798412569755763),(1257,8523382168583599734931),(1258,8043645190834743615543),(1259,120410684850290),(1260,9150639008432972570679),(1262,916142128071627735384957280306),(1263,981886985562406939),(1265,139104060145757),(1266,132505379938511),(1267,1058466322915647630),(1269,1058466322848465038),(1270,1085497266394235024),(1271,990912325082046578),(1272,9335137998015349252265),(1273,1139543212648317098),(1274,1080977172481056822),(1275,20106845313730116569565395107298164752),(1276,1139544862318485724),(1278,139103053766856),(1279,1139531116342493384),(1280,71032952232058840738758770),(1281,68727262109756),(1284,11585073225236054728730),(1285,130307833077937),(1286,16980254908),(1289,6174670880),(1291,11806479192865622065184),(1292,14020088508102268911676),(1295,517946946456313882),(1297,1139547610493157490),(1299,3449191),(1301,7584055375),(1304,1810632),(1306,1085485721589465289),(1307,1657386792527913033),(1312,562985691509030944),(1313,25233924197),(1314,1585333594590093344),(1315,986399382491603098),(1316,139104060407869),(1317,16980476117),(1318,35738087718941),(1319,544751652661659300328564228240),(1320,50032946708506),(1321,117661570228358),(1323,50031738748950),(1325,8634067138824910782578),(1326,1058466322915647686),(1327,118211594494102),(1328,1585317101915709472),(1329,35737886392352),(1330,19260997664),(1331,14020088509751603241019),(1335,37781330205426611501801486),(1336,1058466322848104590),(1337,1745010702),(1338,132502963167313),(1339,5839044630),(1340,43982612807694),(1341,108203325485551235583762470),(1342,579425458704555253046377447483),(1344,139104597278893),(1345,1053963273782313166),(1346,2066283061724913516558),(1347,124806650757288),(1348,1080977172749303840),(1350,1040445326933483655),(1352,1121528813870252208),(1354,3394610777814538125334),(1358,12765709907790410670106),(1359,104580717310647218387673146),(1363,11437499272096421175318),(1366,1288061931168702486),(1368,1040449725517127830),(1369,1558314196654440474),(1371,1396163716999208998),(1373,2066283061724913549334),(1378,391851654179455002),(1379,544971292731113504),(1383,4612095889977903415318),(1388,1288077325875019802),(1391,1053962173532463302),(1393,1044962121035858055),(1400,12322888959833724805134),(1406,1324114368828596230),(1407,113813010128967),(1410,1040455772629491847),(1411,13208413754460270772294),(1414,8670956117324985655441),(1416,114363102445583),(1417,252569993078367505851036745734),(1420,1139544862251368668),(1422,1558296054712582203),(1428,7302553858654636807934968194465862),(1429,1121530463808970936),(1434,4362567736),(1436,103375628089504463476916294),(1441,6493974569610130817105),(1442,792729752825872427),(1444,792729751214448679),(1446,9298280541963685781712),(1447,9335137998015349260457),(1449,117112015798416),(1452,792729752825061391),(1454,1139543212647948381),(1456,1085494517749383337),(1457,1693419987324641335),(1458,35738154893344),(1468,9298240006267967594703),(1474,9335169526511544615120),(1475,74960116241692341310070841),(1476,9335137998015014060238),(1481,109416679050727388246532170),(1482,12886179873),(1483,981890282352779328),(1486,86447494243346117275418638),(1487,157234122432534),(1488,12886147105),(1489,76471642491624498616574016),(1493,1540287703248683087),(1495,927825093705998360),(1497,188030649032774),(1498,1135026965348057115),(1503,183),(1505,113262583201825),(1506,1139531116342124698),(1507,139103053611165),(1509,9335169515515353694236),(1512,1040449725517127703),(1514,9187564043226314358990),(1516,1134986279256711183),(1519,128655746220065),(1521,1085494518957662409),(1522,119859653066785),(1526,1135044009724444696),(1528,2039961),(1530,193),(1531,11437526317883373985814),(1533,1044962120432017577),(1535,105564860842038),(1536,187),(1537,121510733349021),(1538,1080983771161509969),(1545,2040023),(1552,1288061931168702478),(1556,1135039612953878729),(1557,238046415077390),(1562,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfbc06885ed0ad9 0xa7c14b85dd023a 0x24844c7874b0ed2 0xa3a08ec997121a) (w 0x72a003c00706da 0xf2c52b4163816e 0x115c1bc84c08397 0x1e40b243d3833e)) (q (w 0x245c53a892087b7 0x181416f81b687e3 0x241439085a70d7e 0x7c48543fd8982) (w 0xd041d04401803a 0xe8611b82868683 0x22ca205c76f1155 0x11c0d840298052))) (q (q (w 0x8b6116881c8847 0x1afc49586570361 0x130448a87210216 0x10a62668b888363) (w 0x290a215c4930979 0x43c331805111ee 0x132413c405191e2 0x115213cc9030172)) (q (w 0x23dc31a8981063a 0x11c1dd8338863b 0x20743808379003e 0x24bc53b89b50eee) (w 0xa2c3fd88a9122e 0x222c3fa83188673 0x7c19f881d122e 0x11544da8777008e)))) (q (q (q (w 0x29dc00fc92f0e02 0x18e435a8422808f 0x26d43bb89d50caa 0x219441b892f121a) (w 0xac218cc7fb1152 0x4bc1bc808f0d2e 0x24bc40e89170e02 0x2ce43788128811f)) (q (w 0x2584273849d07ce 0x269440e89171302 0xe7c09e412f92ee 0x14ec31c8a51186a) (w 0xc9402642b1925e 0x29ca192caa7009b 0x19e40a980770216 0x2a9c143829f032a))) (q (q (w 0x54e30686a3046e 0x5340bf82e30ef5 0x18409f80e3016e 0x42c39086bf1256) (w 0xfac3778619020e 0x1f9c41c86df0f22 0xc7401441959066 0xa64c086871302)) (q (w 0x13f42f1890f0d9d 0x108e2898576873f 0xcfa1d0c0e50741 0x8041f8443181ca) (w 0x243435a81f087e3 0x21720f8c9970d52 0x10ee45a88451266 0x265c3ab815b011d))))) (q (q (q (q (w 0x52c3e3408f808a 0x1b944da80e51132 0xa740a4415b8206 0x10f641b87d31166) (w 0x111e24c8a651265 0x228a224c29d007d 0xa1430c8379004a 0x25e44ae8457048e)) (q (w 0x1af41d284a10216 0x23d415682190d6a 0x210a10cc29d05ce 0xe9641d88390446) (w 0x472155c2e70555 0x9943f7886709fe 0xc3c4d6444b82aa 0x86c0ac430f8b8e))) (q (q (w 0x20b40ca884282b3 0x25a20cac6e5105e 0x1e8a00fc0e5003e 0x20fa22ac85b14de) (w 0x1f9c416883d0556 0x2d0a22cc82f1072 0x124c60184bf007a 0x6ec419445b82c2)) (q (w 0x19dc0f341bb81ca 0x11b61f5891688cb 0x1db2237c0e50f22 0x290c45f44798a36) (w 0x1f1c0a5883688f7 0x284c1e284808297 0x1f5415087de88ff 0x122c24d82370f86)))) (q (q (q (w 0x1a8c35f847f172e 0xb9407d44818c1a 0x213c43288b30fa6 0x1e0c18f814b0902) (w 0x44cc8639027a 0x2e542b1881b125e 0x18743ec44818206 0x122c24a849b082e)) (q (w 0x51c002847f0de6 0x1cf431c85a5027a 0x39407080dd1332 0x2e544da881b125e) (w 0x6da002c14b0206 0x22cc3e986bf05ca 0x14306884f10ca 0x12045ca814b00b6))) (q (q (w 0xfc45314005977e 0x96c08788d310b6 0x21441e5882c8297 0x22fc1e58842882f) (w 0x135406d88b88903 0x6ac1e584878e82 0x51c4ae8a61004e 0x16944da892f0c72)) (q (w 0x126e11b82a08923 0x17ac0a5873b0921 0xc7c40d873d0ac6 0x291417a813a8923) (w 0x6dc2d482bd14c6 0x2ed43f588d310b6 0x257412d810f13be 0x1da430686bf125e)))))) (q (q (q (q (q (w 0x4cc422413b921a 0x26d423f889f0932 0x4ce4978639027a 0x158c26e84910276) (w 0x4ee18f881b1332 0x29140db81df0485 0x22cc41b8255053a 0x1fec454884f10ca)) (q (w 0x158c26e831f0276 0x183435f892f12ba 0x8a209dc90d0ed2 0x31c141874f00fe) (w 0x120c5ef83950e76 0x2334206810f0c3a 0xe042768be5018a 0x1aa42b184dd0276))) (q (q (w 0x4ee000881b1332 0x532114ca9d10a9 0x20f4094839905d6 0x24bc31c81471072) (w 0x72c0d584868507 0x120424a8a450506 0x16944ae8a6108fe 0x4f403c89b5028e)) (q (w 0x105c141c92f0c72 0x158c18f814b136a 0x1cf42d289990bd6 0xf0409d84291036) (w 0xc7c0a543958002 0x206c4cc831f0266 0x107a099c001072a 0x145c11380011726)))) (q (q (q (w 0x7ec5ef842f0732 0xf0410984290826 0x206c39e82d90702 0x2acc1e2807c8427) (w 0x43c17980e514e6 0x13b4466881b1332 0x31c000831f0702 0x1409980c50426)) (q (w 0xa741f840058276 0x2efc41b807d958e 0x145f288651166 0x23741738a08800b) (w 0x267a062c8711086 0x69c23241339072 0x84e17380fa8277 0x22d2113c3e307f9))) (q (q (w 0x1b41b1439588e6 0x69c0e3825286c7 0x258c36780e105c6 0x295c33480fb158e) (w 0x2254447883307aa 0x222c3fa884b0c2e 0xf1630686a310c2 0x137404782db0da9)) (q (w 0x145df873b078a 0x20cc47a889687fb 0x1036430884b112a 0x216c469896710b9) (w 0x295c1b18668883f 0x1034047841f06c7 0xff45df860d0d7e 0x1eb21fec00509ba))))) (q (q (q (q (w 0x11fe06b842991fe 0x1dec03082e30b71 0x2a1a240c14d016e 0x1b92243c1fb0826) (w 0xb7c07285bd0342 0xf5428e8b6508ee 0x21841fe8bbf1066 0x2fea0d0c0051096)) (q (w 0x104c3f644918a2e 0x10145e844a383f6 0x122c3e48959137e 0xda424884a30206) (w 0x34c3a8448b8962 0x122c190882d1346 0xff41b484b100e6 0x1cc5e3448b8342))) (q (q (w 0x85411385828923 0x216c24884a30a2e 0x20b4469830b105a 0x211c2458bbf0642) (w 0x292a113c1a107fa 0x2794506875103e6 0x1cc02d89a30daa 0x1132039c3690962)) (q (w 0x2c142178175048a 0x13344f881cd039e 0x12440ad417580e6 0x6845df832100e6) (w 0x8545b041cd87fa 0xc84039815a839f 0x7ce1fe81a1177e 0x7cc0a781fb085d)))) (q (q (q (w 0x73456f8361039e 0x2efc190817500e6 0x168a0e6c3fd0342 0x3409886ab0aa2) (w 0x75402e805305a2 0xd341eb81ff0386 0xb7c50581971346 0x7ec2de8601085e)) (q (w 0x17140ad8491029e 0x43c0e683f713ca 0x5d403986e5044e 0xff40d08bbf0642) (w 0x2efc1ea8b6480a7 0x2184425889705ce 0x10a202ec053000a 0x1fac42881a50006))) (q (q (w 0x216c42e882d11a6 0x33c48a4003908e 0xf8c4f2841d1562 0xc087805b0daa) (w 0x2efc02e805307fa 0x2d8c0d9862c8007 0x23dc17a833306e6 0x4242da86bf0d46)) (q (w 0x19d43908719055a 0x1b942788499007e 0x234c42d87eb10a2 0xff4423885d105a) (w 0x211201fcbbf00a6 0x1bd446e88c10892 0x111c439405d821e 0x1b94029805d105e))))))) (q (q (q (q (q (q (w 0xff4001803f177e 0x15640c6839e8007 0xdf4121403f8dfa 0xa743fd8b630c32) (w 0x6dc19982e31166 0x25e44ae86b50ed2 0xfc37283730d42 0x158c26e873b09a6)) (q (w 0x22cc14e80051112 0x2efc41b823710ca 0x213c1ca8003109e 0x22cc5df8837053a) (w 0x2052029c00310ca 0x8545b0834d07c6 0x124420987fd1346 0x1cc3728899087a))) (q (q (w 0x1444480d30642 0x2efc41b8865109e 0x130202ec0530006 0x862039c05b047e) (w 0x257403986e51132 0x17445a88f50d7a 0x22cc5df883700a6 0x22a4444884f10ca)) (q (w 0xe00280030ff6 0xb6400283b71785 0x8240c940038006 0x295c17182e10092) (w 0x1ab44a282550cd2 0x202c42188d5046e 0x72a002c10f117e 0xc41f88031176)))) (q (q (q (w 0xf5408a40538c1e 0x14c448889500bb 0x14e0018bbf1512 0x1ce444860f115d) (w 0x250a029c00300a6 0x1b453c40d387e6 0xe1c03686688263 0xc41f885711b2)) (q (w 0x4520a7cbbf00a6 0xd8c0adc85b11a6 0x14c1e084dd011e 0x20da0a7c14f177e) (w 0x53c45988af0652 0x53e0aa8bbf0006 0x21845df81cb105d 0x21940bac8670fde))) (q (q (w 0x1b41b34197908e 0x137404781a18cd2 0x4c41b3408f8782 0x26c04787ae8263) (w 0x96c4328bbf105e 0xc5a047c197108e 0xa2c27641a5829e 0x69417980e50702)) (q (w 0x21c4047838109da 0x20fa047c14f10ca 0x34079414f8396 0x1c1488367071e) (w 0x56c42b4007810a 0x3ce5df8003001b 0x4920d2c08f00b5 0x1444dc80cf0112))))) (q (q (q (q (w 0x20fc46a8369000e 0xec37240078002 0x23c00188d9000e 0x43c0d28bbf00a6) (w 0x3941b8400781e6 0x19a452b806d019e 0x9c2028c8430077 0x93a047c1150342)) (q (w 0xfbc06f812b04d6 0x245c52b8a51092a 0x20e43f3883d103a 0x43c14e82a3054a) (w 0x14404786e5022a 0x6945df8053000e 0x22415b400781e6 0x1e6c042829080a3))) (q (q (w 0x54400080cf1132 0x22bc41b829d08ee 0x2efc003884f1166 0x65c003c00300a6) (w 0x23e003831680a7 0x14c047803b105d 0x1e0038865108e 0xf3c22b403b82aa)) (q (w 0x1254050813700ee 0x1c541f485af0972 0x1c0429d8141121a 0x13b4306892b125e) (w 0x219c3f788610702 0xec001886d10ca 0x24f42924003800e 0x14e539833d00da)))) (q (q (q (w 0x12e4066849300bd 0xf841f189290766 0x29cc19e806d07be 0xb6418b82f301ca) (w 0x1c545ca81431742 0x6941c084ed121a 0x1c01d825b0006 0xf9425084be8007)) (q (w 0xb5c2218502800f 0xee1ae89390696 0x1fb44ae83011275 0xd144f880d90d7a) (w 0x21742d4890480bf 0x212c1f588d310b6 0x23c02f8000811f 0x216c416879307d6))) (q (q (w 0x17e5df80031096 0x1a345c38b5d1189 0x27c41088a6307aa 0x15544f68201177e) (w 0x76c031408f8002 0xb3404680070c82 0x1a9c323895d0356 0x1ad435d86bd0216)) (q (w 0xb9c50b84551162 0x237411b83eb1106 0x202c42187a30dc6 0x2904563884480c7) (w 0x2252031c063011b 0x4d2031c063011a 0x18ac31c80a18356 0x80c02682950d56)))))) (q (q (q (q (q (w 0x3840b140cd840e 0x41c066889312a6 0x8dc10184550216 0x210c3d186e311ba) (w 0x79a066c8bf1016 0x3ce33e85111392 0x3cc05b810b0ddd 0x81c54280dd01c2)) (q (w 0x1e9411b829d0406 0x1374422880f1182 0x4ae5df8026824b 0xb9c095829d0045) (w 0x23c03180cd024a 0x8e2938bbf00be 0xa7410981391125 0x33401186df17b2))) (q (q (w 0x2efc02f808f00c6 0x7c444b40238a4e 0x149c011888b1066 0x8e047805f177e) (w 0x24ec1108b4f0fd9 0x155406c878b13fa 0x8c5df8003083e 0x22fc29381f080bf)) (q (w 0x291a031c84311ba 0xb4a034c34300d2 0x1a407f820b16b2 0x1b943f081111806) (w 0x25241b9880d031a 0xccc35a89790d4e 0x90a034c29d046e 0x25e44ae8769148a)))) (q (q (q (w 0x83c0d386cf0d42 0x158c26e82e305c2 0x2304407829d0116 0x75c05b80f2811f) (w 0x2a9c1668021034e 0x1ad44bc86a71292 0x42c083808f036e 0xa7411b852709ba)) (q (w 0x58a047c8c1101e 0x1aa409e82d300ee 0x1b3c350869b0c72 0x374070820f034e) (w 0x3ec55d82e305c2 0x203c4608069011e 0x86c04585630a4e 0x11cc14e82370002))) (q (q (w 0x1cec0318027053a 0xc5df802300be 0xf5423988968047 0x17c39d80630046) (w 0x2efc0ad4023977e 0x18e011805f90ae 0x13420182e116c9 0x814104863b0eae)) (q (w 0x8dc12a860d1036 0x22fc405884311aa 0xdbc2c284f880d3 0x23dc0ce83730dca) (w 0x1ae436d800112f2 0xccc25683430d6a 0x2522045c041024e 0x165c3ae86a315fa))))) (q (q (q (q (w 0x2dc394867d098e 0x101436d801502ca 0x1e3c5e284ad0686 0x149c07f810b020e) (w 0x1eea00ac0411006 0x5404d896b0ac2 0x20441f88d90116 0x149c2f580690006)) (q (w 0x8c5df860f09ba 0xc7c02e401580c6 0x5444888950002 0x7c446e40158046) (w 0x235a020c8bf1086 0x149c02088d908e6 0x18c0118bbf0c1e 0x7c44194023802a))) (q (q (w 0x222c44b8001063e 0x18c29380150046 0xb841048464802b 0x1e4129402385c6) (w 0x1ddc102820900ee 0x5402d406384aa 0x68c4fe8096802b 0x22e072831c80d3)) (q (w 0x11c41828a8d0001 0x560018015074e 0x1b92047c55512f9 0x28c47f809b803e) (w 0x16c00a8317105e 0x366307886c819b 0x11041f180ff0261 0x3ce1d3897508ce)))) (q (q (q (w 0x3fc48a8aff1589 0x3cc37280e512b6 0x545df882f0146 0x28e00180cd074e) (w 0xe1454681b50fe1 0x28c266802d03a6 0x5406683a7010e 0x3941ac40158006)) (q (w 0x3360aa80148147 0x3ce1b083f907b1 0x300c491843f13a1 0x54a079c3a701e6) (w 0x25a412383550822 0xc5c17980fb81ca 0x1374430892f0e02 0xe0427688470fde))) (q (q (w 0x3cc00a80cd10e2 0xb645ca83810006 0x210a00ac05b002a 0x55423840cd8862) (w 0x1f7c11b880c81e7 0x2a0a083c85b1086 0x4462698be3138e 0x211440788c10935)) (q (w 0x3cc0888002824b 0x5400189c5002a 0xb8409d40f381e6 0x2b1c0db86cf05c6) (w 0x22ec41f88d90102 0x18d448686b51006 0x136440c412792ee 0x183c093413189ae)))))))) (q (q (q (q (q (q (q (w 0x8dc011413b89ba 0xf544198b350666 0x1ad409d888b0fea 0x49c4bb8635121a) (w 0x8c0db412789ba 0x23840938a888047 0x3ce0aa80f3177e 0x2a0c3728405048d)) (q (w 0x1c04001842b0222 0x1c5418b882f125e 0x6aa088c015121a 0x4a46108aad00ee) (w 0x44406c4127817a 0x3ea088c0f310c2 0xe04276892f0e02 0x3ec18b82f281f7))) (q (q (w 0x211c43888610222 0x3ce26e80f30fde 0x2c1406789d30025 0x145c0c68031050e) (w 0x210c04385590dfa 0xb8c0e282cc8063 0x42c00e829904a6 0xe8456c876d06e6)) (q (w 0x18d431d80310dca 0x25dc30682370c72 0x233c5df8843125e 0xc45f880b10b6) (w 0xdea00ec01509a6 0x244c49081df0b5a 0x234c48b8ac7036e 0xc626e87eb105a)))) (q (q (q (w 0x3ee013829d007d 0x3ec372808b004d 0x2efc018897709a6 0x158c00e860d0d7e) (w 0x114a00ec0f3002a 0xf7c05e834d0812 0x21041f183ef08f6 0x1da438a8917097a)) (q (w 0xc64978701121a 0x2b6407dc0ff0d09 0x18e4421811181ca 0x29340184129925e) (w 0x137c21981ed142e 0x1da423d86b508ea 0x1e440178917121a 0x20fc08a80d30546))) (q (q (w 0x24344bb808b0fce 0x1b945df800d0252 0x134c001801d064e 0x1e8a00ec0f3002a) (w 0x12f2018c203006a 0x197c4c0871507a6 0x18ac10781350cc6 0x22fc2b180310c66)) (q (w 0xa6446e80e51016 0x3082018c843052a 0x5fc05b8b9f0036 0x1ad40e281c70cbe) (w 0x22e080861b0b0e 0x26200ec1550039 0x2c4201fc03f11fe 0x245c3b683e3067a))))) (q (q (q (q (w 0x1834495803f0dca 0x211c079801509a6 0xc5c00e882f10e2 0xedc16c403f803a) (w 0xe8201fc0f3007e 0x2efc417833d0a8a 0xc9c372860d0d46 0x3cc00e8847007e)) (q (w 0x51200ec01509a6 0x22543d186e307d6 0xb9413d8766807f 0x3ce48686b50202) (w 0x12b43c283230b01 0x15422d4135884e 0x3fc3bf83090762 0xb9c403827b1376))) (q (q (w 0x109c01f813511ba 0x80448687150d6a 0x225445f880b04aa 0x1b9201fc0f30fbe) (w 0x74001803f019a 0x2efc421885b119a 0x23344708015112a 0x44c47f87be807f)) (q (w 0x268c24340558202 0xc22066c4ad0642 0x20744da849301fe 0x1c8435f89ba8227) (w 0x124c60184bd08ce 0xae1f1802a8277 0xc2400980ff122a 0x2374173813b13de)))) (q (q (q (w 0x33c02a87df019a 0xbf41b484271562 0x210c001808710b6 0x1b4c20c839680ab) (w 0x83c0e0817f00e2 0x7140e3808b093e 0x8d41178a650532 0x3f45cf8149066e)) (q (w 0x1c6072810105ca 0x1a94009836d1345 0x12b4209832113de 0x26d2045c0870b16) (w 0x3ee07280cd81f6 0x1b423c80311161 0xfdc27c83df031a 0x210c07283610a2a))) (q (q (w 0xcda018c8dd05ce 0x7fc24681c301fe 0x13e44f2857b0842 0x2240ce836d1382) (w 0xc460189ef0026 0x22c46e82e70002 0x1b9407280710fbe 0x22fc23a856300aa)) (q (w 0x54467885b1016 0xc600180871086 0x13ba02ac0f31085 0x3fc009891500b2) (w 0x21c2568bc513de 0x1662138ab1019e 0x16431c81110dc9 0x1543ef80af125e)))))) (q (q (q (q (q (w 0x210c01f803111aa 0x54466885b177e 0x19ea018c003003a 0x27bc404817702f2) (w 0x2a0a01fc427095a 0x234c131405593fa 0xc426e87eb1096 0x1e9a02cc563177e)) (q (w 0x80406b813511fe 0xa74563847701e6 0x15e449040718066 0x257444b880f148a) (w 0x11f40ef82e705c2 0xcc14e808d166a 0x2be070813e8117 0x158c26e80710115))) (q (q (w 0x6543da834a80e3 0x296c2ab829d0546 0x164038881d0926 0x740188015177e) (w 0x59412740fd8006 0xaf40cf87e7054a 0x37c07182e7100e 0xcfc18383e701ca)) (q (w 0x1da4206830308f6 0x207448b890d0d6a 0xc43728bbf09ba 0x1c407e8111802a) (w 0xc400e800300b2 0x1660008563177e 0xfc1ff407180be 0x117c07f836f022a)))) (q (q (q (w 0x109c23b80cf0bce 0x46201fc033053a 0x1c401f86e50146 0x2efc018801d0006) (w 0x215a01fc01500b2 0x22a038c8d3022a 0x462045c0330652 0x1c404581110652)) (q (w 0x7400184dd007e 0x55402c8bbf0062 0x166469822c807f 0x8b2038cbbf0062) (w 0x3f6019808b853a 0x18142ad85c7170d 0x7d43bd41118c0e 0x73c08882df049e))) (q (q (w 0x1e4424982a50546 0x38c1f187e7107a 0x12f4116847b01be 0x1b9406689170146) (w 0x1ad438a876901fa 0xc840388035121a 0x2efc01f8031002a 0x47a038c003003a)) (q (w 0x109c14e8ab1019e 0xd43c840a38066 0x2114046827f0002 0x11ec072882d0fce) (w 0x28c37280cd122e 0x74038890d0ed2 0x2efc01f80310006 0x18142e2834a806b))))) (q (q (q (q (w 0xac0bc407185be 0x33c07f8649122a 0x12f434c82848057 0xc2438e8493031a) (w 0x2ac4067802b012a 0xbf40198427053a 0x7b4526402b810e 0x27bc26f87c70866)) (q (w 0x20c00087e9010a 0xa8c1f184930f22 0x45415c881d01a6 0x20e43f3883f121a) (w 0x2efc01a8087105a 0xc4001801d007e 0xfc01586e501f6 0xc00e8031177e))) (q (q (w 0xc618b802b82aa 0xd619087b500a9 0xfe3bb83db1369 0xfc07080dd0171) (w 0x21cc01a80d8807f 0x1e541a3803f04ea 0xbf4213846d0986 0x21ac42388670fde)) (q (w 0x218440d873d105e 0x1b9202ac90d0e2a 0x218441780550862 0x634164828680ab) (w 0x13e426184510a62 0x145441383c3078e 0x124c60184ab0972 0x25dc31a890d0e2a)))) (q (q (q (w 0x1c04123840501ca 0x20e4b4834d125e 0x20c52d89ef0071 0x21844358847006a) (w 0x91c20282d9172a 0x13b44978701105e 0x7401880550702 0xe60158003002a)) (q (w 0x21b451584931505 0x13b412384050072 0x24bc38080550702 0x54001801d10c2) (w 0xe60158031105e 0x109c22f80cf0225 0x3ec372405586d2 0xc4417801d00aa))) (q (q (w 0x15600180390056 0x1df42e2853f0621 0x1b426184df0a56 0x122453980530726) (w 0x1e8425680ff022e 0x1cf4072886b0006 0x1c0412384051036 0xe0427683b7125e)) (q (w 0x1545ca82d9105e 0x7401580310072 0xdfc2f84003802a 0x47438885db0abe) (w 0x21b400188730a82 0x47c14f8297076e 0x1de43808247080a 0x243449789690e96))))))) (q (q (q (q (q (q (w 0x211c43387ef003a 0xb6401c801510d6 0xe0427680e510e2 0xac018882f00aa) (w 0x565df841e8007 0x764278a9f1095 0x20dc41989df0505 0x14ec39e846b177e)) (q (w 0x13445c4892f1036 0xae2b185eb0006 0xc268831f1149 0xe617282ba8063) (w 0xb7c5e280ff0121 0x23c4fc86070886 0xc401c87c7095a 0x15544f981c308d6))) (q (q (w 0xc6015800309a2 0xe40eb878313ed 0x2934080876705d2 0x18e448686b50f8e) (w 0x20cc306863b125e 0x14e3f388431072 0x24dc15282c9049d 0x180416f853f166a)) (q (w 0x8ec11985a70c0a 0x2a0c20285970b22 0x20f42858053095a 0x20ec41c88430fce) (w 0x25dc3ac846b177e 0x158c001802b0062 0x1f4c3ea81ca8057 0x258c07989b102da)))) (q (q (q (w 0x14ec081801d1412 0x76306863b125e 0x1dac44d81d705f5 0x105c56381b71046) (w 0x2154469885306ca 0x21443f5884b10b6 0x243435a8277109e 0x206c39e8977144e)) (q (w 0x7600e81230006 0x24bc29d810f0505 0x231411c81268063 0xa8452285ab00ea) (w 0x22a445988ab0d62 0x1ad413b80310ff6 0x24bc31c890d0e2a 0x8dc4bb87590c6a))) (q (q (w 0x14e1e288888063 0x1cf413b801d0062 0x216a00ec0031036 0x62018c27700b2) (w 0x63c0c8834701ba 0x131423b82e105c6 0x1f5442681b71292 0x41c3eb87d90f86)) (q (w 0x18d448686b504ee 0x8dc306863b12ee 0x1314463405581e6 0xb7c5b281b713b2) (w 0x165c2ca85a70c0a 0x243435a8a83080a 0x1f3a03ac9770eb2 0x3cc03a84ad00aa))))) (q (q (q (q (w 0x1cf400e8031046e 0xc015873b1036 0x2b1a015c5630bd6 0x2efc41688d307e2) (w 0x28d413e403190b6 0x1665df805880ab 0x14c429582eb0191 0x1d652b86690036)) (q (w 0x1d41c982db07b9 0x206c528806d0e7a 0x233c0878669098a 0x158c00188b3118e) (w 0x23e1f182b88107 0x1cf403a839307ba 0x7ac036881b14a2 0x20dc4ef883d0a16))) (q (q (w 0x17ac0018083177e 0xc439d802b0ac6 0x1b45a2800080eb 0x43c334809592c6) (w 0x17ac03e80828147 0xc403a873b0056 0x4045e5848e80eb 0xd04594407d81fe)) (q (w 0xf8439986dd069a 0x1b4025814d013e 0x26d409e80e301be 0xe4c02a86e500fa) (w 0x22fc23a83c10ac6 0x289c49786391016 0x29245b2405592ee 0x210c0838251095a)))) (q (q (q (w 0x14ac41481c50a7e 0x18ec39e80550a62 0x183440d8a270eb2 0x231c46784c512ee) (w 0x17ac00188bf1016 0x22c09540558ac6 0x1cec018807500aa 0x1014294402b8056)) (q (w 0x156015805e8063 0x17e0158bbf0231 0x1645980051129 0x23bc0fa81310c55) (w 0x2d644b140758c2e 0x840d38075027a 0xb84171818d02d6 0x6dc4a4820108ee))) (q (q (w 0x40028ac7053a 0xac02f8277046e 0x18e4486874b0d6a 0x164bb8635125e) (w 0x58a02fc0df0561 0x287c06e804905c6 0x6c5df884312c6 0x22cc479810f0cd2)) (q (w 0x1d649786391016 0x163c2c683c9001d 0x2c742418945092a 0x24343b4804b0092) (w 0x25dc513892f0a76 0x190c36083a2801f 0x3c136807b05d6 0x2944069801b00be)))))) (q (q (q (q (q (w 0x20fc27f866914ae 0x20e43f3883713be 0x3e001890d1076 0x43c0fa88a90c55) (w 0x17c04a813c80bf 0x6340b58021034e 0x80423b82e105c6 0x2b1c14e81b71292)) (q (w 0x1d45df800f046e 0x24bc31c890d0d6a 0x141e089770c6a 0x1602a85270056) (w 0x6ac0fa80770279 0x3845b282e10c56 0x18c02682050412 0x22545df884304aa))) (q (q (w 0x235442d880b117e 0x183431d892f0c72 0x70c4b186b2801f 0x3c1d3853d00fa) (w 0x3e29384d110b6 0x2c32010c02b1511 0x34c2b6879307c6 0x14dc29f890d0e96)) (q (w 0x13fc01081d3074e 0x3c268885710a6 0x86001802b000a 0x63c3c1810b0461) (w 0x11dc36782a105c6 0x20fc46c8081036e 0x200c45d88c3177e 0x18e448686b51122)))) (q (q (q (w 0xc4bb8635125e 0x3841708b12809b 0x6dc4a482050412 0x20ec11b8ac700c6) (w 0x1ad444688b70ffe 0x1564bb8635121a 0x1345df860f00b9 0x840158005001e)) (q (w 0x2ecc372404d8006 0x27ac4e589ff069a 0x2fc02886db075e 0x29c2028c3a7010e) (w 0x1e744b1808501fe 0x12b43c6405d9076 0xf8c4f38097010a 0x2efc02e84ff0ada))) (q (q (w 0x70c01c805101a6 0xe9c29b853d0a7e 0x1d2c380804d03a6 0x1344010890d125e) (w 0xc0158005001e 0x17ac00e883e800b 0x14c30780050056 0x94a007c005177e)) (q (w 0x7140e3826d114e 0x19a407080dd12c6 0x233c4798843021e 0x1ad445f880b1166) (w 0x764978639121a 0x8646c80b3107d 0x10c1c982eb04d9 0x1b41e0828f07c2))))) (q (q (q (q (w 0x7ac5838401069a 0x20ec3f388370a16 0x34c4bb8a27107a 0x2efc006801d0042) (w 0x14486800f0782 0x84194802b0006 0xf045df800d003a 0x3e0158005001e)) (q (w 0x1dac1a382e30461 0x20fc262847716ca 0x224446188cb11b2 0x206c39e8977144e) (w 0x94061401d8006 0xd1c17c82050412 0xfa43e280f5160e 0x20e42858a7b148a))) (q (q (w 0x243438a883d1066 0x289c27f88e30e7a 0x7402a832912ee 0x206c5df8a8911c2) (w 0x76001802b000a 0x12b42c985a71631 0x210c08384c5046e 0x25dc3ac88c7119e)) (q (w 0x8a010c60d0c76 0x20ec11b8ac7053a 0x1ad446188b70ffe 0x8e4bb8635121a) (w 0x22406782af0dc9 0x1b6c000847706e6 0x2fc46c8081107e 0x9604389770c6a)))) (q (q (q (w 0xb6c01cc7430001 0x1e442858b07069a 0x289c011890d01a6 0x94194800312ee) (w 0x745df800d0042 0x3c001802b000a 0x234c18a82f0800b 0x16a413a8bbf105a)) (q (w 0x216c42e88531096 0x1da438a88510fd6 0x360018005121a 0x1e0a007c5730be5) (w 0x69c107862b03ea 0x252417082e30322 0x23044078237036e 0x15ca00ec8c9108a))) (q (q (w 0xaf42f987e7054a 0x23d400382e7100e 0x104046801d0b52 0x158c0068bbf081a) (w 0x24343bc87150d6a 0x25dc31a892f0c72 0x1e0018527000a 0x22cc44f810f0e99)) (q (w 0xc7c421400d91ba 0xb9c00681d303e2 0x149c45f885b11ba 0x1241b58192801b) (w 0x6dc16982e105c6 0x295c5df808d108a 0x2ed4460880f173a 0x18e448686b5116a))))))))) (q (q (q (q (q (q (q (q (w 0x18ec4bb8635125e 0x1fec336401d8c1a 0x280c15284a103c6 0x201c15e86210be6) (w 0x742d482e71482 0x8648687790d6a 0xb8407081f50c55 0xc9416980610406)) (q (w 0x203c4228125036e 0x16a453340259182 0x23429f81c3004a 0xe9c5df85370a7a) (w 0x134400680150042 0x24343bc86b50a4e 0x183431d89770c6a 0x1c2b180050006))) (q (q (w 0x214c2d484ba800f 0x3642d885710ba 0x183c44b8b790039 0x3426888dd11ae) (w 0x22fc0f886b2802b 0x8c25d88d8803b 0x2efc2d482e716ca 0xc0068015003a)) (q (w 0x1e0038527000a 0x284c2a3827f07e9 0x61c13a833b0a32 0x1a4c34a868f0d92) (w 0x9dc20f40158d22 0x164c0588015047a 0x1da43ac82bd0792 0x25dc2b186bf12ba)))) (q (q (q (w 0x16a449785b1121a 0x214c1b2800d0c1a 0x1fac42d885510ba 0x1bdc20a400d90a2) (w 0x37421b86330146 0x164c17082e3031a 0x80444d83730b2e 0xa740db86cf0ed6)) (q (w 0x2efc422808d046e 0x1afc3518a270eb2 0x234430684c512ee 0x232446e88c1101e) (w 0xc0028007001a 0x7142a4852c802b 0x18ac050820e803b 0x210c06282950216))) (q (q (w 0x6bc00e8001063e 0x2d9431c863b0e7a 0x1314306881b1482 0x202c46388cf125e) (w 0x541738563117e 0xc0028007001a 0xa8c152800e803b 0x18845b287790942)) (q (w 0x2004173890d1482 0x1f9c1e483cc801f 0xa942af883b1072 0x128424e829d0546) (w 0x2d9400787690ef2 0x16a4173890d0c42 0x158c00a801d177e 0xc0028007001a))))) (q (q (q (q (w 0x2efc1948844801f 0x67a00ac8dd11ae 0x286412f8541146e 0x202c46388cf11aa) (w 0x24343bc874b117e 0x8613088ca803b 0x17bc46183c912e5 0x128424e81e30042)) (q (w 0x16a415e86210be6 0x290440381af003a 0x1da43bc801505ce 0x34007890d0d6a) (w 0x1600380050006 0xb0c29683b90a61 0x18cc3a387650656 0x25dc3ac82e105c6))) (q (q (w 0x7140f1852c800f 0x6cc0d38168801b 0x13145b28a63000e 0x6c02580b6801f) (w 0xb0c4da813d0a62 0x1d94195823b058a 0xb84171863302fe 0x25dc3ac892f0c72)) (q (w 0x27cc0fb835c802b 0x1f2c10a8ba2803b 0x3fc12d81010076 0x70c00e82df0122) (w 0x134445289f30306 0x760018005108e 0x7644da81930551 0x14ac49b804f058e)))) (q (q (q (w 0x9744bb8a270352 0xef41df82b28043 0x3dc01081e50f32 0x219c3f7825d0ace) (w 0x206c39e8871108e 0x21a44bb8a270352 0x29f2010c003000a 0x123c12d4023977e)) (q (w 0x124c167802581fe 0x1cf42958393103a 0xae43587551036 0x1fc0ab83930049) (w 0xb0201dc84703ba 0xec3cc85ad0466 0xac40e849305f2 0x1d5443581a90042))) (q (q (w 0x21c442387ef003a 0x289c2b1887310d2 0x1cf4306863b12ee 0x8600180051036) (w 0x93a020c215103d 0x26d435680a90466 0x5fc28385e28097 0x6c2d680ab016e)) (q (w 0x26d409e82c10b2e 0x13c16381d90586 0x219c3f7852b126e 0x24343b48869108e) (w 0x25dc3ac892f0c72 0x21ac3aa881b0e7a 0x14fc4f1881c809b 0x13643982df009a)))))) (q (q (q (q (q (w 0x96c08084ad0f95 0xee423807f0076 0x404253843312f9 0x124c4398847021e) (w 0x6c11d80c8809f 0x26d404886ad027a 0x154c3a286d7009e 0x14fc01d881d05f2)) (q (w 0x21c4423804d0056 0x18ec49786390ac6 0x8440d873d0c1a 0x7443580030eaa) (w 0x219200ec00510e6 0xf7c52e806d0cd2 0x17e41a6808f0043 0x21844bb8a2710e2))) (q (q (w 0x29c404281d28057 0x30201dc0ff04b6 0x21943458b1d092a 0xf744f3820d0726) (w 0x69c01d813d00da 0x843ca834d1356 0x77c1f183ed07e6 0x219c51b89310ada)) (q (w 0x2512010c4ff108e 0x70c432825b0aea 0x14dc29c8393074e 0x136497853b108e) (w 0xfcc3ca803b059d 0x13429f856d0042 0x134430788610056 0x21c443684ff108e)))) (q (q (q (w 0x18e4486874b10d2 0x25dc513892f0a76 0x860028003003a 0x12b45e280310049) (w 0x3fc12d81010f96 0x1cf44bb8759108e 0x183c43040259036 0x7fc2d380ec8057)) (q (w 0x70c16180010582 0x55a018c2df108e 0xb3a01dc06d06ae 0xd34015803b0062) (w 0x13fc272818d0bf2 0x25dc513886910da 0x21ac012813d00da 0x24bc31c88730eaa))) (q (q (w 0x14438801d0042 0x124c32e401d8006 0x164c20282c5091a 0x25dc3ac85a90b62) (w 0xb144ee402181fe 0x16a428c85f30926 0xfc06a402581fe 0x134430803184ea)) (q (w 0x42c01080250a7e 0x211c43387ef09a2 0x1de438a801d10e2 0x144bb8759121a) (w 0x8dc06a40218006 0x1d642d488470b26 0x6142ee402592ee 0x2534250849d05da))))) (q (q (q (q (w 0x211c3f785190be6 0x24343bc87690b52 0x1dc11d80b88077 0x70c430894504ea) (w 0xec29f8539009a 0x26d409e801b004a 0x134437a88650042 0x21a442388670fde)) (q (w 0x243438a8871003a 0xc002892f0c72 0x21c400e85a90046 0x160018005108e) (w 0x52a00ec22311dd 0x214400e884f177e 0xc002885310b6 0x865df89de803b))) (q (q (w 0x38402f818f1291 0x11dc0ef82e1058a 0x1fec563829d036e 0x18d448686b5021e) (w 0x22cc455802112ee 0x76001801d021e 0x8642e805910b5 0x210a011c9e507bd)) (q (w 0x1c04000831f048e 0xc2420286e5125e 0x23743ef84ad178a 0x1f8a012c10101fe) (w 0x11dc16283090272 0x26cc14e81b7095a 0x243435a80ff1076 0xbf41a284ce8077)))) (q (q (q (w 0x1dec1fa404d8066 0x2eac22982e306a2 0x7d420286e90c56 0xa8c152848d0fce) (w 0x124c1dd80e501c6 0x12f4342822d08f6 0xec02686e5122e 0x1c5435a80ff177e)) (q (w 0x24bc380890d0ed2 0xee00280030ac6 0xcd2027c4710611 0x13c372868501ca) (w 0x84012803b01fe 0x236201dc005003a 0x244c000831f074a 0x114c1bc80bd0872))) (q (q (w 0xeec072848d080a 0x12f423d86850926 0x11d402786e5122e 0x24343b487150202) (w 0x84012892f0e02 0xc002801d01fe 0x24e4398401d8076 0x181c2cc81d0804b)) (q (w 0xd2a01dc55513f2 0xbba027c9291336 0x14626789870316 0x1b8c141855502b1) (w 0x14ec33488950002 0xeac3df8463125e 0x158c07286e51166 0x23745df89b51086))))))) (q (q (q (q (q (q (w 0x14c0c5802280a7 0x1efc231866900da 0x39437288b30756 0x8e5df8843136a) (w 0x1dc104820504a5 0x6ac165405384aa 0x26d4306815100de 0x118c036804e80ab)) (q (w 0x14c02a87a3112a 0x1efc372802311aa 0xeac39e80e501c2 0x210c40d89b50cd2) (w 0x22fc40588b3177e 0x148a011c021003a 0x17140ac40558712 0xd144fc83210dbe))) (q (q (w 0xa742ab40598aaa 0x20f42ce883280bb 0x170c202805d106e 0x12c431e8059099e) (w 0x33c29d890d0d6a 0x26d44978639027a 0x2944522878880b3 0x1f9c419835300ee)) (q (w 0x226456c88db1072 0x243438a80590dca 0x18e409e801b0e02 0x145df89b5125e) (w 0x1cec02840598006 0x176037848080a3 0x1562aa805512a9 0x186442c8377002d)))) (q (q (q (w 0xf7c02a83b3097a 0x1743c883fb07ba 0x2b6406f88390fce 0x16402886e51132) (w 0x18e409e806d0036 0x24bc4da86b50e2a 0xc2b18bbf121a 0x53c4574017800a)) (q (w 0x15630788031176 0x2244446888b0445 0x140018bbf00aa 0x740108023002e) (w 0x10c02e826c80ab 0x20fc00886db01ba 0x6c1e088031176 0x1ee4231804e8023))) (q (q (w 0x10e41d879d01ae 0x10c58384c305ed 0xd341af801101a6 0x243435a83d1055e) (w 0x4f40368977144e 0x26d4067892f0c72 0x840118017000a 0x740018bbf00aa)) (q (w 0x2b641d2883e8023 0x5c00280110dca 0x18e400e80210046 0x460018bbf125e) (w 0x203c46081cb112d 0xf41a54017916a 0x58400b8929013a 0x1743e087a508c6))))) (q (q (q (q (w 0x35c10086e50fc2 0x23421d80f301ba 0x1ad431c8bbf108a 0x24bc4da806d0036) (w 0x203c45a8669121a 0x7401180111182 0x5dc33d40118042 0x924043842701e2)) (q (w 0x13401b8856802f 0x20b446980e50dca 0x14001885b10a6 0x118c213839c8043) (w 0x39406b86e50f7e 0xc32011c0cf1086 0x23ec03b8a45086a 0x44201bc4bd07aa))) (q (q (w 0x93c16f80710a42 0xa9401b89e7107a 0xf8c24983bb0546 0x1e4448b84bd045a) (w 0x37c41c87e700ba 0x1c5402686e515b2 0x4f400d806d0e02 0x84011892f0c72)) (q (w 0x744da890d0d6a 0xc0028011177e 0x14cc0af839c8043 0x27f44ff82df1026) (w 0x297c20d81b7099e 0x109c01982fd0bce 0x20e4111883e806f 0xdc3728ad911b6)))) (q (q (q (w 0x1400880230042 0x18e4067890d0d6a 0xc5df89b5125e 0xc4c3724011803a) (w 0x4442280e501ae 0x4600e8bbf136a 0x2e144fe80690645 0x279a00ec42714be)) (q (w 0x7437281bb0346 0x29c494401d819e 0x864f386250f22 0x8e421827b16c9) (w 0xb9c459810f177e 0x213a01bc01110b6 0x277c47a803d8dea 0x213a021c90d0d6a))) (q (q (w 0x4ca026c7eb082e 0x201c47a8091054a 0x1dc02682e7011a 0x243435a82bd0a4e) (w 0xdc021813d136a 0x17ac5df892f0c72 0x6fc3d6404d8022 0xf441af882d01ae)) (q (w 0x124073404f819e 0x24415387e70152 0xb9c40388f50d5a 0x6c026840d009e) (w 0x10c4da813d00da 0x243449786b50c72 0x442f5844f177e 0x64410b4043806e)))))) (q (q (q (q (q (w 0x2b6455b8373021a 0x214c427882d11a6 0x251a026c0050006 0x26d4356809101be) (w 0x23d415289df1072 0x134173808d100e 0x18e431a82bd177e 0x243449789770d6a)) (q (w 0x1401b80430dca 0x4201bc0110bd6 0x43c48c4043807a 0x90441b404f93be) (w 0x2a4024801b04da 0x24409e827b02de 0x13c12b89b50d5a 0xb9c403809901ee))) (q (q (w 0x24bc31c844f0086 0x17ac48686b50606 0xde5df80370022 0x10e42d82bd0099) (w 0x13c56c86f5106d 0x18d401b86e50086 0x24bc4bb86b50c72 0xde0088bbf121a)) (q (w 0x10e26d84d90be5 0x226c3bb80ad0439 0x1fac2f584b50246 0x9bc42580cf105a) (w 0x179c18484cf065e 0x11d4008800305fa 0x2efc4698005006e 0x2fdc12c404d81fe)))) (q (q (q (w 0x226c31a82f5015a 0x1b94072897716ca 0x21440028011009a 0xc429885b0fd6) (w 0x1365df88d3105a 0x2efc416847f136a 0x15621286e4809f 0x2efc416804d009e)) (q (w 0x3ac0748012809b 0x213407f83ad0bce 0x3cc47a827b099e 0xb9c5b2803305fa) (w 0x1b92009c90d0d6a 0x2d9404c80130252 0x445df804d05ce 0x13e00280370006))) (q (q (w 0x10140cf837908a5 0x124c09c848d0176 0x1f9c25e89170d0a 0x3fc085804f11ea) (w 0x1c0431c87150d6a 0x24343bc8043125e 0x2d9404c80130dca 0xdc5df804d05ce)) (q (w 0x4e00180050022 0x26d415180a9128d 0x8c13d86ad0122 0x6bc3bc80430026) (w 0xb9c520890d16ca 0x140088bbf009a 0x1444bd882e8023 0x21940ba8a57177e))))) (q (q (q (q (w 0xc0028011108e 0x2b3c3978a948027 0x88c43640238932 0x1441a85eb0026) (w 0x44434887110ce 0x39406a40138006 0xec0fd8040806f 0xc3c0128bc5095a)) (q (w 0xc60188872804b 0x40408587cb004a 0x211c43387ef01fe 0x21ca012c90d0e2a) (w 0x20bc00e803f04ea 0x4f40008077063e 0x1c5431c8025136a 0x219c3f7890d125e))) (q (q (w 0x440168003108e 0x444308013000a 0x44015886c803b 0xcb43f8401d803a) (w 0x21c053894b0c4a 0x960168a71074e 0x944f2892903c1 0x7401683a713ce)) (q (w 0x4c0018011000a 0x10145d586e4803b 0xc42568bc50612 0x3fc080810b0f96) (w 0x21a442388670fde 0x24bc380890d0e2a 0xae18f82fc804b 0xac3728ad917fd)))) (q (q (q (w 0x1400980250002 0x744978639099e 0xbf2012c0030022 0xdc0664017802e) (w 0x9443080170dca 0xc26780050026 0x1dba002c011003a 0xe042768065026e)) (q (w 0x15b2009c3990023 0x1200bc5430776 0x9e4578401d82aa 0x1dbc1cd813701c6) (w 0x24bc37381710026 0x13b42078977144e 0x1b845d580110702 0x24bc380838109da))) (q (q (w 0x4e1da80d08023 0x41fd80a50b05 0x59c27e84ff04ca 0x101c0098499092e) (w 0x91c036834d06a2 0x3940148a7312d2 0x445e18bbf105e 0x25dc3b487010a76)) (q (w 0x219412d890d125e 0xb64001886910ce 0xe04276801d10e2 0x25a407c4011800a) (w 0xc1c085ff09da 0x2c62009c005003a 0x31c4f583fb095a 0x169c2d480850e86)))))))) (q (w 0xe8427085dd0002 0xb644348b95108e 0x20bc1c084ed10e2 0x740018005177e) (w 0x25869a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,174),(1,136354945564858),(2,136352328269856),(3,33067857354168633469377840186987115144480955891746),(5,75264155630656302309892268),(6,13355924648405873598509),(7,33067857354168633469377841093755266830647962124320),(8,136354073149626),(9,136353267843258),(10,1382809556954843590091062292451449501923950624),(11,13577312603838975025229),(12,247603725516224686323537100806),(14,136352328269889),(15,113255536582688),(16,2620650656996872815352320560933963897328025616),(17,62567150603373978463764502),(18,7626953608758866437536586021101639),(19,12214755382),(23,13892722831),(25,986406528108871734),(26,344405803064018587364684239058294736863377),(28,114363102445713),(30,981886981737234464),(31,123615579906902096089448458),(34,14362787926),(35,113255536394262),(37,2332742053813708535521707353702426),(41,18777373877036475300431007980816818182),(42,963872578529919002),(43,9335174019114646044786),(45,15772475506),(49,2292159897099179113822144528908310),(51,2332724719933850299396277808660506),(53,16174686353),(57,1080983771161509920),(67,14698537099),(73,9187577556224219463794),(77,963883582437646368),(83,581898015011997952937150177394),(87,1288059732145324039),(90,616566683045909678281632178202),(99,138551351017505),(101,1139547609687883890),(106,12885426230),(109,7383693401798483610300884095459404),(119,5050914268422475807027588722065434),(124,442401),(125,120402362163232),(130,193521630543949),(140,131955221250102),(141,15503515783),(144,1121520566324584562),(149,942134),(150,51509958133631061579194132508990128138),(151,309519467896958272198691831840),(152,202317723639887),(163,1288079526508888075),(166,1751918947952836614),(174,1824007879146037254),(179,930968390707639553604031447112),(185,91819019944070),(188,124804368777350),(189,111234457600773039487164461),(190,138554908246131),(191,14905419600110310195234),(192,9298240006262598221958),(196,136905640968306),(204,1121523315976560841),(205,1121528812595175600),(212,1612345298024603689),(214,9335174021863693795442),(216,2028439050418674239997403782651926),(220,42041886290876859221802490538449584326),(221,581898014753648958112138977303),(228,1751932143837470730),(244,188022327394359),(247,1121528813870252205),(248,309519770349819128640803627040),(254,1450127),(271,1085496718383620314),(274,117659959230487),(276,856725236208682401443369926682),(291,188022327492663),(293,9335174030111171895410),(294,9335043395481851289746),(298,247611886540355916106073128992),(299,450647957179637375412354629649),(308,1135012671697158205),(324,1139543212648104124),(326,15503794342),(333,5050914268421664474547519075311648),(341,20771621605576233774097302412889178144),(346,35738154827808),(351,41875732783973988881666786822137716850),(361,777502511240898437642916806682),(362,9335151500564605853842),(364,12886081569),(365,1712160),(366,114859759342597481028821024),(383,292766964819116057),(396,539799892283066741510212100118),(397,129207784562827),(405,921139219441970303187357696050),(408,64475265903537215234865257122017591328),(409,1441187618644951072),(412,981847946524098582),(419,13355924648407215857675),(423,21925134060230659347520827065118335169569981939718),(429,1085496717511106767),(434,8634112156672665083962),(448,1761313),(449,4612194975767178207264),(454,19109802622441666067871925993744891930),(456,136901681160278),(468,72543592795026647973068855),(469,409860005374984217),(471,1058466322848489614),(475,16174932113),(485,30226503153601753920045079),(517,8486484108109022879766),(522,12470404365078758055954),(529,9187564043225038971025),(534,120410684416114),(541,708177872841491424612241301536),(549,72542633289618535737647137),(556,39881586432819927529369380045145423904),(558,1135039612953878740),(567,6715263409010675810327),(578,9335174026812368273522),(600,14832845015),(605,66528239034471),(607,193520221159456),(608,23622975520),(614,129208120270962),(615,15705358563),(616,15436898419),(617,15705333875),(630,14362001441),(633,626472923849592661209804882034),(663,7896026202248860622902),(664,58830449360938),(708,68725584298016),(717,950361788171845811),(719,1139547610090717298),(722,1630431714076123171),(735,139104933027954),(736,136905641074802),(746,4612199478817049763854),(762,981884784526180375),(766,563012080190840849),(774,432),(775,7583948832),(794,3449143),(795,3481969),(796,3514655),(797,3547451),(819,139102986346675),(820,50031738748942),(855,1080966170586767418),(856,916146359274931756155043266610),(859,616566985867709920896671506464),(863,3547457),(879,927841588460568591),(882,14362820694),(890,8389353504),(896,3514711),(898,3383643),(911,1139547609016713330),(925,16980517099),(926,3416427),(932,1121528813870399654),(936,9335043403177761505394),(940,3449203),(947,1441187618846343197),(951,56630687948822),(955,2147663886),(986,1085494517279613073),(1037,3408064),(1038,753696),(1040,1017933926604423282),(1045,1139543212648366256),(1100,981902378725490711),(1118,1139547610761887858),(1138,1736913),(1140,9298280541963685626063),(1143,1080983769819512859),(1152,15772377295),(1158,413),(1160,71032878391039350506381512),(1163,655392),(1169,1058466873409683663),(1173,3547423),(1175,428),(1178,10551947485561072607287),(1184,1135026966689980494),(1194,1139543212648366288),(1201,517946396431958042),(1204,5839044663),(1211,420),(1221,9187527987483609186358),(1222,1135009366786129952),(1223,3416445),(1224,1139547610090455154),(1239,132505111175335),(1246,132505379938449),(1255,113812741693455),(1259,120410684850290),(1263,981886985562406939),(1269,1058466322848465038),(1271,990912325082046578),(1274,1080977172481056822),(1280,71032952232058840738758770),(1284,11585073225236054728730),(1297,1139547610493157490),(1299,3449191),(1304,1810632),(1319,544751652661659300328564228240),(1321,117661570228358),(1323,50031738748950),(1328,1585317101915709472),(1329,35737886392352),(1340,43982612807694),(1344,139104597278893),(1348,1080977172749303840),(1352,1121528813870252208),(1393,1044962121035858055),(1410,1040455772629491847),(1420,1139544862251368668),(1429,1121530463808970936),(1444,792729751214448679),(1446,9298280541963685781712),(1449,117112015798416),(1476,9335137998015014060238),(1482,12886179873),(1488,12886147105),(1495,927825093705998360),(1503,183),(1514,9187564043226314358990),(1526,1135044009724444696),(1528,2039961),(1530,193),(1536,187),(1537,121510733349021),(1538,1080983771161509969),(1545,2040023),(1556,1135039612953878729),(1557,238046415077390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x21aa014c3fb0071 0x59c4918105002e 0x12ec0638437095a 0xa4436844b09fe) (w 0xd441238405004a 0x1da43808635069a 0x25dc4b487150e96 0x21a45ca890d125e)) (q (w 0xe04276887105b2 0x4c5df882f0022 0xe00e8003000a 0xad416f838b0511) (w 0x164aa882b0402 0x2fc40be8273149d 0xb7c1348b2b043e 0x80453182b50526))) (q (q (w 0x1416d81ef1522 0x2a42002c0030a26 0x11844de401180d6 0xb6c00840138006) (w 0x8aa002c003000a 0x7bc54889af03f2 0x134c3a482db002f 0x4400ec003000a)) (q (w 0x745ea80130006 0x16001800509a6 0x6f41468a310ea1 0x288c0f78a91002e) (w 0x2d4c47240138a26 0x16c5a640178026 0x117200ec003002e 0x16c00b801d16a6)))) (q (q (q (w 0xa00ec003000a 0x294a008c01d0022 0x6e400582d50012 0x144c2f48a810e3e) (w 0xa4c1008a628013 0x2c5df82be8017 0x111421f85e90012 0x444de85c108c2)) (q (w 0x144c002805b003a 0x22ec03340058006 0x301447788911006 0x241d58bae8013) (w 0x2efc0138a89180a 0x26002800308d2 0x1b9419c80e50255 0x24343a540098012))) (q (q (w 0x2448b400b8262 0x4610483328013 0x3ba00ec6af1095 0xbfc3d94025816a) (w 0x12c4065846905be 0x43c01283e900aa 0x245c4fa8c05003a 0x1bd446b4025977e)) (q (w 0x25041c1402987d2 0x740148891112e 0xa64008401d980a 0x5fc0bd83308023) (w 0xb740ae814d0e6e 0x1e405740298212 0xa402d82288057 0x263c0a380110056))))) (q (q (q (q (w 0x1afc49587050c6e 0x1c8438a871b0e2e 0x215c4168499097e 0x21443f5885d1096) (w 0x1bd4422402989ba 0x295c06b8bec8057 0x394031402d8b12 0x203c460802d0dca)) (q (w 0x162446b88970b12 0x742ec80290056 0xaac456401d804a 0x1fec00185d900b6) (w 0x22d442788af1152 0x140048025003a 0x1d02002cbbf0006 0x14ac06d81dd0392))) (q (q (w 0x14c439e8a61028e 0xe6440d87150c72 0xd9442a890d125e 0x1c02540099096) (w 0x289c39e800f0352 0x223c4bb881b098a 0x1764446888b0fea 0x131400a40078006)) (q (w 0x564c6884e801f 0xb4c14082011691 0x411b838d04aa 0x211444b88c1101e) (w 0x19a4087806d0dea 0x183431d89770c6a 0x20dc0f888b4803b 0x2e2400a801d1152)))) (q (q (q (w 0xea200ac4d10a4e 0x183c001883f0536 0x12400c401d802a 0x258c06e82e105c6) (w 0x1fd441980111412 0x6c00e888b1122 0x1ad452b8669021e 0x54306863b121a)) (q (w 0x1400a8a8900e6 0x304c04d4015977e 0x155445e4019905a 0x1bd440e88450926) (w 0x2264205401d926a 0x24bc31c801d004b 0x1eca00ecc130dca 0x295c1d580e50722))) (q (q (w 0x6400e88891066 0x540018bbf000a 0x295c0728118802b 0x1cc5448c130dca) (w 0x565df8003002a 0x158c427803d0011 0xcac26a83ca8013 0x282401f82e10eca)) (q (w 0x9c0a385a5046e 0x43c52b86f5000e 0x1d6449786390bb2 0x1cf4306863b12ee) (w 0x242b180031036 0x37418c87b6800f 0x20dc227841508d2 0x1b94208812c8033)))))) (q (q (q (q (q (w 0xfc21b86f70032 0xd1c00686b10b2e 0x22b412a8237098a 0x1fec4548889106e) (w 0x18d400480071156 0x206c39e89770eb2 0x2c02940078006 0x169450482e3069e)) (q (w 0x43c306863b004e 0x263348a570036 0x223c008800f1411 0x222c44887f51066) (w 0x43c37a8009111a 0x18ec48686b50bb2 0x1c54480730c1a 0x14001881b0e7a))) (q (q (w 0x7a2003c015177e 0x1c0460986e506a6 0x214c425882d125e 0x230440783ca8013) (w 0x295c37a8845112e 0x2426784b109e6 0x18e40d6843a8013 0x2437286f5125e)) (q (w 0x943724009899e 0x1c00488891826 0x2efc0028003002a 0x1e6098002800b) (w 0x9c07280470dc9 0x265df80070dca 0x5c01a87b513ad 0xafa005c3210496)))) (q (q (q (w 0x144c10d87b51402 0x11bc36f8776801b 0x2c00680fb1066 0x240028bbf0642) (w 0x2e00386e50006 0x15c3e382930ecd 0x3ec08c400d895a 0x1400386e50016)) (q (w 0x10b41264007977e 0x20b4006859f1322 0x4bc422400b8066 0x1b9441c84750016) (w 0x133c48686b50066 0x1b941a9876f0376 0x2e41d88330066 0x363bb89cf122d))) (q (q (w 0x43c39085f51855 0xdd2007ca790982 0xebc4f5834b014e 0x26442cd859e8023) (w 0x5e5828000802b 0xa000c4230001 0xd34006401997ea 0x304c02280e512d2)) (q (w 0x112006c01904ee 0x9dc0068c13003e 0x2fc45d0400d8032 0x645fa800d0037) (w 0x645fa801a801b 0x7f41a4819a8037 0x761ad80111222 0x7e2ea806d0045))))) (q (q (q (q (w 0x24a011c4990d6d 0x4841a540258312 0x66400b831b0302 0x1a00bc485099a) (w 0x124c58c400797ea 0x199c60980568053 0x564c8801504ce 0x2b8a015c82111d1)) (q (w 0x5cc3a4402d8236 0x30a460189ef02f2 0xb6289802d010e 0x211441b84990705) (w 0x2fd4417882d107e 0x340134031801a 0x14ba01bcbbf006b 0x304c008883717e2))) (q (q (w 0xdc00a84cf105a 0x3a008c019001a 0x1e441f98bf11202 0x133c008806d005e) (w 0x20b400c8037002a 0x82007c00d107e 0xc42fe8033074e 0x20b45fa882f006e)) (q (w 0x340078845107e 0xdc00c85d908b2 0x345fa800f108a 0xbc2fe87908023) (w 0x20fc00788450022 0x345fa882f105a 0xa440e400f977e 0x3c01b80170b7e)))) (q (q (q (w 0x116442240118032 0x5c5fa85d90022 0x3400c800f006e 0x3e00680f9177e) (w 0x20dc5f88225003d 0x20bc01a8c13003a 0xc39d8845105a 0x46006800f17ea)) (q (w 0x9c26681990049 0x2fd40018011001a 0x3fc01589de8023 0xd400a884504ae) (w 0x3c00183b70f22 0x20f44168bf5105e 0x56008800d099e 0xa4c3d582250361))) (q (q (w 0x4c5118bf107c6 0x20e43f3882d105e 0x13742b1898b006a 0x340018c130002) (w 0x600a800f17ea 0x20dc252802d0f8d 0x442280230d6e 0x44416882f001e)) (q (w 0x340018035002a 0x3407c8bbf17ea 0x345fa80d48003 0x14004800a8007) (w 0x40068bf5177e 0x1a002c0190006 0x6c00280030002 0x1802))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h23 h48 h55 h59 h61 h95 h97 h102 h108 h112 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4007,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1182,(R (R Z2059 u102 102) u112 112),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z332,Z4095,Z332,Z332⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3517⟩,⟨(R u15 Z621 15),Z1535,Z2653,Z3722⟩,⟨(R u82 Z902 82),(R u34 Z1815 34),(R (R Z2909 u119 119) u128 128),Z3881⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4028 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1224,Z2096,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,Z1404,(R u48 Z2343 48),Z3578⟩,⟨(R Z665 u79 79),(R u95 (R Z1600 u79 79) 95),Z2692,Z3764⟩,⟨Z964,Z1874,(R (R Z2960 u123 123) u125 125),Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4047,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1260,(R u98 Z2148 98),Z3372⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,Z1447,(R u48 (R (R Z2460 u44 44) u47 47) 48),Z3620⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1719 34),Z2755,Z3810⟩,⟨(R u82 Z1009 82),Z1958,Z2994,Z3939⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4067,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1305 18),(R u108 Z2252 108),Z3462⟩,⟨(R u15 Z529 15),Z1501,Z2604,Z3680⟩,⟨Z814,Z1778,(R (R Z2805 u102 102) u114 114),Z3847⟩,⟨(R u18 Z1088 18),(R (R Z2010 u111 111) u119 119),(R (R Z3094 u44 44) u59 59),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1200,Z2067,(R Z3228 u125 125)⟩,⟨⟨Z345,Z4104,Z345,Z345⟩,(R u95 Z1368 95),(R (R Z2323 u111 111) u125 125),Z3546⟩,⟨(R u15 Z631 15),Z1540,Z2664,Z3739⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2920,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1228,Z2103,Z3321⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1415,Z2361,Z3591⟩,⟨Z718,Z1623,Z2719,Z3774⟩,⟨(R u18 Z972 18),Z1893,Z2966,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4051,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1277,(R u108 (R u98 Z2158 98) 108),Z3399⟩,⟨⟨Z489,Z4157,Z489,Z489⟩,Z1464,Z2512,Z3637⟩,⟨(R u15 Z780 15),(R u98 Z1736 98),Z2762,Z3823⟩,⟨(R Z1044 u23 23),Z1971,Z3001,Z3945⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4073,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,(R u82 Z1319 82),(R u108 Z2259 108),Z3467⟩,⟨Z542,Z1506,(R (R Z2620 u55 55) u59 59),Z3689⟩,⟨(R (R Z828 u79 79) u112 112),Z1789,Z2875,Z3858⟩,⟨(R u82 Z1109 82),(R u48 Z2019 48),(R (R Z3119 u123 123) u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4017 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1212,Z2080,(R u63 Z3266 63)⟩,⟨⟨Z383,Z4110,Z383,Z383⟩,(R Z1391 u123 123),(R (R Z2328 u111 111) u125 125),Z3559⟩,⟨Z637,Z1546,Z2673,Z3749⟩,⟨Z937,(R u108 (R u98 Z1840 98) 108),(R (R Z2933 u59 59) u61 61),Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1241,(R Z2114 u97 97),Z3327⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1432,(R (R Z2376 u102 102) u112 112),Z3602⟩,⟨Z722,(R Z1630 u31 31),(R (R Z2726 u55 55) u61 61),Z3791⟩,⟨(R u18 Z982 18),(R (R Z1901 u97 97) u102 102),Z2972,Z3926⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4057,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1286,Z2185,Z3432⟩,⟨⟨(R u15 Z513 15),Z4161,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3644⟩,⟨(R u15 Z785 15),Z1754,Z2778,Z3830⟩,⟨Z1070,(R (R Z1984 u47 47) u55 55),(R Z3013 u114 114),Z3950⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4077,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1332 82),(R (R u108 Z2271 108) u112 112),Z3493⟩,⟨Z558,Z1513,(R (R Z2641 u119 119) u123 123),Z3697⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1794 u97 97),(R Z2883 u55 55),Z3863⟩,⟨(R u82 Z1119 82),(R u48 Z2029 48),(R Z3198 u61 61),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4022 u23 23),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1217,Z2089,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z402,Z4114,Z402,Z402⟩,Z1399,(R u48 Z2332 48),Z3572⟩,⟨Z653,(R u127 (R u95 Z1588 95) 127),Z2681,Z3760⟩,⟨Z952,Z1866,Z2946,Z3907⟩⟩,⟨⟨⟨Z172,Z4042,Z172,Z172⟩,Z1251,(R u34 Z2134 34),Z3337⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1438,(R u48 (R (R Z2456 u44 44) u47 47) 48),Z3616⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3800⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z2989,Z3934⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1293 18),(R (R Z2196 u47 47) u59 59),Z3445⟩,⟨⟨(R u15 Z519 15),Z4165,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u95 Z1484 95),(R u34 (R u18 Z2560 18) 34),Z3661⟩,⟨(R u48 Z793 48),Z1768,Z2788,Z3837⟩,⟨(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),Z3071,Z3956⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4083,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1343,Z2283,Z3500⟩,⟨(R Z588 u44 44),Z1521,(R (R Z2645 u119 119) u123 123),Z3716⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1800 34),Z2901,Z3873⟩,⟨(R u95 Z1160 95),Z2044,Z3220,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4009,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1196,(R (R Z2063 u102 102) u112 112),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z333,Z4097,Z333,Z333⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3521⟩,⟨(R u15 Z622 15),Z1536,Z2654,Z3724⟩,⟨(R u82 Z903 82),(R Z1824 u44 44),(R (R Z2910 u119 119) u128 128),Z3882⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4029 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1225,Z2097,Z3317⟩,⟨⟨(R u1 Z411 1),Z4121,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1407,(R u48 Z2344 48),Z3579⟩,⟨Z671,Z1606,(R Z2697 u114 114),Z3765⟩,⟨Z967,Z1875,(R (R Z2961 u123 123) u125 125),Z3916⟩⟩,⟨⟨⟨Z194,Z4048,Z194,Z194⟩,Z1268,(R u98 Z2151 98),Z3384⟩,⟨⟨Z469,Z4154,Z469,Z469⟩,Z1452,Z2488,Z3632⟩,⟨Z777,(R u34 Z1720 34),Z2756,Z3813⟩,⟨Z1023,Z1959,Z2995,Z3941⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4068,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1306 18),(R u108 Z2253 108),Z3463⟩,⟨(R u15 Z530 15),Z1502,(R (R Z2615 u55 55) u59 59),Z3683⟩,⟨Z815,Z1779,Z2859,Z3848⟩,⟨(R u18 Z1089 18),Z2011,(R (R Z3096 u44 44) u59 59),(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1202,Z2070,(R Z3229 u128 128)⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,(R u95 Z1372 95),(R Z2324 u111 111),Z3547⟩,⟨(R u15 Z632 15),Z1541,Z2665,Z3745⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 (R u98 Z1836 98) 108),Z2921,Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4033 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1229,Z2106,Z3323⟩,⟨⟨(R u1 Z421 1),Z4127,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1424,Z2362,Z3595⟩,⟨Z719,(R Z1627 u31 31),(R (R Z2721 u55 55) u61 61),Z3784⟩,⟨(R u18 Z973 18),Z1894,Z2968,Z3923⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4053,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1280,(R u98 Z2160 98),Z3412⟩,⟨⟨Z497,Z4158,Z497,Z497⟩,(R Z1468 u31 31),Z2513,Z3639⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2767,Z3826⟩,⟨(R Z1046 u23 23),(R (R Z1979 u47 47) u55 55),Z3003,Z3946⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4074,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,(R u82 Z1322 82),(R u108 Z2265 108),Z3488⟩,⟨Z547,Z1507,Z2623,Z3690⟩,⟨(R u18 (R u1 Z833 1) 18),Z1790,Z2878,Z3859⟩,⟨(R u82 Z1113 82),(R u48 Z2020 48),Z3177,Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4018 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1214,Z2083,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z386,Z4111,Z386,Z386⟩,Z1394,Z2329,Z3560⟩,⟨Z643,Z1547,Z2678,Z3756⟩,⟨(R Z938 u23 23),Z1852,(R (R Z2934 u59 59) u61 61),Z3902⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1242,Z2117,Z3328⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1433,(R (R Z2377 u102 102) u112 112),Z3613⟩,⟨Z723,(R Z1631 u31 31),Z2732,Z3793⟩,⟨(R u18 Z983 18),(R (R Z1903 u97 97) u102 102),Z2977,Z3928⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4059,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1287,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3434⟩,⟨⟨Z516,Z4162,Z516,Z516⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3649⟩,⟨(R u48 (R u15 Z786 15) 48),Z1763,Z2779,Z3831⟩,⟨Z1071,Z1985,(R Z3015 u114 114),Z3951⟩⟩,⟨⟨⟨Z307,Z4078,Z307,Z307⟩,(R u82 Z1334 82),(R (R u108 Z2275 108) u112 112),Z3495⟩,⟨(R Z559 u79 79),Z1514,(R (R Z2642 u119 119) u123 123),Z3703⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1795 u97 97),(R Z2884 u55 55),Z3864⟩,⟨(R u82 Z1120 82),(R u48 Z2031 48),(R Z3199 u61 61),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4023 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1218,Z2091,(R u63 Z3271 63)⟩,⟨⟨Z403,Z4116,Z403,Z403⟩,Z1400,(R u48 Z2333 48),Z3574⟩,⟨Z654,(R u127 (R u95 Z1592 95) 127),Z2682,Z3761⟩,⟨Z961,Z1867,Z2947,Z3908⟩⟩,⟨⟨⟨Z184,Z4044,Z184,Z184⟩,Z1254,(R u34 Z2135 34),Z3339⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1439,(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3617⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z3801⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),Z2990,Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4063,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1297 18),(R u108 Z2198 108),Z3456⟩,⟨⟨Z522,Z4166,Z522,Z522⟩,(R u95 Z1485 95),(R u34 (R u18 Z2561 18) 34),Z3663⟩,⟨(R u48 Z795 48),Z1769,Z2794,Z3840⟩,⟨(R u18 Z1082 18),(R Z2006 u111 111),Z3086,Z3957⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4087,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1344,Z2285,Z3503⟩,⟨(R Z590 u44 44),Z1525,(R (R Z2646 u119 119) u123 123),Z3718⟩,⟨(R u18 Z890 18),(R u34 Z1802 34),Z2904,Z3874⟩,⟨Z1161,Z2047,Z3221,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4010,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1197,Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,(R (R Z1366 u31 31) u59 59),Z2307,Z3524⟩,⟨Z628,Z1538,Z2655,Z3733⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R Z2911 u128 128),Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4030 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1226,Z2100,Z3318⟩,⟨⟨(R u1 Z414 1),Z4122,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1412,(R u48 Z2345 48),Z3582⟩,⟨Z690,Z1617,(R Z2699 u114 114),Z3769⟩,⟨Z970,Z1877,(R (R Z2964 u123 123) u125 125),Z3917⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4049,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1271,(R u108 (R u98 Z2154 98) 108),Z3385⟩,⟨⟨(R Z484 u2 2),Z4155,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1453,Z2499,Z3633⟩,⟨(R u15 Z778 15),(R u34 Z1723 34),Z2757,Z3816⟩,⟨Z1032,Z1962,Z2997,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z275,Z4069,Z275,Z275⟩,Z1311,(R u108 Z2257 108),Z3464⟩,⟨(R u15 Z531 15),Z1503,(R (R Z2616 u55 55) u59 59),Z3684⟩,⟨Z817,Z1780,Z2871,Z3849⟩,⟨(R u18 Z1094 18),(R u48 Z2013 48),(R u108 Z3111 108),(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1203 u23 23),Z2076,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z377,Z4108,Z377,Z377⟩,(R u95 Z1378 95),(R (R Z2325 u111 111) u125 125),Z3551⟩,⟨(R u15 Z633 15),Z1542,Z2670,Z3746⟩,⟨Z917,(R u98 Z1837 98),Z2922,Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2109,Z3324⟩,⟨⟨(R u1 Z423 1),Z4128,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1429,Z2365,Z3596⟩,⟨Z720,(R Z1628 u31 31),(R (R Z2722 u55 55) u61 61),Z3787⟩,⟨(R u18 Z974 18),Z1898,Z2969,Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4054,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1282,(R u98 Z2163 98),Z3417⟩,⟨⟨Z498,Z4159,Z498,Z498⟩,(R (R Z1469 u31 31) u61 61),Z2525,Z3641⟩,⟨(R u15 Z783 15),Z1746,Z2768,Z3828⟩,⟨Z1053,(R (R Z1982 u47 47) u55 55),Z3004,Z3947⟩⟩,⟨⟨⟨Z300,Z4075,Z300,Z300⟩,(R u82 Z1323 82),(R u108 Z2269 108),Z3489⟩,⟨Z548,Z1509,Z2630,Z3691⟩,⟨(R u18 (R u1 Z836 1) 18),Z1791,(R Z2880 u55 55),Z3860⟩,⟨(R u82 Z1114 82),(R u48 Z2025 48),Z3194,Z3986⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4019 u23 23),Z88,Z88⟩,Z1215,Z2086,(R u63 Z3268 63)⟩,⟨⟨Z388,Z4112,Z388,Z388⟩,Z1395,(R u48 Z2330 48),Z3561⟩,⟨Z650,(R u127 (R u95 Z1583 95) 127),Z2679,Z3758⟩,⟨(R Z940 u23 23),Z1854,(R (R Z2935 u59 59) u61 61),Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1247,(R u34 Z2122 34),Z3333⟩,⟨⟨(R u65 Z443 65),Z4132,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1436,(R (R Z2381 u102 102) u112 112),Z3614⟩,⟨(R u15 Z725 15),(R Z1658 u128 128),Z2736,Z3794⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z2978,Z3929⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4060,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1288,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3437⟩,⟨⟨(R u15 Z517 15),Z4163,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u95 Z1474 95),(R u34 (R u18 Z2551 18) 34),Z3651⟩,⟨(R u48 (R u15 Z787 15) 48),Z1764,Z2781,Z3833⟩,⟨Z1074,Z1988,(R Z3016 u114 114),Z3953⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4079,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1337,Z2276,Z3496⟩,⟨(R Z564 u79 79),Z1515,(R Z2643 u119 119),Z3704⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1796 u97 97),Z2897,Z3866⟩,⟨(R u82 Z1121 82),Z2034,(R Z3200 u61 61),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4024 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1222,Z2093,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z404,Z4118,Z404,Z404⟩,Z1401,(R u48 Z2341 48),Z3575⟩,⟨Z663,(R u127 (R u95 Z1594 95) 127),Z2690,Z3762⟩,⟨Z962,Z1868,Z2948,Z3912⟩⟩,⟨⟨⟨Z185,Z4045,Z185,Z185⟩,Z1256,(R u34 Z2137 34),Z3341⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1440,(R u48 (R (R Z2458 u44 44) u47 47) 48),Z3618⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3803⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),Z2991,Z3937⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1299 18),(R u108 Z2205 108),Z3458⟩,⟨⟨(R u15 Z524 15),Z4167,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u95 Z1487 95),Z2594,Z3665⟩,⟨(R u48 Z796 48),Z1770,(R (R Z2802 u102 102) u114 114),Z3841⟩,⟨(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),(R (R Z3092 u44 44) u59 59),Z3958⟩⟩,⟨⟨⟨Z329,Z4091,Z329,Z329⟩,Z1349,(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨Z612,Z1530,Z2647,Z3719⟩,⟨(R u18 Z891 18),(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z3875⟩,⟨(R u95 Z1163 95),Z2056,Z3222,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4011,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1199,Z2065,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z342,Z4101,Z342,Z342⟩,(R (R Z1367 u31 31) u59 59),Z2320,Z3525⟩,⟨(R u15 Z630 15),Z1539,Z2656,Z3735⟩,⟨(R u82 Z907 82),(R u108 (R u98 Z1827 98) 108),Z2912,Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4031 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,Z2102,Z3319⟩,⟨⟨(R u1 Z417 1),Z4123,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1413,Z2354,Z3589⟩,⟨Z695,Z1618,Z2700,Z3773⟩,⟨(R u18 Z971 18),Z1892,Z2965,Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4050,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1274,(R u108 (R u98 Z2157 98) 108),Z3395⟩,⟨⟨Z486,Z4156,Z486,Z486⟩,Z1455,Z2511,Z3635⟩,⟨(R u15 Z779 15),(R u34 (R Z1729 u2 2) 34),Z2761,Z3817⟩,⟨Z1043,Z1965,Z2998,Z3944⟩⟩,⟨⟨⟨Z287,Z4071,Z287,Z287⟩,(R u82 Z1316 82),(R u108 Z2258 108),Z3465⟩,⟨Z536,Z1504,(R (R Z2619 u55 55) u59 59),Z3686⟩,⟨Z820,Z1781,Z2872,Z3854⟩,⟨(R u82 Z1107 82),(R u48 Z2016 48),Z3112,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4015,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1205 u23 23),Z2077,(R u63 Z3265 63)⟩,⟨⟨Z378,Z4109,Z378,Z378⟩,(R u95 Z1384 95),(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨(R u15 Z634 15),Z1545,Z2671,Z3747⟩,⟨Z926,(R u108 (R u98 Z1839 98) 108),Z2932,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1236,(R Z2112 u97 97),Z3325⟩,⟨⟨(R u1 Z424 1),Z4129,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1430,Z2374,Z3601⟩,⟨Z721,(R Z1629 u31 31),(R (R Z2724 u55 55) u61 61),Z3789⟩,⟨(R u18 Z981 18),(R (R Z1900 u97 97) u102 102),Z2971,Z3925⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1283,Z2170,Z3424⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3642⟩,⟨(R u48 (R u15 Z784 15) 48),Z1751,Z2776,Z3829⟩,⟨Z1065,(R (R Z1983 u47 47) u55 55),Z3010,Z3949⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4076,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1325 82),(R (R u108 Z2270 108) u112 112),Z3491⟩,⟨Z554,Z1510,Z2636,Z3692⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,(R Z2881 u55 55),Z3861⟩,⟨(R u82 Z1115 82),(R u48 Z2028 48),Z3196,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4020 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1216,Z2088,(R u63 Z3269 63)⟩,⟨⟨Z401,Z4113,Z401,Z401⟩,Z1398,(R u48 Z2331 48),Z3564⟩,⟨Z651,(R u127 (R u95 Z1586 95) 127),Z2680,Z3759⟩,⟨Z950,Z1855,(R (R Z2938 u59 59) u61 61),Z3904⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4040,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1248,(R u34 Z2125 34),Z3335⟩,⟨⟨(R u65 Z446 65),Z4141,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1437,(R u48 Z2450 48),Z3615⟩,⟨(R u15 Z729 15),(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3799⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2981,Z3930⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4061,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1290 18),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3439⟩,⟨⟨(R u15 Z518 15),Z4164,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u95 Z1476 95),(R u34 (R u18 Z2557 18) 34),Z3654⟩,⟨Z791,Z1766,Z2783,Z3835⟩,⟨(R u18 Z1077 18),Z1991,(R Z3017 u114 114),Z3955⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4081,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1341,Z2281,Z3498⟩,⟨Z565,Z1516,(R Z2644 u123 123),Z3706⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,Z2898,Z3868⟩,⟨(R u95 Z1157 95),Z2043,(R Z3201 u61 61),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4026 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1223,Z2094,(R u63 Z3273 63)⟩,⟨⟨Z405,Z4119,Z405,Z405⟩,Z1403,(R u48 Z2342 48),Z3577⟩,⟨Z664,(R u127 (R u95 Z1597 95) 127),Z2691,Z3763⟩,⟨Z963,Z1872,(R (R Z2959 u123 123) u125 125),Z3914⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4046,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1259,(R u108 (R u98 Z2145 98) 108),Z3359⟩,⟨⟨(R u65 Z452 65),Z4149,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1441,(R u48 (R Z2459 u47 47) 48),Z3619⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z1714 34),Z2753,Z3806⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),Z2992,Z3938⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3460⟩,⟨(R u15 Z525 15),Z1500,Z2597,Z3670⟩,⟨(R u48 Z797 48),Z1777,(R (R Z2804 u102 102) u114 114),Z3842⟩,⟨(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),(R Z3093 u59 59),Z3959⟩⟩,⟨⟨⟨Z330,Z4093,Z330,Z330⟩,(R Z1362 u31 31),(R (R Z2299 u47 47) u61 61),Z3506⟩,⟨Z618,Z1533,Z2652,Z3721⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1812 34),(R (R Z2907 u119 119) u128 128),Z3880⟩,⟨(R Z1178 u119 119),(R (R Z2058 u102 102) u112 112),Z3223,Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
