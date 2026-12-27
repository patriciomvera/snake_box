import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2209692 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1515681) (lf 1941613) (lf 131956428636256)) (node (lf 927837190414786698) (lf 15906480331) (lf 136904835801273) (lf 927837190414786698)) (node (lf 18143888220177) (lf 14832804051) (lf 117657408552976) (lf 18143888220177)) (node (lf 4058562945234340462606) (lf 778319) (lf 11677769774) (lf 4058562945234340462606))) (node (node (lf 4765048839) (lf 1745097) (lf 1974385) (lf 133056611369066)) (node (lf 5570453523) (lf 936862535504150670) (lf 909407) (lf 5570453523)) (node (lf 1384611) (lf 972895731106496662) (lf 123155503644696) (lf 1384611)) (node (lf 11879702673) (lf 133606435250403) (lf 128655075131446) (lf 11879702673))) (node (node (lf 1812062219) (lf 127007486173319) (lf 16443662563) (lf 1812062219)) (node (lf 5838921751) (lf 132505178595529) (lf 3309863) (lf 5838921751)) (node (lf 8486285992611741450374) (lf 119311441666201) (lf 1875996) (lf 8486285992611741450374)) (node (lf 3825639475) (lf 128108608643271) (lf 13826023502) (lf 3825639475))) (node (node (lf 5301739535) (lf 15638012041) (lf 1990887) (lf 5301739535)) (node (lf 3959644171) (lf 1728595) (lf 3309923) (lf 3959644171)) (node (lf 1400875) (lf 14094516378) (lf 15033720928) (lf 1400875)) (node (lf 12416524441) (lf 136904835670185) (lf 126457662455886) (lf 12416524441)))) (node (node (node (lf 1597575) (lf 581699) (lf 16175177933) (lf 15436914790)) (node (lf 114910844559497) (lf 15906611405) (lf 8255266875) (lf 114910844559497)) (node (lf 15100813465) (lf 16443449557) (lf 128652524994576) (lf 15100813465)) (node (lf 96768768688294) (lf 4722803383716721328160) (lf 131953073193006) (lf 96768768688294))) (node (node (lf 10134610055) (lf 1876181) (lf 132507057856689) (lf 136355683172466)) (node (lf 12013756563) (lf 1712209) (lf 8658034801) (lf 12013756563)) (node (lf 30239724216359) (lf 53332287348761) (lf 131951596797976) (lf 30239724216359)) (node (lf 16174686377) (lf 827491) (lf 548922) (lf 16174686377))) (node (node (lf 10403045515) (lf 1646665) (lf 1099011914909499570) (lf 10403045515)) (node (lf 963870385950048390) (lf 132505178595473) (lf 3350935) (lf 963870385950048390)) (node (lf 7046897705) (lf 136903762026649) (lf 16241279004) (lf 7046897705)) (node (lf 279253966913945622) (lf 15504007367) (lf 1876163) (lf 279253966913945622))) (node (node (lf 3154239495) (lf 129206509478091) (lf 1892535) (lf 3154239495)) (node (lf 279240770828025870) (lf 16309199059) (lf 3277173) (lf 279240770828025870)) (node (lf 58827831894059) (lf 15101305045) (lf 16107462768) (lf 58827831894059)) (node (lf 67623924949035) (lf 4501501009324950700106) (lf 136353267253326) (lf 67623924949035)))) (node (node (node (lf 1335443) (lf 1630403) (lf 7584211023) (lf 16242221170)) (node (lf 7674638256168252850316) (lf 44535523106831) (lf 16376496348) (lf 7674638256168252850316)) (node (lf 352291) (lf 423386749323591750) (lf 10200776728) (lf 352291)) (node (lf 96218677297294) (lf 123709622460577) (lf 12214362166) (lf 96218677297294))) (node (node (lf 13355901063) (lf 56630151012359) (lf 132506990543024) (lf 13355901063)) (node (lf 14228299922) (lf 53331750412305) (lf 3187075) (lf 14228299922)) (node (lf 88859811084653856798556166) (lf 66526963769369) (lf 1335324) (lf 88859811084653856798556166)) (node (lf 1466419) (lf 1908965) (lf 15033172026) (lf 1466419))) (node (node (lf 13624369291) (lf 14564270279) (lf 16712114419) (lf 13624369291)) (node (lf 7969822186296669536392) (lf 132506252353737) (lf 3342661) (lf 7969822186296669536392)) (node (lf 15637749927) (lf 136903761928345) (lf 12215148598) (lf 15637749927)) (node (lf 1515577) (lf 66528037642343) (lf 16241279043) (lf 1515577))) (node (node (lf 113809185431691) (lf 129206509461643) (lf 70926621122649) (lf 113809185431691)) (node (lf 423372451578298382) (lf 16309182611) (lf 83572547584016) (lf 423372451578298382)) (node (lf 128654538793122) (lf 1810637) (lf 16644333688) (lf 128654538793122)) (node (lf 549473243359428634) (lf 130307900334283) (lf 126458199326806) (lf 549473243359428634)))) (node (node (node (lf 1543626759) (lf 11953940565911115726914) (lf 7449960495) (lf 131956831289446)) (node (lf 1812127763) (lf 114912858300615) (lf 1056831) (lf 1812127763)) (node (lf 1400995) (lf 119311441748167) (lf 10201022488) (lf 1400995)) (node (lf 62125695688721) (lf 123709555343520) (lf 123157516910646) (lf 62125695688721))) (node (node (lf 110511187435657) (lf 127007486189767) (lf 67627817787443) (lf 110511187435657)) (node (lf 47832447000599) (lf 62128917192721) (lf 3350935) (lf 47832447000599)) (node (lf 100617059360903) (lf 123709622509769) (lf 1597468) (lf 100617059360903)) (node (lf 92487031319405306755432466) (lf 495453140528414790) (lf 15704342586) (lf 92487031319405306755432466))) (node (node (lf 1140973579) (lf 15638077641) (lf 2040051) (lf 1140973579)) (node (lf 1946378259) (lf 8855446076609906966728) (lf 3162451) (lf 1946378259)) (node (lf 12416524425) (lf 14161633435) (lf 13825064995) (lf 12416524425)) (node (lf 11511308765289616048152) (lf 132506789404841) (lf 117661569302606) (lf 11511308765289616048152))) (node (node (lf 113811198697611) (lf 6241787981) (lf 576527280542384184) (lf 113811198697611)) (node (lf 6509830173) (lf 6241820755) (lf 100065222246416) (lf 6509830173)) (node (lf 61026049777679) (lf 6510338127) (lf 13087653934) (lf 61026049777679)) (node (lf 4228309039) (lf 129758144512170) (lf 136353804124246) (lf 4228309039))))) (node (node (node (node (lf 1138823) (lf 1450145) (lf 16175177963) (lf 133055940280416)) (node (lf 927837190414786694) (lf 14832771277) (lf 1121530463204868280) (lf 927837190414786694)) (node (lf 53328528777233) (lf 16443416787) (lf 123154966773776) (lf 53328528777233)) (node (lf 97318524510351) (lf 1843297) (lf 15369355310) (lf 97318524510351))) (node (node (lf 9597689991) (lf 1876169) (lf 62129722695761) (lf 136355146301546)) (node (lf 10134659219) (lf 114363102478478) (lf 909375) (lf 10134659219)) (node (lf 1876137) (lf 1777753) (lf 15369175064) (lf 1876137)) (node (lf 16174686383) (lf 8634112179769926238370) (lf 131953610063926) (lf 16174686383))) (node (node (lf 5033287691) (lf 7896134315035445444742) (lf 16443662547) (lf 5033287691)) (node (lf 118207768879251) (lf 114912858284177) (lf 3309867) (lf 118207768879251)) (node (lf 8486322021408760414342) (lf 136903762043033) (lf 15435874332) (lf 8486322021408760414342)) (node (lf 7852204085) (lf 15638257863) (lf 14362001475) (lf 7852204085))) (node (node (lf 43433863553039) (lf 1663051) (lf 1990871) (lf 43433863553039)) (node (lf 10403070090) (lf 12470386349580669698066) (lf 3342691) (lf 10403070090)) (node (lf 32438747504683) (lf 1810525) (lf 15435874339) (lf 32438747504683)) (node (lf 16711622825) (lf 9150634525732254580904) (lf 128656685744206) (lf 16711622825)))) (node (node (node (lf 1204363) (lf 614467) (lf 1080994218402152652) (lf 15704342629)) (node (lf 6493974569610265067656) (lf 15906480269) (lf 16443613405) (lf 6493974569610265067656)) (node (lf 15100813457) (lf 16443482325) (lf 131951059927056) (lf 15100813457)) (node (lf 792729753094504590) (lf 4722803383716452892704) (lf 133052584837166) (lf 792729753094504590))) (node (node (lf 11208351879) (lf 1026937276964864194) (lf 132507057660081) (lf 11208351879)) (node (lf 14161240211) (lf 53331750412365) (lf 8658034785) (lf 14161240211)) (node (lf 56628540153895) (lf 66526426882073) (lf 133051108442136) (lf 56628540153895)) (node (lf 132503030800529) (lf 860261) (lf 1597498) (lf 132503030800529))) (node (node (lf 11476787339) (lf 5436416071) (lf 2007157) (lf 11476787339)) (node (lf 6789122479188201341064) (lf 132506252353741) (lf 3178821) (lf 6789122479188201341064)) (node (lf 11879653543) (lf 136904298930377) (lf 16643981340) (lf 11879653543)) (node (lf 279253966913847318) (lf 15503777959) (lf 15436636262) (lf 279253966913847318))) (node (node (lf 5301723143) (lf 15772262603) (lf 1761463) (lf 5301723143)) (node (lf 423372451980984342) (lf 14295916691) (lf 3342709) (lf 423372451980984342)) (node (lf 90068884532266470469812234) (lf 15101305037) (lf 16241279011) (lf 90068884532266470469812234)) (node (lf 67623924949019) (lf 4501501009324950700074) (lf 123159664394326) (lf 67623924949019)))) (node (node (node (lf 1597587) (lf 1663171) (lf 7584210991) (lf 16643981413)) (node (lf 7674638256168252850312) (lf 4058707078566841499718) (lf 1056891) (lf 7674638256168252850312)) (node (lf 417827) (lf 423386749323591702) (lf 10939990040) (lf 417827)) (node (lf 1450033) (lf 123709823844560) (lf 13087719478) (lf 1450033))) (node (node (lf 13356032135) (lf 56630687883271) (lf 132506722107568) (lf 13356032135)) (node (lf 1237015) (lf 62127843434513) (lf 3195139) (lf 1237015)) (node (lf 100617059377319) (lf 123709622509781) (lf 11677319196) (lf 100617059377319)) (node (lf 32439284441139) (lf 1941733) (lf 827450) (lf 32439284441139))) (node (node (lf 13624500363) (lf 15638012103) (lf 16443662549) (lf 13624500363)) (node (lf 7969822190145161576584) (lf 123709085524113) (lf 3162439) (lf 7969822190145161576584)) (node (lf 12416589993) (lf 8265118743802991411352) (lf 475171) (lf 12416589993)) (node (lf 66524279136309) (lf 66527500754985) (lf 16241942642) (lf 66524279136309))) (node (node (lf 96216999387271) (lf 15772246155) (lf 70926621122617) (lf 96216999387271)) (node (lf 1318945) (lf 8929188018558074372242) (lf 9663905808) (lf 1318945)) (node (lf 128654337392778) (lf 15101305045) (lf 100067235512366) (lf 128654337392778)) (node (lf 4501284809600976371738) (lf 130307900334251) (lf 128657222615126) (lf 4501284809600976371738)))) (node (node (node (lf 2617368583) (lf 1646787) (lf 7449927759) (lf 133056342933606)) (node (lf 5570224147) (lf 114912858300559) (lf 1007727) (lf 5570224147)) (node (lf 1466531) (lf 14564384979) (lf 13087473688) (lf 1466531)) (node (lf 11879702697) (lf 1859683) (lf 12214640694) (lf 11879702697))) (node (node (lf 110512261243017) (lf 113812943986823) (lf 549502933931933778) (lf 110512261243017)) (node (lf 3691175955) (lf 123709085573325) (lf 3178789) (lf 3691175955)) (node (lf 127005875364007) (lf 136904298930391) (lf 13825064988) (lf 127005875364007)) (node (lf 100067571941522) (lf 495453140528414758) (lf 16107044922) (lf 100067571941522))) (node (node (lf 1140973575) (lf 14027399305) (lf 2040039) (lf 1140973575)) (node (lf 1946378251) (lf 8265082710607389065360) (lf 3342675) (lf 1946378251)) (node (lf 15637881001) (lf 14765670602) (lf 13825761358) (lf 15637881001)) (node (lf 12416639145) (lf 136905372803273) (lf 123159127523406) (lf 12416639145))) (node (node (lf 113811198697607) (lf 7315628109) (lf 576527280542253112) (lf 113811198697607)) (node (lf 2214797329) (lf 7852433491) (lf 9664151568) (lf 2214797329)) (node (lf 4058562945784431853606) (lf 794719) (lf 113261375242286) (lf 4058562945784431853606)) (node (lf 516151) (lf 1062978719843958954) (lf 15369764960) (lf 516151))))) (node (node (node (node (lf 1204359) (lf 12416589985) (lf 132507057873101) (lf 136354475212896)) (node (lf 97317584773263) (lf 15906513101) (lf 8255332459) (lf 97317584773263)) (node (lf 10805780625) (lf 14295916693) (lf 15369109520) (lf 10805780625)) (node (lf 97318524477583) (lf 4722803383716721393744) (lf 126455514972206) (lf 97318524477583))) (node (node (lf 10134560903) (lf 1745101) (lf 70926084153393) (lf 133057014022256)) (node (lf 10403094675) (lf 114363102445710) (lf 778303) (lf 10403094675)) (node (lf 15302197410) (lf 53332287348809) (lf 126454038577176) (lf 15302197410)) (node (lf 132503030849681) (lf 8929260084949279064226) (lf 133053121708086) (lf 132503030849681))) (node (node (lf 2885902347) (lf 8486430125394151096454) (lf 134706483716307) (lf 2885902347)) (node (lf 118207768879239) (lf 132506252353743) (lf 3309875) (lf 118207768879239)) (node (lf 1384489) (lf 136904298930389) (lf 15704342556) (lf 1384489)) (node (lf 1499191) (lf 15638257831) (lf 14362894422) (lf 1499191))) (node (node (lf 3154239499) (lf 12175328511995280900106) (lf 1990839) (lf 3154239499)) (node (lf 2214813711) (lf 12470512450370236071954) (lf 3309929) (lf 2214813711)) (node (lf 58827831877675) (lf 53332555767837) (lf 15436374118) (lf 58827831877675)) (node (lf 16711622809) (lf 9150666052578913616040) (lf 131955220676686) (lf 16711622809)))) (node (node (node (lf 1335435) (lf 680003) (lf 7584211051) (lf 15705350250)) (node (lf 7674566190327676371080) (lf 1695823) (lf 2007277) (lf 7674566190327676371080)) (node (lf 123156108083344) (lf 14832803989) (lf 133050571571216) (lf 123156108083344)) (node (lf 96768768688270) (lf 123709890961617) (lf 136351119769646) (lf 96768768688270))) (node (node (lf 13355835527) (lf 1630279) (lf 132506990739664) (lf 13355835527)) (node (lf 14161436819) (lf 53331750412361) (lf 8657969249) (lf 14161436819)) (node (lf 56628540203047) (lf 66526963769429) (lf 136349643374616) (lf 56628540203047)) (node (lf 16174686353) (lf 958565) (lf 13825065018) (lf 16174686353))) (node (node (lf 13624270987) (lf 7047094345) (lf 13724904574675183108148) (lf 13624270987)) (node (lf 7969714099905612644488) (lf 123709085556881) (lf 3195205) (lf 7969714099905612644488)) (node (lf 12416524455) (lf 123709622395033) (lf 11678277678) (lf 12416524455)) (node (lf 279253416822489110) (lf 1044962122311188646) (lf 15705071722) (lf 279253416822489110))) (node (node (lf 5301985295) (lf 15772278987) (lf 1117025763931635894) (lf 5301985295)) (node (lf 423372451980984334) (lf 16309215443) (lf 3187075) (lf 423372451980984334)) (node (lf 129204361715851) (lf 1843421) (lf 16241680498) (lf 129204361715851)) (node (lf 549473243359494186) (lf 4501501009324950503466) (lf 14362124374) (lf 549473243359494186)))) (node (node (node (lf 873787397950750854) (lf 1728707) (lf 7449960551) (lf 16644874360)) (node (lf 7674638256168252833928) (lf 4058707078566841499662) (lf 1056879) (lf 7674638256168252833928)) (node (lf 811043) (lf 423386749323493398) (lf 95667712540696) (lf 811043)) (node (lf 26941189365777) (lf 123709823844512) (lf 113261912113206) (lf 26941189365777))) (node (node (lf 84122371432583) (lf 98530627489893313900199942) (lf 1085497268139327664) (lf 84122371432583)) (node (lf 3691192343) (lf 62128917192781) (lf 3293443) (lf 3691192343)) (node (lf 96218610196615) (lf 136903762043093) (lf 12214255644) (lf 96218610196615)) (node (lf 32439284424723) (lf 2007269) (lf 1876026) (lf 32439284424723))) (node (node (lf 13691363466) (lf 13490512009) (lf 16712114389) (lf 13691363466)) (node (lf 7969822190145161560200) (lf 132505178546321) (lf 3211591) (lf 7969822190145161560200)) (node (lf 11879653513) (lf 9150562459341049888920) (lf 1335354) (lf 11879653513)) (node (lf 66524279136297) (lf 108807456308923179341512744) (lf 16643981379) (lf 66524279136297))) (node (node (lf 113809185431687) (lf 8634004080183119200394) (lf 66528306077785) (lf 113809185431687)) (node (lf 2214830105) (lf 1744981) (lf 10939924496) (lf 2214830105)) (node (lf 3288703019) (lf 15101305037) (lf 11677417518) (lf 3288703019)) (node (lf 4228341815) (lf 130307900137643) (lf 131955757547606) (lf 4228341815)))) (node (node (node (lf 4764852231) (lf 1679555) (lf 7449927727) (lf 136354877866086)) (node (lf 3422773267) (lf 113813078204559) (lf 1007711) (lf 3422773267)) (node (lf 1859747) (lf 14564384967) (lf 113259898847256) (lf 1859747)) (node (lf 97318524493969) (lf 63229100089443) (lf 15369420854) (lf 97318524493969))) (node (node (lf 900812294115631238) (lf 127008023109831) (lf 549502933931933746) (lf 900812294115631238)) (node (lf 47832446984211) (lf 132505178595533) (lf 3326245) (lf 47832446984211)) (node (lf 127005338427527) (lf 123709622509721) (lf 14362001436) (lf 127005338427527)) (node (lf 133053122240674) (lf 495453140528185382) (lf 16241279034) (lf 133053122240674))) (node (node (lf 25839664226311) (lf 15638143177) (lf 2040023) (lf 25839664226311)) (node (lf 3959660571) (lf 8855378520966094717072) (lf 3318163) (lf 3959660571)) (node (lf 15637749897) (lf 14765670554) (lf 14362001443) (lf 15637749897)) (node (lf 12416639129) (lf 136905372803241) (lf 13825253454) (lf 12416639129))) (node (node (lf 783705509597364358) (lf 14027432139) (lf 576527279736946744) (lf 783705509597364358)) (node (lf 6509830169) (lf 6241853525) (lf 13087408144) (lf 6509830169)) (node (lf 4058562945784431853582) (lf 6376054863) (lf 117659421818926) (lf 4058562945784431853582)) (node (lf 516143) (lf 129758144315562) (lf 126458870415456) (lf 516143))))) (node (node (node (node (lf 1335431) (lf 12349472928) (lf 15906726093) (lf 15435874405)) (node (lf 114909770817679) (lf 14027432077) (lf 8255332411) (lf 114909770817679)) (node (lf 123705863905425) (lf 14832836821) (lf 126453501706256) (lf 123705863905425)) (node (lf 96218744414351) (lf 4722803383716721393696) (lf 128654538260526) (lf 96218744414351))) (node (node (lf 11208302727) (lf 1876173) (lf 132507057856721) (lf 136355548954736)) (node (lf 10403111059) (lf 113813011087502) (lf 576527829895462974) (lf 10403111059)) (node (lf 1368103) (lf 66526963769431) (lf 128653061865496) (lf 1368103)) (node (lf 11879653521) (lf 8929278099347788546210) (lf 136351656640566) (lf 11879653521))) (node (node (lf 13624254603) (lf 8486466154191170060422) (lf 16309313747) (lf 13624254603)) (node (lf 118209782145159) (lf 123709085573265) (lf 3309881) (lf 118209782145159)) (node (lf 3825541159) (lf 123709622493337) (lf 16107044892) (lf 3825541159)) (node (lf 279253966913945638) (lf 128108608413863) (lf 15033983072) (lf 279253966913945638))) (node (node (lf 5301723147) (lf 13893214411) (lf 1892567) (lf 5301723147)) (node (lf 1812127759) (lf 14430150867) (lf 3285391) (lf 1812127759)) (node (lf 32438747488267) (lf 53332555702301) (lf 15704809578) (lf 32438747488267)) (node (lf 32439015923739) (lf 1925227) (lf 133054732320846) (lf 32439015923739)))) (node (node (node (lf 1597579) (lf 811075) (lf 7584211047) (lf 16108003440)) (node (lf 7674638247921714299016) (lf 61028331806791) (lf 1941725) (lf 7674638247921714299016)) (node (lf 319523) (lf 1761367) (lf 136349106503696) (lf 319523)) (node (lf 96768768655502) (lf 123709890896033) (lf 12214288438) (lf 96768768655502))) (node (node (lf 11208417415) (lf 56630687948871) (lf 132506990739632) (lf 11208417415)) (node (lf 117108257235091) (lf 62128917192783) (lf 3162371) (lf 117108257235091)) (node (lf 56628003266567) (lf 66526963769417) (lf 286748) (lf 56628003266567)) (node (lf 1080961229026295952) (lf 1876195) (lf 14362001466) (lf 1080961229026295952))) (node (node (lf 11476885643) (lf 14027399367) (lf 13724918087123332661300) (lf 11476885643)) (node (lf 7969822190145161576596) (lf 132505178579089) (lf 3293509) (lf 7969822190145161576596)) (node (lf 11342766217) (lf 136904298930329) (lf 12214255651) (lf 11342766217)) (node (lf 828762948696850582) (lf 1908841) (lf 16107724912) (lf 828762948696850582))) (node (node (lf 96216999387275) (lf 13893197963) (lf 2039929) (lf 96216999387275)) (node (lf 423372451980951566) (lf 14430134419) (lf 3219847) (lf 423372451980951566)) (node (lf 95668988559498) (lf 1810645) (lf 16643981347) (lf 95668988559498)) (node (lf 549473243359494170) (lf 4501501008774590709802) (lf 15369683030) (lf 549473243359494170)))) (node (node (node (lf 1105927) (lf 1859779) (lf 7449960527) (lf 128658296356966)) (node (lf 1204243) (lf 4058707078566841466894) (lf 1056863) (lf 1204243)) (node (lf 1368227) (lf 423386199232135190) (lf 100065759117336) (lf 1368227)) (node (lf 62125695688749) (lf 123709823778976) (lf 117659958689846) (lf 62125695688749))) (node (node (lf 110511187370119) (lf 118211393167559) (lf 1990771) (lf 110511187370119)) (node (lf 5838675991) (lf 62128917192777) (lf 3326211) (lf 5838675991)) (node (lf 127005338443943) (lf 119311441764505) (lf 475164) (lf 127005338443943)) (node (lf 63225878470707) (lf 1892455) (lf 15435874362) (lf 63225878470707))) (node (node (lf 1171471) (lf 14564335817) (lf 1117027414004498644) (lf 1171471)) (node (lf 1269787) (lf 132506252353681) (lf 3162443) (lf 1269787)) (node (lf 15637815465) (lf 14832787659) (lf 1597603) (lf 15637815465)) (node (lf 66524279136281) (lf 132506789404873) (lf 16644595832) (lf 66524279136281))) (node (node (lf 113811198713999) (lf 6241755211) (lf 576527280542384216) (lf 113811198713999)) (node (lf 2214830097) (lf 5973385299) (lf 95667175669776) (lf 2214830097)) (node (lf 1433647) (lf 6510338135) (lf 11677491246) (lf 1433647)) (node (lf 516155) (lf 129758144512202) (lf 133055269191766) (lf 516155)))) (node (node (node (lf 4764917767) (lf 1679561) (lf 7449731119) (lf 131957099724906)) (node (lf 5570256915) (lf 114363102478534) (lf 1007679) (lf 5570256915)) (node (lf 10773348927599370633250) (lf 14430134471) (lf 117657945423896) (lf 10773348927599370633250)) (node (lf 132503030849705) (lf 106994141370980030466244642) (lf 126456051843126) (lf 132503030849705))) (node (node (lf 900812294652502150) (lf 118211393151111) (lf 549502383035138098) (lf 900812294652502150)) (node (lf 3691175943) (lf 123709085573321) (lf 3211559) (lf 3691175943)) (node (lf 6715398561535624495238) (lf 136903762043081) (lf 15033171996) (lf 6715398561535624495238)) (node (lf 133052920774802) (lf 495452590436827174) (lf 16643981370) (lf 133052920774802))) (node (node (lf 3154255887) (lf 14564270217) (lf 2039991) (lf 3154255887)) (node (lf 3959644179) (lf 8855446076609772716176) (lf 3260771) (lf 3959644179)) (node (lf 8560118009301034123400) (lf 14765605018) (lf 14362632278) (lf 8560118009301034123400)) (node (lf 16711622839) (lf 132506789159081) (lf 15369617486) (lf 16711622839))) (node (node (lf 927820697673220230) (lf 14832738507) (lf 16712016057) (lf 927820697673220230)) (node (lf 6509830161) (lf 14564368595) (lf 113259361976336) (lf 6509830161)) (node (lf 4058562945784431820814) (lf 778327) (lf 123156980039726) (lf 4058562945784431820814)) (node (lf 1515697) (lf 129207784521898) (lf 128657893703776) (lf 1515697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18ae28181990afd 0xa4a316c4110525 0x18be157841106f2 0x18c620784110bc1) (w 0xa8a319c2570455 0x161231ac2a7049e 0x162231bc6190826 0x18de31b840f083a)) (q (w 0x8aa31cc12d077d 0x103c253463b8682 0x18fe136835a8c7b 0x1906109821707ed) (w 0xa94321c27d0c65 0x191e096817a8c8b 0xfda324c2a90715 0x19361ad864b888a))) (q (q (w 0x1862327c22d0549 0xa9a328c40d082a 0x5a40be46458c8a 0x1956193838a8ca7) (w 0xef232bc2c70549 0xf4423e465987a2 0x63402683fc8cb7 0x197e05a80ee8cbb)) (q (w 0x10b2330c1fb01fa 0x9b42a246638806 0xbfc32146658a76 0xd7c1ae8395072e) (w 0x19a620183f68ccf 0x52335c2c50731 0x81a336c5c50abe 0xb441cc466f8352)))) (q (q (q (w 0x15842e380148ce3 0x16ac2aa80148ce7 0xdcc15f822a8aab 0xe541cc867586ea) (w 0x19e611e829e8cef 0x8ac1ba82bb072d 0x19ee33b834d068e 0xdd433ec3730455)) (q (w 0xdc4133835e8cff 0x18ee19b863a8d03 0x1762341c2bb0455 0x4c071468586fe) (w 0xe043424687801e 0x84c10a835a8d0b 0xecc1da84908d13 0xe5c1ad86430d17))) (q (q (w 0xa14248468d86da 0x52347c22b08ae 0x8aa2a8c5930aa2 0xc9c2d3469186e2) (w 0x199a349c5990b2e 0x157c09246958d16 0x132c10c455f8bde 0x104c20e83d48d2f)) (q (w 0x47c25c84bc87ab 0x12f61b6835c8973 0x168c34cc2d10cfd 0x181234dc5930b3a) (w 0x169a34ec4a9095a 0x2c234fc5990956 0xdfc2be46a1861a 0xa7c026807c8d47))))) (q (q (q (q (w 0x84412346a5854a 0x1aa61bf85ee8d4f 0x1aae2e5840f0b9d 0x15d2356c0a30d41) (w 0x1ac60fe86af83ee 0xd6a359c3810af5 0xdfc2e246b584de 0x1ae61c085e88d6f)) (q (w 0x5235dc37f0bf1 0x522a6c54d0af2 0x17aa2adc5c10ab6 0x17f235ec37f06f6) (w 0xe742ff46bf86f6 0x17ea360c37b0c06 0xdec2b046c386f6 0x17f4255861c8ac3))) (q (q (w 0x1b1e0fe817e8d8b 0xf8a0a0c1170281 0x1b26218842f04b2 0x1b2e20a840f0c3d) (w 0x1b36099819b031d 0x1b3e2db80dd0a85 0x1a7430084ab0c4d 0x95c12e84328d3b)) (q (w 0x187c20c85888da3 0x104c20685868da7 0xc9c2c646d38da6 0x10642ff46d58afa) (w 0x5a40f846d78afe 0x1b6e0db81ee8db3 0x1b7610882150641 0xa9a36fc2e70455)))) (q (q (q (w 0xaa415246e1847e 0x119c231861a8dc7 0x17c423085f68dcb 0x125c32d46e58dca) (w 0x196e0b48180892f 0x12ba373c4a50942 0x425d86e989da 0xdec2ff411f823e)) (q (w 0x116422e85f68977 0x165c23285f68dd7 0x11ac23185a48ddb 0x12bc00046ed8dda) (w 0x93c35344af8962 0x1bbe0d184328963 0xa8a378c1d70395 0x7c2258c2a70962))) (q (q (w 0x642379c18d02c2 0x6c40e446f582e6 0x45c08c81908def 0x5a42c646f58dea) (w 0x75c23d46f98b7e 0x1bee160822a88f7 0x129424e81b703e5 0x1bfe09681808dfb)) (q (w 0x1c0608e83af0749 0x1c0e027805107fd 0xb6a382c26d054d 0x1c1e217843104b2) (w 0xffa384c3810bb5 0x5fa385c04b009a 0x100c1fc470d825a 0x1c261bd87088e1f)))))) (q (q (q (q (q (w 0x112c248471184da 0x1c56019818e8e27 0x124238bc1b7038d 0xdec29047198806) (w 0x117c22e85968e37 0x1c7e1bd85988e3b 0xe92390c1b7087d 0xe92391c45b08b2)) (q (w 0xe92392c46508d2 0x5f2393c11d042e 0xdbc348462b8c56 0x15fa394c35b0d23) (w 0x18ae25284a10c56 0x54177848f06b5 0x5842b0862b00f6 0xffc02580570e12))) (q (q (w 0xfdc20186010b8e 0x1c4423186c30e4e 0x5ba315c6bd08ce 0x1c242b0862b00ee) (w 0x1b0c39383ff0096 0x1c4435e846708c6 0xdbc115462b86f6 0x84418f823706b6)) (q (w 0x101c384862b054e 0x119c231872707ee 0x18ae38886bd0d86 0xc82388c37b0ce5) (w 0x8ac11b829f04ae 0xdec1f785fe8e4f 0x1afc36084a1093a 0x1af4231862b08ce)))) (q (q (q (w 0x75c05a81c88e57 0x18ec06183208e5b 0x6dc0e4472f8026 0x16c40db872c8e63) (w 0x1cce2cc86050c06 0x1cca373c12d0dcd 0x1cbc38d873386f6 0x1b0c2528267053a)) (q (w 0x118c22e846b0e12 0x1cd638886bd05de 0x29c1b783710e4d 0xbbc39a836106b6) (w 0x1b0c35e87110026 0xdc431947278e12 0xd6c14f863386de 0x11ac25287328e6b))) (q (q (w 0x18ec38d846308ba 0x2411f873504ce 0xc6c39387090d86 0x1b9c2bf471b8d7a) (w 0xdec2ff85990b62 0x180c39085b08dcf 0x1b0424e837b0b32 0x10ec20087128d83)) (q (w 0x1b0617086c08e27 0x8fc014871b0642 0x11ac384862b0e4e 0x1af423386bf08c6) (w 0x13436083608e37 0x11ac315871b0092 0x1af423386bf08c6 0x1244160840a8d83))))) (q (q (q (q (w 0x15fa38dc4570456 0x17c281472786f6 0x8dc34886b48e67 0x3c13782a7063e) (w 0x84411b86908e6b 0x1cca39bc2a706b6 0xa9416186e706f6 0x18ac1b7822b046e)) (q (w 0x119c35f872708d6 0x1b0439b82670426 0xb0e38486bd0d86 0x180c2d881690df9) (w 0xb0c1ae80d706f6 0x1af4235871f08c6 0xb0e393862b0976 0xa9413383570e35))) (q (q (w 0x85418f82e7054e 0x118c22e862b0586 0x1af436187090d82 0x12ee38d82a48587) (w 0x117418f82e706ae 0x1afe133821308c6 0x117411582370975 0xbc37a44bb88c6)) (q (w 0xc2419080a70e22 0x1b0439a862b0922 0xb0c35e86c30e12 0x5cc0c646e786ba) (w 0xa64373840b0856 0x12ec35f87350ac2 0x1b0c384821304ce 0x1b04161862b0d7a)))) (q (q (q (w 0x1b9e0a5818c8977 0x8fc37a81730286 0x11ac2b084bb054a 0x1b04161873508ce) (w 0x18ac35e86c30e12 0x52c01781428977 0x1caa017c18d0322 0x190c190802f02c2)) (q (w 0xdbc1158237054a 0x98c13386bf0976 0x11ac2b0862b0426 0x1b0c38486c108ce) (w 0x1cda017c2c30d7a 0x1b0401782a7063e 0xbe35e86c30e12 0xd6a161c04f0321))) (q (q (w 0x124225dc36f05d2 0xdc4142835b0886 0xa9225dc4bb0456 0x10ac20545618582) (w 0x128424e83ee8857 0x84c10a836087df 0x136627684d88c57 0x135a1f7c26307dd)) (q (w 0xb141c944d789da 0x1afe13683608d7b 0x95612a825302bd 0xccc19c82670455) (w 0x1b0e17683608d83 0xd6a37ec23d054d 0xc1c115470986d6 0x1c6e11b829e8e23))))))) (q (q (q (q (q (q (w 0x10b4218815707c5 0xccc19c822a8e3f 0x1cae16284308e4f 0x8aa399c34b0455) (w 0x1c9c190473584a2 0x2b6056835c8e73 0xa7a389c71307d1 0xafc341473b84da)) (q (w 0x1cf6162829e8d07 0x144e28d85130029 0x86400086e90995 0x6cc0da811e8997) (w 0x48609080148dd3 0xe5239fc2d10455 0xd543a0c3990506 0xe523a1c21f044a))) (q (q (w 0x12423a2c39704ae 0xdf42be47478612 0x114424847498af6 0x95612a82468e97) (w 0xe2a1d1c3af0745 0x9ac1af474d8572 0x17c27c474f86e2 0x127407547518ae6)) (q (w 0x1d5605480e28ea7 0x1d5e1bf80b701d5 0x1d6608582cd072d 0xe9623184670749) (w 0x9d23adc0dd0ead 0x1d761ae835b00a2 0xa523afc1a9085d 0x3aa3b0c411055e)))) (q (q (q (w 0xd1c115476383ee 0xd143994765869a 0x1cfe165873e8e67 0x190c115828507f5) (w 0x18407643fb84ae 0x7dc06e80ea8ecf 0xf44198847c8ed3 0x1b7e10986de8ed7)) (q (w 0x1db627880f70a21 0x2540488023007d 0xfe37381908047 0x24602880490545) (w 0x129a373c1590079 0x101c1fb476f8c6e 0xffa3b9c2690ee3 0x184077477584e6))) (q (q (w 0x12a420185888eef 0x1dee06083148ef3 0x1df60fd80c101d5 0x81a156c2ad0715) (w 0xd8c1c3477f834e 0x1e0e0a581408f03 0x129a3c2c0f90a65 0x134410c47878836)) (q (w 0x1e163c2838689a3 0x7ec2b9478986c6 0x18dc1e883b88f17 0x19ea3c6c5850b12) (w 0x3fc1c5467b8212 0x1e4608483948f1f 0xcac2bf87938a2a 0x15ea3cac3230daa))))) (q (q (q (q (w 0xa7a3c6c78d045e 0xe123cbc2a3005a 0xcac23d47998552 0x10cc0ad820688f7) (w 0xb143cb479b8352 0xbc36a87888f3b 0x118c1ad83690afe 0xcac3c9478988b2)) (q (w 0x1dec2b947938646 0x1e862be86d50f3f 0x15fc1b487930f3d 0x15ec3a4822f0f42) (w 0x15f42c6878904da 0x1614232846308b2 0x11642c6478988c2 0x91a3bcc7890ef2))) (q (q (w 0xc52123c29f0f2e 0xd6a3c4c515016e 0x8ac3cfc2890502 0x1de62c185790ef2) (w 0x13da3d1c22f0621 0xa141c947a581fe 0xba411547a78512 0x1eae36a83868f53)) (q (w 0x15ec3a487950f45 0xa041448285048e 0x16342be85850af2 0x1eb608485148f2b) (w 0x15e42c187950f51 0x118c230877905c2 0x2d4075477988b2 0x1a0c13482468f2b)))) (q (q (q (w 0x9ac38447af8456 0x133e26782188e13 0xa523d8c799048d 0x8bc31747b380c2) (w 0x1ed61b784908c5f 0xddc31f83690afd 0xdcc24847b78afa 0x15fc3ddc4530f73)) (q (w 0x8bc3bd47bd8956 0x15cc1b487930f7f 0x15ec22c858d08ca 0x1e4e2c284630afa) (w 0x1f061cb83070731 0x1e4c3e1c3690c7d 0x116411787a08f27 0x11942c284630afa))) (q (q (w 0x9b41b187b08f43 0x15e43d0857b0c7e 0x11643c9857f0daa 0x19fc248479388c6) (w 0x1ec639f871e8f43 0xe6c14182470f19 0x15e413583f706b6 0xd6a3c6c57d0b0a)) (q (w 0x1e3438f827d0506 0x15e42c187930456 0x11642c684630ef2 0x1d243db87ae8f1b) (w 0x1e342bc8583005e 0x1ec42bf474988c6 0x12a425587bd0b12 0x160c22c858d0e92)))))) (q (q (q (q (q (w 0x1d2623087790af2 0x1c023c6c06109ed 0x4741d14701842e 0x6fe08d81be8747) (w 0x115a09fc117027d 0x4741d34457876a 0x90e1088242874f 0x5c20b7c11902dd)) (q (w 0x4640b941718232 0xbce10a82f282e7 0x9120a1c1170285 0x46c0de42458422) (w 0x46e08d81ba837b 0x9d20ddc3b30815 0x84c32142758426 0xf961d883e48817))) (q (q (w 0x1c8a1f1c3b107c5 0x4743924643823a 0xe9608e83a48e47 0x992226c3ad0899) (w 0x4440b542658416 0x113e1d6844e82d7 0xb920dcc1130371 0x83417142e5841a)) (q (w 0x4c6087813085c7 0xe7a11ac2090469 0xdec330439f822a 0xf561d583d48cc3) (w 0x1d32215c3b30855 0x84412a4725895a 0x7d60fa81cc84ab 0x722396c1fb0e59)))) (q (q (q (w 0xddc18a41c983f6 0x1d360fb875a86ef 0x3aa3adc3810ecd 0x12b41c2437b86f6) (w 0x1e4e20783b8870b 0x1a3a3b5c4ab0ed5 0x1acc077468f8d16 0x1ec635180ee8f5f)) (q (w 0x225ac4b50001 0x12cc00044b7896e 0x86626682188003 0x2259c4ed09a5) (w 0x13bc10c400189de 0x133627384de8433 0x133a25ac4dd0969 0x132425b44cf89ba))) (q (q (w 0x45e08b8014896f 0x5208ec11d0029 0x159400a41198232 0x134e2b680148993) (w 0x5226ec5690029 0x15c400a44df8a62 0x13b62b3801489cf 0x49200ac4f50029)) (q (w 0x340924007800e 0x460088124801b 0xe7a092c5570249 0xe8a1cfc3a9041e) (w 0xebc1d344ef842e 0x13d610b8642874f 0xe92298c2170e45 0x85c08e43a5842e))))) (q (q (q (q (w 0x4962e48124823b 0x1322215c2850855 0x174c26944c98b96 0x13762e784dc89a7) (w 0x139a26fc53909bd 0x173427644e78bae 0x5627e801489db 0x1d822abc37f0ef9)) (q (w 0x3d43a6456586f2 0x15a607f875a8acf 0x1e8a2b6c37f0ef5 0x15e43d4457186fa) (w 0xfda321c7490b06 0x190c223872384d6 0x129a321c7490ef2 0x1843d84749882a))) (q (q (w 0x131625a84c48ec3 0xc4a3bcc7570a29 0x2dc189477b8182 0x1e8e13382468efb) (w 0x1de607981090ef1 0x112405c81d70ded 0x19dc1a383090a2a 0x15e41d185830ef2)) (q (w 0x15f423285730c86 0xba422c858d08c6 0x7ec06b86430eba 0x8ac1b482e906ba) (w 0x11942b985790b06 0x1bde204871e8c87 0x160c2bc827d0975 0x13dc06087608977)))) (q (q (q (w 0x15ec0798355020e 0x12ec3d183970726 0x190c112836b0f16 0x118c22c85730afa) (w 0x72225dc57908ca 0x1b4c25346438182 0x1de620b84a68ec3 0x1ee23c5c0b70ed1)) (q (w 0x1e3414a47a98376 0x1eca3c6c2a905ae 0x12dc26d47b18566 0x44003854c8f67) (w 0x30407747b7801a 0x35c170835c8f73 0x1ef605b87570626 0x12ea3e2c27d06b5))) (q (q (w 0x78c3db44bb88c2 0x160c33e47c78b06 0xcac3be467d8af2 0x15ca3e5c5150f93) (w 0x104425347cd8f2a 0x1f4601581168f9f 0x193e18a80570c9d 0x1d823e9c39d07d1)) (q (w 0x18fc3b0c587090a 0x1eb619587ac8fab 0x41c28a846b0f99 0xe54079839305ba) (w 0x2cc07547cd8cfa 0x35c3e682990e72 0x8ac173835b06ba 0x3cc1c985790b06)))))))) (q (q (q (q (q (q (q (w 0x14523e6c67d072a 0x3cc16e81070f7a 0xe4c3e6857d0f5a 0x14523ebc67d072a) (w 0xb84084877d8efa 0x15f43d687d70faa 0x162c33e83950f9a 0x1e5c2a647ad8976)) (q (w 0x16321acc3590122 0x1d9a2a6c6b10f5a 0x35c16b84f701e6 0xe5435e857b06ba) (w 0x1f2a3b3c67d0726 0x1d9c3d6c2e10212 0x1e323b3c67d072a 0x119c13185850836))) (q (q (w 0x1d9c2be82e706b6 0x153435e83930af6 0x19f42bc85830456 0x3aa2a6c6b10b1a) (w 0x129a3b3c0b701ea 0x16242088575090e 0x35c3b385328f1b 0xd1c2be835d0a2a)) (q (w 0x1ac42a6833305fe 0x19f42bc85830456 0x1ac605380e28a9b 0x160c2bc86a30e72) (w 0xe4c1ad829900a2 0x1a8a39cc35d0d66 0x1a8a39cc73905ce 0x8ac2a687390666)))) (q (q (q (w 0x153633e85790b06 0x16220d7c1af040d 0x2dc07747398f9e 0x11540dd84908ecf) (w 0x1f3622d876e8f97 0xd7a3eac0d706b9 0x115424847d781ae 0xb84131835a8fb3)) (q (w 0x145405c83170526 0x15ec20d822f0f22 0x16141a283930552 0x15f422f857308b6) (w 0x35c2ab479188ba 0xffc381816e8fb7 0x6ec3eec26d06be 0x1e4435e84550922))) (q (q (w 0x15341a2867d09ea 0x19f62bc85830456 0x1a8a3bcc7790b0d 0x15362a6867d08ba) (w 0x1eda33ec4570921 0xc1c3a347918b06 0x6ae0d587908e8f 0x10b23dbc7470cf9)) (q (w 0x10ba3efc253049e 0x10ca3f0c43104b2 0xe841fb47e3835a 0x10bc0d582da8fcb) (w 0x19f41108225085a 0x12442258477079e 0x26c17241ab8b1a 0x9d204dc311062a))))) (q (q (q (q (w 0x100c0d544778502 0xd8c1c1828d0357 0x105c2c384610daa 0x1f9e3c38585094e) (w 0x1fa610381a70f21 0xb8a3f3c7e70e71 0x28621e843b0142 0x1612391c4050e45)) (q (w 0x1f9e3f3841b08ce 0xa5c149804304c9 0x9963f384a68087 0x9ee13d827707d1) (w 0xa3420b81ab0b0d 0x129c21b85890706 0x1e6433141ab8f9e 0x16142c3869107ae))) (q (q (w 0x160c2bc841b082e 0x6ac13287cf0b12 0x11842c241ab894e 0x6ac2c5841b04cb) (w 0x9cc0b741ab894e 0x1c041f4c3f707f2 0x1de43ccc40308ce 0x1b5423181ab0daa)) (q (w 0x15d20d5c7390356 0x6ac2c58739890e 0x100c0b783f88357 0x1f9e157838a8ef3) (w 0x6aa3f5c77b0ae5 0x1efc2b947ed88c2 0x1b543f6858508ca 0x198a3dfc1ab0afa)))) (q (q (q (w 0x1daa3f6c25704ba 0x118c0d5476b83ae 0x2ac17941ab8f7e 0x9ac38487bf86be) (w 0xe5a3f7c22506d6 0xd343be47f18e7e 0xd343c4477d8646 0x1ab406a47898646)) (q (w 0x18414b46ad81a6 0x1fc419983948fe7 0xb44165854c8feb 0x89433e47f78726) (w 0x1d141cb854d050a 0x1fe60d5857f06da 0x19f420384090ec1 0x15fc2a682250b16))) (q (q (w 0x1fdc3c647618356 0x6ac2bf878d8b16 0x2ac13a835e8ff7 0x1ff63ae82f30016) (w 0xd3428a80f30f79 0xc8c0d5857f0ec2 0x1fe62be87f90ff6 0x1d843fc83390f19)) (q (w 0x15fc1b681ab0afe 0x8bc3c447618356 0x35405180b08f13 0xb843be40a381a6) (w 0xce43f6857d0eba 0x87c14685790fee 0x6ac2bf87610976 0x161411787f281a7)))))) (q (q (q (q (q (w 0x34c2c4841108c2 0x12ec16984f70552 0xe4c0d5857f0ec2 0x15f2069c1ab0afe) (w 0x34e3b080d308c6 0x34c19c87890af9 0x6ac2bf87610976 0x15fc1b6876104ca)) (q (w 0x116c2c240d38356 0x81a06ac0d30f0e 0xabc1c441ab835a 0x10c26b869684cb) (w 0xb8413187128087 0xfda26bc35d06be 0xcd41154713880a 0xd241154335867e))) (q (q (w 0x1f542ab433f86a2 0x81a3bec2e10ec3 0x1014216478783ca 0x1e3606e81f08f13) (w 0x1dc23dfc7bf06b5 0x1ce406a47d584d6 0x11743fe40d58b16 0x884112854c8fe7)) (q (w 0x1fe639f86628fef 0x8aa3c4c73f0f11 0xd8c3eb47fb8506 0x34c22c80d48fff) (w 0x35607e838681a7 0xd0e19183430a2a 0x200614f8251048d 0x1efa401c2ff0c7d)))) (q (q (q (w 0x1a44115880584ce 0x3521a8c3510692 0xd0c1a885150646 0x34c2bd85830af2) (w 0xc0c31f40d58afe 0x1f2c11543438616 0x1a443ec822a86a3 0x1d2624287488f97)) (q (w 0x12c0b747d98b0e 0x201e13683ff0546 0x1f362c587390f99 0xd0c3e3c7c70905) (w 0x1f3416084270456 0x9b41fb8807050a 0x13d4069857b0af2 0x16143ec80d50b06))) (q (q (w 0x19f206ac58b08b6 0xa8a3e6c22b080e 0xc1c40148098096 0x202e11c829e9007) (w 0xd62389c2690e25 0x18fc1af83598156 0x86426a480d84da 0x13563cd87908433)) (q (w 0x1e423cdc1050fd1 0x1dba3f4c79b03c2 0x162c3cc873908ce 0xf4c09583ba8e73) (w 0x161439c87d88257 0x14ca1e9c58b08ce 0x1fa428a41038206 0x1ce60e8879a8a67))))) (q (q (q (q (w 0x3541e986d50f09 0x9fc38840d58afe 0xeec010823487a7 0x1c46134829e8043) (w 0x1c6a37dc2bd0df5 0x1d1c115471b8582 0x19e23c2c4030fda 0xf643af467984ce)) (q (w 0x193e32780ee8f33 0x1e6e23184590f55 0x15cc0eb87390a29 0x119415c84f708fa) (w 0x16241e884630daa 0x11642c684610b0a 0x118c36a8589070a 0xb2426a438588b2))) (q (q (w 0x1e6c079810309ee 0x34c2bd80d5070a 0x192440640d58afe 0x15ec2bf80d506c6) (w 0x904153410381a6 0x135622c86d4870b 0x192611284090cf9 0x11a439cc5570ae5)) (q (w 0xd7406b84670afa 0x1e6e06a836305c2 0x1faa09fc14b027d 0x1e6c233857d08d2) (w 0x52c22d86d48297 0x1f620a5c57f08ce 0x162c0a585850206 0x15ec1b187dc8f37)))) (q (q (q (w 0x3540a5870101a6 0x11d401083b88f57 0x1a5c25984d90142 0x15f422e858d065e) (w 0x1ce2010c5770b02 0x8418786d508be 0xe7413d84d701ae 0x1eac2c38485082a)) (q (w 0x161406983630afe 0x1e6c17e858b0296 0x164257402181aa 0x35623180208143) (w 0x99c340835906b5 0x129c244857484f7 0x16140818587082a 0x8406a84d50296))) (q (q (w 0x3f429940218afe 0x15fc3d2857f0042 0x3cc3b340218042 0x40e33f87cc81ab) (w 0x145439380d50af9 0x94415280570eca 0xe5c1c9827b0a9a 0x160c3fb868306da)) (q (w 0x84069857b0af2 0x34e1ee87908043 0x34c21981a90f21 0xbf63af87908297) (w 0xe641cb834b0cfd 0x11d624587c686b3 0x1632257c0d30f8d 0x12b42c484ab0296))))))) (q (q (q (q (q (q (w 0x8ac17f875c8967 0xbf426ac4090806 0x12cc12b863301a6 0x12ac256858d0b12) (w 0x135e01085830af2 0x52c27b87b10b11 0x98c01084950216 0xcec1a284bb0f7e)) (q (w 0x15ec1b683970696 0x1eda299c4d70afe 0x160c2bc84bb09aa 0x1eb42be44d586da) (w 0x87c19c87ed0eba 0x1634254858909aa 0xdb42bc83970a66 0x14ce01084d70afe))) (q (q (w 0xcec1a2827d0f7d 0x12a42c4454d8e66 0x12ec2a6858d09aa 0x15fc1b6853304ae) (w 0x842c1857909ae 0x162c3e9858489ab 0x135e131845908b6 0x52e256814b0b11)) (q (w 0xd141b684bb1009 0x15fc1a587330676 0x842c185790296 0xaec399414b89aa) (w 0xbfc26b835a868b 0x1e1411584010b0e 0x12b42c482bd0f96 0x95c31983450afe)))) (q (q (q (w 0x124c2c185790296 0x52e26a8021092a 0x141ec86a70d49 0x1e4410180e30866) (w 0x8ac17f86b506ba 0x9ec39383970216 0x160c2bc836d058a 0x12ee10186d084f7)) (q (w 0xdb4162839704f6 0x12ac254857f0b12 0x8426a814b0b1a 0x9ee1b683928297) (w 0x8425984d58afe 0x2dc3d744d78296 0x14ce030845d0afa 0xbf420484030fe5))) (q (q (w 0x15e4257845108aa 0x11d417e445181a6 0x12b42c480d308a2 0x34e0a580210afe) (w 0x42c28a853309ed 0xe54079857b0212 0x34e069814b06da 0x18408480d50a29)) (q (w 0x15ec0a5836d072a 0x12a42c482d709ee 0x1634255857f09ae 0x1de206ac02101a6) (w 0xe943ae835b04e6 0xb2c06a857d05ce 0x15fc2c4836d0e7e 0x34c2c684ab0952))))) (q (q (q (q (w 0x842c1857909ae 0x8ac22a84ae81a7 0x12cc2c482bd0582 0x3562c18579095a) (w 0x1c0c07142fd89aa 0x9b4175835f09ea 0xb141b483510f86 0xbf415d8683057e)) (q (w 0x160c2bc80d50afe 0xbf61b686bc81ab 0x12ac254857f0b12 0x52c06980d50b1a) (w 0x1e041af40218042 0x3560b0818c81a7 0x52e06f80e1096d 0x1674008800d0aa1))) (q (q (w 0x168c0d186d086a3 0x114620f85730822 0x19141d381850799 0x10542b9859f08c2) (w 0x198c2d086d10832 0x974110859d0b26 0x11442ca825704a2 0xac0c2813e88eb)) (q (w 0x10341e685a30866 0x4fe2c985a1074e 0x168a0c2c73b0b29 0x6142d0840d08ea) (w 0x1146128825708a2 0x10542cf8461027d 0x105c2ca82a50b42 0x68c0c4413f8b42)))) (q (q (q (w 0x15cc1e2817308eb 0xa9414f804d0832 0x168c09f84170b2a 0x168420a859f081a) (w 0x4fe0038350809b 0x11bc3c286910c91 0x164c2ce8451009a 0x106c2cf845b0b4e)) (q (w 0xd46026873b0b2a 0x11842cf841b0309 0x16520c2c351009a 0x8aa1a8c4110e22) (w 0x16541a884af9006 0x1340c285a30822 0x1362c9859d08a2 0x1efa039c073031d))) (q (q (w 0x167c230835b0636 0x18cc11281858836 0x13413e85930b3a 0x104438c85a286a3) (w 0x11441a8822b0612 0x164c2ce804d0c66 0x12ce2b3853486a3 0x168c03d84130ae5)) (q (w 0x12405582bd0aa2 0x18fc1af86450456 0x18cc228880304da 0x16542c9859d009a) (w 0x1e3c27c435186a2 0x166419184a10592 0x16541548495058a 0x168420685a3082e)))))) (q (q (q (q (q (w 0xa9a026c04d06a2 0xbfc35a435180f2 0x18cc22882bd0456 0x164c2ce80790546) (w 0xbcc1d083fa8943 0x8f40b688030c7e 0x103c206859f0b42 0xa8c31984a10b46)) (q (w 0x2c026859d0b26 0x50c0c843a180f2 0x9bc1d043fb807e 0xff420284ae8743) (w 0x9c4228859d0b26 0x106420985a30b42 0x9c440483a10ae6 0xe842b984190b42))) (q (q (w 0x128415e84ae8943 0x106420985a10b46 0x16742c983a10ae6 0x13d438f43a188a2) (w 0x168c38982bd080a 0x12862ce859f081e 0x9a420383c907ed 0x12bc02684510942)) (q (w 0x1286228859d0b26 0x1bbc1e384290315 0x10642b9874702e6 0x10542cf840d0b46) (w 0xa741d084a10b42 0x99c115804d0532 0x62e2c9859d08a2 0x10a61af80ab06b5)))) (q (q (q (w 0x167c12085510316 0x13425085a1082a 0x16742c986910742 0x6940c7404d88a2) (w 0xc1c18487188317 0x16842c9859d0456 0x10442d18451082e 0x10c21d0c04d0b2a)) (q (w 0x168420885a3080a 0x107c2b981a3082e 0x612202c4110b46 0x164c2ce863304fa) (w 0x16541d08225080a 0xbfc1ae404d809a 0x11242364185860e 0x167409f43a18746))) (q (q (w 0xe8e1638396827f 0x10160d381e1040d 0xa8c152827f0e69 0x114603b818e84ff) (w 0x94c123845d07c5 0x98401144a18786 0x50a011c09502ba 0x4dc0c4426182a2)) (q (w 0x135623085a4895f 0x115a26bc1e1027d 0xfaa221c4430606 0x1a441ae44f782d2) (w 0x14ce160829e8a2b 0xb6a2a6c3cf0775 0xc043fd455184fa 0x15d6127836106be))))) (q (q (q (q (w 0x15de08c81170321 0x15e62d881690bfd 0xa8a2bdc16f07fd 0x13ea2bac2a70aea) (w 0x86411a45818332 0x4b41de42198412 0x160e1ce83ba846b 0x5a40f64585825a)) (q (w 0x191618082f28b0f 0x1582340c12d0bf9 0xba428a423b8476 0x2e437845618456) (w 0xd161a283588dab 0x1a9a377c2530d4d 0xa041ff46f184a2 0x17c27f471387f2))) (q (q (w 0x1acc010473580da 0x1ce625687e68d67 0x16623bcc06d01dd 0x2e40e646818d02) (w 0x16b406e853a8f1f 0x16ec06e85468f37 0x3400384d28f4b 0x66c00347ab8c22)) (q (w 0x3400385548f5b 0x7ec09f47af8b6a 0x46408b81888f63 0x1f1e092800d000e) (w 0x6340c480490fa1 0x1f360fb858e8f97 0x443d747d183f6 0x1f1e00887c68f5f)))) (q (q (q (w 0x6223e9c2ef0641 0x10ca3ecc153029a 0x100c21747dd8e7e 0x1fae0a681428fd3) (w 0x22c049828700a9 0xa1e0cd81248117 0x81a3f9c4610741 0x4d403947f783c6)) (q (w 0xb34169822a8ff7 0x201611282da859b 0x20260c7804b02e5 0x54e0a9814d0fb2) (w 0xe4a3ecc05101c5 0xb54115480d8e7e 0x56c12e83e4901f 0x104c25343e58902))) (q (q (w 0x204613682a28903 0x204e2df832b0a31 0x2056193832b0a41 0x205429683290c09) (w 0x17ac198851e8c0b 0x205e0ed8206902b 0x89416e48198336 0x20542fc481b8442)) (q (w 0xca429346058c0a 0x12c0c448158bfe 0x19760b6865c8097 0x19c2025c04b031d) (w 0x1cd240ec21f0eca 0x63a40fc2c505ae 0x1e52410c15702a2 0x8bc1bb479581ea))))))))) (q (q (q (q (q (q (q (q (w 0x20960d4813e9047 0x209e2d182af0b29 0xe62414c0dd01d9 0x1064329482b8e4e) (w 0xe9e10b83a68ca7 0x14c227ac3af09e9 0xebc1d24531875e 0x135e0ee84d6874b)) (q (w 0xf4a416c1050809 0x114c3da43d38426 0x1dee1bf877a8f6b 0x1ce23dcc37f0f71) (w 0x844250473986f2 0x99625682648943 0x1d4a27bc48909ed 0x1a243ae4753893e))) (q (q (w 0x9fe183827e905f 0x1f3a3d1c21f0f45 0xdfc3e447cf895a 0x1d9e1bf87668f93) (w 0xe2a418c37d0621 0x1a243fe48338956 0x20400180828ffb 0x20e0fd87b88103)) (q (w 0x13da132c37904c9 0x18cc13f44f78832 0x1f3e1bc87ce84ff 0x38a3d7c5b50f5d) (w 0x10a241ac003000a 0x9b42ba483786da 0xcc1e382609073 0xfd402981728067)))) (q (q (q (w 0x20f640481889077 0xe7a41fc1db0f8d 0x76c3c8484189c6 0xec41d9842e9087) (w 0x73c23281be908b 0x20c20dfc0050052 0x14c258483185c2 0x1f2e02787ca908f)) (q (w 0x89418082dd0725 0xf4431448498442 0x442bb484b8c36 0x3400884c8909b) (w 0x17f23d6c19b0f5a 0x44273484f8e4a 0x214630a8007001a 0x214e00182710961))) (q (q (w 0x432427c84f0a0d 0x15242ac2c9058a 0xa6c1fb428b8516 0x5040e748578862) (w 0x4720a0c005014e 0xebc003800d0022 0x1ec38a82a690b3 0x2004108829e8e2b)) (q (w 0xe1603d83849003 0x36606d80d9096d 0x1caa06dc8550865 0x844123472b8352) (w 0x1ab242ac26d0e76 0x424103839502aa 0x784084820682ab 0x2176043807e90b7))))) (q (q (q (q (w 0x147242fc37f0a3d 0x4428948618702 0x148c0038523001a 0x3400384ec8a27) (w 0x462276c60d0022 0x156a431c011000e 0x177c008800d000e 0x1784096859490cb)) (q (w 0x21a60fb81f090cf 0x185a2c2c4190b09 0x82435c41d0832 0x7dc32946af8d5e) (w 0x21be0fb858690db 0x13b423a85870f21 0x216408b81190e1e 0x6dc24381f7024a))) (q (q (w 0x17c36344758f5e 0x1e4420e8587825a 0x64c0d681a30a0a 0x1c3c8c8450c12) (w 0x21c622f813f08b6 0xf41a980c90195 0x10b40d68203071a 0x211434580b10906)) (q (w 0xed411483b10766 0x1eac23a800d0446 0x117c09f845d08b2 0x1e4400840c990e2) (w 0x117c22d813f0192 0x32e246875e8193 0xd241c6c40b0f7d 0x1234247848308ba)))) (q (q (q (w 0x48c0868433085e 0xf7422c81a90fee 0x10641f643498192 0x7c21dac48902d2) (w 0x121c36d43ed8912 0x1e46167822a8db7 0x32e06483dd0195 0x123c1a982ff105d)) (q (w 0x10bc36880db0812 0x4143f4848308ba 0x6a41ee87f70692 0x120a065c0cb0192) (w 0x10bc219848d0722 0x6a41ee87f70196 0x11d43d540c98192 0x340088007027e))) (q (q (w 0x3240f181df0766 0x7fc21740cb88b2 0x326064847f0196 0x16e2065c8450f8d) (w 0x147a06dc487090a 0x16820efc0c1016a 0x19ca0ffc58f02d2 0xd260068011000e)) (q (w 0x6321a9c1f70e2d 0xf76001802b02e6 0x11d628c80b70b5d 0x77c28b80b70b2d) (w 0x3ec07e850288ff 0x560068014890b 0x13221a4c5fb0691 0x18240068011000e)))))) (q (q (q (q (q (w 0x1c5e00887aa8993 0x161e27d85870b6d 0x163a3d5c2c90865 0x118c23285af0182) (w 0x21ce06081ca90e3 0x7ba43ac0dd0f29 0x4b436a41ef83ee 0x138c1cf83ba90ef)) (q (w 0x21ee0da81cc90f3 0x176a04cc1f70132 0x7dc253487d80da 0x1684096861690ff) (w 0xd52329c17f0ca6 0x106c14b48818612 0x17c0764297845e 0xab619782ac9107))) (q (q (w 0x22160ea81d30971 0x176428080771021 0x221e15482af0572 0x10a2444c16d0319) (w 0x9b43cb488b84da 0x1c413782a2911b 0x2246136879c911f 0x10c2449c0dd0a79)) (q (w 0x9ac1fe489585ae 0x225e136868487fb 0x35244cc2c70731 0x7dc07681f100ae) (w 0x4dc40484ae81ab 0x226e15d87a29013 0x1bca074c05701d1 0x49c0c446f383ee)))) (q (q (q (w 0x3a607486f2913b 0x1d92379c0f90a79 0x1d941ca489f8576 0x228e1e886e49143) (w 0x12242f984071141 0x17cc24480d49143 0x1f8434848a58e32 0x22a60158260914f)) (q (w 0x22862e285ef1141 0x1d9244ec1611139 0x121c43f48ab850a 0x21d643a853c915b) (w 0x1b6a457c36d005d 0xd1c16646db83ee 0x7ba458c395072e 0x66c2af48b3836e))) (q (q (w 0x56c3f48152916b 0x229645285ae916f 0x9f414d80870e0d 0x1d7c218835b1042) (w 0x81c452848d0886 0x17ac379802f116e 0x9f62af85af01ba 0x20b434b80a10a01)) (q (w 0x2fc1b38365065e 0xe241c580bb08fe 0x17b42e180eb01da 0x12ac01785970aba) (w 0x12242f988870bd6 0x157c050c1f701aa 0x17ac379802f01ba 0x14f413e85f50bf2))))) (q (q (q (q (w 0x1e5206ac5af116a 0x16bc13ec0dd03ee 0x157c42d851f0a7a 0x221e2cb80d5116a) (w 0x7dc443849d01d1 0x3d423f85af01ba 0x157c42d851f0a7a 0x229a06ac0d5116a)) (q (w 0x282074c5c50bde 0x17ac37980dd005e 0x14f407485f50bf2 0x22d42d7848f0abe) (w 0x121c2fb40a181aa 0x3541b680a081d3 0x121c22c85f68143 0x16bc36d86ea81ab))) (q (q (w 0x14f406e80a10b2e 0x41c1cc40a18b5e 0x6d404c81ee8de7 0x1b44144822a8133) (w 0x7dc3c642898862 0x221e0fb81c68f1b 0x7b2094c129038d 0x22d60db88a583ee)) (q (w 0x4a245cc1ad0f55 0x224c36d412983aa 0x12dc420812a9177 0x17d2095c1b50dd2) (w 0x224c0f841b58fd2 0xf440da41f183ee 0x5fc1de8193079e 0x6620e8019003e)))) (q (q (q (w 0x17d40bf81930fd1 0xefc1e783d1003a 0x2214271839f0776 0x58c09580190396) (w 0x170c2f981f102ce 0x10740fb855d0bda 0x224c1f6401f825a 0x47a095c1f702d2)) (q (w 0x59c0b181d30032 0x7b409481c7039a 0x7dc2ae85ed0b86 0x6dc00f4019825a) (w 0x26409585f30032 0x1e642af4019825a 0x10642fa85f30806 0x129c050857d0826))) (q (q (w 0x16bc0fb80190be2 0xbc050857d0b2e 0x7e2f585f90956 0x10c43f087b50f21) (w 0x6542fa85010806 0x64c2e285ef032e 0x17d40d487e88133 0x47e2af83cf07a2)) (q (w 0xcb426684e90899 0xeec23c847d073e 0x6cc09685f90956 0x26403486e88253) (w 0x170c0c0817b00ca 0x7540fb855d0bda 0x7a4094812d0bf2 0x121c2f985f7023e))))))) (q (q (q (q (q (q (w 0x15f42f5849b0912 0x165c2fc85af0142 0x165c09688868253 0x4a42d780a10afa) (w 0x221443c4129803e 0x17b40bd80990257 0x17dc2f981f70aba 0x58c0954099825a)) (q (w 0x4b408f81290132 0x15f42cb855d0bda 0x17cc24d85f90142 0x16bc00f84870912) (w 0x7c2d784870dca 0xbc43f85ae803f 0x12b4050857d0826 0x17ac00f80c90bea))) (q (q (w 0x1a403284b48133 0x7c06a8098823f 0x100c218401f8b5e 0x2643dd873e8133) (w 0x6a42af40d58806 0x3562e285ef01aa 0xa22094c10b0745 0x642f8412b860e)) (q (w 0x15f42d7859708c2 0x17da00cc5f90142 0x1eda050c5971176 0xdb41cb83951156) (w 0x656162843282f7 0x2820bdc10902f5 0xe5200cc5af0032 0x116400c40a18cfe)))) (q (q (q (w 0x224c45985968033 0x662d780190bee 0x7dc08488750a3d 0xc8c451847c832f) (w 0x124c2cb8197072a 0x3542fa836d093a 0x12242f984870bee 0x16bc00f85f90032)) (q (w 0x102c325868c81ab 0x1d141cb87bb0f42 0x17bc08488a1072a 0x17dc24485f30b8a) (w 0x3520cbc36d090e 0x147c2cb85f903ae 0x16bc00f8019032e 0x6424385f708b2))) (q (q (w 0x13c2ba40198b5e 0x203a00fc3ff0e16 0x67c45b40d5859e 0x6d6244887e832f) (w 0x71e1eb82d50865 0x8aa0e9c1f70c79 0xb4c33f41e987be 0x41e08388b083db)) (q (w 0x7c600c81db0abd 0x7c410381a70abd 0x1944365861683e3 0x6e626281b88513) (w 0xc5a167c0610105 0x6e2104c209041a 0xfa04ec113013a 0x8bc31c41b980f2))))) (q (q (q (q (w 0xcb602f80ee85ab 0x17921d1c05f09e5 0x17821dec417081a 0x63a1dfc41f083a) (w 0x218a1ebc19d0266 0x1c321f6c125001a 0x1c94312444d883a 0x1276308871688f3)) (q (w 0x131620f84130bc9 0x14e02983f508ed 0x13421fac03b01a1 0x8d223bc36706ca) (w 0x4400a4235845e 0x121c2f34015800e 0x134637c8622899b 0xc1e183830d0199))) (q (q (w 0x34003801109bd 0x1c00884dc89d3 0x84c2bd451f801a 0x14da2aec217001e) (w 0x1224276457d81f2 0x122431045c58f5e 0x73231cc0db0b7a 0x324311464b8182)) (q (w 0xc9c1bb46518c3e 0x5a43c64377845e 0x16fc24486228df3 0x3e407f84f28e1b) (w 0x1e4606e875a8e2f 0x203e2c784890b41 0x21062dd81690c3d 0x16b2431c1050355)))) (q (q (q (w 0x16042dd487580da 0x21e61d983e88b03 0x16ba442c0f70a7d 0x3e428848879126) (w 0x100c3cc489381fa 0x147e307851e9143 0x17d2451c79b01d5 0x522ecc5d90fce)) (q (w 0x17c27d40158a0a 0xcb2455c0ef0a0b 0x1e6c3ab432d816e 0x11d445548b18a3a) (w 0x1d5c02f84f09157 0x220c28048b381da 0x3fc07e84f09107 0x22ee0ed866e916f))) (q (q (w 0x15ea45ec05f0ecd 0x11a431b48bf84da 0x193e154864e9183 0x3f43c080fd0f79) (w 0x7f43bc88a28f03 0x7f419487808f7b 0x187c24485ba8653 0xfa620183e88f03)) (q (w 0x230e23488a38e02 0x185a462c70b10a5 0x10ca463c5b70912 0x117c2fc43c7878e) (w 0x232e19888c988d6 0x1f9e28f87e710c9 0x129a3b7c1770edd 0x88433e48cd90d6)))))) (q (q (q (q (q (w 0xaa41f584010e3e 0xe2c0b4839d06c6 0x18e42d785f3070e 0x17bc2f883e9083a) (w 0x119423486ed0a62 0x3f40bb81c508d6 0xca446580c90652 0x232c23585d887d7)) (q (w 0x17be1f5832901fa 0x14f409783650431 0x13dc21183bb0772 0xe1c1ce82b7056a) (w 0x17d42d785f30716 0x18dc2f685f70be2 0x1a2408b412f82ee 0xaa440342198d6a))) (q (q (w 0x3f4235812f0716 0x232c14681770e02 0xca423284690bde 0x7f4253412f87d6) (w 0x7f44438882856b 0x152c02f8828856f 0x1202194c5bf0a1e 0x7f4232852b090e)) (q (w 0x149a1dcc5290a32 0x14ac46184870db2 0x3740fe817708ca 0xfae09785190a22) (w 0x9b423588530af5 0xfac1dc442388d2 0xabc32a412f825e 0xfae15782968773)))) (q (q (q (w 0x81c2a081a709d1 0x120607980f90e2e 0x77406488630651 0xad631c82b48653) (w 0x186c2f3806d07d5 0x21d41f544f78c4a 0x121c2dd85b70b5a 0x3a42d743eb89ee)) (q (w 0x1b421185e889ef 0x152c06e80ed00ae 0x1c040fe845f0b7e 0xad40bb846508d2) (w 0x119419484690c6e 0xad60bb81fd025e 0xca602f81050a1d 0x18942fb83b90bcd))) (q (q (w 0xfac2d743b9890e 0x7f43b743b98772 0x9b4385857a87d7 0x11ac1f583b90846) (w 0x1c0415a81771186 0x233215ac46508d2 0x7f423482b50c72 0x4bc0ee848108ca)) (q (w 0x776082877e825f 0x13a215ac11907fd 0x20542f943b98a82 0x120639285ba87d7) (w 0x1eb20f9c1f703e5 0xdf414b44e98c12 0xdf610e87a2852f 0x6fa2f6c2270f11))))) (q (q (q (q (w 0x7ec3ca402b8056 0x86e10d881c837f 0xab20aac1e102a9 0x87444d42ad86f2) (w 0xb5620d82d486f3 0x21222f7c8450d91 0x2a40a0465585fe 0x1b26244886e8283)) (q (w 0x8d2226c1f90899 0x7dc32942358836 0x44e08986e88ca7 0x73236cc3810ef1) (w 0x106432d46e983f2 0x17b610e85ec8cb7 0x21ca10dc2230435 0x7dc398470b83f6))) (q (q (w 0xab625582ac8e3f 0x194a398c4530f51 0x2114095465390d6 0x1dbe0fe86d88257) (w 0x10ca3bcc2211009 0x104c456477f8552 0x147c3d7849d0f13 0x17d40cc886c8f2b)) (q (w 0x69c40b47a38be6 0x13cc19685108f53 0x143c19584f0865b 0x201606e85b08f5b) (w 0x201e07980ed0a7e 0x148429f88050ead 0x201c02f8503020a 0x2016079812f0bd6)))) (q (q (q (w 0x22cc19680dd1155 0x20140858109056e 0x13ea15bc1fd01e6 0x2016286832d890e) (w 0x14ac403c4870a31 0x149c2448518902b 0x21040cc8508902f 0x1f041aa481d82d2)) (q (w 0x1f063a182dd0732 0x13ca409c8130b5d 0x3d42a3482981f6 0xe361c683969093) (w 0x20a2436c7650731 0x1fc23b6c76d01ea 0x16c2414c395068e 0x4bc30186010f12))) (q (q (w 0x1f04401842a8f13 0xe543a2838d0f6e 0x48c3c4836d072e 0x1f0615b82070f52) (w 0x21be33f868f072d 0x21bc343c6870c55 0x1f040aa834d068e 0x1e5415b87890246)) (q (w 0x127445687ae8f13 0x5dc3c481db1182 0x35c1b686948f13 0x18e4276816910d2) (w 0xd2409288c30f5e 0x4bc0bb87891176 0xa5a15bc45f056e 0x16dc2d680630566)))))))) (q (q (q (q (q (q (q (w 0x8242e1478989f6 0x17cc19585268413 0x1f061b683968f2b 0xada437c36d0d15) (w 0x1c942d842b788ca 0x21ce0fb85bb09f6 0x220e2d783270b61 0x1792439c1f710e6)) (q (w 0x18c631886190836 0xcae2f8832b0a49 0x226e294878b0a8d 0x22ae31084150c35) (w 0x134a459c6ef0865 0x221428148c18852 0x68c06548858e2e 0x233645d86af1197))) (q (q (w 0x16dc292878b0a85 0x226c2dd478b8be2 0x2dc327489b8bea 0x233e19385fc8c9f) (w 0x23462dc84150b6d 0x234e2a184150a89 0x14fa424c8490a51 0xbb41ad48d581ea)) (q (w 0x14ac07a854891af 0x236e20b85e091b3 0xade357846b056d 0x21ce0fb88730b7d) (w 0x11e6240848708f1 0x12062dd840f0b6d 0x2376300840f0bf9 0x21ca46fc1611149)))) (q (q (q (w 0x4cc41e48e181e6 0x7dc3d788e38336 0x193c3f348e5856e 0x157c1a485130716) (w 0x214419383488c9f 0x239425347e78abe 0x1eba472c2890c72 0x208c2d6807707ae)) (q (w 0x16bc2db85b108ea 0xf5e30281f711c2 0x17aa470c0f30ecd 0xabc29045d98bb2) (w 0x176445888e1052e 0x1b3422880570f16 0x1814079864f0266 0x1272086c10d0342))) (q (q (w 0x16da2ecc7af090e 0x226a327c61b090e 0xadc1eb80f3021a 0x16c42438602821b) (w 0x11e6402847907af 0x129a0e9c5d903a5 0x3cc086810510e6 0x22c624385ba900b)) (q (w 0x11e440248e18c4a 0x11e6079810d020a 0x9b4408863505bd 0x213e207884e900b) (w 0x1ec26e848f0851 0x1f5413683f7100a 0x11e431888c5109e 0x43408282b70e02))))) (q (q (q (q (w 0x180223cc0f311ca 0x201631385f5064e 0x18a4427c4870b7d 0xc9c074888291cf) (w 0x1872074c3d711ce 0x129c20785f1119e 0x21cc23c880501d2 0x436079810d020a)) (q (w 0x1fc090836d1115 0x4cc366804b0056 0x11e62d585b50f8e 0x7dc2da8203107e) (w 0x103c3c548058216 0x226c08480f3094e 0x11e2439c10901e6 0x11e608584870406))) (q (q (w 0x16f42a480dd0ea5 0x3cc05b820108f2 0x21cc27b8109102a 0x43447282b7100a) (w 0x11e644185be821b 0x1e523a9c1f70eb5 0x2016409870d0912 0x81a086c4650219)) (q (w 0x74c3d748138336 0xadc40c851f0992 0x17fa086c465021a 0x1bd20e9c5b10912) (w 0x11ac0864819824e 0x26442b885c821b 0x12c015840310bb 0x76c09986cd11c6)))) (q (q (q (w 0x11943e388cd0e02 0xadc0bb81a3108a 0x1872086c469021a 0x12a15bc627081e) (w 0x1bc44446278266 0x133626685ac80df 0x16b23bac16d0ee9 0x1bdc1154873890e)) (q (w 0x189e0cf86268def 0xaf611282bd0ded 0x67e0cf81330311 0x16b2441c48f114d) (w 0x1c62444c5b70836 0x236c30b48a78886 0x233e37d829e919b 0x178a15ac6890569))) (q (q (w 0x233646684150836 0x73c0a887830865 0x50605380a90282 0x73e02880490961) (w 0x223a3c1c42b0921 0xba4341488f8592 0x23961bf85f291b7 0x1c142bd82410e01)) (q (w 0x1e8a120c00304da 0x20d40c247a380be 0x8ec37b88af0d7a 0x1aa4004802f058a) (w 0x9fc44c423b8d0a 0x140213fc10b0252 0x16bc13f88e78f46 0x1aa4004823b06fe)))))) (q (q (q (q (q (w 0x108c351846908be 0x8ee342802f0a62 0x5a43d183ef0f39 0x17c42d78501073a) (w 0xbc472837f0dda 0x1d43518469038a 0xc45f823b0d0a 0x20e211dc5310d0a)) (q (w 0x4e403d86f5106a 0x1aa400480030476 0xe042ef41398d0a 0x9fe1c085e08477) (w 0x1e8209cc46b0271 0x21e21f7c21f080e 0xe042ad4423875e 0x19b61bf866c8bbf))) (q (q (w 0x17d22f8c37f0be1 0x239c2d7479d86fe 0xbc342812906fe 0x42351c8af0d46) (w 0x4e433686a911c6 0x22bc21440118d46 0x4e4336801104da 0xda417940118d0a)) (q (w 0xda6017836106be 0x1194005826f039e 0x11ac34281390022 0xb9c0dd867c8023) (w 0x6ee017836d0eba 0x12a351c3810bcd 0x84c14f47a3824e 0x11941b448798422)))) (q (q (q (w 0x4e4336826f0122 0xda6008802f058a 0xf8c0c2815b0281 0x2143d586d10dee) (w 0x1f1a042c2a50d4a 0x2140d1814191c6 0xe5c39987850de2 0x1adc09c836d0d7a)) (q (w 0xbc162837d0d52 0x1bda008c3690022 0xcec042c3330672 0x11ac0084139858a) (w 0xec41d9842c8023 0x11ac008868486d3 0x2441af401188d2 0x4c2ef409184de))) (q (q (w 0xe042d6437d801e 0x20bc139835a8763 0x1c9c14287b6885b 0xe042ca46b78676) (w 0x241be43818022 0x1bc63e2875c86fb 0xbc33e87a70375 0x1eae0e8871e8377)) (q (w 0xbc0eb810910c1 0xc6c3cf47c58702 0x117401787270f6e 0xb9c39f81ba8f3f) (w 0xbc3cf83930de2 0x1a1422e837d0476 0x1c9c18d87088377 0x1e7e0af80068de3))))) (q (q (q (q (w 0xd7406b86db0761 0x177a430c6a30702 0x1dd410082030f3e 0xd4c093812d0d66) (w 0x40c12c825b0762 0x1f1443082ef05ce 0x6ec3788393072a 0x117423386b904fe)) (q (w 0x1a8c1c0837d074a 0xbc25286850476 0x8ee10986c08377 0x8ec1ad8319053d) (w 0xe4c0dd802f0d16 0xdfc2cb427f805e 0xdfc00c429f8022 0x9fe13f837d8022))) (q (q (w 0xa6419086b50d61 0xb9c1ae86b706b6 0xbc13f868b0d06 0x6ee1be86890376) (w 0x42442f427f88c6 0xa7e14f802f03ae 0x24421487970cd9 0x12ec37b437d8d0a)) (q (w 0x1a243458461072e 0xdfe01783930376 0x114c0c287550741 0x125a1c0c46105d2) (w 0xe041bf879d053e 0xc8c23080910be2 0x1a240088393072e 0x1aec342802f0376)))) (q (q (q (w 0x1cc4341401184fe 0x1a1400882c50576 0x1a24017868b04fe 0x460dd84590376) (w 0x225c31f88db06f9 0x4413f86850d52 0x22bc0dd802f0d12 0x1c9c17687088023)) (q (w 0xbe199868b0206 0x6ee11282e9105d 0x8aa046c0550119 0x1d2a13fc60f0b9e) (w 0x2c4066429f850a 0xaee00884a6819b 0xbb61de84110c3d 0xdf62c7844d0b6d))) (q (q (w 0xdfe45b84850a41 0xe1a1c0c7170691 0xbb42f143878022 0xb4c1cc42ed877a) (w 0xef6008887e8763 0x204a1c4c0110711 0xb4c379448583c2 0x3ae00880ea892f)) (q (w 0x1f820e3c1a5038d 0x443b144a58806 0x17a425485e4894f 0x188c254861e8b2f) (w 0x176c25585e88bbf 0x18fe25588508be3 0x12ac2ff466d8692 0x44357816909a2))))))) (q (q (q (q (q (q (w 0xec608583b08d0b 0x1a8e30e84a90c31 0xace25482b30a1d 0x1aa629d80f50a39) (w 0x1ac6283812d09f1 0x3b2039c13d00e5 0x1ace06b80ed8022 0x1ae630c812d0b45)) (q (w 0x3b20dfc011037d 0x4432f46bb80da 0x3be00880ee8cbf 0xe2a188c0110621) (w 0x44078438b8022 0xc56008831481e3 0xc4a18bc011062d 0x4414a43138022))) (q (q (w 0xa4e0088292852b 0x1da2360c0110e49 0x4431646f38022 0x26e008809a8c5b) (w 0x22b2021c0110085 0x4401047258022 0x1cc600887488043 0x6d23a4c0111065)) (q (w 0x4435741b58022 0x9f6008827c8d5f 0x4ba3b1c0110eed 0x4431e412f8022) (w 0x1da6008889a8c7b 0x1ef23bbc0110f15 0x44104478b8022 0x436008810c8413)))) (q (q (q (w 0x1892008c01101a5 0x1d5a069c4ad0192 0x37407647978932 0x21140d180208f3b) (w 0x161e2c3858e8f3f 0x1ba23dec2e10621 0xb8418947c5825a 0x20ce13182949027)) (q (w 0x159c2db485f86b6 0xc52430c5250a86 0x1d9c28c487f845e 0x78c3e347678b5e) (w 0x624454818c912f 0x22a602f80ee9137 0x3ba456c05f0a01 0xe6207dc06101f6))) (q (q (w 0xaa41c548af8256 0xbe404f84ca916f 0x8d61e782348997 0x81c46dc1e10939) (w 0x239625482ba91c7 0x239e0fe806d01e1 0x432095c12b072d 0x19fc1cb48e988be)) (q (w 0x143407b854891d7 0x12740798207034e 0x1f2a46cc8d911b6 0xa043db47cb8016) (w 0x174c30887270676 0xb9c3b8822a8503 0x18442e9869106b6 0x95c128873a8ee3))))) (q (q (q (q (w 0x200419188b684af 0x189430184ad11b2 0x101c2018733066a 0x1c042e9861107ee) (w 0x34c314433588b6 0xaa43a440d38956 0x17b41ec86f6916f 0x87e10f82250596)) (q (w 0x10ea0f4c1e90ff1 0x10dc3f7443b8926 0x34003884c8bdb 0x23c023828a8def) (w 0x1e442340478546 0x5c60b881730006 0x20ba145c39d0875 0x1fca21dc2ff0f0a))) (q (q (w 0x1ff23f7c4490a62 0xdd432447f386da 0x211e03088328ff3 0x1732338c6710141) (w 0xdb4406484d8c82 0xf6e1ed843291b7 0x3b2476c2a90529 0x194c1be48ef80be)) (q (w 0x4cc025807e86fb 0xb24218404b8d9a 0x7c607981f08267 0x7c428080f70a79) (w 0x14061ec843283e3 0x90a15cc2b90711 0x12b415c4653805a 0x125e1a684968573)))) (q (q (q (w 0xfe2478c1070cfe 0x93c32948f389ea 0x4dc280818f079a 0x106415d48f587b2) (w 0x191e20e864691ef 0x217a47cc2d70fc5 0x13e438c830300c2 0xb2c34d822b0b2a)) (q (w 0x213439582a905ae 0xf9c2018099094a 0x1e4234dc5a30b3a 0x165410384f901e6) (w 0x10c4395815b05ae 0x4fc2c78535085e 0x169c25485a3104a 0x15ca47dc4990d3e))) (q (q (w 0xe9c23688f50df2 0x167439f82e905ce 0x16842c785350926 0x102424786890eba) (w 0x209409f869b11f6 0x1a7c2d384a90b46 0x1c9c1aa46f9892a 0x1be41c982ff0da2)) (q (w 0x216c2ce86890eba 0x1a7c412813f0d36 0x12a42d18409092a 0x1be62d388fb091e) (w 0x20f413183b50ae5 0x1c9c2808151048e 0xb1443c84330da2 0x102424786f90d7a)))))) (q (q (q (q (q (w 0x1a6c2d088fb0802 0x168c2c78825027e 0x167424a869f0952 0x1e4429a43b58b4e) (w 0x3cc085840189f2 0x60440e85808ae7 0x3cc076469b82fe 0x1be60fb82070da3)) (q (w 0x1d7623083a70799 0xf4a377c3c30ddd 0xa8c15283d384a2 0x81c0a683ec8f23) (w 0x16240d0818d031e 0x183c030806d0a16 0xf4c1cc458980ae 0x179415182a5072e))) (q (q (w 0xf4e02b860f0b12 0x35c13381850455 0x17d22c4c60f0b9e 0x9442c48797063a) (w 0xa8c152836d0726 0x142c29480610bca 0xf4c079810b0212 0x3ea128c0570552)) (q (w 0x1f0205bc499016e 0xba07dc6010552 0x944368402f8672 0x180407d87a50932) (w 0xd6c3ec835c81f7 0xc7624c88e884a3 0xf4e2d288d90105 0xe1a2c4c8110c71)))) (q (q (q (w 0x119c2fb46d1864e 0x1f6620c83bc8f2f 0xffa40ec0c10f2d 0x3aa138c27102da) (w 0xd0c38c482581ba 0xb0616086fb0d22 0x24401684290241 0xb639d881104da)) (q (w 0xa5200fc26d003d 0xe4c31282a90822 0x2462e98611101a 0xd2c090c7c90c51) (w 0x8ac2fb852b0122 0xb8417582ef0212 0x174c308835d0cce 0xdb4214826300c2))) (q (q (w 0x35c3a985bc852b 0x10a413582950687 0xa562f3836d11b2 0x134c139834306bd) (w 0x179c1b688d9052a 0x23643ad42958a1a 0x1c9c11583b10a1a 0x179c30885d305ce)) (q (w 0x23a42d2434381ae 0xd7a1a5c49903f6 0x10441a58343108e 0xec431282a90a1a) (w 0x1c9c115880d0726 0xdb42f385d30c22 0x1bac33e434385ce 0x1d4e1b682250f4e))))) (q (q (q (q (w 0x152408681bf0b49 0xd7c31280d70952 0xa0431487f90a56 0xdb43a9833b067a) (w 0xd0c1ad4281861e 0xa523a9c28106da 0x42c0288275106a 0x18441408727072a)) (q (w 0x1463a9836d0ba6 0xa04028834306b9 0x324090405186da 0x1efc13180908243) (w 0x143403081210caa 0xe54084810b0a56 0x1442fb836d0bce 0x42c14a409185c2))) (q (q (w 0xbcc3f9838d000a 0xdb4308809105fe 0x1ce2028c82f00a2 0xdc0684091864e) (w 0x3a6074838a806f 0x9ac3ea83a50f7d 0x55c3314121844a 0x9b431a42258132)) (q (w 0xd1c1a6810284d7 0x124c21c847a84eb 0x25608280948503 0x213214ac1fd01dd) (w 0x18dc15d42f38806 0x17f407e85248687 0xd161a28676868f 0x214442184ab025d)))) (q (q (q (w 0x196a1a6c1db0692 0x16c428185ff00c6 0x1a1425585b08873 0x3242f8447b89a2) (w 0x17c643c85c089a3 0x18d608581a1040d 0x12bc1e683f30eb9 0xfce3cc813707b2)) (q (w 0x73a257c1fb01e1 0x23a43e841cf8006 0x84c15346558932 0x104c363465b8422) (w 0x144445e853c8cc7 0x1cd43ce468589e6 0x12a442846c78a76 0x42c3d487538a3e))) (q (q (w 0x23a422f87a78d3a 0x1f461b6869c8f53 0x19ec29681010e99 0x143c2eb88c90a96) (w 0x1a7425485bf0c2a 0x173c33d87688e9b 0x14a4080860f0d3a 0x173c28585470cf6)) (q (w 0x1a74235874d0c1e 0x117c3d488e90b2e 0x1a163ce86848203 0x1d3602f87ad1159) (w 0x11d6077868508e9 0x1a1628184ab0a1d 0x1da606488bb0cd9 0x4323d4c4651185)))))))))) (q (q (q (q (w 0x14b231fc0c90c7e 0x3742b386f90652 0x152c31f81a91192 0x1da401084ab0b7e) (w 0xca6064834d021a 0x148402f81050a05 0x17ac06e85670df2 0x4343b481a908d6)) (q (w 0xd2408085b10192 0x841a683290a7e 0xca608080c90caa 0xa94129846907c5) (w 0xa7409486a4869b 0x128439e429d86da 0x654003834d053a 0x76c16283690192))) (q (q (w 0xa7410287c0853b 0xb143e04205858a 0x20d412a86a4853b 0x8ac1f1818502a2) (w 0x10c420484690e4e 0x19fc35e8203032a 0x81416283690192 0xbf20c2c29d0216)) (q (w 0x17c414e81850976 0x6160808329058a 0x84079810b0d8d 0x8160c285ad0caa) (w 0x40410288bb10c9 0x13440974205830a 0x840c282050bb6 0x23a2097c1010caa)))) (q (w 0x12a0c2c10109a2 0x18d43e386cd0056 0x40409781a3108a 0x68c422883f030a) (w 0x215a015c101025e 0x119438081858806 0x211446586cd0282 0x102c1a308d2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,15302197383),(6,15302197387),(8,7453178230496528367648),(10,11275468816),(12,14362787926),(15,8670996659617236795531),(16,11677450286),(17,70427603630808318149271692),(21,13825925198),(22,8670960620924613181609),(23,74962071799252529322844354),(25,128106460790951),(27,65289410679054060817121415),(31,96218677321870),(33,18279035125073978580615125630349525058),(35,71636529590043331395698824),(37,62266432011214133220475014),(38,119309226336310),(40,73148646176342437403394162),(41,130305953980587),(55,1058442681200550027),(57,1040428282691068039),(64,113261375783055),(65,47832447057934),(66,5030634338326197174999436398035138),(69,6493974569610265051272),(70,62871669612198455084662920),(72,4464621025927757422624),(74,7674638252319962136712),(76,132506923434160),(77,12470512452569527910470),(78,282270278373146871828672757766),(80,8412728726288393060512),(81,7969948304129337270408),(86,120958292803731),(91,581012185988407313),(100,2040049),(101,132502963740840),(102,65289816399337291370348680),(105,133049564938337),(106,8892357580805304238225),(108,15089733908563463725062),(109,15704481907),(116,5030636812392370070603129745440800),(117,34087008157718),(118,34087008157710),(119,34087008124942),(120,34086605471758),(125,1080934836585889873),(128,16107626574),(129,614091408168631960482851913922),(131,8412728728487013326993),(134,16644497536),(137,2028404386284037923462673126735878),(139,873790146729820294),(140,873792345753075846),(141,12215279762),(142,124804368777350),(143,14942159963120948363279),(144,133056679346381),(146,1597608),(148,123709823770769),(149,72846082644010058443522208),(151,12282347598),(152,10847144907794660253702),(153,1085497266461343889),(156,596756620582909860518079094978),(159,12215189558),(160,1053967669412626607),(161,1035927981128999046),(165,15089733922307694616582),(169,128655277023401),(170,123709555024025),(181,10994736881380184383498),(183,11678343306),(184,1053968771004883115),(185,15704875146),(189,9150675057029187911833),(194,8892389113699142860943),(197,1085463728604979342),(202,1085495068646301872),(203,132503567720617),(207,1085468127255675049),(213,132503500488849),(215,8855265913380808163472),(218,70376127029307),(220,932341341543014539),(221,1094503367077175502),(222,16241836211),(223,30238516133913),(227,1085494517279613073),(228,30790016974870),(231,1035945575932190859),(233,128657893843040),(238,101166412406929),(239,117657945169943),(244,596758131740184376055030104233),(246,8412728729037776109713),(247,67074169126938),(248,14362001441),(249,549471593488007194),(250,265742617940377622),(255,1053942371987087403),(258,132505044181167),(260,14361845782),(268,8117513262164612366470),(269,1085491218744606873),(271,614091105937177056825088426153),(274,132506923434153),(282,8596646656944328073263),(285,8412728726839155613899),(288,8929282591398986629255),(289,963883583378350214),(290,1035941177416278150),(291,69521130771167260737863874),(296,14765670546),(299,129207180583113),(304,1049465169229701254),(306,508960090381475872),(309,129206509445262),(312,1058470171138973835),(314,614091408168631960483187409049),(317,15101264080),(318,32439284244505),(319,1080980472493310064),(320,37178933583177474428526617),(323,13087678639),(324,131957100691567),(325,4759782451802939383890),(329,495439944778072134),(330,25840670916622),(331,463918595744325646),(334,132506252337312),(335,1121529912643690701),(342,544988886527975456),(345,9150233649832362909775),(346,71032730821583759226257542),(347,1117024664419237999),(348,508960090381090833),(349,70376932360254),(350,614091105752709606192388309186),(352,8892389114798788960450),(353,788221204657979531),(358,8412728724089973784721),(359,391856601981779985),(362,3800470679781707800623),(369,1522263958689046546),(370,1522279351851835410),(374,131957100494959),(377,132506923327594),(382,132506252411087),(387,8154420235271450837128),(392,48384350765126),(393,48384350765078),(394,48384350666774),(395,47834259308566),(398,1499199),(405,8486466127797655748697),(406,79173092532240),(410,75264561553607564885311602),(415,9187505488733100589209),(417,8855473078960982540350),(418,9187505493131348426912),(419,1035951069798907937),(420,15033761888),(421,16241279039),(424,932356186829086859),(425,517946396499173414),(428,9187505493131415535776),(443,4464575989931483717654),(444,1035951623716331725),(445,436883250863095830),(446,8634112154469145108494),(447,123155504037921),(448,123156577779745),(450,1040445326933483655),(451,576514084792107040),(452,576514084792041504),(453,576514084523606048),(454,599231896087867831312828760224),(463,194621209395299),(464,5030641767175432444328564204421298),(465,79167991545871),(466,1859799),(467,16242262243),(472,123709555286161),(474,136351656714294),(476,1376284),(478,70376932360251),(479,126457662529583),(483,8892371089404491858087),(489,1089971173032910862),(490,13282155690358707970088),(491,133055940354144),(493,1121528812326690992),(494,1053939081573359751),(498,131957033476281),(500,132506923581614),(501,8634085150470546735193),(502,15302221992),(503,9003069579242119995586),(505,8892371083905390207145),(506,65289410679062857111486612),(509,8486322025257252274310),(510,129758144340138),(512,55011437810577315182592032),(514,92919471218833),(517,1026940026280878283),(529,15772459182),(532,14765605011),(533,130307833077937),(534,990907380568522891),(540,579423643544551070114022547494),(541,596756015824816117027492692162),(545,16645005523),(550,463901001410535438),(551,1675405039931916340),(552,932341891634348177),(555,136355885498580),(570,64683139808133502906662926),(571,123314123386407213708361757),(572,1117015867252219962),(573,9150639026029722607659),(575,117659959230487),(576,131956831281210),(578,96218610139289),(587,123708548259985),(590,16241721458),(594,132506923376816),(595,32437740716054),(599,30238314774542),(600,8486466158039661658246),(601,819702964897103897),(602,14942159955973048975366),(603,15089733908562725388294),(604,15089887040847405711394),(606,15101214874),(610,131955220668463),(612,15436415078),(613,16617236416925606785221221818539524102),(614,133054732394574),(615,14942313105852063088706),(616,1085490669324083278),(617,1089951383434608754),(618,127005807755318),(619,12416393270),(620,3187027),(622,1080944184179867760),(623,80273610948636),(627,1116972981198831736),(628,126455716896870),(630,15704850538),(631,15705358563),(634,2040035),(635,133055269265494),(640,1085494517749383337),(642,79168729899023),(649,11275534360),(650,1026936177184751770),(655,16107503728),(664,1859767),(665,1085481323207401670),(678,1049399193229869094),(680,8265082710607321956496),(682,80273610948666),(683,47832447057946),(685,927821796849270862),(686,15772180654),(687,14362673238),(688,8966144552701491953818),(690,508960089509019662),(691,47832715468825),(692,436892598725197841),(694,48384350666807),(696,463919145969926223),(697,68008792693288696231190582),(698,8412647653798116016270),(699,7158124910807975280774),(700,1053965464549842987),(701,1058470170803421322),(702,6510034977),(704,1080943079298834479),(705,4243246591743059877926),(706,4243233079294842822703),(707,69519949891262831195979823),(708,1089985472925646971),(715,1117024662808698958),(738,15704850555),(748,16241721467),(751,1117024664687747178),(758,1058469621853167731),(759,9150670557827942449320),(770,1117015867252736089),(787,1085468127255666827),(789,1597594),(790,508950743660183622),(791,4169428084752130891850),(792,131956832059503),(793,1026942225639678146),(794,123707407589521),(795,131956831797359),(796,16242262139),(797,8412692696941886718105),(798,576527830096863294),(800,15839617219),(801,47832514355250),(802,1089992620221554834),(803,3800308532600855978026),(804,1117025764669882573),(805,391847256133091366),(806,9039999100585275785418),(807,133056343007334),(808,128650914431082),(809,963883583378350223),(810,63),(811,1013423728900579470),(812,4464621033075656671270),(813,13893132430),(814,1062978716488294539),(815,279253415614423054),(816,53330005139470),(817,508933149326360590),(818,111607544397852),(819,8412728728487013384346),(820,132506923581642),(821,1085491219751624864),(822,136354475606145),(823,132503500562592),(824,8892357587952599580832),(825,1008886590141939808),(826,8412728729037776216258),(827,8412728726288862822560),(828,1040449725382910157),(829,1026944423991722137),(830,1117025764334338260),(831,1026944424931295426),(832,8486511180284925698087),(833,8412728724089973891266),(834,1117015862554927120),(835,195),(836,1802435),(837,1876188),(838,8302012230850764619936),(839,74962330031147164536209602),(840,125359158264002),(841,9150593984536427307062),(842,1013430875457847450),(843,14315123807345938333762),(844,8892357587952935248066),(845,594281946330587711033676447758),(846,136355549806721),(847,1117015865105063990),(848,14832279698),(849,1117024664419311718),(850,7674777888649368436870),(851,1035945575462789254),(852,113259898847265),(853,131956831969391),(854,8154433759264942268552),(855,1425454),(856,8486322008206566809616),(857,85216312164366),(858,120960373612683),(859,599231896087867831312895844546),(860,8855473083357954695207),(861,355818458577109018),(862,1085491220020134095),(863,129206710821018),(864,508960090112655377),(865,133605092835482),(866,1117019166458519654),(868,58827831918639),(869,131957099716711),(870,100617059377294),(871,15435874331),(872,4722911471757045719072),(873,131957100232815),(874,4464503913093844484121),(875,1053965469784858720),(876,355818458577109014),(877,63225878470682),(878,118761685803158),(879,8412683687543608795336),(880,968387732895285383),(881,113812742193233),(882,7651246166),(883,900821639964467334),(884,247725470450499606),(885,16711041110),(886,7651115062),(887,128107467563142),(888,8670996659068152242370),(889,32437740740630),(890,1053938531213361290),(891,1026927379413794958),(892,828759092419051534),(893,8892357580805304344770),(894,1040449725315760270),(895,33249260347934903093248014),(896,16242229475),(897,129207784136843),(898,129206509420686),(899,72846488503903778604712080),(900,129207717478605),(901,47832514355238),(902,136355146326136),(903,132506923581610),(904,1058460275534569670),(905,129207784546474),(906,932356185352691847),(907,9664471073),(908,134156593750236),(909,1085485721589465289),(910,16710811702),(911,517946396499173398),(912,4501523521823851372599),(913,132506923581645),(914,70376462598203),(915,8412728726839155589314),(916,1026936177319018690),(917,1085497267669557417),(918,66524144877593),(919,68916704763853643288092819),(920,576523981403512894),(921,9187505493132019597506),(922,113259361722383),(923,8412683686994054299790),(924,508960090113040416),(925,129206576603334),(926,1085491219147604166),(927,8892357587952331268290),(928,123709555318944),(929,9150598488137598763160),(930,123709823721632),(931,15839469781),(932,544988887132012576),(933,136905507045596),(934,74961296707196870690463759),(935,15772262554),(936,819750799357165583),(937,136355549347969),(938,12013756554),(939,391847254589390873),(940,123709823754385),(941,355818457570426897),(942,1053969871657287846),(943,132506990739625),(944,990907372581347360),(945,355818457570394129),(946,8412728726838417309849),(947,7895891044779801444366),(948,1085490667780833409),(949,4464621029226963197977),(950,10201727009),(951,43433863675926),(952,73148683074331435402330226),(953,129207784562893),(954,129207784300683),(955,1035945572240769056),(956,1008923428546789520),(957,48384350765111),(958,990839752347803680),(959,132506721845329),(960,131957099815024),(961,1099006966704513201),(962,8892389114799325806786),(963,136901010129049),(964,69520835334980020468138031),(965,113252852039702),(966,67074169061405),(967,3210012722242284470297),(968,8412710712440176369806),(969,508963939410526278),(970,8634040080387332194393),(971,133056410042454),(972,132506990731433),(973,13825064987),(974,279255614637711374),(975,132506519584814),(976,9003074082841747325122),(977,96768768434215),(978,16107044891),(979,1117024661265326209),(980,132506923229358),(981,833229156942012438),(983,1376314),(984,12215189567),(985,12507189738243388162054),(986,16309387477),(987,1117025764334338265),(988,391847256132943886),(989,133606502310101),(990,116004383023174),(991,1089992070465749194),(992,15101198496),(993,1058469621786099919),(994,463901001544753174),(995,125356138160296),(996,66526292623385),(997,873795096478441611),(998,12214329398),(999,549501283456376894),(1000,136355549782145),(1001,972895730300797075),(1002,15772434637),(1003,14765604891),(1004,576527829693849647),(1005,85217990074400),(1006,72846340947976033335263408),(1007,132506990485703),(1008,132506990485680),(1009,132506722107537),(1010,1094504467595583690),(1011,1117015867252867161),(1012,132506923630768),(1013,1035929631335964806),(1014,132506923507913),(1015,614092012926716688527108096178),(1016,72846193360509895997669536),(1017,73148646176339139271180492),(1018,72846193360509896198996128),(1019,136901010202784),(1020,1117025764669923533),(1021,792729753027223687),(1022,73148646153821141134328012),(1023,13556752411),(1024,8486479672687237652682),(1025,129207180632271),(1026,9150639020530688024665),(1027,83571139043352),(1028,1053969318210298025),(1029,1040445877025063113),(1030,72846193360509896266252482),(1031,128655075270710),(1032,129206576603278),(1033,116004383023126),(1034,133051108515864),(1035,128653062004760),(1036,1053938529602715687),(1037,1080981022584717456),(1038,1089998111067529239),(1039,1085491219280551951),(1040,128104850071694),(1041,3800466176732373311510),(1042,279255614637711382),(1043,8855364996965891448886),(1044,72846193360509894789431449),(1045,68917073721255315042222240),(1046,11342651537),(1047,1053963273178300620),(1048,950307905725915206),(1049,914291202865094670),(1050,1269895),(1051,15101149331),(1052,8670996649171003588750),(1053,15906463915),(1054,128654673043622),(1056,1080992560945946667),(1058,16175112368),(1060,131951596797985),(1061,9150675058121249792105),(1063,136347697217651),(1065,8671005660219421343883),(1066,8671005660219488985288),(1068,1859752),(1069,123706870669465),(1070,4888645093211325895063875378823302),(1071,8117513208832459399182),(1072,126454038577239),(1073,132503500431505),(1075,8486430115490425069607),(1076,67074169061402),(1077,128658296397871),(1078,68917073689727917956006041),(1079,1876193),(1080,16307929111),(1081,113257952993358),(1082,113253590360079),(1083,36573806464468972835561497),(1084,13960339651),(1085,2287662007757119340563),(1086,1008919572671488015),(1087,463919145969901590),(1088,9150688561780017922200),(1089,1085492869354504368),(1090,15033565217),(1091,14362001435),(1092,126457662529594),(1093,129207381909651),(1094,129206576603271),(1095,132505043869835),(1096,1085496717913743495),(1097,10201341985),(1098,1085497267669303441),(1099,1121521663957401775),(1100,1013428677307007121),(1101,8597218666330316988586),(1102,96768767647783),(1103,68917073730263064254103705),(1104,132506923622569),(1105,1090003616747274414),(1106,67074169126954),(1107,1117025214511415507),(1108,279249017567887377),(1109,1089999768120082543),(1111,72846082662024456953004192),(1112,131949650665584),(1113,72846267097939996992471174),(1114,549502380417671210),(1115,941318849084194848),(1116,132506722099345),(1119,1058470171138965642),(1120,8929215034653381017714),(1122,8671005666816961405067),(1123,128658296496230),(1126,128658297176175),(1127,72846193301955953345216706),(1128,128658296397882),(1129,128658296397852),(1130,123151745032217),(1131,133605428486346),(1132,16241279009),(1133,8892357587952599728322),(1134,1080990369439408224),(1135,94016431939634),(1136,133057014095984),(1137,1089967877585576050),(1138,549505682576883774),(1139,43433863626774),(1140,1499264),(1141,8412728721890346549408),(1142,941312800562167822),(1143,279249017567920145),(1144,1026944423118971025),(1145,136905037275306),(1147,576527829693874223),(1148,132506722246801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209692,get4 s2209692 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209692 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68c42284030281 0x4bc102802a84ab 0x1a74474402b8202 0x4be177872e8203) (w 0x8161b687271019 0xb9c28a432985ce 0x1adc1c6434d8442 0xc261ca87c10612)) (q (w 0x14221b4c3b307d9 0x18e21c6c4fb0912 0x1dec00c43b388ca 0x102c34688d705c2) (w 0xe54191880f0c72 0xf8e1b6868b0d12 0x114c17483330fdd 0xf8c1b686890c72))) (q (q (w 0xf8e1b683950766 0x1a2c1f1829f0e65 0x18e41b683950d12 0xf8e22c8638853f) (w 0x15121f6c2e1105d 0x128607c85370912 0x12ee079829f03a6 0x12ec25087c103a5)) (q (w 0xdc432444a181e6 0x140e00787ca8977 0x1e7228ac1f90c8d 0x103c32c45f183ee) (w 0x191e255810c8c7f 0x10b21f7c22707dd 0x8a41a6442d8d6a 0x91e43c8246869b)))) (q (q (q (w 0x1bfa0bec1fd02f9 0x48c0f44659883a 0x87e113821e83d3 0x1bda0fec1fd1151) (w 0xd3c13a4125824a 0x9d60fd86d8844f 0x217a265c20d0995 0x11bc323468d8d22)) (q (w 0xfbe10e83ee8c8f 0x196231ec4a90c79 0x87410f41f983f2 0x7e007801e843f) (w 0xba10ec21d0579 0x66c025402f8676 0xaf623180188097 0x112232cc1e1000d))) (q (q (w 0x1e0235ac7ef042e 0xa7c3e046b78d82 0x6a435b838c853f 0xe3610385c5034e) (w 0x7840108877102d 0x1184463849f02a6 0x171431c84590e1a 0x11643868327071a)) (q (w 0x203c14f81d30c72 0x1c3214fc4a10766 0xdb40e983e30da2 0xe36250849306c6) (w 0x1284193877d0ef5 0xf8c38683b3101e 0x12843b045c5871a 0x204c1d9880f071a))))) (q (q (q (q (w 0x17140e98109100a 0xa7c40780c107c6 0x166214fc30f0766 0x5f21c6c5a30e72) (w 0xa7c15e44a180be 0xd7214fc6390766 0x14fc117836d0f7a 0xaf606b86cf110e)) (q (w 0xdb411783ed0621 0x16c42d785b70767 0xdb402843ed851a 0x37415e40518c06) (w 0x504357806d0df2 0xac33882010406 0xaf6345868908d2 0xbfc15e828b0bf9))) (q (q (w 0xa3441787fd05c2 0x43423484bb07da 0x18c0c042bd8056 0x1a4410187e08303) (w 0x123c2fd87690b8e 0x14408682bd06da 0xaf625d802b051a 0x17fc2f983b30c2d)) (q (w 0xa3425d8469057a 0x37437c42bd8056 0xcaa1f6c53d0767 0x11a415e87950516) (w 0x12ac028810905c2 0x11bc25d882f021a 0x1461b6802b051a 0x149215ec3ed0b5d)))) (q (q (q (w 0x11c415e85710f92 0x504357881f00a2 0xbfc1c982010406 0x1a2c234810d0fe6) (w 0x12ec1b6882f05c2 0x424015828d08de 0xca43f982ff0ce2 0xdb4344868b105e)) (q (w 0x11bc25d802b051a 0xa2c238831080a3 0x17ac2fe822f0bfe 0xb8423284ab0c06) (w 0x11a408688a70056 0xa3425d882f08d6 0x506232869d0056 0x115c36680870ef1))) (q (q (w 0x1c643d4809908ca 0x1da410183490282 0xac146869d0956 0x21c2a84141821a) (w 0x95411284a507ee 0x1b34313819f02e6 0xa340d185310f8e 0x5ce08687690056)) (q (w 0x16fc2a5806d0be1 0x4343b480f30056 0x40430a81730b1a 0x4342558348833f) (w 0x49c21c4225833e 0x10d412d80d502be 0x123c1b7869107be 0x1ea411281db0352)))))) (q (q (q (q (q (w 0x17ec2e381730042 0x40408684990956 0x406015819f0282 0x40205bc0b70bf1) (w 0xacc07d414186da 0x152c06e85be81f7 0x142a0afc7a50952 0x1d6c0b9c50f0952)) (q (w 0x43424c802b02be 0x57e080810b01e6 0x9442f780050095 0x100c3d488a70346) (w 0x11a40a0802b051a 0x20bc23286488097 0x143c19480b6833f 0x43402884bb0a5a))) (q (q (w 0x67c08486890d16 0x504085815f0096 0x1194015828d0202 0x1fc4165843a8097) (w 0x1463e086890d16 0x1e9c40d84650d1d 0x1f041ca874500a2 0x1a24086802b051a)) (q (w 0xae02581410202 0x12e2a584a90a8d 0x2de2dd84a90b7d 0x6aa015c45f0055) (w 0x235429041018216 0x12141a3410d9126 0x6640be414181e6 0x5f605a829482bf)))) (q (q (q (w 0x67e002800b00fd 0x72c0d5c1c10139 0x2d43b741db839a 0x95603685e4844b) (w 0xa2e1af864506c1 0xace1fb836907fd 0xcfc18a80b91029 0x78c2ec42bd8646)) (q (w 0x163c24385a48597 0x13d43ea82bc85c3 0x1334117821305c2 0x117400c863904da) (w 0xc4622d864f08be 0xaf2195c1230bb1 0xcac17087d50b56 0x64117863909ea))) (q (q (w 0x116c327845f08ba 0x121c2e982bc86d3 0x18ca15ec22f06d2 0xcd43df84870b56) (w 0x116c31c88031002 0xc46195831108ba 0x6418882bd0999 0x11743ea864f05c2)) (q (w 0x18e422d845f09ea 0xdc409042bd8656 0x121c2e941218c72 0x9b43eb43118b56) (w 0xb7440a84f70eae 0x964085810908ba 0xdb41ca839301e6 0x48415e8639093e))))) (q (q (q (q (w 0x231422888be86d3 0x10a16cc2d905be 0xc9413b820b0752 0x1ce4132862d0f26) (w 0xb4266822f055e 0x81c27b80f305b2 0x55c27a845d0c9e 0xb2c2ec845b02a2)) (q (w 0x126c115869105ea 0x484195863907ce 0xf5c1e788e10622 0xf842ec402d86d2) (w 0xaa413d402d805a 0x126c317829307ae 0x9b4266822f04c6 0xec05140438c72))) (q (q (w 0x122c02183f68077 0x10c3df40a38c72 0x115432784f70146 0x120c22d84f508ba) (w 0xaf4470802d0596 0xac00c402d8192 0x28e07984848087 0xdfa016c4590059)) (q (w 0x125c47540a38146 0x82e207860882af 0x19fa13bc0f70771 0x48c0f087650076) (w 0x16e201dc37506e6 0x151213dc5bb081a 0x11d2149c50901ee 0x6a428042bd8eda)))) (q (q (q (w 0x100c3dd81e88597 0x75c015853483d3 0x84c1ff42d98a22 0x2f443d42df842e) (w 0xdb43788392817b 0x5240a383ba85eb 0x8ac37d83da8293 0xcae25d8784864b)) (q (w 0x95e40182570455 0x10ca1b4c3a507fd 0x130c0b54235846a 0xdc619388b682d7) (w 0x1d221bac4eb089d 0x12ac328437f864e 0x28624b80a08753 0x9c0a786470285))) (q (q (w 0xe5c44f839487b7 0x7ce0b081f287bf 0xf863fa86991055 0x1fa42f780871041) (w 0x5bc0d187070132 0x1c3c1fb827304da 0x1c8c233845d0806 0x17ba1f6c639074a)) (q (w 0x5bc0d18207032e 0x100c38783f704e6 0xe94233845d0c72 0xaa4030868c82df) (w 0x81417a85e70442 0x1bc428682fd0652 0x1c8c0b783ed0216 0x126c2e98611074a))))))) (q (q (q (q (q (q (w 0x1ffc15c416f8c72 0x15942f3420581da 0x127c102826304da 0x1272102c8d90c72) (w 0x1bb4330852b105a 0x189418782050a1a 0xd2c15d42b982de 0xbf635f863885eb)) (q (w 0x1cca0fec0b503f9 0x197a194c3950eb2 0xd3c0aa43ed80be 0xd3c0aa849c886b) (w 0xcc446c87388873 0x23642f885488877 0x113e2c585bd00da 0x114610d867f1051))) (q (q (w 0x5341e686530115 0x81c23683e502b2 0x10b42ec83f1034e 0xb7439382ff06b6) (w 0x40c1ca87190922 0x48418487c10e8a 0xac31c802d06da 0x56600f88be829b)) (q (w 0x34c301836d0251 0x169413e85488613 0x21621f2c5bd0056 0x188222ac159105a) (w 0xc241a5858b11ee 0xf9429584550c72 0xc26308844f0bce 0x18840b4805f03f1)))) (q (q (q (w 0x184430d870102b2 0x16f401585a50b16 0xc24286844f0bce 0x17c3dc86e487cb) (w 0xac2d2858b0696 0xedc184850d11b2 0xc9c314430987ca 0x4ac33543e58dca)) (q (w 0x113e45783968257 0x1156359883306c1 0x18a217ac0d305e9 0x18a221dc02d0876) (w 0xf1c15244578ed6 0xcd41fa8728878f 0x2ac05285e704da 0x1844071875b014e))) (q (q (w 0x35c079834b0ba6 0x14aa19ac1050a1a 0x140c24e8335037e 0xac10182010b4a) (w 0xcd62a480d70612 0x180a1fac8830e31 0xc8403386f10572 0x8bc11885f7096a)) (q (w 0xe7c38284e10bce 0x15ac31f83bb045a 0xf9c2e986110ba2 0x29c055861b081e) (w 0x4d443484d3012e 0x18a44258161024e 0x80c19a818d031e 0x1c0c2de80d7093a))))) (q (q (q (q (w 0x25e31283090e02 0x25c41082030fd1 0x217204bc309093a 0x100c3878183106a) (w 0x1c0418480970e06 0x4d608483de812f 0x60e1a5805701d9 0x3aa118c7910731)) (q (w 0xc2215cc34b103a 0x54441e43358346 0x81c04b835c88bf 0x1fa424e819707b2) (w 0xc241fa83030d22 0x174c30884a50456 0x1c0441983f6812f 0xc2441083d900ae))) (q (q (w 0x179c24e86390936 0x1fa404c82a90582 0x18e420185d30c22 0xc2443481a30607) (w 0x11d603b858888e3 0xc24245c19b0939 0x1c5424788c08923 0x18e4138826d07ee)) (q (w 0xc24380849110d2 0x186c0168456892f 0x49c0ed44578b4a 0x15c020805b031e) (w 0xd2c18485d101de 0x76e02b83d280b7 0xf961db845b07c9 0xce0c780330549)))) (q (q (q (w 0xb0439d86ef0865 0x174c308816f0e2a 0x130e31c826d0612 0x34c1c188d901d1) (w 0x93c09740e9805a 0x1dd43b8852b09a6 0x3a423383a508ae 0x9b438a86110552)) (q (w 0x3a609083090c72 0x162428680570409 0x130c31280e908ea 0xbd2074c02b0612) (w 0x184102412f8606 0x14ac47181050a1a 0x179c09786250876 0xa9a074c2f501d2))) (q (q (w 0x4be136823f00f6 0x10ca074c49101d1 0x37423840338066 0x103431285490b7a) (w 0x8160b080e90c42 0x63402b83d30f2d 0x22ac18481890276 0x189209dc20501d2)) (q (w 0x179c0298411085e 0xf2c1e287050022 0x3bc02b818f031a 0xf9437285a50182) (w 0x2364184834b08d2 0xedc09d80e901a6 0x174c308883880a7 0x186c20d85e70276)))))) (q (q (q (q (q (w 0x1c040c280e900a6 0x103c312841b0bce 0x4ec07480530c36 0x58424b85bc80a7) (w 0x179c0c18309031a 0x35c46c861b0836 0x1692069c0e900a6 0x4ee46c84690572)) (q (w 0xcd4069805301ae 0x103c09d861a80a7 0x14e07480530c4a 0x14c2de80dd0a91) (w 0xc2409b849c80a7 0x34c0ed818e81a7 0x122c18487970056 0x37402d40d38612))) (q (q (w 0x2d446c834b01d6 0x42c2a4852b0a1a 0x124402986030212 0x18a431e862480b7) (w 0xd2c24e87f7032e 0xc2410380d30c36 0x3a6248863900b6 0x180a09dc10910d9)) (q (w 0x180c3a2805306da 0x2d4257418380a6 0x14ac2a4806101ba 0x14c30185bd0212) (w 0xb4c0c1850d0bce 0x60e0298603057e 0x180c0c1805b0f81 0xd2c31e405b80a6)))) (q (q (q (w 0x25a0c1c0d30c36 0x68c02986030ff2 0x3a40c186250612 0xb9c3e1409788de) (w 0x42c08187d505ba 0x1bc40b78393072a 0x19fc069870108da 0x14c30186110ba6)) (q (w 0x3a40e2846f012e 0x159c2a4405b80b6 0x180c21c852b0b7a 0x16c31486eb00a6) (w 0x14c01585a480a7 0x1c4418c870880a7 0x1474291851b0e4e 0x19fc11d88d680b7))) (q (q (w 0x147419c851b0a46 0x14b432a88e4812f 0x148c10e40d38676 0x3a4069852881d3) (w 0x149420a80970c72 0x1474393833b0672 0x19e429385230a36 0x146c28e86830e4e)) (q (w 0x1a0c02d83330a46 0xccc291851b0a3a 0x146c291810280b7 0xcec199833908c6) (w 0x105c15d8817012f 0x12a404b805b0a4e 0x16e19d852d0a52 0x16c0fd831d0a2d))))) (q (q (q (q (w 0xcec233808480b7 0x146c199805b0e7e 0x148c46d405b8a46 0x1a32042c05b0a36) (w 0x146c291806105ce 0x147420d82a90442 0xb5c27885250d7a 0x16c04283730726)) (q (w 0x1b0c029405b88ce 0x25e20681b4810b 0x103c231872500a5 0x12a428c84670a4a) (w 0x1174296805b0a52 0x34e231805280b7 0x100c3f6874706a9 0xd4c44e88a481d3))) (q (q (w 0x11840294103836e 0x60e22c805282df 0x12b429680c90a51 0x1842ca41858956) (w 0x12b42cc41b589f2 0x61429041c58b46 0x3bc06e8504830b 0x76e07783a301d6)) (q (w 0x32442084ad0af1 0x2b2102c6af08f6 0x2b61b6811b0152 0x3742a2423b853e) (w 0x177a169c0f10573 0xb1c0858359053a 0x1b402f85e30a12 0xea217ac60d0b9a)))) (q (q (q (w 0xdb40284303895a 0x1512028c29d0ce2 0xc2601585a104fa 0xc24293810908a1) (w 0x17fc30685cd0b72 0x17c2184c61f0606 0x16e4079854505ea 0xb4a18cc3030bfe)) (q (w 0x168424c82f5016a 0xc0c2ff85b90056 0xec0d742d38a4e 0x7941a788f1072a) (w 0x10842ef831905a6 0x183418185ff0612 0x8120d7c1770b9a 0x14405b420582ee))) (q (q (w 0x6bc0b485b50b56 0xa143a587be85a7 0x206c16e833b0816 0xdb41948745072a) (w 0x324142c34506b2 0x5a42d585b505a6 0x117400c42d3835e 0xb4e169820485eb)) (q (w 0xac2d184a90b4d 0x14641f684fa8613 0x7fc10281090216 0x6bc0b4802b0932) (w 0xed20d7c2d301e6 0x1612102c02b0192 0xc0c2ff42d3879e 0xc6605a805a8607)))))))) (q (q (q (q (q (q (q (w 0x6f2169c2d30d89 0x42c27941bd88b2 0xcce3e28860863b 0x16fa056c02b0159) (w 0x229219ac5b10956 0xcd424981b1035e 0x1a7219dc0ad0192 0x2b419d802b037a)) (q (w 0x6f645a8052815b 0x4aa19dc4931169 0x3dc2f8412b858a 0xb14151434580be) (w 0xa5e14b80188697 0x844109873d0b81 0x5f639a817c86a7 0xa7614e82030329))) (q (q (w 0x424085817d0a39 0xac2ca839701e6 0x4240fe851c82fb 0x144015859501e6) (w 0xb5c27f868b06a6 0xdb414e817d82fa 0x5f61b6817c83fb 0x1af434584670271)) (q (w 0x1c1e186a48273 0xbfc35a846d07b2 0x97409c83551102 0x19ec16281290d7a) (w 0xdb434581fd02fa 0x2b40bb802b06a6 0x32433640078192 0x1b120bec2cb0273)))) (q (q (q (w 0x12540be81fd8dfe 0x32434f81af0932 0x7f20bec0070056 0x1a7c0d78499092a) (w 0x324342805f0056 0x1e6433641fd800e 0xa643eb425d8192 0x49c0e883cd0df2)) (q (w 0xcd40db86e90c86 0x109c23380190182 0x14c1d3825d0856 0x5f40fe802b0d3e) (w 0x1344064868500be 0x5f60fe8461000e 0x2d414a8057008d 0x774103818501e6))) (q (q (w 0xb24336815b02ba 0x5f40d688b90266 0x134401580c90d3e 0x12542c14047800e) (w 0x171c25585d68267 0x576003813882b7 0x1bec18583010741 0x118c230848f0862)) (q (w 0x48c064815b0056 0x1e64169417d8352 0x324015869f0ebe 0x5f40298303091e) (w 0x1c268804702ba 0x6043424007815a 0x56c24c849501aa 0x11e015869f025a))))) (q (q (q (q (w 0x32401582350d3d 0x1814418415b8352 0x1de4229882d0892 0x64117815b008e) (w 0x2b40d7802b08c6 0x48c003828d0192 0x1b12023c3b709de 0x11e064804708c2)) (q (w 0x1a7c24988b50669 0x11c029802b0192 0x1e32023c139035e 0x6bc1dc87af0926) (w 0x4e61b68046815b 0x1264112805b0579 0x424085806d040a 0x4e4344805101e6))) (q (q (w 0x2b40918047000e 0x11e1b68688800f 0x13e2056c34502e5 0xac24a85a302be) (w 0x16c209cc007035e 0x14fa0adc5bb095a 0xd220aec547095a 0x1ae20afc51f095a)) (q (w 0x2b20bec6b10332 0x2b6003869d0216 0x35c1b680470ccd 0x2b443481818d3a) (w 0x66645a815a815b 0x6a62fe84ad0c31 0x42c1ac81ed0651 0xac3a8813883bb)))) (q (q (q (w 0x164c0e281dd02ee 0x4e6003802b0b3a 0x14c09c81af0675 0x160425041ed88b2) (w 0x1c0d7849509f6 0x11640de41ed83da 0x1c0d7849302b6 0x109409941bd8272)) (q (w 0x172c099c12d0a2a 0x1c0d785cf0b9a 0x183c099860883fb 0x6bc0fe81dd0c1a) (w 0x6f40f68139000e 0x1d4a099c18308b6 0x124c05641398246 0x12c05b8139035e))) (q (q (w 0x15ea003c0070266 0x3c10b800702ee 0x21bc14240ad8426 0x2b606480ad0267) (w 0xac24a85810b0d 0x11fc1998018835f 0x14c0db802b08ba 0x32422d81af08b2)) (q (w 0x163a0d7c0ad0216 0x6bc29a87510be2 0x42c07981770056 0x12a429440ad815a) (w 0x12a417985ce835f 0x22520dec3e70bae 0xb5c22741dd835a 0x2b43a941ed835a)))))) (q (q (q (q (q (w 0x5dc42c83e883fb 0x14b20fec1fd000e 0x159c02541af835e 0x2dc01584670032) (w 0x1c0fe88a1035e 0x1eac1034235815a 0x1740bf425d8612 0x64c0d3811302e6)) (q (w 0x75c10385d50c26 0x126424a81cb03a2 0x59c184812d028a 0x124c0fa886902c6) (w 0xc2411a86a3025a 0x7f409180b70302 0x2b418480b5015a 0x42c1f6817280bb))) (q (q (w 0x1264184805d01e6 0x7a4451405d815a 0x1740d7417f843e 0x6f40fe823502fe) (w 0x1760038177015a 0xec1ca833d052d 0x5cc03181090056 0x23c433d859701f6)) (q (w 0x1c0de805d0272 0x18e3a986a30706 0x89c20584070fc9 0x1d141ca881b0456) (w 0x18c3a9803b072e 0x42409c88f10cf6 0xee00381bd00ba 0x19fc33887470fe1)))) (q (q (q (w 0x5dc201821b0846 0xec0de805d0212 0x1a84067403b800e 0x96c01e8005004a) (w 0xe541cc86ad0112 0xd3c084878702aa 0x1602e803b03ca 0x6dc00c84990c95)) (q (w 0x11740ad845900a6 0xac00280c9038a 0xee3c78184804b 0x7140d4812d0049) (w 0x116c01580050192 0x1c450866c804b 0xf600280250d3a 0x1a74003817707d1))) (q (q (w 0x152a02ec005004a 0x1d7a031c53f0956 0x100c24a88590a9a 0x1b14096869d000e) (w 0xac00280250d3e 0x1601e805d0736 0x1f42003c31903bd 0x6640e240259106)) (q (w 0x32422c836d00a6 0xf60b0802b0926 0xdb401281230cd9 0x1a7441087e8804b) (w 0x126400280210cda 0x190401e802480bb 0x13d4012403d891e 0xf4247864107f2))))) (q (q (q (q (w 0xf62208052804b 0xb6c2a8864d0975 0x1c640de868b0582 0x81c043869d0806) (w 0x1a7404c8197094a 0x9434587c700ba 0x17624c80050042 0x110c410819f04a1)) (q (w 0x100c3f4872b03ba 0x9434587c70e32 0x1264002802100ba 0xac13e83b4810f) (w 0x21c0d780b70096 0x1a2c3e3805d10b6 0x12640028021004a 0x124c46f818880bb))) (q (q (w 0x6dc24c80050042 0x21e02e845900a6 0x120c399833f0075 0x1c4c1ff848d0426) (w 0x49c0c3815111e6 0x225c3e381b7010e 0x1401080250d16 0x117400c84f50932)) (q (w 0x17422c80530056 0x56c21a87668077 0x1fdc07980c90076 0x1174012868b0f8e) (w 0x14010805d00ae 0xecc2c7403b8932 0x1a2c44b802b0076 0x12640028021004a)))) (q (q (q (w 0x3ba01dc05700ba 0xec0ae843508fe 0x1f1c3fb80f30192 0x1401080250d16) (w 0x174015845d0932 0x9f40c2403b80ae 0x4140e2815b02ba 0x14010802b0c6a)) (q (w 0x30400c40878932 0x16b2044c02b08ba 0x3ac3b180d71072 0xcec27d80f30b56) (w 0xec0c681610112 0x225c22c8053010e 0x9434587c70fee 0x32424c80050042))) (q (q (w 0x12cc28b403b80ba 0xec0e2858f086a 0x324015845d0032 0x94345805d0f8e) (w 0x9624c80050042 0xa1c3a9813302bd 0x940d1819b0406 0x9624c80050042)) (q (w 0x112c3e0836d0f05 0x116c274839d087a 0x9427682030926 0x57c3a9845900a6) (w 0x1401081a30336 0x116402981b70932 0x840d1819b0ea6 0x7d201dc499000a))))))) (q (q (q (q (q (q (w 0x14010883d024e 0x6dc01d80250932 0x17622c808900a6 0x21e0b982cf0b2d) (w 0x6240dc83dd022d 0x1264002802102e2 0xe3c0dd4089804a 0x21c22f84330fba)) (q (w 0x9401580190112 0x18d410a846100ba 0x14010820701e6 0xbc4091803b0932) (w 0x32c3a9408788c6 0x22624c80050042 0x2240128153010d 0x14010803b00ba))) (q (q (w 0x54c01040878932 0x2b60128499000a 0x12e02580071049 0x216c056820701e6) (w 0xec24c805d0112 0x49c0d881f4815b 0x11fc246883d0892 0x2b422f8463085e)) (q (w 0xac23084ef010e 0x174044885b004a 0xec24c80050042 0x11b40598320810f) (w 0xf7409b81f5048a 0xb441c8883d024e 0xac22f81950866 0x9424c80050042)))) (q (q (q (w 0x6dc01d805d0112 0x3cc025808700a6 0x126402e808910b6 0x1c12e40ad8076) (w 0x216c0568207032e 0x14010805d0112 0x21c029803b0932 0x65c0c086da815b)) (q (w 0x126400280210402 0xec02e80890246 0x12a065c08700a6 0xb9c236404b8932) (w 0x117c3ee883d026e 0x32c10380f30096 0x216c04380ad042a 0xac02e80890246))) (q (q (w 0x9424c80050042 0x12e41ba404b8076 0xbec1d684730386 0x10fc21e811102ca) (w 0x40c1ce8493114a 0x5141818493036e 0x9441e81370d8a 0x126400280210076)) (q (w 0x18a02ec04b0cda 0x642ab804b01ba 0x3cc02e805308c6 0x1a743368197040e) (w 0x126400280210056 0x14a01dc04b0076 0x37401d84590db6 0x12c01d80c902ba))))) (q (q (q (q (w 0x1a7c06481c48077 0x1c74184404b8056 0x145a02ec03b040a 0x12c42d805d0ace) (w 0xec09f85350336 0x126400280210056 0x66c01288088077 0x14010803b0f5e)) (q (w 0x5c401f404b8932 0x1d8c04185ad00ae 0x3cc0258025061e 0x424003810b09f6) (w 0x14010819b0fee 0x3240ad87af0932 0xbd4015803b0b1e 0x1c077403f8056))) (q (q (w 0x65407985ad00c2 0x216c22f820709f6 0x2dc19a81970202 0x163c3d7819b007e) (w 0x8401580250076 0xaec002c499000a 0xee0d0850e804b 0x1c9201fc0050779)) (q (w 0x1314392404b800a 0x1194029405d800a 0x21e224805280c7 0x14a044c44700a5) (w 0x141c540ad888a 0x32e0028386816f 0x14a07dc00508f9 0xbc4029410185d2)))) (q (q (q (w 0x44600283888207 0x1c0208bc43708d9 0x1eec0294133886e 0x4e621b867c826f) (w 0x1eda0a8c7b500a5 0x15840294155886e 0x576002873082b7 0xf5a029c87100a5)) (q (w 0x14008415f886e 0x58621b82408023 0xa2a0b2c0050da1 0x10dc0904173886e) (w 0x5de21b817a8243 0x1f620bdc43705c1 0x10dc188417f800a 0x61600283428303))) (q (q (w 0xbf20c4c00511ed 0x10dc0a64197886e 0x66621b832a829b 0x8aa002c005012d) (w 0xacc134827f0416 0x9204bc2890c62 0x1954012419f8c62 0x128c20c8020834f)) (q (w 0x168420685a28353 0x6e60848006835f 0x15120ddc0570dc5 0x12c2c741bd81f2) (w 0x1340bd80248387 0x3e42cc41c58f9a 0x166408384f883bb 0x3d407c80f70a2e)))))) (q (q (q (q (q (w 0x41e29a85930b3a 0x2820eec1dd0a69 0x3cc2c9859d0c66 0x3d428b80f709f2) (w 0x13e42ce810702ae 0x14d407a851701ee 0x28607981dd0b26 0x11fa083c4d50b3d)) (q (w 0xf3c07d415788ce 0x33c373830683bb 0x3e42a040cf861a 0xe404a41df8bf6) (w 0x2560d680d50456 0x2c009805506de 0x1024141843083d3 0x7a408641f5835a))) (q (q (w 0x7a644281f503be 0x3610381e10019 0x7f633980f909bd 0x25418380290115) (w 0x1540fe8009006a 0x6b40fa810d001a 0x7a4079888503be 0xa60fd8024801b)) (q (w 0x432045c413007d 0x12141a4409586da 0x7a4045857e83d3 0x3e4300815f0b62) (w 0x121c04541e981e6 0x1abc24283b883eb 0x7a429b854703ea 0x2541b6800d01e6)))) (q (q (q (w 0x2563798534801b 0x164c05088f10801 0x26a0f4c1f70b3a 0xab4155869709b2) (w 0x166c2d3869306fe 0x34c00c80a10b22 0xbe42b8409b8706 0x169c349809b02ca)) (q (w 0xe0c06980190142 0x26e0b7859f0306 0x163c04d81e90b31 0x41a04dc0d308fe) (w 0x34c00c809b045e 0x41e12b80da8137 0x16ea0f4c8210249 0xe342ca41f58822))) (q (q (w 0x77a0fbc6930142 0x10743cf41df90de 0x8a411183af012e 0x25e09184c90b92) (w 0x60c06987e70195 0x7f643785fb0246 0x119c30a81650abd 0x7f4025809708b6)) (q (w 0x21bc2fd812303be 0x25e2da868b06c6 0x25c091802b0f61 0x48e07e8518812f) (w 0x1a0a0c4c1890a11 0x42409a83990602 0x19ba09ac097042a 0x25c11541df83c2))))) (q (q (q (q (w 0x80604b867683fb 0x18ea101c0970cfd 0x25c3484205812e 0x85604b87368417) (w 0x1c9a10dc0970d05 0x25c36f421f812e 0x89e04b873e8447 0x1e82114c0970ec9)) (q (w 0x25c319422b812e 0x90604b8574846b 0x1ca20adc09702b5 0x25c1664251812e) (w 0x9a604b880c84bb 0x1bea13ec0970ce9 0x25c3e3427f812e 0xa1604b88ce8507))) (q (q (w 0x35210ec0970439 0x25c09240d5812e 0xa1e04b868c824b 0xb02145c09711e1) (w 0x25c00f428d812e 0xa5604b8658803f 0xc920bbc09702ed 0x25c41c4297812e)) (q (w 0x8c604b82308533 0x114214ec09707bd 0x25c0ac42ab812e 0xab604b83f482b3) (w 0x95a0a6c0970299 0x25c0cc4257812e 0xace04b83e08333 0x4ea028c09700a1)))) (q (q (q (w 0x25c083413b812e 0x25e04b81e8820f 0x16620f4c0d30031 0x92014c02b0052) (w 0x10342cc81fb03a6 0x7ee01585ff0c02 0x68c10381530691 0x1b6c0f441fb83f6)) (q (w 0x16c429f80dd0aae 0x7ec079802b0b32 0x27c3d982e483d3 0x8bc43f831705ee) (w 0x3bc075804100d6 0x170c0608208813f 0x83c243872083f7 0x34c0fd4209841a))) (q (q (w 0x9a20fdc5a90412 0x826110836d0fda 0x7ee0fd802b0b21 0x32a06ac0d50861) (w 0x20842f7420d81fa 0x18427d81a50fd2 0xe94334826d10e6 0x15c243840308ce)) (q (w 0xc82107c0db005a 0x4e40aa8221048a 0x8d412783208273 0xbbc04781390416) (w 0x1fec0c78555029e 0x6040168487033a 0x9b4090805508ce 0x4e606d83a507ee))))))))) (q (q (q (q (q (q (q (q (w 0x53e006826502bd 0x18427d81390249 0x15c1fb826d10e6 0x49624380db074a) (w 0x97409cc363029d 0x21cc1a6835f011e 0x50c3708835004e 0x6040c6818f1076)) (q (w 0xc7c10a40278342 0x4e2047c26d054e 0x155441d8429106e 0x9c0ce87fb031a) (w 0x23c439806109f6 0x119c0908055024a 0x22c406d805708d6 0x38a013c487041e))) (q (q (w 0x4ca047c35f0852 0x21d413681590dfa 0x121c06d849f0042 0x9e013802180ae) (w 0x4960fe82e704a1 0x832046c25f0119 0xd8c0af81398662 0x30c1ae84bd100e)) (q (w 0x213c2aa82ef014e 0x9c053c487005a 0x36c20383fc8187 0x55612e8392829f) (w 0x3660fd80d9037d 0x4e60fd84770271 0x16c41b6802f02a9 0x13ec12480d90272)))) (q (q (q (w 0xd343a7806103fa 0x5ec40388730a6e 0x213c2a985b3106a 0xc40628705005a) (w 0x30c0048017018e 0x15c24380db004e 0x840b68368802f 0x5e06d801704e6)) (q (w 0x6aa010c26d0109 0x20c0e6870b0082 0x62013c1fb0aae 0xbe116823d0ada) (w 0x3aa018c759043d 0xa2c28540c38f4a 0x212407c80f70c02 0x155c2fa40c58a8e))) (q (q (w 0x31406cc467018f 0x3de2d1801301ae 0x9209cc41d034d 0xffa012c6551162) (w 0x18c4136815583e6 0x6dc45880d70512 0x4cc01585a30b76 0x6762dd88b1007e)) (q (w 0x168c06b80d3018d 0x4c062819d0056 0x31c23480f6818f 0x30432a80c2818f) (w 0x3142d180d30bea 0xd8c0b240f78026 0x18c07b419d86ba 0x6ae233863081ef))))) (q (q (q (q (w 0x5720dfc4c5034d 0xa24025415d8caa 0x16ec07b80c70d7e 0x31404141f388d2) (w 0x83600982ef0bea 0x1d72107c3570481 0xa940e68259024e 0xd7c13381fd0472)) (q (w 0x15c14c8289041e 0x3041758013041a 0x195417785f5018e 0x16ec45881b7034e) (w 0x83601585a301ee 0xfa107c289034d 0x1afc0cb80d90512 0x4c06287a50b76))) (q (q (w 0x31e07b80c7041a 0x31c2d1820d03e5 0x16ec318804a818f 0x9407b40d988d2) (w 0x31c06c80f6804b 0x3de32a819e81b3 0x168c06080c50185 0x19542fa801301b2)) (q (w 0x2dc14783148187 0x6ac01240d98182 0x12ba012c0c70186 0x195407540c384aa) (w 0x3be32a80ee81d7 0x3c2076c65501d9 0x19540e540f18caa 0x67e32a81cc832f)))) (q (q (q (w 0xdea0d5c6550ad1 0x19543e741cb8caa 0x7ce0fd84b4839b 0x133a106c1fb096d) (w 0x7ec000421583f6 0x87e32a875a8003 0x1b520a5c1fb0295 0x7ec08f42218caa)) (q (w 0x44e0fd8112823f 0x272116c1fb08ed 0x19543b1409d83f6 0x8d632a863c845f) (w 0x23ba11cc6550d35 0x19542b9423d8caa 0x2f632a80bc848b 0x11520c2c6550309))) (q (q (w 0x19540ed42498caa 0x93e32a86ba83b7 0x27a0c4c6550311 0x9a04fc1fb0caa) (w 0x35c07540278caa 0x9563b786ae83f7 0x72212cc02509b9 0x1e426e425d8362)) (q (w 0x146023805084bf 0x822132c415034d 0xac1224209808e 0x11e0238176848b) (w 0x5ca0bbc3dd1079 0x9bc005830f039e 0x11ac021426780c6 0x902133c46904ce)))))) (q (q (q (q (q (w 0x8e2139c00f04de 0xfea11cc05700e2 0x9bc37e8003009e 0x3c120826700f2) (w 0x902147c07904de 0xd4400783cb0586 0xc03c828f0962 0x10342a2407984de)) (q (w 0xa3e06d81a68483 0x22400f42bb8da6 0x7c435828e8113 0x21403c86af0266) (w 0x8e215ec46704de 0x1c6435807102fa 0x1c413f88b30509 0x3c001837d0326))) (q (q (w 0x9cc02b80790d5e 0xd7c1808267057a 0x5cc0b7826f06c2 0x22413782bd0016) (w 0xaf4005817306c2 0xda4429400b84de 0x2c024804f04de 0x14240ae850680e3)) (q (w 0x221425880d3047a 0x9bc001888f0696 0x1c4005804901ae 0x622001c0790d5e) (w 0x22635780db047a 0x16842d180050b1d 0x34c00c80eb0182 0x2c038800301ae)))) (q (q (q (w 0x5742db400584ce 0x16e20aec0db02fe 0x1406d815d007e 0x1c403c86af10d6) (w 0x2c06981ce800b 0x22c0ae85b882e7 0x14062817301b6 0x1abc00780710006)) (q (w 0xb1c2d8400380f2 0x17c29b84fb01f2 0x2212002c4af007e 0x124137888f0696) (w 0x8042d840718016 0x53c29b825701f2 0x35c002848701b6 0x104c07982a3009e))) (q (q (w 0x1abc0078071018a 0x6405080c100f2 0x12413780030dfa 0xa002c2670016) (w 0x16002804f82de 0x155c0ff88690b1d 0x1406b80790d5e 0x9bc00186fd0032)) (q (w 0x13c06d82670092 0xf2400f40058016 0x12400182a7000a 0xad2001c26f0016) (w 0xc08e80031116 0xb40d340058852 0x3bc14883148017 0x92c13c84ca8033))))) (q (q (q (q (w 0x12606b81ca803f 0x3b2027c533048d 0x106c3cd407180ae 0x9b400240798d9e) (w 0x104426e408b911a 0x78400a414f8ab6 0x49c060819e802b 0x84c334415d836e)) (q (w 0x5f6233804282e7 0x63a0c9c2af0491 0xac0d086350fd6 0x46634381188397) (w 0x14820e7c1b70e59 0x59c089405b80b6 0x44e0f7886902c6 0x80a0b1c681033d))) (q (q (w 0x16c08680f50a72 0xce41d841679126 0x59c018839483ff 0x7fc07980f50a72) (w 0x1db4449805b021a 0xcf41b683948063 0xc202dc0f30062 0xd22018c0f3080a)) (q (w 0x16c01883b901f2 0x53a018c05b110a 0x86202dc411004a 0x123c13f8305015e) (w 0x1d7c21980b301a2 0x50c13084a703c2 0x20f40bb80dd07b6 0x188c0de85cd0b72)))) (q (q (q (w 0x1abc2a281a308ba 0x119c14488cd10d6 0x13b2057c02b051e 0xac4284810503be) (w 0x59e0de85e3016e 0xa3a0bbc1390d5d 0x59a0efc6170d96 0xd0423381df043a)) (q (w 0x17340578323040a 0x155a057c0d308ba 0x168405785f3037a 0x2be2dc82b90056) (w 0xfaa00dc01b033d 0xcc4311838308ba 0x67a0b3c0af0a4e 0x77e07780571032))) (q (q (w 0x14220ffc25d053d 0x68c0d0861f0d82 0x3241444219837a 0x8760c1845b051e) (w 0x8d430f88b70865 0x87431182190c2e 0x75c0ee81bd02ce 0x168405785270c46)) (q (w 0x119c0b3821d0056 0x8d60b8889a83bb 0x86441e81270441 0x188c0b381dd0be6) (w 0x16840578527043a 0x2e40e441678056 0x2bc29381d70be6 0xa7c0d8802b0b42))))))) (q (q (q (q (q (q (w 0x36c10e862301a6 0x116c43540b982ce 0x2e435783e3034e 0xac05a85a082cf) (w 0x7fa0d8c0af0a4e 0xf540d341c983ae 0x2da0eec21509ca 0x51407d81dd049a)) (q (w 0x75c05c86af09da 0x188c0d881c90662 0x1684057852702ce 0xd9430581bd0056) (w 0xcc4065854506ce 0x2bc29381670c46 0x75c32140af837a 0x3ee0bd80b98502))) (q (q (w 0x3ba00cc019016d 0x2284289414580ae 0x7a0b3c7390a52 0x32c05b85dd0ab2) (w 0x3bc020801d0032 0x176c18a831301d6 0x642fe401d90fe 0x130200cc01d0bc2)) (q (w 0x12ba00ec13103e6 0x12fc000806701c2 0x1c7c0cf81d50262 0x12040d34001836e) (w 0x19e117850e803f 0x32e2d1840f0b3d 0x352098c2410a8d 0x19c2f4417b834a)))) (q (q (q (w 0x26c2ca4067864e 0x19c00c409b8182 0x187404f85e880cf 0x6600c83270ade) (w 0x138a0d2c22f09f1 0x3c20d8c39f041a 0x119c23c41c980ae 0x5fe0bf86ae83ab)) (q (w 0x8b20ebc07b04bd 0x82c04541dd865e 0xdb404741ff851a 0x202a10ac00304da) (w 0x1bd210cc20304fa 0x10a09ec07b027a 0x79c0cf421d81a6 0x8b646881a683cf))) (q (q (w 0x152a092c71b0249 0x12c2d8423981ba 0x9062ab8042847b 0x10a123c33d0085) (w 0xdb429f42498106 0x1d3c252815a8497 0x1c6405683e882b7 0x1e6c0488546849b)) (q (w 0x976060821c8123 0xd6a12fc82706fd 0x82c1138551049a 0x544252809901aa) (w 0xa3440840d58806 0x1a1c06980430136 0x9060698240844f 0xdfc1b182a90115))))) (q (q (q (q (w 0x4dc134416582ca 0xa343ef804e826f 0x9b4069840303fe 0x40c03d84e6809f) (w 0xc2eb86bf0532 0x35c02b829880f7 0x27c031809a83ff 0xfbc05687d480c7)) (q (w 0x12c2d640ad8e12 0x100c3ea8706849b 0x51c087801c84c3 0x51e00b80ee803b) (w 0x69c02380b90a31 0x119c021804b0b7e 0xe541d882028173 0x17c412281b504cf))) (q (q (w 0x164c2ca858f0a6a 0x2e601580b9038a 0x5ba0e2c10b04cd 0xa0a05cc45b0172) (w 0x99e08284850342 0x5f211ec0b90479 0x401d417d8182 0x67c093810f031e)) (q (w 0x18403580df0d5e 0x3bc075876f00ae 0xcb2000c3b7036e 0x8bc07d816704ce) (w 0xac233804308f2 0x69c12a80db0b7e 0x2e411e817d0002 0x74a000c16f049a)))) (q (q (q (w 0x2c000403b815e 0x37c00e819e8003 0x70a00ec1b70e3e 0x60b7802b0002) (w 0x1ae07781bb016d 0x42414e827d0461 0x49c2df82210a32 0x7a40ef86f5036e)) (q (w 0x15c06b865b0532 0x2e600180ef01d6 0x3ee0af821501b5 0x1aa05cc0b90085) (w 0x6dc0ea806b805e 0x35c32d829903be 0xc07780eb00ae 0x401580b90706))) (q (q (w 0x1d3205cc17d08ce 0xc8c0e282010212 0xbc32b8188821f 0x196c14c8029021e) (w 0x3ac02b805f01ae 0x119c000802b01de 0x3ec05c86af02fa 0x6dc36440298002)) (q (w 0x2bc035838308f2 0x15c06b865b0532 0x401580ef01d6 0x2e4357817d08ce) (w 0x802000c00b0052 0xac0e140298212 0x14d2000c16f0002 0xca017c02b0be2)))))) (q (q (q (q (q (w 0x6bc0d481a306e2 0x942035c02b0b42 0xa6413580e30156 0xbc02b806b04da) (w 0x401585930b4e 0x924035c0430006 0x2e60ae86f48157 0x400180af0352)) (q (w 0x3ec024829881f7 0x30405580570cb6 0x252024c04300d6 0x164c2cc802902ae) (w 0x20c014c02b009a 0x1ae00080490086 0x1bcc05c81a90a89 0x401480c10006))) (q (q (w 0x1ac024804300ae 0x196c3ed829880d7 0xa4035808300ae 0x5bc02180010092) (w 0x1bd445b83c68053 0xc193808300ae 0x9ec0d1802b0b1e 0x12600085b90352)) (q (w 0x42409382210a31 0x1242d8812b107a 0x16e413d81a90346 0xac2c785ab0002) (w 0x16c410c808e8093 0xc024826d02ca 0xa42df80430b56 0x5e40cf402988ce)))) (q (q (q (w 0x165406081b70106 0x6aa024c02b083e 0x218c29a84f901ba 0x4fa035c02b09ae) (w 0x71c039824307e6 0x68c035847f034a 0xe0c015859503ee 0x76070801c80d7)) (q (w 0xedc041801b0aae 0xa402480c1036e 0x124357806b0002 0x12602180290002) (w 0x16b42c7847901b1 0x401583830092 0xaaa024c0430052 0x6d4017406b8212))) (q (q (w 0x1342c98599038a 0x73c28e402f8056 0x17042f485db00d6 0x1802026c41f098a) (w 0x72055c5db0822 0x155c06081b70036 0x10c017804d0106 0x13ec1e288f88037)) (q (w 0x20c02b8061031e 0x107c2dd86af0346 0x16b42c785b10822 0xedc01580490036) (w 0x602180290002 0x200dc1f50b59 0x622d816f08ce 0x80200ec57d0b61))))) (q (q (q (q (w 0xc407985ed04ae 0xbe025801c8053 0x137438b807502c1 0xbc20980c70c02) (w 0xc0ac82170052 0x12615d86af0002 0x81c0cd81a10701 0xbc000404d81e6)) (q (w 0x196c0638576805f 0x1c5c0de8077081a 0x2e600181e9027a 0x9b41c2800d0009) (w 0x124000802f0172 0x16ac014828e800b 0x3600080050096 0xa4c07a828b0a4d))) (q (q (w 0x96420685cd0262 0x140018049027a 0xa2006c00d0002 0x4002800d0d0e) (w 0x4a41638230800b 0x1402e400d80ee 0xbe000801d0053 0x3fc091826709f5)) (q (w 0x126000804b0b62 0x53c01284110a75 0x3e40d0807300de 0x12405582ed0e2e) (w 0xbc35780050002 0x12600281be805f 0x14dc02380f5100d 0xbc0008049008f)))) (q (q (q (w 0x14262800b0052 0x1bc02d86a88017 0xbb40d0828b00e6 0xe5c3a282dc8053) (w 0x17b4343802906da 0x12c176803101e6 0x4017800b0d5e 0x5340d3400b800a)) (q (w 0x2c00d85ab01e6 0x160008005005e 0x2e0d481bd0dad 0xb2445c83c10e75) (w 0x12c0058159110a 0x14ea005c0050002 0x107c00585db01f2 0x2e000804b0d5e))) (q (q (w 0x30400587ab0099 0xc40f8802b0142 0x2e000801d0002 0x1400080f300a1) (w 0x122401d40018016 0x6000816e800b 0x17fa005c23b034d 0x9942cf401b815e)) (q (w 0xa2400281a6803b 0xbec17140298002 0x144a017c43f087a 0xee02681e503c6) (w 0xa62024c0010d9d 0x18c4355802503ae 0x35c02481a7081e 0x552012c0290002)))))))) (q (q (q (q (q (q (w 0x1261368133036e 0xadc06981650085 0x32c31880490306 0x9446e802b0002) (w 0x9600081a70052 0xb42a581650121 0x121c01480d30086 0x37429f80dd004a)) (q (w 0x10c0b2825e8093 0x9042cc80d30b4e 0x94243802d0092 0x67a012c0290056) (w 0x940c2404990ce 0x4540d8405b8002 0x1be31b804a80bb 0x214077806d0cc9))) (q (q (w 0x1b4024407387ce 0x59411c40498106 0xb403980430092 0x9740f580dd01ae) (w 0x1f142fe4049890e 0x121c0f5825d0092 0x16c243825c8093 0xa4015804901d6)) (q (w 0x16c00080250d5e 0x165404d876e8093 0x169c069804302ca 0x121c01680490b32) (w 0xac01286af00b6 0x1c5425840258052 0x18c40d0807704da 0xc401f80498e2e)))) (q (q (q (w 0x7342f0405b80de 0x20d4258406f8c32 0x1ce136865b0532 0xa40008049034d) (w 0x7e2024c0250062 0x1ba042c12d03ce 0x40c08e406f8002 0xc14c86bf00ea)) (q (w 0x214283806f02b2 0x30406b80e50c56 0x16c07f80a103e2 0xc402486af0052) (w 0x1be000802b004a 0xeec0a483d103b1 0x6cc08f805d098e 0x219c0cf8197017a))) (q (q (w 0xac06185e10ab2 0x12bc032806911ce 0x12bc02b80730182 0x124357863700de) (w 0xa41f380fd00b6 0xc40f880c10002 0x12601580250142 0x7c406080e50109)) (q (w 0x23740d3405b8062 0x432024c0010092 0x684026828303c2 0x1d6012806f910a) (w 0x1abc042c7c50d9d 0x7c4060800100ea 0x9401580a10062 0x150a024c04903d6))))) (q (q (q (q (w 0x1cc29d40758002 0x3e4078805700da 0xc40f880c10002 0x1abc024802b0142) (w 0x246014802500de 0x3c402b807310f9 0x12403786af0122 0xc40f880a10182)) (q (w 0x40158029004a 0xbc1ce86ce804b 0x2fc297814b09b6 0x3740db80010182) (w 0x1e8c0cf402981be 0x6dc0d1802903be 0xbe012801b0053 0x234c05b81dd0221))) (q (q (w 0x1174154820d0c3a 0x158c283803300b2 0xfc20a88cd0c0e 0x2fc02180ed00ae) (w 0xbc25380c10176 0xac01281a30036 0x4015801d0002 0x974117402f8036)) (q (w 0x19a024c5070bc2 0x97406980430306 0x5c202cc001005e 0x3bc02b818d01a6) (w 0x97400081a300b2 0x14d202cc025005e 0xdfa033c02b01ba 0x60c2d382350efe)))) (q (q (q (w 0xac0d180d30086 0x19c10f85950002 0xac017805909f2 0xb24019402f804a) (w 0x3b402b803f119a 0x401581a30052 0x76000802b003a 0x218c16c80c90a95)) (q (w 0x62c093819703a2 0xca014c0ef00ae 0xa201fc2c900ee 0xa612080dd04ba) (w 0x34c23f882d027d 0xa403380eb0056 0x6c012802f003a 0x1e200ec01b02fe))) (q (q (w 0x9b409240298002 0xa5a017c7230c56 0x1afc08b835f0602 0x18ac014802f04da) (w 0x940d1802b0e46 0x74000813301ae 0x59403d4059834e 0x60c06980430052)) (q (w 0x7406b81a700b2 0xac06481168053 0x1fa4038809680b3 0x9400e80290346) (w 0x9409983e88053 0x19e000801d0052 0x414c81830031 0x35c07780570086)))))) (q (q (q (q (q (w 0x19c12e855d01a6 0x974075801d0052 0x4e42cf401980ce 0x401480190d5e) (w 0x37429f40198056 0x7bc014c019003b 0x640158599036e 0xac120859880cf)) (q (w 0x6603380290032 0x68c02681530505 0x64012801b02fe 0x181443f851c8053) (w 0x50405181e1007e 0x68c026803b0506 0x28401881f10182 0x94c42a403b8056))) (q (q (w 0xefc16488b90e76 0x1abc01881a70e2e 0x6407e80290076 0x44a014c001004a) (w 0x2f40cb805d0292 0xac2f085dd10ce 0x94c01a86a6807f 0xb2445c82a50126)) (q (w 0x3cc1a38507035a 0xeac08940358062 0x65c02e81490776 0xfc01a812d017a) (w 0x15c036806900ca 0xc40f880c1095e 0x21a201ac02b0142 0x7a4357816900b6)))) (q (q (q (w 0x17f401580a10036 0x76014801c8037 0xd201fc8d50075 0x58c25781b700be) (w 0x7401f86af083a 0xa42fe801b07ce 0xc40f880a10182 0x94000802b0032)) (q (w 0x14315815a8033 0x6424380d70346 0x59404d401b804a 0xb401580c10b4e) (w 0x1fa00ec0d30086 0x25c0bd815b106a 0x1fa40a886870cba 0x3aa014c1a30806))) (q (q (w 0x14243801b003a 0x26c021401b8032 0xb543cd403581a6 0xfa41cd86cf0a6a) (w 0x401580d30086 0x406e804f0d5e 0x7201fc55d090e 0x6c01f80eb090e)) (q (w 0x6e0128019000a 0x5ec156803d04c1 0x7620181510346 0x6b40788081044d) (w 0x7435780d510fa 0x171c027853f01ba 0x1424380010056 0x6a00ec0250032))))) (q (q (q (q (w 0x1d201ec01d00de 0x3e400c81eb0f8a 0x28401881f10182 0x1abc015801d0036) (w 0x6b4442403f807a 0x7400d848701aa 0x64002803d0aba 0x7240394025804a)) (q (w 0x284060803f004a 0x7400d803103e2 0x40158019000a 0x14000822c800b) (w 0x65c0e0809c8033 0x1040968069033e 0x14000801e8037 0x7e0028052803b))) (q (q (w 0x11e401382330ad9 0x63c06981270086 0x6c35781a30306 0x16dc07580ef00ae) (w 0xac002858f0002 0x5da012c01f003a 0x9407e801d0076 0x142d880010b6e)) (q (w 0x5d40f9816a804b 0x39c0fc844d008a 0xba013c0bb017e 0x93a01dc0ed01ae) (w 0xea013c6af004e 0x222400c80250266 0xac2c780c10086 0x1400081a7003a)))) (q (q (w 0x50c0f080d08077 0xbc09780e3014a 0x16fc1ed80010056 0x9fc0b6833708ba) (w 0x15c019818d031e 0x2d402185190076 0x163c2d580b30182 0x6401281330b62)) (w 0x107435788890346 0x7400085b7034e 0xec0050056 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(1,1695883),(2,1835067),(3,123705259122711),(5,128657961435246),(6,1013423727357198481),(8,909811793634459680),(10,101715094405136),(11,118205755318287),(12,15705309306),(13,282281460936991815748397744143),(14,123153489854487),(15,15033319447),(16,1058464123824849010),(17,70427603630808318149271692),(19,3529401745456473856264464935157783),(20,1085496716638412914),(21,183),(22,2039931),(24,1761313),(25,72845455409661261185933454),(26,113261912408087),(27,65289410679054060817121415),(33,1753174),(35,9150598438103779065889),(36,69520835334980571230560288),(37,7718420539),(40,16175079584),(41,7650885655),(44,132506587938931),(49,62263886031720803951984672),(53,132506252230809),(65,47832447057934),(66,8485749999376844152854),(67,1099002567986659442),(68,8633859932003787603994),(69,129207381917903),(70,537328848719651893592565334154),(71,14765605002),(74,819687571398590486),(76,132506923434160),(79,34458186280152716219252758),(80,12214255649),(83,7932780071114136051827),(86,129207717437554),(98,131954415370273),(102,65289816399337291370348680),(103,4482947376886669760739649415938182),(105,1761394),(109,15704481907),(116,9150670557277314531480),(117,2147696662),(119,2147663886),(120,1745010702),(123,131956832059514),(128,14295916658),(129,14161174642),(131,8006819285276017254515),(139,1117019165787865203),(140,94018043199622),(141,12215279762),(144,13758324851),(148,123709823770769),(151,1058464123825021063),(153,15436898419),(154,1013428677575827609),(155,72846488508415075618930802),(157,1013424279059447961),(162,9596829718),(163,968341547567546390),(166,8301962681355902869619),(172,129207784562862),(178,8670902026293318705184),(184,1053968771004883115),(185,132506923581635),(192,13087236211),(201,63472774989377980657303566),(202,1085495068646301872),(204,9150670557277314367603),(206,7748326131827590488096),(207,30239925518358),(211,999534),(220,123705863102487),(229,8486515680039551484038),(237,79167991578646),(246,1085491218274844817),(248,14362001441),(253,10402136086),(254,116561924391106),(255,1058459724904882191),(256,1013428677307285664),(257,123709890822338),(258,977399330331181209),(260,132506923573449),(261,14832697538),(263,131957100691578),(266,15772426447),(269,1013426478418354370),(270,933974),(273,968389932053258440),(274,355814610286411801),(276,1013429226861772953),(277,1099008066551611586),(279,43432856961041),(285,128657961435259),(290,1013398432146481206),(291,123709622001750),(293,14831845404),(299,1058465223336886466),(302,7650861079),(304,72846451619432726179217552),(312,1058470171138973835),(314,355814610286411798),(315,11274559505),(318,1013431426220679362),(321,11812593832),(323,63475985101156321711480846),(325,123708078497937),(330,12416393351),(335,15704932475),(345,8892344071655354024096),(367,15772180650),(398,123705862881296),(443,4464575989931483717654),(444,1035951623716331725),(472,123709555286161),(500,132506923581614),(534,120960373588107),(572,1117015867252219962),(575,117659959230487),(578,96218610139289),(599,30238314774542),(682,80273610948666),(683,47832447057946),(702,6510034977),(704,1080943079298834479),(759,9150670557827942449320),(760,32437740740622),(792,131956832059503),(813,13893132430),(817,508933149326360590),(820,132506923581642),(835,195),(842,1013430875457847450),(854,8154433759264942268552),(855,1425454),(878,118761685803158),(913,132506923581645),(922,113259361722383),(925,129206576603334),(928,123709555318944),(929,9150598488137598763160),(930,123709823721632),(936,819750799357165583),(938,12013756554),(949,4464621029226963197977),(950,10201727009),(951,43433863675926),(953,129207784562893),(954,129207784300683),(955,1035945572240769056),(964,69520835334980020468138031),(965,113252852039702),(973,13825064987),(983,1376314),(1001,972895730300797075),(1002,15772434637),(1009,132506722107537),(1021,792729753027223687),(1032,129206576603278),(1041,3800466176732373311510),(1046,11342651537),(1054,128654673043622),(1081,113257952993358),(1088,9150688561780017922200),(1092,126457662529594),(1096,1085496717913743495),(1100,1013428677307007121),(1101,8597218666330316988586),(1126,128658297176175),(1135,94016431939634),(1139,43433863626774),(1142,941312800562167822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209692 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x9607581ff01dd 0x16ac0d38889003a 0x15f400c80050002 0x1f4a00cc0050b62) (w 0x82c2aa8107046e 0x9b4047812f0ee6 0x762d5813304e2 0x2cc060804301a6)) (q (w 0x14015858f0002 0x4bc053402f8032 0x9c40b28043003a 0x7601685bf0266) (w 0x59402181fb0041 0x16fc2d8802f003a 0x40028019005a 0xa540588036803b))) (q (q (w 0xbbc17381fd0aaa 0x1dd40c987d50636 0x126c2d58133002e 0x742d6876b0a32) (w 0x6401685bf0b76 0x2cc2d880010b6e 0x142c780c10086 0x30402180d30056)) (q (w 0x86002802b0b1e 0x40158147022d 0x208a017c019005a 0xbc069804308f2) (w 0x16c400e85ad0042 0x6401680010b6e 0x2a40ce4021800a 0x34c08d80430206)))) (q (q (q (w 0xac01080db053e 0x6401685bf0b62 0xe40664021800a 0xb9c2c081fd020a) (w 0x64c331820505de 0x5c0ac85ad0242 0x126c2d885ab0266 0x1abc09680190b76)) (q (w 0x2cc00085b70042 0x2d428c80c10086 0x14c002802b0b1e 0x4cc0ac402f800a) (w 0x3ac00d80ee806f 0x16dc35780370037 0xe43b785ac8073 0x163c01086af005e))) (q (q (w 0xbe00080050056 0x34c02180c10035 0x84357802f01b6 0x142c780010b6e) (w 0x16b2010c0190056 0x15f4010402f86ee 0x7a010c0050b62 0xe4000801d006e)) (q (w 0xac2c78001003a 0x20b42f7401d800a 0x100c1f481a304c2 0x1464029802d0266) (w 0xac2c78001016a 0x1400e80210032 0x98c4768098803f 0x16433481a3002e))))) (q (q (q (q (w 0x16b424d813307d2 0x64010801d0052 0x1aba014c001000a 0x16b400f802904ea) (w 0x14015858f003a 0x7600285b10afa 0x10cc054829b0021 0x68c44d818d0236)) (q (w 0x6c35740118056 0x16c42db81710022 0xb423c8021053e 0x36c06980430182) (w 0x163c000801d0032 0x16dc017802b000a 0x30401685bf0b62 0x6406d80d30086))) (q (q (w 0x142c78001003a 0x142d8857d0056 0x4611f80ce800b 0x6e4021833d0401) (w 0x6600280c1000e 0x6e015858f0b56 0x1eba00ec5ab004a 0x163c00381b9090a)) (q (w 0xf9c01380050056 0x163c00085b70aa6 0x1fec141401f8056 0x1abc27d81cb0342) (w 0x3bc3b7822f00ae 0x1400e85ad003e 0x854002401d8002 0x86c0088320803f)))) (q (q (q (w 0xe5409a86dd057e 0x10c006833d0732 0x1406080070372 0x9f409d400d8166) (w 0x34c047837908fe 0x1a1c00180010056 0x12c00e4011800a 0xd4000801f0c62)) (q (w 0x642010c01f0056 0x6dc0cf812711be 0x37429a80ef00ae 0xac3c580eb0d5e) (w 0x14ec297809e804b 0x141458049004f 0x9c3bb40298002 0x37406980430052))) (q (q (w 0x94343800101d6 0x34c0318042804f 0x9c2cf854f0b2a 0x96000802b004a) (w 0x8600e801f0042 0xac01a826d0021 0x7424380d28023 0x18418e40278042)) (q (w 0x1e6c12580830d2a 0x1a1c1c180d701ba 0xfc40434029800a 0x404216835b0eaa) (w 0x1d1444083550456 0xdb43a18695072a 0x10c01480ea805f 0x742438011004e)))))) (q (q (q (q (q (w 0xac04a801f0042 0x8400e84870022 0x1f40d18194803b 0x80c12b83b104a6) (w 0x204439d808b06d6 0x7e16280031122 0xb5c08580230fc5 0x68c3ba84fb00aa)) (q (w 0x89407786af00c2 0x163c28c85ad000e 0x14343801f00d6 0x409987230056) (w 0x9142ca4021803a 0xac23f80070566 0x1c8c010802500d6 0x1a1c00f80010266))) (q (q (w 0x872010c005003a 0x154c2db85ad013e 0x74343801f0002 0x940108011000a) (w 0x1a1c00f80210022 0xa1a008c01d000a 0x88c1548873002e 0x19a41c9821500b2)) (q (w 0x4840c082090332 0x14000813306da 0x44016849b003a 0x100c0748136802f) (w 0x1403580d306da 0x5c008802d003a 0x4410b81728023 0xde412b4011803a)))) (q (q (q (w 0x1400080178402 0x76008803101e6 0x5200fc00101ed 0x1db4356848504ee) (w 0xe543a082dd04b6 0x7a00ac0f30732 0x7b43b6401d803a 0x3cc002801d00d6)) (q (w 0x46416f401d8022 0x74004800f0026 0xb4145802e803b 0x3cc0188017029a) (w 0x7400080050022 0x1db40568228803f 0x740a6801f002a 0x440798031002e))) (q (q (w 0x11a00ac001000a 0xb40088005090e 0xbc002401f803a 0xb4008803101e6) (w 0x21200fc01f003a 0x3143c480f103d6 0x1abc00f828b0e6a 0x3cc0028017002a)) (q (w 0xc40f880c10002 0x7401580110142 0x3cc0288004802b 0x4634380150022) (w 0x4a41b5808d0405 0x15c08582c71132 0xc00280ef03b6 0x1411d820e8007))))) (q (q (q (q (w 0x56000802b0022 0x65401981871135 0x401581a3107a 0x5e00282c50022) (w 0x6429a87510be1 0x14408580030036 0xac00a80170d5e 0x144085876d000a)) (q (w 0xe002801500d6 0x2334002802b0015 0x600080110006 0xe00380c1048d) (w 0x3ac12e800d0111 0xc0a240078022 0x2e16388990542 0x1a006c0dd0a71))) (q (q (w 0x164c10982110016 0x42d5800d0056 0x15c32d4007800a 0xc40f880c1095e) (w 0x340158593000e 0x10a003c0010b56 0x155c05980030dba 0xe2d5800d01d6)) (q (w 0x1abc27e81a10319 0x4c08c88e700c2 0x2602b800f0012 0x2407980070b81) (w 0xc40f880c1095e 0x16ac2c9800d0006 0x1580050002 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h79 h94 h95 h96 h109 h111 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2209692 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 (R u94 Z1644 94) 96),Z2753,Z4137⟩,⟨(R Z350 u79 79),(R u98 Z1937 98),Z3117,(R Z350 u79 79)⟩,⟨Z788,(R u98 Z2148 98),Z3907,Z788⟩,⟨(R Z1155 u151 151),(R u63 (R u15 Z2402 15) 63),Z4026,(R Z1155 u151 151)⟩⟩,⟨⟨(R u1 Z104 1),(R u98 Z1736 98),Z2859,Z4159⟩,⟨(R u1 Z426 1),(R Z2006 u111 111),(R u63 Z3244 63),(R u1 Z426 1)⟩,⟨(R u82 Z901 82),(R Z2218 u111 111),Z3931,(R u82 Z901 82)⟩,⟨(R u96 Z1216 96),Z2525,Z4045,(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z205 1),Z1791,(R u123 Z2940 123),(R u1 Z205 1)⟩,⟨(R u15 Z531 15),Z2043,Z3505,(R u15 Z531 15)⟩,⟨Z966,Z2258,(R Z3954 u78 78),Z966⟩,⟨(R u18 Z1290 18),Z2623,Z4080,(R u18 Z1290 18)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1841 98),(R u127 (R u123 Z3055 123) 127),(R u15 Z309 15)⟩,⟨(R u15 Z632 15),Z2064,Z3773,(R u15 Z632 15)⟩,⟨Z1023,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4000,Z1023⟩,⟨(R u96 Z1437 96),Z2693,Z4108,(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u34 (R u1 Z1663 1) 34),(R u126 Z2793 126),Z4142⟩,⟨Z398,(R u98 Z1948 98),(R u63 Z3139 63),Z398⟩,⟨(R u96 Z822 96),(R u98 Z2157 98),Z3913,(R u96 Z822 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2459 u176 176),Z4030,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z125 65),(R u98 Z1742 98),Z2898,Z4165⟩,⟨(R u65 Z449 65),Z2011,(R u63 Z3269 63),(R u65 Z449 65)⟩,⟨Z922,Z2230,Z3936,Z922⟩,⟨(R u96 Z1226 96),(R u34 (R u18 Z2551 18) 34),(R Z4051 u93 93),(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1799,(R Z2963 u125 125),(R u65 Z231 65)⟩,⟨(R Z564 u79 79),Z2047,Z3613,(R Z564 u79 79)⟩,⟨(R u18 Z985 18),Z2265,(R Z3958 u78 78),(R u18 Z985 18)⟩,⟨(R (R Z1364 u59 59) u155 155),(R u123 Z2634 123),Z4090,(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z317 15),Z1881,(R u127 (R u123 Z3062 123) 127),(R u15 Z317 15)⟩,⟨(R (R u15 Z745 15) u143 143),(R u109 Z2096 109),Z3847,(R (R u15 Z745 15) u143 143)⟩,⟨Z1038,(R u109 Z2356 109),Z4010,Z1038⟩,⟨Z1465,(R Z2721 u181 181),Z4112,Z1465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 (R u65 Z1689 65) 98),(R u63 Z2814 63),Z4148⟩,⟨Z403,Z1965,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z403⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2191 u59 59) u171 171),(R Z3918 u78 78),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2479,Z4036,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),Z1765,(R (R Z2909 u119 119) u128 128),(R u65 Z129 65)⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),Z2020,Z3318,(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨Z940,Z2242,(R Z3942 u78 78),Z940⟩,⟨Z1235,(R u98 (R u82 Z2583 82) 98),(R Z4056 u93 93),Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1827 98),(R u126 Z2992 126),(R u65 Z238 65)⟩,⟨Z615,Z2054,Z3641,Z615⟩,⟨(R u82 Z1000 82),Z2269,Z3984,(R u82 Z1000 82)⟩,⟨Z1394,Z2652,Z4097,Z1394⟩⟩,⟨⟨Z330,Z1894,Z3083,Z330⟩,⟨(R (R u15 Z750 15) u143 143),(R u109 Z2109 109),Z3895,(R (R u15 Z750 15) u143 143)⟩,⟨(R (R Z1071 u86 86) u93 93),(R u126 (R u109 Z2363 109) 126),Z4014,(R (R Z1071 u86 86) u93 93)⟩,⟨(R (R Z1471 u30 30) u157 157),Z2732,Z4118,(R (R Z1471 u30 30) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 (R Z1729 u2 2) 34),(R u63 Z2821 63),Z4154⟩,⟨(R u1 Z417 1),Z1985,(R u63 Z3236 63),(R u1 Z417 1)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2198,(R Z3924 u93 93),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1192,(R (R Z2486 u111 111) u128 128),Z4041,Z1192⟩⟩,⟨⟨Z185,Z1778,Z2919,Z185⟩,⟨Z522,Z2031,Z3328,Z522⟩,⟨Z960,Z2254,(R Z3948 u78 78),Z960⟩,⟨Z1260,(R (R Z2615 u59 59) u179 179),(R Z4060 u93 93),Z1260⟩⟩,⟨⟨(R u15 Z302 15),(R u98 Z1837 98),(R u127 (R u123 Z3045 123) 127),(R u15 Z302 15)⟩,⟨(R u15 Z619 15),Z2058,Z3697,(R u15 Z619 15)⟩,⟨(R u82 Z1010 82),(R u109 Z2320 109),Z3993,(R u82 Z1010 82)⟩,⟨(R Z1420 u32 32),Z2680,Z4103,(R Z1420 u32 32)⟩⟩,⟨⟨Z342,(R u34 Z1916 34),(R (R Z3093 u59 59) u188 188),Z342⟩,⟨(R u15 Z781 15),(R u34 Z2122 34),Z3901,(R u15 Z781 15)⟩,⟨Z1148,(R u63 Z2390 63),Z4021,Z1148⟩,⟨(R u63 Z1571 63),(R (R Z2748 u119 119) u125 125),Z4122,(R u63 Z1571 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 (R u94 Z1646 94) 96),(R u126 Z2781 126),Z4138⟩,⟨(R Z351 u79 79),(R u98 Z1942 98),(R Z3123 u128 128),(R Z351 u79 79)⟩,⟨Z792,(R u98 Z2151 98),Z3909,Z792⟩,⟨Z1158,Z2435,Z4027,Z1158⟩⟩,⟨⟨(R u65 Z115 65),(R u98 Z1737 98),Z2871,Z4160⟩,⟨(R u65 Z434 65),(R (R Z2008 u111 111) u119 119),(R u63 Z3245 63),(R u65 Z434 65)⟩,⟨(R u82 Z909 82),Z2223,Z3933,(R u82 Z909 82)⟩,⟨(R u96 Z1217 96),Z2537,Z4046,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1794,(R u123 Z2941 123),(R u1 Z207 1)⟩,⟨Z542,Z2044,Z3524,Z542⟩,⟨Z967,Z2259,(R Z3955 u78 78),Z967⟩,⟨(R u18 Z1303 18),(R u123 Z2628 123),Z4081,(R u18 Z1303 18)⟩⟩,⟨⟨Z310,Z1852,(R u127 (R u123 Z3056 123) 127),Z310⟩,⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R Z2086 u45 45),Z3774,(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨Z1025,Z2329,Z4005,Z1025⟩,⟨(R u96 Z1438 96),Z2697,Z4109,(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1666 1) 34),(R Z2802 u86 86),Z4143⟩,⟨Z400,(R u98 Z1950 98),(R u126 Z3220 126),Z400⟩,⟨(R u96 Z823 96),(R u98 Z2160 98),Z3914,(R u96 Z823 96)⟩,⟨(R Z1178 u119 119),(R Z2460 u176 176),Z4031,(R Z1178 u119 119)⟩⟩,⟨⟨(R u65 Z126 65),(R u98 (R Z1745 u66 66) 98),Z2901,(R u65 Z126 65)⟩,⟨(R u65 Z450 65),Z2013,(R u63 Z3270 63),(R u65 Z450 65)⟩,⟨Z926,Z2233,Z3937,Z926⟩,⟨Z1227,(R u34 (R u18 Z2557 18) 34),(R Z4052 u93 93),Z1227⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1800 34),Z2965,(R u65 Z232 65)⟩,⟨Z612,Z2051,Z3632,Z612⟩,⟨(R u82 Z997 82),Z2266,(R Z3959 u78 78),(R u82 Z997 82)⟩,⟨(R (R Z1366 u59 59) u155 155),(R u123 Z2640 123),Z4092,(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z318 15),(R u109 Z1886 109),(R u127 (R u123 Z3063 123) 127),(R u15 Z318 15)⟩,⟨(R (R u15 Z747 15) u143 143),(R u109 Z2097 109),Z3849,(R (R u15 Z747 15) u143 143)⟩,⟨Z1048,(R u109 Z2357 109),Z4011,Z1048⟩,⟨Z1466,(R Z2722 u181 181),Z4115,Z1466⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 (R u65 Z1692 65) 98),(R u63 Z2815 63),Z4149⟩,⟨Z404,(R Z1979 u167 167),(R u63 Z3232 63),Z404⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2193 u59 59) u171 171),Z3921,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1182,(R (R Z2482 u111 111) u128 128),Z4037,Z1182⟩⟩,⟨⟨(R u65 Z130 65),Z1766,(R (R Z2910 u119 119) u128 128),(R u65 Z130 65)⟩,⟨Z512,Z2021,Z3319,Z512⟩,⟨Z948,Z2250,(R Z3943 u78 78),Z948⟩,⟨Z1236,(R u98 (R u82 Z2586 82) 98),(R Z4057 u93 93),Z1236⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1828 98),(R u126 Z2997 126),(R u65 Z239 65)⟩,⟨Z616,Z2055,Z3642,Z616⟩,⟨(R u82 Z1007 82),Z2271,(R Z3985 u93 93),(R u82 Z1007 82)⟩,⟨Z1398,Z2656,Z4098,Z1398⟩⟩,⟨⟨Z332,(R u109 Z1898 109),Z3084,Z332⟩,⟨Z777,Z2114,(R Z3896 u78 78),Z777⟩,⟨(R (R Z1074 u86 86) u93 93),(R u126 Z2367 126),Z4017,(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z1473 u157 157),Z2733,Z4119,(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1730 98),(R u63 Z2823 63),Z4155⟩,⟨(R u1 Z421 1),Z1988,(R u63 Z3238 63),(R u1 Z421 1)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u123 Z2199 123),Z3927,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1213 96),Z2488,Z4042,(R u96 Z1213 96)⟩⟩,⟨⟨Z187,Z1779,(R (R Z2933 u59 59) u185 185),Z187⟩,⟨(R u15 Z524 15),Z2039,Z3488,(R u15 Z524 15)⟩,⟨Z961,Z2255,(R Z3949 u78 78),Z961⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z2616 u59 59) u179 179),(R Z4061 u93 93),(R (R Z1282 u90 90) u93 93)⟩⟩,⟨⟨(R u15 Z305 15),(R u98 Z1838 98),(R u127 (R u123 Z3049 123) 127),(R u15 Z305 15)⟩,⟨(R u15 Z620 15),Z2059,Z3706,(R u15 Z620 15)⟩,⟨(R u82 Z1011 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3994,(R u82 Z1011 82)⟩,⟨(R u96 Z1425 96),Z2690,Z4105,(R u96 Z1425 96)⟩⟩,⟨⟨Z345,(R u34 Z1922 34),(R (R Z3094 u59 59) u188 188),Z345⟩,⟨(R u15 Z782 15),(R u34 Z2125 34),(R Z3902 u93 93),(R u15 Z782 15)⟩,⟨(R Z1151 u151 151),(R u63 (R u15 Z2392 15) 63),Z4022,(R Z1151 u151 151)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z2749 u119 119),Z4134,(R u63 (R u15 Z1572 15) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1649 96),Z2782,Z4139⟩,⟨Z387,(R u98 Z1943 98),(R u63 Z3135 63),Z387⟩,⟨(R u96 Z820 96),(R u98 Z2152 98),Z3911,(R u96 Z820 96)⟩,⟨Z1161,(R Z2456 u176 176),Z4028,Z1161⟩⟩,⟨⟨(R u65 Z116 65),(R u98 Z1739 98),Z2877,Z4162⟩,⟨(R u65 Z437 65),(R (R Z2009 u111 111) u119 119),(R u63 Z3246 63),(R u65 Z437 65)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),Z2228,Z3934,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩,⟨Z1218,Z2538,Z4047,Z1218⟩⟩,⟨⟨(R u1 Z211 1),Z1795,Z2946,(R u1 Z211 1)⟩,⟨Z547,Z2045,Z3560,Z547⟩,⟨Z970,Z2261,(R Z3956 u78 78),Z970⟩,⟨Z1341,(R u123 Z2629 123),Z4082,Z1341⟩⟩,⟨⟨(R u15 Z314 15),(R Z1877 u45 45),(R u127 (R u123 Z3057 123) 127),(R u15 Z314 15)⟩,⟨(R u15 Z726 15),(R Z2089 u45 45),Z3799,(R u15 Z726 15)⟩,⟨Z1032,Z2342,Z4006,Z1032⟩,⟨(R u96 Z1439 96),Z2699,Z4110,(R u96 Z1439 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1668 1) 34),(R u63 Z2808 63),Z4144⟩,⟨Z401,Z1958,(R u126 (R u94 Z3221 94) 126),Z401⟩,⟨(R (R Z825 u78 78) u79 79),(R u98 Z2161 98),Z3915,(R (R Z825 u78 78) u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2472,Z4032,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z127 65),Z1746,(R (R Z2906 u119 119) u128 128),(R u65 Z127 65)⟩,⟨(R u65 Z452 65),Z2016,(R u63 Z3272 63),(R u65 Z452 65)⟩,⟨Z935,Z2235,Z3938,Z935⟩,⟨(R u96 Z1228 96),(R u34 (R u18 Z2561 18) 34),(R Z4053 u93 93),(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1811 34),(R Z2990 u62 62),(R u65 Z233 65)⟩,⟨Z613,Z2052,Z3633,Z613⟩,⟨(R u82 Z998 82),Z2267,Z3982,(R u82 Z998 82)⟩,⟨(R (R Z1367 u59 59) u155 155),(R Z2643 u119 119),Z4094,(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z320 15),(R u109 Z1892 109),(R u123 Z3068 123),(R u15 Z320 15)⟩,⟨(R (R u15 Z748 15) u143 143),(R u109 Z2102 109),Z3866,(R (R u15 Z748 15) u143 143)⟩,⟨Z1065,(R u126 (R u109 Z2358 109) 126),Z4012,Z1065⟩,⟨(R (R Z1469 u30 30) u157 157),(R Z2724 u181 181),Z4116,(R (R Z1469 u30 30) u157 157)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 (R u65 Z1694 65) 98),(R u63 Z2817 63),Z4150⟩,⟨Z405,(R Z1982 u167 167),(R u63 Z3234 63),Z405⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2195 u59 59) u171 171),Z3922,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1185,(R (R Z2484 u111 111) u128 128),Z4038,Z1185⟩⟩,⟨⟨Z172,Z1768,(R Z2911 u128 128),Z172⟩,⟨(R u15 Z518 15),Z2025,Z3325,(R u15 Z518 15)⟩,⟨Z949,Z2252,(R Z3944 u78 78),Z949⟩,⟨Z1247,(R u98 (R u82 Z2587 82) 98),(R Z4058 u93 93),Z1247⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),(R u98 Z1829 98),(R u126 Z3003 126),(R (R (R Z298 u66 66) u78 78) u86 86)⟩,⟨Z617,Z2056,Z3644,Z617⟩,⟨(R u82 Z1008 82),Z2273,(R Z3986 u93 93),(R u82 Z1008 82)⟩,⟨Z1403,Z2670,Z4099,Z1403⟩⟩,⟨⟨Z333,Z1901,Z3085,Z333⟩,⟨(R u15 Z778 15),Z2117,Z3899,(R u15 Z778 15)⟩,⟨(R u18 Z1077 18),(R u126 Z2369 126),(R Z4018 u93 93),(R u18 Z1077 18)⟩,⟨(R u63 Z1566 63),Z2736,Z4120,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1731 98),(R u63 Z2824 63),Z4156⟩,⟨(R u1 Z423 1),Z1997,(R u63 Z3239 63),(R u1 Z423 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u123 Z2204 123),Z3928,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1214,Z2499,Z4043,Z1214⟩⟩,⟨⟨(R Z190 u66 66),Z1789,(R (R Z2934 u59 59) u185 185),(R Z190 u66 66)⟩,⟨Z528,Z2040,Z3496,Z528⟩,⟨Z962,Z2256,(R Z3950 u78 78),Z962⟩,⟨(R (R Z1283 u90 90) u93 93),(R (R Z2619 u59 59) u179 179),(R Z4062 u93 93),(R (R Z1283 u90 90) u93 93)⟩⟩,⟨⟨Z306,(R u98 Z1839 98),(R u127 (R u123 Z3050 123) 127),Z306⟩,⟨(R u15 Z621 15),Z2060,Z3756,(R u15 Z621 15)⟩,⟨(R u82 Z1012 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3995,(R u82 Z1012 82)⟩,⟨(R u96 Z1426 96),Z2691,Z4106,(R u96 Z1426 96)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1932 98),(R (R Z3096 u59 59) u188 188),(R Z347 u79 79)⟩,⟨(R u15 Z784 15),(R u34 Z2128 34),Z3905,(R u15 Z784 15)⟩,⟨(R Z1153 u151 151),(R u63 Z2399 63),Z4023,(R Z1153 u151 151)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z2750 u119 119) u125 125),Z4135,(R u63 (R u15 Z1573 15) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u126 Z2787 126),Z4141⟩,⟨Z388,(R u98 Z1944 98),(R u63 Z3137 63),Z388⟩,⟨Z821,(R u98 Z2154 98),Z3912,Z821⟩,⟨Z1167,(R Z2458 u176 176),Z4029,Z1167⟩⟩,⟨⟨(R u65 Z117 65),(R u98 Z1740 98),Z2897,Z4163⟩,⟨(R u65 Z443 65),(R (R Z2010 u111 111) u119 119),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u65 Z443 65)⟩,⟨Z917,Z2229,Z3935,Z917⟩,⟨(R u96 Z1225 96),Z2539,Z4048,(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z227 65),Z1796,(R u123 Z2952 123),(R u65 Z227 65)⟩,⟨Z558,Z2046,Z3586,Z558⟩,⟨(R u18 Z972 18),Z2262,(R Z3957 u78 78),(R u18 Z972 18)⟩,⟨(R (R Z1363 u59 59) u155 155),Z2630,Z4086,(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z315 15),(R u109 Z1880 109),(R u127 (R u123 Z3061 123) 127),(R u15 Z315 15)⟩,⟨(R u15 Z735 15),(R u109 Z2091 109),Z3823,(R u15 Z735 15)⟩,⟨Z1037,Z2344,Z4008,Z1037⟩,⟨Z1464,Z2700,Z4111,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u34 (R u1 Z1669 1) 34),(R u63 Z2811 63),Z4146⟩,⟨Z402,Z1964,(R u126 (R u94 Z3223 94) 126),Z402⟩,⟨(R u18 (R u1 Z833 1) 18),Z2170,Z3916,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2476,(R Z4034 u93 93),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z128 65),Z1763,(R (R Z2907 u119 119) u128 128),(R u65 Z128 65)⟩,⟨Z489,Z2019,Z3317,Z489⟩,⟨Z936,Z2240,(R Z3941 u78 78),Z936⟩,⟨(R Z1231 u86 86),(R u98 (R u82 Z2577 82) 98),(R Z4054 u93 93),(R Z1231 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1826 98),(R Z2991 u62 62),(R u65 Z237 65)⟩,⟨Z614,Z2053,Z3639,Z614⟩,⟨(R u82 Z999 82),Z2268,Z3983,(R u82 Z999 82)⟩,⟨(R Z1388 u95 95),Z2647,Z4096,(R Z1388 u95 95)⟩⟩,⟨⟨Z329,(R u109 Z1893 109),Z3071,Z329⟩,⟨(R (R u15 Z749 15) u143 143),(R u109 Z2103 109),Z3868,(R (R u15 Z749 15) u143 143)⟩,⟨(R (R Z1070 u86 86) u93 93),(R u126 (R u109 Z2361 109) 126),Z4013,(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R Z1470 u30 30) u157 157),(R Z2726 u181 181),Z4117,(R (R Z1470 u30 30) u157 157)⟩⟩⟩,⟨⟨⟨Z88,(R u98 (R u65 Z1695 65) 98),(R u63 Z2820 63),Z4153⟩,⟨Z406,(R Z1983 u167 167),(R u63 Z3235 63),Z406⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2196 u59 59) u171 171),Z3923,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1186,(R (R Z2485 u111 111) u128 128),Z4039,Z1186⟩⟩,⟨⟨Z176,Z1777,Z2912,Z176⟩,⟨(R u15 Z519 15),Z2028,Z3327,(R u15 Z519 15)⟩,⟨Z950,Z2253,(R (R Z3945 u78 78) u93 93),Z950⟩,⟨Z1248,Z2594,(R Z4059 u93 93),Z1248⟩⟩,⟨⟨Z300,(R u98 Z1836 98),(R Z3015 u90 90),Z300⟩,⟨Z618,Z2057,Z3661,Z618⟩,⟨(R u82 Z1009 82),(R u109 Z2307 109),Z3992,(R u82 Z1009 82)⟩,⟨Z1404,Z2679,Z4100,Z1404⟩⟩,⟨⟨Z336,(R u34 Z1910 34),(R (R Z3092 u59 59) u188 188),Z336⟩,⟨(R u15 Z779 15),(R u34 Z2119 34),Z3900,(R u15 Z779 15)⟩,⟨Z1129,(R u63 Z2388 63),Z4020,Z1129⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z2747 u119 119) u125 125),Z4121,(R u63 (R u15 Z1569 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1735 98),(R u63 Z2826 63),Z4158⟩,⟨(R u1 Z424 1),(R (R Z2005 u111 111) u119 119),(R u63 Z3240 63),(R u1 Z424 1)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u123 Z2210 123),Z3929,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1215,Z2513,Z4044,Z1215⟩⟩,⟨⟨(R Z191 u66 66),Z1790,(R (R Z2938 u59 59) u185 185),(R Z191 u66 66)⟩,⟨(R u15 Z529 15),Z2042,Z3500,(R u15 Z529 15)⟩,⟨Z964,Z2257,(R Z3952 u78 78),Z964⟩,⟨(R (R Z1286 u90 90) u93 93),(R (R Z2620 u59 59) u179 179),(R Z4063 u93 93),(R (R Z1286 u90 90) u93 93)⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1840 98),(R u127 (R u123 Z3051 123) 127),(R u15 Z308 15)⟩,⟨(R u15 Z630 15),Z2063,Z3771,(R u15 Z630 15)⟩,⟨Z1021,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3996,Z1021⟩,⟨(R u96 Z1427 96),Z2692,Z4107,(R u96 Z1427 96)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1936 98),(R u123 Z3106 123),(R Z348 u79 79)⟩,⟨(R u15 Z786 15),(R u98 Z2145 98),Z3906,(R u15 Z786 15)⟩,⟨(R Z1154 u151 151),(R u63 (R u15 Z2401 15) 63),Z4025,(R Z1154 u151 151)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z2752 u119 119) u125 125),Z4136,(R u96 (R u94 Z1643 94) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
