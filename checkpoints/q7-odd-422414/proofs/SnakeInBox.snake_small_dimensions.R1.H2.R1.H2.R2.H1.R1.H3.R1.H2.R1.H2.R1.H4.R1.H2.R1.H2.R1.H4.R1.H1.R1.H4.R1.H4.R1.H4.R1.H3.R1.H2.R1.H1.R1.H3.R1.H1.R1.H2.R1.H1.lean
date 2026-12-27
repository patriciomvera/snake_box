import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2067853 : Store4 := (node (node (node (node (node (lf 548871) (lf 97318524510375) (lf 121510733373595) (lf 3539313)) (node (lf 96216999387275) (lf 35737953558581) (lf 1908937) (lf 119857371365406)) (node (lf 50031738740763) (lf 11953940565911115726914) (lf 16376463576) (lf 14630469699)) (node (lf 1417385) (lf 14027448523) (lf 3309875) (lf 1417385))) (node (node (lf 10134560903) (lf 97318524526737) (lf 139103053766813) (lf 95667175669776)) (node (lf 7674638247921714299016) (lf 103366643826842) (lf 129758144315562) (lf 1335382)) (node (lf 12684861595) (lf 1646665) (lf 1139544861982818492) (lf 131955220676686)) (node (lf 12282290311) (lf 132506252353741) (lf 3178821) (lf 12282290311))) (node (node (lf 1812062219) (lf 8855301943827497320616) (lf 1843297) (lf 10939990040)) (node (lf 117108525703317) (lf 106115557187757) (lf 8855504637150434525356) (lf 13087719478)) (node (lf 12953313433) (lf 1663051) (lf 3293455) (lf 14630666330)) (node (lf 102815948431499) (lf 14564368595) (lf 3424599) (lf 102815948431499))) (node (node (lf 42333143965709) (lf 7852204085) (lf 1876195) (lf 10469687324)) (node (lf 100615985488007) (lf 9298010295745849426076) (lf 7718330419) (lf 128655343566906)) (node (lf 1008911880251703440) (lf 5436448781) (lf 3522847) (lf 138554169589866)) (node (lf 7315234829) (lf 53332287348761) (lf 3178857) (lf 7315234829)))) (node (node (node (lf 1597575) (lf 96768768688270) (lf 53332555817045) (lf 3449251)) (node (lf 113811198697611) (lf 11511025036863824265240) (lf 15638012073) (lf 131951999451166)) (node (lf 102814874558603) (lf 1679561) (lf 1711436585663037532) (lf 16107044931)) (node (lf 1876141) (lf 53331750412361) (lf 3391803) (lf 1876141))) (node (node (lf 13355901063) (lf 132503030849705) (lf 139103053717661) (lf 13087408144)) (node (lf 3422740499) (lf 35738222026805) (lf 62129722712141) (lf 16107044899)) (node (lf 1302559) (lf 5973352521) (lf 3227907) (lf 15033172054)) (node (lf 3825606697) (lf 8265082710607389065360) (lf 3342661) (lf 3825606697))) (node (node (lf 10403029131) (lf 8855301943827363070096) (lf 193520556802128) (lf 113259898847256)) (node (lf 17044108140563) (lf 139100906021045) (lf 1657386792527921232) (lf 123157516910646)) (node (lf 10537345169) (lf 99739700883462732043010058) (lf 3211543) (lf 131956428636256)) (node (lf 129205167055019) (lf 14564368533) (lf 3359067) (lf 129205167055019))) (node (node (lf 95118293082253) (lf 16443154611) (lf 15638225063) (lf 128653330300956)) (node (lf 10330573028832560971784) (lf 175926223011888) (lf 16980549845) (lf 12885450816)) (node (lf 417827) (lf 14027432139) (lf 3260709) (lf 417827)) (node (lf 15906218155) (lf 14564368537) (lf 3359083) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 35737416622125) (lf 68725718605853) (lf 3391869)) (node (lf 7600842271574581174406) (lf 1414163272303001626) (lf 1630362445917274154) (lf 12214255651)) (node (lf 120409073868947) (lf 1876173) (lf 139104664527069) (lf 16912449603)) (node (lf 30239724216359) (lf 62127843434513) (lf 3309885) (lf 30239724216359))) (node (node (lf 9740205152083120300038) (lf 106114751766673) (lf 9298167940976811278492) (lf 123154966773776)) (node (lf 12013707411) (lf 68723570860061) (lf 132507057873101) (lf 16912449571)) (node (lf 1302683) (lf 7047028745) (lf 3350935) (lf 16107044950)) (node (lf 11879653543) (lf 63228026216531) (lf 3244363) (lf 11879653543))) (node (node (lf 13624270987) (lf 102816619602099) (lf 1843417) (lf 131951596797976)) (node (lf 47830836371475) (lf 106115557138589) (lf 1657386792259289136) (lf 12214747190)) (node (lf 15101075613) (lf 129206375243915) (lf 3391773) (lf 16107044965)) (node (lf 8633859947400709554314) (lf 5973401671) (lf 3318163) (lf 8633859947400709554314))) (node (node (lf 1171471) (lf 31339772698647) (lf 127558517047462) (lf 10940039198)) (node (lf 14563877001) (lf 581699) (lf 942167) (lf 123158187999296)) (node (lf 1466531) (lf 15906513101) (lf 3309863) (lf 1466531)) (node (lf 15906218125) (lf 1008925627771322520) (lf 3309933) (lf 15906218125)))) (node (node (node (lf 1543626759) (lf 62125695688721) (lf 53332555702301) (lf 83572547584016)) (node (lf 10035389090457605734408) (lf 103916399648923) (lf 130307900137643) (lf 1597603)) (node (lf 33537051025421) (lf 12027628456416746422278) (lf 139104597409980) (lf 123159127523406)) (node (lf 100616656707719) (lf 132505178595533) (lf 3473729) (lf 100616656707719))) (node (node (lf 110511187435657) (lf 132504104607913) (lf 1794255) (lf 9664610320)) (node (lf 14161436819) (lf 68723839311917) (lf 139104396091597) (lf 11677646894)) (node (lf 10671595673) (lf 13490512009) (lf 3178761) (lf 14630559834)) (node (lf 1400875) (lf 5973385299) (lf 3457359) (lf 1400875))) (node (node (lf 7453250302387237781643) (lf 837768498751226002) (lf 827491) (lf 100066027552796)) (node (lf 100615582834835) (lf 139101174472861) (lf 1085497268139327664) (lf 12482953274)) (node (lf 15101075601) (lf 8043708269824413548682) (lf 3408159) (lf 16912449637)) (node (lf 7315234859) (lf 12617969311018801217558) (lf 3490145) (lf 7315234859))) (node (node (lf 25840603750411) (lf 12282380454) (lf 1621353596925313064) (lf 105563719991326)) (node (lf 50029859676187) (lf 1663171) (lf 16443580633) (lf 13825065027)) (node (lf 10773348927599370633250) (lf 8707854109071898132620) (lf 3408175) (lf 10773348927599370633250)) (node (lf 1360113478899417126) (lf 1558296054712582170) (lf 3408241) (lf 1360113478899417126))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318524510351) (lf 14698504347) (lf 3342709)) (node (lf 113809185431687) (lf 35737953558569) (lf 1908905) (lf 123155906297886)) (node (lf 85232590957988797898440714) (lf 1646787) (lf 1900760) (lf 14631329882)) (node (lf 1482921) (lf 936862535504150670) (lf 3326259) (lf 1482921))) (node (node (lf 10134610055) (lf 132503030849709) (lf 139103322218709) (lf 100065222246416)) (node (lf 1204243) (lf 103366643761306) (lf 129207784521898) (lf 14630469667)) (node (lf 14832345243) (lf 5973286983) (lf 3162371) (lf 13825359950)) (node (lf 1384489) (lf 132505178579089) (lf 3195205) (lf 1384489))) (node (node (lf 2885804043) (lf 8855234388183685070992) (lf 53332555800657) (lf 102264782405656)) (node (lf 954862087250813074) (lf 106115557187741) (lf 9298226494919463764140) (lf 113261912113206)) (node (lf 12953313425) (lf 50033081294923) (lf 3457297) (lf 138553095848026)) (node (lf 129205167038635) (lf 16443416787) (lf 3473751) (lf 129205167038635))) (node (node (lf 9887797121270329483274) (lf 4094074901) (lf 1908965) (lf 119857237147676)) (node (lf 711652314142883974) (lf 9298023808193998979228) (lf 7718199347) (lf 131953878499386)) (node (lf 1008911880117485712) (lf 7315628109) (lf 3178789) (lf 16107061360)) (node (lf 11879686315) (lf 53332287332377) (lf 3211625) (lf 11879686315)))) (node (node (node (lf 1204363) (lf 96768768655502) (lf 68725987057755) (lf 3187075)) (node (lf 96217938911367) (lf 1531963) (lf 1925227) (lf 10604134430)) (node (lf 120409073885339) (lf 1745097) (lf 1711436585663037500) (lf 16107724912)) (node (lf 1876149) (lf 62127843434569) (lf 3506491) (lf 1876149))) (node (node (lf 13356032135) (lf 106114751783057) (lf 139103053652125) (lf 113259361976336)) (node (lf 3422773267) (lf 35738222026797) (lf 68727060930637) (lf 16107462768)) (node (lf 157232243359766) (lf 7047094345) (lf 3260675) (lf 827478)) (node (lf 3825541129) (lf 8855446076609772716176) (lf 3211591) (lf 3825541129))) (node (node (lf 11476770955) (lf 1466419) (lf 193520556769360) (lf 10201251864)) (node (lf 17044108140551) (lf 103916399599773) (lf 1657386792527921200) (lf 12214640694)) (node (lf 12953297049) (lf 99740291179273090748661770) (lf 3277079) (lf 15033319520)) (node (lf 129204361715851) (lf 16443482325) (lf 3391835) (lf 129204361715851))) (node (node (lf 112710479126669) (lf 16443220149) (lf 15637995687) (lf 131951865233436)) (node (lf 10268893321) (lf 175926222979120) (lf 16980549813) (lf 13087801408)) (node (lf 811043) (lf 14832738507) (lf 3309861) (lf 811043)) (node (lf 12685025453) (lf 15101272265) (lf 3391851) (lf 12685025453)))) (node (node (node (lf 1597587) (lf 35737416622121) (lf 68725987057749) (lf 3416479)) (node (lf 1187857) (lf 1414163272302936090) (lf 1630361895557480490) (lf 12215148598)) (node (lf 120409073868939) (lf 1876181) (lf 139104664527037) (lf 16913031292)) (node (lf 10846928731713944436742) (lf 62128917192781) (lf 3350935) (lf 10846928731713944436742))) (node (node (lf 84122371432583) (lf 132504104607917) (lf 1843419) (lf 15369109520)) (node (lf 10403111059) (lf 35738221977629) (lf 132507057873069) (lf 16912769148)) (node (lf 1302679) (lf 14027399367) (lf 3482023) (lf 933974)) (node (lf 15637749927) (lf 63228026183699) (lf 3342667) (lf 15637749927))) (node (node (lf 11476885643) (lf 100617462112403) (lf 1843409) (lf 10201481240)) (node (lf 30238650327047) (lf 139101174472885) (lf 132507057856689) (lf 138550679928886)) (node (lf 12953264273) (lf 129207314800843) (lf 3490077) (lf 16108003440)) (node (lf 8633913990596238000266) (lf 5973401623) (lf 3375457) (lf 8633913990596238000266))) (node (node (lf 25840603766799) (lf 3825655847) (lf 15570878630) (lf 95668115193886)) (node (lf 972861642219094152) (lf 614467) (lf 942135) (lf 15369502784)) (node (lf 1859747) (lf 15906611405) (lf 3162411) (lf 1859747)) (node (lf 8707709976289488486540) (lf 1794139) (lf 3342701) (lf 8707709976289488486540)))) (node (node (node (lf 2617368583) (lf 62126769446957) (lf 68725987057693) (lf 85771570872336)) (node (lf 11879456911) (lf 102816351084699) (lf 129207851638955) (lf 13825064995)) (node (lf 51131384569883) (lf 13893181639) (lf 139104597278908) (lf 13825253454)) (node (lf 12282306727) (lf 114912858316945) (lf 3506497) (lf 12282306727))) (node (node (lf 1138699) (lf 132503030800529) (lf 1794207) (lf 138548129792016)) (node (lf 1220629) (lf 68723839311901) (lf 139104396091565) (lf 123156980039726)) (node (lf 10671595665) (lf 14564335817) (lf 3244301) (lf 15369715802)) (node (lf 32438747504683) (lf 6241820755) (lf 3490127) (lf 32438747504683))) (node (node (lf 1155085) (lf 1482805) (lf 860261) (lf 102265050841116)) (node (lf 100615985504407) (lf 139100905971869) (lf 132506990543024) (lf 119859250413626)) (node (lf 1008893188419813520) (lf 8634004080183119200394) (lf 3440927) (lf 16913309820)) (node (lf 4094042157) (lf 1777753) (lf 3514795) (lf 4094042157))) (node (node (lf 25840603750407) (lf 12282380438) (lf 1974505) (lf 13087522846)) (node (lf 50029725442067) (lf 1728707) (lf 16376463576) (lf 13826023502)) (node (lf 1384611) (lf 1695823) (lf 3457327) (lf 1384611)) (node (lf 1360113478899417102) (lf 1558295504352788506) (lf 3457393) (lf 1360113478899417102))))) (node (node (node (node (lf 1138823) (lf 792729753094504590) (lf 990912328639266970) (lf 3252619)) (node (lf 96217938927759) (lf 35737953542169) (lf 16175145161) (lf 15369224222)) (node (lf 102815008792731) (lf 1679555) (lf 2072701) (lf 15033983072)) (node (lf 1876137) (lf 1712209) (lf 3211577) (lf 1876137))) (node (node (lf 11208351879) (lf 106114751783081) (lf 139103322218701) (lf 102264245534736)) (node (lf 1543675923) (lf 102816283967642) (lf 1941613) (lf 14631067738)) (node (lf 14832607389) (lf 7047028807) (lf 3187075) (lf 138552290541646)) (node (lf 3825541159) (lf 132506252353737) (lf 3227973) (lf 3825541159))) (node (node (lf 2885902347) (lf 8855301943827497320592) (lf 1585320401323098192) (lf 105563317338136)) (node (lf 954862087519248530) (lf 139101174472891) (lf 9298240007367613317292) (lf 12214517814)) (node (lf 15100797073) (lf 58829979639883) (lf 3490065) (lf 15369764960)) (node (lf 129204227498123) (lf 14832836821) (lf 3539287) (lf 129204227498123))) (node (node (lf 9887797121271134789642) (lf 12685058227) (lf 1941733) (lf 123155772080156)) (node (lf 1253401) (lf 1581121) (lf 2007157) (lf 12483182650)) (node (lf 319523) (lf 6241755149) (lf 3195173) (lf 138554572243056)) (node (lf 12684992683) (lf 12691760790363645214744) (lf 3309929) (lf 12684992683)))) (node (node (node (lf 1335435) (lf 96218677297294) (lf 53332555816989) (lf 3219847)) (node (lf 6420178585566483398790) (lf 33539064422427) (lf 59930564976683) (lf 138549069316126)) (node (lf 102815008776339) (lf 1876169) (lf 1711436585662906428) (lf 933955)) (node (lf 1026919682631073954) (lf 62128917192783) (lf 3522875) (lf 1026919682631073954))) (node (node (lf 7305658333200028598407) (lf 132504104607919) (lf 8265136760400524181660) (lf 9664380944)) (node (lf 5570256915) (lf 35738222026781) (lf 110016824868412175078228012) (lf 933923)) (node (lf 157232243359758) (lf 7047159881) (lf 3293443) (lf 1876054)) (node (lf 7046897705) (lf 50033618231379) (lf 3293511) (lf 7046897705))) (node (node (lf 10403045515) (lf 63225878470707) (lf 15101305049) (lf 119856968712216)) (node (lf 47830836387863) (lf 139100906021037) (lf 13577312604388730732592) (lf 15369420854)) (node (lf 12953297041) (lf 129206509478091) (lf 3522841) (lf 138553498501216)) (node (lf 129205167022219) (lf 16443416725) (lf 3473755) (lf 129205167022219))) (node (node (lf 112711552868493) (lf 1098981675319574676) (lf 15571108038) (lf 10469916700)) (node (lf 14563877015) (lf 12953559217) (lf 16443416757) (lf 113262583201856)) (node (lf 1368227) (lf 15906480331) (lf 3326245) (lf 1368227)) (node (lf 15906250925) (lf 15101272217) (lf 3539307) (lf 15906250925)))) (node (node (node (lf 873787397950750854) (lf 35737416622097) (lf 53332555767837) (lf 3539325)) (node (lf 10035389090457605750796) (lf 1414162721943142426) (lf 130307900334283) (lf 12483584058)) (node (lf 8043492070650799079562) (lf 1026937276964864194) (lf 139104664395965) (lf 13825130574)) (node (lf 100617059377319) (lf 62128917192777) (lf 3375425) (lf 100617059377319))) (node (node (lf 92918464454791) (lf 132503030833297) (lf 1843407) (lf 128652524994576)) (node (lf 12013723795) (lf 68723839311925) (lf 139104127639757) (lf 105564793733166)) (node (lf 10671579287) (lf 14564270279) (lf 3514795) (lf 16912449622)) (node (lf 15637815465) (lf 116562394103954) (lf 3359055) (lf 15637815465))) (node (node (lf 13624369291) (lf 102816619585683) (lf 13060808269526108487714) (lf 138548666662936)) (node (lf 47832447049751) (lf 106115557073053) (lf 132506990739664) (lf 13087752250)) (node (lf 15100747921) (lf 129206509461643) (lf 3522845) (lf 933989)) (node (lf 1417261) (lf 5839151127) (lf 3408225) (lf 1417261))) (node (node (lf 43432789811215) (lf 3825655831) (lf 15168225446) (lf 100066161770526)) (node (lf 1269787) (lf 811075) (lf 712759) (lf 131954281152576)) (node (lf 368681) (lf 14832738445) (lf 3326251) (lf 368681)) (node (lf 1433647) (lf 1558296054712647754) (lf 3285391) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 62126769446929) (lf 139103053766869) (lf 86871082516496)) (node (lf 11879456905) (lf 846779546229620890) (lf 129758144512202) (lf 13825761358)) (node (lf 10478164998020038606868) (lf 13893165191) (lf 139104060407996) (lf 15369617486)) (node (lf 100617059360903) (lf 132505178595529) (lf 3522881) (lf 100617059360903))) (node (node (lf 1006739467) (lf 132504104607889) (lf 1695903) (lf 85772107743256)) (node (lf 15944596496403) (lf 95509714816837451367415836) (lf 132507057627309) (lf 131953073193006)) (node (lf 12953313437) (lf 15638077641) (lf 3293453) (lf 128657491050586)) (node (lf 58827831894059) (lf 7852433491) (lf 3539279) (lf 58827831894059))) (node (node (lf 15944059559947) (lf 7852171315) (lf 893029) (lf 10469531676)) (node (lf 100615582834823) (lf 139100905906333) (lf 132506722107568) (lf 123157785346106)) (node (lf 1008911880251736216) (lf 1679437) (lf 3473695) (lf 131957099724906)) (node (lf 4094009357) (lf 53332287348821) (lf 3539297) (lf 4094009357))) (node (node (lf 43433863667727) (lf 12282282134) (lf 16175145161) (lf 113260301500446)) (node (lf 50031738724379) (lf 1859779) (lf 1999080) (lf 704579)) (node (lf 1417379) (lf 1504246261309063182) (lf 3506479) (lf 1417379)) (node (lf 1360113478899384334) (lf 14832853195) (lf 3482023) (lf 1360113478899384334))))) (node (node (node (node (lf 1335431) (lf 96768768688294) (lf 1810525) (lf 3309943)) (node (lf 96217938911371) (lf 35737953443865) (lf 16175145129) (lf 128653464518686)) (node (lf 102814874558611) (lf 1745091) (lf 68726792364093) (lf 1876163)) (node (lf 1482925) (lf 53331750412365) (lf 3359035) (lf 1482925))) (node (node (lf 11208417415) (lf 97318524493969) (lf 139103322218653) (lf 105562780467216)) (node (lf 1812127763) (lf 1548349) (lf 68727060930667) (lf 15033720928)) (node (lf 8117414155484147122316) (lf 4899528713) (lf 3195139) (lf 14630469718)) (node (lf 7046766631) (lf 132505178546321) (lf 3293509) (lf 7046766631))) (node (node (lf 5033385995) (lf 8855301943827497287824) (lf 193520556802136) (lf 13087473688)) (node (lf 1237015) (lf 103916399665309) (lf 1974385) (lf 119858981978166)) (node (lf 15101075615) (lf 50033081278475) (lf 3522833) (lf 128657893703776)) (node (lf 102816082649227) (lf 16443449557) (lf 3211609) (lf 102816082649227))) (node (node (lf 95118293049483) (lf 12148170901) (lf 2007269) (lf 15369207836)) (node (lf 48929945346069) (lf 175926223011896) (lf 13724904574675183108148) (lf 138550948364346)) (node (lf 352291) (lf 7315496973) (lf 3227941) (lf 16912449650)) (node (lf 11611234445) (lf 15101272277) (lf 3342697) (lf 11611234445)))) (node (node (node (lf 1597579) (lf 1450033) (lf 51133398294557) (lf 3375485)) (node (lf 7600842271574581174410) (lf 1414163272303001642) (lf 1630362445917470762) (lf 11678277678)) (node (lf 102815008776331) (lf 1745101) (lf 1711436585126035516) (lf 1597554)) (node (lf 1368103) (lf 53331750412305) (lf 3277117) (lf 1368103))) (node (node (lf 40133852274697) (lf 132503030849681) (lf 9298167940976811344028) (lf 119856431841296)) (node (lf 10134659219) (lf 68723839311931) (lf 139104396091627) (lf 1335410)) (node (lf 157232243326990) (lf 5973286921) (lf 3326211) (lf 15704342614)) (node (lf 7046766601) (lf 47834460741651) (lf 3162443) (lf 7046766601))) (node (node (lf 11476787339) (lf 92487031301390908245950482) (lf 1843421) (lf 15369175064)) (node (lf 30238650327059) (lf 139100906021021) (lf 1657386792527724592) (lf 131953610063926)) (node (lf 15100780689) (lf 113813212455051) (lf 3277083) (lf 15705350250)) (node (lf 6862972516324592599178) (lf 5973401683) (lf 3539291) (lf 6862972516324592599178))) (node (node (lf 918828891648401546) (lf 1499191) (lf 15571108006) (lf 138548935098396)) (node (lf 14563877013) (lf 12953551024) (lf 1135041811574325428) (lf 12885606464)) (node (lf 1400995) (lf 14832771277) (lf 3162407) (lf 1400995)) (node (lf 15906349229) (lf 14564270233) (lf 3244397) (lf 15906349229)))) (node (node (node (lf 1105927) (lf 62126769446959) (lf 68725987057741) (lf 3383707)) (node (lf 10035389090457605750792) (lf 103916399648939) (lf 130307900334251) (lf 12886237248)) (node (lf 1286173) (lf 1630279) (lf 139104597410012) (lf 119860592590926)) (node (lf 11745435815) (lf 62128917192721) (lf 3408193) (lf 11745435815))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 1843359) (lf 131951059927056)) (node (lf 12013756563) (lf 35738221912093) (lf 139104127639725) (lf 13087653934)) (node (lf 10671546511) (lf 15638012103) (lf 3547567) (lf 123159932829786)) (node (lf 1044931881915957384) (lf 1744981) (lf 3408207) (lf 1044931881915957384))) (node (node (lf 13624500363) (lf 819754100241744018) (lf 1053967672365564066) (lf 86871887822876)) (node (lf 84023517546404981246148614) (lf 139101174472877) (lf 132506990739632) (lf 113262180548666)) (node (lf 15101075609) (lf 129207314768011) (lf 3359007) (lf 1876082)) (node (lf 4094009387) (lf 5839052823) (lf 3473761) (lf 4094009387))) (node (node (lf 43433863553039) (lf 100617327796375) (lf 1908841) (lf 102265185058846)) (node (lf 32437673631771) (lf 1630403) (lf 205616325509174) (lf 12885835840)) (node (lf 434217) (lf 15906480269) (lf 3359023) (lf 434217)) (node (lf 11142049619144025096206) (lf 1558296054712647706) (lf 3375473) (lf 11142049619144025096206)))) (node (node (node (lf 4764917767) (lf 106114751783085) (lf 139103053766861) (lf 10939924496)) (node (lf 14027202705) (lf 103366643826858) (lf 129758144512170) (lf 704547)) (node (lf 10478164998020038606860) (lf 927851487757353094) (lf 1139544861982818492) (lf 128656685744206)) (node (lf 12282355879) (lf 132505178595473) (lf 3547567) (lf 12282355879))) (node (node (lf 2885787659) (lf 7084346957107568115856) (lf 123159933730974) (lf 86871619387416)) (node (lf 86321931657363) (lf 106115557187765) (lf 139104127393965) (lf 11677876270)) (node (lf 10671562897) (lf 15638143177) (lf 3244303) (lf 131956025983066)) (node (lf 90068884532266470469812234) (lf 7852433429) (lf 3359063) (lf 90068884532266470469812234))) (node (node (lf 24740957921293) (lf 4094107701) (lf 958565) (lf 113260167282716)) (node (lf 100615985488019) (lf 7084401006900703232156) (lf 64329148424243) (lf 15369453626)) (node (lf 1008911880251736208) (lf 6241755211) (lf 3490079) (lf 15704408170)) (node (lf 7315365933) (lf 53332287348809) (lf 3342691) (lf 7315365933))) (node (node (lf 81605370651179753903570950) (lf 100617260679318) (lf 16175145129) (lf 10603905054)) (node (lf 50029859659795) (lf 630857) (lf 1999064) (lf 1597526)) (node (lf 1482915) (lf 1504246261309030414) (lf 3522863) (lf 1482915)) (node (lf 1360112928808026126) (lf 14832853147) (lf 3506545) (lf 1360112928808026126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aee31882190d75 0x1ad23b4c45d0959 0x189a35ac219043a 0x188635a8621042e) (w 0x155a35ac33b0629 0x1dae2ca85578c2e 0x4aa3b6c6170b29 0x2cc150476f8202)) (q (w 0x167629b859c8ee3 0x157c17585350b35 0x1dd630b85768ee7 0x4bc3bbc5570ba5) (w 0x112a3bdc44b0ef3 0x185c2c3477d8eee 0x169c2e8856a8b0f 0x4aa3bfc30102f2))) (q (q (w 0x1e0e08087818efa 0x12722bbc76d0aed 0x1e1617c876d85fa 0x15823c3c3690d69) (w 0x18142f747898a6e 0x12b618084ad0b4a 0x8322a2c5db0a89 0x6e415145a58392)) (q (w 0x1e363ba85f68f17 0x15723c7c21705d5 0x9ea3c8c57b0bfa 0xe5c2254793818e) (w 0x1e5e080812c8f2b 0x19dc3ccc1bd03f5 0x7a428c479b8ce6 0x161c2ca479d83ca)))) (q (q (q (w 0x1e8625784d48f3f 0x1574299857b03f9 0x1dac09747a3825e 0x121427d476b85d2) (w 0x1bfc35080148f4b 0x1ea62ed85d88f4f 0x1eb622487ab8b36 0x17f42dc47af85d2)) (q (w 0x16ee2ed85ba8b73 0x1ddc22447b18afa 0x184430985968f67 0x14d42cd82e88f6b) (w 0x185c2e447b78bb2 0x16223dcc5d30b93 0x1ef62ac87bb8c26 0x1a9638186a50029))) (q (q (w 0x523dfc5c90c1d 0x523e0c6b30e26 0x5234bc6eb0d2e 0x52353c6a70e0a) (w 0xc5234ac6d50d2a 0x19fa211c4250846 0x1bae34586d589e2 0x145a2bdc5330af5)) (q (w 0x17023e1c46508ce 0x185c2df45c18c12 0x134429b86008b7f 0x19d427a867e8c13) (w 0x1b0434980148f8b 0x1b0629b857e8d27 0xc52369c4f50da5 0x184c30847c7883e))))) (q (q (q (q (w 0x14d629a855e8f93 0x5e42c2860d0ac9 0x1f2e10f818c8abf 0x1a8639686a10319) (w 0x14623e6c5a10601 0x6323e7c46508ce 0x15b2359c75b0d66 0x832298c1790a62)) (q (w 0x8943e5456d809a 0xbbc0f1829e8f97 0x14c14f47d18582 0x1dd42e947d38542) (w 0x1f5e22481fd0fab 0x1bda3ecc1c90941 0x1f7637787db89e2 0x1ca43efc4f10e95))) (q (q (w 0x1ca427a86c88fc3 0x1f9626886508fc7 0x174c2dac6170b69 0x1fa630985ca8fcf) (w 0x15723f5c47b0ec9 0x1fbe1bf87ed8b72 0x9e23f8c47b0e61 0x4ba3f9c16d02e2)) (q (w 0x99413c47f58fde 0x1fcc0cf87cb0fef 0x1fce0cf84728f97 0x19ba3fcc19f0419) (w 0x1b923fdc2af055a 0x11d23fec66d055a 0x4ba3ffc2f705fa 0x157c14447738ee6)))) (q (q (q (w 0x71c2b682a28abf 0x1a3c35b80148adb 0x1bec34e80148d1f 0x1ade13380c48d3b) (w 0x82a400c1c70411 0xa7a401c195044a 0x13f2402c2bf04a2 0x9ea403c46308ce)) (q (w 0x202e06c880984aa 0x203619d833f09b9 0x1cda407c5330bf5 0x2046332874d0822) (w 0x204e0f281ef0941 0xeae185830f0755 0xa4a2f4c6170bd1 0xbaa30bc2b1037a))) (q (q (w 0x1ed41734815842a 0x130e23284c2902f 0x158c40cc60b0a45 0xba240dc1790006) (w 0xa40ec1fb0aee 0x17e2291c5250a46 0x78c0e945258f92 0x162430985788bf3)) (q (w 0x1e7e3cf82928b13 0xc523c5c2a70f15 0x14dc2c6439d873a 0x16362c3860e8a6f) (w 0x207e02980550945 0x135c26d833d0751 0x17ec29985989043 0x107620e87c68a67)))))) (q (q (q (q (q (w 0xa423e3c1b10411 0x6f4248424d849a 0x17ae30985ea9047 0x14721dac3c30769) (w 0x11f426a4825894a 0x1e363c681fa904f 0x16842d7c60b0b5d 0x146a414c3010692)) (q (w 0xcdc0db482b89d2 0x137437a43398672 0x1af410a8636905b 0x20be0fa82170d7b) (w 0x143a35ec6210d79 0x129c2674831894e 0x20d61f583149067 0x91612381810489))) (q (q (w 0x832123c4770a05 0x18242bf48378396 0x191c32080148aff 0xc40c85a08c13) (w 0x5ec00a45a18602 0xe961d2831482f7 0xa8a320c47709f9 0xf1c28b46478582)) (q (w 0x1c9c07e86609033 0x20ee19a831e9073 0x10c241ec7b7088d 0x17fa217c42f061e) (w 0xf8422344318bb6 0x21063bb8446907f 0x33409548438256 0x211e3098558908b)))) (q (q (q (w 0x11ca424c7bd0259 0x145a425c33d0666 0xaec173484d83de 0x214611c84d6909f) (w 0x11161be87e70889 0x111a429c47b09b9 0x211c2e5485587a6 0x4041fc876f0b97)) (q (w 0x20d61f38834908f 0xc521d0c3a10749 0xe9640684d7097a 0x215e134826b053d) (w 0x4aa42cc77d0259 0x102c1fc485b81ee 0x1f1e3e3820c90bb 0xfdc3dcc7b9088d))) (q (q (w 0x14bc2c985b290bf 0x17622d9c0030696 0x11fc23744318862 0x175422345d98336) (w 0x9f2308c6110c26 0x16a418041998332 0x21863da850e8b53 0x4aa431c3850891)) (q (w 0x167442748658eee 0xa42433c4470bba 0xf6c28148698562 0x1122436c47710d7) (w 0xf6c223486f871a 0x21ce1c684ce90e3 0x17ec2fe85d70891 0x21d606a812a8bf7))))) (q (q (q (q (w 0x11ba43bc4830a05 0xfd243cc4830336 0x149428447b98f72 0xac18f45098992) (w 0x1282015c46d08de 0x143243dc1b90682 0x4041fc487d89ca 0x169e2d3830090ff)) (q (w 0x4ba440c53305d1 0x15862cf80c70ac2 0x1122441c45109fd 0x11ec26a4885880e) (w 0x222603a812c910f 0x222e13d802704f1 0x1fbe03a87ef0259 0x962058c0b10d6d))) (q (q (w 0x119c277425982e2 0x115e0b9845689df 0x95a18fc2f7063d 0x5bc0e7425782e2) (w 0x74e0b781d2839f 0xd620e8c16f03a1 0x1194260435985f2 0xd6e17c835a8983)) (q (w 0x131235bc2f90f0d 0xb9435e44c588ca 0xbee17d83b48d7b 0x20ea1dac16f0bf1) (w 0xbcc1a545f985ee 0xd2617983488697 0x11e20b3c167037d 0x117c27341bf88b6)))) (q (q (q (w 0x5a60b4824e88bf 0xc620b2c1650325 0x5ac22a419385e2 0x93e043883682d7) (w 0x16ca0ccc0dd0331 0x14b400142f185e6 0x115629780028633 0xa23cc5270005)) (q (w 0x14ac00144e78a52 0x149e2b181788007 0x5e2294c56502f1 0x15a40bc452b8ace) (w 0x5e62b581788a5b 0x13da180c5a30601 0x184c2a844f78c0e 0x150e2fe85428a5f))) (q (q (w 0x151a2a8c5db0aa5 0x167c2a645478b3e 0x154e2cf85548a9b 0x15ca2aac60b0add) (w 0x183423c45638c16 0x14a6306852888f3 0x139a180c60d0601 0x181429544e78c0a)) (q (w 0xe2fa80028a57 0x14f2296c5f50a59 0x17442a0453d8ba2 0x15962e885ac8a83) (w 0x169a18cc5d10631 0x164c2ba45678ba2 0x15ae2c985828ad3 0x5222ac59308a9))))))) (q (q (q (q (q (q (w 0x5fc00a416d82da 0x5ce0b9801482ff 0x520b7c16f0029 0x5f400a417182e2) (w 0x15be338801482fb 0x522b9c6af0029 0x187c00a45758d56 0x1e003818c802b)) (q (w 0x632006c00d0319 0x1a640c640118022 0x116417a816a831b 0xbd6230845682d7) (w 0x6320b9c2fd02e5 0x19ec2b7418d8e0e 0x1166387857288af 0x522b7c70b0ae9))) (q (q (w 0x3f443440158c52 0x3400381708ae7 0x160e02981d08aeb 0x16060b483190b01) (w 0x4b22c9c18f04f9 0x7b4261459f8fda 0x13022d1c4d509ba 0x14c22d3c51b03de)) (q (w 0xabc44042b98572 0x16ce40784ce8b5b 0x140a2e8c86105d1 0x149428545db88f6) (w 0x17d642482928a4b 0xdf22fec18f08e5 0x167e03a83910b3e 0x1742302c0f91089)))) (q (q (q (w 0x135426e84a5041e 0xb1428e45d188f6 0x182e0d0827c8c0f 0x1ae2306c7b50a19) (w 0xfda309c6bf09e2 0x137c1fb461f8b96 0x1e4a26fc50d0ae6 0x159c2f246298496)) (q (w 0x1a6607b88888ce3 0x145a355c20f09a1 0x137a2d3c4e90b4e 0xc5226fc41101fa) (w 0x1474214c4290856 0x1c1e1e288188d5f 0x1c2e19b833309a9 0x1e1e26d833d09ad))) (q (q (w 0xd6a3f6c19b04f9 0x14c42f3481986da 0x1846308850c8bcf 0x20de08983570809) (w 0x11ba41dc34106f9 0xa8a19bc475066e 0xab441e4849858a 0x21a63d9812a90c3)) (q (w 0x220619d833f0f41 0x22260e681090545 0x128c24e81c30989 0x223e0e182a2911b) (w 0x11f42d148918582 0x187c09548938612 0x225620d84488c3f 0x1f2428684e509f9))))) (q (q (q (q (w 0x17441c284490baa 0x19c40df45d188f6 0x225e070860a8ce3 0xc5244cc3db09fd) (w 0x1204236489b890a 0x11b419a802a913b 0xfbc1f48314913f 0xf141b786b487d3)) (q (w 0x121624285028d6b 0xba2450c4b109a9 0x11ec44f48a3855e 0x229627584fc913f) (w 0x1472453c3190ae1 0x146a454c4b7059a 0x95a455c4eb0592 0x22b614f82a3016e))) (q (q (w 0x22be16382510541 0x1472458c26b09dd 0x1342459c4b705ba 0x12fc28e45ad8b5a) (w 0x22de157883c916b 0x228245cc0290bf1 0xe1426d48a18742 0x205e40b850c9177)) (q (w 0x182a45ec2af0ba1 0x12ec28c48bf81ba 0x230e16082ee9183 0xc5226fc2b109bd) (w 0x16bc1a544b18962 0x169c18a434b8f9a 0x16be21884ce8b4f 0x4ba462c30b0859)))) (q (q (q (w 0xe641ce48c781aa 0x220438383148733 0x11fc428439d895e 0x22061ed85da90a3) (w 0x13f244ec31b1139 0x10c426848c98906 0x23361cb87951197 0x9e2467c0cd025d)) (q (w 0x13ac27f48d18496 0x145c35a84fa91a7 0xc541b984d491ab 0x236610782ee91af) (w 0x13f446dc3c709dd 0xe5c2d7879491bb 0x184620d86108b5f 0xfda46fc8cb0895))) (q (q (w 0x11dc26848e181fa 0x239623b847291c7 0xa8a45bc40b116d 0x6e40fd48e7838e) (w 0x219e20d886691d3 0x23ae15d841b1079 0x228a476c33f08e5 0xa923d6c40b0f5a)) (q (w 0x13c436848ef839a 0xb9c130850c91e3 0x84c2934261856a 0x1e7c45142118422) (w 0x1034430479f855e 0x44006869290c3 0x42c15146938d9a 0x1a4e003869291e7)))))) (q (q (q (q (q (w 0xa8a47ac2cf0545 0x99428d48f78392 0xf9c450883491f3 0x1a4e366869287cf) (w 0xa7a366c2c1057e 0x4b205bc2a3016e 0x163441848a181f2 0x7f22c6c2b10c2e)) (q (w 0x23ee3608617831e 0x7f247ec4a5099d 0x6f43c6457f8afe 0xda41d4478d9066) (w 0x7ac13282e291ff 0x240e05a81709203 0x9f2482c1d71035 0x5b41064907833e))) (q (q (w 0xe7c317490982de 0x242e10b82150e7e 0x10b22c4c589051d 0x243628d851906e6) (w 0x132a487c2190c49 0x13fc23b84e50a4a 0x1b040fc45258a06 0x15de2bb81f89223)) (q (w 0x18a489c2331185 0x22c2031c4e70a76 0x7bc26245158a2a 0x16262c481fe8a77) (w 0x1e9a458c2a71039 0x234248ac0e101be 0x38448148d1831e 0x11ba48bc27d04f2)))) (q (q (q (w 0xc6c476491988f6 0x12c640684b09237 0x17e02e805f1035 0x2f607d80bd0239) (w 0x3ee24f836d0945 0xdb603b807d0c39 0xdb433e80730c55 0x128e1c884d086db)) (q (w 0x1b5c33e80f70cbd 0x1a2407b866a9037 0x13d4393491d8dc6 0xe341be491f8d8e) (w 0xa8a491c7151243 0x14ee07d849f0a76 0x249631c822b0ded 0x1d5c006800708b1))) (q (q (w 0x89410f8006924f 0x89410f85749253 0x3400386949257 0x5ba34ac0110dbe) (w 0x43c151492d831a 0x1c0068456925f 0x24c634280110d0a 0x1c00680110d2d)) (q (w 0xdc426146978de6 0xa82261c4d709ba 0xb2379c2a503ca 0xcdc18f402d863a) (w 0xe3c1cb8720866f 0x102c206866e9267 0x17ee2fd84d0926b 0x112a49bc4af09ad))))) (q (q (q (q (w 0x106c3a14939871e 0x130249dc9350cc6 0x24ec408437386e6 0x24ee25386869023) (w 0xdce28c83730a35 0x82a49ec4f10d15 0x240c49fc023004e 0x250e20e842c9283)) (q (w 0xf2c214836f0846 0x251618783a886df 0x9ac42b80530541 0x7b4103405384d2) (w 0xb3c479485783d2 0x251e16282ee91e7 0xdbe28c836f0a39 0x14624a4c47b09ad))) (q (q (w 0xfe24a5c4eb0592 0xe9c18a494d868a 0x7ec0208292929f 0x25460de87750b0e) (w 0x11ba247c1bd091d 0x1ec40fe49538906 0x255624085028f63 0xc524abc4070a39)) (q (w 0xb7429049598902 0x2e412c45218852 0x203c25140b984d2 0x19241f0871492b7) (w 0x257e134827892bb 0x258632983e10e95 0x258e10f82d705dd 0x9624b2c04f040d)))) (q (q (q (w 0x259e13e8279016a 0x187432b83971129 0x82a44ac1530296 0x21ec343420b92ca) (w 0xe3c3cd81fb06fa 0x19cc30e867d06da 0x8e411989308ce7 0x13f41e384b08f37)) (q (w 0x130a258c5030986 0x37c40444c3890e 0x200604388009013 0xc4c23183f109f5) (w 0x5924b2c30d08ce 0x178c2aa83010002 0x116c0d381bf0bc2 0x8e411986928003))) (q (q (w 0x92c272826c8bc3 0x474148850d0176 0xac429787bb0f92 0x1ac16f851c8177) (w 0xbf417a406b86ee 0xb7e1e5851484db 0xd2a17ac0110ae9 0x62429042f385e6)) (q (w 0x14560d9827c8697 0xe92261c1810985 0x1b403543a58312 0x23c002809080d7) (w 0x2460c682f4811f 0x1aa17ac1411129 0x1b7c34a406b86ea 0x14861b883a886eb)))))))) (q (q (q (q (q (q (q (w 0x15d6392838f0c75 0x135a1b4c36906b1 0x9ea34ac46308ca 0x8c13e46df84ca) (w 0x25a638383f0912b 0x127c24e8057039d 0x179e2f381be92d7 0x259a4b6c26d08d9)) (q (w 0x6740b6496f8362 0x9ac27e4971922e 0x18c41c8871892e7 0x25de213851a92eb) (w 0x9ea4bcc90304f1 0x9e24bdc4fd04d2 0x3ec262497d833e 0xcdc23a40fb893e))) (q (q (w 0x25fe2788728866f 0xa824c0c0b30229 0x61c40285838b06 0x8e41774983857e) (w 0x261e25d851c930b 0x90a4c4c1e9053d 0x440b9498b82b2 0x5ce2308007001a)) (q (w 0x5b24c6c2510121 0x87c461498f8022 0xf0e1e184ee9323 0x264e31c83910e45) (w 0x1f624cac52d0b1d 0xd041fc48fd91fa 0x266611282ee932f 0x2dc15180550229)))) (q (q (q (w 0xbe4182888c80ab 0x15a42d4488d85fa 0x1f2443e84fe8ad3 0xa8c165898c90fb) (w 0x8dc4c6499b854a 0x263413d499d8462 0x26863ec826c933f 0x115a200c40100a9)) (q (w 0x13fa4d1c009001e 0x22524d2c4e9078a 0xcec2814025804a 0xfb4071433d867a) (w 0x269e12884ee912b 0x82a4d4c19d0419 0x2cc13d49ab83d6 0x127a14ec255053a))) (q (q (w 0x18724d6c0fb03da 0x66c4c649af8432 0x20ca4d8c27b04fa 0x66c19b49b38bee) (w 0x9f407680e2936b 0x26340da81b10a06 0x140a4dbc2a105de 0x237443b49b991ba)) (q (w 0xafc49888dd8906 0x140a4ddc2c50582 0xa82438c48310e2 0x4430449bd8592) (w 0x193c003864f001a 0xf5e1eb812e8c13 0x1dfa426c84d0a35 0x7740d5832f07ba))))) (q (q (q (q (w 0xbac225844906ca 0x174c04a809705d2 0x15742ab85430b2a 0xd960ca827c865f) (w 0x1dfe008800702dd 0x4400680070d39 0x12e41d449bf8e3a 0x13f24e0c4d709ba)) (q (w 0x1112269c51909a6 0x9e2222c077068a 0x3740ad425384a6 0x198a4e1c91704fa) (w 0x2716096879701ee 0x1782269c4d305dd 0x6340b684f304f2 0x3400389270466))) (q (q (w 0x119c27580910022 0xbbc119898509a6 0x44279892689a7 0x134c16982d7100e) (w 0x178413c86928bc3 0x244008800702da 0xb5c0c68807001a 0x21422f0c4d305a6)) (q (w 0x134c24384fd0a26 0x103422244d38bc2 0x1b7436d86250dae 0x1b12222c6e10cb6) (w 0x1a4e39985e189e6 0x1a9a428c0770e45 0x26160068011000e 0x271e07e81010cad)))) (q (q (q (w 0x1b624e4c0f90cb5 0x272e3218677019a 0x27360fd87910f2d 0x7ea3a2c7451309) (w 0x4449347d58faa 0x273603989cc930b 0x273e39184f10e29 0x110436b838f0889)) (q (w 0x1cc3cb44458c4a 0x1a2c0de89cc93a3 0x13724e6c75f0c72 0x1f43bc49d3873e) (w 0x24124ebc86f13ab 0x27660fe81f90086 0x13624edc21705d1 0xddc26249dd873e))) (q (q (w 0x8040fc861286ef 0x277e0c781b9041e 0x9ac029877102d9 0x9a413c827b004e) (w 0x278e03e87a293c3 0x23a24f2c07d025d 0x1cc3b948e98af6 0x15ac30149e7842a)) (q (w 0x5a612e816908be 0x97627984f50e65 0x111c22fc4e51131 0x118c27d44f38a1a) (w 0x188437a446788ce 0x20244b844fb905e 0x82c48b456b9002 0x1cd44bb86608c07)))))) (q (q (q (q (q (w 0x215a400c2af055a 0x1cc0964809833e 0x215e039867e905f 0xae244cc4130acd) (w 0x10c0b342b5856a 0x105c20985a88087 0x7e402181fc8573 0x226620b88988087)) (q (w 0x179a48bc1490c59 0x6c0b24977835a 0x112a4f4c1f903f6 0x13261ca84c9065a) (w 0x20a24f5c1950d41 0x102c20b8413071a 0x1ea441888330992 0x16642cd87c9101e))) (q (q (w 0x105e25382e90b2e 0x27a2414c1070f4d 0x12b24f6c5270aaa 0x102c22444ad86c6) (w 0x27c620d866093df 0x27ce15382c31062 0x27d639381010cfd 0x19fc4fbc07d0259)) (q (w 0x27ee23d84fc93f3 0x254a4fec3ed09fd 0x3dc3304953832e 0x8a411186a093ff) (w 0x280621c87268447 0x27ba501c21d0945 0xca42d049ef872e 0xf41df80a50032)))) (q (q (q (w 0x111c224850d06c2 0x47c08e812d0256 0x154429a87a90c1e 0x106c148858b0b0e) (w 0x1a8200cc2b101ee 0x255a01ec2db05ba 0x1ea42678449094a 0x2962cc859b101e)) (q (w 0x1a821b0c40d11c1 0x12bc4a443bf89d6 0x121c1f485028aa3 0x7a428e458b8972) (w 0x162c25d86a08c1f 0xa424abc6ff0e5a 0xe5c2674a0581ee 0x282643184da940f))) (q (q (w 0x221a505c38d0e29 0x142c22584a5070a 0x27ec28184e507b6 0xe92285c7310fe2) (w 0x27ec2588503078e 0x1cb439887f11292 0x1f438a43a58dfe 0x83c10b83a4941b)) (q (w 0x2846138812e941f 0x284e39887f113a5 0x143250ac4a70995 0x13a41cc4a178816) (w 0xd041a989229433 0x1ec03c83189247 0x132c19581be9437 0x76e0ed81df099e))))) (q (q (q (q (w 0x27c2195c79103f5 0x8bc26d4a1d8272 0xe141c784a50c5a 0x21bc224850f0e62) (w 0x166c3d485970f92 0xc042e383e4845f 0x78c0f684a087cb 0x254420b84908b8f)) (q (w 0x16542f481bd094e 0x105e157821705d2 0x136c26e84bd1135 0xe8e1d1894e8923) (w 0x1dd425ec61704f9 0xba43b58595018e 0x8ec11a86a08c2f 0x207403b862d129f))) (q (q (w 0x10f438a4a1f841e 0x2882117c22f1443 0x288610b87ad071a 0x166c3e487a90a15) (w 0x83c285c2e90b2e 0x1b6439a82af0e52 0x1c40dc87f89447 0x92c3b5828f144b)) (q (w 0x67c4838279018e 0xabc17485950b0e 0x289e34986d90e6a 0x82c129893f0f4d) (w 0x83c0cf890712ce 0x24fe34986b9144e 0x1b64157822f05d1 0x1ca421d87270816)))) (q (q (q (w 0x67c301422f8e6a 0x24fc33f822f041e 0x8be35c86930dfe 0x241c13c820b1281) (w 0x1bba49fc19f0c07 0x12cc4a449419446 0x25064a083a49447 0x1e4054839305e1)) (q (w 0x21fc437829100f6 0x4043cb876f0f5a 0x17242c385570816 0xba42cd87a90b2a) (w 0x248a178c2af042e 0x28323d6c353141a 0x1cd415786170872 0xbc439386930db2))) (q (q (w 0x1a7c2458941042e 0x8bc36c87350e52 0x1ca2178c67f0dde 0xe92285c2af0a16) (w 0x1b6439a850b041e 0x1bf4178872f082e 0x1cd439486d90e56 0x1cc2178c6ef045e)) (q (w 0x1c9c20588bd1442 0x1cd411787290876 0x8be37782f10db2 0x1e5c178ca250525) (w 0x18a414843a58202 0x142e4f58966882f 0x2292314c78706dd 0x88e39882230fe2))))))) (q (q (q (q (q (q (w 0x88c37f893f0d25 0x10a44a14223845e 0x146428d84b5134a 0x229427582650902) (w 0x1cb40cf897d12ce 0xdca43fc6930dfe 0x259c0c384eb04ca 0x131c43f819f04f2)) (q (w 0x8bc34986b90446 0xa4c43d83f88447 0xba42ca85870b92 0x1c9c41c8661055a) (w 0x1bfc396841d0852 0xd40db487b880e 0x274c239884b063e 0xd623f819b09ba))) (q (q (w 0x11f623e83a709b9 0x6e428186b70941 0xe6438a82a7143e 0xdba35bc72d0dfe) (w 0x235427486b7067a 0x1cb425787a1126e 0xdbe23d88a50dfe 0x7e40c7826d08dd)) (q (w 0x6f417485950eea 0x12ec01a86a08d6f 0x83c10a89490c5a 0x11ec45286d90d6e) (w 0xd2a01ac72f0d26 0x221c385802b1432 0x21e423686a10976 0xd4156866104da)))) (q (q (q (w 0x1cb423d88a506de 0xd634986d90dfe 0x1ac1bc834d0e29 0x112c18a8385071a) (w 0xf6c38382df066a 0x66c43b84fd08e6 0x91412081830906 0x1ea40fa86ff0e5a)) (q (w 0x85c15382e90b36 0x8bc11180350e62 0x1ae34986ef0e52 0x1e541f880370c59) (w 0x6dc1ed87070672 0x120c0cd887708e6 0x21ec28b40378e52 0x1a8445284eb0902))) (q (q (w 0x166c3d4806b006e 0x1cc410b82a705d2 0x1bbc1178223006a 0x132a01bc6930db2) (w 0xdc25285130c82 0xa9c1748599101e 0x8bc01a8731042e 0x19fa01bc6ef0446)) (q (w 0x1b6441c80f70876 0x1eb433f406b8cc2 0x138c1b087270876 0x204c330806b0522) (w 0x1724399803705ba 0xba42ca85870b6a 0x85c39486d9054e 0x88c37780350e62))))) (q (q (q (q (w 0xf6c43b4037845e 0x101c43886a080d7 0xce628c851d09d6 0xfa40cd891b07e1) (w 0x13f428186a109d2 0x12d42658477114a 0xe3438a8339094a 0x166c052880f0f52)) (q (w 0x1ca437f872d0b32 0xd2e19a84728673 0x1a84240819b10ee 0x146428e84eb10f6) (w 0xfc21a6c6d90d26 0x13a41f4819b0696 0x229427e85030d42 0x20aa1a5c6ff0e5a))) (q (q (w 0xd2c24083150852 0xab4330834d096a 0x1bfc396833905d2 0x20f219cc6930db2) (w 0xd2e240821710d6 0x6e414689970941 0x63c36085c903f2 0x111c23985dd0ba6)) (q (w 0x1c9c28183db066a 0xd2c15686610842 0x1474203887b0902 0x1b6401b8339096e) (w 0xd439882170e52 0xde11186ef045e 0xe3433080fd0691 0x134401e84930952)))) (q (q (q (w 0x11dc24184e10996 0x139c2d886b709ee 0xa3c00d80ab0632 0x254440781f90526) (w 0x16643ba85870bd2 0xa9c174881d0b2a 0x1a4c137869f0dfa 0x1b6439781bd042e)) (q (w 0x1a842758372807b 0x1cc401e826d10f2 0xce63948693006a 0x1fc24981010691) (w 0x13dc29f85b109c2 0xe341cb831909ce 0x134400d80ab0952 0x7e4149828f0996))) (q (q (w 0x161c2f48951101e 0x16542cc84770eea 0x85c174881d0d6e 0x1e5448b4319837a) (w 0x13a41ed833507e2 0x15f43d484fd0a06 0x11bc236818f03f2 0xd439882170e52)) (q (w 0xd2424086ae8693 0x25da1a4c6ff0e5a 0x17dc17584cb0992 0x15f43ba87a90b2a) (w 0x7e40c789668697 0x9b41a484a50696 0xc6415682a90cc2 0xf419c818703aa)))))) (q (q (q (q (q (w 0x85c01b872f037a 0x1bf411180350e62 0x9bc36c869f0e56 0x8bc37787290d26) (w 0x12041f78502806b 0xf6107893e806f 0xe9439342239146 0x1b6421b84330cfe)) (q (w 0x10cc4fa422f8d26 0x161c1174319886e 0x1bfc11185950aae 0x1b6439a82af006a) (w 0x140a117c6930dde 0x1cb423d833987ce 0xd2e01a83498dfe 0x10d418c89f90e29))) (q (q (w 0x228c2ca8557086e 0x1b641a58731042e 0x1ae439a80350dde 0xbc4096422f845e) (w 0x1a4c36c85570b0e 0xbc42ca822285e3 0x1b6415786930dfe 0x6f403e85f48447)) (q (w 0x19fc38a82230d72 0xd421b84350632 0x1bbc36c8735055e 0xba2111c22f0e5e) (w 0xd14411403d807a 0xbc42ca803c845f 0xc6437786930dfe 0x1b6401a84370cfe)))) (q (q (q (w 0x140c274889a807b 0x1cb425c883509fe 0x6544b342f18dfe 0x202428586928697) (w 0x198427584270a3a 0xf415382ad1002 0x88c37786930db2 0x11343d2403d806a)) (q (w 0x221a1a6c5170846 0x1cb41a684e90742 0x13ac4b3434d8dfe 0x7f41538801031e) (w 0xd34398821705d2 0x15742bd86ef0d26 0x1f409685570b2a 0x10dc33f84350e2a))) (q (q (w 0x88c36c80350632 0x91a1a6c03d0d72 0x85c25a84cb106a 0xbc411787310e5e) (w 0x17ac407834d094a 0x1f409685590aba 0x1c9c38a803d0d72 0x10cc21a83190cfe)) (q (w 0x1b6437f872d086e 0xd611180350dde 0x4bc0c780c704f9 0x102c42089d0807b) (w 0x8be25884d68447 0xd9c01f81e100c5 0xa4c28780c90196 0x14dc3e4885b023e))))) (q (q (q (q (w 0x17742ea87890aa6 0x210201fc0f70562 0x1e2c0fd40638816 0x17742ce86c105d2) (w 0x47e0c781f68197 0x31c151827d0372 0x4b409782a701ea 0x1674360878905d2)) (q (w 0x180a123c21503ef 0x266a178c009033a 0xc5c23943198212 0x5b413f434d86fe) (w 0x6340088007001a 0x79c093427f931a 0x1b0a1b0c2cb1336 0x79417143678872))) (q (q (w 0x7fa171c2a1054a 0x31c0dc812f0f22 0x9e413d82a5031e 0xde60f482a286df) (w 0x1cc3d143a183de 0x1b1c1c78366874b 0x1f2427943678c46 0x109e2ab85d30ab2)) (q (w 0x1cc1b684390c5d 0x124e24384dc889b 0x1cf403a84390e3d 0x113430981c90c6a) (w 0x111c1ea88648953 0xf4c30f43d590be 0xdfa258c3d5079e 0x13263c485b507ae)))) (q (q (q (w 0x1fd2270c5dd0ba6 0x138422583d307a2 0xd9c361807509c7 0x13d431183f30872) (w 0x139e27a88f086cf 0x184a279c9950579 0x4ac03980c7120e 0x116227bc0f5025a)) (q (w 0x424285c4f1117e 0x2243e3450f9016 0x6cc1b0898c8a2f 0x13f407680ef04fa) (w 0x1a29fc80709fe 0x49a1b0c19906c2 0x285a2d8c2a30096 0x1dac2cb844d0f92))) (q (q (w 0x81c30986bd05d2 0x6d4243827d018e 0xb2c14b898d0366 0xd840b885b1054e) (w 0x236c18380c10a06 0x94429f84e5134e 0x202c40381490272 0x6cc006892c8bd3)) (q (w 0xb2c07680dd0a06 0xa8413d8279058e 0x201c28785e9054a 0x24f22f5c4e71016) (w 0x6cc28145f58272 0x17ae2f585f48c3f 0x184c2fac0730ed5 0x9f410386bd018e))))))))) (q (q (q (q (q (q (q (q (w 0x26340d981b5090e 0x16c415382cb052e 0x30428183610f82 0x94429f89a711b6) (w 0x52431d880b100e 0x1aca060c1390d1a 0xb1c16580ed0c3e 0x304150827b04f2)) (q (w 0x30627385eb0a1e 0xaec1e984270255 0x13d448f865907aa 0x143e15d865e86c3) (w 0x140a29fc487045d 0x111c43783db0fd6 0x1b1c07c83608bd7 0x157a1b0c6590836))) (q (q (w 0xba413081a90436 0x17542ce87c9109e 0x1744367886f0bba 0x1b2c1b084390d86) (w 0x196415d841b0d22 0x6a606080e509ea 0x140c27283db0c21 0x10ec331421b89fa)) (q (w 0x98649a841b0cae 0x11dc501847b0d9d 0x203c31182bb0436 0x188c1c784490bae) (w 0x19d421e813f0d86 0x6a413084f50cb2 0x7ac4a441a98182 0x6a4369421b83de)))) (q (q (q (w 0xd86278866c8353 0x21f42cb44f58576 0x184647582e907b6 0x1d8a30fc1130a15) (w 0x3b427f46238ba2 0xa8413d826b0c83 0xf4c1ea42e385c6 0x1d0434580f90256)) (q (w 0x13d41b0842709e2 0xf5621c843d1022 0x18e410e87b713dd 0x98427887410c46) (w 0x13d40af81290876 0x2040e387f88cb3 0x184c03e84e08ceb 0x188c33a838d10de))) (q (q (w 0x13c4285868b0e46 0xd82311c13f1016 0x196431186758836 0x1d9a1eac3d509ea) (w 0x6a41ea84f589e2 0x17d2060c7dd0182 0x3043ef41a9842a 0xa8c17682088183)) (q (w 0xbb611c853e8413 0x24cc315838d0c6d 0x3d410486128a7f 0x21d4038836d0952) (w 0x121c4c64209918e 0x17d628184a99226 0x1d8a311c4f10e81 0x13c431c462b89e2))))) (q (q (q (q (w 0xf6c2fa862a8cb3 0x1a46403844713de 0xe5c15386ab05dd 0x12a4272862b0a1a) (w 0x201c28184ff08ee 0x17543e485d7101e 0x78c32344a98d22 0x1abe4c686ab9186)) (q (w 0x236c13e84fd0366 0x1e2427b84a901da 0x188c32c86910bba 0x12a6403815304a2) (w 0x632029c0530019 0x4540b682a1057e 0x140c27f81b300a6 0x9e43e880ed01ba))) (q (q (w 0x202c0a0814b04f6 0x12a427a4691900e 0x139c0a588110d22 0x14fc1ed85f48953) (w 0x14522fac449088e 0x139427f84fd01da 0x6644db82a70a1a 0x202c0a086ab131a)) (q (w 0x24a43094515900e 0x4b4177801506da 0x3d414c84f70226 0x17543c487c90a2a) (w 0x5040a985f50bba 0x94421c88071016 0x5627a814b0cea 0x13fc0d980530a15)))) (q (q (q (w 0x9e43e880ed0a06 0x202c254801504f6 0x5606084e7100e 0x24f2029c0f91085) (w 0x1f7c0608141002a 0x3062418472802b 0x12a609281230541 0x142a27bc3cb134d)) (q (w 0x9f40d9898d0382 0x201c27f84fd01da 0xa8c27384f704aa 0x145600a8123024a) (w 0x13d427383d50fb9 0xffc17143d58a2a 0x541ea84a9085e 0x3b44d843d589ce))) (q (q (w 0x1aac27b84ff100e 0x540a5842f07fe 0x13fa28ac3d509ce 0x9ec15080ed05be) (w 0x139c21783ff0a2a 0x1f7c00a83d50296 0xf1419f83f0802b 0x13721eac4ff09fa)) (q (w 0x10be1cf84870476 0x5f4041831d0705 0x236a28ac0910382 0xf1c4d345f584d2) (w 0x19d623d89fb0a06 0x279235bc28702f1 0x13c449346c3819a 0x634006877e8d8f)))))) (q (q (q (q (q (w 0x48c45582568d97 0x12d403746cf820e 0x2c05f81d1024e 0x2fe28e825703d2) (w 0x746008800d0229 0x9b40e088790d95 0x142c08488890546 0x139c128880b100e)) (q (w 0x63212bc015059e 0x5bc28181e90366 0x1f4c07688ab0a3a 0x9e444584a9053e) (w 0x54167825704f6 0x128212bc4e71016 0x70c25b84a980aa 0x12c225bc43d0872))) (q (q (w 0x1d0420686d381f2 0x10e4278874b0cda 0x95e21e893d04ae 0x1c1e3e982cd0019) (w 0x1b0440a827303f9 0x8544f785dd0b3a 0x17d4281427380e6 0x9cc39887f113f6)) (q (w 0x17d639a86130d8a 0x17744f786750e61 0x85439a85f503ee 0x20522fac61300e6) (w 0x14d42ca812f04ea 0x6e40fd857d0eea 0x85436286cf0546 0x1cc2367c2cf00e6)))) (q (q (q (w 0x14742528957140e 0x7dc30080370852 0x17d416786cf04a2 0x524316821500e6) (w 0x17d637f872d0c26 0x9d4433845f102d 0x1ca420684270256 0x9d633082bb01f2)) (q (w 0x19d439882170c21 0x1cd415d82750d8a 0x198420686ef0cfe 0x10f421c87270e52) (w 0x111c1dc83e488bf 0xe543f485d307ee 0x4ac43485590aae 0x7cc04e80f3018e))) (q (q (w 0x1b428e836b0a2a 0xb341ae839b097e 0x13a435080b1062a 0x1bf407284ff10ee) (w 0x103437f872d0e56 0x10f433f866101f2 0x10e4393825104aa 0x11e42a4406d806e)) (q (w 0x4ac03d807901ae 0x17741d9878903ee 0x1b41ed844710be 0x3e420680e5042e) (w 0x19fc330873304de 0x1a7c21c8727087a 0x253c509406d8dfa 0x1a4c128806d0e62))))) (q (q (q (q (w 0x184c2fa815f08be 0x10f433f84390e4e 0x1b612b87290dde 0x1574239857b023d) (w 0x6e40b7812d063a 0xa7c3e980f5020e 0x1fc42e882a70542 0x85403982730e62)) (q (w 0x19fc37f81490c5a 0x10e4393840b087a 0x1c9c377872904ea 0x27621e867f0872) (w 0xb2c09580f505c5 0x6cc15386a1084e 0x13fc28187d313c2 0x222c06380ed0f4e))) (q (q (w 0x1b14405827b04f2 0x184c39a840b013a 0x19fc21c87270dfe 0x1b412b8729087a) (w 0x140c0d98706813b 0x222c07687a711a6 0x1a4c405827b04f2 0x95c396806d013a)) (q (w 0x18dc257863480db 0x2c60cc8006813b 0x12da08fc2cd1311 0x10340294257859a) (w 0x22ac05f82a080a7 0x23cc21082cf0216 0x160c14f40bf82be 0x14741ff82a084e7)))) (q (q (q (w 0x121c11d84d684eb 0xd763ab898485c7 0xde21b5c2cd111d 0x1f542244379859a) (w 0x147415184070372 0xfde48885dc8773 0x78c27486290921 0xb341bc82a31182)) (q (w 0x1246166898688bf 0x124225bc58b05c5 0x145622f84d787fe 0x22ac46983ef0839) (w 0x160e2d9855c8a93 0x85c1c680a50f1d 0x15c24c88188b17 0x146c28e82fb080a))) (q (q (w 0x23cc21082cf0216 0x16ce27887228933 0x15ba2fac21710e5 0x157440785f50162) (w 0xffc089812d1156 0x1f4405880701ea 0x17d40fb86008163 0x10120fbc07d042e)) (q (w 0x13041b9841f05f6 0x7dc2b781cd00ae 0xa8412880910332 0x202c40380b10546) (w 0x187c1bc40b1894a 0x2c434542fb9016 0x1762058c4f105f6 0x9cc128809104da))))))) (q (q (q (q (q (q (w 0x16cc05884af0976 0x9fa058c613100e 0x13f4076827d0366 0xb34164851309fe) (w 0x240a058c8070162 0x3cc4c680dd0382 0xc5428180390912 0x142a01cc80707d2)) (q (w 0xa8c0628039001e 0x9d41ff841f0796 0x202c24c851d0a32 0xd5c25040399296) (w 0x1344436844a818b 0x166c40787a901e7 0x85c1c682e90b32 0xbee0b6827884ff))) (q (q (w 0x6341e5c007001a 0x9fc31582e3131a 0xe415382cd0b66 0x202c40380b11296) (w 0x57c3ef87dd0c26 0x10fc273880b0932 0x112a01cc06d002a 0x270429f84fb07ee)) (q (w 0x6cc28183db07de 0x2c60c786130362 0x14fc27d83f70891 0x101c216830508be) (w 0xde43ce851d09d2 0xa8c0dc80b1131a 0x2c60c788070c26 0x7f437680770c4d)))) (q (q (q (w 0x17742ce86c105d2 0x270429f84fb0896 0x6cc28183db07de 0xa9c16680910362) (w 0x94440386130162 0x9ec13e87df031e 0x10ec0988133027e 0x5403680390272)) (q (w 0x10b43e1403989ce 0xdba058c3110626 0x42c21f42e380fa 0x17d4218886e860b) (w 0xe34465886e8627 0xde6213812c86df 0xfde3b2840b0e7d 0x10b631d840b0c5d))) (q (q (w 0xaec1c782150f5d 0x1cd431686611022 0x10ec39486ef0e2a 0x85c1b7443182be) (w 0x142e2b085dc8983 0x144e33582bb0ec9 0x158633580f90e7d 0x184643787ab0f1d)) (q (w 0x187e04886cb0549 0x1e2440a8a1103f9 0x18a610a859d0d82 0xd7c209832307c9) (w 0xdf41bf84490896 0xe3c31485bd0bba 0x1b1439a867f0c5a 0x1bf439586ef0e2a))))) (q (q (q (q (w 0x4e41b6803901ca 0xe4394861300da 0xd7e15d87ae8647 0xe403683230861) (w 0x13043f843238c26 0xf9620d850308ee 0xf941ed8a0f11d5 0x1c5433083e58e6a)) (q (w 0xc8c0a487290dde 0xc8e309803900da 0x112205fc0bf087d 0x1984393840d0196) (w 0x2fc09c843b0262 0x18b41c78077042a 0xe403686ef0e2a 0xe439483230c26))) (q (q (w 0x12dc28a86a0817f 0x32e39686ff0a92 0x34c13886c113b1 0x11244eb85dd019e) (w 0x12942c140cf871a 0x101c08d851d025a 0xa0414182e9019e 0xe3403e858b014a)) (q (w 0xc5c47240a5842e 0x7f41bf84d1031e 0x16643ba85b5101e 0x29415382e90b2a) (w 0x32c398838d042e 0x10fc33f866100fa 0x1a7c37787150d8a 0xa92052c6fd0e56)))) (q (q (q (w 0x292067c6cb03a2 0x296394813f0292 0x34e20c84150b51 0x184c19180a5017d) (w 0x1c52052c03900da 0x221205fc03900da 0x91c17185e90bba 0x4e421f867f0216)) (q (w 0x1dc394838f0e6a 0x198450e835e83a3 0xe3c10a81d102be 0x1ca437787350c5a) (w 0x184c052803900da 0x126421f41d1817e 0x63c3eb42478272 0x1c9c13e840d04e3))) (q (q (w 0x57c330843b0266 0xe3c03b8215048e 0x202c39486ef0c5a 0x1b430980bf03a2) (w 0x1bba05fc0a50072 0x184c0a4866107ca 0x14741ff83b883a3 0x7dc10b82a7094a)) (q (w 0x32c398838d04fe 0x10fc33f807d03a2 0x1b439486ef0e2a 0x4fc05280390c26) (w 0x23ec13e4039817e 0x12c2052c5dd00db 0x139c01a40bf8202 0xd9c21f40cb8072)))))) (q (q (q (q (q (w 0xe043b6839883a3 0x13c437241f789d2 0x2942254247806a 0x91a052c3db01da) (w 0x7dc26a42478072 0x18d404e89fb08f6 0x2fa04ec8070c6e 0x1cc22681f7885a)) (q (w 0x7dc317427f8252 0x185c15784f483ef 0x184c13f81f7042a 0x1cc32c41f78872) (w 0x12bc3b1427f8c26 0xcbc20383970a3a 0x18e43cb80bf139a 0x1ab438687550e82))) (q (q (w 0x185c15382a909e2 0x6f404e42818252 0x156412587bb052a 0x3b4080879704f6) (w 0x188410a85db0c5e 0x7dc13f82810d7a 0x32c01c80350c26 0x216a04ec439048e)) (q (w 0x7de213824b0f26 0x155c2c3841710b5 0x9fe15682e90b2a 0x214c39f428181ee) (w 0x184c10782171216 0x10e433182810872 0xa0e1cf88528503 0x2fc156c40d06c1)))) (q (q (q (w 0xd404e81490502 0x27612380cb0072 0x11dc1e988cd0fd5 0x2941978503025e) (w 0x1d64358863b0aea 0x185c15782a90e22 0x2522052c12906da 0x1af401b88530a42)) (q (w 0x216a052c0a5041e 0x155c3d4841b10aa 0x16542cd87250cbe 0x1fec30b82e900fa) (w 0x1c8420d88bc8503 0xde2171c7250cbe 0x19ac3b2891d0836 0x109c2f543238252))) (q (q (w 0x1d9a1afc5570ba6 0x1fec1af866d0836 0xd9e270844a86bf 0x4bc1e98853070a) (w 0x1fec278832306be 0x85c171807d041e 0x184c05281490502 0x4bc1e98366814b)) (q (w 0x1c343aa838f065e 0xaa439186390d5a 0x4a41b6861709e2 0x213416d80908503) (w 0x270424384f90a36 0x176c07683ef04f6 0x1084140820f0d7a 0x4a421f880702be))))) (q (q (q (q (w 0x91c04e80a50c26 0x57e01c80350196 0x4a432f881b04fd 0xa0627887fc84ff) (w 0x9fe13f807d0c2e 0x1d7a171c07d0b65 0x3dc14981bd0aa2 0xc8e2ac87bb0cda)) (q (w 0xc8c09680f70cd9 0x184c31584f10ffa 0x9fc107821705c6 0x274052815f0292) (w 0x32c01c80350c26 0x10f449e409d848e 0x57e23b88cc814b 0x9fe38b80fd0cbd))) (q (q (w 0x1dc30d80fd0c5d 0x161c0fe829104fe 0xa0417485950eea 0x3f410a865881fb) (w 0x9f413d818f0496 0x24f409c843b0266 0x32c123809d014a 0x29601c8613006a)) (q (w 0x274052813f0dd5 0x2961f488d2813b 0xe404e87df0069 0x9ec07685da813b) (w 0x2743ed80348197 0x47c36540398072 0xbdc236409d853e 0x238c28140fd85fa)))) (q (q (q (w 0x4e61ed8443023f 0x91e3a086d30cd9 0x9fe3a0840d0cd9 0xb34140c1c10545) (w 0x20c0d0802c85c7 0x20a2016c03301ba 0x70c24f40338212 0x26344de40838742)) (q (w 0x24406742f7801a 0x44c088869c819f 0xa06165828085fb 0xb2616482cd0c3d) (w 0xc8e3c388ff09b5 0xcbe16e842b1169 0xd7e28181b312cd 0xbea1b3c0910795))) (q (q (w 0x222c0b742fb82e2 0x7fa1bcc29f0fa6 0x1a020ffc28f11a2 0x1c821c0c439087a) (w 0x1a821d0c71f094e 0xb6c1ba42c7858e 0xd8433042dd85ba 0x1c008856e86c3)) (q (w 0x7944b54375801a 0x23543d043b9893e 0x189a1e5c47b095e 0xe141c784db046a) (w 0xee41fe851c87cb 0x12ec1f243ef893a 0x1b2a1f2c38d0dea 0x5439443fd83c6)))))))) (q (q (q (q (q (q (q (w 0x10560a080388827 0x178220bc0f70259 0x974368441989ce 0x3e42cf44218832) (w 0x1f420b4431868a 0x1b8438f86870cd2 0x1a0403e89c48887 0x5ca24cc6db0e2e)) (q (w 0xe224ec2d705a6 0x1ecc450449f89a6 0x7443e244b7881a 0x18da0e8c1530d26) (w 0x10540e844c189a2 0x24413941d18072 0x9d226ac2390466 0x1a2204ec7cf013a))) (q (q (w 0x7f40968275935e 0x1262270c6c10f12 0x11ec2fe44999142 0x1b5c3cc871e89cf) (w 0x18ec3c686368a2b 0x168a290c6250c6a 0xc3418884630752 0x130c46186a08623)) (q (w 0x63400883668753 0x11fc07581b686cf 0x1fb2075c19b0fda 0x201c1b3835f01da) (w 0x108401c82d705a6 0x60c0c382428a93 0x15444b782428aa3 0x101c13889668adf)))) (q (q (q (w 0x184c2b781ed0a3a 0x15241778551041e 0x5041b6849f0a7e 0x184c210803902a6) (w 0x1526442851c84e3 0x15be2be81ed0f52 0x19a4221841b084d 0x7bc4a445758ec2)) (q (w 0x32c261826506ce 0xe421082ef0d2a 0xac42ba44c384e2 0x15d637087610cd2) (w 0x32c2c1c26913f5 0x8cc11c831106ce 0xe421081530986 0x1f433b44c384e2))) (q (q (w 0xe34419458b8dae 0xe22d1c81b123a 0x1e3434445e182a6 0x9f22f4c6770d1a) (w 0x6f40ff45eb8362 0x15742bd85590f76 0x1b5c27186d883ff 0x185e063812f03fe)) (q (w 0x1b8a2c4c1bd0b11 0x63c2c4861f921e 0x185c13d827d0496 0x18861b6853f04ea) (w 0x1dd437389b30dc5 0x92c0c781fd0b12 0x17a430b827b04fa 0x16261b6853f0c42))))) (q (q (q (q (w 0x145430bc4a30dc5 0x203c2bd84770f32 0x3b4097855d0a06 0x83c2f48521018e) (w 0xdb42c482a705de 0x10840a581410aea 0x130c2f0853f0072 0x19ba28ac61304e2)) (q (w 0x25409685a30232 0x1dd42a285350bee 0x9f40c781fd0afa 0x83c29085e90a2a) (w 0x15d42c482a705de 0x14fc0a5814106da 0x184c13884c30bc2 0x9ca08cc0390842))) (q (q (w 0x1f3c11984d504a2 0xea2138c2c5128e 0xea61778015057e 0x8e44c6898306cd) (w 0x9c418883a90466 0x46401c842102a6 0x44c17189b68623 0x5043e780dd1206)) (q (w 0xb8e40582c506f2 0x1bfc4d184e30df5 0x14fc405843f05c6 0xea60a9814106da) (w 0x101c33e886f0d11 0x1ea407a8607025a 0x15f435581ed0a6a 0x63c0d881fd131a)))) (q (q (q (w 0xdb41d4827b04fa 0x1f3c10781530282 0x108430982c5128e 0xea618881190072) (w 0x1c54261c41b13ad 0x1cc426ac7350cc2 0x1d3c4d844e3818e 0x86431989b08a2b)) (q (w 0x27cc39a45218e62 0x7f42bc87c90e62 0x9f40c785150a42 0xbbc00a89bb09c6) (w 0x52c0a9836d1186 0x138e271867e8a2b 0x112409682610d19 0x1aac29a87a901ea))) (q (q (w 0x6c40fe82430afa 0x54271827d031e 0x14fc1b68515041e 0xc441d4814102a6) (w 0x108430981190296 0x23643cc41198072 0x15740ff857b054e 0x199434c868283ff)) (q (w 0x7fc188c14b0282 0x7fe0a9863100ee 0x7fc36e82710825 0x9c63a380390c26) (w 0x1d1c01c81ff0db9 0x46430984210e32 0xe44a3841283ff 0x7b41ff86068753)))))) (q (q (q (q (q (w 0x9f40d887450d56 0x1cdc394801505c6 0x54c31885510862 0x50433286830752) (w 0x9c43a481ff0296 0x46438287190e8e 0xee208cc0390842 0x119436541ff88ca)) (q (w 0x9c60b983b901f6 0x204a06ac0d50985 0x128a171c4b30646 0x126432d43238432) (w 0xac4126874a8753 0x1b7436484d30e9a 0x11dc266424d8cca 0xc5c25084a508e6))) (q (q (w 0x1fbc1a081b9031e 0x25d42cf81fb03fa 0x15ec12687490d76 0x15642ae87bb101e) (w 0x18c4341831101ee 0x74438c86dd0cca 0x52c0a9814106da 0x93601c86130232)) (q (w 0x1a841ffc6ff05d9 0x230c00a82ef057e 0x17a209c9470d2a 0x2540c8801d014e) (w 0x151c0fe812d025e 0x11242ee86c10f12 0x1ca412d841b071e 0x18b434f86fd0e56)))) (q (q (q (w 0x198439a86c50e2a 0x134c00a867f0d42 0x8cc0a0836d041e 0x52c0a984130472) (w 0x17e01c8613049a 0x1a843a980d50ccd 0x1d1435980fb0d96 0x26ec36689bf02e6)) (q (w 0x35616282bf0582 0x70c2e3840300a9 0xbbc0a982431122 0x4640a5814101aa) (w 0x17c12680390c26 0x64620a843e81ab 0x60c12dc1b51371 0x3c40c781b68827))) (q (q (w 0x11dc360850303fa 0x864224836f0bba 0x1cd438a862d0836 0x104c00a87310cc2) (w 0x54c0a5853f06da 0x6de20d886e81e3 0x184c3f182c501e1 0x35420a824d00be)) (q (w 0x23a42ae405f8072 0x1a0c3948209115a 0x10fc1f981d10d92 0xdb402f82ef041e) (w 0x3540c1841502a6 0x122c01c8613049a 0xb8c1b3405f8232 0x7fc04840d58d2a))))) (q (q (q (q (w 0x99406a81eb02e6 0x46402f81530196 0x1e8c37540cb8072 0xfbc232836681ab) (w 0x3c616b82d3093a 0x9ac132864104f5 0xdf43f382f483a3 0x14fc33e868d0d12)) (q (w 0x3640b641ff82a6 0x9ec13c888b02db 0x9f44e189028413 0x189407b861a849b) (w 0x1b5a171c91d0432 0x16f43dd837d0522 0xdb409684e10ab2 0xb8c3d8837c8523))) (q (q (w 0x9340c782911036 0xbe40ff82090496 0x79440980c50682 0x14fc0e8827103de) (w 0xdb40a580cb054e 0x10fc078861302a6 0xe408c805f0282 0x7f423b85fc81e3)) (q (w 0x203c2bd831709a2 0xc4407b855d0fde 0x18c433286bb12ea 0x1c6436e86830e92) (w 0xdb40a580cb01e2 0x184c01c814102a6 0x31c0c780d48197 0xbbc107827b04f2)))) (q (q (q (w 0x32c309815306da 0x35601c805f0282 0x242078c9ff0db1 0x8cc06a88070b06) (w 0x35601c80cb05de 0x112c1be81390e41 0x54c1b6853f0892 0x18c20e8c7a90b76)) (q (w 0x74438c86dd0622 0x15f43ba85350bee 0x824126818f03fa 0x171c062834105f2) (w 0x35412181e303da 0x54c107836d0322 0x504065814b05de 0xe402f81190c26))) (q (q (w 0xc34231802a8197 0xb041b38173031a 0x278c22b40d5857e 0x31c0c782fd0d1e) (w 0x9e444582a10fa6 0x1f3c00a419184f6 0x746128898d0d42 0x74444884030b8d)) (q (w 0xbbc107843f0322 0x32c405814101aa 0x32e01c805f0232 0x35617c835702f5) (w 0x7460cd818312cd 0x3aa0f2c0cb00be 0xddc02c40eb8472 0x5ec08981cd018a))))))) (q (q (q (q (q (q (w 0x60416280eb111a 0x664405843f01aa 0x9f4076850280b3 0xbbc062c1b50362) (w 0x50404781e500b2 0x46402f80cb02a6 0x271c2c640598072 0xe0434386770cae)) (q (w 0x17e21e868d087a 0x1cc41cb8073096d 0x18b4330867f0e4e 0x32e0a98015011f) (w 0xbbc0a5801505c1 0xb5c169836681ab 0x24f427882468233 0x2fc4e484b08283))) (q (q (w 0x14742038140817f 0x10f40a580b10232 0x127c177824303da 0x52c058811902a6) (w 0xe421080590872 0x23e04786b88283 0x10f424f81530282 0x16421c80390296)) (q (w 0x50407584208283 0x10f437540eb8072 0x66615680be82f7 0x11343ca87771389) (w 0x66436d873f0c5e 0x6660c1835f07b6 0x52c0cc80c5128d 0x10f421c817b02a6)))) (q (q (q (w 0x3ac01c84210282 0x3ac047861300b2 0x16421e843902a6 0x23e3f080390296) (w 0x109a075c17b00b1 0x18b436c89d10562 0x54c05f86610e6a 0xac421389c48283)) (q (w 0x1b6c3318743089a 0x10f40a984390282 0x244c4c686908283 0x10e40a588070282) (w 0x10840a5881101d6 0x16421c808f0072 0x6415881f68283 0x1c2433586e302f7))) (q (q (w 0x6663b286a90ea2 0x1ce4351870102f5 0x79636d86630e86 0x1bf4395817b0db1) (w 0x2fc33087350d3e 0x52c40880eb03ca 0x10e404780390842 0x10f40a580cb00b2)) (q (w 0xe402c8439011e 0xffc06540eb8282 0x31417780d505c2 0x52c0c281810306) (w 0xe4210843901d6 0x31602c843d011e 0x1d2a00ac0150db9 0x1eec3f487c909be))))) (q (q (q (q (w 0x54c4e886308197 0x1ca400a80cb0ab2 0x1cdc3a6814b0cca 0x184c06286830872) (w 0xe402c843d011e 0x13ac1ea851a802b 0x1de202cc2db0073 0x1d8c31c879500e6)) (q (w 0x3ca047c3e109e2 0x15742ab880f0ba6 0x1cc40398397025e 0x1a82047c08f0c5a) (w 0x1cc1cb81fd0ade 0x18b4398818f0336 0x23c06380cd04fa 0x13c4329408f841e))) (q (q (w 0x23c065c64b018b 0x134c1778059029a 0xb6422081f5002a 0x3400386a480b3) (w 0x164375408f8022 0xb4c0cd896680b3 0xd9a06ac119058a 0x56c11b82310072)) (q (w 0xe622080d505de 0xe206ac7ed0231 0x110405881f5002a 0x1f4c4c0827a81d7) (w 0xbbc0ad899d0542 0x10e402c80ea81e7 0xbbc11e815a80b3 0x4663a9837481d7)))) (q (q (q (w 0x1df202cc0590fb9 0x21620a0c6c3071a 0x190c03e838d01ee 0x5ee31e86510c92) (w 0x6420fbc0f113ed 0x83c4ce827b0ee2 0x259401c419185de 0xe622081f5002a)) (q (w 0x2082047c73b011d 0xcbc0a684bb0466 0x826091851c83ff 0x1b043c4803d03f9) (w 0x7b429f8548807b 0xb6422081ff046f 0x7d4269824283ff 0xbbc0a685dd03fe))) (q (q (w 0x21ac22541ff85b2 0x7fc11c81b50a7e 0x83c1b6803d0bba 0xe416c82ef029a) (w 0x1b0c37740398dd6 0x1774123c78903ff 0x112c1f086ee849b 0x20b2126c3e5049a)) (q (w 0x1bb2138c385071a 0xe433c8645049a 0x11040fa801500b2 0x101c275851a849b) (w 0xf6c4694291888e 0x7fc2ab85d30522 0x19e432286ed05b6 0x7d400a80590072)))))) (q (q (q (w 0x11fc13841ff8882 0xe3c37a86270476 0x1ac376844b071a 0x7fc34b82470bba) (w 0x19e432286ed049a 0x7d400a80590072 0x16401c815d0882 0xe622081f5002a)) (q (w 0xbbc099820f0979 0x177436082d700b3 0x1a8400886c683ff 0x91e32c862c8023) (w 0x440ff814300ee 0x10ec220813d0162 0x134c11b82ee8023 0x2c621e82d70286))) (w 0x112c1c684d30231 0x2c430486a107c2 0x11040fa80150022 0x8c43d139e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3874194599633979097127),(1,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,626455997301517896236906848303),(10,15033811097),(12,2535548817783202240660741470543901),(18,12282093703),(21,1044959372189958338),(22,932345738448478343),(25,842259452384034902),(26,12886425686),(27,1646745),(28,9334876746896770596911),(30,15975704552955713937422),(31,58654720843010786032086032033536745488),(33,747805852612901954708832616486),(41,3579078226246335963158),(42,65893947393870761792094364),(44,91281020670894300507529230),(47,5111746638627380561279510309625886),(49,1292601819042373720),(53,1384537),(54,15975704609030874193934),(65,1058470169796780186),(71,981883686357368922),(72,1026919683100868776),(78,76472638611309126447677608),(82,9335079434175280226457),(91,103366643761299),(92,134704335896755),(93,1032498818955813392054854328346),(94,85837127803408787347546131),(95,56220806433131001501376543),(96,13288939686),(98,10201260056),(101,1245208),(103,564566551271195428713596698780),(105,123314123386407213708361757),(106,9335079428127630745750),(117,72846045642424522435166360),(120,837755298369495067),(121,37887541679421515087973716577003733144),(125,9298240006267967209642),(126,1900739),(140,1080962878159519856),(143,1657443417712099376),(156,13577312598340678656048),(160,279803768576640410459014684697),(175,8596691698438763839505),(178,1324087979945549830),(179,10994736881380184383498),(180,4317051569788667977746),(181,23757471843),(182,58639654511825753214107782),(183,873792345753075846),(184,873796743799586950),(185,124806650757288),(188,14905419600110310195234),(189,39881018510486676760595073695687630872),(190,873793445264703622),(191,873797843311214726),(198,107214464712872),(200,37887440237662935886772470244242079889),(201,1468216364308684806),(204,5111761487560880752401014254698527),(212,2398346971400487747601),(219,12987070839973862826013),(223,197919140020264),(231,837765199746654346),(232,12483748009),(233,1053944578930204810),(237,13578424996242584346664),(242,5111707018199152195660672020463647),(251,86445058993850232116469791),(260,1139540460714565787),(261,96768768655499),(264,117269494144196338226946082),(269,16174784685),(273,309514329630174494103362068497),(279,76171219011325636906451116),(290,1080969475564880016),(291,1179664),(295,1058442130840871051),(297,100617462005907),(299,9335110961021469434012),(300,102266662445202),(301,138550546145449),(302,55),(304,9297861643417470869534),(310,1917155),(313,8633923006042299809964),(314,8855148803289835233310),(319,981870488324939869),(320,842268248611438731),(321,132505044123793),(334,846779546565165203),(346,123617277192009961460531234),(348,123315045737123898500644930),(355,6973711527561804357718),(356,9335079425928473149594),(366,9334903783892463099962),(367,16443482301),(374,76171218993292546632155305),(376,100617126535303),(377,262473514573395310948597170186),(379,626466575550026989830371754123),(381,873798942822842502),(384,14499591248083033849922),(386,8265069189360059130011),(393,34156139337732942140547119),(396,68915671624569631903293579),(399,113263121064070),(401,13577312602188029485073),(405,1292559484488859662),(407,139101979648157),(411,124258639724678),(412,8892389116999087431874),(414,1712329),(420,132506923573334),(421,837770148085883049),(422,12323469967616364896270),(428,981897982156300426),(429,1053955576194228362),(430,98967590600818),(432,1277980),(434,100617059377302),(435,1026921332435419304),(436,981899631557959818),(437,1139539910891774106),(438,927828394320977935),(439,4169432588352093806640),(441,9335151511563211866284),(443,1135039063398908045),(444,7158183480145871257746),(448,13892272158),(460,8892357580805304344770),(462,76473450479740094625972418),(464,8855491110951476633678),(465,8892357580805304238225),(466,1771099121151404851217),(468,47524322924691855586525997143945371662),(469,1080987070167130256),(474,1053944579265749130),(476,8707921672960839467182),(479,1139545407443238998),(481,138554908500148),(485,9335151512113035116738),(490,134155452784792),(491,1288077326948753422),(499,72846451646456524242100418),(500,1026940025743884441),(507,9298239996914467348573),(510,1026919682966642856),(512,547230857286301562250231775387),(523,1288061931101593614),(524,1491059),(526,9335079443522806939842),(528,182),(529,9335079445721964413122),(531,1292601819042381884),(532,9335079443521531822237),(534,9298140877039728304144),(535,132505044066449),(545,708172432232581287819933990959),(546,38884340952089902338810253204984905775),(550,5829819695119737282575),(554,15089733908562725388294),(556,80273610948722),(559,76473450448196203523186842),(563,1876184),(572,14499438098204019736582),(574,132504641470609),(578,16175005897),(583,13355929156955920621615),(584,1139543211641364653),(585,132505111232681),(593,13577312602188029493265),(596,584378730978229044899457777820),(598,2515288693821595332952751874785324),(608,111230030490276790972842000),(610,1135039063399170220),(612,130881457375745645599776782),(617,16980517057),(618,5111677298568682889535607944765462),(619,9335137989216303423643),(623,940939013525403965817992208413),(625,5111761493604587513291915127341103),(627,16174858279),(631,138554908508340),(633,2515266397298923014271456770277404),(634,16912449623),(635,9298262516566905512115),(637,8855301942176215605295),(644,37783212016548400826384464),(645,194073935994894),(647,7600761188634916823101),(649,9298239962829606625341),(651,932341341543014539),(657,14351864145614343323654),(658,7969556451925602828336),(659,14315123789751604543522),(660,14499591230488700059682),(661,14647165183078376472610),(662,14794739135668052885538),(663,3416349),(664,15089887040847405711394),(665,3023169),(666,3514655),(667,3547451),(669,76171182131347188388020378),(670,3318029),(671,1080977169931051089),(672,3318031),(673,3481873),(674,3514641),(675,3547409),(678,3547417),(680,1080963428250927248),(681,3547421),(682,3186983),(683,3383583),(687,247605237042488134778759692312),(688,8855419025868774957083),(689,3186987),(690,3318087),(691,14942313105852063088706),(692,11031603362225638146114),(693,7158178974346750845087),(694,846779546028261515),(697,11585118278274758623261),(699,1445681871819456550),(701,3481903),(703,34155991687194967395319822),(704,2312358119223893354409706884513798),(705,16174719155),(707,3383611),(709,7600896314764337471503),(713,12282150951),(718,3547457),(719,4169319985712931749905),(720,2028448957264014187361744988487686),(722,1058448728514674830),(723,626470204061682465020520759490),(724,15052993570294320398402),(726,37783101295536166142435376),(727,4169450602750334599185),(728,66497856896835771717288075),(729,13825138766),(730,3383631),(732,3481935),(735,3383639),(736,3449175),(739,129206173704365),(740,3383643),(741,2842911),(744,8891893646813913686076),(748,132506319249577),(749,1974488),(755,31737992437986521172475938),(757,100617193595030),(762,111225344855148633803726895),(764,119310837670022),(765,4169432588352093814832),(769,873798944836411558),(770,10551947485558790660121),(772,810742502202212376),(773,12282151047),(774,1445724207648047164),(775,1139531664621674667),(776,34155733486838174628380719),(777,1425454),(779,911196411325873973292039536657),(783,8855274904080005603375),(785,14630469719),(789,16107044951),(803,869297544030929050),(812,9664389136),(824,31737992492042912719716392),(825,454667425350373421740721181635997675683870),(826,1135039609799368883),(839,783706608773414958),(841,1491030),(842,16175112368),(848,98967590600790),(851,1008886590141939808),(853,106115422855322),(855,68915893003520062491263130),(857,1135006073687965820),(858,1026942225639678146),(859,1000285777286411091199117246489),(862,1080959577744744497),(864,3547439),(865,10551929466763308425241),(869,1026919682631098536),(874,10604142622),(879,103916131229846),(885,1294366),(889,102816283992218),(948,13429788191944845393964),(949,2398346971950243561486),(951,1288079525166702614),(952,846779546229465235),(953,2398328957551734079502),(954,3383599),(956,194065882857486),(957,3579064711049407283214),(958,157786428866640),(960,3579064711049407315990),(961,29319808829436924258410518),(962,15839617219),(964,3547423),(967,1441214007528063023),(969,12282380311),(970,1585329197751664657),(971,1288079525166702606),(972,11142315338119512449038),(973,8892199937224012447774),(975,4611978784841981575194),(977,1771099121151404851214),(979,80273610948694),(980,3514721),(986,3121473),(988,3579082731499056414794),(990,2580767),(991,3121499),(993,16980418780),(996,3416445),(997,8412584596255769239727),(998,14315123807345938333762),(999,16980418748),(1000,106115422896301),(1001,103366643826827),(1004,1062978718233223343),(1006,1572928),(1008,1835104),(1010,111230030526305587991805976),(1012,3416411),(1016,15637282902),(1017,127556637876399),(1019,103916131229862),(1020,100617059385486),(1022,837755300248821821),(1023,1597606),(1025,869295345141883022),(1026,869297544702107818),(1027,229),(1029,102816619372691),(1030,132505715417264),(1031,3481969),(1032,1135030266030686301),(1033,129206173802669),(1037,7600896314770914394139),(1038,2398346971951317467150),(1039,129207784136843),(1042,139102986403949),(1043,132506990543049),(1047,1288055334031802385),(1048,14020088508102268911676),(1050,1026944424662892738),(1051,8670960626972128403595),(1053,1504313881341321230),(1054,3579082729848245289008),(1055,1585320401323089945),(1058,1288077324264357913),(1059,3394610777814538117142),(1060,1139516821147566234),(1064,927804198555361295),(1065,16174940336),(1067,711616023278788623),(1069,1288061931101593622),(1070,12765709902292852490266),(1072,29319808829428677921341469),(1073,193528073035868),(1077,1900633),(1079,1585329197751697487),(1083,1769641),(1084,15168102569),(1088,1974361),(1089,1999073),(1091,16175169744),(1093,12282380423),(1094,1135039063264878779),(1096,1058452027854921882),(1097,1135039612953690313),(1098,8302012201159990853766),(1099,12282224775),(1100,122408351372412926619615298),(1102,15168299209),(1103,1085491769574539458),(1104,1288079523287638030),(1105,1441220604597854256),(1106,16980443317),(1107,10883876259756947619846),(1108,1139539913106481325),(1109,139102986395829),(1111,842273747780214938),(1112,6973162020229423120398),(1113,1139539913106366621),(1114,1139531665762648237),(1115,37782510941183410327478320),(1116,119310837670039),(1117,132506990280785),(1121,106115422879917),(1122,8265136760399987286172),(1124,1999017),(1126,4169432588351825117201),(1127,1288077324264349710),(1129,16980312245),(1131,596757225045801650684908077250),(1133,138554908549300),(1134,16912908457),(1135,4169432588351825379376),(1136,12765561280206010277917),(1139,846779546028163211),(1142,119310502117542),(1143,1058448728715903115),(1146,1139513521471725722),(1147,1058449279075868826),(1148,1139544860908757171),(1150,911194900759269116913597939760),(1152,9298023808193931911324),(1153,873796744135131270),(1154,16616688737389691836617105506075492358),(1155,12282355862),(1156,7158124910807975280774),(1158,76473561110659443088392348),(1161,132504104689837),(1162,824246153117778006),(1164,16175087782),(1165,119310904795302),(1166,8855274911783164182555),(1168,12322934001327489499150),(1170,797233348962942992),(1173,564559297937638673671957897362),(1175,846779545692659851),(1176,810742502202261534),(1178,1134992874514653275),(1180,1585320401054588945),(1181,8633787863964255625246),(1182,10603913246),(1183,106664910258351),(1186,8265100726655300206736),(1187,139101174456496),(1188,16175169712),(1190,12765628834750780792858),(1193,15168037033),(1194,1769673),(1196,1049464071731642562),(1197,15680241426590918377489),(1198,927825092632322126),(1199,134702456807590),(1200,1008889887065841751),(1201,139101174358189),(1202,15369765016),(1203,102266863780006),(1204,9335115473968959127704),(1205,8707921672960638042284),(1206,15705374918),(1208,7158160955549053763722),(1209,15570804917),(1210,8265069165717538734161),(1212,7158160950600714502278),(1213,127555631227030),(1214,12282380463),(1215,15033327712),(1217,70729281732942006387622062),(1221,72543851081002966320513192),(1222,8412557571359201657000),(1223,564559297457987292910505246854),(1224,106115422871725),(1225,927820695726858321),(1228,106115489980585),(1229,68915671624569631903293594),(1230,68915893003520062491336849),(1231,8412557571358731862166),(1232,1062974320186712239),(1235,9298262511619103187123),(1236,824254950485901447),(1237,851276548451647627),(1238,9298240006267967250602),(1240,1026923531660001430),(1242,1017926777765699718),(1244,16913334452),(1245,869298644481982494),(1246,1139513522210095258),(1247,927840490828922958),(1251,711654509138894875),(1253,837756402310529047),(1255,1687630),(1256,10551947470166701629457),(1257,1085495067438088337),(1258,1589814102325452822),(1261,1441214007528095791),(1262,8892393620597305114769),(1263,166038135464103),(1264,1103488573884522677),(1265,2914801762269296582678),(1266,1288072927291629590),(1267,2398328957001978265617),(1268,91284746309640615218200616),(1270,50180385215554181418736295569766285346),(1271,12987070839973862924305),(1272,702630267856855126),(1277,1999089),(1278,16376406169),(1280,13892272214),(1281,13577312602188029632529),(1282,11584825526706189361181),(1284,12987593325155904659548),(1285,927803652155555921),(1290,13577366650333239771184),(1293,122406174417886809864421391),(1297,132506923172013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2067853,get4 s2067853 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2067853 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbbc0a184d30aa1 0x460fa801105a6 0x2c617781330bd5 0x2c40c2813301a9) (w 0x4601c87dd0022 0x189201cc9d10c59 0xea206ac12f00e6 0x1a320ffc6770b16)) (q (w 0x19fa11bc6550d86 0x1cd20fbc71503ee 0x28040fb424d93e2 0x111c2ee878903ef) (w 0x206c4224271849a 0x1b0c31e42918c92 0x8dc20d8261055b 0xb6622081f5002a))) (q (q (w 0xb6e32f841b0e49 0x4044e888450c31 0xbd6039812e85c7 0x35617189cb01a9) (w 0xe636c80390cfd 0xe601c80d51279 0x7d400a85dd0f12 0x176c39840d58882)) (q (w 0x88c4f782e387b6 0x1b6433f87350c5a 0x111c20584f48447 0x19544f7861885fb) (w 0xf6c1f085db0ca2 0x5406a822305fa 0x19fa06ac44103ea 0x11344674223807a)))) (q (q (q (w 0x139a17ec64d0e4e 0xdfc12181fd062e 0x19cc33e838f03da 0x7d41b6803d0c3a) (w 0xe02188c6c1041e 0x16d4188843905fa 0x542ee85d30f12 0x18b217ec44103ea)) (q (w 0xb8a188c715071e 0x180422584490272 0xdb410782230622 0x16cc1c786588273) (w 0x14fc3f242238896 0xf8443585db08ee 0xf4300822307b6 0x83c22081f5002a))) (q (q (w 0x19f41f089388447 0x4e4111863f0c3a 0x11040fa801506da 0xbbc0a680d505fa) (w 0x88e31187268273 0x53406a81390872 0x1d9420d866a81ab 0x5ec16d81410273)) (q (w 0xf840624141888e 0x11040fa80150282 0x1a24130886e818b 0x19aa0bdc68d0cfa) (w 0x247437181190176 0x1c5443785590eca 0x5ec062824d03ee 0x204441f8726818b))))) (q (q (q (q (w 0x5406284390c9a 0xa42062c44103ea 0x24f43c4803d00fa 0x83c22081f5002a) (w 0x79640881e48233 0x7dc08c84390702 0x110406285dd0f12 0xac4213876e818b)) (q (w 0x278c2c5865f0e4a 0x46649a817b0f46 0xb8e05f83e10c7d 0xb8c36c88470cfd) (w 0x31c08c83830682 0x9e413d818f08d6 0x140c27f836704d2 0x5422383db08ce))) (q (q (w 0x46649a844103ea 0x198407880bb0d41 0x24d405f86d90e6a 0x24c44e380ba85fb) (w 0xbf434686770cae 0x31449a81190baa 0x56c118809b013e 0xbbc10780d501d6)) (q (w 0x26e22081f5002a 0x10e4216879507ed 0x27e22584470a7e 0x1a2433984a50b5d) (w 0x7d41b6803d0c3a 0xa423940bb8d82 0x9f413c80b501c6 0x26c17781b1036a)))) (q (q (q (w 0x26e22081f5002a 0xd9c4df838f0c65 0x110421f810b115e 0x314440844a818b) (w 0xc1435540c58466 0x540ad80c50486 0x1d4a062c44103ea 0x204416d8191071a)) (q (w 0x534220844b088e 0x3ca06ac2ef047a 0xf6c23380eb8322 0x54062814d01aa) (w 0xbbc04d844103ea 0x22bc0838378818b 0x8cc04780d5931a 0x3cc1f0814d013e))) (q (q (w 0x1cec381864d0e4e 0x1aca047c2ef0882 0x3563ad871301aa 0x3542058881088d) (w 0x1cd206ac2ef0466 0x1baa08cc65507c2 0x173c3c481918256 0xd0408c823190ba)) (q (w 0xc7413e8383018e 0xeac0b881a1004a 0x42427f84ef060e 0x1aac1ed825501ea) (w 0x1544121809f0fa2 0x23c177815b01aa 0x5404d80c50872 0x3ca047c44103ea)))))) (q (q (q (q (q (w 0x10e4047814d100e 0x11040fa8015018a 0x22bc1b3408f8136 0x10fc342810b0d56) (w 0x541b6815b007a 0x5407540c583ea 0x1f401e40d5829a 0x7d406a86850e3a)) (q (w 0x10fa01ec2ef041e 0xf406240d587e6 0x4ba01ec2ef041e 0x3cc066814d089a) (w 0xe0439d864d0e4e 0x31621c81f5002a 0x41c13d888b01c5 0xbd2075c8af04a2))) (q (q (w 0x18243198107819a 0x8cc35083670f36 0x21140398618847b 0x20bc33f42f5825a) (w 0xbd449e42fd8c5a 0x90c35580f505fa 0x540ad80eb047a 0x1cb2075c44103ea)) (q (w 0x1a1432786670c0a 0x314075814d01e6 0x54177803d0872 0xf63c4844103ea) (w 0x1f432480cd0e29 0x1772062c12d0256 0xf604d808f007a 0xf40c1825b05dd)))) (q (q (q (w 0x10144b5835a807b 0xf0400580b3098a 0x10fc07183d5061e 0x11a44fd848107e2) (w 0x9ec44584ff09fa 0x61c132826b0fee 0x257416d8446811f 0x112c45d81408137)) (q (w 0x11040fa801504e2 0x18f40db86508167 0x1cc4126886e81d7 0x3ae08c80eb07c2) (w 0x11241bf83d10499 0x1f407584db070a 0x11040fa80150136 0x50622081e481e7))) (q (q (w 0x136c0fb82d910c5 0x26c2de80eb0f12 0x7d400a80b301e6 0x98450440b38882) (w 0x2ce059868d02f6 0x1b0c31e80f70c85 0x7dc49e80c50522 0x5405985dd0f12)) (q (w 0x7ac16a844103ea 0x1152059c03d03de 0x16a403c807b0152 0xf8c3cb801910b6) (w 0x1be436b865f084e 0x1c9438d86490d36 0x5ec0cc886f0726 0x11241c2832909b6))))) (q (q (q (q (w 0x11040fa8015088e 0x204c2214019926a 0xa4c1fc81bd0682 0x14dc2e481ff138e) (w 0x642ee85d30f12 0x7bc05983f3126a 0x23c1b382d503d6 0x11040fa8015100e)) (q (w 0xe0200cc03d054e 0x1a22047c4390282 0xd84047805300be 0x27ec1ed846901f6) (w 0x110440884ff09fa 0x38c00581cf0872 0x1fdc13d888b018e 0x61c168826504d6))) (q (q (w 0xf422081f5002a 0x39c08e405f8032 0x1984078876f0153 0x54171864b0db2) (w 0x19fa059c44103ea 0x2cc062c63f07c2 0x139428686150aa6 0xf6c08c84ff084e)) (q (w 0x11040fa8015088e 0x1982059c03d054e 0x1a7c37e86d9007e 0x5405f864b0e6a) (w 0x5a201fc44103ea 0x23842b980bd077a 0x19dc32b850d09be 0x1f2401f868d0c7e)))) (q (q (q (w 0x17542a985370b92 0x24c05985dd0ba6 0xb54408808f02b6 0x54137880706ce) (w 0xf4153844103ea 0x6602f80190872 0xb0401fc80706cd 0x6601e8019057e)) (q (w 0xe1402fc2390925 0x26e2047c44b013e 0x4bc063827d0366 0x24e0a6836d0306) (w 0x19ec17682750175 0x174c3c485b50126 0x6140c0808f0bba 0x640a6803d0586))) (q (q (w 0x101441d895c8127 0x18bc191873e8167 0x203c2dc80b30e2e 0x14fc22081f5002a) (w 0x157409780c48167 0x48406380b90166 0x121c13e8279024a 0x13fc28184770366)) (q (w 0x7d400a809307b6 0xdb401e82c30882 0x110406a8019029a 0x3343bc809e8127) (w 0x193439382ed07c2 0x541c0844d0e06 0x6140c0844103ea 0x102c213409f8872))))))) (q (q (q (q (q (q (w 0x155c2e9808f0232 0x7d400a809f0072 0xb0c0a680930882 0xe600c803d054e) (w 0xe341c2805f0271 0x17e04d84470896 0x23e12682d905b5 0x24e39a82370e49)) (q (w 0x26e28684e51191 0x1e243e4808f0126 0x5402f85dd0baa 0x6401c82a703ea) (w 0x9f202fc03d0882 0x121c075807d0a16 0x17c435895d0366 0xb844dd81f5002a))) (q (q (w 0x640c081830072 0x26a02fc03d0882 0xf8422385d50f92 0x543a1864d0e4e) (w 0x23e220881103ea 0x195439a86050cdd 0x17543c487c90136 0x23c03584470bba)) (q (w 0x5402f84391022 0xb844dd82a703ea 0x640c081830072 0x4f400cc03d0882) (w 0x143427289fa8073 0x198c3a182b1007b 0x111c2ea87c90db6 0xd9a02fc4411022)))) (q (q (q (w 0x4cc119827b0b06 0xf2035c80705de 0xec43b3403d854e 0x1b9c39a866f11c2) (w 0x1f2402f806b007a 0x111c2e985d50b92 0x10ec22080391022 0x9ea01ec8810032)) (q (w 0xf4489898d0266 0x18ba01ec019100e 0x19a202fc71700ee 0x11140de87610ae6) (w 0x23e23489b880d7 0x7e402f806b135a 0x15440c789df0496 0x50c107827d04f6))) (q (q (w 0x7d417780590266 0x7f2049c43d0876 0x1cfc317805f0432 0x1114035828e80bf) (w 0x6409986de80d7 0x17c125806a8137 0xee4099814304f6 0x26e40f7818f08d2)) (q (w 0xa9c04d836712ce 0x177436085370126 0xe440881f5088e 0x201c21e803d0882) (w 0x130202fc0190876 0x50c10780770a7e 0x143415382ef00b2 0x1754360880f0f92))))) (q (q (q (q (w 0x3ac27285dd0bae 0x257408c84ff08ee 0x5402f83db10d6 0x110401c881103ea) (w 0x6421e803d0876 0x4c435589b080b3 0xb041b3405f8266 0x1aac121406b857e)) (q (w 0x1ac17781310286 0x640fa880700b2 0x61402f403d807a 0x60c0c080b105c2) (w 0x6600c8039007a 0x1f7201cc7f712cd 0x214a008c0110032 0x172c4a6401983da))) (q (q (w 0x414457403d825a 0x17e27683f080b3 0x42035c8070121 0xe3c31c409385ca) (w 0xe343bd409b8e46 0x9444c1409f80fa 0x2ce0c188dc8163 0x340c68007131d)) (q (w 0x9f40d8898c8173 0xb143e7894704f6 0x2f600580e28177 0xbba05fc1ed0485) (w 0x192a062c55104d6 0x86446640d589e2 0x66c0da846e81cf 0x140c07680ba81d7)))) (q (q (q (w 0xbe41aa82fa8177 0x19441f0873081e3 0x18f41f0866081e7 0x3ee19885a081ef) (w 0xdda08ec8510c71 0x7d427d412183e2 0x4e60848280824b 0x1dc209ec2cf05b9)) (q (w 0x116c2f340b5816a 0x50e22e84ac8283 0x76a0a6c18908bd 0x1004151416982ea) (w 0x61634a822e82f7 0x25120c6c38f06f9 0x18ac39841998616 0x76e0f486ca836f))) (q (q (w 0x79628184e907e1 0x24fa0f4c25502e1 0x1c8a0f7c19f0ffe 0x60c1a541f180ea) (w 0x7fe1588a0483ef 0xbba117c225127d 0x80414f423785a6 0x24aa11ec98d04f2)) (q (w 0x9e449f825504a2 0xb3417b4243833e 0x70417b424d8546 0x6e4458424d849a) (w 0x5ba12dc2a50542 0x98615182a104aa 0x982132c57705d1 0xf34093426b859e)))))) (q (q (q (q (q (w 0x8a40ca820684df 0x9c647382608453 0x5ba13ac26911f1 0x1efc4a6416f839a) (w 0x24ec34442819062 0xa9618488c48523 0x1c92158c93f0c25 0x1ed44ed42c38a1e)) (q (w 0x65e0cb80c085a3 0x32168c2d11061 0x8743b9400d8272 0xd944cf42d580ea) (w 0x5c4011820c85b3 0x26a20b8c25504ee 0x26ac2b642db8046 0xb8e42b862c85bb))) (q (q (w 0x502176c075025d 0x134426782f583be 0xbe609d863885ef 0xbee20d813b0cd9) (w 0xf9c1368435113d 0x11ec38787570bb6 0xc1610782b085fb 0xac610782190561)) (q (w 0xc1617489db0609 0xbdc04b832706fd 0xa1c40785430b72 0xb540d4855d04be) (w 0x85c03e80cd0d86 0x180426485f685ab 0xfb428184771406 0x18e44c982d50ca6)))) (q (q (q (w 0x1f417e87630d5a 0xb5634584350e46 0x2dc0b2801701c5 0x27b42aa81b904fa) (w 0xadc3fe857b0a4e 0x63c0d282a70566 0x278c3b587730aba 0x194c33680cd0d86)) (q (w 0x1d5416a8155029e 0x1f412e86d10d5a 0x85c34584350e46 0x2de39982fd0ec6) (w 0x77c0d2825f0abd 0x132c0fe82e905d6 0x155c407857b0b2a 0xbb2066c2170aba))) (q (q (w 0x257c27f4165818e 0x4043cf8766856f 0x10cc24b87410a32 0xa41da81b908ea) (w 0x38c372800505b6 0xfb4107825104d2 0xadc483893f04f2 0x1a2c38782530fee)) (q (w 0x1b4405b8613033e 0xa418f42d584ba 0x21dc0cb83eb120e 0x1444d0833685db) (w 0x7b43fc82db02e2 0x24fc13c896703c6 0xd74183c19f120e 0x1b4438782d505da))))) (q (q (q (q (w 0x2dc309843504ba 0x11dc4ad855c816f 0x9a403a84fd025e 0x9e4063820f124a) (w 0x67c483893f12ce 0x1bdc38787570486 0x9f216ac25d0da2 0x18040c7878902ca)) (q (w 0x59603e84a30afe 0x59423b84510a05 0x18e44c9870f0562 0x1c8c16a86bf02b2) (w 0x1bdc17e8763086a 0x1a2c12e86d1016e 0x1afc08e857e816f 0x87413e8907031e))) (q (q (w 0x264c31c825d0da2 0x1afc08e81fc85ab 0x974368818f033e 0x1c8c08e834c85db) (w 0x203c501847705da 0x16542cc87750b6a 0x18e410e89930e46 0x21dc2fc8470823b)) (q (w 0x10dc05b421d8906 0xbf61368474816f 0x1b4404982170ded 0xc4605b874b04ba) (w 0x1a6050806902b9 0x4ac2ae880f023d 0xd7430782a2823f 0x1d9c46982cf10ee)))) (q (q (q (w 0x2dc3a584070816 0x97c0d682f4863f 0xbac17484cf09a2 0x17742eb859d101e) (w 0x52c37b831f0892 0x40407c86e50cda 0xac4356811f01ea 0x176c3b183970e1e)) (q (w 0x2dc3a5825d0da2 0xd8c0d786708203 0x133c26880970892 0x155c40785430ba6) (w 0x47e1cb812f0aba 0x1d0408f843903e1 0x1c3c31c82b10202 0x2dc3a5870d0eaa))) (q (q (w 0x97436885db0ec6 0xcdc0e5826c8203 0x9e406e8903035f 0x184c0cf87f9120e) (w 0x1b44387872300fa 0x52433641f184ba 0x2dc3a5840d0293 0xbd615b89668563)) (q (w 0x5423587f9038e 0x1d9a18fc5030706 0x13a44078311142a 0x1fe418a85cd0d7e) (w 0x15c1a783f50ebe 0x1c3c3ab834101e2 0x15e22c825d0da2 0x1afc407831109a1)))))))) (q (q (q (q (q (q (q (w 0x7141fa87f90b9a 0x129c255875f05e6 0x13a41ae87670a12 0xe141cd831509da) (w 0x11dc2728057063e 0x140c27f8877006e 0x2dc3aa870f0eae 0xec1bd85db0ec6)) (q (w 0x1b4401684590562 0xf3c21c874104ba 0x25841ee83d30202 0x1a2c05b874b07be) (w 0x228c3b3402d87b6 0xd744c688d30dca 0x9e41078221044e 0x1bdc387819f127e))) (q (q (w 0x1d5c12e86d102a6 0x97c1c982f680af 0x3343c781a70002 0x15c35f83110f46) (w 0x155c4078595060a 0x1d54387812f0aba 0x1bdc2ed87630d5a 0x1b4405b874b02a6)) (q (w 0xb40f8400184ba 0xf6c080800100e2 0xf741f083df0d16 0x2dc4b083d30e96) (w 0x11241b184ce805b 0x15e1c985d30bee 0x15c2ab885b0291 0x1ec03c85230f9a)))) (q (q (q (w 0x1ab438687550002 0xc4440586e50146 0x241c35f85db0ec6 0x1d2c12e86d101b2) (w 0x1cc08f4001816e 0x1afc18880010c72 0x1d8c01680d9120e 0xf841ee83d30bb6)) (q (w 0x1c343aa83df12c2 0x2dc3a5825d0da2 0x572000c68b07b6 0xa9c151402d9336) (w 0x28e03e837e80af 0xbd2066c0010e65 0x13f206cc19f0486 0x24944b3826902be))) (q (q (w 0x24fc1218279041e 0x184c3878757033e 0x1bdc05b874b0126 0x3c61ed825d0da2) (w 0x184c387875701b1 0x1bdc05b874b0126 0x366078825d0da2 0x3643b1822d127d)) (q (w 0x1c3c37b80930c26 0x2dc3a5825d0da2 0x1b44387893e81b3 0x241c36840f184ba) (w 0x10f419b410184ba 0x11640cf824f04da 0x1b4408080df01c2 0x22dc3b3410184ba))))) (q (q (q (q (w 0x421c83730e82 0xe4134873313f6 0x71c0e586e504b2 0x67c3fc827903c6) (w 0x3c4107825d0da2 0x2dc3a580d90202 0x1e0a01cc0890016 0xe0c3728741070a)) (q (w 0x9b424d898d0872 0xb6c0cb847503c6 0x9e44818025063a 0xe43998001033e) (w 0x974368870f0eae 0x1d2c080868b01e2 0x1d9a01cc0c7016e 0xe3420385ad0a3e))) (q (q (w 0x1fdc13486e506de 0x1c4c68763092e 0x78c23b847b04da 0xb6c3f9819708ea) (w 0x67c13c89030052 0x974368870f0eae 0x1d2c06c80f1041e 0x3c601c8723016e)) (q (w 0x204097809b0ef9 0x9b40e587f900e2 0x1ccc000819f066e 0x1d2c345825d0da2) (w 0xe40788005016e 0x1b444838101018e 0x2243fc403984ba 0x406085899a81e3)))) (q (q (q (w 0x1cc085c32b025d 0x1b444af89fa823f 0xd74120814984ba 0x78c01c80d905ca) (w 0x9b4014816e82a7 0x9e412a80eb08e6 0x54c0c181b512ce 0x54e12e86d10e1e)) (q (w 0x1c3c027802312f1 0x2522027c25d0da2 0x1c8a0afc75703b6 0x277418b838506fe) (w 0x9b424b847309b2 0x5240af85d908fe 0x1d8c0a9825d0da2 0x7ec10a83110c72))) (q (q (w 0x4bc2ae857b0b72 0x31c01c86bf01b2 0x5407141498372 0x2dc002800b02a7) (w 0xa44bc415f8072 0x237c23b847302df 0x11d424d826c8307 0x1c3c0b781c58706)) (q (w 0x60a0b7c25d0da2 0xe141cf87630622 0x1ccc000815f02de 0x1cc03e86390e46) (w 0x1c3c345804f0292 0x2dc3a5825d0da2 0x13e09980390d7e 0x176c23e805f03b5)))))) (q (q (q (q (q (w 0x18e43b1894913f6 0x1d5c10782150622 0xe435f80d9016e 0x221c45281da80bf) (w 0xbec3b1876708f6 0x111c1c2809b071a 0x7e42be87a90896 0x66c21e872300be)) (q (w 0x1d5c06d873312c2 0xe435f80b70e96 0x1b44027818f0372 0x2d40e7414984ba) (w 0x2c057812703ce 0x46c203866d02a6 0x1ea4095844701ea 0x9942be82a70a6a))) (q (q (w 0x36405b874b03f2 0x1a2c3998001004e 0xe435f804f031e 0x2be0a481b9018e) (w 0x2bc02f815f02d9 0x13c01381490336 0x9e12e86d10e1e 0x27b2027c0050179)) (q (w 0xba412f828703be 0x17e2ce86c105d6 0x1c8c21c813b04fd 0x112c2238639071a) (w 0x2be05b874b0f2a 0x27a403f85410ae1 0x7ec2d785f50036 0xa1c360805f03f2)))) (q (q (q (w 0x1ff202fc59d05d6 0x1fe15380d9125e 0xbfc01780650131 0xbe407383970282) (w 0x5e429e807f022e 0x97c143805f03ae 0x151c40782eb05d2 0x2bc2ee85d70b3a)) (q (w 0x1d2c35687550622 0x9c01c86bf01b2 0x38422c803b0ca6 0x2dc399896101be) (w 0x974368868b01b6 0x103421d8740805f 0x1d2c336807f107a 0x38422c802701b2))) (q (q (w 0x2dc399896101be 0x974368868b01b6 0x7b40cd823e804f 0xcec19a882708e6) (w 0x176c1e383f1101a 0xb94013813b13f6 0x36c05b803901b2 0x1a2c017876308f6)) (q (w 0x612013c25d0da2 0xac13684af0966 0x137431c83a7073e 0x9c10782151292) (w 0x1c3c017876308f6 0x9e01c86bf01b2 0xe1439189d50895 0x2dc3a584dd13a6))))) (q (q (q (q (w 0x9c06380390d7e 0x17e07683f0805f 0x278c03883830e45 0x11cc24a818f0f46) (w 0x17c19a889308da 0x176c27683a3110e 0x8ec1ae88a513f6 0x11ec017820f046a)) (q (w 0x1afc05b870f0eae 0x1ccc00080c70072 0xf62017c0270252 0x5e41928a1b015a) (w 0x133c0d681df05ee 0xf6202fc25f11be 0x159c50d8193075e 0x194a03fc07b0aca))) (q (q (w 0x5e4057c287002a 0xe4c03f85e502d2 0x4bc12f805f072a 0x203c17582e90256) (w 0x175c2ce87890b7e 0x1c343aa85dd0ba6 0x27c18880d90d5a 0x31c01381290002)) (q (w 0x2dc3a580390d7e 0xeec05685a080bf 0x11e407f8740815b 0x1c340c985ab0872) (w 0x1d0205ec7230d5a 0x3fe07f81178872 0xa340a4c1a503f1 0xae40b482bd02f2)))) (q (q (q (w 0x115450d858f0bc6 0x46c07f800308f2 0x203c17582e904be 0x17142e1859d0d82) (w 0x1e405680bd07b2 0x1d54095812f00f6 0xc4406c86ad0e1a 0x1afc063809f0e46)) (q (w 0xe4c1ca84470072 0x4a4000805f0896 0x2b605b874b004e 0x6f43a080530579) (w 0x7e428387690872 0x5e40d681a50996 0x16442f285f102d2 0x1ab4386875500fe))) (q (q (w 0x111c063809f0e46 0x17c2258393072a 0x1d2c01381290002 0x203c2ad85c1016e) (w 0xbac12f855d0af6 0x2b42ab859505d2 0x36401c86bf0622 0x1da40de82bc80ff)) (q (w 0x17bc265889901a6 0x5040bc85310b1e 0x6940eb852d0a56 0x97c03f87a30216) (w 0x203c2ca82eb05d2 0xe4c056855d0aae 0x17c2258447072a 0x1d2c356870d0eaa))))))) (q (q (q (q (q (q (w 0x406380d9016e 0x1afc18880270252 0x1ccc01787630072 0x26c18d83f0805f) (w 0x112c23983c701ca 0x11ec2ed89fb0512 0x1d2c12e87330002 0x174c0c78129016e)) (q (w 0x14a42c2812f0aae 0x1cc3d181a504be 0x85408f81d713ce 0x9c01786390352) (w 0xe435f80c701b2 0x1e5202fc7550d5a 0x4a405b874b019a 0x1cc09785570ba6))) (q (q (w 0xe435f802f0c72 0x1d8a013c027018e 0x2412013c02700be 0x29c022801d034a) (w 0x4bc09681fd03f6 0xbe12f87890d82 0x149c29180d10e65 0x17e356870d0eaa)) (q (w 0x1b440eb859303f1 0x9c01c86bf04ba 0xe405b80ae80e7 0x1fe06c859d05d6) (w 0x1e04056c0ff0a45 0x1cc03f805f0a4e 0x1ec03e80790e46 0xbac174825f005e)))) (q (q (q (w 0x364356870d0eaa 0x1b042ce80390d7e 0x2dc3a5844b0bba 0x18e41078282817b) (w 0x36401c86bf042a 0x3a4193803081a3 0x35c14282e704c6 0xc29c82110a96)) (q (w 0xf5c00f80470a46 0x28c1be812d014e 0x344391807d13ca 0x16d405e82150426) (w 0x174c2ce87890a9a 0x1c343aa844b0bba 0x2dc3a5825d0d5a 0x7e01c86bf01b2))) (q (q (w 0x83c00f838510a5 0x13cc0b5848e8063 0x1d2c29885df01a6 0x17b412f8505016e) (w 0x36417582e9005e 0x1c3435680390d7e 0x29432940478eaa 0x1d5c0d1828706ba)) (q (w 0x1b92051c0d90e1e 0x28c02382ab1362 0x1b443ab82eb05d2 0x1f401380d904ba) (w 0x40a023c0390d7e 0x153c2d480d30812 0x74022800308aa 0x7f40fd8799014e))))) (q (q (q (q (w 0x155c3ba89e5025a 0x12e43af80470b2a 0x1c343aa84af0976 0x1f405b874b0d5a) (w 0xe25280390d7e 0x29c00e804508a9 0x279409681fd03f6 0x7603e85570eea)) (q (w 0xbac17480af0569 0x1d9c15c801d0b2a 0x1ab438687550006 0xe2401c86bf01b2) (w 0x1d2c00f8723070e 0xe144438031016e 0xbc1754003803e 0x111c41e85dd0b3a))) (q (q (w 0x1c8c03e80310006 0x1d2c356870d0eaa 0xe435f80d9016e 0x149c056812a8007) (w 0x1ec03c807f00be 0xbac12f802f00e6 0x1b043c480d1107a 0x1d5422385dd0b3a)) (q (w 0x2dc3a586ad0e1a 0xc01c86bf01b2 0x9b443c835c803b 0x11ec25784bb114a) (w 0x102c08b4031910e 0x1b4401880458ece 0xe1405b874b04ba 0x1a2c00e8003003e)))) (q (q (q (w 0x644434003819a 0x1b04176827c8033 0x1d2c04d844b0bba 0x9743688027016e) (w 0x1afc31c82151102 0x288a00ec0d90072 0x11cc0cd835d046a 0x1c3c44f85f904da)) (q (w 0x7e23d825d0da2 0x10bc4e9823506b9 0x27ea00fc47b003e 0x27ea023c399078e) (w 0x74023803111b6 0x11ec4bd8897003e 0x1c3c3ab80030bb6 0xe013825d0da2))) (q (q (w 0x760de88a30ed1 0x27b437285ef05fe 0x77c4d8852b0282 0xbac174825f035a) (w 0x16bc2ee859d0d82 0x1d543ab879501ce 0x1d2c12e86d10d5a 0xc4401380d9016e)) (q (w 0xe435f80030ec6 0x1ccc21e8000803f 0x262018c01f0003 0x6e419881f300b6) (w 0x6b415389ed05ee 0x203c17582e904be 0x12942ce86c10a8e 0x39c2d785dd0bae)))))) (q (q (q (q (q (w 0x11e0ea83970f2a 0x1ab43aa80310002 0xc4405b874b04ba 0x91431c86bf0ec6) (w 0xe400180d905ca 0x1dd42fb82f68003 0xb54176832d035a 0x97436886ad04fa)) (q (w 0xba4175825f004e 0x18e41cb8001023a 0x1d8c18880b70e96 0x36401c86bf0006) (w 0x4023801e8003 0x1ab43aa8639048a 0xb9405b874b04ba 0xc3b1831101b2))) (q (q (w 0x1462000c0390d7e 0x10c253876703ca 0x1afc18880b70516 0x1b942c984a50072) (w 0x161414480e5003a 0xc8417f85630be6 0xbdc29385310a52 0x6b415381df13da)) (q (w 0xbac17484cf04be 0x175c2ce86c1101e 0x237c22584770bba 0x97436886ad0eaa) (w 0x9c06c80b70e96 0x1afc00187630622 0x12343dc401f8072 0x16a40218409075a)))) (q (q (q (w 0x7e429385310ac6 0x1ab43868755015e 0xc4406c80b70e96 0xe435f80030ec6) (w 0x9c13e818f0516 0x502018c25d0da2 0xc42658043835a 0x1cc21c87330e82)) (q (w 0x1afc18886ad04be 0x1c8c1c983950072 0x2dc3a5801f071a 0x932018c0030ec6) (w 0x10343b3866d0212 0x10e422c87410816 0x1d5c13e829d0342 0x1b4401380b70e96))) (q (q (w 0x11e0fc81b904ba 0x1c8c18881a3034e 0x1ea4223801f071a 0xc3b1878f0b36) (w 0x1d2c06c80390d7e 0x102408b405b816e 0x17e0df85e30602 0xe54386875500b6)) (q (w 0x7c1c687230726 0x166c3d48447054e 0x1afc00187630f1e 0x2dc3a580d90072) (w 0x141c28e876680b7 0x1ce20382a7094a 0x111c039805b0995 0xc43c7859b0f52))))) (q (q (q (q (w 0xe435f831101b2 0xc3b180b70e96 0x6040c780468063 0x1ea422389b104fa) (w 0x9c3ab80310bfe 0x1c8c01c86bf0622 0x2dc3a5801f071a 0x1b4415380030ec6)) (q (w 0x7540a0403184ba 0x97c26589b1035a 0x17dc22382eb00e6 0x15f43ba87a90b2a) (w 0x1b4435687570062 0xc4401380d904ba 0x7c1ca80390d7e 0xc3b180b70e96))) (q (q (w 0x11e41284ca8063 0x1dd42ca82eb0086 0x1d8c18880d90d5a 0x16e01c86bf0006) (w 0xd7426581a30281 0x146c28e84eb094a 0xe435f83110d5a 0x7e40d3804680e7)) (q (w 0x22cc3af81bd13da 0x974356875500e6 0x1b9401c86bf0622 0x7c1ca805b008f) (w 0xc3b180b70e96 0xaa415587fd054e 0xc437282af0ece 0x27b202dc40701b2)))) (q (q (q (w 0x246c43b40738292 0x12d41ae83150336 0x146c28e84eb09d2 0x1cc0de875f1166) (w 0x18042ce86c105d6 0x1c3c3ab840700b6 0x97436886ad0eaa 0x1c8c01c86bf0622)) (q (w 0x2dc3a5801f071a 0x1ff415380030ec6 0xabc3b382a90556 0x16e06c80310dca) (w 0x17bc32982870a55 0x132c214801d006e 0xbac0218073008e 0x175c2ce86c1101e))) (q (q (w 0x1d9c02d84470bba 0x1ff415782ab0552 0x1d5c15380310dca 0x97435687550e1e) (w 0xe435f831101b2 0x1d2c00f8393072a 0x760018763016e 0x128420483530e81)) (q (w 0x1d7c38685050286 0xd4c2504031894a 0xc43b388b70e82 0x36405b874b094a) (w 0x6e400187630622 0xe435f81bd0ebe 0x2294459835c8063 0x22dc43087670cda))))))))) (q (q (q (q (q (q (q (q (w 0x5040d184390e82 0x1d7c01884cb08ee 0xc4406c86ad037a 0x1c8c1ca80390d7e) (w 0x2dc3a5801f071a 0xde20380030ec6 0x104055801b0b01 0xa4c1478265103a)) (q (w 0x974356870d006e 0xc4405b874b107a 0x166440785950b0e 0xc3b180d913b6) (w 0x229a01bc0390d7e 0x27a402080ab0036 0xa4c1478265103a 0xc402f84ca8037))) (q (q (w 0x1d5401b81770036 0xe5412e86ad0e1a 0x7c1c687230726 0xc4405b874b107a) (w 0x203c2ca85870eea 0x1d8c06c89db0b32 0xc601c86bf0006 0xc40ba81bb0035)) (q (w 0xc4412e86ad0e1a 0x276c2ca85870eea 0x1afc001876301b2 0x164c132401b8072) (w 0x1d8c06c8311004e 0x1b4401c86bf0006 0x3d447a402784ba 0x1d0430288450cda)))) (q (q (q (w 0x10e439986530d16 0xe405b8015087a 0x1b9401381b9008a 0x20f42ca85570036) (w 0xe34391801d13b6 0x36405b874b003e 0x1afc00187630622 0x4fc4b040038072)) (q (w 0x405b80cd0e66 0x3d401640018006 0xbac01782e88007 0x43c477401b8b3a) (w 0x99c07780c2803b 0xa8402581270792 0x2e084800b0546 0x71200fc2bb13b5))) (q (q (w 0x1282013c2030402 0xb6c071402d82f6 0x4600886f0805f 0x3f2018c1550c75) (w 0x3f4015403788f6 0x1982020c47b0073 0x43c1264045855a 0xac199846c808f)) (q (w 0x12e16688b48057 0x169a02dc435139d 0xb3428e8189097e 0x1bfc278870e80bf) (w 0x8f4177405f80be 0x62c15f89911332 0x203c47e872e80e7 0x167c2ae8341068a))))) (q (q (q (q (w 0x1e61c88035025a 0x18420783b301f5 0xfe41fd84a300ba 0x1fa42fb8095012e) (w 0x16f42db85b50a8e 0x1ccc397834506fa 0x22c349819d0b4a 0x43c33087a7002e)) (q (w 0x1a7c3958105021a 0xe4407a80350dfa 0x1e433f40178e62 0x23dc07a8731002e) (w 0x158c0b381fb0c26 0x97c0ee81ab0a4e 0xbac04a8097054e 0x1674360854705d2))) (q (q (w 0xa2c377869f0e56 0xd1c01a8391098e 0x1da200bc3450e5e 0x14f42f78065003e) (w 0xbac12f81790a56 0x6e4250405d83c2 0x17404a406183f6 0xba41758545035a)) (q (w 0x1842be87750b2a 0x133c25287d90d72 0x1cac00b86010946 0xd41c886ef0d3e) (w 0x1cbc1a383430682 0x22e42814017868a 0xb2c163405d84fa 0x19600a83f080c3)))) (q (q (q (w 0x1e64fd88db0bb5 0x92203dc3eb12a9 0x71c105820d0102 0x834026817080ff) (w 0x22e40cb408184ee 0x1ef40ff408b90ee 0xb3c08282a2812b 0x2660e6892e812f)) (q (w 0x191a04dc9fd01c5 0x78c4ce808d009a 0x94404888c31322 0x38a026c8070046) (w 0x60405984830176 0x8e0118255009a 0x12844d3830f0989 0x120c13688b90a02))) (q (q (w 0x6041148953032e 0x1360448051038e 0x3c03c830700fd 0x9dc128804d0112) (w 0x242011c0870046 0x201c0078251060e 0x14644a8064809b 0x95422c84f10f4d)) (q (w 0x9b407583fc80cb 0x9442d282f105b6 0x201c032802504ee 0x1474091815c80ff) (w 0x1a41fe81ed0546 0x26744a34069859a 0x56a034c25100d2 0x1aac4a380bf0412)))))) (q (q (q (q (q (w 0x584044c2cd09a6 0x23b2034c00700d2 0x236032802904ee 0x140c4d3848900d1) (w 0x94070808d09fe 0xcf403f88070042 0x94403280dd0616 0x23641a895480d3)) (q (w 0x194004830900d2 0x124402f4069900e 0x304048405f9152 0x9dc128842300be) (w 0x28e40380290012 0x6da052c25111b9 0x2ae30080a78996 0x2ac3c489e50dd5))) (q (q (w 0x129409080a1024a 0x269c18783590942 0x11dc063888308a6 0x70c03c805b1372) (w 0x9401080a5000e 0x1a40518433100e 0x194070861304a2 0x1baa010c43500fe)) (q (w 0x128c31640a1825e 0x203c05b84f10fe2 0x4941b680a10aba 0x53c02a40a188ee) (w 0x28401085c703d6 0x1c0e1807900b6 0x3840638613014a 0x26e42198435100e)))) (q (q (q (w 0x19403f80690146 0x120c048400784a2 0x1c0a881150d56 0x10cc40380e104aa) (w 0x19403480a31372 0xa413b82fd04a2 0x10a408a400780ca 0x86454836b083a)) (q (w 0x19fc39a80630255 0x18e278800080ab 0x1f84049800300aa 0x3dc07c86ea8007) (w 0x64202ac0f51336 0xd0411840a18aae 0x174c22483850706 0x46420580550142))) (q (q (w 0x10fc11180030fc2 0x201c0148025018e 0xe07080dd0c26 0x1bac27884d50fe1) (w 0x10e408087e10002 0x70c30980210006 0x11cc241826d02e6 0x1fc034800708ea)) (q (w 0x31c1288255100e 0xa4070800904ee 0x13c4377400380ca 0x134410b87dc800f) (w 0x112c43580f308ee 0x8646e806a8013 0x9612888c3128e 0x2462025c4250095))))) (q (q (q (q (w 0x176a02ac27704da 0x12bc2508351073a 0xc0078055039a 0xfa40714055900e) (w 0x94402a807880cb 0x13dc13789a680ab 0x1ae079874880d3 0x1cd433082bb05a1)) (q (w 0x1e63f8872f0dde 0x1fe408861300c6 0x26d4001810f0d5d 0x28e1368003000a) (w 0x26e40e0831900fd 0x1410e80470122 0xc21e80a304da 0x58a023c25104ee))) (q (q (w 0x6d411389b9012e 0x81413881eb0122 0x28c02381c7010e 0x3c002827704a2) (w 0x10f4001810f01b6 0x11ca023c0db12ca 0x6d4026405d80ba 0xc13b81c7040a)) (q (w 0xdf403880770d72 0x280c1c885f70b6a 0x1c54393862d068a 0x18c39787310dde) (w 0x201c051805d08ee 0x9dc21e8047028a 0x1ea4004404780aa 0x16642cd853f101e)))) (q (q (q (w 0x10dc4ed8729087a 0x13604c82a700c6 0x1ea421e8a0b0011 0x276c2cc859b101e) (w 0x1340a280630e52 0x1f7404c82a70c26 0x21240104009836e 0x73412780091122)) (q (w 0x15413b8251008e 0x10ec001810f01b6 0xc13b856c8013 0x8c3fc40218c26) (w 0x932011c003038e 0x201c01082990116 0x8630980230006 0x21dc032842b0015))) (q (q (w 0x3c0028109049a 0x13e4239400b900e 0xc3c20f890d008f 0x134023851a809b) (w 0x3c00280651172 0x12fc43b8090808f 0x3c4ac880704a2 0x11c28184ff09d2)) (q (w 0xc00488070016 0x13628e825504ee 0x1cfa016c1cd0059 0x1fe344875d007a) (w 0x1a0c3a3803d0e6d 0x1a0a01ec07f06de 0xf403e868906de 0x2440f9820f139e))))))) (q (q (q (q (q (q (w 0x3d4089804910ee 0x101c28184770546 0x11c27f8511005a 0x2c0268277100e) (w 0x95412880550042 0x932016c0030012 0x11c016829b10ee 0xc13b82550016)) (q (w 0x142005c009100e 0x13fc016c33f078a 0xc002825509ee 0x26e4010800903ea) (w 0x30a01ec00b04a2 0x49c27f80ef0792 0x11e128825500d2 0x138a024c00b0149))) (q (q (w 0x11a026c7e100c6 0x244026810900ce 0xc128803d0092 0x84403800900aa) (w 0x236c04d400b8016 0x1bd428982e8807b 0x203c2ca84cb008f 0x1492024c55d0aae)) (q (w 0x1c8439286ed0586 0x1c5a024c04913ca 0x1c9407c83a1106e 0x13609589e50cbe) (w 0x197c392801f0dd9 0x1ba42b440678e42 0x12ac00f838b02ce 0x76422e84d1094e)))) (q (q (q (w 0x59c32e856880d3 0x117425384ab00d2 0x1a6268838b03b2 0x128c034803101c5) (w 0x19c03e810b008e 0x15742ab880f0b2a 0x31c1458049009a 0x38a018c03b000a)) (q (w 0x11dc018812502aa 0xf427f83c31372 0x55c0714031800a 0x14004800b0077) (w 0x12a2023c2550006 0x129414881cd106e 0x1a3415d82170a4a 0xc434486790cae))) (q (q (w 0x13dc1e180550042 0xf427f89a7076e 0xc00280090016 0x11e023825504a2) (w 0x11c1e681090b61 0xf427f89a709ee 0xc002825104aa 0x26d2023c00b0012)) (q (w 0x140e681db04da 0xc023851d100e 0x17dc053404984a2 0x140c09284770142) (w 0x31c1f6815502ae 0x12415180f501c6 0x1412a851d094a 0x15401080090006))))) (q (q (q (q (w 0x108a024c0470016 0x2c023804900f6 0x2e4038003001e 0xb7c27f802d09f9) (w 0xb040ae402d800a 0x201c00a88770122 0x2401081f50016 0xc24028404784a2)) (q (w 0x3c4038065061e 0x840fa8005008e 0x11e12a80030012 0x11c16788dd1335) (w 0xa5c14c880704a2 0x104430640478016 0x195c346868113b6 0x139401886890cf2))) (q (q (w 0xc6002803d09fe 0x201c01884831335 0x269c15383b71372 0x1401e84ff0866) (w 0xa5c016804704a2 0x154004802103ea 0x2c14c82550006 0xc00480050076)) (q (w 0x21da010c04704aa 0x11c010824d112a 0x954403800b0532 0x2e0048003000a) (w 0x8629f89750e91 0x9dc002856d02a5 0xc004800b086a 0x145c0a9402d84aa)))) (q (q (q (w 0xb414b8299049a 0x2c21a8807000a 0xb612a80030012 0xb4011805b02a5) (w 0x14004800b06f6 0x572001c2550006 0x10d400a8483001a 0x1cbc10b8a148013)) (q (w 0x14ea005c7350e62 0x22011c1cd103e 0x2674012400984a2 0x10d400a89650012) (w 0x56c0d9800c8013 0x10d400a896504fa 0x1c9c17188a0804b 0xb603186eb06c2))) (q (q (w 0xc12880090049 0x3c2004c2511372 0xb72004c009038e 0x201c16c4025833e) (w 0x9f2012c003004a 0x201c4d840318006 0x7a01ec0030077 0x1fc439a800b0a66)) (q (w 0x1bbc031847706c2 0x9444dc861300c6 0x15f429a802c8017 0x44c309836d03fa) (w 0x230c323820f133a 0x26e423480230016 0x6240048251031e 0x9401e81390382)))))) (q (q (q (q (q (w 0x26001827d0cea 0x1cbc10d82d10e61 0x2e15380630e6a 0x2c041808f04f9) (w 0x24042b586130022 0x70409c82a31022 0x43c007800304a2 0x2e004843b086e)) (q (w 0x2a007c0031361 0x201c00781c10c8e 0x1aaa004c009021e 0x24c353400b8262) (w 0x2413e86130342 0x3e4c882550006 0x604461899d0111 0x2c4c880150312))) (q (q (w 0xd9a005c03d001e 0x2232007c073032a 0x73405a817f006e 0xd9c40282bf0162) (w 0x222c0cd8807001e 0x2c13c87d104f6 0x1a9c049868e8023 0x4416287d3016a)) (q (w 0x1f4413d888b001e 0x2e0058279100e 0x81c301878503a5 0x3e11281950416) (w 0xb5c16981f706cd 0x87c0f7401188ca 0x241c07682b6803f 0x185c3124023833e)))) (q (q (q (w 0x14dc40782950dae 0x3d422585dd0bae 0x1bc01381270a7e 0xf6c1f8830f0756) (w 0x11dc27f83d50902 0xbc01481b90fe6 0x7c00580e3009e 0x94c0c587cb0fc2)) (q (w 0x9a4125822d041e 0x8c0ad897d04ce 0x24fc11589070266 0xfa011c19f0ffe) (w 0x38a012c023003e 0x9f409b80130296 0x8bc00882e105e2 0x8940ca8803001e))) (q (q (w 0x7c01180251332 0x24c3f0400b8016 0x46005800f8c26 0xe92009c09510b5) (w 0x7e31286771396 0x186c31e81070cc1 0x187c00f40238cae 0x92c0638012803f)) (q (w 0x8a009c27904fa 0x7f42be8535082e 0x9602d80108047 0xf2a013c03104f1) (w 0x3f40154029806e 0xb614d80808057 0x612017c037113d 0x74401f403188f6))))) (q (q (q (q (w 0x4b42198560807b 0x940ac863700ea 0x259a023c1470d12 0x1baa024c027030e) (w 0x4c39a404d828e 0x4e0cf806306c2 0x8c23b818f00b9 0x4c309821902ca)) (q (w 0x55c1bd804d00ea 0xe440a88159028e 0x1b62009c025036e 0x564123801300c6) (w 0x1360ac82468027 0x3144d387d1007d 0x66c27e8503078e 0x11a027c027033e))) (q (q (w 0x1dd429a85f70946 0x63c0a881fd0afa 0xdb40278477009a 0x4c013819f0c26) (w 0x941bd814702b2 0xbbc15f803e808f 0x83c023404d9186 0x4c013819b009a)) (q (w 0x2fc227851c8027 0xb140d8819f02b2 0x1baa023c013004e 0x56400f836d0046) (w 0x5440ab837b028e 0x940238613041e 0x1244c5401f831e 0x7e02381d1003e)))) (q (q (q (w 0x258c01f84eb1105 0x4c02381d1003e 0x251c16b803c803f 0x4c00f82ef046e) (w 0x3a005c00b0027 0xc2005c00b0026 0x22e44b6400f8436 0xdec13d847b0bb6)) (q (w 0xce2009c00b004a 0x201c23d8013006e 0xfc2c1800b0022 0x4600582330472) (w 0x441778037001d 0x242005c00b09a6 0x24844ba400f84ea 0x1ad446b401186fa))) (q (q (w 0x2c3494013878a 0x2284022401f806a 0x18c00f402380fa 0x1b2c09e829e804b) (w 0xa2c3e180cf001e 0x113c01288ab10ee 0x9a007c4370866 0x114400740318336)) (q (w 0x113c012805f001f 0xd4181808c806b 0x1f0c012800f0096 0x9c00f400f889e) (w 0xdc4429403580c6 0x684013403d9292 0x1982012c025007f 0x12cc250404589e2)))))))) (q (q (q (q (w 0x6423d802a808f 0x12606d89068057 0x1082025c00b0fb9 0x37c13e404d8016) (w 0xc342318038809f 0x14600584188073 0x2640e18369008d 0x64015821b04da)) (q (w 0x1062015c43d0876 0x11e21b80150092 0x1263ff81af1211 0xc5201cc4610071) (w 0x58a01bc037007a 0xf621b804700a2 0x1cc42de80170021 0x96c00185db00da))) (q (q (w 0x7bc35c8077042a 0x7c3168715020a 0xf421e843b0e4e 0x13c421b80510096) (w 0x214c01040118832 0x66401b4021870a 0x63201bc80d10a6 0x18b438a8077002e)) (q (w 0x13c439886b90e4e 0x10ec22585d30b6a 0x7bc35e802107b6 0x10f401c8011006e) (w 0x10dc02884190096 0xd2008c43712fe 0x7c015823f0362 0x1440fa82450d26)))) (q (q (q (w 0xd2008c4f10022 0x863498017833e 0x4627880110c26 0xde206813b0089) (w 0x26c413b801d1229 0x106421e8039006a 0x1e44b9401d803e 0xdc1398059137a)) (q (w 0x66c13b80b9026a 0x14401a89b1003a 0x1064008843d0072 0x1ca421d872703ea) (w 0x25a200ec01f086e 0x10c28189b90642 0x17ec14284a508ee 0x85c308838d0626))) (q (w 0x75401580370e62 0x7c38a801d030e 0x12c34f87270e52 0x10dc02380110832) (w 0x76278843b087a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(1,102816619585687),(3,12885844032),(4,1135009922716950667),(5,1581239),(6,8412557569709195894923),(7,2072801),(8,10671489139),(9,72846340947973834647601346),(10,15033811097),(11,1499311),(12,16174940333),(13,8782530966338704686193726175043598),(14,87418892312601),(15,1523798),(16,1433686),(17,86443952171194159812960287),(18,1499271),(19,12550856870),(20,1139544862318485732),(22,58639802157850232190361751),(23,132506319528142),(24,12550856873),(25,842259452384034902),(29,102816619528342),(31,12550856839),(32,132506319438024),(34,10469924892),(35,10671562867),(36,62266136840786006384951430),(37,1499200),(38,193),(39,100616455315603),(40,1581171),(41,3579078226246335963158),(43,102815746965565),(45,1843278),(46,127557174747302),(48,851283145185796182),(49,87),(53,1080987066072694873),(78,76472638611309126447677608),(79,34155733468823774910734358),(84,703177750891737809656326856727),(101,1245208),(106,10201489432),(123,702645111263797276),(140,1134990677303369817),(166,9335137975472408076442),(190,873793445264703622),(232,12483748009),(244,7158178974346951868550),(294,76472970648196653763477643),(299,9335110961021469434012),(304,58639839069354975732777094),(309,626456299680560257235109888134),(310,1917155),(312,58639839069354977142194310),(320,309519165923766794971609792538),(338,1008927827197239452),(356,9335079425928473149594),(386,11806790006114720686140),(407,139101979648157),(420,132506923573334),(437,1139539910891774106),(479,1139545407443238998),(524,1491059),(578,16175005897),(584,1139543211641364653),(619,9335137989216303423643),(663,3416349),(683,3383583),(718,3547457),(722,1058448728514674830),(744,8891893646813913686076),(749,1974488),(773,12282151047),(777,1425454),(841,1491030),(848,98967590600790),(859,1000285777286411091199117246489),(874,10604142622),(889,102816283992218),(960,3579064711049407315990),(967,1441214007528063023),(969,12282380311),(979,80273610948694),(1023,1597606),(1027,229),(1054,3579082729848245289008),(1102,15168299209),(1106,16980443317),(1111,842273747780214938),(1147,1058449279075868826),(1208,7158160955549053763722),(1214,12282380463),(1215,15033327712),(1244,16913334452),(1264,1103488573884522677),(1265,2914801762269296582678),(1277,1999089),(1293,122406174417886809864421391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2067853 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x13c4b880050091 0x67c106843d0ffe 0x1600880850832 0x11c309801d01a9) (w 0xbc2424005800a 0x201c18a40118082 0xae40382c8803b 0x932014c8070051)) (q (w 0x201c006402f900e 0x4e4038012801b 0x15a01ac0630df9 0x9e413e82e9005a) (w 0x83c09685570b2a 0x7242d2820700e2 0xb60cf87ff0096 0xde241819b00b9))) (q (q (w 0xe628181b3004d 0x6a01ec0351435 0xcc00f401b806a 0xd6030801e8067) (w 0x572018c03103a1 0x13fa00ec01d065e 0x1a4c00f86ff13c2 0x2600481e88083)) (q (w 0x7c1b5803304ad 0x13fc274801c8087 0x76349800b0dfe 0x72023c00d04d5) (w 0x1a84021826d113a 0x1421f80250082 0x32c1f083db0d26 0x1a4c0198046803b)))) (q (q (q (w 0x462021c6ff003e 0x2a4095401d803a 0x16542cb85570a5e 0xaec2e8806b060a) (w 0x1bcc07a803301ee 0x1436a80250012 0x2c37786ff003e 0x1c9c20585050d26)) (q (w 0x1a8400e80cb07c2 0x32c1f083db0082 0x11e26b814c803b 0x182a017c113005d) (w 0x95401787a70006 0x10435082cd013a 0x4641ed8039003a 0x32c1f08693003e))) (q (q (w 0x444089817c8007 0x141401f80090de6 0xe4350801d0006 0x7c37f83db0082) (w 0x25fc06583e10d26 0x8c30940038002 0x1cbc2ca802d0aae 0x643988281060a)) (q (w 0xaec20886ff003e 0xcc00586ef0cc2 0x2435086f301ea 0x1c5433f87350072) (w 0x7c37f80410e4e 0x10dc007845307b6 0xc0128433086a 0xe000841909e2))))) (q (q (q (q (w 0x3d4309802b11ed 0x6604f86128017 0x63c309821713c5 0x76398802712fa) (w 0x1a4c01280090692 0x8e00f86ff001e 0x8c13680110039 0x10fc00780250012)) (q (w 0x7c349812906f6 0x34130401d8dfe 0xcc4578031006a 0x943948053008a) (w 0xfcc00e8715086a 0x1bfc00f86930006 0xefc014400d89e2 0xdc37f801f008e))) (q (q (w 0x1e02011c6930872 0x1cc41c6809f0016 0xdc00f80030046 0x1ca421c87150d26) (w 0x10e4008400b8866 0x9401582708023 0x27c3c0861301ea 0x9b40088731071a)) (q (w 0x1bfc00f80030016 0x10e438a8693006e 0x3439384330e52 0x27844dc400b89e2) (w 0x1bfc00f869313f6 0x1cc2008c47b09e2 0x9c008819f0032 0x13c400f86930006)))) (q (q (q (w 0x10cc38a87290016 0x13c400687270872 0x124415280128017 0x11ec45286a10086) (w 0x3c37f801f0bb6 0x1a4a006c6930062 0x1ada008c01f0076 0x167400d878f007a)) (q (w 0x111c41e85dd0566 0x1984309840d042e 0x3402180210e62 0x1a7c0018727004a) (w 0xc40ea81870e56 0xe00787290d26 0xbc04e802503d1 0x1a4c01882cd0006))) (q (q (w 0x61c06486ff003e 0x13c400580c70022 0x94004827a8007 0xc37f801f0d26) (w 0x13c4003800b018e 0x1436a40038002 0x35402680010006 0x5c00a40038002)) (q (w 0x1e4a001c4190006 0x7400f86ff0012 0x10cc27886d5000e 0xc0128437001e) (w 0x14420c800300b6 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h80 h92 h95 h107 h115 h119 h121 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2067853 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1156,Z2311,Z3832⟩,⟨Z329,Z1395,(R u124 (R u115 Z2681 115) 124),Z3971⟩,⟨Z634,(R u34 (R Z1729 u2 2) 34),(R u124 (R (R Z3121 u92 92) u123 123) 124),Z4083⟩,⟨(R u82 Z906 82),(R u111 Z1986 111),Z3560,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z116 65),Z1211,Z2365,Z3900⟩,⟨Z402,(R (R Z1496 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R Z3996 u107 107)⟩,⟨(R u80 Z700 80),Z1799,(R Z3229 u128 128),Z4110⟩,⟨(R u115 Z963 115),Z2051,Z3632,(R u115 Z963 115)⟩⟩,⟨⟨(R u1 Z205 1),Z1230,Z2435,Z3921⟩,⟨Z498,Z1528,Z2802,Z4037⟩,⟨(R u80 Z809 80),Z1852,Z3388,(R Z4130 u121 121)⟩,⟨Z1057,(R u98 Z2145 98),Z3719,Z1057⟩⟩,⟨⟨Z262,(R u18 Z1303 18),(R u98 (R u82 Z2577 82) 98),(R Z3950 u107 107)⟩,⟨Z555,Z1551,(R u59 Z2927 59),Z4060⟩,⟨(R u80 Z828 80),(R u34 Z1918 34),Z3467,Z4161⟩,⟨(R u18 Z1095 18),Z2230,Z3793,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1179 u95 95) u119 119),Z2330,Z3861⟩,⟨Z342,(R Z1418 u60 60),(R u124 Z2693 124),Z3977⟩,⟨Z652,(R u98 Z1735 98),(R (R Z3198 u61 61) u64 64),Z4095⟩,⟨(R u82 Z912 82),Z2016,Z3591,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1215,Z2374,Z3905⟩,⟨(R u1 Z420 1),Z1501,Z2756,Z4009⟩,⟨Z724,(R u34 Z1810 34),Z3321,(R Z4115 u107 107)⟩,⟨(R u18 Z981 18),Z2059,Z3641,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1234,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3928⟩,⟨Z513,Z1533,(R (R Z2880 u55 55) u64 64),Z4041⟩,⟨(R u80 Z814 80),Z1874,Z3424,Z4137⟩,⟨Z1064,(R u98 Z2158 98),Z3733,Z1064⟩⟩,⟨⟨Z287,(R u82 Z1323 82),(R u115 Z2624 115),Z3956⟩,⟨(R Z591 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u124 Z3003 124),Z4065⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),Z3493,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),(R u124 Z2265 124),Z3801,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1184,Z2339,Z3874⟩,⟨Z351,(R (R Z1470 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3983⟩,⟨Z663,(R u98 Z1740 98),Z3220,Z4101⟩,⟨Z922,Z2021,Z3603,Z922⟩⟩,⟨⟨(R Z164 u2 2),Z1222,Z2379,Z3909⟩,⟨(R u65 Z440 65),Z1510,Z2782,Z4015⟩,⟨(R u111 (R u80 Z754 80) 111),(R u34 Z1815 34),Z3328,(R Z4120 u107 107)⟩,⟨(R u82 Z997 82),Z2076,Z3665,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1262,(R u111 (R u80 Z2468 80) 111),Z3936⟩,⟨Z525,Z1538,(R (R Z2884 u55 55) u64 64),(R Z4047 u121 121)⟩,⟨(R u80 Z819 80),Z1888,Z3452,Z4145⟩,⟨Z1072,(R u59 Z2178 59),Z3756,Z1072⟩⟩,⟨⟨Z300,Z1349,(R (R u115 Z2644 115) u123 123),Z3962⟩,⟨(R u80 Z609 80),(R u34 (R u1 Z1663 1) 34),(R u63 (R u59 Z3030 59) 63),Z4070⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1943 98),Z3505,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1121 82),(R Z2271 u107 107),Z3816,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1192,Z2344,Z3895⟩,⟨(R Z379 u16 16),Z1479,Z2736,Z3992⟩,⟨Z679,(R Z1769 u51 51),(R (R Z3225 u125 125) u128 128),Z4105⟩,⟨Z951,Z2040,Z3617,Z951⟩⟩,⟨⟨Z185,Z1226,(R u127 (R u111 Z2422 111) 127),(R Z3915 u121 121)⟩,⟨(R u65 Z452 65),Z1515,Z2793,(R Z4023 u107 107)⟩,⟨(R u80 Z804 80),(R u98 Z1829 98),Z3351,Z4125⟩,⟨Z1023,(R u34 Z2119 34),Z3684,Z1023⟩⟩,⟨⟨Z244,(R Z1286 u121 121),(R u34 (R u18 Z2551 18) 34),Z3944⟩,⟨Z541,Z1542,(R Z2908 u119 119),(R Z4054 u107 107)⟩,⟨(R u80 Z823 80),Z1900,Z3462,Z4151⟩,⟨(R u18 Z1083 18),(R Z2192 u47 47),Z3762,(R u18 Z1083 18)⟩⟩,⟨⟨Z314,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2671 u51 51) u60 60),Z3966⟩,⟨Z622,(R u98 (R u65 Z1692 65) 98),(R u124 Z3111 124),Z4079⟩,⟨(R u18 (R Z900 u2 2) 18),Z1955,Z3538,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2300 u47 47) u61 61),Z3827,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1158,(R u111 Z2317 111),Z3849⟩,⟨Z333,Z1399,(R u124 (R u115 Z2682 115) 124),Z3972⟩,⟨Z643,(R u98 Z1730 98),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z4084⟩,⟨(R u82 Z907 82),(R Z2007 u119 119),Z3561,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1212,Z2367,Z3901⟩,⟨Z406,(R (R Z1497 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z3997⟩,⟨(R u80 Z701 80),(R u34 Z1801 34),Z3317,(R Z4111 u121 121)⟩,⟨Z970,Z2053,Z3633,Z970⟩⟩,⟨⟨(R u1 Z206 1),Z1231,Z2446,Z3924⟩,⟨(R Z509 u66 66),Z1529,Z2804,Z4038⟩,⟨(R u80 Z811 80),Z1854,Z3395,Z4132⟩,⟨Z1058,(R u98 Z2151 98),Z3721,Z1058⟩⟩,⟨⟨(R Z270 u2 2),(R u18 Z1305 18),(R u98 (R u82 Z2583 82) 98),Z3951⟩,⟨(R Z560 u107 107),Z1552,(R u59 Z2928 59),Z4061⟩,⟨(R u80 Z829 80),(R u34 Z1922 34),Z3488,(R Z4162 u121 121)⟩,⟨(R u82 Z1103 82),Z2236,Z3794,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1180 u95 95) u119 119),Z2332,Z3866⟩,⟨Z343,Z1447,Z2700,(R Z3978 u121 121)⟩,⟨Z654,(R u98 Z1736 98),(R (R Z3199 u61 61) u64 64),Z4096⟩,⟨(R u82 Z914 82),Z2017,Z3595,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1216,Z2375,Z3906⟩,⟨(R u1 Z423 1),Z1502,Z2767,Z4010⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1811 34),Z3323,(R Z4116 u107 107)⟩,⟨(R u18 Z984 18),Z2063,Z3644,(R u18 Z984 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1235,(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3929 u107 107)⟩,⟨Z517,Z1534,(R (R Z2881 u55 55) u64 64),Z4042⟩,⟨(R u80 Z815 80),Z1875,Z3427,(R Z4138 u121 121)⟩,⟨Z1065,(R u98 Z2160 98),Z3735,Z1065⟩⟩,⟨⟨Z288,(R u82 Z1332 82),(R u115 Z2630 115),Z3957⟩,⟨(R u80 Z596 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u124 Z3004 124),Z4066⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z3495,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1113 82),(R u124 Z2266 124),Z3803,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1187,Z2341,Z3875⟩,⟨Z353,(R (R Z1471 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3984⟩,⟨Z664,(R u98 Z1742 98),Z3221,Z4102⟩,⟨(R Z941 u51 51),Z2025,Z3613,(R Z941 u51 51)⟩⟩,⟨⟨Z172,Z1223,(R u127 (R u111 Z2411 111) 127),Z3911⟩,⟨(R u65 Z443 65),Z1512,Z2783,Z4016⟩,⟨(R u111 (R u80 Z757 80) 111),(R u98 Z1826 98),Z3335,(R (R Z4121 u107 107) u121 121)⟩,⟨(R u82 Z1000 82),Z2083,Z3670,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1264,(R u111 (R u80 Z2470 80) 111),(R Z3937 u121 121)⟩,⟨Z529,Z1539,Z2898,Z4049⟩,⟨(R u80 Z820 80),Z1892,Z3456,Z4146⟩,⟨Z1074,(R u59 Z2180 59),Z3758,Z1074⟩⟩,⟨⟨Z308,(R u59 Z1350 59),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3963⟩,⟨(R Z615 u92 92),(R u34 (R u1 Z1666 1) 34),(R u63 (R u59 Z3031 59) 63),Z4072⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),Z3517,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1126,Z2276,Z3817,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1197,Z2345,Z3896⟩,⟨(R u80 Z387 80),Z1490,Z2745,Z3993⟩,⟨Z681,(R u115 Z1778 115),(R (R Z3226 u125 125) u128 128),Z4106⟩,⟨(R u115 Z952 115),Z2041,Z3618,(R u115 Z952 115)⟩⟩,⟨⟨Z194,Z1227,(R u127 (R u111 Z2424 111) 127),Z3917⟩,⟨Z459,Z1516,Z2794,Z4025⟩,⟨(R u80 Z805 80),(R u98 Z1836 98),Z3375,Z4126⟩,⟨Z1025,(R u34 Z2122 34),Z3686,Z1025⟩⟩,⟨⟨Z247,Z1288,(R u34 (R u18 Z2557 18) 34),Z3945⟩,⟨Z544,Z1545,(R (R Z2909 u119 119) u128 128),Z4055⟩,⟨(R u80 Z825 80),Z1901,Z3463,Z4152⟩,⟨(R u18 Z1087 18),Z2223,Z3763,(R u18 Z1087 18)⟩⟩,⟨⟨Z317,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u124 (R u115 Z2678 115) 124),Z3968⟩,⟨Z625,(R u98 (R u65 Z1694 65) 98),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4080⟩,⟨(R u82 Z901 82),Z1958,Z3540,(R u82 Z901 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2302 u47 47) u61 61),Z3829,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1176 u95 95),(R Z2327 u125 125),Z3854⟩,⟨Z334,Z1406,(R u124 Z2690 124),Z3974⟩,⟨Z647,(R u98 Z1731 98),Z3177,Z4086⟩,⟨(R u82 Z909 82),Z2011,Z3582,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1213,Z2369,Z3902⟩,⟨(R u1 Z408 1),(R (R Z1499 u95 95) u125 125),Z2753,Z3998⟩,⟨(R u80 Z713 80),(R u34 Z1802 34),Z3318,Z4113⟩,⟨(R u18 Z972 18),Z2054,Z3635,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1232,(R (R Z2456 u47 47) u64 64),Z3925⟩,⟨(R Z510 u66 66),Z1530,Z2805,(R Z4039 u107 107)⟩,⟨(R u80 Z812 80),Z1866,Z3397,Z4134⟩,⟨Z1059,(R u98 Z2154 98),Z3724,Z1059⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1319 82),(R u98 (R u82 Z2586 82) 98),Z3952⟩,⟨Z565,Z1606,Z2965,(R Z4062 u121 121)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1923 34),Z3489,Z4164⟩,⟨(R u82 Z1107 82),(R Z2247 u60 60),Z3799,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1181 u95 95) u119 119),Z2333,Z3868⟩,⟨Z347,Z1455,Z2710,Z3980⟩,⟨Z656,(R u98 Z1737 98),(R (R Z3200 u61 61) u64 64),(R Z4097 u121 121)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2019,Z3596,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z139,Z1217,Z2377,(R Z3907 u107 107)⟩,⟨(R u1 Z424 1),Z1503,Z2778,(R Z4011 u121 121)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1813 34),Z3325,(R Z4117 u107 107)⟩,⟨(R u18 Z985 18),Z2065,Z3649,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1248,(R u111 Z2462 111),Z3930⟩,⟨Z519,Z1535,(R Z2882 u55 55),Z4043⟩,⟨(R u80 Z817 80),Z1881,Z3439,Z4140⟩,⟨Z1069,(R u98 Z2163 98),Z3738,Z1069⟩⟩,⟨⟨Z289,(R Z1337 u92 92),(R (R (R u115 Z2641 115) u119 119) u123 123),(R Z3958 u121 121)⟩,⟨(R u80 Z598 80),(R u80 Z1646 80),(R u124 Z3007 124),Z4067⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),Z3496,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1115 82),(R u124 Z2268 124),Z3809,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1190,Z2342,Z3879⟩,⟨(R Z377 u16 16),(R (R Z1473 u31 31) u61 61),Z2732,Z3986⟩,⟨Z666,(R u98 (R Z1745 u66 66) 98),Z3222,(R Z4103 u107 107)⟩,⟨Z948,Z2028,Z3614,Z948⟩⟩,⟨⟨Z173,Z1224,(R u127 (R u111 Z2416 111) 127),Z3913⟩,⟨(R u65 Z446 65),Z1513,Z2787,Z4019⟩,⟨(R u111 Z763 111),(R u98 Z1827 98),Z3337,(R Z4123 u107 107)⟩,⟨(R u82 Z1009 82),(R (R Z2114 u107 107) u121 121),Z3680,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1273,(R Z2512 u51 51),Z3939⟩,⟨Z531,Z1540,(R (R Z2906 u119 119) u128 128),Z4052⟩,⟨(R u80 Z821 80),Z1894,Z3458,(R Z4147 u121 121)⟩,⟨Z1076,(R u59 Z2186 59),Z3759,Z1076⟩⟩,⟨⟨Z309,(R u59 Z1351 59),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3964⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),(R u63 (R u59 Z3037 59) 63),Z4075⟩,⟨(R u18 Z890 18),(R u98 Z1949 98),Z3525,(R u18 Z890 18)⟩,⟨Z1129,(R (R Z2297 u47 47) u61 61),Z3823,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1202,Z2361,Z3897⟩,⟨(R u80 Z396 80),(R Z1494 u95 95),(R (R Z2747 u119 119) u125 125),Z3994⟩,⟨(R Z694 u16 16),(R u115 Z1791 115),(R (R Z3227 u125 125) u128 128),Z4107⟩,⟨Z960,Z2043,Z3619,Z960⟩⟩,⟨⟨(R u1 Z195 1),Z1228,(R u127 (R u111 Z2428 111) 127),Z3918⟩,⟨Z460,Z1525,Z2795,Z4030⟩,⟨(R u80 Z806 80),(R u98 Z1837 98),Z3378,Z4128⟩,⟨Z1038,(R u34 Z2125 34),Z3688,Z1038⟩⟩,⟨⟨Z249,(R u18 Z1297 18),(R u34 (R u18 Z2560 18) 34),Z3947⟩,⟨Z546,Z1546,(R (R Z2910 u119 119) u128 128),Z4056⟩,⟨(R u80 Z826 80),Z1905,Z3464,Z4158⟩,⟨(R u18 Z1093 18),Z2224,Z3764,(R u18 Z1093 18)⟩⟩,⟨⟨Z320,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u115 Z2679 115),Z3969⟩,⟨Z628,(R u98 (R u65 Z1695 65) 98),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R Z4081 u107 107)⟩,⟨(R u82 Z902 82),(R (R Z1982 u47 47) u55 55),Z3542,(R u82 Z902 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u111 Z2304 111),Z3830,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1177 u95 95) u119 119),Z2329,Z3856⟩,⟨Z340,Z1411,(R u124 Z2691 124),Z3976⟩,⟨Z650,(R u98 Z1732 98),Z3197,Z4090⟩,⟨(R u82 Z910 82),Z2013,Z3589,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1214,Z2371,Z3903⟩,⟨(R u1 Z417 1),Z1500,Z2755,Z4000⟩,⟨Z722,(R u34 Z1803 34),Z3319,(R Z4114 u107 107)⟩,⟨(R u18 Z974 18),Z2056,Z3639,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1233,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3927⟩,⟨Z512,Z1532,Z2859,Z4040⟩,⟨(R u80 Z813 80),Z1867,Z3399,Z4136⟩,⟨Z1063,(R u98 Z2157 98),Z3726,Z1063⟩⟩,⟨⟨Z281,(R u82 Z1322 82),(R u98 (R u82 Z2587 82) 98),Z3954⟩,⟨Z569,(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2989 u60 60),Z4064⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),Z3491,(R Z4166 u121 121)⟩,⟨(R u82 Z1108 82),(R u124 Z2261 124),Z3800,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1182,Z2336,Z3873⟩,⟨Z350,(R (R Z1469 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3982⟩,⟨Z658,(R u98 Z1739 98),(R (R Z3201 u61 61) u64 64),(R Z4098 u121 121)⟩,⟨Z917,Z2020,Z3602,Z917⟩⟩,⟨⟨Z159,Z1218,Z2378,Z3908⟩,⟨(R u65 Z434 65),Z1504,Z2781,(R Z4012 u121 121)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1814 34),Z3327,(R Z4119 u107 107)⟩,⟨(R u18 Z986 18),Z2068,Z3661,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1259,(R u111 (R u80 Z2465 80) 111),Z3933⟩,⟨Z524,Z1536,(R (R Z2883 u55 55) u64 64),Z4046⟩,⟨(R u80 Z818 80),Z1882,Z3446,Z4144⟩,⟨Z1070,(R u59 Z2173 59),Z3741,Z1070⟩⟩,⟨⟨(R Z296 u66 66),Z1341,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3960⟩,⟨(R u80 Z604 80),(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z3016 u121 121),(R Z4068 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1942 98),Z3498,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1120 82),(R u124 Z2269 124),Z3813,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨Z88,Z1191,Z2343,Z3881⟩,⟨(R Z378 u16 16),Z1478,Z2733,Z3988⟩,⟨Z671,Z1746,(R (R Z3224 u125 125) u128 128),Z4104⟩,⟨(R u115 Z950 115),Z2031,Z3615,(R u115 Z950 115)⟩⟩,⟨⟨Z184,Z1225,(R u127 (R u111 Z2418 111) 127),Z3914⟩,⟨(R u65 Z449 65),Z1514,Z2788,Z4021⟩,⟨(R u111 Z768 111),(R u98 Z1828 98),Z3339,Z4124⟩,⟨(R Z1021 u92 92),Z2117,Z3682,(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1285 u121 121),(R Z2539 u121 121),Z3940⟩,⟨Z536,Z1541,(R (R Z2907 u119 119) u128 128),Z4053⟩,⟨(R u80 Z822 80),Z1898,Z3460,(R Z4148 u121 121)⟩,⟨(R u18 Z1081 18),(R u59 Z2190 59),Z3761,(R u18 Z1081 18)⟩⟩,⟨⟨Z310,Z1381,Z2647,Z3965⟩,⟨Z621,(R u98 (R u65 Z1689 65) 98),(R (R u59 (R Z3042 u51 51) 59) u60 60),(R Z4076 u121 121)⟩,⟨(R u18 Z891 18),(R u98 Z1950 98),Z3536,(R u18 Z891 18)⟩,⟨(R Z1150 u31 31),(R (R Z2299 u47 47) u61 61),Z3826,(R Z1150 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1210,Z2363,Z3899⟩,⟨(R u80 Z399 80),(R (R Z1495 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),(R Z3995 u107 107)⟩,⟨(R Z695 u16 16),(R Z1794 u107 107),(R Z3228 u125 125),Z4109⟩,⟨(R u115 Z961 115),Z2047,Z3620,(R u115 Z961 115)⟩⟩,⟨⟨(R u1 Z200 1),Z1229,(R u111 (R Z2430 u107 107) 111),Z3919⟩,⟨Z486,Z1527,Z2799,(R Z4031 u121 121)⟩,⟨(R u80 Z808 80),(R u98 Z1839 98),Z3385,Z4129⟩,⟨Z1048,(R u34 Z2137 34),Z3716,Z1048⟩⟩,⟨⟨Z261,(R u18 Z1299 18),(R u34 (R u18 Z2561 18) 34),Z3949⟩,⟨Z550,Z1547,Z2922,Z4058⟩,⟨(R u80 Z827 80),(R u34 Z1910 34),Z3465,(R Z4159 u121 121)⟩,⟨(R u18 Z1094 18),Z2228,Z3774,(R u18 Z1094 18)⟩⟩,⟨⟨Z322,(R (R Z1393 u95 95) u123 123),(R u115 Z2680 115),(R Z3970 u107 107)⟩,⟨Z631,(R u34 Z1719 34),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),(R Z4082 u107 107)⟩,⟨(R u82 Z903 82),(R (R Z1983 u47 47) u55 55),Z3543,(R u82 Z903 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u111 Z2306 111),Z3831,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
