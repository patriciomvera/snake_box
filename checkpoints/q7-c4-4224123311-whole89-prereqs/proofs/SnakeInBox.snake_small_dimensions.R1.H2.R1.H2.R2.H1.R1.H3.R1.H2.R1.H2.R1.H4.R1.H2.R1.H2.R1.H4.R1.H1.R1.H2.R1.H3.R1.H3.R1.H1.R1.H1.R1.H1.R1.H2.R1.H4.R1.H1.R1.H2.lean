import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 7047028807) (lf 139104597410012) (lf 827459)) (node (lf 30238247673875) (lf 114912858284177) (lf 3440987) (lf 30238247673875)) (node (lf 15637815465) (lf 53332555817045) (lf 131951059927056) (lf 15637815465)) (node (lf 1098979476296319124) (lf 1630362445917470794) (lf 2064547) (lf 1098979476296319124))) (node (node (lf 4764917767) (lf 12175328513094859710530) (lf 3482023) (lf 15369617486)) (node (lf 1228942) (lf 119860928987282) (lf 3309929) (lf 1228942)) (node (lf 8633859947400709554314) (lf 139103053717661) (lf 15369175064) (lf 8633859947400709554314)) (node (lf 3959840811) (lf 132507057873069) (lf 16912859182) (lf 3959840811))) (node (node (lf 9731956875) (lf 7315628109) (lf 3457327) (lf 14630559834)) (node (lf 319523) (lf 52232641470487) (lf 3424627) (lf 319523)) (node (lf 1450033) (lf 12987084341976450695248) (lf 15033663584) (lf 1450033)) (node (lf 4362543153) (lf 13577380161132188794928) (lf 105565599039546) (lf 4362543153))) (node (node (lf 11879456911) (lf 114363102478478) (lf 3293509) (lf 15705350250)) (node (lf 1876141) (lf 15101272265) (lf 3473791) (lf 1876141)) (node (lf 7084346957107568115856) (lf 1941733) (lf 1597603) (lf 7084346957107568115856)) (node (lf 1876169) (lf 204517015322708) (lf 12885606464) (lf 1876169)))) (node (node (node (lf 1597575) (lf 14027399367) (lf 210015311609918) (lf 15704342595)) (node (lf 47832446984211) (lf 132506252353741) (lf 3318163) (lf 47832446984211)) (node (lf 58827831894059) (lf 123709890977997) (lf 10200834072) (lf 58827831894059)) (node (lf 11437260579666835947558) (lf 130307900137643) (lf 11677491246) (lf 11437260579666835947558))) (node (node (lf 11208351879) (lf 129207314784459) (lf 3277083) (lf 13825359950)) (node (lf 1843357) (lf 7852499029) (lf 3457387) (lf 1843357)) (node (lf 15906250925) (lf 6510338139) (lf 10201481240) (lf 15906250925)) (node (lf 1532082) (lf 139104396091565) (lf 1597494) (lf 1532082))) (node (node (lf 11745239183) (lf 14832771277) (lf 3424567) (lf 131956025983066)) (node (lf 1368227) (lf 12617996333166656897046) (lf 3277173) (lf 1368227)) (node (lf 62126769446929) (lf 15101272273) (lf 16107405424) (lf 62126769446929)) (node (lf 680003) (lf 132507057660081) (lf 12482953274) (lf 680003))) (node (node (lf 188435) (lf 53331750412365) (lf 3408207) (lf 1876082)) (node (lf 30239724199943) (lf 1794139) (lf 10470162448) (lf 30239724199943)) (node (lf 8855301943827363070096) (lf 1612345848116297798) (lf 14631067738) (lf 8855301943827363070096)) (node (lf 1026937276964864194) (lf 2007257) (lf 15369502784) (lf 1026937276964864194)))) (node (node (node (lf 1335443) (lf 15638077641) (lf 3162371) (lf 933955)) (node (lf 83573018345606) (lf 8265082710607389065360) (lf 3490145) (lf 83573018345606)) (node (lf 102815948431499) (lf 139103053766861) (lf 102264782405656) (lf 102815948431499)) (node (lf 1515577) (lf 129758144315562) (lf 119858445107246) (lf 1515577))) (node (node (lf 13356032135) (lf 8043708269824413548682) (lf 3260709) (lf 827478)) (node (lf 1581201) (lf 14832836821) (lf 3244397) (lf 1581201)) (node (lf 11142112670088899674126) (lf 6376087631) (lf 11678220334) (lf 11142112670088899674126)) (node (lf 2588730) (lf 9298240007367613317292) (lf 15033172022) (lf 2588730))) (node (node (lf 13892706443) (lf 44535523139655) (lf 3244349) (lf 15369764960)) (node (lf 19596607522) (lf 53332287348821) (lf 3449251) (lf 19596607522)) (node (lf 132504104607919) (lf 106993846205060452603936802) (lf 11678277678) (lf 132504104607919)) (node (lf 1728707) (lf 132506990543024) (lf 12483084346) (lf 1728707))) (node (node (lf 10134659219) (lf 62127843434513) (lf 3359063) (lf 933990)) (node (lf 10847144907794593103878) (lf 12765570287955625001034) (lf 102264245534736) (lf 10847144907794593103878)) (node (lf 63225610002451) (lf 1908841) (lf 1335398) (lf 63225610002451)) (node (lf 56630151012359) (lf 16443580633) (lf 12885835840) (lf 56630151012359)))) (node (node (node (lf 1543626759) (lf 1663051) (lf 3293443) (lf 13825130574)) (node (lf 6107389971) (lf 63228026216531) (lf 3408231) (lf 6107389971)) (node (lf 129204361715851) (lf 123709890928797) (lf 10201251864) (lf 129204361715851)) (node (lf 12953526441) (lf 1639370194860933196) (lf 11677777966) (lf 12953526441))) (node (node (lf 13624270987) (lf 6241755211) (lf 3162411) (lf 16107044950)) (node (lf 15100780689) (lf 48934106587207) (lf 3457393) (lf 15100780689)) (node (lf 96768768688294) (lf 70925010280529) (lf 1597596) (lf 96768768688294)) (node (lf 4228341815) (lf 62129722695729) (lf 15704342582) (lf 4228341815))) (node (node (lf 113811198697607) (lf 12322848423038629232654) (lf 3547567) (lf 15033319520)) (node (lf 1417385) (lf 53332287234073) (lf 3359103) (lf 1417385)) (node (lf 106114751733905) (lf 893029) (lf 12483584058) (lf 106114751733905)) (node (lf 1679555) (lf 1666395641519816754) (lf 16912957498) (lf 1679555))) (node (node (lf 14161207443) (lf 123709085573325) (lf 3490135) (lf 16913350762)) (node (lf 12416524455) (lf 14765744330) (lf 119856431841296) (lf 12416524455)) (node (lf 12416622771) (lf 16175145161) (lf 16107462768) (lf 12416622771)) (node (lf 113263053914246) (lf 139104597410012) (lf 1597526) (lf 113263053914246))))) (node (node (node (node (lf 1138823) (lf 5973352521) (lf 139104597410012) (lf 1597541)) (node (lf 47830433718291) (lf 132506252353743) (lf 3473755) (lf 47830433718291)) (node (lf 15637749897) (lf 53332555817037) (lf 9664610320) (lf 15637749897)) (node (lf 31339772796967) (lf 1630362445917470762) (lf 11677384750) (lf 31339772796967))) (node (node (lf 9597689991) (lf 12175328519691929477186) (lf 3514795) (lf 13825261646)) (node (lf 1286297) (lf 1744981) (lf 3342697) (lf 1286297)) (node (lf 8633913990596238000266) (lf 139103053652125) (lf 10201382936) (lf 8633913990596238000266)) (node (lf 483371) (lf 139104127639757) (lf 12482723894) (lf 483371))) (node (node (lf 113809185431691) (lf 14027432139) (lf 3506479) (lf 15369715802)) (node (lf 352291) (lf 47834326425623) (lf 3473779) (lf 352291)) (node (lf 35737416622097) (lf 12987084341976450662480) (lf 1876124) (lf 35737416622097)) (node (lf 11806492703664705568816) (lf 13577380161131920359472) (lf 12482797626) (lf 11806492703664705568816))) (node (node (lf 14026940559) (lf 114363102445710) (lf 3342661) (lf 16107044965)) (node (lf 1876149) (lf 15101272217) (lf 3506559) (lf 1876149)) (node (lf 8855234388183685070992) (lf 2007269) (lf 13825761358) (lf 8855234388183685070992)) (node (lf 1745101) (lf 16980549845) (lf 119859653066816) (lf 1745101)))) (node (node (node (lf 1204363) (lf 14564270279) (lf 8657969249) (lf 15705071722)) (node (lf 47832446984199) (lf 132505178579089) (lf 3375457) (lf 47832446984199)) (node (lf 1342104577880973346) (lf 139103322218715) (lf 10939990040) (lf 1342104577880973346)) (node (lf 11437260579666835947542) (lf 129207851638955) (lf 13087653934) (lf 11437260579666835947542))) (node (node (lf 13355835527) (lf 129207314800843) (lf 3178789) (lf 16913121358)) (node (lf 1253521) (lf 14564368595) (lf 3506539) (lf 1253521)) (node (lf 1433647) (lf 6510338135) (lf 16912678936) (lf 1433647)) (node (lf 1532074) (lf 132507057627309) (lf 13825065014) (lf 1532074))) (node (node (lf 13892722831) (lf 15906513101) (lf 3473719) (lf 14630666330)) (node (lf 1400995) (lf 12617996333166656798742) (lf 3309941) (lf 1400995)) (node (lf 132503030849709) (lf 123709823844560) (lf 1278066) (lf 132503030849709)) (node (lf 811075) (lf 132506789224625) (lf 123157785346106) (lf 811075))) (node (node (lf 3422740499) (lf 53331750412361) (lf 3440975) (lf 2064613)) (node (lf 56628540203047) (lf 51133398278219) (lf 10939924496) (lf 56628540203047)) (node (lf 1466419) (lf 1612345848116297766) (lf 15033172003) (lf 1466419)) (node (lf 1630279) (lf 2007225) (lf 12885737536) (lf 1630279)))) (node (node (node (lf 1597587) (lf 15638143177) (lf 3187075) (lf 1597554)) (node (lf 12416393367) (lf 8855446076609772716176) (lf 3514795) (lf 12416393367)) (node (lf 129205167038635) (lf 121510733389981) (lf 105563317338136) (lf 129205167038635)) (node (lf 35737953558553) (lf 129207784521898) (lf 123156980039726) (lf 35737953558553))) (node (node (lf 756688309946753158) (lf 8634004080183119200394) (lf 3309861) (lf 1876054)) (node (lf 1843345) (lf 16443449557) (lf 3342701) (lf 1843345)) (node (lf 11142112670088899641358) (lf 6376054863) (lf 1278006) (lf 11142112670088899641358)) (node (lf 4362592315) (lf 1974385) (lf 827446) (lf 4362592315))) (node (node (lf 113811198697611) (lf 12322848423588720623686) (lf 3350935) (lf 15033221216)) (node (lf 1384611) (lf 53332287348809) (lf 3187075) (lf 1384611)) (node (lf 132503030849681) (lf 125359560868002) (lf 442403) (lf 132503030849681)) (node (lf 1859779) (lf 132506722107568) (lf 128655343566906) (lf 1859779))) (node (node (lf 12013707411) (lf 62128917192781) (lf 3408215) (lf 2064486)) (node (lf 92370185240710) (lf 121510733439179) (lf 105562780467216) (lf 92370185240710)) (node (lf 102816485367955) (lf 62129454243913) (lf 15704342563) (lf 102816485367955)) (node (lf 56630687883271) (lf 16443580601) (lf 16913006656) (lf 56630687883271)))) (node (node (node (lf 2617368583) (lf 50033081294923) (lf 3326211) (lf 119860592590926)) (node (lf 18925174802) (lf 120410819158163) (lf 3424615) (lf 18925174802)) (node (lf 129205167022219) (lf 139103322218701) (lf 119856968712216) (lf 129205167022219)) (node (lf 12953526425) (lf 1639371844329701452) (lf 128654538260526) (lf 12953526425))) (node (node (lf 13624500363) (lf 7315497035) (lf 3359023) (lf 933974)) (node (lf 15101075613) (lf 48934106587159) (lf 3482023) (lf 15101075613)) (node (lf 96768768688270) (lf 106390194929471084095537232) (lf 13825704014) (lf 96768768688270)) (node (lf 4228341807) (lf 62129454063665) (lf 16107044918) (lf 4228341807))) (node (node (lf 13892968591) (lf 114912858300559) (lf 3178821) (lf 16913268832)) (node (lf 1482921) (lf 12691792317210304249880) (lf 3383707) (lf 1482921)) (node (lf 132504104607913) (lf 958565) (lf 12885426211) (lf 132504104607913)) (node (lf 1745091) (lf 1666395641519685682) (lf 12885450816) (lf 1745091))) (node (node (lf 14161436819) (lf 132505178595533) (lf 3539287) (lf 16107061360)) (node (lf 15637749927) (lf 120960977617098) (lf 123154966773776) (lf 15637749927)) (node (lf 12148170901) (lf 16175145129) (lf 933923) (lf 12148170901)) (node (lf 1646665) (lf 16980541676) (lf 14631329882) (lf 1646665))))) (node (node (node (node (lf 1204359) (lf 7047094345) (lf 1056831) (lf 1876163)) (node (lf 30238247673863) (lf 123709085573265) (lf 3490139) (lf 30238247673863)) (node (lf 8560118009301034123400) (lf 1567303803656110156) (lf 16912613392) (lf 8560118009301034123400)) (node (lf 31339772698647) (lf 1630362445917274154) (lf 102266258800686) (lf 31339772698647))) (node (node (lf 11208302727) (lf 120410416455883) (lf 3547567) (lf 128656685744206)) (node (lf 1286289) (lf 7852433491) (lf 3391851) (lf 1286289)) (node (lf 11879686315) (lf 8265136760400524181660) (lf 128653061865496) (lf 11879686315)) (node (lf 12550815914) (lf 139104127639725) (lf 12885426230) (lf 12550815914))) (node (node (lf 9731956871) (lf 14832738507) (lf 3522863) (lf 14630568026)) (node (lf 417827) (lf 52232641372183) (lf 3506547) (lf 417827)) (node (lf 62126769446959) (lf 15101305049) (lf 1278054) (lf 62126769446959)) (node (lf 12953518256) (lf 132507057856721) (lf 13087752250) (lf 12953518256))) (node (node (lf 14027202705) (lf 113813011087502) (lf 3162443) (lf 16108003440)) (node (lf 1026919682631073954) (lf 14564270233) (lf 3539327) (lf 1026919682631073954)) (node (lf 8855301943827497320592) (lf 57731273482311) (lf 704547) (lf 8855301943827497320592)) (node (lf 1876173) (lf 16980549813) (lf 123158187999296) (lf 1876173)))) (node (node (node (lf 1335435) (lf 15638012103) (lf 8657969217) (lf 16107044931)) (node (lf 10268893331) (lf 132506252353737) (lf 3440993) (lf 10268893331)) (node (lf 1342130966965346338) (lf 139103053766869) (lf 95667712540696) (lf 1342130966965346338)) (node (lf 11437260579666835849238) (lf 129758144512202) (lf 113261375242286) (lf 11437260579666835849238))) (node (node (lf 11208417415) (lf 120410416439435) (lf 3195173) (lf 14630469718)) (node (lf 1581209) (lf 14832804051) (lf 3539307) (lf 1581209)) (node (lf 26941189316623) (lf 6510338127) (lf 1277987) (lf 26941189316623)) (node (lf 12550815914) (lf 8855504637150434525356) (lf 704566) (lf 12550815914))) (node (node (lf 113811198713999) (lf 15906611405) (lf 3506487) (lf 16913219674)) (node (lf 1466531) (lf 12617996332616565440534) (lf 3342709) (lf 1466531)) (node (lf 106114751783081) (lf 1859683) (lf 2064540) (lf 106114751783081)) (node (lf 1630403) (lf 132506990739664) (lf 12483076154) (lf 1630403))) (node (node (lf 5570224147) (lf 62128917192783) (lf 3457359) (lf 15704342630)) (node (lf 56628003266567) (lf 6241869907) (lf 95667175669776) (lf 56628003266567)) (node (lf 32439284424723) (lf 1612345848116068390) (lf 15033720928) (lf 32439284424723)) (node (lf 56630687899719) (lf 1908953) (lf 128655746220096) (lf 56630687899719)))) (node (node (node (lf 873787397950750854) (lf 15638012041) (lf 3252619) (lf 2064451)) (node (lf 14563877015) (lf 1728595) (lf 3539297) (lf 14563877015)) (node (lf 102816082649227) (lf 139103053766813) (lf 13087473688) (lf 102816082649227)) (node (lf 12953526453) (lf 1941613) (lf 11677769774) (lf 12953526453))) (node (node (lf 900812294115631238) (lf 8634058123378647646346) (lf 3326245) (lf 835670)) (node (lf 1843393) (lf 14564368533) (lf 3285391) (lf 1843393)) (node (lf 11142112669538808283150) (lf 1843297) (lf 12483526714) (lf 11142112669538808283150)) (node (lf 4362592311) (lf 70926084186217) (lf 1876022) (lf 4362592311))) (node (node (lf 11745222791) (lf 12322848423588720623630) (lf 3375425) (lf 128657893703776)) (node (lf 1417379) (lf 53332287348761) (lf 3219847) (lf 1417379)) (node (lf 132504104607917) (lf 827491) (lf 1335350) (lf 132504104607917)) (node (lf 11953940565911115726914) (lf 1085497268139327664) (lf 131953878499386) (lf 11953940565911115726914))) (node (node (lf 14161191059) (lf 62128917192777) (lf 3424599) (lf 131957099724906)) (node (lf 95668720124038) (lf 120960977617098) (lf 13087408144) (lf 95668720124038)) (node (lf 98968060313746) (lf 1621353597059760200) (lf 15704809578) (lf 98968060313746)) (node (lf 113812943986823) (lf 134155989614776) (lf 13826023502) (lf 113812943986823)))) (node (node (node (lf 4764852231) (lf 58829979623499) (lf 3350935) (lf 123159127523406)) (node (lf 14765236372) (lf 981901281160872082) (lf 3457383) (lf 14765236372)) (node (lf 6862972516324592599178) (lf 123709890863261) (lf 123155503644696) (lf 6862972516324592599178)) (node (lf 12416524441) (lf 139104396091627) (lf 131953073193006) (lf 12416524441))) (node (node (lf 1171471) (lf 6241787981) (lf 3408175) (lf 2064470)) (node (lf 15100747921) (lf 48934106488855) (lf 3506545) (lf 15100747921)) (node (lf 96768768655502) (lf 12986944728738600517712) (lf 1278038) (lf 96768768655502)) (node (lf 4228309039) (lf 13577380161132188991568) (lf 933942) (lf 4228309039))) (node (node (lf 7600842263877932630150) (lf 113813078204559) (lf 3227973) (lf 835685)) (node (lf 1876137) (lf 15101272277) (lf 3408255) (lf 1876137)) (node (lf 132503030800529) (lf 1876195) (lf 12886237248) (lf 132503030800529)) (node (lf 1679561) (lf 1666395090623021106) (lf 13087801408) (lf 1679561))) (node (node (lf 954848893111279762) (lf 123709085573321) (lf 3178841) (lf 16913399920)) (node (lf 12416589993) (lf 14698561738) (lf 9664512016) (lf 12416589993)) (node (lf 16443154611) (lf 15638012073) (lf 1335410) (lf 16443154611)) (node (lf 5436416071) (lf 16980541660) (lf 15033172035) (lf 5436416071))))) (node (node (node (node (lf 1335431) (lf 7047159881) (lf 778303) (lf 1597542)) (node (lf 47832447000599) (lf 132505178595473) (lf 3244381) (lf 47832447000599)) (node (lf 1400875) (lf 123709890978005) (lf 10470227992) (lf 1400875)) (node (lf 30239992635415) (lf 1630361895557480490) (lf 105564793733166) (lf 30239992635415))) (node (node (lf 10134610055) (lf 129206509478091) (lf 3383707) (lf 131955220676686)) (node (lf 1581213) (lf 6241853525) (lf 3441003) (lf 1581213)) (node (lf 15906218155) (lf 9298167940976408625308) (lf 131951596797976) (lf 15906218155)) (node (lf 12550815914) (lf 139104396091597) (lf 548918) (lf 12550815914))) (node (node (lf 113809185431687) (lf 15906480331) (lf 3408183) (lf 128657491050586)) (node (lf 811043) (lf 12617996333166656897094) (lf 3178869) (lf 811043)) (node (lf 62125695688721) (lf 15101305041) (lf 15704752234) (lf 62125695688721)) (node (lf 614467) (lf 132507057856689) (lf 113262180548666) (lf 614467))) (node (node (lf 1204243) (lf 1712209) (lf 3359055) (lf 933989)) (node (lf 1368103) (lf 1008925627771322520) (lf 83572547584016) (lf 1368103)) (node (lf 8855301943827497287824) (lf 57731273252903) (lf 1335382) (lf 8855301943827497287824)) (node (lf 1876181) (lf 2007273) (lf 12885729344) (lf 1876181)))) (node (node (node (lf 1597579) (lf 14564335817) (lf 8657838145) (lf 16107724912)) (node (lf 10268893319) (lf 132505178546321) (lf 3473761) (lf 10268893319)) (node (lf 102816082665643) (lf 121510733455517) (lf 10200989720) (lf 102816082665643)) (node (lf 11437260579116744491030) (lf 129758144512170) (lf 11677646894) (lf 11437260579116744491030))) (node (node (lf 13355901063) (lf 129206509461643) (lf 3227941) (lf 15033172054)) (node (lf 1843353) (lf 16443416787) (lf 3178861) (lf 1843353)) (node (lf 11142112670088899674150) (lf 6376087639) (lf 1335452) (lf 11142112670088899674150)) (node (lf 12550815914) (lf 9298226494919463764140) (lf 14630469686) (lf 12550815914))) (node (node (lf 11745222795) (lf 1695823) (lf 3522871) (lf 15033213024)) (node (lf 1859747) (lf 1777753) (lf 3252619) (lf 1859747)) (node (lf 132503030849705) (lf 63229100089443) (lf 11677319203) (lf 132503030849705)) (node (lf 1663171) (lf 132506990739632) (lf 15369453626) (lf 1663171))) (node (node (lf 417811) (lf 53331750412305) (lf 3490127) (lf 16107044966)) (node (lf 56628540137479) (lf 6241869899) (lf 9664118800) (lf 56628540137479)) (node (lf 63225878470707) (lf 1612345298024710182) (lf 835619) (lf 63225878470707)) (node (lf 56630687948871) (lf 1908921) (lf 131954281152576) (lf 56630687948871)))) (node (node (node (lf 1105927) (lf 8560262142083443769480) (lf 3260675) (lf 2064579)) (node (lf 7969822186296669536392) (lf 63227757764691) (lf 3162467) (lf 7969822186296669536392)) (node (lf 129205167055019) (lf 139103322218709) (lf 113259898847256) (lf 129205167055019)) (node (lf 12416622745) (lf 62129722712141) (lf 15369355310) (lf 12416622745))) (node (node (lf 11476787339) (lf 5436448843) (lf 3211559) (lf 15704342614)) (node (lf 15100780697) (lf 16443482325) (lf 3375473) (lf 15100780697)) (node (lf 97318524510351) (lf 53332555800657) (lf 12886179904) (lf 97318524510351)) (node (lf 4362592303) (lf 62129722695761) (lf 835638) (lf 4362592303))) (node (node (lf 13892706439) (lf 12322848423588720590862) (lf 3522881) (lf 131956428636256)) (node (lf 1482915) (lf 53332287332377) (lf 3416479) (lf 1482915)) (node (lf 132503030833297) (lf 860261) (lf 12482723875) (lf 132503030833297)) (node (lf 1646787) (lf 1666395641519816786) (lf 12483182650) (lf 1646787))) (node (node (lf 12013723795) (lf 62128917192721) (lf 3473751) (lf 15704408170)) (node (lf 11879653543) (lf 14765744338) (lf 113259361976336) (lf 11879653543)) (node (lf 102266595197074) (lf 1621357445551784008) (lf 16107044899) (lf 102266595197074)) (node (lf 109964519030918) (lf 139104664527069) (lf 704579) (lf 109964519030918)))) (node (node (node (lf 2617434119) (lf 58829979639883) (lf 3416479) (lf 13825253454)) (node (lf 1237135) (lf 116562394103954) (lf 3260777) (lf 1237135)) (node (lf 8633913991695816810658) (lf 139103322218653) (lf 10201374744) (lf 8633913991695816810658)) (node (lf 1531963) (lf 132507057873101) (lf 11677876270) (lf 1531963))) (node (node (lf 43433863553039) (lf 7315529805) (lf 3440943) (lf 123159932829786)) (node (lf 1008911880117485712) (lf 52232641470535) (lf 3391859) (lf 1008911880117485712)) (node (lf 96218677297294) (lf 12987084341976450695256) (lf 14631010394) (lf 96218677297294)) (node (lf 1581121) (lf 13577380161132188991536) (lf 2064438) (lf 1581121))) (node (node (lf 9731956873) (lf 114363102478534) (lf 3260741) (lf 1876070)) (node (lf 1482925) (lf 14564368537) (lf 3441023) (lf 1482925)) (node (lf 132504104607889) (lf 1908965) (lf 1597475) (lf 132504104607889)) (node (lf 1745097) (lf 2007157) (lf 113262583201856) (lf 1745097))) (node (node (lf 1237015) (lf 132505178595529) (lf 3391835) (lf 2064498)) (node (lf 11879653513) (lf 1810525) (lf 128652524994576) (lf 11879653513)) (node (lf 16443187381) (lf 1925227) (lf 2064419) (lf 16443187381)) (node (lf 5973286983) (lf 16980476124) (lf 15033983072) (lf 5973286983))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a060a381490b0d 0x1a04276814509e5 0x9b419682528d03 0x1a1610781e88d07) (w 0x1a1e132820904c1 0x126c21fc4d1087d 0x1a2e26d84548d13 0x160a22bc42508ad)) (q (w 0x1232346c1b7036a 0x1364204468f89a2 0x136c26c4427884e 0xd0c26cc4090916) (w 0x118424484328d23 0x1272349c1d501a2 0x1a5e1b786958842 0xbd221dc68b0875))) (q (q (w 0x45c0d3468b8456 0x73c0e9838c8d33 0x1a7612186848d37 0x10cc068469f84c6) (w 0x117426784b08867 0x6c21ccc1d50732 0x344217841508a2 0x105608b813e8363)) (q (w 0x70a217c0eb025d 0x138c2044451828a 0x1a8613b83428963 0x168a351c05b0279) (w 0x18b20d9c1b3036a 0x18fa194c3290656 0xca6194862f065e 0x4c234fc69f04c9)))) (q (q (q (w 0x49c1fd46a58212 0x179418585f28d4f 0xe741e646a98bc6 0x1ab61ce838c8d57) (w 0x1abe2fc85670029 0x1ac62c1805b0b55 0x16a42aa804f0029 0x124c24846b38b06)) (q (w 0x11b625d846c8d6b 0x11ba35bc2e307e9 0x110e221846f8926 0x1ae629b840f0a81) (w 0x1aee2e0840f0b95 0x1af631f840f0bc5 0x15a62fd85690029 0x16062c086170029))) (q (q (w 0x15762ee855d0029 0x185e2b685ff0029 0x15662e285590029 0x1afe184827d03d1) (w 0x7a226fc4df0811 0xbe2360c31b062e 0x108422046c3844a 0xd841b183fa8d8b)) (q (w 0x185c028861c8d8f 0x186402880148d93 0x1b2419585f90ace 0xcb4199862e8d93) (w 0x164a364c6c90d97 0x163a366c61d00b6 0x1b34195861900b6 0x1b3e13c81e88d9b))))) (q (q (q (q (w 0xbd2368c5e90bbe 0x113217ac1cf03a2 0xd8c1fc444d8846 0x134423a46d386c2) (w 0x11c626d84708dab 0x15562d485550029 0x102422084bb09c1 0x111236bc1330883)) (q (w 0xc440f44425884a 0x1b66238848a888b 0x16c05046db8596 0x108c24883408dbb) (w 0x1b7e02d813a8847 0x159e319856701c9 0x10d2370c45b03a9 0x6aa20ec0d1083a))) (q (q (w 0x1e417b4435821e 0x172c19585c88dc7 0x1b9e0de85868dcb 0x1ba62ef85a500b6) (w 0x1ba40db81b50d61 0x1ba60a881c48d63 0x119a375c30b05ed 0x135c23f446789b6)) (q (w 0x11da239c47308ff 0x10fc22444db8d2a 0x7da224c133087f 0xa6432246ed839a) (w 0x4540d546ef8ce2 0x15442c580148de3 0x17d42b180148aa3 0x1bce1a786548ac7)))) (q (q (q (w 0x1bd602981150275 0xf4a271c49309c5 0xa4a37bc20f0426 0x98c132820f0486) (w 0x12e621084b88df3 0x1bee0ef81e30525 0x5ac0b781a90b95 0x1bfe0a181c28dfb)) (q (w 0x196a380c29505f9 0x134426047038656 0x1c1e07e81608e0b 0x1c2608481ab0b91) (w 0x1c2e2d780eb0c89 0x1c360e781d105f9 0x6a2387c361075d 0x1c0c31e471182f2))) (q (q (w 0xf7415f836e8e07 0x107c21084bf093a 0x6a215fc4470896 0x134c208442182d6) (w 0x344000842b093b 0x1c5626b84be8e27 0x1bf632c86fd0b61 0x126625f84d70931)) (q (w 0xb0416283dd06de 0xafe15f818e8583 0x104400042c18582 0x82437642c58826) (w 0x104e01782628823 0x982371c6e30141 0x48a208c2650822 0x135c21e4717824a)))))) (q (q (q (q (q (w 0x4fc38b813c8e33 0x1c6e15683268e2f 0x4fa38ec0770351 0x1c5c38fc0c90196) (w 0x1c860ad81c48e2f 0x4d2391c27f03d1 0x1ec0d4472581d6 0x1ca61ae83528e4f)) (q (w 0x8ac132472b819e 0xf4410882908e5b 0xe41c9472f879e 0x6a408e4731806e) (w 0x187419586188e67 0x1b2c194822b0e6b 0x1ce618a853a8e6f 0xe741c7473b85ee))) (q (q (w 0x1cfe1ef83f88e7b 0xff23a0c0310279 0xe741fc474387be 0x16c419585ac8e8b) (w 0x147405185408e8f 0x1d2e0b783dc8e93 0xbf40e8872b0725 0x1ca23a6c3290e6e)) (q (w 0xca439b82fd03a2 0xe341d287328e53 0x4403d874d0e52 0x15c02d82fd0d92) (w 0xca439b870300a2 0x7a418682f8874b 0x7341c683610746 0x1b2613282610412)))) (q (q (q (w 0x1b22222c30d0889 0xe9413281cd0e56 0xe9619487370e06 0xe94364c6cb0e69) (w 0x1c962038724874b 0xbc357832b0c2d 0x1cce18a82f68e53 0x1cfa25fc719097d)) (q (w 0x12a239ac3d7072a 0x3dc09d47378976 0x3dc01680f28e9b 0xfe207bc13b027e) (w 0x135c252474f872a 0xbe23a8c44709af 0x1c0c3198753888a 0x98410481cd0652))) (q (q (w 0x1d4a3aac6c904ca 0x8243aa832b0ca2 0x1c0c1328261039a 0x2823aac6c90652) (w 0xabc1fe4757805a 0x1d6e1fe87028eb3 0xbdc3aec2af053d 0x1d540e786e30eb6)) (q (w 0x1c5c2c9475b8652 0xd3c15f80e701d6 0x101c329865902de 0x1fc1d28655045a) (w 0xca43aa80a10b62 0xafe372832b0d92 0xeb4372c27f04c5 0x6ac03b81270e52))))) (q (q (q (q (w 0x8b411283a50352 0xcac32884450d92 0x1d6c0508703039e 0x1b2615f83290eaa) (w 0x1b2636483fb0e05 0x6a403b817d02e9 0x15b405082bf0d92 0xf241d642bf8656)) (q (w 0xbdc3ae83fc8adb 0x1c0c29e83150dc6 0xafc3aa81cf0652 0x18d41a7863a857f) (w 0x1ca6053853c8d93 0xe0426084d1094d 0xc5429e44c187ae 0xca6194870305f2))) (q (q (w 0x1c22381c7190949 0x18dc36586cd020e 0x18da384c2bf074a 0x1d1a364c3a50d92) (w 0x129420f843d0e4a 0x86438486c9070e 0x18dc01e86350652 0xafc36586cd074a)) (q (w 0x19641a782c08653 0x1b3420380eb0dfa 0xcac32a8333057e 0x119215fc3a50652) (w 0xafc2d842c189a6 0xcac32983290656 0xc1c35f42bf8652 0xe96141834a8653)))) (q (q (q (w 0x107e02b805b0aa1 0x1402232c3e307f9 0x514252c59d0286 0x1a0425246bf8256) (w 0x1b2608381ae894b 0x14da365c0570ead 0x134424d46cd8152 0x177413e86d08937)) (q (w 0xc240f444d18bbe 0x1bf615881e88da3 0xbda384c05b04c1 0xb840f44719848a) (w 0x1b4618386d08e4b 0x5923a3c1a90b81 0x17b20b2c16701b2 0xe020b3c5eb069e))) (q (q (w 0x9f436747358e6a 0x1d5602d82648d9f 0x142e28a850b0029 0x754000849d08b5) (w 0x34e069801488b7 0xfe224ec28d03d1 0x103c2f945158566 0x12f624984bc8eaf)) (q (w 0xbe23adc30b0b41 0x6aa3afc3110452 0x8ac12f411b8236 0x1d8e18583fc8ec3) (w 0xcfa38cc71905f9 0x11fc26e44d989b2 0x116a3b2c40905e2 0x9341d747678436))))))) (q (q (q (q (q (q (w 0x6ec0d485a2875f 0x1da60ad83ce8377 0x1dae16586d90685 0x1272392c2dd0e49) (w 0x4a41d742898512 0x120a1d7c3d3079a 0x4fa24ec4a90976 0x124c26244a98e9a)) (q (w 0xe3225dc48507ae 0x1db6113874d8746 0x11e2248c4bd0921 0xe742d0444d889a) (w 0x11d4347833e897b 0x1a3e13683bc88eb 0x138e20484e308f1 0x75226ec4dd0811))) (q (q (w 0x144050446388c6 0x1dc6057850c8edf 0x14c223cc49308f1 0x116422747738642) (w 0x10240c584e5089f 0x984015825e88b3 0x28401782648eeb 0x11d623a82ca8eef)) (q (w 0x7de12f877503ed 0x14c23bcc0b50b0d 0x1b54164477b8152 0x11740ea448d891a) (w 0x1df611381f688bb 0x7523bfc1e90d9e 0xddc1b4446188c2 0x121624984848f03)))) (q (q (q (w 0xe3c1c6803b0461 0x1e0e18b83f88927 0x1a0a3c2c1ef04a5 0x2ec298468383de) (w 0x1cae0e9872a8177 0xa7207ac0c901e9 0x7340fc429d83a2 0x5d6066817483f3)) (q (w 0x47a08ec0cb0239 0x32c091411f8196 0x48606581208247 0xa7a118c1cf0461) (w 0x744150429f83a2 0x3ce06480f28543 0x8d20bbc0cd02ed 0xd841d64235839e))) (q (q (w 0x8ce0e78232875b 0xec234ec1cf0d39 0x6fc25243b186c2 0x107e028841e894b) (w 0xd4a3aec1d10eb9 0x71c1114353819e 0x8860e382208447 0xdd2086c0c30219)) (q (w 0xd5c1bb437586ae 0xf861ad83e086ef 0x42a1cdc3590735 0x304078410b8186) (w 0xd46063835081e3 0x1a822b6c3610ad9 0x1c7c07b46a18816 0x1c7e061871281ef))))) (q (q (q (q (w 0x1d9a3b5c32b0ed5 0x10640004767838e 0x106e20d80008833 0x342000c4170001) (w 0x10b406844178856 0x34621880d08857 0x10220eac45f03a9 0x1384204442d89ca)) (q (w 0x10c626984968813 0x10aa21cc4d30871 0x133c22e442b89aa 0x117e25a849e88bb) (w 0x342000c4b50001 0x12d40ea40d1896a 0x1066244841883ab 0x106a230c48908c1))) (q (q (w 0x32400a441b88a6 0x35e06b80148193 0x52067c0cf0029 0x33400a40cb8196) (w 0x35606a8014819b 0x52229c5710029 0x15e400a44898afa 0x127e2978014892f)) (q (w 0x5225ac5750029 0x1c072401589d6 0x3600680e4800f 0x392008c01101c9) (w 0x72c1a840e58ac2 0x74c1a9435186aa 0x33e0e980ce86a7 0x15b2072c60501c9)))) (q (q (q (w 0x181c22944cf8496 0x1226309848888a7 0x127a24bc60f092d 0x182c25a449f8a72) (w 0x5627a8014896b 0xda20ddc1bd0375 0x87c3c244d389b6 0x136e23f846889ab)) (q (w 0x138600680070199 0xffa272c24d07a1 0x109c22a44eb874e 0x13ae18d84ea8a5f) (w 0x8d22b0c22503ed 0x15b6131825f0072 0xf341e981290e1d 0x15d601b81208ae3))) (q (q (w 0x15422bcc52f0385 0x15f60068011000e 0xbda302c24b07fd 0x1c142354785852a) (w 0xbc23c4c3d70f0f 0x6642be44db89b6 0x98a3c5c597032a 0x1e3601c80030dda)) (q (w 0xec23c7c1f7046a 0x21c16443b1824e 0x1e4e1ef83d68f23 0x128a250c4610941) (w 0x1cdc23b47958836 0xd3c16383810f2f 0x1e6614c821f03de 0xbda3cdc22b05f1)))))) (q (q (q (q (q (w 0x86417c479d8556 0xf4132479f84a6 0x1e8e1f183f88f43 0xf3225dc4bb05e1) (w 0x9141c647a586e2 0x1ea617f83fe8f4f 0x106a2bec5970af9 0x1d923d5c46300d2)) (q (w 0x94419d4765843e 0x11fc35a82c705e2 0x137c26e84b10daa 0x1eb61ce83fe8677) (w 0x166c10f834f0701 0xcea3d7c395073a 0xc8c0f4433b8532 0x107425943218642))) (q (q (w 0x145615885148f63 0xf3a3d9c17d0351 0xf4a3dac3d10422 0x8e412947b782be) (w 0x6420d47b9847a 0x121c182401984ae 0x91c119430588ba 0x121e136869088bb)) (q (w 0x1eee1cf82290719 0xe62111c22304a5 0xef61de83998482 0x1ef612082390701) (w 0x16843dfc3150a61 0x1f0e20e84a28f83 0xbda3e2c39d07f5 0x108c25847c7888a)))) (q (q (q (w 0x1f2617f82f68847 0xffa3e5c21905f9 0x123419f47cd888a 0x1e963d28368891b) (w 0x1f3e10782130d55 0xb1a3e8c4550385 0x1c9c14f47d383de 0x1f5e18f85308fab)) (q (w 0x1f661ff824705f1 0x8cc17c47db8b42 0xbdc14f800b0fbb 0xe7439584928fbf) (w 0x1f8620e84cc8927 0xc4e189830f03d1 0xe341c9824d0761 0x88c16086e08763))) (q (q (w 0xb4c0f782390447 0x163c153826d0d06 0x167413683410686 0x12c423686b50f5a) (w 0x16242ca85990812 0x164c2d087bf06fe 0xe9c1fc47e38b22 0xa5410c87348fcb)) (q (w 0x1c1426b82f705f2 0x1cd61a784df09ba 0x16442cd859f0b32 0x1fa63a183da8fcf) (w 0x1f8e3f187e70b41 0x1f9e2c3819b0a19 0x1f062c887c10fc5 0x7a23f1c39f0719))))) (q (q (q (q (w 0xb7c0f447eb86f2 0x92434247ed85ca 0x8a43a646858562 0x1fbe1f283fc8e9b) (w 0x1e7a3f8c7850599 0x42a3cfc58f03de 0xf5a085c4170872 0x1fc23f9c4df0e0a)) (q (w 0x11ac28686d5010e 0x160c3cf81ef015e 0xd2c133858f0b32 0x1f042c885a10616) (w 0x1c9418487da88d7 0x162c2c887c108d6 0x1ac3f443098b2e 0xcdc16984630032))) (q (q (w 0xa640f782c7059a 0xbfc2a785890b2a 0x164c2c783010606 0x12c423c846f0b42) (w 0x167c18484df0e0a 0xdc4355446b8b32 0x99c136836d0b3a 0x118c3b38019003e)) (q (w 0xb4c16880690436 0x7bc19d82f1059a 0x153c2c485950532 0x12c4242847908de) (w 0x167c18484df0936 0x86e1f2857c80d3 0x166423580690b1d 0x1dc2034c5930b42)))) (q (q (q (w 0x11e41668583010e 0xa642cc81ef0962 0x163c034859f0612 0xe041ca87a880d3) (w 0x137426b8599069e 0x1a42cd821f0b3e 0x163a19dc5a10612 0x167c19d87650532)) (q (w 0x1a618480690b36 0x1eb2184c7ef0af9 0xa643e9433b85fe 0x7a2271c4e308d7) (w 0x11141fe47678492 0x1e7e1d483fa8ee3 0xbe23d4c7d70695 0x1c0416343b18762))) (q (q (w 0xb3c26c47c188e2 0x97c10581f68fa7 0x1a2e155868a8faf 0x164a3edc2b307f9) (w 0x49c08e47d38fa6 0x1fc61f183fa8fd3 0x88637082c10441 0x7a2160c3e107ad)) (q (w 0xf941fd47f587c6 0x1e4616a87908fef 0x7a23fcc46503d1 0x1f9a3d1c4450f46) (w 0x13641dd82d50386 0x109c24584550682 0x9cc11047e78322 0x8ac1d842218682)))))))) (q (q (q (q (q (q (q (w 0x122c11082f08ff7 0x109c23f82d305a2 0x16542ce84dd09b2 0x88614c80690b12) (w 0xfea3fec3df07e9 0x16841ce86ab07ce 0x8861bf858f0442 0x88611082670845)) (q (w 0xb140f9808b0599 0xbc40b8821d0dc2 0x11fc16982d107ba 0x137426c86d50e0a) (w 0x8842cd834f09be 0x153c2c485950532 0x7ce2c785830b32 0x47410ec72705f9))) (q (q (w 0x9843ba80370aa2 0x8ac1c9838d024e 0xd0424883c08443 0x1e2c0e2814108ff) (w 0xa04340847e8923 0x16743fd84910ea6 0xe4c09383950b16 0x1634115838d04ce)) (q (w 0x12f42cb835300d2 0x1634115838d0442 0x16442cb835300d2 0x8862c9859f03e6) (w 0x1f9c380879307e9 0x7ac1b484df0e0a 0x162c0fb825f041a 0x16642cf80690b1a)))) (q (q (q (w 0xd4e26f849b0b1e 0x75415c84c90581 0xcfc1db82d106d2 0xe5c3d181fb0682) (w 0x8941c085a1072a 0x165c2c583530432 0x1a42c685890b2a 0x1c1424d834f0b1e)) (q (w 0x122c26e84d709be 0x167c2cd8599084e 0x1efc2b841d58b3a 0x7dc0ee837905f2) (w 0x1e8c2d042b98b16 0xe041ca83cd06f2 0x75415c8219044a 0x1a42c685970b16))) (q (q (w 0x166426e84d7069e 0xd020eac59f0b36 0x109c24581d504ce 0x1f4c0f985910442) (w 0x9820eac59f0b26 0xac434541f3806e 0xae611387e28443 0x1bf21a9c21904c1)) (q (w 0xbcc1fe4397848a 0x11fe12383cc876f 0x15c2248c27b0e45 0x12f60f4827f06f2) (w 0x7a2345c1dd0ef9 0x1b861ce87cf0a2a 0xbda23fc47f0ae1 0x843d5429b8536))))) (q (q (q (q (w 0xd0c16482c704ea 0x109c258848b08f2 0x16242ca833b0b3a 0xc0418185a10a9e) (w 0x163c14c859303aa 0x116a13ac5910b3e 0xf7401081ed00d6 0x11e438a82c9058e)) (q (w 0x16641a784b109ba 0x16242ca82750b36 0x75418083030a9e 0x167c2c782990b26) (w 0x22c20d406b8b22 0xd942c182cd0112 0x11e438a83bd0582 0x109c25884dd096e))) (q (q (w 0x153c1bf833b0b3a 0x132c23185a10532 0xc042c4859508c2 0x16640ea85930606) (w 0x137438a82c084eb 0x166413a859b069e 0xcdc16984610996 0xc042c7829900d6)) (q (w 0x16242ca85910606 0x1ae2cf81d50b26 0x166a13ac2ff0f09 0x75417f879b0e6a) (w 0x1a42c6806b0b42 0x98a034c59f0b32 0x7d4131406b8096 0xcde14c82c883ab)))) (q (q (q (w 0xb3219dc299058d 0x1a21b2c2f108e6 0x82c2b640698ef6 0xf341f88402877b) (w 0x1f3c2b6441b874e 0xef222dc1dd0416 0xfea1dec1dd0dc2 0x153e355839d07e2)) (q (w 0xc222b8c3f107f9 0xf341e983a902b6 0x9341fd43098ae2 0x162c10983f103d2) (w 0x16622b8c2b10b2e 0xf341ca858f0f32 0x153c2cd83090ae2 0x16742078587059e))) (q (q (w 0x1fd22cac5a10816 0xffc37ec3fd074e 0x1c062cb858b06f2 0x1e2c2be83e507e9) (w 0xf341e983a902b6 0xfec0aa821a82b7 0x712391c3d10437 0xea41e387358f16)) (q (w 0x1c8e0ad837b0e46 0x161c39185950b3d 0x1684205859d081e 0x1dee1f284028b2b) (w 0x9241fd82b703d1 0x162c10883c50e02 0x1da410d47018b2e 0xea439a421b879e)))))) (q (q (q (q (q (w 0x1654380821b0792 0x167420785870b1a 0x16442c985a10816 0x165620687788437) (w 0xe8c1fc470180d2 0xe8e39283f1068a 0x1c0603487010435 0x136e10f84db09a9)) (q (w 0x134a380c7010b39 0x166c0f7846b069e 0xf341b883a30b32 0x1c941d3858f0b3e) (w 0xe8e2cb858b059e 0xfdc1fa80b30e0d 0xf341e9815b0752 0xe8c1a586c106f2))) (q (q (w 0x16342c885970b16 0x1c042d080690436 0x135423784aa82b7 0x1d142c787af0b36) (w 0x16341f1859907f2 0x162c144831704ce 0x1c040ad859f0b2e 0x1a410d85910b42)) (q (w 0x86e227818c82b7 0xe8e0f4824d0799 0x165c2c583bd0ae2 0x103c2c383090562) (w 0xef6205859d0b42 0x9ec13f86850ff1 0x165c2c583bd09a7 0xef6205859d0b42)))) (q (q (q (w 0x7a41f1877307f9 0xef4391827b04fe 0x102c2c3859d0b42 0x1a42cb858b081e) (w 0x106c2ce43bd82b6 0x9e405d8587081a 0x162c17087250d82 0x164c0ad80690b2e)) (q (w 0x16843d485a1077a 0x167205dc3bd0b26 0x2ec14185918b2a 0xef42c9815b00d2) (w 0x7bc04386da8177 0x9bc2cc8583067a 0x161c16787b709da 0xb94286858f081e))) (q (q (w 0x11142b8840b0b3a 0x165c2c5830905fe 0x102c2ce840f0b0e 0x1e740f4415b8b42) (w 0x1a141ff83a7067b 0x16742d0815b041e 0x1a42cb858b0816 0xa7a0adc58d0176)) (q (w 0x1f6439243bd80f6 0x168418585970b16 0x56e0ad85930176 0x161c2ce87bf0611) (w 0xc262d0840f0816 0x164c392830b0d85 0x165c2c585a10612 0xc260ad80bb00d2))))) (q (q (q (q (w 0x7a2276c2790e49 0x168413d850d8fb6 0x13b42c9840b0b3a 0x162c184820f0d0a) (w 0x56e0ad80690b2e 0x161c2ce87230b41 0xd2a184c40f0816 0xc242b8c5930eb6)) (q (w 0x161e0ad80bb00d2 0xffc1d3839d0fbd 0x16843df83fd07c6 0x1a4205859d0176) (w 0x1644034458d8b26 0x1064265458f8b1a 0x16561f187628b23 0x16842c6858f0512))) (q (q (w 0x161c05d85970b16 0x163622287f88b0f 0x16742d0827b04fe 0x165c2c5840b0612) (w 0x16822b8c5710613 0x1b3c13e83070ff2 0xc242c9857104f2 0xe92183c5970b16)) (q (w 0xc1c2c343098616 0x1a603480bb02b6 0x43205dc17f07f5 0x14ca086c4170872) (w 0x9bc0adc4ef014a 0xc1e16a85ac82ff 0x7a21d2c08d0a1e 0x6aa18cc31d0632)))) (q (q (q (w 0x342aa431d822e 0x1e7221cc5b50022 0x54409c45718562 0x10e600384388b0f) (w 0x4fa2c7c08d0141 0x98a254c4a901e6 0x86412c459380b6 0x1fc05087c1007a)) (q (w 0x119c16781ef0596 0x166601786ec8b2f 0x1ac42c980a10416 0x167634681bf0b56) (w 0xbdc2d0c2ff067d 0x165c163848b052a 0x16c22cbc1ef059e 0x86413782f9068a))) (q (q (w 0x12412c825709de 0x14ca361c0a1007a 0x1e414f46db8152 0x1684361857105ee) (w 0x11dc238846d0916 0x101416785b10b2e 0x1b6c0f7868d080e 0x1a7c10785988b2f)) (q (w 0x16ac358859d0142 0x6fc2da85a90b2e 0x6fe2d685b70ae2 0x8d22b8c71d0365) (w 0x165e2c982650486 0xd3c2358797070d 0x87c16785bd0b6e 0x16e42cb85ab0b33))))))) (q (q (q (q (q (q (w 0xbc0d58107022e 0x2542b880910006 0x16bc34681b3080e 0x1aca2b8c5ad037e) (w 0x6cc2b880550e3a 0x14ca2b8c68d036e 0x41c2cc459d8146 0x16bc2d585ad080e)) (q (w 0x6ca0dfc5b9037e 0x1a3436e81bf0356 0x91c11841bf8ae2 0x6fa203c393071e) (w 0x6fe0d9868d063a 0x24221cc5b50871 0x1a543d24571805e 0x16863a8818c8b33))) (q (q (w 0x5d224cc49907ad 0x109409846c382fa 0x1c1e18a85408e03 0x1d9a391c0770199) (w 0x82417e82f9055a 0x1cd6053853a8413 0x1d6e06580c9027d 0x1d8e0e681cf0ea9)) (q (w 0x50c32b828709f5 0x1fa41c64767828a 0x1c0c1c247698726 0x1126224818e8ee7) (w 0x826132820904c1 0xc923bcc0ed0e25 0x1df61fe83fb049a 0xf6a3c9c16f07b5)))) (q (q (q (w 0x109409747978e2a 0x1e760b781888f37 0xd7c1b083cd0cc9 0x1ea607f80968f4b) (w 0x2823d5c29f05f9 0xc5417c47af80f2 0xa7c15682f88f6f 0x2c04847bf85fa)) (q (w 0x29c2a047c18006 0x1f6607586528fa7 0x1f1a0fac1f50dc9 0x1c340ef830d0eb2) (w 0x1c3613f86ec8dcb 0xcbc15f80a90a7d 0x83610686ec8eb3 0xf623edc20b0dd9))) (q (q (w 0xde41e647e3869e 0x1fa60f782568fcf 0x1a3634686e70b49 0xe3a373c7d90b61) (w 0x102c34743a18742 0x3400384888d1f 0x1c2ac47d98cd2 0x6ba3fac5cf001a)) (q (w 0x1fd23fdc0cb019a 0x442ae47f58022 0x1ffe2f48007001a 0x1c3a400c0550ab9) (w 0x92e1e783d30496 0x14da387c04f1001 0x7bc2f048018146 0x3e409c48038bd6))))) (q (q (q (q (w 0x154050480581fa 0x9bc13b8626900f 0x202e14483d29013 0x600084290135) (w 0x169204dc0a70a69 0x6ce0d985c10372 0x3ca214c0a70a65 0x4ec09c805501f2)) (q (w 0x203e10f8252901b 0x204617e87190465 0x15438781b50d65 0x6f43c546b38256) (w 0x1c3e0cc81950872 0x282409c1750351 0x155240ac72300ba 0x153240bc551037a))) (q (q (w 0x5d40d74819814e 0x20761a785b69037 0x69240fc24d0759 0x45c20341a582e6) (w 0xfec40f83fc822f 0x9c016813c880f 0x1b042228324903f 0x208615b83210492)) (q (w 0x48a411c26d0681 0x2014412c13d006e 0x201607e80f901b2 0x20861fd882107fd) (w 0xd2a413c1990389 0xfa41fe48298512 0x20b614781e89057 0xe0a24cc49906d1)))) (q (q (q (w 0x110c099482f8212 0x1d5e3ab865a9063 0x15e620781930af1 0x1a5e1a786970811) (w 0x20ce32a82d50a49 0x196241ac2d50a0d 0x4f241bc52905aa 0x1a1a07dc10101f6)) (q (w 0x11d241cc1dd046a 0xafc2928833010e 0xdec12544758caa 0x1a141cb825e8497) (w 0x19b41b381329067 0x51c1e181bd08ea 0x13fc2cd85b904ee 0x109425c80b100b6))) (q (q (w 0x102c19f8495091e 0xf432a82bf0cea 0x21c0b7844888eb 0x19dc2e980eb037a) (w 0x166c0d5866d0b72 0x5040aa81510242 0x149417f847507a6 0xf41168213059e)) (q (w 0x7742b682b10d3e 0x1984342825f1066 0x84e1a286370c16 0x19e2224c04b017d) (w 0x1a7c1098449062a 0x20cc0ee856d0562 0x182c3308685068a 0xd160b981a88427)))))) (q (q (q (q (q (w 0x112606487630ac5 0x6a40d581150e45 0x123e09484ce88eb 0x3ca0dfc1b5037d) (w 0x73c1cb44958062 0x12e600884e0872f 0xcda267c27f0fcd 0x1acc3464337865e)) (q (w 0x135619884d489c3 0x116a235c33108d5 0x102c411445b841e 0x138e19884e28b37) (w 0x92a359c1e70dc9 0x7742b0424b81b2 0x124e0eb84928ac3 0x1de21b2c32f06c9))) (q (q (w 0x6d42bc46e58182 0x1de620784d88af3 0xe341c7803b0461 0x12e607284b89047) (w 0xcea195c32b0f21 0xcb42cd433b865e 0x166e1988764865b 0x136a249c1dd0925)) (q (w 0x16c2cb44db8666 0x1e4619987988ecb 0x1fd21d6c1270759 0xc2c17c45cf8b9e) (w 0x1fd61a7836a8f33 0x6ca419c22b0411 0x6e60dc819f0852 0x14ea298c0a70a61)))) (q (q (q (w 0xdb241dc4e904de 0x1c343aa483d83de 0xd841e7470d8e12 0x7bc339483f86be) (w 0xec20848418c56 0xe3401d811c9087 0x1f0c1ba411d871e 0xe3e02b81f486eb)) (q (w 0x18723e1c0a50a6d 0x104a422c4fb04e2 0x8ac343484780b2 0x443ad46878526) (w 0xc11784109093 0x212e1168208845f 0x196431f83370c5d 0x213e10f8386909b))) (q (q (w 0xffa215c42b086d 0xa641eb44378752 0x3400880ce90a3 0x7121aec35d000e) (w 0x1d041324853829a 0x664429405980b2 0x1f5c0e6825e8e83 0x214e0b7818a8faf)) (q (w 0x148400680110a15 0x12d2285c521000e 0x1984008800d000e 0x4400380ca8a43) (w 0x34003856290ab 0x16aa42bc6210022 0x4ca42cc62301d6 0x7bc01f836f0d12))))) (q (q (q (q (w 0x1abc0758563069e 0x1554229825f0912 0xe74247860b102e 0x3c0e680090282) (w 0xfec2c581cf0026 0x240078013002a 0x1a40dc85848d13 0x4bc381882e8b0b)) (q (w 0x114c08480eb069e 0x173c29084390fb2 0x6ec0c0800d000e 0x1a9203ec17700fa) (w 0x4ca0bbc1090ee6 0x1abe07583810e06 0x175c2d185d1069e 0x84c10c803d02ee))) (q (q (w 0x1c440882fd0142 0x2c0dd818100ea 0xd3c0de86ae80e3 0x6062eb85a30ba2) (w 0x6040bbc1b902ed 0xbf4109803d0432 0x1dc03d88150142 0x14005801100e2)) (q (w 0x1c6158858500fa 0x484005803b0f55 0xafc19280710356 0x29c15881e90416) (w 0xfd43f6872507fa 0xe541ce83a7078e 0x1ba434483fb06c2 0x5540af81410e42)))) (q (q (q (w 0x12fc0974071838a 0xd3c075807d87b2 0x6e421c845302de 0x14840d685590212) (w 0x15f43ec80cb0e7a 0x394008800d000e 0xd8c1f2835d0972 0x1c84374807107be)) (q (w 0x1c60e281550282 0x5560dc81bd0b45 0x173c41780eb0b41 0xd3c0d6878b0e1e) (w 0x114c06580870b0e 0x3943ec85670192 0x1c29084390a16 0xea400684b90022))) (q (q (w 0x6441b08395073a 0x1c40cc819b032a 0x1c603883eb07f6 0x622064c3f307f5) (w 0xd3c075882f0ea2 0x12820afc16f037a 0x8041bb823b054a 0xdbc1c383dd07b2)) (q (w 0xd3c084815f06d6 0x1c5422587370d2a 0x3ac0b78189088e 0x4242dc4181837a) (w 0x1c30b41998b46 0x1e720cdc00d0022 0x19440cd41ad8372 0x4400384528337))))))))) (q (q (q (q (q (q (q (q (w 0x6b20ddc65f001a 0x424075812f087e 0x16c42e586550ca6 0x127a0aac1550cb2) (w 0x84e004800f0026 0xd76098844304a9 0x63a1f9c79b0859 0xf943ab416d82da)) (q (w 0x10fe14c87928873 0x9540f7821f0cd9 0x1a042f7444384ae 0x3ac33644478d7e) (w 0x112e09986a50b72 0x12860cb819d10ad 0xe0a078c01f01e1 0x8b413044bf8e6e))) (q (q (w 0x148608384be8a17 0x15822b3c0a90a79 0xa941f0457d84f2 0x6741bd83f48b0f) (w 0x16861bc880a833b 0x185e20780a90c5d 0x116404080850e25 0x18c42fb80a9057e)) (q (w 0x5bc0c981b90aca 0x16b405185190c76 0x14f42e485e10c2e 0x1cc410440818e52) (w 0xdbc1008376810b 0x9340f4420186d6 0x1242126c3d10dee 0x161c1ee437787c6)))) (q (q (q (w 0x13341a8851987b2 0xd4620b841d0862 0xffa218c39d07a1 0xac41264587863e) (w 0x4940948390849b 0xf4c1d587ea8b5b 0xa2c41643ab87a2 0xfea1d5c3ab0b93)) (q (w 0xd3c1ee4617878e 0x37c1f284068ca3 0x1a963d8839a8d13 0x802357c23b0735) (w 0x153235fc41d0946 0x4f403446e98146 0x50401e80e7025a 0x1bde13b867c825b))) (q (q (w 0x140201ac2150069 0x85640484f704da 0xf4a381c2d50a25 0x576143837b02ba) (w 0x21521d0c1130741 0x1b5a072c0e5001a 0x7bc34b46d781d6 0xe2422e470f81d6)) (q (w 0xfc279445d8076 0x6dc2ae47218bbe 0xb1425745518aa2 0x12e407281ae895f) (w 0x18bc20785e08e53 0x1d460a185048e63 0x1fa23b9c2690d25 0x6c23c5c0eb1062))))) (q (q (q (q (w 0x6c23c9c5cd0aae 0x20822b2c6310aca 0x199c0d8479b873a 0x1eae13d841a8f3b) (w 0xdba3d8c0eb1079 0x4c22947d983de 0xc541ff47eb801e 0x106604c84189013)) (q (w 0xf720fec1fd0d25 0x49407244218842 0x205e07587f48d27 0x20b62ea81090ce9) (w 0x19ba418c34f105d 0xb5431e483d83de 0xb5429148558a56 0x4761ce811c90b7))) (q (q (w 0xbdc0d486b30779 0x1bdc28243bd862a 0x18a413785028def 0x4a6094816290bb) (w 0x18e20b1c2290761 0x2821d8c52705aa 0x4ac223485f80ae 0x1fa619987e8888f)) (q (w 0x1582198c331101d 0x764345456183b2 0x114620684508d17 0x1bfa0ecc1d90af9) (w 0xc5c1fe457d836e 0xdd61ab83748dff 0x1682085c0c30215 0xd641cc45a183be)))) (q (q (q (w 0x1b5e0de86d68733 0x112a352c3590d49 0xcbc221444b8372 0xeae07083aa865f) (w 0x214a221c3330e1d 0x6dc228470f8372 0x75e0eb85a088a3 0xeaa126c83f0499)) (q (w 0x6f422143ab82ae 0x16860de878a8887 0x1fa20b1c7bb02c5 0x78c3ee478b84de) (w 0x1f76408829f055a 0x1912407c1250241 0xb2c19b885383de 0x218e13887e890c3))) (q (q (w 0x4e2432c13704c1 0x43c0724825904a 0x21a6052854c90cf 0x1002435c049017d) (w 0x1f0c27943ad875a 0xa5417f848c8803 0x1da2246c2fd05f2 0x28c2a447c38456)) (q (w 0x21be116870890db 0x15f23f0c7e10a31 0xf72297c1b70a5e 0x7ca438c0c5018e) (w 0xa6432841f38076 0x151405185228ca3 0x21d6051852890e7 0x177a0fec1fd0675)))))) (q (q (q (q (q (w 0x124412f48779006 0x170441885f090f3 0x213a43dc5ed0bd6 0x21f62ef884f869e) (w 0x21fe2f885e30bda 0x1c92199c3330a75 0xcc10b4881844a 0x7340e7825e9107)) (q (w 0x221e054854c910b 0x159c15f4889857e 0xd841e647598eb2 0x73c440488b86be) (w 0x22363e080a09103 0xf4c10b80ff0065 0x3fe199853c8067 0xafc3ac830b1111))) (q (q (w 0xafc05480fe8667 0x48c06c849481ff 0xbc36e453d8e2e 0xbe42a18880911f) (w 0xd2c07f80a90eb2 0x1512199c2bf0666 0x11d436e45438152 0x199430781e89123)) (q (w 0x224e13e87f88ccb 0xbd4369833304f2 0x3fc3ac82bf0616 0x64c29540ff9112) (w 0xcce1ce8822857f 0x3fc07584410269 0x16b412484e48883 0xfc00a4249848a)))) (q (q (q (w 0x1146228854889cb 0x17ba3acc39d0f69 0x1df2411c40b081e 0x3ac277477d8562) (w 0x454065488989fa 0x19bc07585ba822b 0x21ae43580a0912b 0xb1a44bc37b0799)) (q (w 0x3fc1a142c781fe 0xcfe07f833e8687 0xbc2350c0ff0d41 0x3fc1a042f181fe) (w 0xb2e07f82ca8683 0xb22166c0ff0599 0x3fc12a42c981fe 0x95e07f825684ab))) (q (q (w 0x962129c0ff04a5 0x3fc26c425981fe 0x116607f845889b3 0x10b2213c0ff084d) (w 0x3fc26f442d81fe 0x137607f84dc89bf 0x1022258c0ff0961 0x3fc25d440981fe)) (q (w 0x6607f80188977 0x88a3dcc0ff0f71 0x3fc034422381fe 0x1a4607f869080d3) (w 0x1fca34bc0ff0d2d 0x3fc3bc47f381fe 0x15e607f85788ef3 0xd72211c0ff0845))))) (q (q (q (q (w 0x3fc2c2435d81fe 0xfce07f83f28b0b 0x168236bc0ff0dad 0x3fc09645a181fe) (w 0x218607f8860825b 0x121a297c0ff0a5d 0x3fc246448781fe 0x123618f854a81ff)) (q (w 0x102c33d80710cfd 0x226e20d87249133 0x1236170848d0695 0x1bf630986690df9) (w 0x19a430986c107fe 0xfe2246c67f091a 0xa2433f83e30dfa 0xa3430986690632))) (q (q (w 0x2202146c48d0a96 0xc6614187d71116 0x85a0fcc1f91105 0x11ea011c02b0046) (w 0xa4079402b8436 0x1b441a540298276 0x87c19786368277 0x65436388668437)) (q (w 0x6560e288270356 0xcbe16b82d908c5 0x152a23dc0a70a95 0x10c131448d8152) (w 0xd0412083c08087 0x9ce139848b096e 0x9a613483030681 0x18a21a0c0a30a95)))) (q (q (q (w 0xad404e425f84be 0x67c2bd879c856b 0x83c10587608c6f 0x135c083887e8da3) (w 0x9bc26a84690356 0x6e42e086cd0bca 0x1004174837f049e 0x100408b85ec8803)) (q (w 0x177c0dc85c105d2 0x1bf60dc874688d3 0x10042f5407780ee 0x157401787650bbe) (w 0x17b42f1868d00ee 0x100440087c08803 0xc4c0fa88108803 0x6a40bd809d05e6))) (q (q (w 0x17742f4800702d2 0x204a04ec1b90b82 0x207c04e817b81b6 0x1bc42ae84e1086a) (w 0x2fc34681b90b82 0x1704378855d011e 0xa7a04ec68d0372 0x164c408823303c6)) (q (w 0x3fc40f809d00ca 0x1fc20285e505aa 0x15740478513005e 0x6e42e084010de2) (w 0x5a204ec0770d1a 0x2cc423828302f6 0x1bc42ae881f086a 0x1f7434681b90b82))))))) (q (q (q (q (q (q (w 0x1a3403b86f1013a 0xc740dc85c10802 0x1de0dc85c10d1a 0x1bf403d831d1021) (w 0x1b74050804f09c2 0x6e42e080770d1a 0x1c9c408409d8bc6 0x5ee03b80a081ff)) (q (w 0x1cac0bd804f08d1 0x1a3436e809d0bd6 0x1e8a03bc5e100ee 0x94a04ec28f0516) (w 0xc7c29b417b84ce 0x100624e83808627 0xe6a234c0a90ead 0x11a42a6439b895e))) (q (q (w 0x12763d7829e88d3 0x12be030805b02c1 0x14aa118c2450461 0x125410b44e1815e) (w 0x1a2012c0f3004a 0x1c42442178266 0x103c0cd400d801a 0x10342f2419b8ffe)) (q (w 0x169237ec8230cae 0x17ac2f685f10302 0x16c23a3c5e70bb6 0x194c32a86590302) (w 0x1d1a0c0c64f0bfa 0x1a40c0c181081e 0x374070819a8e8f 0x103c2ee40dd81c6)))) (q (q (q (w 0x219409040e38bfe 0x1d5e09281f3046a 0x1346268840d0cc9 0xc6c3ab828304fa) (w 0x1d861278469062e 0xfd407e80bb01c9 0xf2c1e4849107c6 0x9140fb43cb824a)) (q (w 0x38c1e5875703ba 0x11a43b086fd01ba 0xf341f387e48ec3 0xd2c3ab86fd074e) (w 0x38c1e5476588d2 0x1e76234828301ba 0x3f41fa83e309a1 0x9f413c813701f6))) (q (q (w 0x1e7437e816502d2 0x11a409287610eca 0x134437e40fb849e 0xf8c18b83ac826f) (w 0x1bf413e8279026e 0x210a0b2c24f08d2 0x47c091800300a6 0x15d4001884280a7)) (q (w 0xc8435c411f8242 0x20fc14180e304fe 0x5a60b2846901f6 0xeb6329840f0bd5) (w 0x1c32201c3a90805 0x47c37a823500b2 0xf8c0b4840300a6 0x9ec41f80e30922))))) (q (q (q (q (w 0x3ec23481650506 0xde411a81f680a7 0xf4c44281f3074e 0x10342f8405987a2) (w 0x1c2408f41658cf6 0x1aa20b4c4690d4e 0x1922201c5e10532 0x100c20686390532)) (q (w 0x7c3ca44039046 0x11e41b78781059a 0xf5c26184c50d2a 0x198c33a866f069e) (w 0x7e31c85770c1a 0x126426183b5097d 0x17b42f5834f07ae 0xf7c201801f081a))) (q (q (w 0x7ec033816502d2 0x7ac3ba81f70196 0x22140f9856d046a 0x1bf41a5831b020e) (w 0x11a407d805300b2 0x14e2068548803f 0x14c23483130df9 0x1bf4234834b063e)) (q (w 0x19e1f186fe80b3 0x16413e8279026e 0x3ee234824f0dfa 0x133c248868b03d1) (w 0xe7434d87f102d3 0x7e00f846901f6 0x7c41f879d1115 0xa0c06e401f81f6)))) (q (q (q (w 0x123c41040fb9116 0x17b20f9c0e308d2 0x1aea0fdc655081e 0x6060c881810356) (w 0xc4e1fa83c51041 0x1a2014c0290271 0xecc2028181101a 0xf8c00f81f30626)) (q (w 0x3ec13f827b03d2 0x1e6c234828301c6 0x11a4141827f01c6 0x3f41e9413981f6) (w 0xde43c741f386f6 0x10c41e883d3074e 0xf1c064431f910a 0x16c09f40c9863e))) (q (q (w 0xe9c0b0856d092a 0x32435583cd0752 0x7cc234831f003e 0x103c32c40c98272) (w 0xeb41c1887b069e 0xed635d81fb0212 0x100e2d8840f0b49 0x12b4212812f01d6)) (q (w 0x53c0348109076a 0x1aec0cd81fb075a 0xf941fb81ab0696 0xea41ce83c707ea) (w 0x11a40a08405072a 0x12661ff8468876b 0x1cf411a8245848a 0x133c0fb872b0f1a)))))) (q (q (q (q (q (w 0x221418f80c9076a 0x7e00f84690272 0x162029c0530a6d 0x5bc2ea4059803e) (w 0x76c18b87f88193 0x9e409b81e708d2 0x1bf4127805904fa 0x1b4c449401f803e)) (q (w 0xc2c1a581d905ea 0x16600f84690dfa 0x101435d88050e8d 0x7cc1fa41398322) (w 0x119423441d986f6 0x10e40cb83f483b7 0x66c0f987a883cf 0x12720f9c3d303ce))) (q (q (w 0x1e40f9803304ba 0xbdc14f8075000a 0x133c1d483790922 0x3ec17c822503d2) (w 0x7c18480e303b6 0x17c203ac05908d2 0x7d20edc659081e 0x1c240b040238046)) (q (w 0xea41fb81d907a6 0x111413f8379099e 0x7c18480e300ea 0x7ce02c80fb08d2) (w 0x97418bc7110e2d 0x65c019886f03e6 0xfd40cd802502c2 0xe741e9802303b2)))) (q (q (q (w 0x9fc1bc83a907ee 0x38c03a8445099e 0x7c02c80fb0612 0xb8437e401f88d2) (w 0xce170801e8047 0x2fc23483151055 0x116c00f803305ca 0x8e00f84690046)) (q (w 0x7c07d84450a19 0x8940e784690046 0xc2c36987248067 0x73c11280330dfa) (w 0x1bf2019c469003e 0x16601984690f32 0x8c3cc80e30ea5 0x16407d803308d2))) (q (q (w 0xa0c44281f68067 0x16407181f680b3 0x842c840758046 0x1d407184d283e7) (w 0x7c01180fb00b2 0x9e409b405988d2 0x3ee37e824f00eb 0x10342f485dd03d1)) (q (w 0x3ec3eb41378cca 0x7c37e802305ba 0x84000405980b2 0xcdc19d81090106) (w 0x131439b8479070e 0xf5a000c34f0986 0xd3c00080fb8e7e 0x144c12381650532))))) (q (q (q (q (w 0x11a437e82e30e4a 0x156c0e78219059e 0xcc2f185e10bb6 0x7c02c85e9072e) (w 0x841cd40018046 0xcec17882410106 0x11e42428381066e 0xa6426184c50e6e)) (q (w 0x7c3d584688043 0x89415a81e8844b 0x73c01185e9072e 0x429b801f00b2) (w 0xb7437e40018bd6 0x11a411386e1026e 0x1640e78023003e 0x164c44787da826f))) (q (q (w 0x1640e786fd09da 0x17b40008069003e 0x89e20285e9026e 0x73c23482831135) (w 0x8c00f8059072e 0x97611385e90483 0x8d40cd83a70ef5 0xc7c3c6814b029e)) (q (w 0x1641cb803308d2 0x40348023003e 0x10142f481370bda 0x12a212ec25d044e) (w 0x96c11a80030076 0xcc113825d04f6 0x17b4000806900b2 0x620285e9026e)))) (q (q (q (w 0x18342bb802101f5 0x5941a782990cea 0x192433785270cea 0x1c9412382410c72) (w 0xb3c2348397026e 0x73c10c80330046 0xb8c000840d00b2 0x420687a5003e)) (q (w 0x8414180748043 0x8c00f824f05ba 0xb0404181f28043 0x1b5438283370676) (w 0x1d3c1c040758532 0x76c1a78075094e 0xa8c15982df0a3a 0x86416784690d3a))) (q (q (w 0xeb401986bd0e62 0x1641cb856b0bfa 0x4dc32a8023003e 0x84000840f01ba) (w 0x1e3411282348003 0x3741cb81370002 0x8c00f80210dfa 0x11a2000c0590066)) (q (w 0x7e15982b107fa 0x14c20d88850e49 0x1b4c000834b0172 0x10e41fe402188d2) (w 0x12641d480238336 0x401086fd02ba 0xa1437e402188d2 0x602019c001050e)))))))) (q (q (q (q (q (q (q (w 0x54c1fa8069023e 0xeac1e986ab07ee 0x11141868379099e 0xcc0008469080a) (w 0x1bf41d980e301ba 0x1d840c083f480b3 0x1a41d9839d078e 0x66c21c840502a6)) (q (w 0xcc02c831f02ae 0x1bf4000815d08d2 0xc7c0ab819b0fee 0xcc010846900b2) (w 0x16600086fd02ba 0x35c0bb81a50d75 0x86401e80470aea 0x82c43c869f0086))) (q (q (w 0xe9c1ce81e903f6 0x50406e8469072a 0x57415883ab0336 0x164126815300d2) (w 0x4019802101c6 0x10e41fd84050dfa 0x16415883ab0336 0x11a437e80e302ba)) (q (w 0x2cc01980210002 0x103c30e40018002 0x11da010c0010bbe 0x1e4423583950b32) (w 0x1302019c34f03de 0x1c1417682c10552 0x179a021c381094e 0x1cc2023c64f081e)))) (q (q (q (w 0x8437e82cf0066 0x1ae202cc6bd03b6 0x7ec02c83fd062a 0xcf203ac469075a) (w 0x1d2041c4450836 0x77c3f387df07ee 0x7ec02c808303ba 0x37437e800108d2)) (q (w 0x11a42a783ad01c6 0x5bc03e40598dfa 0x13ea03ac40501d6 0x401f8721081e) (w 0xf24410407d8042 0x2e630282908107 0xb3c1ca87910759 0x1af40fd87310042))) (q (q (w 0x1a1414586e105ee 0x38c2e482ab03b6 0x11a406e86fd00b2 0x37402c85c90a2a) (w 0x2e437e846901c6 0x38c02c8685041e 0x166000846901ba 0x2e602c860b0e49)) (q (w 0x16400085f50e49 0x4de1a4805881f7 0x55e28980870b49 0x1faa0aec30b0fbd) (w 0x242fc85fb0066 0xb3c07d87250172 0xce02c828d026e 0x197c178847308d5))))) (q (q (q (q (w 0x190c17f821f0532 0x188436986330cc2 0x4234815d0066 0x164146801f059e) (w 0x7e02c846909d6 0xd7c1f886c10e89 0x7c1ce86ab0d36 0x164170813708d2)) (q (w 0xce0548052803f 0x189a00fc01f00b2 0x14e00085df081a 0xa6426a834f0f11) (w 0xce01986fc80b3 0x2e610f834f0975 0xa2441483f70799 0x39207dc3e307ce))) (q (q (w 0x6a41fa80fd02f2 0x1b041bc81d70356 0x159c39841378752 0xa340ed415d8532) (w 0x576019815d02cb 0x11a405486eb0a7d 0x16820bbc29502ba 0x2ec1fa41a580fa)) (q (w 0x2ee00f84690872 0x1a439881a50759 0x5040198405029e 0xeb41a78074834b) (w 0x1a40ed81fb0212 0x1e1c12a4075880a 0xd3410c81f387b2 0xf7c03a873d0722)))) (q (q (q (w 0x49403483fb00fa 0x5bc0d2819b0296 0x100c133828f0282 0x101435d87e70f6a) (w 0x11141bc80bb03b6 0x1af407180dd05ee 0xa540ae817708d2 0x44c408420b8066)) (q (w 0x83e17e81ab0076 0x896005803b1035 0x1d64133828f0349 0x100c11288110d56) (w 0x82c17e820f0336 0x11141bc80010176 0x1af407180dd05ee 0xcc14a815d02ee))) (q (q (w 0x3dc034420b88d2 0xec01c81810142 0xc4400084050466 0xfd417e80f788d2) (w 0xde4105839d07ee 0x38c35e82f7088a 0xa540ae817701ba 0xcc1d9801f08d2)) (q (w 0x1f41a681f282bb 0x1a439e83df02de 0x52c09283fb0d76 0x100c0d2819b041e) (w 0x1d6405d8267051e 0x4202839d0d56 0xbdc222837903b6 0x11a401980e301ba)))))) (q (q (q (q (q (w 0xd720bbc2fd0432 0x99c147814100fa 0x1aec08487e70f6a 0xcc17b8445080a) (w 0x86423480e301ba 0x1f60bb81fb05fa 0x1a40a5814f0019 0x2ec112807d0f6a)) (q (w 0x3742228379080a 0x5dc119803901c6 0x11a401982f70622 0xfd2006c2fd0002) (w 0x5dc00683f701ee 0xbdc222837905fa 0xcc1d9801f08d2 0xa7a006c0e301ba))) (q (q (w 0xe9c119800b03be 0x16340008469073a 0x11a41d380e301ba 0x38c06e858c8073) (w 0x79c435407d88d2 0x4e40c0819b00d2 0x2c03c821d0246 0xecc20283f5053e)) (q (w 0x77c3db801f073a 0x11a41d483a700fa 0x1f41fb82f880fb 0x8a01cc4690072) (w 0xe41bc837b088a 0x38c06e80330752 0x1f32011c00d08d2 0x11a407180dd06f2)))) (q (q (q (w 0x11a418883fe8073 0x52c2d6807480fb 0xf7c3da84030282 0x1e8c24c82f307f6) (w 0x11a407180dd00fa 0x1cac1c6407d8d76 0xf7c0a0814f00ea 0x111417983fb0f6a)) (q (w 0x100c35d80e301ba 0x11a405d807d0336 0x34011803907fe 0x126201cc4690066) (w 0xc343ea40238046 0x11a400680390046 0x117c1018780801b 0x13243c881ef09aa))) (q (q (w 0x121417880430e62 0x129c255849b08de 0xcc1d9834f0702 0x8e0ed821f008e) (w 0x11a41c682450665 0x61c2d840398002 0xcec1b783dd0672 0xd9434a86d50e0a)) (q (w 0x120c24081ef09b6 0x126417f82f10e62 0xe40fd821f069e 0x1cac1d686bd02ba) (w 0xe6019800d02ca 0xe541ce802303f5 0x3435e83ad0072 0x360ae803308d2))))) (q (q (q (q (w 0x87c1a7840105e1 0x2430585fb0fd6 0xd2c17f86c10616 0xe541b08379078a) (w 0x7c41624023873a 0x99c26a83310bee 0x10c17f84c70696 0xf7417880c500de)) (q (w 0x12ac382846f090a 0x87c1a78381094e 0x3414683950a86 0xe600f803302ba) (w 0x15423b8521027d 0x7bc01281f9059a 0x18b407e8161010e 0xfdc1fa880b0b5e))) (q (q (w 0x441481e90512 0x8c1d383a9072a 0x19141a780b302ba 0x17ec057851b051a) (w 0x11a400f803306c2 0x340338039001a 0x4dc38b403988d2 0x940fc800300aa)) (q (w 0xfd440580fd02c2 0x20a40f4828907ee 0x182c05980af00ce 0xea41b080010072) (w 0xa34011839d074e 0x7c019815d001a 0x1654414402388d2 0xd84011830b05ea)))) (q (q (q (w 0xcc0068469003e 0xe61f187828047 0x17e42fd80590c15 0x182a021c2f50d36) (w 0x10c30340478d36 0xfe41ef83631052 0xe4146834b04ce 0x17ec05c860a8087)) (q (w 0xd8c07d83330c0e 0x1cac0ae800107be 0xc6c18582ff051a 0x7c01980230086) (w 0x11a41fd8469001a 0x124c360400d8046 0x119441440238616 0x8400085f50c42))) (q (q (w 0x11a400f800d00a6 0xc02a83168067 0xfd401284a103f2 0x52c3f3885707ee) (w 0xd1c1e98153029e 0xcc01186c106f2 0x11a4310801f0bea 0x3402980010042)) (q (w 0x215c38885c6804b 0xea40c880fd02be 0x3ec3f383f5072a 0x18941bc86210bea) (w 0x10142d5802500d2 0x1b041bc834707a6 0x17d414680330046 0x14c310801f0042))))))) (q (q (q (q (q (q (w 0x4006862308d2 0x3621387d08003 0x112c2e886d70b45 0xc7c1f38616803f) (w 0x98444682348043 0xfd40cb84af0047 0x1aac18f80db07ca 0x841e683a70752)) (q (w 0x6ac362801e804b 0x1ac402d80690812 0xce0a08001007a 0xb32011c7570046) (w 0x8c18f40438532 0x8435583cd074e 0x152c14c853e8047 0x28c26f86d5059a))) (q (q (w 0x284346808100fe 0x2c2548175035e 0xcc13082350006 0x15b40f580250046) (w 0x1aac1e683a70eae 0x86000831f0042 0x114c25a88310ab1 0xfdc0ec40238912)) (q (w 0x9644580110dc6 0x12d42aa80eb0d2d 0x762029c48908a6 0x7d400381e907c6) (w 0x14c03440079116 0x94003875b0aa2 0x98c13081eb045a 0x1e1ce85610002)))) (q (q (q (w 0x155400a81430dad 0x5600084530aba 0x441bd803307a5 0x12c034811f002a) (w 0x1ac402d805100ae 0x844458007007a 0x111414d4007873a 0x1c0c26c402583d2)) (q (w 0x12a42c28155001a 0x20409182ff0066 0x65c38883fd0366 0xf4c1fa81410322) (w 0x406b802506f2 0x842b083091116 0xce00383e5073a 0x1dc2029c0510a15))) (q (q (w 0x1c1f28033071e 0x1e01080531116 0x1a019c4cf0f45 0x842b080330752) (w 0xdda003c8851116 0x1e8400a402186c6 0x7340078013039e 0x108c3b340158012)) (q (w 0xf40d5887b003e 0x135c216842504ce 0x8a00fc00109ba 0x1f02011c2350eee) (w 0x1042019c76f0126 0xcc11a8023000a 0x137426b801f0356 0x11144108313072a))))) (q (q (q (q (w 0x1a3403480150042 0x1b1c13d827f0002 0x1cac39e82870506 0x1d8c04186de803f) (w 0x7e363801f04fe 0x8e1ce869b1041 0xcc07c84950b2d 0x11141e58313027a)) (q (w 0x8c02d87630042 0x1e7c08f403384fe 0x1a3403480150042 0x9fc00f80230066) (w 0x162a00fc2870d8e 0xff40108763002a 0x1a340344015850e 0x7e00f80148043))) (q (q (w 0x1c00f82ff0029 0xea412483fe800f 0xa6439d861a802b 0x5bc1ee82950c32) (w 0x16ac0da84df0e0a 0x7e00080070bbe 0xa6430d83bd0a75 0x108400386190c52)) (q (w 0x16ac0da84df0e0a 0x7c2e380010bbe 0x18a41a780070c52 0x8c200fc0070c46) (w 0xe3401d83ff0e72 0x7c312839d0e7a 0xda2003c72b000e 0x5241e0401f83da)))) (q (q (q (w 0x14e23c82cc8067 0x95202cc1450019 0x1e5c26e40678436 0x1d614383d080df) (w 0x159203ec22b05f9 0x1022041c081033e 0x1ec0ba40938e6e 0x2ee13683428173)) (q (w 0x101c0be874101c9 0x60c10040dd821e 0x3de23784b081c7 0x3e616882d308c5) (w 0x105434c802d0e45 0x16ec03885be805b 0x4de2d4889081f7 0xef43d1827d017d))) (q (q (w 0x123c2d485b50b7e 0x16a401684290b2e 0x19413282430dba 0x1b6419b413980b6) (w 0x16c20a9c2d50686 0x42de81530db6 0x16bc133850f0106 0x4e438b872d0852)) (q (w 0x23c017881f108e 0x16c36e86cb00fe 0x16c25441398006 0x1dbc2ce857082a7) (w 0x16c0a9853d0016 0x3ca0aac139026e 0xec091871701b2 0x4dc02d815504ca)))))) (q (q (q (q (w 0x4e402d84a90272 0x48e09c815281e7 0x6e421480010d21 0x16c41d281538b46) (w 0x4dc13386dd0db6 0x3cc09181190aaa 0x83435541558272 0x13bc13b85bb0b7e)) (q (w 0xe940a98533014a 0x4dc2d886dd0aaa 0x55413181390232 0x1b6c079812300b6) (w 0x48e0bf834281e7 0x3ee000840b01f5 0x122c238846b0b6d 0x143a091c0fb0246))) (q (q (w 0x48c09bc3070b3a 0x1b6c2d880f30b56 0xbe4156849c8247 0x1fa410c803d05fa) (w 0x4e60f7846704a6 0x4de36d81370b61 0xd0c24581390b6d 0x48c2d7826f026e)) (q (w 0x16ac36d85b101f6 0x16f4041815b01e6 0x24e049838681e7 0x1a07dc145025d) (w 0xe7c0b441238dc2 0x2161158084825f 0x1aaa07fc00b01fd 0x28209bc4310202)))) (q (q (q (w 0x1c6c17e41398e3a 0x52c25c415385f2 0x56e38283d882ab 0x189431186510c31) (w 0x194a0aec61b0c52 0xb54273415f8de6 0x136413a82c882cb 0x1a420b4c4df0daa)) (q (w 0x7bc021417790aa 0x192c3f186468087 0x5fe3f1854682fb 0x195a0c0c1b700ed) (w 0xa640be41978762 0x211432b417d87b6 0x8141ba419b842a 0xb5404382ca834b))) (w 0x6d404d80768367 0xbc23a41d98372 0x1d8c3aa81d90dba 0x3b7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1572993),(3,1139543211372970062),(6,576496490592534576),(8,1026919682631073939),(10,1139543212648145069),(12,8296332496021207130562548075782162),(15,13208337187768711700553),(16,12886327342),(17,9335137998015148204232),(18,76472970792323388859236499),(20,96768768688296),(21,12654745688531666255894),(22,71031550081329411040329866),(25,111225898279994890608189457),(26,1049431081818857606),(28,139104060448981),(33,103367400792108542871592982),(35,15839289450),(41,1932092074401251350),(44,4722875425365827190831),(51,12323478933583933595662),(52,11677450286),(53,114363102445713),(55,4722888963653842223154),(56,16980517057),(58,1085497266461343889),(59,12885426239),(62,129207314825423),(64,1523798),(65,86),(66,71032804635591001771622539),(73,4722848421910810181674),(77,12953534522),(78,626470506366924344423232323729),(92,14161445043),(93,12987084350772745011279),(100,8855274888140710928435),(101,873792345753075846),(102,873796743799586950),(103,124804368777350),(104,26911473698),(105,873791246241448070),(106,873793445264703622),(107,873797843311214726),(110,5132043911673302631841568864460971),(113,891425031278863904390959783987),(114,1026919682631098536),(120,1324114368627269655),(121,1433654),(122,11678310534),(123,22482518078),(124,123314123386405015691821122),(125,91278068637833224842985510),(127,1053962723153895571),(133,54979474079787),(134,477436539975327778),(138,7158178969948368552070),(139,71032730812578761746538634),(141,15772115083),(142,76473450479738993033724076),(143,1053956123936522411),(144,1053937981860438154),(145,626470506330030848028469362766),(148,8855504605810728960144),(150,34088149114895),(151,72846451628433328431538370),(155,1139543212648169641),(156,12550561934),(157,68917073739274111866699970),(169,9298167939876360110236),(170,72846193157825370428661928),(171,864774697177841687),(173,1896079222515712050),(174,13651644576718465384498),(175,1053965465825337440),(177,1135036313882026189),(178,5608458770086332391440),(179,1053947873639292992),(180,66193411427281365165916182),(182,93694038682141518159069203),(186,12081062034),(187,9297843630668228722750),(189,1504317179809054790),(190,916146359274931756155043242034),(191,111834272093205015993049138),(192,12885418031),(202,1139516821147615407),(203,1080987066072694873),(204,1053944571010342955),(205,1080987069696835665),(206,1099010814726447257),(210,57731206225954),(214,11437499272096421175334),(216,6711361570),(217,12618009843414642122777),(220,516155),(221,98967590600806),(223,14563156031),(234,936862535436583047),(235,1085492869622997168),(236,12482764855),(237,932356185284665399),(251,936862535504167106),(254,465525387628749518235464580135478538813474),(260,8412701699742960730254),(265,1597596),(267,11142617080943813640206),(272,1058466323519676623),(273,454634856505781752285016908601761049657410),(279,129206508961931),(282,1053962173263995018),(293,1135039612953428137),(297,1504246261309063238),(299,1504246261309030414),(300,1504245711217672206),(303,936859786455957582),(308,12987084341976249262157),(313,15200693639617891115056),(314,14697603155),(334,119860996235410),(336,14631461010),(348,1085496717980852429),(351,1134990673343619127),(354,1751936541212688390),(355,1540279456911474758),(357,1540279456911376406),(358,1540278906820018198),(376,1558296054712647754),(378,14765744323),(386,30226576990133590396829762),(388,9335137992516986142927),(396,1085491219953033423),(398,15772115119),(399,9335137988667957174448),(400,9335079443521531822237),(404,68917073748282960456048834),(405,12618009843415447429145),(406,1585329197751697487),(407,123314123386405014953541657),(408,12322906976431257542726),(409,76473450479738995181469900),(411,12618090910408166268950),(415,1585337444088905816),(416,1253490),(417,1585337444088873040),(418,12550840467),(424,111829881542927794162778146),(425,114363101986891),(430,198094285300995605387404460046),(442,57731206152226),(455,132505044328583),(460,4021867640762111950914),(464,1085496717980688557),(465,596757225045801650684908077250),(469,1085484071449370769),(471,76171219020335037466517712),(475,1139544860841894091),(478,139102919286941),(496,24965455956),(505,4722645732437975711782),(515,1139544862251368620),(516,28455206974),(520,113813010628742),(521,936862532081139847),(523,26039058466),(524,14942272563558670942214),(526,27448344610),(527,113809252540462),(528,1666434674182602834),(529,576514084792041534),(530,3547439),(531,27717009470),(532,1581110),(533,19797934114),(534,28992077886),(535,91277699689437103546294314),(536,1139543212648169648),(537,27112800290),(538,12550791341),(539,139104395952301),(541,2629935),(543,111829918476942290041921591),(544,38689426536200734379425806),(545,316947410622438421332469669935),(546,9335079443522806939842),(547,1080969473349263407),(548,6457112607209724887118),(550,2810167),(551,3547447),(552,11806997156850951454767),(553,80273610948710),(555,3547457),(556,4722645736836559159318),(557,9335137988668561154249),(558,130305953980587),(560,14942313105852063088706),(561,15052993570294320398402),(566,3481935),(567,3514703),(570,873801143792361606),(572,3514711),(573,1581170),(575,9298244509318241714379),(578,3514715),(579,4722875442959758254142),(582,1843314),(584,8892357580805304344770),(587,1080944184179867760),(589,3449191),(590,14228807822),(591,85771705991302),(594,1080959577744744497),(596,96218677100678),(600,28723642430),(602,1053922586415644778),(604,1026919683100868776),(606,623994626214566603730171035842),(607,1914089222441812010),(615,132506990534857),(618,100949254004974105169363023),(619,3416427),(620,576514084792107070),(622,27918336062),(623,28186771518),(624,16913276952),(625,316947410474810426097557692478),(626,44131105699797614385815567),(652,1675542478751285298),(663,576496490189807633),(664,12953436206),(682,80273610948662),(686,864771402066083904),(688,120410483581133),(689,927821796849270862),(692,981864992377716826),(700,436884901674221593),(702,11806492703664302841873),(704,138548264124550),(707,139104060448925),(711,10268860558),(715,70730204160225930346872970),(717,38689574245281106435366974),(720,255041945181199821217651351566),(740,8892357580805304238225),(743,837768498281513018),(795,1532018),(808,111829881547431942942285874),(832,864786795631353905),(833,100949475365906288218857546),(834,1026942225639678146),(835,4868360204402791544166196729479310),(836,139104328958133),(838,12886327359),(839,13577312604388730871887),(840,576514084523606078),(841,1026919682966642856),(842,3481959),(843,38689869460746876463071270),(845,15839617219),(848,1585329197751664657),(849,113811266068646),(850,61579966644258),(851,139104596893867),(854,1139543212648317130),(855,200118633341003),(857,16980336853),(858,3514721),(859,1099005867528224921),(863,108202993390107565853294626),(865,16443138194),(866,3481903),(867,2072805),(868,12550815787),(869,13892903047),(870,15101067328),(871,8412728724089973891266),(872,1058466323519627465),(874,3449175),(875,4722830383871055749134),(877,1843254),(878,13892968598),(882,3800479675433942835218),(883,123151745146919),(884,2064537),(885,139103322202322),(886,13423403142),(887,119853613244499),(888,12550791307),(890,932347939015483531),(891,1135039057157169233),(892,72543814295617704243101838),(893,1080987070167130256),(896,15975159617400802197518),(898,3449203),(899,1139533865859899488),(900,114363102478511),(901,119852807610407),(903,11437499272096421175318),(905,450396248902615046),(906,3416435),(907,8633913992245169733770),(908,14698561741),(910,12550594707),(911,450396249506594822),(912,7600923328665922953231),(913,873796744135131270),(914,1026944424662892738),(915,14161502355),(916,1026923531458674856),(917,227),(919,72846488503903778604712080),(921,139102919475357),(922,13826007118),(923,3481963),(926,1139543212648317098),(929,16980344949),(932,15033171992),(933,13651108582383788974135),(934,1139539913509396685),(936,1134986275297042479),(940,1139543212648112304),(942,16443400338),(943,139103993290957),(945,13893132463),(948,8670987639222433071242),(949,38689205292383034577305622),(950,1139539913509298381),(951,13892763787),(953,247617327407619549125874827298),(956,436899747295928382),(958,76473561110661092758724764),(959,71032804631083553853604034),(962,14765744211),(965,100949106403997718168084494),(969,1523770),(971,1878064824006098994),(976,113813011087375),(977,76473265980769211464089794),(979,1062978719844114637),(982,139104396075228),(984,108202698242195238399959087),(985,16443203765),(986,132506990485680),(987,139102919409821),(988,1504253408134668358),(989,1085496717980950733),(990,1630361895557636173),(991,14698496146),(992,10201784459),(993,71032730817082911062605962),(994,139104597450987),(995,9335079442422691332290),(996,14698561629),(997,14698561611),(999,1139543212648243401),(1001,15033966688),(1004,13208332681419566997542),(1006,1053962723153559690),(1008,13651108583484374269986),(1010,1139544862318362829),(1011,132506990543049),(1014,1026940025743884441),(1015,16980345013),(1017,4722888963654916128830),(1018,13208386729564038815782),(1019,16980476085),(1021,873801141846098054),(1022,127557845844085),(1025,105558418448448),(1027,11745280135),(1028,139104060399773),(1031,1053939631262097546),(1032,1053962723422486666),(1034,62266837853094002279137414),(1035,108203104088588605979025455),(1036,2064577),(1038,63229100056630),(1039,96768768532615),(1040,9335115476167445512386),(1042,8633913992795529773222),(1043,12953452713),(1044,72846193360509896266252482),(1046,8855491099955487432747),(1047,13355929156955920621615),(1049,8670996655768946098318),(1050,702645111263797335),(1051,1008889887065841751),(1052,8634058125027780444298),(1053,927827294809759825),(1054,1080925489059192903),(1056,138552290238535),(1059,936862533691826311),(1061,8412701699742423433355),(1062,12618581872587074895894),(1063,109412029908202684592807978),(1064,13651113095330339184727),(1065,981834202629136455),(1066,138548666441817),(1068,113254932537383),(1069,684603224963620951),(1070,927820695726727249),(1071,13892763783),(1072,103371200875429273300230166),(1073,100949475365900790123339790),(1076,2064529),(1078,16107380848),(1080,203417369329699),(1081,835608),(1082,10537025560),(1083,113262583144512),(1086,7342742365850772844723108072390698),(1091,2064609),(1092,79167991635984),(1093,16175112400),(1094,10201710731),(1098,131948911910951),(1099,132506990543017),(1100,106111530057825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbda0f3c76308e9 0x6a424e80dd064e 0x165c12181510df6 0x211c40f802d027e) (w 0x79c00186cb005e 0x29c058805b0ec6 0x207c224402d816a 0x37602d813d0dea)) (q (w 0x211c0f081e50525 0x3740a881e7005a 0x1dc38e80b50162 0x76402d80a1036a) (w 0x1cd403b402d83b6 0xae2016c02d036a 0xb429840dd8e56 0xb60da81bd00ee))) (q (q (w 0x75636781d50efd 0x6020ecc02d0b05 0x60601681d90852 0xb60c0802d01e5) (w 0x606132824304c5 0xb1a0edc04d04c5 0x19442f141e5852a 0x17b42f585e10be2)) (q (w 0x7960f781e483cf 0x20b20f6c37b07a5 0x226400041f1828a 0x7660ec806883e7) (w 0x75a003c071000d 0x6f421741d783c2 0x2ee20580ba83c3 0x3ea0fac40b04e5)))) (q (q (q (w 0x222c1d740fb836e 0x7e63638820836f 0x48a0b1c74d02c5 0x240ea412380e2) (w 0x7ee0de844083ab 0x121a042c00f0109 0x23c40342018816 0x8361ab836a8417)) (q (w 0x19c12b88530c59 0x83e363872880cf 0x13e432488630c89 0x5f437742158c5a) (w 0xd0a0bec06f0e2a 0x1d64011421b90aa 0x8961fe854c843b 0x15720aac14f02a9))) (q (q (w 0x5a2113c20b0b1e 0x178436685e505aa 0x1b74113807f0a26 0x212c02d80770002) (w 0x89e02d85e90bba 0xe8a118c83d0c4d 0x177a119c2b10d0a 0x1752120c5ef04da)) (q (w 0x53c0f6424384da 0x8e40e3822283db 0x116211cc2530447 0xc6409d424580fe) (w 0xfc0a385a08277 0x91e0018596828f 0x926204846d04b1 0x93628d81930bc5))))) (q (q (q (q (w 0x1a42019c2710065 0x2240b642539076 0x8dc11f838082db 0x4be0f1812e846f) (w 0x8fe2e9834f0ba1 0x91a12ac81d0b71 0x16c09f84a90062 0x4fe08481e08063)) (q (w 0x88611086d103d1 0x1dc00088030491 0x91e2f185ed043e 0x9261ce87a70665) (w 0x9661428283088d 0x3201ac1030069 0x214431841038282 0xd6c1aa86410cce))) (q (q (w 0x5f60be84dc84bb 0x98627e865109fd 0x1b1c335427389f2 0x9ee252800c84f3) (w 0x104a13ec2d50ef1 0x216c329427f804e 0xd601a83f4850b 0x16f40da847b0be1)) (q (w 0xa2e05885028513 0xe12042c0850f85 0xb643b9428d86a6 0xa3e26c842305ae) (w 0x14a4144827d0c75 0xaa13ec47b0be2 0xa5431d832b010e 0x19c2015c28905ee)))) (q (q (q (w 0xbfc2cf802b01d6 0x16f423d85f10326 0x1a42015c52904fa 0x1074230832f04d6) (w 0x12c146427d8866 0x19dc08484090e6e 0xa1c03a8431072a 0x167c0c980590cf6)) (q (w 0x11ec00082890be2 0x1d40a0857880eb 0x18dc2eb827d0c52 0x15ec18083030cfe) (w 0x17c414486670c22 0xa3a03ac47b0002 0xa2433386110af6 0x9f623d80010a52))) (q (q (w 0x136416780070cfd 0x167c0c980590cf6 0x11ec00085f10512 0x14a4325807504fa) (w 0x118a015c5bd0056 0x1364348830104d6 0x12c435a8269065e 0x50c2bc85bc80b3)) (q (w 0x167c23d85f10a06 0x14ba015c02b0a52 0x167c23d85f10002 0x64c2de40758a06) (w 0x11ec2f8852900ea 0xac059865880eb 0xffa015c34100ea 0x874218407588ba)))))) (q (q (q (q (q (w 0x9b415e8256843b 0xec2cb42578402 0xec41c426b84ca 0x18ea13ec6ed0822) (w 0x1a440518335106e 0xa360f982890a96 0x152c2de857910e9 0xa461e9867a851f)) (q (w 0x99c0f5825104bd 0x76c28142518432 0xac13682770c52 0x12442e41db84ce) (w 0x39c09e86b3063e 0x41c1c2825106da 0x19dc338802903d2 0xf4c1bc8395074e))) (q (q (w 0x19a40f683d10862 0x137c24d802b0c26 0xa240f984090e6e 0x9460a0828d04ce) (w 0x4f4073836d0ce1 0x18a428181eb009a 0x19ec136827703b6 0x137c24d802b04a2)) (q (w 0x504146828903e6 0xdc41dd82908057 0x50414682670056 0xa2a015c67f051e) (w 0x19fc038867b04ee 0xae01585f1051a 0xae015848d0cb1 0x1fd41f983b90d49)))) (q (q (q (w 0x24c11d84090d2a 0x3dc198404d869e 0x76e054850681ef 0x101a0f5c0a7093d) (w 0x83c3d98151063a 0x53621a8195029a 0x1a9c09283eb0389 0xbf43be41518356)) (q (w 0x4041c480b507ea 0x6ac05c882701fa 0x101c1fd80a7041e 0x2c409440fd80e2) (w 0x3f406d8179038a 0x3f603883fb0352 0xc9203ec07d1029 0x2c090807d0f4e))) (q (q (w 0x1b0c05c80050026 0x2d405881a9056e 0x3f41f283f70356 0x5440a6872b014e) (w 0xfcc14c870a80fb 0x102c31f40fd80de 0xa643cb41018c92 0x3f40988101087a)) (q (w 0xf4127802d03b2 0xac0b580a1102a 0xe2417d80b50106 0x4c005871d0242) (w 0x6a436180b9000a 0x209c083814102b2 0x1fbc1ef820f0356 0x1c403e83fd07fe))))) (q (q (q (q (w 0x16ea03ec151029a 0x1daa07ec527010e 0x13a2080c1ef04de 0x21c42641298d42) (w 0x4a42a4414d8a3a 0x566161808282a3 0x7e20bcc8190001 0xbd20cac3d10f6a)) (q (w 0x102c2a041c58616 0x76600080a70a92 0x7620f9c12b0ed1 0x405a800100e2) (w 0x9c40a3400182f2 0x5e62728562828f 0x21620ecc0010489 0x70a107c889007e))) (q (q (w 0x41a141c38002 0x916000833e8477 0xefa128c0010781 0x41e1425f8002) (w 0xa26000876a84df 0x1162145c00109b1 0x4213428d8002 0xa46000842c851f)) (q (w 0x137214dc00109bd 0x4258429f8002 0xaae00084088547 0x138a158c0010b35) (w 0x434842b38002 0xae60008696856b 0x108a160c0010fe5 0x41f942c38002)))) (q (q (q (w 0xb26000857c858f 0x110a16bc0010dad 0x429742d98002 0x7ee00081fa85bb) (w 0x32134c00104d1 0x4049400d8002 0x5a600081688127 0x5da10dc0010435)) (q (w 0x403741778002 0x94e000825280df 0x40a019c0010065 0x413d41038002) (w 0x5f6000817c84f7 0x13202cc00100b1 0x407b404d8002 0x6000810081ef))) (q (q (w 0x1da080c681042d 0x21f42f14077836a 0x46425441b58bd6 0x12fa027c003009e) (w 0x97a08cc2ab069e 0x16920d2c251034a 0x132428c4217902e 0x17ac10b85ec84bf)) (q (w 0x172c10085c6842f 0x5bc14642df8baa 0x17bc29385bb0326 0xb8610085ba851b) (w 0xb8e19b86d50535 0xbb616182670fcd 0xb5a179c3a90fcd 0x5040a58021007e))))))) (q (q (q (q (q (q (w 0x172427d819505af 0x1c176865305e6 0xc2c29c8445061a 0xea407082ff062a) (w 0x40a176c07100ee 0xf5428e85e50326 0xb3c34287ed048a 0x11141bc831105da)) (q (w 0xbfc18a830b0a72 0xa3c24580e10752 0xea41ff807100ee 0xa6c0b7815a848b) (w 0x11c30385c5069e 0x56e03880770752 0x24a176c3a90b0d 0x5d410f834f0d92))) (q (q (w 0x17ec023860702b6 0xf7c17983210026 0x1dc07080df07f6 0x9141d4802b00e2) (w 0x20a0adc007086e 0x18fc32a865309aa 0x92415582c308da 0x1c12782ff0e56)) (q (w 0x1dc122815b04ce 0x56e21b82ed00e2 0x53210fc28b0bfd 0x20c14d828b0daa) (w 0x56c167821f0fda 0xbb421b82ff0646 0x914070807100ee 0x128c071851882b7)))) (q (q (q (w 0x38e068841d0992 0x155c07181030329 0xea41d985c50b9a 0x1dc14d87050936) (w 0x3ac35f421f80e2 0x364087802885db 0x3ac10682ec8053 0xecc08180290042)) (q (w 0x8603b829b0936 0x8407181830419 0xfec1ef83d9018a 0x126c1d483b3043e) (w 0x1c403b829b0e0a 0x11c12781228043 0x3841bf80150666 0x133c11940158752))) (q (q (w 0x384003862507e2 0x13fa023c60b0752 0xea40ca83ab05ae 0xf8c023860b00e2) (w 0x841a783ff07f6 0x91439580150752 0x1514038815b0a6e 0x540bf402182b6)) (q (w 0x15141d483fb07be 0x840b7829b0e0a 0x1c403b815b0e56 0x1c841234015848a) (w 0x5401540218bbe 0x62c0788188802b 0xa5c15482c0808f 0xc14102801e818b))))) (q (q (q (q (w 0x16cc2db8255018a 0xad4145823d0b4e 0x126c36d85b1059e 0x6fc2d2401f8536) (w 0x3cc34640d9814e 0x16fc2d1807d01c3 0x7f404140e38372 0xad42d385530b66)) (q (w 0xa6c36a83030602 0x1b6c2d880e30516 0x7a071c5af059e 0xba42da85a90442) (w 0x79417b401f81c6 0x20c00f85ab0b6e 0x1b6c2d8828b05fe 0x38c14d86d5059e))) (q (q (w 0xb9a00fc53301b2 0x77436d85330146 0x16c200fc01f03c6 0x1c3a06cc5ab05c2) (w 0x38e2d885cb010e 0x1602078c7050535 0x59427d41038d5a 0xa6419585e482b7)) (q (w 0x15520b2c24d0326 0x144013803d03f6 0x12d408481bb083e 0x33c0d785cf010a) (w 0x32c06a80d701a6 0x16c028841f0e46 0x9e403c81d1004e 0x14e02982a2804f)))) (q (q (q (w 0xab415780a90449 0x34e13c81d10d9e 0x9fc03c80af0121 0xedc15040d381a6) (w 0x34c32d80d58eba 0x1c2df40d380f2 0x99c06a817681af 0x34c127802d04c6)) (q (w 0x1e4048802f00ae 0x34e03c82a0805b 0x34c11680a3093d 0xb603c802d011e) (w 0x9e401681d10411 0x77c3764027804e 0xbc03c8027053a 0x9c04f8264804f))) (q (q (w 0x83c3804027805a 0x7a2016c2c70522 0x9e4392407984f2 0x4613c8010813f) (w 0x1e8a069c2790979 0x9e43f640d584f2 0x60e13c84b882ff 0xca20c4c2791051)) (q (w 0x9e4248418b84f2 0x39613c80e4832b 0x8a04ec2790139 0x9e4012402384f2) (w 0x6be13c8692804b 0x752091c2790245 0x9e409d41bb84f2 0x6fe13c82328277)))))) (q (q (q (q (q (w 0x4ba0aac27902a9 0x9e4419412f84f2 0x21613c808483ab 0x8720f1c2790f8d) (w 0x1f430a41e584f2 0x7240e5874a83d3 0x42c04940f181e2 0xa6c38284208217)) (q (w 0x16240de81c90396 0x4340f041c98056 0x16240de80f0821b 0x6f601581c90b86) (w 0x67c18e810b0c11 0x4ac30081cb038e 0x6e4078410b837a 0x42c078c5c30056))) (q (q (w 0x42c0f480768217 0x1f3c0c440f181e2 0x169a085c1df0616 0x11405040f181e2) (w 0x122c37b823a808b 0x9dc0ad4189851e 0x122c0c4821b032e 0x107402c415b851e)) (q (w 0x20620c4c0f100b3 0x26e0dc809b00fa 0x3820cbc2490f59 0x11f203bc09b00ee) (w 0x26e07882db058a 0x30406387d90add 0x6e6142863481c3 0xad20dec0770521)))) (q (q (q (w 0x1ccc33e41c780ee 0xb3203dc07b0a92 0x61e03b82b9030e 0x18e203dc07b0351) (w 0x1dc053828d01fa 0xac03d85d510da 0x64c006407b8a92 0x3f603b85ef088e)) (q (w 0x3f20e4c1930591 0x1b7403480a5014e 0x21b429385bb0a92 0x50435140fd80ee) (w 0x14040e481c300d2 0x6342a480e7014a 0x70e03b85270326 0x113c0e180a70bdd))) (q (q (w 0x16ec14784550522 0x1dc43680fd00fe 0x16432b40fd8a92 0x149c33185770152) (w 0x189c03d864910da 0x152403b80f101fa 0x1ee03b813280b3 0x4d207ec0770261)) (q (w 0x1dc0c6413180ee 0x4d603b818e8267 0xa2a0c6c0f10e3d 0x1dc147418f80ee) (w 0x72e03b829a8387 0xa8a0efc077053d 0x1dc15541e980ee 0x81603b82b083fb))))) (q (q (q (q (w 0x118a104c0f108c1 0x3c4162420d81e2 0x660788018841f 0x1a210ec0770565) (w 0x3c4372406980ee 0x88603b82b8843f 0xb0a112c0770581 0x1dc1ae423380ee)) (q (w 0x8f607887128477 0xb1a122c0f10731 0x1dc096424780ee 0x9260788418825b) (w 0x32100c0770401 0x3c407c400d80ee 0x24e03b809281e3 0x5da07cc07702d1))) (q (q (w 0x1dc037416980ee 0x5de03b825280df 0x9ea0b6c07702d9 0x1dc0be425380ee) (w 0x13603b804c82fb 0x3da0ecc07703b1 0x1dc08040f780ee 0x95e03b82568203)) (q (w 0x14a016c0770059 0x1dc16f405380ee 0x46603b811884c7 0x362023c077008d) (w 0x1dc06240d980ee 0x56e03b815a818b 0x62213bc07705c5 0x1bc4034407780ee)))) (q (q (q (w 0x42e0e2810a8313 0xbf20a6c14d0c5d 0x716116876f004e 0x1a2116c41d0419) (w 0xfc07e42798e2e 0x1a540fe427b8286 0x215400042858fea 0x18f429580870c7a)) (q (w 0xc7403440018dd2 0x600085be8517 0xaf400c87b901e1 0xe240fc40198112) (w 0x12402d84f683f3 0x33c0e78102851b 0x51405885dc8207 0xee41e7860e851f))) (q (q (w 0xa14093824706e2 0x12d4090880f0232 0x155407580cb020e 0x91a08cc06908a6) (w 0x7ec0348179051e 0x40c24b806901d6 0x40c3d081fa8207 0x73408385550232)) (q (w 0x32c0e7806908a6 0x1d8c2fa41038056 0x84a081c1030196 0x7442c082fb062a) (w 0x13d208cc0cb039e 0x125c1ca8033014a 0x73c06786ad0d36 0x7ac2ae849f0b02)))))))) (q (q (q (q (q (q (q (w 0x1cdc015884f0c16 0x41c0e181fd096e 0x4642b484530206 0x3242dd40338196) (w 0x2ec10383748193 0x4d2065c26f0916 0x33e37381bd089e 0x4660a083d1088d)) (q (w 0x91a093c059092d 0xdc43fe4179843e 0x74110406f80de 0x10d4034401b8036) (w 0x43e0878068803b 0x16ac2d7821d0b6d 0x9dc430861a839b 0x7340e580870daa))) (q (q (w 0x7460f68068839b 0x9b416882d30445 0x98c34181ef065a 0x17542e885c70b9a) (w 0x73c019839283d7 0x52c01440138026 0x188c100866e8053 0x52e1ef82248067)) (q (w 0x19cc28280010c55 0x11e2158046839f 0x1ee09881f100f5 0x32e25b826d0195) (w 0x1a3a00bc0170479 0x15da098c35706b2 0x14120f6c0c101f6 0x1abc04941f18002)))) (q (q (q (w 0x133428c81a10706 0x72c382841d0966 0x135c0fdc34f0343 0x151405b8522840f) (w 0x7fe0ff820c816f 0x171a106c30b0e0d 0x4940f242138486 0x10c208ec73d023a)) (q (w 0x1e2092c39d013a 0xf6203cc74d0d66 0x3c00941e58e86 0x10ca004c1d30012) (w 0x3b42a985b30492 0x4c411c400f8b6e 0xb44136832d03de 0x134417401385a6))) (q (q (w 0x149c0098200809b 0x11e423781ef0366 0x70c25b81e90d6a 0x16c343870881db) (w 0x20d404041318456 0x2b40f486b502a2 0x29c2a080a70162 0xa543e58092815b)) (q (w 0x2c60e5870507ba 0x29c2a680710159 0xd2c1bc81b680e3 0x29e14183190276) (w 0x1a2056c12b01e9 0x4ac02e405580aa 0x3d609e806880bb 0x48209dc14f00d1))))) (q (q (q (q (w 0x4ac0b041218256 0x1260248068827b 0x1a202dc05b00d1 0x45c034414f8ec6) (w 0x54623a8068822f 0x1a20b0c6dd00d1 0x211c03441b7903e 0x216095808483a7)) (q (w 0x47a08ec12b0239 0x3cc034411f8256 0x82e105806881e7 0x1a210fc22700d1) (w 0x4ac129415582aa 0xc601880688447 0x402112c26b00d1 0x45403441018256))) (q (q (w 0xa60148068822b 0x1a2027c04f00d1 0xa34034412b904a 0x1a60988068844f) (w 0x1c2028c051045d 0x50407a4071816a 0x113c0d6800d01ce 0xdcc1224131837a)) (q (w 0x1fc0b0422f84a2 0x90e10585268473 0x91605d80130105 0x752128c0710be5) (w 0x10a0a7c05b029e 0x28c28941d58032 0x178c14c85370656 0xbbc009421f843e)))) (q (q (q (w 0x177c100832d0d06 0x17ac2f285ef043e 0x70c25b848b00e2 0x87e0f4847908de) (w 0x4cc04380ab0a21 0x52407a84f101ce 0x6f4227800d0282 0x1444051853481eb)) (q (w 0x20c10f80f50326 0x94e02d837f0056 0x7040fa852d0459 0x4a412e82d105a6) (w 0x122c05180ab00d2 0x1cac3b681cb0e0a 0x16c12981310386 0xdfc0158083043e))) (q (q (w 0x924045827680d3 0x1074219824d01e2 0x14240e081f5029e 0x4c40c980690a3e) (w 0x87c0e1807104a6 0x16c1bf802b0106 0x64c436852680d3 0x87c03485d50262)) (q (w 0x16c1bf802b0106 0x3c60c9874880d3 0x16c03485cb0262 0xdfc0158083043e) (w 0x84c0ea832c80d3 0x17542e3826303d6 0x122c2ab85cd0ba2 0x7a423c846f0386)))))) (q (q (q (q (q (w 0x4b412b82268253 0x1c3c0d681310292 0x11bc0de844f001a 0x1bc1b6412d83d2) (w 0x71c16782bd0576 0x126c0c280ab0336 0x4a037c1910396 0x12dc245806f0086)) (q (w 0x7a423c846f0386 0x70406540138402 0x28c29d801301c2 0x72c24d81c306fe) (w 0xac041812d02de 0x6417580528027 0xcb40f7868301da 0x142428b826d0402))) (q (q (w 0x64c00985230a3e 0x20c015837f025a 0x7a423781c30916 0x125c0d982428027) (w 0x4a400980590462 0x20c015804f06fe 0x1d22009c1e908f2 0x1a400980f101c6)) (q (w 0xdfc0de844f043e 0x8f2009c0830056 0x4d40b680c30116 0xf82034c0eb03c2) (w 0xaa4045820f098e 0x10fc09a816d05e2 0x178c0b780eb0532 0x1c42e0855b0bd6)))) (q (q (q (w 0x7a424281bd089e 0x1742037c1cb0e0a 0xd42061c557021a 0x30c0b780690ade) (w 0x6f42278425028a 0x5a034c1cb0e0a 0x175444a849702da 0x1bc034857700b2)) (q (w 0x14412e81f30432 0xdfc39580850106 0x72c38281bd089e 0x146009802b002f) (w 0xcb409a80190105 0x9040b780eb0402 0x17ac2f285ef0bbe 0x1c42e0855b0bce))) (q (q (w 0x6f422781c30916 0xf6200cc1e908de 0x187a037c35b06aa 0x1a41ab865d0f62) (w 0x640e5849b0106 0x5b4045820e8033 0x4d4070c4170106 0x175444a80c901c7)) (q (w 0x113c00c85770cc6 0xdfc028802b037a 0x1c436640138026 0x64c05785108033) (w 0x6600c801280a3 0x3d40a4804909e1 0x1754028c051001a 0x32604180190026))))) (q (q (q (q (w 0x12427380a309d1 0x1c3c0988149010e 0x3b60de844f001a 0x3b40c980af03b5) (w 0x64c057852681db 0x49c02a813101e3 0x20c06480ed009e 0x6601580130032)) (q (w 0x17042ea81450185 0x6f421280710b9a 0x55c05e84f2809f 0x3ac09a8083028e) (w 0x113c2f585ef0bbe 0x20a05ec16f037a 0x1c14037806980d2 0x3c40d640c38396))) (q (q (w 0x5bc05e80c3112a 0xdfc0388017009e 0x640de844f0026 0x5e2ec80138056) (w 0x14aa00cc01304a1 0x2f609881930dd2 0x4c038805b0be6 0x12428240c9802e)) (q (w 0x3b600681310292 0x3b40e0822f04dd 0x9b4100832d054e 0x196c339867d0c56) (w 0x122c25b80c90be6 0x4c1bf80710386 0x5bc0614017802e 0x1c4061c5f30cfa)))) (q (q (q (w 0x3261bf804f0026 0x1c400b80c3009d 0x20a00bc01306fe 0x6400b85d500a2) (w 0x3b40c984e0809f 0x5c009804f0cfa 0x4e01580c90032 0x93c06e81230be5)) (q (w 0x5e00980710bba 0x66127876d0245 0x1cac00985c50bb2 0x660048018809f) (w 0x38a028c05b0179 0x113c2bf867301d6 0x1c140b7806f037a 0x13c02880bd8396))) (q (q (w 0x4c39580170032 0x2f42ec40178056 0x6bc1f287c48033 0x1cf406a87590276) (w 0x13e00487bb073a 0x35410c817b0fcd 0x243dd839d0d5a 0x6cc055852a8013)) (q (w 0x19cc00088410a0a 0x11e4027862b0cb6 0x4c041872b03d2 0x65c2ec4001802e) (w 0x5c009872b0002 0x1c14037807680a3 0x7c203bc16f0396 0x193403b852b0156))))))) (q (q (q (q (q (q (w 0x15fc32d80bd8ce6 0x40cb80510c56 0xac009872b002e 0x6608e80188003) (w 0xac00080130e56 0x13e02781968003 0x1460cb810b00f1 0x221a004c009032d)) (q (w 0x1cac0008017009e 0x4c39580190026 0x52400640018056 0x6b406080468027) (w 0x1c1403781bd089e 0x1efa00bc16f0396 0xa1c03540198456 0x13e2268132808f))) (q (q (w 0x9e407382390269 0x6f4227806b838a 0x1e602d816f0002 0x8940b0802f04f9) (w 0x16c03c80318062 0x9d41ee40798002 0x179412081670466 0xf72061c1cb0e0a)) (q (w 0x5bc0e587050f0a 0x1894122866c8193 0x12dc24586550cea 0xba40f4846f0386) (w 0x824265851881bb 0x8cc0c782370406 0xf6406482a505fe 0x1bc0ef84d707ba)))) (q (q (q (w 0x38e0e5870502de 0x52429180ab09f9 0x5c31180cb0326 0x38c063834f0cde) (w 0x83406440c78386 0x30c06e80c702be 0x1e4000816f00e2 0x1c140f340c38f26)) (q (w 0x1b411e40c78396 0x6b438780c101de 0x5bc03781bd089e 0x151a036c1cb0e0a) (w 0x1dc064c5250146 0x19542b986250c8e 0x72c382815c80ef 0xb4c10484ca8197))) (q (q (w 0xcb43de80830a32 0xf6415280cb0176 0x70c245834f07ba 0x5bc03781df09ae) (w 0x7fa05dc1cb0e0a 0x107413480f70602 0x188c322826d065a 0x122c05d856f0066)) (q (w 0x1c140b7806f0386 0x19ba019c0770396 0x77c26b857703f6 0x72c382816f00de) (w 0x18fc32880828177 0x1dc05d80330ca6 0x72c38280790186 0xce3c9816f0002))))) (q (q (q (q (w 0x1ae000805b00d5 0x70c24587c90659 0x1c141a783dd052a 0x19cc315816f0396) (w 0x113c035867d0cf2 0x4019816f037a 0x1ae019865b0f26 0x4018c05b0061)) (q (w 0x2f4315405b80d6 0xcc035805b0afe 0xce019865b0f26 0x1bac14a814b07f9) (w 0xcc000823f0616 0x13c40c9801280b7 0x1762009c0b30a22 0x64c291405b80b6))) (q (q (w 0x2a42a3834f002e 0xc2c0f28167015e 0x40e5870500e2 0x1ae02d816f0066) (w 0xf74295819300d9 0x5bc0e58705069e 0x17cc33c8673015e 0x403580710066)) (q (w 0x2bc009405b80b6 0xcc2ea80710b82 0x79a035c0790027 0x1de0e5870502de) (w 0x1e600080a90a8d 0x64412683710d6d 0x19440f7806d06d2 0xf641ef808302ba)))) (q (q (q (w 0x1c1424d834f07ba 0x2da036c16f0396 0x1e403680170326 0x16c009806b00ee) (w 0x4e03880010066 0x19c10a827104c1 0x3440b8825e802f 0x1ec07d801b031a)) (q (w 0x174c2e085d501d6 0x155c2e685d1047e 0x1c140de842500e2 0x6e00980010396) (w 0x85c09f83b9105d 0x17ac2f785ed02ce 0x1bc03486748067 0x6c019870502de))) (q (q (w 0x126c0ef84d70026 0x40de84250396 0x7040d6405b80e2 0x1c2a034c0eb027e) (w 0x3a41ca82491012 0x51407d81a50866 0x7b4034866f0a8a 0x1bc019805b0212)) (q (w 0x12dc038801b02de 0x6f422784250386 0x135c0e587050936 0x16e009800103be) (w 0x109403880330b81 0x135c0e5849b037a 0xce009800103be 0x6c33c80690ce5)))))) (q (q (q (q (q (w 0x113c009803300b6 0xac00081bd084a 0x39c0a0812a8027 0x156c03787e08037) (w 0x5bc000807102ce 0xce3c981cb0e0a 0x40d6801b0019 0x4c0de844f002a)) (q (w 0x64c00080c8801b 0x1bc10381de802b 0x6e0e5870502de 0x64c00983b310e6) (w 0x56409a405b801a 0x304438856f0442 0xcc006801500b6 0x1c140de844f02de))) (q (q (w 0x3601587930396 0x59c08480eb0099 0x135c2ad85ed0bd6 0x2942a2401583be) (w 0x6b416e80eb09fa 0x3400a81bd089e 0xce03880010f26 0x1a409a857301c1)) (q (w 0x6f4227842501d6 0x72c382816f00de 0x54019819310e6 0x343c9800100e2) (w 0x6fc3f2400d8056 0x342ec401583ba 0x15fc00d86728067 0x3401983b30cf2)))) (q (q (q (w 0x601580010026 0x360ca856101a5 0x1b6a009c00101e5 0x7c06b401b8002) (w 0x7e000802b049e 0xce127812f0245 0x5140d1809902f1 0x16cc2dd85b70b5e)) (q (w 0x1e4c00080710b4a 0x1363958013010a 0x3c10c87b70b5d 0x51412380930a66) (w 0x9542df81990b72 0x403885a50b76 0xac3c9804d0026 0x7d4116400f803e))) (q (q (w 0x3640e182d105a6 0x16cc2dd81450102 0x403885a50aa6 0x163a007c00f0026) (w 0x3c2d8401f80ba 0x148a007c01b0002 0x6e28b84e70f16 0x145c28d80430a45)) (q (w 0x9540d085b8809b 0x7f439b85bf023a 0x154c2d183b30e56 0x4c000800f0b66) (w 0x3e0cf80018056 0x2009c28b0001 0x1f4000405b8356 0x1ae083805a80d3))))) (q (q (q (q (w 0x2036c1730001 0x69c000406f8226 0x1de0d4800080e3 0x203cc10f0001) (w 0x1c9c000407b8222 0x20608d800080fb 0x2042c1890001 0x740004093822e)) (q (w 0x2660a88000803b 0x2007c00f0361 0x1fec00040b7877a 0x2f607f80008177) (w 0x2060c71d0001 0xe8400040c38272 0x32e08a80008193 0x2014c0290001))) (q (q (w 0xc5403a4001868a 0x5d403b40758f6e 0x34e0e7865a81a3 0x1f7406bc07d1021) (w 0x213c2d540d9810a 0x1da06ec5b70b5e 0x21404940e182d6 0x6fc1fe40938e56)) (q (w 0x1c22d83e907da 0x7400840e3849e 0x7600980308023 0x32a018c0e103b1) (w 0x2640b0408d811a 0x74c133823281cf 0x9c17b82ff01ce 0x35c06540e782c2)))) (q (q (q (w 0x39c009805b010a 0x1d603a805a81af 0x35c00180050fb9 0x196a06bc0e70026) (w 0x74c03280bf0e66 0x9c04c820b036e 0x61a032c1610fa6 0x41c0588811052a)) (q (w 0x16c402d815f010a 0x20c30e81ef0caa 0xac0f484790ca6 0x19606b80650026) (w 0x66a01ac035012d 0x39403383df033a 0x5ac036815d02fa 0xf403c80cb00ee))) (q (q (w 0xb3c02d80a10092 0x11bc04180a302ee 0x4c0e5870503d2 0x2840248065003a) (w 0x25e16a81cc80f3 0x1e401e80490035 0x25c0f4846f0142 0x6e0418065003a)) (q (w 0x1c8c026808d00e1 0x11e4042801b00fe 0x19400e809703d2 0x13200dc02b0106) (w 0x1fc0158049812e 0x11e402a820b0142 0x20c00e81e90036 0x23c024401b80ca))))))))) (q (q (q (q (q (q (w 0x19400e404980fe 0x80c062809a80f3 0x81404580870112 0x19540af805301ee) (w 0x16c40498299043a 0x18740f7863f0ad6 0x6c03c802b0ca6 0x17b200dc08300ca)) (q (w 0x3742dc4053836a 0x29c18c830880cb 0xfb41f4801480f3 0x74c04c4015813e) (w 0x58401382f70316 0x36400ec01b003a 0x64c01840858026 0x154050807f009a))) (q (q (w 0x41c065806500a6 0x7a423c808300b6 0x7404281fd0e6e 0xc600d80b50026) (w 0x1dc0b5801702b9 0xc402c80c3007a 0x1c140f4846f0166 0x4c04280af0396)) (q (w 0xac00d8083003a 0x7440008010802f 0x54003806704ce 0x4c0f4846f0036) (w 0x60c0aa824a8003 0xf4000807700da 0xac04280310186 0x5c0148013015e)))) (q (q (q (w 0x5fc01a40018036 0x99c0a0823a8023 0x39444b82190eb2 0x48c35680d5020e) (w 0x324000873d073a 0x7f436280fc8027 0x5e0a2806b002b 0x34200dc03700b5)) (q (w 0x1ac016401d800a 0x2ac020888c8053 0x14da01ac0bb0063 0x1c8c050803d002e) (w 0xd4005805900ee 0x5e00e80a50002 0x402e87230141 0x5601e8014803b))) (q (q (w 0x55c12082d50511 0xd62f288770a26 0xfec1be83eb0209 0x16c037845d01ca) (w 0x1b403b80b905fa 0x28402f806100ee 0x2b405d80250182 0x963af80810002)) (q (w 0x1efc22e87f701a1 0x96012800500b6 0x152401a86e701f5 0x41c02280ab0092) (w 0x11e4000805b0176 0xd60de842503d2 0x16c06181070029 0x14dc01bc145002b))))) (q (q (q (q (w 0x204012803500b2 0x9605280830002 0x5e0128689002d 0x200ec01d00ed) (w 0x400b84470052 0x5d406f8120802f 0x14012c07700b6 0x5c43440358006)) (q (w 0x5c2238028802f 0x56c04140178002 0x10615f84508053 0x13608180cd00e1) (w 0x16c040807b023d 0x14e00b80010176 0x4cc16a80f902c9 0x7a423c81570a26))) (q (q (w 0x16942f281bd089e 0x163c01e810080ab 0x169407580550156 0xdc0de84250bd6) (w 0x402980590106 0x16940758054806f 0x7e411a403d8bd6 0xfd2029c28103c6)) (q (w 0x1dc0c882110d86 0x14c11186f90526 0x604132805b0002 0x1040b485b080a7) (w 0x1b9a02ac1bd08ae 0x29422382470052 0x9fc133805300aa 0x20c02d803d020e)))) (q (q (q (w 0x15c0478027005e 0xdc001800510be 0x1efa00bc0170002 0x9e05d805b0076) (w 0x7e00580ab003d 0x13dc27e82d909fd 0x1ac032802d0286 0x2ec04080310042)) (q (w 0x9c04181df09ae 0x11b400440218002 0x144c0d985f308ee 0x17942d285df10ee) (w 0x117402d40098106 0x6ba013c3d102a6 0x1cf404e87f7026e 0x9a014c125073a))) (q (q (w 0xa4052806300c2 0x17405080bd0e56 0x30400580010142 0x8405e872b02c6) (w 0x25c2954027802e 0x194c0438042806f 0x18742d8863f0a3a 0x11e43958197006e)) (q (w 0xb64292403783d2 0x33a01dc50f0a46 0xec04b85b1010e 0x20c0e5870502ba) (w 0x20c013803701c2 0x5c0008021003e 0x8604080ba803f 0x1cac03a8029017d)))))) (q (q (q (q (q (w 0xb2c075804e804f 0x210433980870326 0x20c29585bf10aa 0x1cac0008009004e) (w 0x36c0684009802e 0x24055872f027a 0x43df87bb0712 0x7c002805b00de)) (q (w 0x34a004c0170e56 0x7a423c8049008a 0x1cac0418009032e 0x4012801f002e) (w 0x2600f80050006 0x1fdc27d803f0025 0xe2432d80010052 0x5c3df82290716))) (q (q (w 0x1402d80090c3a 0x10c0dc4013803e 0x114055807f029a 0x11e4212827b09f6) (w 0x18fc0f481bd0106 0x402d81070026 0x16c42f2861d003e 0xc00280250012)) (q (w 0xcc004c001003e 0x1d4400a4013802e 0x304050804b0be6 0x2401080130002) (w 0x16c40e4851c8027 0x8c10d85050be6 0x7a40de86b508ae 0xbc13f804704ce)))) (q (q (q (w 0x4c1c7885f011e 0x4e00b80090002 0x28400fc72300ed 0x1a011c04b0062) (w 0x93c00f87c1012a 0x1a00fc0170012 0x2dc0f180bf05ca 0x1f40718017049e)) (q (w 0x8c00f876f0176 0x242003c0170012 0x7e00380c10dd2 0xc3c1f78011017d) (w 0x96c006847f056e 0x1cc17e82f70e32 0x4012807700fa 0x1dbc0038013002e))) (q (q (w 0x2400f80a10096 0x5ac0a18272801b 0x72c3828077002a 0x1c00085f30023) (w 0x284025804d001a 0x4c041801f0ede 0x4c01a8009049e 0x1a440c40078002)) (q (w 0x6c0124007800e 0x3605980068013 0x204006805d0185 0x7da009c0010042) (w 0x50408c81d70712 0x5e0008259088e 0x2cc000805b002a 0x4e0098021000e))))) (q (q (q (q (w 0x28200ac0410db5 0x400980910012 0x2c006801c8013 0x44063400b8012) (w 0x1dc0b580830166 0x1c000807d0dd6 0x42006c0090026 0x2a42f9801500f2)) (q (w 0x1c00580b30002 0x6f422b800d0012 0xb2004c0830026 0x10ec13d400b888e) (w 0x18ac2df85050392 0x2c02885f30a56 0x1c39580b30002 0x17aa005c05b020e))) (q (q (w 0xb3401c8367002a 0x2254385826f0532 0x91c23c8457096e 0xe240f481bd0386) (w 0x9fc13282670506 0x6400b807f005e 0x15c42f80a90376 0x402d81070016)) (q (w 0x20c00480b3000a 0xc0008025000e 0x1a000c009000a 0x1a000c001015e) (w 0x60158001016a 0x180c00040038abe 0x4001800e8003 0x0)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h79 h80 h95 h107 h123 h124 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u34 Z1802 34),(R (R Z3228 u94 94) u125 125),Z4087⟩,⟨Z515,Z2044,Z3737,Z515⟩,⟨(R u82 Z1009 82),Z2330,Z3914,(R u82 Z1009 82)⟩,⟨(R Z1337 u94 94),(R (R Z2721 u55 55) u61 61),(R Z4016 u62 62),(R Z1337 u94 94)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1875 u5 5),Z3335,Z4107⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R Z2116 u107 107) u121 121),Z3799,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨Z1072,Z2374,Z3933,Z1072⟩,⟨(R u30 Z1452 30),Z2783,(R Z4033 u62 62),(R u30 Z1452 30)⟩⟩,⟨⟨(R u79 Z328 79),(R u34 Z1922 34),Z3540,Z4125⟩,⟨(R u18 (R u1 Z833 1) 18),Z2183,Z3837,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,(R Z2459 u16 16),(R Z3952 u14 14),Z1182⟩,⟨(R u30 Z1617 30),(R Z2883 u55 55),Z4050,(R u30 Z1617 30)⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z2008 u111 111) u119 119),Z3639,Z4144⟩,⟨(R u82 Z912 82),(R u124 Z2266 124),Z3884,(R u82 Z912 82)⟩,⟨Z1229,(R u98 (R u82 Z2586 82) 98),Z3992,Z1229⟩,⟨(R u98 Z1737 98),(R (R (R Z2991 u26 26) u60 60) u62 62),(R Z4068 u107 107),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1826 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4093⟩,⟨Z528,Z2051,Z3756,Z528⟩,⟨Z1038,Z2357,Z3920,Z1038⟩,⟨(R Z1363 u59 59),Z2736,Z4020,(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z126 65),Z1886,Z3446,(R Z4111 u121 121)⟩,⟨(R u80 (R u79 Z807 79) 80),(R u34 Z2134 34),Z3806,(R u80 (R u79 Z807 79) 80)⟩,⟨(R u82 Z1115 82),(R u63 Z2385 63),(R Z3937 u121 121),(R u82 Z1115 82)⟩,⟨(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2794,(R Z4037 u91 91),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1942 98),Z3575,Z4129⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2193 u59 59),Z3847,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1202,(R u80 Z2479 80),(R Z3957 u14 14),Z1202⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2901,(R Z4054 u107 107),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z2013,Z3682,(R Z4148 u121 121)⟩,⟨Z934,Z2276,(R Z3896 u14 14),Z934⟩,⟨Z1234,(R (R Z2615 u55 55) u59 59),Z3998,Z1234⟩,⟨(R u98 (R Z1745 u66 66) 98),(R u124 (R u123 Z3100 123) 124),Z4072,(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1837 98),Z3317,(R Z4097 u121 121)⟩,⟨(R (R Z562 u91 91) u107 107),Z2059,Z3762,(R (R Z562 u91 91) u107 107)⟩,⟨Z1057,Z2363,Z3924,Z1057⟩,⟨Z1394,(R (R Z2750 u119 119) u125 125),Z4024,Z1394⟩⟩,⟨⟨(R u65 Z130 65),Z1900,Z3493,(R Z4116 u107 107)⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z2154 98),Z3813,(R u80 (R u79 Z811 79) 80)⟩,⟨(R Z1153 u55 55),(R u63 Z2396 63),(R Z3943 u14 14),(R Z1153 u55 55)⟩,⟨(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2805,(R Z4041 u91 91),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62)⟩⟩,⟨⟨(R u79 Z341 79),Z1959,Z3601,Z4134⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2224,Z3861,(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26)⟩,⟨Z1217,Z2511,Z3982,Z1217⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z2909 u119 119) u128 128),(R Z4059 u115 115),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z434 65),Z2021,Z3716,(R (R Z4155 u115 115) u121 121)⟩,⟨(R Z940 u20 20),(R Z2297 u61 61),Z3902,(R Z940 u20 20)⟩,⟨Z1251,Z2647,(R Z4006 u115 115),Z1251⟩,⟨Z1765,(R u124 Z3111 124),(R Z4076 u121 121),Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1852,Z3325,(R Z4103 u107 107)⟩,⟨(R u13 Z637 13),Z2076,Z3786,(R u13 Z637 13)⟩,⟨Z1065,Z2368,(R Z3929 u107 107),Z1065⟩,⟨(R u124 Z1438 124),(R (R Z2778 u22 22) u62 62),(R Z4028 u115 115),(R u124 Z1438 124)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1910 34),Z3517,(R Z4120 u107 107)⟩,⟨(R u80 Z818 80),Z2172,Z3829,(R u80 Z818 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2452,(R Z3948 u14 14),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u63 Z1566 63),Z2872,(R Z4045 u91 91),(R u63 Z1566 63)⟩⟩,⟨⟨Z345,(R Z1984 u55 55),Z3620,(R Z4138 u121 121)⟩,⟨(R u82 Z906 82),Z2241,Z3880,(R u82 Z906 82)⟩,⟨Z1225,(R u34 (R u18 Z2560 18) 34),Z3986,Z1225⟩,⟨(R u98 Z1731 98),(R (R Z2934 u59 59) u61 61),(R Z4064 u62 62),(R u98 Z1731 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2039,Z3722,(R Z4161 u62 62)⟩,⟨(R u82 Z998 82),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3908,(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),(R u124 Z2690 124),Z4010,(R u82 Z1316 82)⟩,⟨(R (R Z1798 u107 107) u115 115),(R (R Z3224 u125 125) u128 128),(R Z4082 u107 107),(R (R Z1798 u107 107) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z1810 34),(R (R Z3229 u94 94) u128 128),Z4089⟩,⟨Z516,Z2045,Z3738,Z516⟩,⟨(R u82 Z1012 82),Z2331,(R Z3915 u121 121),(R u82 Z1012 82)⟩,⟨Z1343,(R (R Z2722 u55 55) u61 61),(R Z4017 u91 91),Z1343⟩⟩,⟨⟨(R u65 Z115 65),(R Z1877 u5 5),Z3337,(R Z4108 u115 115)⟩,⟨(R u80 (R u79 Z804 79) 80),Z2117,Z3800,(R u80 (R u79 Z804 79) 80)⟩,⟨Z1074,Z2375,(R Z3934 u115 115),Z1074⟩,⟨(R u30 (R u13 Z1455 13) 30),Z2787,(R Z4034 u91 91),(R u30 (R u13 Z1455 13) 30)⟩⟩,⟨⟨Z330,(R u98 Z1932 98),Z3542,Z4126⟩,⟨(R u18 (R u1 Z836 1) 18),Z2185,Z3839,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1190,(R Z2460 u16 16),(R Z3954 u14 14),Z1190⟩,⟨(R Z1631 u16 16),(R Z2884 u55 55),Z4051,(R Z1631 u16 16)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z2009 u111 111) u119 119),Z3641,Z4145⟩,⟨(R u82 Z914 82),(R u124 Z2268 124),Z3885,(R u82 Z914 82)⟩,⟨Z1231,(R u98 (R u82 Z2587 82) 98),Z3994,Z1231⟩,⟨(R u98 Z1739 98),(R u124 Z3003 124),Z4069,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1827 98),(R u63 Z3272 63),Z4094⟩,⟨Z532,Z2053,Z3758,Z532⟩,⟨(R (R Z1044 u5 5) u22 22),Z2358,Z3921,(R (R Z1044 u5 5) u22 22)⟩,⟨(R Z1364 u59 59),Z2745,Z4021,(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z127 65),Z1892,Z3488,(R Z4113 u62 62)⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z2145 98),Z3808,(R u80 (R u79 Z808 79) 80)⟩,⟨Z1129,(R u63 Z2388 63),(R Z3939 u62 62),Z1129⟩,⟨(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2795,(R Z4038 u91 91),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1943 98),Z3577,(R Z4130 u121 121)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2195 u59 59),Z3848,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1212,(R (R Z2482 u111 111) u128 128),(R (R Z3958 u14 14) u121 121),Z1212⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2904,Z4056,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u1 Z420 1),Z2016,Z3683,(R Z4152 u62 62)⟩,⟨Z935,Z2281,Z3899,Z935⟩,⟨Z1235,(R (R Z2616 u55 55) u59 59),Z3999,Z1235⟩,⟨Z1746,(R u124 (R u123 Z3101 123) 124),(R Z4073 u115 115),Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1839 98),Z3318,(R Z4098 u121 121)⟩,⟨(R u80 Z597 80),Z2063,Z3763,(R u80 Z597 80)⟩,⟨Z1058,Z2364,Z3925,Z1058⟩,⟨Z1400,(R (R Z2752 u119 119) u125 125),Z4025,Z1400⟩⟩,⟨⟨(R Z188 u66 66),Z1901,Z3495,(R Z4117 u107 107)⟩,⟨(R u80 (R u79 Z812 79) 80),(R u98 Z2157 98),Z3817,(R u80 (R u79 Z812 79) 80)⟩,⟨(R Z1154 u55 55),(R u63 Z2399 63),(R (R Z3944 u14 14) u91 91),(R Z1154 u55 55)⟩,⟨(R u63 Z1557 63),Z2859,(R Z4042 u91 91),(R u63 Z1557 63)⟩⟩,⟨⟨Z342,(R Z1979 u55 55),Z3613,(R Z4135 u115 115)⟩,⟨(R u82 Z901 82),Z2228,Z3866,(R u82 Z901 82)⟩,⟨Z1218,(R (R Z2538 u115 115) u121 121),(R Z3983 u91 91),Z1218⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z2910 u119 119) u128 128),Z4060,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u65 Z440 65),Z2025,Z3718,(R (R Z4157 u62 62) u115 115)⟩,⟨(R (R Z967 u91 91) u115 115),Z2307,Z3903,(R (R Z967 u91 91) u115 115)⟩,⟨Z1267,Z2653,Z4007,Z1267⟩,⟨Z1766,(R u124 Z3112 124),(R Z4078 u62 62),Z1766⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1854,Z3327,Z4104⟩,⟨(R (R (R u13 (R Z639 u5 5) 13) u14 14) u15 15),Z2097,Z3787,(R (R (R u13 (R Z639 u5 5) 13) u14 14) u15 15)⟩,⟨Z1069,Z2369,Z3930,Z1069⟩,⟨(R u124 Z1439 124),(R (R Z2779 u22 22) u62 62),Z4029,(R u124 Z1439 124)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1911 34),Z3536,(R (R Z4121 u107 107) u121 121)⟩,⟨(R u80 Z819 80),Z2174,Z3830,(R u80 Z819 80)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2456,(R Z3949 u14 14),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u63 Z1568 63),Z2878,(R Z4046 u91 91),(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z346 79),Z1988,Z3632,(R Z4140 u62 62)⟩,⟨(R u82 Z907 82),(R Z2249 u60 60),Z3881,(R u82 Z907 82)⟩,⟨Z1226,(R u34 (R u18 Z2561 18) 34),Z3987,Z1226⟩,⟨(R u98 Z1732 98),(R (R Z2935 u59 59) u61 61),Z4065,(R u98 Z1732 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2040,Z3724,(R Z4162 u121 121)⟩,⟨(R u82 Z1000 82),(R (R Z2327 u77 77) u125 125),Z3909,(R u82 Z1000 82)⟩,⟨(R u82 Z1322 82),(R u124 Z2691 124),(R Z4011 u121 121),(R u82 Z1322 82)⟩,⟨Z1799,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4084,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z1811 34),(R u63 Z3236 63),Z4090⟩,⟨Z520,Z2046,Z3739,Z520⟩,⟨Z1021,(R (R Z2354 u14 14) u62 62),(R Z3917 u62 62),Z1021⟩,⟨Z1349,(R (R Z2724 u55 55) u61 61),Z4018,Z1349⟩⟩,⟨⟨(R u65 Z117 65),Z1880,Z3339,Z4109⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 Z2125 34),Z3803,(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1103 82),Z2377,Z3935,(R u82 Z1103 82)⟩,⟨(R (R (R Z1494 u77 77) u94 94) u95 95),Z2788,(R Z4035 u91 91),(R (R (R Z1494 u77 77) u94 94) u95 95)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1936 98),Z3543,(R Z4127 u115 115)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2188,Z3840,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1191,(R u80 Z2474 80),(R (R Z3955 u14 14) u115 115),Z1191⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z2897,Z4052,(R (R (R Z1654 u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z2010 u111 111) u119 119),Z3661,Z4146⟩,⟨(R u82 (R Z916 u66 66) 82),(R u124 Z2269 124),Z3886,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1232,Z2597,(R Z3995 u107 107),Z1232⟩,⟨(R u98 Z1740 98),(R u124 Z3004 124),Z4070,(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1828 98),(R u63 Z3273 63),Z4095⟩,⟨(R u79 Z539 79),Z2054,Z3760,(R u79 Z539 79)⟩,⟨(R (R Z1048 u5 5) u22 22),Z2361,Z3922,(R (R Z1048 u5 5) u22 22)⟩,⟨(R Z1366 u59 59),(R (R Z2747 u119 119) u125 125),Z4022,(R Z1366 u59 59)⟩⟩,⟨⟨(R u65 Z128 65),Z1893,Z3489,(R Z4114 u107 107)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z2148 98),Z3809,(R u80 (R u79 Z809 79) 80)⟩,⟨Z1135,(R u63 Z2390 63),(R Z3941 u14 14),Z1135⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),Z2802,(R (R Z4039 u91 91) u107 107),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩⟩,⟨⟨Z336,(R u98 Z1948 98),Z3578,(R Z4132 u62 62)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2196 u59 59),Z3849,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1213,Z2488,(R (R Z3960 u14 14) u62 62),Z1213⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z2906 u119 119) u128 128),Z4057,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u1 Z421 1),Z2019,Z3684,(R Z4153 u115 115)⟩,⟨Z936,(R u13 Z2283 13),Z3900,Z936⟩,⟨Z1247,(R (R Z2619 u55 55) u59 59),Z4000,Z1247⟩,⟨Z1754,(R u124 (R u123 Z3105 123) 124),Z4074,Z1754⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1841 98),Z3322,(R Z4101 u62 62)⟩,⟨(R u80 Z598 80),Z2064,Z3764,(R u80 Z598 80)⟩,⟨Z1063,Z2365,Z3927,Z1063⟩,⟨(R u124 Z1433 124),Z2753,Z4026,(R u124 Z1433 124)⟩⟩,⟨⟨(R Z190 u66 66),Z1903,Z3496,(R (R Z4118 u107 107) u115 115)⟩,⟨(R u80 (R u79 Z813 79) 80),(R u98 Z2158 98),Z3823,(R u80 (R u79 Z813 79) 80)⟩,⟨(R Z1155 u55 55),Z2435,(R Z3945 u14 14),(R Z1155 u55 55)⟩,⟨(R u63 Z1560 63),Z2870,(R Z4043 u91 91),(R u63 Z1560 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1982 u55 55),Z3614,Z4136⟩,⟨(R u82 Z902 82),Z2230,Z3868,(R u82 Z902 82)⟩,⟨Z1223,(R u34 (R u18 Z2551 18) 34),(R Z3984 u91 91),Z1223⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z2911 u128 128),Z4061,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z441 65),Z2028,Z3719,Z4158⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z2323 u111 111) u125 125),Z3905,(R (R Z969 u91 91) u115 115)⟩,⟨(R (R Z1285 u91 91) u121 121),(R (R Z2671 u20 20) u60 60),Z4008,(R (R Z1285 u91 91) u121 121)⟩,⟨Z1779,(R (R u124 Z3123 124) u128 128),Z4080,Z1779⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1860,Z3328,Z4105⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R Z2112 u107 107),Z3789,(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨Z1070,Z2370,Z3931,Z1070⟩,⟨(R u124 Z1440 124),Z2781,Z4030,(R u124 Z1440 124)⟩⟩,⟨⟨Z300,(R u34 Z1916 34),Z3538,(R (R Z4123 u62 62) u107 107)⟩,⟨(R u80 Z821 80),Z2179,Z3831,(R u80 Z821 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2457 u16 16),(R (R Z3950 u14 14) u107 107),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u63 Z1571 63),(R Z2880 u55 55),(R (R Z4047 u91 91) u121 121),(R u63 Z1571 63)⟩⟩,⟨⟨Z349,Z1997,Z3635,(R Z4141 u115 115)⟩,⟨(R u82 Z909 82),(R u124 Z2261 124),Z3882,(R u82 Z909 82)⟩,⟨Z1227,(R u98 (R u82 Z2577 82) 98),Z3988,Z1227⟩,⟨(R u98 Z1735 98),(R (R Z2938 u59 59) u61 61),Z4066,(R u98 Z1735 98)⟩⟩,⟨⟨(R Z507 u66 66),Z2042,Z3725,(R Z4164 u62 62)⟩,⟨(R u82 Z1007 82),(R (R (R Z2328 u77 77) u111 111) u125 125),(R Z3912 u115 115),(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),(R u124 Z2693 124),(R Z4012 u121 121),(R u82 Z1323 82)⟩,⟨(R u34 Z1800 34),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4085,(R u34 Z1800 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 Z1813 34),(R u63 Z3246 63),(R Z4092 u115 115)⟩,⟨Z522,Z2047,Z3745,Z522⟩,⟨Z1023,Z2356,(R Z3918 u14 14),Z1023⟩,⟨Z1355,(R (R Z2726 u55 55) u61 61),Z4019,Z1355⟩⟩,⟨⟨(R u65 Z125 65),Z1881,Z3341,Z4110⟩,⟨(R u80 (R u79 Z806 79) 80),(R u34 Z2128 34),Z3805,(R u80 (R u79 Z806 79) 80)⟩,⟨(R u82 Z1109 82),Z2381,Z3936,(R u82 Z1109 82)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z2793,(R Z4036 u91 91),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z333,(R u98 Z1937 98),Z3574,Z4128⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2191 u59 59),Z3842,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1192,(R u80 Z2476 80),(R Z3956 u14 14),Z1192⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2898,Z4053,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z406,Z2011,Z3680,(R Z4147 u121 121)⟩,⟨Z917,(R Z2271 u107 107),Z3895,Z917⟩,⟨Z1233,Z2604,(R Z3996 u107 107),Z1233⟩,⟨(R u98 Z1742 98),(R u124 (R u123 Z3099 123) 124),Z4071,(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1836 98),(R u63 Z3274 63),Z4096⟩,⟨(R u79 Z543 79),Z2056,Z3761,(R u79 Z543 79)⟩,⟨Z1051,Z2362,(R Z3923 u91 91),Z1051⟩,⟨(R Z1367 u59 59),(R (R Z2748 u119 119) u125 125),(R Z4023 u107 107),(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z129 65),Z1894,Z3491,(R Z4115 u107 107)⟩,⟨(R u80 (R u79 Z810 79) 80),(R u98 Z2151 98),Z3810,(R u80 (R u79 Z810 79) 80)⟩,⟨(R Z1151 u55 55),(R u63 Z2394 63),(R Z3942 u14 14),(R Z1151 u55 55)⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),Z2804,(R Z4040 u91 91),(R (R (R Z1499 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z340 79),Z1958,Z3579,Z4133⟩,⟨(R u82 (R u65 Z866 65) 82),Z2223,Z3854,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1215,Z2499,Z3981,Z1215⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z2907 u119 119) u128 128),Z4058,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z2020,Z3686,(R Z4154 u115 115)⟩,⟨Z937,(R u13 Z2285 13),(R Z3901 u91 91),Z937⟩,⟨Z1248,(R (R Z2620 u55 55) u59 59),(R Z4005 u115 115),Z1248⟩,⟨Z1763,(R u124 (R u123 Z3106 123) 124),Z4075,Z1763⟩⟩⟩,⟨⟨⟨Z88,Z1850,Z3323,(R Z4102 u62 62)⟩,⟨Z615,Z2067,Z3765,Z615⟩,⟨Z1064,Z2367,Z3928,Z1064⟩,⟨(R u124 Z1436 124),Z2756,Z4027,(R u124 Z1436 124)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1906 34),Z3500,(R Z4119 u107 107)⟩,⟨(R u80 Z816 80),(R u98 Z2160 98),Z3826,(R u80 Z816 80)⟩,⟨Z1158,Z2446,(R Z3946 u14 14),Z1158⟩,⟨(R u63 Z1562 63),Z2871,(R (R Z4044 u91 91) u115 115),(R u63 Z1562 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1983 u55 55),Z3619,Z4137⟩,⟨(R u82 Z903 82),Z2236,Z3875,(R u82 Z903 82)⟩,⟨Z1224,(R u34 (R u18 Z2557 18) 34),Z3985,Z1224⟩,⟨(R u98 Z1730 98),(R (R Z2933 u59 59) u61 61),(R Z4062 u121 121),(R u98 Z1730 98)⟩⟩,⟨⟨(R u65 Z446 65),Z2031,Z3721,(R Z4159 u121 121)⟩,⟨(R u82 Z997 82),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3906,(R u82 Z997 82)⟩,⟨(R (R Z1287 u91 91) u121 121),(R (R Z2673 u20 20) u60 60),Z4009,(R (R Z1287 u91 91) u121 121)⟩,⟨(R (R Z1796 u107 107) u115 115),Z3220,(R Z4081 u107 107),(R (R Z1796 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1866,Z3331,Z4106⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z2114 u107 107) u121 121),Z3797,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1071,Z2371,Z3932,Z1071⟩,⟨Z1447,Z2782,(R Z4031 u121 121),Z1447⟩⟩,⟨⟨Z310,(R u34 Z1917 34),Z3539,Z4124⟩,⟨(R u80 Z829 80),Z2181,Z3835,(R u80 Z829 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2458 u16 16),(R Z3951 u14 14),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1606,(R Z2881 u55 55),(R (R Z4049 u62 62) u91 91),Z1606⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z2005 u111 111) u119 119),Z3637,(R Z4142 u115 115)⟩,⟨(R u82 Z910 82),(R u124 Z2265 124),Z3883,(R u82 Z910 82)⟩,⟨Z1228,(R u98 (R u82 Z2583 82) 98),Z3990,Z1228⟩,⟨(R u98 Z1736 98),Z2965,Z4067,(R u98 Z1736 98)⟩⟩,⟨⟨Z512,Z2043,Z3735,(R (R Z4166 u62 62) u121 121)⟩,⟨(R u82 Z1008 82),Z2329,Z3913,(R u82 Z1008 82)⟩,⟨(R u82 Z1329 82),Z2700,(R Z4015 u62 62),(R u82 Z1329 82)⟩,⟨(R u34 Z1801 34),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4086,(R u34 Z1801 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
