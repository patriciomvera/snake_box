import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2456241 : Store4 := (node (node (node (node (node (lf 1138823) (lf 15906513101) (lf 123155772080156) (lf 1138823)) (node (lf 48932092846101) (lf 66526963769369) (lf 48932092846101) (lf 48932092846101)) (node (lf 102266125508746) (lf 16712016073) (lf 102266125508746) (lf 102266125508746)) (node (lf 846779546229620890) (lf 3359031) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 10403029131) (lf 15101206729) (lf 123157516910646) (lf 10403029131)) (node (lf 6936696433977169445004) (lf 9150593986187708924056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1089971177462849682) (lf 1900752) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 106115557138589) (lf 3359063) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1187983) (lf 118211795902611) (lf 133055269191766) (lf 1187983)) (node (lf 88521223381137) (lf 139103322218715) (lf 88521223381137) (lf 88521223381137)) (node (lf 101167352135846) (lf 1693419988130267192) (lf 101167352135846) (lf 101167352135846)) (node (lf 12953518240) (lf 3539315) (lf 12953518240) (lf 12953518240))) (node (node (lf 99516339626131) (lf 9003002018649834406036) (lf 99516339626131) (lf 99516339626131)) (node (lf 12081004712) (lf 123709823778976) (lf 12081004712) (lf 12081004712)) (node (lf 136902151184565) (lf 1711436585126035516) (lf 136902151184565) (lf 136902151184565)) (node (lf 14027399367) (lf 123154966773776) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 10134560903) (lf 15906480269) (lf 1523770) (lf 10134560903)) (node (lf 7969714099905612644488) (lf 123709622509769) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15906218155) (lf 7315480619) (lf 15906218155) (lf 15906218155)) (node (lf 68723839311931) (lf 3522871) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 11476787339) (lf 15101206673) (lf 117660227125306) (lf 11476787339)) (node (lf 8117414157133615890572) (lf 1558296054712582170) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 3825639445) (lf 1666395641519685682) (lf 3825639445) (lf 3825639445)) (node (lf 139100905906333) (lf 3391835) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 7674566190327676371080) (lf 981902380739747986) (lf 136354072559706) (lf 7674566190327676371080)) (node (lf 123708011454621) (lf 123709890863261) (lf 123708011454621) (lf 123708011454621)) (node (lf 35737953558569) (lf 136905574121688) (lf 35737953558569) (lf 35737953558569)) (node (lf 1745101) (lf 3449251) (lf 1745101) (lf 1745101))) (node (node (lf 117110136348821) (lf 1540279456911376406) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282290311) (lf 15637995687) (lf 12282290311) (lf 12282290311)) (node (lf 136902151184537) (lf 16980484285) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638077641) (lf 105563317338136) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 11208417415) (lf 114362766901390) (lf 1835104) (lf 11208417415)) (node (lf 50031738724379) (lf 119311441666201) (lf 50031738724379) (lf 50031738724379)) (node (lf 1392806) (lf 16980484301) (lf 1392806) (lf 1392806)) (node (lf 68723839311901) (lf 3522875) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 86321394720907) (lf 14027432081) (lf 136351925076026) (lf 86321394720907)) (node (lf 53328528777241) (lf 68725987057755) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685090997) (lf 68727597867123) (lf 12685090997) (lf 12685090997)) (node (lf 1441187618913452064) (lf 3490145) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 12013707411) (lf 14832804051) (lf 138553498501216) (lf 12013707411)) (node (lf 123708011454609) (lf 9298167940976811278492) (lf 123708011454609) (lf 123708011454609)) (node (lf 66524816023605) (lf 2072795) (lf 66524816023605) (lf 66524816023605)) (node (lf 1646791) (lf 3391869) (lf 1646791) (lf 1646791))) (node (node (lf 100615582834835) (lf 118761685926038) (lf 100615582834835) (lf 100615582834835)) (node (lf 7046832169) (lf 15168225446) (lf 7046832169) (lf 7046832169)) (node (lf 9150418326558640242840) (lf 3449251) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 13758980235) (lf 133051108442136) (lf 13758980235) (lf 13758980235)))) (node (node (node (lf 92919001391241) (lf 1712209) (lf 102266795671606) (lf 92919001391241)) (node (lf 120409073868947) (lf 136904298930377) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737416572945) (lf 15906709713) (lf 35737416572945) (lf 35737416572945)) (node (lf 139101174472891) (lf 3506497) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 918828891648401546) (lf 15101206673) (lf 136352327729216) (lf 918828891648401546)) (node (lf 35736342700049) (lf 68725987057741) (lf 35736342700049) (lf 35736342700049)) (node (lf 1499191) (lf 1135043461982863540) (lf 1499191) (lf 1499191)) (node (lf 106115490054304) (lf 3285391) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 14161240211) (lf 14564368533) (lf 14161240211) (lf 14161240211)) (node (lf 160532187676712) (lf 1585320401054597152) (lf 160532187676712) (lf 160532187676712)) (node (lf 106115288719529) (lf 1794235) (lf 106115288719529) (lf 106115288719529)) (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343))) (node (node (lf 118209782161559) (lf 66526963769431) (lf 118209782161559) (lf 118209782161559)) (node (lf 1400875) (lf 1908937) (lf 1400875) (lf 1400875)) (node (lf 12685107379) (lf 3522845) (lf 12685107379) (lf 12685107379)) (node (lf 14832738507) (lf 100066027552796) (lf 14832738507) (lf 14832738507))))) (node (node (node (node (lf 1204359) (lf 14027432077) (lf 136349911810076) (lf 1204359)) (node (lf 101715631349911) (lf 123709622509781) (lf 101715631349911) (lf 101715631349911)) (node (lf 3288702989) (lf 16712016041) (lf 3288702989) (lf 3288702989)) (node (lf 1548349) (lf 3408183) (lf 1548349) (lf 1548349))) (node (node (lf 11476770955) (lf 1712329) (lf 133053121708086) (lf 11476770955)) (node (lf 8117288054694580748428) (lf 1794139) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1089973376486105234) (lf 15839592656) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 139101174472885) (lf 3490135) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1171595) (lf 120410819158163) (lf 136353804124246) (lf 1171595)) (node (lf 106113677893785) (lf 139103322218709) (lf 106113677893785) (lf 106113677893785)) (node (lf 101167352037526) (lf 1693419988130136120) (lf 101167352037526) (lf 101167352037526)) (node (lf 178126521466952) (lf 3375481) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 99516339658901) (lf 1761367) (lf 99516339658901) (lf 99516339658901)) (node (lf 1368103) (lf 123709555343520) (lf 1368103) (lf 1368103)) (node (lf 136901614280857) (lf 16980549869) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564270279) (lf 1245208) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 10134610055) (lf 14027415751) (lf 1572928) (lf 10134610055)) (node (lf 7969822190145161576596) (lf 136904298930391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15906349229) (lf 811083) (lf 15906349229) (lf 15906349229)) (node (lf 68723570860061) (lf 3359035) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 13624270987) (lf 1712273) (lf 119859250413626) (lf 13624270987)) (node (lf 1318945) (lf 14698569931) (lf 1318945) (lf 1318945)) (node (lf 12416622771) (lf 1666395090623021106) (lf 12416622771) (lf 12416622771)) (node (lf 9298023808194401697964) (lf 3375457) (lf 9298023808194401697964) (lf 9298023808194401697964))) (node (node (lf 936836693155233932) (lf 1089990970819895442) (lf 138553095848026) (lf 936836693155233932)) (node (lf 106113677861009) (lf 139103053717661) (lf 106113677861009) (lf 106113677861009)) (node (lf 35737953558553) (lf 136905574121656) (lf 35737953558553) (lf 35737953558553)) (node (lf 14228750536) (lf 3506553) (lf 14228750536) (lf 14228750536))) (node (node (lf 954862087519248530) (lf 119311441748119) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499303) (lf 15571108038) (lf 1499303) (lf 1499303)) (node (lf 136901614182553) (lf 139104664527037) (lf 136901614182553) (lf 136901614182553)) (node (lf 14027399305) (lf 117657945423896) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 13355901063) (lf 13960298638) (lf 1982578) (lf 13355901063)) (node (lf 102814874558611) (lf 136904298930389) (lf 102814874558611) (lf 102814874558611)) (node (lf 1392782) (lf 16980484269) (lf 1392782) (lf 1392782)) (node (lf 106115557187765) (lf 3375425) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 95118293082253) (lf 15101206729) (lf 138550948364346) (lf 95118293082253)) (node (lf 35736342732817) (lf 53332555816989) (lf 35736342732817) (lf 35736342732817)) (node (lf 12416622741) (lf 136905641320661) (lf 12416622741) (lf 12416622741)) (node (lf 1441187618913386528) (lf 3514795) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 10403111059) (lf 16443416787) (lf 10403111059) (lf 10403111059)) (node (lf 1008894837687255184) (lf 1843297) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 66524816023577) (lf 2072763) (lf 66524816023577) (lf 66524816023577)) (node (lf 118210990497927) (lf 3416479) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 118207768879251) (lf 118761685827734) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416524455) (lf 1908841) (lf 12416524455) (lf 12416524455)) (node (lf 1414163272303001642) (lf 3514795) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 14698504331) (lf 136349643374616) (lf 14698504331) (lf 14698504331)))) (node (node (node (lf 110511187435657) (lf 15101206733) (lf 105565330604086) (lf 110511187435657)) (node (lf 85837127663781805736280084) (lf 123709622395033) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1466419) (lf 15839592656) (lf 1466419) (lf 1466419)) (node (lf 103916399665309) (lf 3522881) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 918828892453707914) (lf 63228026216531) (lf 138551351017536) (lf 918828892453707914)) (node (lf 53328528744465) (lf 68725987057693) (lf 53328528744465) (lf 53328528744465)) (node (lf 1396146674501828646) (lf 1117027414004367540) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 12953551032) (lf 3359091) (lf 12953551032) (lf 12953551032))) (node (node (lf 14161436819) (lf 16443482325) (lf 14161436819) (lf 14161436819)) (node (lf 1417385) (lf 123709890896033) (lf 1417385) (lf 1417385)) (node (lf 106115288719513) (lf 2072701) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430036103) (lf 85771570872336) (lf 14430036103) (lf 14430036103))) (node (node (lf 118209782145171) (lf 53332287348761) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550774955) (lf 1908905) (lf 12550774955) (lf 12550774955)) (node (lf 12685107371) (lf 3195173) (lf 12685107371) (lf 12685107371)) (node (lf 15906480331) (lf 102265050841116) (lf 15906480331) (lf 15906480331))))) (node (node (node (node (lf 1204363) (lf 15906611405) (lf 138548935098396) (lf 1204363)) (node (lf 101715631349897) (lf 136903762043093) (lf 101715631349897) (lf 101715631349897)) (node (lf 12684992683) (lf 893003) (lf 12684992683) (lf 12684992683)) (node (lf 35738222026797) (lf 3424567) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 13624254603) (lf 14027399313) (lf 136351656640566) (lf 13624254603)) (node (lf 8117414157133615939732) (lf 1558296054712647754) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1089973376620322962) (lf 1990771) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 106115557073053) (lf 3539287) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 1171591) (lf 120410953375891) (lf 138552827412566) (lf 1171591)) (node (lf 123705863938201) (lf 123709890928797) (lf 123705863938201) (lf 123705863938201)) (node (lf 100617260679318) (lf 1693419987324829752) (lf 100617260679318) (lf 100617260679318)) (node (lf 1679561) (lf 3408249) (lf 1679561) (lf 1679561))) (node (node (lf 117108525703317) (lf 1540279456911474758) (lf 117108525703317) (lf 117108525703317)) (node (lf 11342766215) (lf 1013430876934635680) (lf 11342766215) (lf 11342766215)) (node (lf 106115288604825) (lf 16980549853) (lf 106115288604825) (lf 106115288604825)) (node (lf 15638012103) (lf 100065759117336) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 11208351879) (lf 14027382927) (lf 1753174) (lf 11208351879)) (node (lf 7969822190145161576584) (lf 123709622509721) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1062952877763674252) (lf 811051) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 68723839311925) (lf 3391803) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 11476885643) (lf 15101206733) (lf 123157785346106) (lf 11476885643)) (node (lf 18143888220177) (lf 990912328639266970) (lf 18143888220177) (lf 18143888220177)) (node (lf 12685058227) (lf 16309313715) (lf 12685058227) (lf 12685058227)) (node (lf 9298010295745849426076) (lf 3408225) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 936836693155233928) (lf 5973385237) (lf 133055940280416) (lf 936836693155233928)) (node (lf 123705863905425) (lf 139103053652125) (lf 123705863905425) (lf 123705863905425)) (node (lf 66524816023607) (lf 136904768684216) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630279) (lf 3219847) (lf 1630279) (lf 1630279))) (node (node (lf 1237015) (lf 118211661586583) (lf 1237015) (lf 1237015)) (node (lf 1368199) (lf 15571108006) (lf 1368199) (lf 1368199)) (node (lf 7084382990303170461848) (lf 1139544861982818492) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15638143177) (lf 119856968712216) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 84122371432583) (lf 13960265870) (lf 2031736) (lf 84122371432583)) (node (lf 120407060603027) (lf 123709622493337) (lf 120407060603027) (lf 120407060603027)) (node (lf 1360014) (lf 15906480301) (lf 1360014) (lf 1360014)) (node (lf 106115557187757) (lf 3408193) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 112710479126669) (lf 123709085524113) (lf 119859653066816) (lf 112710479126669)) (node (lf 53328528777233) (lf 68725718605853) (lf 53328528777233) (lf 53328528777233)) (node (lf 16443187381) (lf 139104933028053) (lf 16443187381) (lf 16443187381)) (node (lf 1441187618644951072) (lf 3539297) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 12013723795) (lf 14832836821) (lf 12013723795) (lf 12013723795)) (node (lf 1008911880453062800) (lf 1585320401323098144) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115288719541) (lf 1990875) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761479) (lf 3441021) (lf 1761479) (lf 1761479))) (node (node (lf 100615582834823) (lf 118211594469526) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416524425) (lf 197919140020264) (lf 12416524425) (lf 12416524425)) (node (lf 1414163272303001626) (lf 3547567) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 119860459298954) (lf 138548666662936) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 900812294115631238) (lf 1712333) (lf 117659958689846) (lf 900812294115631238)) (node (lf 85837127663781805736280076) (lf 136903761928345) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 63225878470707) (lf 1933544) (lf 63225878470707) (lf 63225878470707)) (node (lf 103916399599773) (lf 3547567) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 9731956875) (lf 120410953392339) (lf 119861129461846) (lf 9731956875)) (node (lf 53330676293657) (lf 123709890978005) (lf 53330676293657) (lf 53330676293657)) (node (lf 1396146674501828630) (lf 1135041812513849524) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 106115490054304) (lf 3391859) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 10182981059645284720658) (lf 14832803989) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1482921) (lf 123709823844560) (lf 1482921) (lf 1482921)) (node (lf 136902151184567) (lf 1711436585663037532) (lf 136902151184567) (lf 136902151184567)) (node (lf 5436416071) (lf 1179664) (lf 5436416071) (lf 5436416071))) (node (node (lf 963870385950048390) (lf 66526426882073) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11611234443) (lf 16712016073) (lf 11611234443) (lf 11611234443)) (node (lf 12685107355) (lf 3260709) (lf 12685107355) (lf 12685107355)) (node (lf 13758980237) (lf 105563585773596) (lf 13758980237) (lf 13758980237))))) (node (node (node (node (lf 9799024774) (lf 14832738445) (lf 1490998) (lf 9799024774)) (node (lf 119309428072601) (lf 119311441764505) (lf 119309428072601) (lf 119309428072601)) (node (lf 11611234445) (lf 7315677259) (lf 11611234445) (lf 11611234445)) (node (lf 35738222026781) (lf 3506487) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10403045515) (lf 1843409) (lf 105565599039546) (lf 10403045515)) (node (lf 8117414155484147122316) (lf 1558296054712647706) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1482805) (lf 1666395641519816786) (lf 1482805) (lf 1482805)) (node (lf 139101174472877) (lf 3359067) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 720655664502898824) (lf 133605092909203) (lf 123159932829786) (lf 720655664502898824)) (node (lf 123705863938193) (lf 139103322218701) (lf 123705863938193) (lf 123705863938193)) (node (lf 1515577) (lf 136905641238745) (lf 1515577) (lf 1515577)) (node (lf 1745097) (lf 3424633) (lf 1745097) (lf 1745097))) (node (node (lf 117110136316053) (lf 1540279456911474710) (lf 117110136316053) (lf 117110136316053)) (node (lf 1384615) (lf 1982691) (lf 1384615) (lf 1384615)) (node (lf 136902151184553) (lf 16980484317) (lf 136902151184553) (lf 136902151184553)) (node (lf 14564335817) (lf 102264782405656) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 13355835527) (lf 13960298694) (lf 1785946) (lf 13355835527)) (node (lf 7969822190145161560200) (lf 136903762043081) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11476983951) (lf 1941613) (lf 11476983951) (lf 11476983951)) (node (lf 68723839311917) (lf 3440955) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 13624500363) (lf 123709085556881) (lf 133053390143546) (lf 13624500363)) (node (lf 35736342732825) (lf 1810525) (lf 35736342732825) (lf 35736342732825)) (node (lf 12148170901) (lf 2007157) (lf 12148170901) (lf 12148170901)) (node (lf 9298023808193998979228) (lf 3440993) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 5570207763) (lf 14564368595) (lf 136354475212896) (lf 5570207763)) (node (lf 123708011454617) (lf 9298167940976811344028) (lf 123708011454617) (lf 123708011454617)) (node (lf 66524279136281) (lf 2072819) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430052551) (lf 3375485) (lf 14430052551) (lf 14430052551))) (node (node (lf 47832447000599) (lf 118761685926086) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825606697) (lf 15570878630) (lf 3825606697) (lf 3825606697)) (node (lf 9150449853405433594024) (lf 3350935) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 8560262142083443769480) (lf 123155503644696) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 110511187370119) (lf 13557612686) (lf 2064508) (lf 110511187370119)) (node (lf 102814874558603) (lf 136903762026649) (lf 102814874558603) (lf 102814874558603)) (node (lf 11409866894) (lf 138554371571884) (lf 11409866894) (lf 11409866894)) (node (lf 106115557187741) (lf 3440961) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 918820095555379338) (lf 14027399313) (lf 123158187999296) (lf 918820095555379338)) (node (lf 53330676293661) (lf 68725987057749) (lf 53330676293661) (lf 53330676293661)) (node (lf 9002857885867424759956) (lf 139104933028021) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 106115557171361) (lf 3211625) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 14161207443) (lf 16443449557) (lf 14161207443) (lf 14161207443)) (node (lf 1008911880453030032) (lf 1585320401323032608) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 136901614297269) (lf 1990843) (lf 136901614297269) (lf 136901614297269)) (node (lf 14430036103) (lf 3539325) (lf 14430036103) (lf 14430036103))) (node (node (lf 118207768879239) (lf 1777753) (lf 118207768879239) (lf 118207768879239)) (node (lf 15637881001) (lf 2040041) (lf 15637881001) (lf 15637881001)) (node (lf 1414163272302936090) (lf 3277077) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14027432139) (lf 1277980) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 900812294652502150) (lf 14027432081) (lf 119858981978166) (lf 900812294652502150)) (node (lf 121506572181645) (lf 9150562459341049888920) (lf 121506572181645) (lf 121506572181645)) (node (lf 133602945163411) (lf 1933520) (lf 133602945163411) (lf 133602945163411)) (node (lf 139100906021021) (lf 3342661) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 9731956871) (lf 133605092925651) (lf 123159664394326) (lf 9731956871)) (node (lf 53330676293649) (lf 123709890977997) (lf 53330676293649) (lf 53330676293649)) (node (lf 1396146674501730326) (lf 1693419988130267224) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 12953551008) (lf 3506547) (lf 12953551008) (lf 12953551008))) (node (node (lf 86321931657363) (lf 16443416725) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482925) (lf 123709823844512) (lf 1482925) (lf 1482925)) (node (lf 106115288703129) (lf 1711436585662906428) (lf 106115288703129) (lf 106115288703129)) (node (lf 7047094345) (lf 105562780467216) (lf 7047094345) (lf 7047094345))) (node (node (lf 1253401) (lf 66526963769417) (lf 1253401) (lf 1253401)) (node (lf 12550758539) (lf 16712016041) (lf 12550758539) (lf 12550758539)) (node (lf 12550758555) (lf 3326245) (lf 12550758555) (lf 12550758555)) (node (lf 14832771277) (lf 119857237147676) (lf 14832771277) (lf 14832771277))))))
set_option maxRecDepth 65536 in
private def p2456241 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84a229c1e70395 0xe6a22ac21703c2 0xf241e3439b86ea 0x116614881ca88af) (w 0xf1e1e383c9075d 0xf0a1e4c34305b2 0xf641d5445b87b2 0xe2e1ec838a88bb)) (q (w 0x85222dc45b0701 0x8940e5445f8016 0x7c40e5421f843e 0x89603b827283e3) (w 0xc72230c14d0275 0xf4c1d6446385ee 0x89c171446587a2 0x11a61d983b088cf))) (q (q (w 0x8cc171446b8732 0xdc61b883848467 0xe161e883d30729 0xeac1d3c3d9074d) (w 0xe361e9838c88db 0x3641bb83b906f9 0x8840e5405d80ba 0xb8c1bbc2c70586)) (q (w 0x754107437d85be 0xb1c16181ca8773 0x116614384588587 0xe0210dc21b0395) (w 0xdcc1c3446f87b2 0xe861ec83a088e3 0x3f408944738786 0x11de0d381be88eb)))) (q (q (q (w 0xeaa23cc0eb0289 0xf4c1e8447b8742 0x10dc0a6844e87a3 0xec416b447d8842) (w 0xdbc1bf437386e6 0xe341c1436f81b2 0xea61e983a886ff 0xec6209823b081d)) (q (w 0xbba23fc0cf0381 0x3ac08b448181d6 0x6240c384048907 0xd641ab83b0890b) (w 0xc7c08481108763 0x3fc0894487844e 0x9c2245c0430913 0xc82120c2870482))) (q (q (w 0x111a0f6c1e703da 0x11462008451056a 0x123611182f903dd 0x123e06d80df02e1) (w 0x85410b81f703e9 0xeee1ec83ba8923 0xe161af83850361 0xf661de83d30705)) (q (w 0x6b20f7c0f703dd 0xf441e241ad8262 0x1052249c34106ba 0xf4c1de44958662) (w 0xf4e24a8416877b 0x125609f845b0689 0x52e0a5814d07e5 0xe4224bc2230395))))) (q (q (q (q (w 0xcc41af437586ea 0x12661e383448723 0x102a1bfc37f0275 0x95c19d449b829a) (w 0x1276082811284af 0x6ea24fc11d02e9 0x89c16e44a182b2 0x129617983448947)) (q (w 0x85a253c14f0871 0xafc0e544a983aa 0x12ae0c583fc857f 0x83a256c2550395) (w 0xa240e544af839e 0xa640e544b18506 0xd3409a833c8967 0xaf415f433d8692))) (q (q (w 0xafe13e8342857b 0x83a10dc2210435 0x4c40df44b5844e 0x94416f44b78382) (w 0x72416844b984e2 0x116411242cf859e 0x7a40f082ee844b 0x12ee0c881b085a3)) (q (w 0xc8225ec205062d 0x11ec16c44bf85ee 0xa540e544c184d2 0xbcc190429b8536) (w 0x12ca261c153068a 0x3f407044b38526 0x131607680e7000e 0x7b418e83150395)))) (q (q (q (w 0x9d60ea8274898f 0x11b6153846d05a9 0x4f4238c4710745 0x70e1cf81c28993) (w 0x13021c0c45d0701 0xe8a1cfc06f017a 0xe741c443a38766 0x84c007820e8713)) (q (w 0x117617b83488767 0x1306170825505c5 0xc6a265c1d504dd 0x1cc12044cd85ee) (w 0x12360e8848c8483 0x3621cfc27b073d 0xe741bc40d986f6 0x3661e680d886f3))) (q (q (w 0xc7a1bdc1870361 0x11cc133439d840a 0xac0fa43cd8686 0xdba239c215041e) (w 0xccc22e436f831e 0x13460d281be899f 0xb2411780c705c1 0x135614984ce89a7)) (q (w 0xd721e6c06f0799 0xf441528327060e 0xd760378266860f 0xf3226bc00d000d) (w 0xedc17a43cd829e 0x6540df40d981b2 0xede10c831a85eb 0x136617980e305d9)))))) (q (q (q (q (q (w 0xb3616582cd0395 0x9cc13780570495 0x136e17c82ea8497 0x7860f281e10635) (w 0x79618f81e90639 0x4820f4c1a101c1 0x86c17044dd825a 0x137c14182de89bf)) (q (w 0x51c197834a89c3 0xe6c1e881b106be 0x86416b83b5075a 0x72a1afc2f7097e) (w 0xa140e544e38602 0xbf41754285851e 0xa7414b81ca851f 0x117412d833c853b))) (q (q (w 0x7fc229425b85ee 0x6240d842fd84aa 0xcdc0ab834a867b 0x6260c4835e82af) (w 0xbaa229c1950375 0x117c13944e583aa 0x9ec1ae41d783ae 0x117e014821286bb)) (q (w 0xb5203dc07b04e9 0x7e425643c7878e 0xee40fd831a895b 0xc82273c21d05ee) (w 0x87424b44e98456 0x88e11184ae892f 0xbba257c315063d 0x15c26541d983b2)))) (q (q (q (w 0x9d2177c1d504e6 0xd32029c05900a6 0xa3a02cc2ff02d6 0x8040e5416b83a2) (w 0x99e11d8266851f 0x11ca132c23b04c9 0xc6a275c1c503c6 0xa6416144ed86ce)) (q (w 0xc6a14cc2e305c2 0x50218dc1cb040a 0x15c003417982f2 0x13c02e44ef8022) (w 0x40c040824d0252 0x27404d82a701de 0xde41d381b10366 0x61c1da83ab0736))) (q (q (w 0x1760a98424809f 0x2060a8818d0361 0x26e16482c50395 0x11b204ec1fb0421) (w 0xfc08a40ef8566 0x4a602182168207 0xbb20a8c1010221 0x5940e041b381ce)) (q (w 0x6840af81bc8423 0x6f604980a48343 0x7a2126c0410229 0x1840de41e9834a) (w 0xa9e0738110837b 0x9ca1bcc0b507ed 0x1252137c26f09de 0xbac17882f301c6))))) (q (q (q (q (w 0x13c602a8006884b 0x5d2279c0eb0285 0x754178417586fe 0x13d608e832886ff) (w 0xbc209dc11d0275 0xb0a006c00d001e 0x13241ae41d183a2 0x132615d82d486bb)) (q (w 0x44c088802709ad 0xc841008316804f 0x5ec0884201863a 0xd0e1e3834289af) (w 0x4421b9c3730795 0x5c04443c781e6 0xac41598404802f 0x10b415983fa880b))) (q (q (w 0xffc15d844a89ef 0x80c01d4405880a 0xe2225c047009a 0x10142284207840e) (w 0x340768114880b 0x384072810288a3 0x39607d80ff000e 0xfc27cc03d000d)) (q (w 0x72a072c0e50226 0x45227dc22f046a 0x13c4008c00b0022 0x454014810089fb) (w 0xf1e07980db078e 0xd3200dc01b0111 0x13fe1a98303078e 0x13fc070833708b9)))) (q (q (q (w 0x140417e84ec8a03 0xf1c1a544ed85ee 0xc7418881cb066a 0xd4c070832103ce) (w 0xd2a281c2f70a02 0x141619b836d0262 0x8ec037811d06b9 0x104c2078407028e)) (q (w 0xd3c1a881570696 0xf8c20883370812 0xa1414e84b3081a 0x13b428185050622) (w 0x55e1a9850105ee 0xf3217fc2ff05d9 0x104109435d84fa 0x6a41b643cd8452))) (q (q (w 0x9f41f744ed859a 0x9ec227450184f2 0xfaa1f9c50107e6 0xfcc221843f0502) (w 0xfce0d381ba87d7 0x48a221c0290221 0x1560a1814100aa 0x48e08280eb0221)) (q (w 0x8ca0a1c4430229 0x152119c1c50536 0xc0c100405582f2 0xf7405f841082f3) (w 0x96012803a8887 0xee17082830435 0x102a141c4b105c5 0x30c0d044438886))))))) (q (q (q (q (q (q (w 0x6f60cd81bc8343 0x5e20f3c1e709d5 0x244027417981b6 0x13ae24781ba809f) (w 0xbc280c1090201 0x4440a185008a07 0x141e1aa840e8a03 0x14260ac815501c1)) (q (w 0x1042285c20d05e1 0xcb4006450d85b2 0xcb62838412801b 0x141e0228043000d) (w 0x34a287c25304e1 0x382288c22b044e 0x1042289c1950326 0x11941c8451585ba))) (q (q (w 0x89c190446585aa 0x26604c80268a2f 0x53c13e806f0929 0x4f608e813c892b) (w 0x6ec0d181a701c1 0x6ec1b5831c8a33 0xc0c1a585190606 0xc4c07043038a32)) (q (w 0xc0e181816702c2 0x3821b5c2c305bd 0x4420b0c16702c2 0x118a0b3c0e301f2) (w 0x8401c43038606 0x1072010c0a9014a 0xbac27281cd04ca 0xed41c4813b083e)))) (q (q (q (w 0xe616c83ab0742 0x4fc03784e50851 0x106416c83b50712 0x2ac0a3803907ce) (w 0x1bc27284408073 0xe421183f1027e 0xb9c16c83b50712 0xfaa01cc0ab028e)) (q (w 0xb9c01c841d89ca 0x99421f403981c6 0x107417584e5039a 0x108409d83870746) (w 0xe4216844d088e 0x140407080e302be 0x51c1738509078e 0x107604883f68073))) (q (q (w 0x6fc10c82270071 0xc0c18e83130642 0xe61a7835106a6 0xe4211c3690639) (w 0xe421181ba8073 0x108e11d84f48073 0x70a1b7c18d06dd 0x1a0e1c2b9056e)) (q (w 0xf424442b78126 0xae60218112807b 0xd2a21fc0450229 0x39c17f434b85ee) (w 0x118c084820085ff 0x113611c83208883 0xb8a244c3890275 0xb1427d44f58452))))) (q (q (q (q (w 0x134c14d82e305be 0xd8418482a8858b 0x135626a821a8613 0x4b4095c12b0375) (w 0x137c14982de8a13 0xdce1b983408527 0xc7c0f682050395 0x3ac08a420584aa)) (q (w 0x5de18481768a33 0xc7c190831509c5 0xcc0254309843e 0x5040a184fc862b) (w 0x542271c0eb09e6 0x8dc19041518286 0x4c40a044fd85f2 0x8ec194412d825a))) (q (q (w 0x52408c81b48283 0x52608584628233 0x44a022c045022d 0x1741f2411781f6) (w 0x129c1f4405d8296 0x1bc1f1414b8296 0xf9617b834c8653 0x70a15bc097056d)) (q (w 0xbcc1db41c386de 0x2dc05f83da86df 0x1c60388006817f 0xede0a682790689) (w 0x6760ce819b01c1 0xcae08e823b0655 0xf6e18e810b0401 0xf72253c3110999)))) (q (q (q (w 0x2f41f1437986f2 0xf8c05883f6899b 0xf9c14084308163 0xfd413d84448a37) (w 0x1116288831e87eb 0x2ee1ee80bb07c5 0x92a0acc1590381 0x92e0ea84cb04a6)) (q (w 0x10aa288c1d504e5 0x143c19d44f789ee 0xbec100450f84ae 0x7ec239451d81b6) (w 0x7541dc851f863e 0x12c0f5801e8a43 0x304162401f808e 0x148e08480e0858b))) (q (q (w 0xc7a077c09101dd 0xef418345258626 0x130414f43078752 0xa5426f429f85c6) (w 0xb821dec2df052b 0x9e421644c18582 0x4b402a44298852 0x142c18f405581d6)) (q (w 0x454070810905ce 0x6ec07581550222 0x6dc02a412d8942 0xde42084055825a) (w 0x55625b80e0825b 0x48c0df415982b2 0xb5202ac05502b2 0x340a241238562)))))) (q (q (q (q (q (w 0x3607581150022 0x5161e584690a19 0xfac0a283450829 0x4140df80ab090e) (w 0x4041798219028e 0x50c18e831f09c6 0xd5c07585010222 0x56c271405580aa)) (q (w 0x12c425c405580aa 0xdfa0a2c22f09f6 0x91c03d415985ce 0x564006800700f7) (w 0x3602a80eb0286 0xf8c1fb80ad07b9 0x2b6214843080ab 0x7a0acc41d081d))) (q (q (w 0x102a00fc113020e 0x2f41f34107899a 0x2dc1fb40bd884e 0xbc22f40b78816) (w 0x6de0a982be82b7 0x82107c497041d 0x2d41ef424781ae 0x44a05ac0bf07fa)) (q (w 0x3a421f40bf8082 0xafe015821481d3 0x1a1bcc47501c1 0xca420643cb85de) (w 0x6fc24781ac87bf 0x52c20d41ad8382 0x1076280831e8297 0x2c139442986ae)))) (q (q (q (w 0x7fc1ce400f801e 0x2ee05d841083ff 0x892139c14f0849 0x2dc208422583a6) (w 0x17c0398088816f 0x109605581be873b 0xfda144c2890585 0x2be20583e3015e)) (q (w 0xbc2081c0ed0205 0x5c20edc1db01da 0x2cc1ee443f8186 0xf7c203445f87ee) (w 0x11d600783ca87bf 0x129a09ac13502d9 0x91413a422d845a 0x121e19a845c848b))) (q (q (w 0xb82250c2fd011d 0x2ac0e04205840a 0x12e60878490894f 0x992178c0eb05e1) (w 0x55c20a44df8746 0x7460e8847282af 0xfa61f4806f0835 0x5d202ec05d0295)) (q (w 0xcd4184414b823a 0x12fa0bac31309da 0x103a184c487092e 0x8ac18f441b8566) (w 0xfc00a804c890f 0x143605584b689f7 0xef6119809b0779 0xd32035c25d00d5))))) (q (q (q (q (w 0x11209ac349026a 0xbec0d9404581da 0x36607880d884bb 0xef2078c20d05d5) (w 0xc1415442fb818a 0x57c0dd42a986c2 0xc161e184c282bf 0x9ec16c847b04cd)) (q (w 0x8540f184ac8693 0x8a402084f50426 0x103a1a6c22905c2 0x534213436184ca) (w 0x6ec23e43bd8862 0x11c409e447d828e 0xd22256c06f04d2 0x10b41f3842f00de))) (q (q (w 0x30400d43498856 0x30604980a08037 0x92083c1070821 0xcc40a0402583fa) (w 0x7f626a84be8283 0x9a2068c0d10381 0x130e13d842f80de 0x7de10b81f70429)) (q (w 0x130417081e70585 0xb520f3c22706fa 0x117c20544c184f2 0x1c603a807089ab) (w 0xd3203ac1c50449 0x36c00f40cd819a 0x89617b8200803f 0x101a293c2790685)))) (q (q (q (w 0xa3c109449b8936 0x32416f428f88aa 0x127624e81be88ab 0x50620781410829) (w 0x138a112c1490449 0xfb2006c00d02ba 0xb5c13d83f50562 0x10b20aec26305b2)) (q (w 0x126409140bd817a 0xfd606184d084f7 0x106224cc49b0829 0x64421943bd877a) (w 0x56a20cc48507f6 0xbf418d4485844e 0x2cc1f0431b84aa 0x2ce05a8401086e))) (q (q (w 0x73c24b82bf0445 0x6640cf80ae816b 0x73e07b8200833f 0x88e020817b0225) (w 0x17c07984a10149 0x13407281150126 0x88c02080f38032 0x88e0558211016e)) (q (w 0x6406d80f30895 0x6602080e5000a 0x36c00c82c5035d 0xd4c05582230422) (w 0x134c0fa83cc8033 0x140df80af06b2 0x6fc08340f38156 0x41c0cb80b0835f)))))))) (q (q (q (q (q (q (q (w 0x73c07040b18822 0x3460c9819501a2 0x2bc26b80e70339 0x2c60cf80b101a2) (w 0xf400380f3035d 0x2c605880ab0206 0xc40c0812f0141 0x6fa018c09701fe)) (q (w 0x12a04bc2110a26 0xf340208117004a 0x2c404b80b70452 0x37400c40258156) (w 0x17c06040198162 0x67407080e50066 0x6f425e84868097 0xbf405240c181be))) (q (q (w 0x44089808902fe 0x1c01f801509f6 0x12c01880630182 0x940ce80ab0162) (w 0xa0a008c3530032 0x5da00cc4d30452 0x2bc25d40258316 0x96a018c40b07ee)) (q (w 0x7f4025c2f70636 0x54c01840638586 0x13ca018c40b07c6 0xc2c193407980f2) (w 0x296207823b054a 0x51c05280790819 0xe441e783bb074e 0x342058191082a)))) (q (q (q (w 0xbcc226845e80f3 0xc403c83410362 0xf5c1ea839b08ae 0x102c0c883d30722) (w 0x105420b83f7001a 0x3ac11384288063 0x26c03180310826 0xc615782bd0586)) (q (w 0x7fc20e82e908e5 0xaf41ab82270642 0xd04179851680c7 0xe441ea845707a6) (w 0x12c20a82af0826 0x1e6161841700c6 0x12640a7847f07c5 0x29620a8407028e))) (q (q (w 0xc7c179830f0925 0x8ec1ae40b18642 0x6fc16d80b08183 0x1e40c181910816) (w 0x12c20a83d3014a 0xabc01880630826 0x26c1fb82c3082e 0x23409980888063)) (q (w 0x11240db83ec80c7 0xf8a03cc43d086a 0xf2a052c41504fa 0x75c1dc82150056) (w 0x2ac0a282e28057 0x2dc057828d09aa 0x2dc06684d481a3 0x11ac19e40cd815e))))) (q (q (q (q (w 0x7540fb81ca81bb 0xd5c17380f081cb 0xc8410080fb0226 0x144c0af80e081e7) (w 0x3fa08bc51d01ff 0x3fe0bc816908a6 0xf4c20885270829 0x4be15184050826)) (q (w 0xec420983d3060d 0x10320a2c35706b6 0x21c2888357025e 0x2ac22981470106) (w 0xd6c07f80970186 0x9ea07fc35b022e 0x9dc17741178502 0xcc42938343081a))) (q (q (w 0x4be158811707e2 0x54e1bf81d50971 0x104420a811707c5 0x34c0cb81bb028e) (w 0x2ac07f80f305e6 0xd6c07982f706b6 0xbd407b80e081ff 0x1a07bc1c1096e)) (q (w 0xd5c2088415025e 0x2ac17981610206 0x51c07f80cb007a 0xf61ad80f301ee) (w 0x3401e82f7091d 0x3cc07b80ff0196 0x1474289403d86b6 0xf61ad803d0376)))) (q (q (q (w 0x132200cc0c70031 0x81423340c784f2 0x3ce0a7813e8197 0x4da07fc27d085d) (w 0xbc248410382c6 0xbdc220402f842e 0x4de0618210825f 0x8520b0c1df01b1)) (q (w 0x5de190811505d2 0x5e60dd83030449 0x3c625f82f701e1 0x102a0c9c2f70a2d) (w 0x5240d54195801a 0x67e1aa8412832f 0x8020d5c3570825 0x6be00683db09d6))) (q (q (w 0xaa05ac1c70169 0x71e11381b783aa 0xdd409d816702e5 0xfba0b3c11d0712) (w 0xb040e841cf899a 0xdf414484e083a3 0xdf4161829483af 0x89c06541df8466)) (q (w 0xfcc21f84768197 0xc0c00680df01b6 0x8161a7841283ef 0x3de0df80f707b5) (w 0x18405082070379 0x28606f80930336 0x28426a809700a9 0xb1c0e840978156)))))) (q (q (q (q (q (w 0xea41e882a88143 0x1bc0e783e88337 0x2a41018020837b 0xf8a010c1330262) (w 0xcea054c3dd0172 0xc9417340b9864a 0x48619281208267 0x4920e7c23f0825)) (q (w 0xc9419c4125864a 0x81e199841283a3 0x95a08fc11f0825 0x133c2094215864a) (w 0x896192850e8447 0x1372114c3250495 0xc941a4423f864a 0x7f60fe84128497))) (q (q (w 0x12a03dc07b0825 0xad4012404b864a 0x11bc09e40258122 0x18603080a684af) (w 0x1452034c069014d 0xeb419f80c704ee 0x103415a8145078a 0x6ac20b83d307ee)) (q (w 0x148c0308097081e 0x54c097851d082a 0x5ec100813305e6 0x1c0bf83590356) (w 0x84c1d981010082 0x8740fd820902b6 0x18608484bd062e 0xdc408184610891)))) (q (q (q (w 0x5cc1f6838f00ce 0x107c0c3811d073e 0x10ac1ff8447086a 0x3bc02782d680cf) (w 0x113c21c84030566 0x11ec132404f8862 0x25e15982790982 0x108404881870295)) (q (w 0x25c216847d086e 0x118423882648123 0x10041fe811d04f2 0x13c04883fb07f2) (w 0x1224125404f8476 0x51c1328407074a 0xc241a58277053a 0x1a40598067009e))) (q (q (w 0x3ac262840d024a 0xd4410280f90952 0xc441b1836706d2 0x1214011802d000a) (w 0x7341158219051e 0xe42818029042e 0x56c0a180e30632 0x42403083530202)) (q (w 0x8e1a98150800b 0x1152014c2fd06d9 0xa0a016c0c90076 0xb404d82c90442) (w 0x27418b402d8192 0x8ac274848705d2 0xc8a01dc041022a 0x121c00e404f846e))))) (q (q (q (q (w 0x5bc045808f0012 0x2606d813901be 0xe8c1e1826700f1 0x6f409e838708de) (w 0x2ac00480bd07d6 0x792004c139081a 0xc4c00480618626 0x2ac1be847706a2)) (q (w 0x2cc118831e8013 0x37c05c81cb09da 0x19e05584770626 0x97c034c4ed016d) (w 0xc4c004806100ce 0x26055837d08ee 0xdf423b831300d1 0x184004832f0156))) (q (q (w 0xc4c0f684ec8013 0x2da030c0df042a 0x149411380ab08ee 0x261a9800900c2) (w 0x812034c1a9016d 0x69c03440098012 0x75a034c0ab03ae 0x8a203cc0090156)) (q (w 0x24606f836d042a 0x19c04882cb016d 0x11dc189820503ca 0xd44004806900f2) (w 0x2ac23b84990156 0xddc14c40098272 0x2da033c0ab0526 0x13a034c0090606)))) (q (q (q (w 0x110c18981750602 0x19c004830300d2 0xd1c26340098012 0xc24189836d066a) (w 0xd9422e404f8352 0xbf425f4067809e 0x184027c04f00ce 0xb340f084da80c3)) (q (w 0xf22033c3130266 0xbec10c842d015a 0x1a61de83e7063e 0x9e416c836f067d) (w 0xeec1e183bf08d2 0x1e4251841080f3 0x4e406080690846 0x1840fb83530012))) (q (q (w 0x19c1b6804f065e 0x1a613183130352 0x128c22382790791 0x10d40a6831f0432) (w 0x7dc1a8800900d2 0x19c1b6832f00c2 0x1032034c3130352 0x94c03080690996)) (q (w 0xdb402780df0172 0x105418981a900ce 0xdb2027c205009e 0x37c05c81cb03fe) (w 0x11b2030c31303ca 0x104413c840f0476 0x106c1fb406782b2 0x105420480670822))))))) (q (q (q (q (q (q (w 0x9440304067881a 0x19c112827106da 0x5c406780870106 0x11dc1a9820507e6) (w 0x37c09c8303034e 0x241a8831301b6 0x121c06a4061809e 0x1a6030804f0626)) (q (w 0x1a6034828d038d 0x19a03cc13b0811 0xd44189831f044e 0x8141a9804f0012) (w 0xc4c222406980d2 0x127a034c069009e 0x61c1fb408382b2 0x8141a8804f0106))) (q (q (w 0xe4c1bd83f68107 0x4e402e80830716 0x102c004804f00c2 0x115c252408380c2) (w 0x146c16a83af063a 0x10c40f384f7085a 0xc4c09c805d0106 0x184027800906a2)) (q (w 0xdb202ec06906a6 0xcbc120808f00d6 0xd040c1840d04ee 0x740d883b7068a) (w 0xebc228839b08ae 0x125c17982d7076a 0xc7c18e84870432 0x4cc004831303ca)))) (q (q (q (w 0x36c06f816f040a 0x1841de84270862 0xd4402784f70272 0x1a402e81df085a) (w 0x54c033405d86a6 0xde0998037021a 0x4ea033c0fd0571 0xe3c07183710932)) (q (w 0x60c082849f0222 0x8740ac8067006e 0x17418f8487044e 0x241a883130272) (w 0x8141a98061009e 0xc241a380288013 0xc7418f80090292 0xf6419540098626))) (q (q (w 0x13fc09a40298276 0x13e0a681b0806f 0x17619882f30681 0x18620c84ab0875) (w 0x1a602b85070a31 0x20e05a81f1041d 0x1462047c2e3020d 0xaac10b40918086)) (q (w 0x15c03e800b0026 0x1064213409780d2 0x7d410b406180c2 0x1f400580130002) (w 0x25c12481c900d2 0x8f4107400180ae 0x2e155800104da 0x13bc23a82d101c9))))) (q (q (q (q (w 0x4e136826b0056 0x9bc021802f0571 0x2c000826b04da 0x2e099800106fe) (w 0x9b400581cf0105 0x2c0e780130002 0xfd407040018002 0x4e03780f28017)) (q (w 0xae089849d0201 0x15e0df819901ed 0xee418f81fb08b1 0x42884069836e) (w 0x139c14280018996 0x20e05082dc80fb 0x25e00082fd0771 0x119204ec0a90815))) (q (q (w 0x22a050c2bb0316 0xa34062839d01ea 0x7ac141408b80be 0xe74045801d038a) (w 0xa0c16382e0803b 0x29e0d281b88117 0x2a010c0df0041 0x340d640ad826e)) (q (w 0x50c17482008167 0x19c0f983510252 0x39c00f815480cf 0x934020807f01da) (w 0xb4c05581070176 0x844070401f80fe 0x2ec05584d10342 0x13641a2407f85a6)))) (q (q (q (w 0xe841c483c30026 0x9cc0e68269074a 0x4e0a7806f0266 0x4c20681d504e5) (w 0x91400340b58266 0x76c05a806d00ce 0x4e009840d0266 0x2d603b801500c5)) (q (w 0x13d200fc01f07c5 0x4400c80b30516 0x12c41b540118156 0x44045822f046a) (w 0xb402a40118156 0x4600f84110022 0xa3416f82330061 0x4200fc0ab0022))) (q (q (w 0x121a016c0ab0422 0x440b280e10216 0x15628684a7084a 0x15409681a10021) (w 0x1dc00b408b803e 0x29c07040178522 0x154096808b0156 0x2a016c02d003e)) (q (w 0x4b4008802d02ca 0x2e00f80550116 0x460268203008d 0x7e01a803f0091) (w 0x72c07081d303dd 0x122016c0350066 0xce0558015001e 0x2ac01982e30885)))))) (q (q (q (q (q (w 0x2c055808f0016 0x2c055808e8067 0x26c04f8016807f 0x194016401785ca) (w 0x5405a808d0112 0xfc03b80170886 0x5e00580ab0066 0x2ac00b82e3016d)) (q (w 0x5400f40178016 0xa3422c80b70886 0x5e00b800b0156 0x7e05780190139) (w 0x2c00b802d820e 0xa3404d82de802f 0x2ac04e844309aa 0xce00b81eb0016))) (q (q (w 0x540838019015d 0x7a00ac00b0066 0x19410d40198016 0xa3403b8089002e) (w 0x7e00a80ab0032 0x22400f806b05bd 0x6403b828d00c6 0xe00a80030156)) (q (w 0x3c03a80110395 0x5403b808900ca 0x2c22180b7020e 0x87a007c0030156) (w 0x41c221800f050e 0xe00580170006 0x3e04e82fb09a9 0x9040e581f9012d)))) (q (q (q (w 0x56148801a8023 0x4401a80530145 0x1cc05580150396 0x72008c05f0482) (w 0x2ac0088443051a 0x34403980030016 0xc27c800b00e6 0x2c000828d0886)) (q (w 0x4143829101ca 0x44a001c00b005a 0x67a005c12f01e2 0x37409140118026) (w 0xd1422d813a8027 0xbc241401585e6 0x1ec07480070086 0x147c25a401783aa))) (q (q (w 0x38c00a4019844e 0x41bf84e504ee 0x10418a803a802b 0x4206401b8456) (w 0xdca00ec27704f2 0x9fc0c681c301b2 0x53400a401f8792 0x1040bb402d880e)) (q (w 0xd61c0813e8067 0xa8201dc3ad05ad 0x9d4127849700d2 0x57a000c00103da) (w 0x4cc005403f8346 0xca021c3030017 0x10401540338456 0xf1c09883788057))))) (q (q (q (q (w 0x704020802b037e 0x10341da80c68057 0x105400a816707ee 0x10c0a3818303d2) (w 0x67c0e081bf0266 0x105c20884090a3a 0x86401d404186a2 0xacc20b831f0336)) (q (w 0x5641fb80090216 0xf1c0c181e901c2 0x10240e084b7037e 0x101c020840f0822) (w 0xbcc01c403b801a 0x4cc00a840d092a 0x53c0a8820501c6 0x102401d80c307c6))) (q (q (w 0x34a00ac00902ae 0xcc07380e1007e 0x2401d801502a2 0xf44012840e802b) (w 0xeb40cf8375074e 0x132405083b50756 0x103a01cc41507ee 0x53c17981170022)) (q (w 0xe406183e3035e 0x105c01d8415003a 0xd2008c409002a 0x1404194815d01c6) (w 0x103410c814702d2 0x12fc0bc8463033e 0x54008804300fa 0x1fc09640118822)))) (q (q (q (w 0x4420880ab0056 0x1032008c00d080e 0x128c24a81fb0962 0xba401883e3096a) (w 0xbcc17c80cf01c6 0xc7c19080cb083a 0x5620a8011044e 0x4400a804303f9)) (q (w 0x110a006c00d080e 0xbec1f140118066 0x8e427e829e802b 0xe00180ab0152) (w 0x622015c471027d 0x58c07040318562 0xd614e83e500b2 0x36201cc00d0815))) (q (q (w 0x6d41a281dd030a 0xf0c1b082d902e6 0xe8c234838d0726 0xe1c1c1846f061a) (w 0x38403c8029024e 0x24011825d01c6 0x103400e8499023a 0x105401c8133005a)) (q (w 0xd4420781390812 0x10440198443001a 0x95c1824023801a 0xc4414d83e307be) (w 0xb40418277063e 0x10240998039044e 0x105409c84990046 0xd2a011c205001a))))))))) (q (q (q (q (q (q (w 0x38c19b813b028e 0x4cc17f82ed01c2 0x130a014c2f70012 0x10b41f3806f0056) (w 0xe1c26f83ec8057 0x10340158029095a 0xc6c2828311050a 0x78c0a3816306a2)) (q (w 0xcdc22e834b04ee 0x6cc07181cd01c2 0x2409982ed05d6 0xa6102802305ee) (w 0x8b42598035006d 0x4e4006802905ee 0xbb2004c0230012 0x4ec071841500ba))) (q (q (w 0xe4c1cb846f08ae 0x4e424c8133067a 0xe40048417001a 0x6c05b40238812) (w 0x8c00dc0ab0886 0x105a014c00d0012 0x4c196402b8012 0x126420a8411003a)) (q (w 0xac014800d0272 0x2400d80390812 0x3fc00a4013801a 0x754012840d07ee) (w 0xe841d383d1039a 0xe5420780190716 0x105c19e819f0726 0x4e424c84150816)))) (q (q (q (w 0x8c009800d0012 0xbec06640158812 0x4c006840b0006 0x82c1564003802a) (w 0x5607681d88027 0x25424b82430025 0xc42078067000e 0x542048411082e)) (q (w 0x12c17b82eb0072 0xc09984bf02d6 0xaec1af40138012 0xc219842d07f6) (w 0x56006800900c2 0x10441fb82bb0311 0x240098015082e 0x88a009c0390006))) (q (q (w 0x86424b815d052e 0x5b406d8246802b 0x2409c8021032e 0x6e00680d70006) (w 0x11a40cf80150821 0x6c03081b10732 0xa5c12c834b028e 0x125c111820704aa)) (q (w 0xe400984bf043a 0x3403e8033081a 0x42004c0030012 0x64c004800d801a) (w 0x1072001c4070006 0xc178820d01d6 0xc0758133022a 0x10440e680188013))))) (q (q (q (q (w 0x1c4052812304d2 0x1c08f847900da 0x2441028417081e 0xe4c1cc83a108d2) (w 0x6542048417067a 0x103407484e3028e 0x24102819f002e 0x83425f40078006)) (q (w 0x1c17b8481022a 0x32001c00301d6 0xe00180ab0196 0xd64001400786a6) (w 0x360be80028013 0xa009c17f0005 0x60400140158126 0x660d58002802f))) (q (q (w 0xa00dc0fb0005 0x144c001401d8916 0x8e04c80028043 0xa012c2b70005) (w 0xf40014029833a 0xe02b80028057 0xb611f812b0241 0x3e055834d001d)) (q (w 0xbe08a82e9005d 0xc7c017810f0a15 0x24002801b0402 0x42002c133000e) (w 0x460558003001e 0xf4c1fb82b50709 0x102c24c840f082e 0x60c01080290037)))) (q (q (q (w 0xa9c00380170012 0x12bc0e54017800a 0xb3c130848d092e 0x21406780ad010e) (w 0x14407081d102e2 0x14240dd800900b6 0x1c001802d0042 0x2010c005054e)) (q (w 0x148400e822709e2 0x5c004813303b6 0x63c0b0801e8003 0x6d408c83410822) (w 0xf0c17d8081009e 0xf041dd83e30736 0xf4c1ee81410182 0x102c24c840f082e))) (q (q (w 0x1054206811b080e 0x64400d401d817e 0x6e205841707ee 0x840048001003a) (w 0x440028007002e 0x2600980018032 0xac15a82270161 0x103c20b83d307ee)) (q (w 0x3400d81bb028e 0x1c0118045004a 0x360008009082a 0x3c05b8015004d) (w 0x400680ab0006 0x442000c0190012 0x6400080eb000a 0x1c00580188003)))))) (w 0x2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2456241 : (runProg 5 (evenMask 217) (s2456241,get4 s2456241 0) p2456241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h15 h23 h55 h59 h61 h79 h88 h95 h97 h117 h119 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u56 := (R u63 (R u55 (R u53 Z2808 53) 55) 63)
  have u51 := (R u63 (R u55 (R u53 Z2817 53) 55) 63)
  have u39 := (R u63 (R u55 (R u53 Z2820 53) 55) 63)
  have u103 := (R (R (R Z3969 u15 15) u39 39) u79 79)
  have u115 := (R (R (R Z3975 u15 15) u51 51) u79 79)
  have u120 := (R (R (R Z3977 u15 15) u56 56) u79 79)
  have good : Claims4 f s2456241 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1943 98),Z3952,(R u65 Z24 65)⟩,⟨Z581,Z2242,Z581,Z581⟩,⟨(R (R Z1074 u81 81) u117 117),(R u120 Z2690 120),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨(R Z1494 u95 95),Z3572,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z225 65),(R u103 Z2042 103),Z4041,(R u65 Z225 65)⟩,⟨Z718,Z2275,Z718,Z718⟩,⟨(R Z1285 u81 81),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1538,Z3716,Z1538,Z1538⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z2094,Z4121,(R u103 (R u87 Z336 87) 103)⟩,⟨Z814,Z2358,Z814,Z814⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3093 u59 59) u64 64),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R (R Z1657 u88 88) u95 95) u128 128),Z3841,(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R (R Z1657 u88 88) u95 95) u128 128)⟩⟩,⟨⟨Z491,Z2166,Z491,Z491⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2485 u111 111) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1433,(R (R Z3201 u61 61) u64 64),Z1433,Z1433⟩,⟨(R u98 Z1826 98),Z3909,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z1950 98),(R (R Z3965 u15 15) u79 79),(R u65 Z116 65)⟩,⟨Z613,Z2254,Z613,Z613⟩,⟨(R u82 Z1109 82),(R u53 Z2710 53),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1504,Z3579,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z232 65),(R u103 Z2046 103),Z4054,(R u65 Z232 65)⟩,⟨Z723,(R (R Z2300 u47 47) u61 61),Z723,Z723⟩,⟨(R u18 Z1302 18),(R (R Z2935 u59 59) u61 61),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z1546,Z3735,Z1546,Z1546⟩⟩,⟨⟨Z401,(R Z2112 u97 97),Z4131,Z401⟩,⟨Z819,Z2370,Z819,Z819⟩,⟨Z1399,(R (R Z3118 u123 123) u128 128),Z1399,Z1399⟩,⟨(R u98 Z1739 98),Z3861,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z504,(R (R Z2195 u47 47) u59 59),Z504,Z504⟩,⟨(R u87 Z960 87),(R u115 Z2630 115),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1439,(R u125 Z3212 125),Z1439,Z1439⟩,⟨(R u98 Z1837 98),Z3925,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u103 Z2007 103) u119 119),(R (R Z3972 u15 15) u79 79),(R u65 Z128 65)⟩,⟨Z628,Z2258,Z628,Z628⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R u120 Z2793 120),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩,⟨Z1516,Z3596,Z1516,Z1516⟩⟩,⟨⟨Z275,(R u120 Z2053 120),Z4063,Z275⟩,⟨Z790,Z2332,Z790,Z790⟩,⟨(R u82 Z1325 82),Z2966,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R Z1629 u31 31) u64 64),Z3762,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2148 98),Z4140,(R u65 Z440 65)⟩,⟨Z823,Z2379,Z823,Z823⟩,⟨Z1407,(R u127 (R u125 Z3153 125) 127),Z1407,Z1407⟩,⟨(R u115 (R u103 Z1778 103) 115),Z3874,(R u115 (R u103 Z1778 103) 115),(R u115 (R u103 Z1778 103) 115)⟩⟩,⟨⟨Z541,(R (R Z2219 u111 111) u123 123),Z541,Z541⟩,⟨(R u18 Z983 18),(R (R (R u115 Z2646 115) u119 119) u123 123),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1444,Z3333,Z1444,Z1444⟩,⟨(R u103 Z1882 103),Z3937,(R u103 Z1882 103),(R u103 Z1882 103)⟩⟩⟩,⟨⟨⟨Z184,Z2011,Z4034,Z184⟩,⟨Z663,Z2266,Z663,Z663⟩,⟨Z1199,(R u120 Z2897 120),Z1199,Z1199⟩,⟨Z1530,Z3618,Z1530,Z1530⟩⟩,⟨⟨(R Z296 u66 66),(R u120 Z2057 120),Z4077,(R Z296 u66 66)⟩,⟨Z794,Z2343,Z794,Z794⟩,⟨Z1341,(R Z3013 u114 114),Z1341,Z1341⟩,⟨(R (R Z1653 u88 88) u95 95),Z3823,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2158 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2460 u47 47) u64 64),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1425,(R u127 (R u125 Z3166 125) 127),Z1425,Z1425⟩,⟨(R u115 (R u103 Z1791 103) 115),Z3881,(R u115 (R u103 Z1791 103) 115),(R u115 (R u103 Z1791 103) 115)⟩⟩,⟨⟨Z548,Z2229,Z548,Z548⟩,⟨Z1023,(R u120 (R u115 Z2679 115) 120),Z1023,Z1023⟩,⟨(R u125 Z1480 125),Z3458,(R u125 Z1480 125),(R u125 Z1480 125)⟩,⟨(R u98 Z1936 98),Z3944,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1944 98),Z3959,(R u65 Z25 65)⟩,⟨Z597,Z2250,Z597,Z597⟩,⟨(R u18 Z1088 18),(R u120 Z2691 120),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z1500,Z3574,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z226 65),(R u120 (R u103 Z2043 103) 120),Z4047,(R u65 Z226 65)⟩,⟨Z719,Z2276,Z719,Z719⟩,⟨(R Z1286 u81 81),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z1539,Z3722,Z1539,Z1539⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z2097,Z4122,(R u103 (R u87 Z342 87) 103)⟩,⟨Z815,Z2367,Z815,Z815⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3094 u59 59) u64 64),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3858,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z497,Z2170,Z497,Z497⟩,⟨Z917,(R (R Z2486 u111 111) u128 128),Z917,Z917⟩,⟨Z1436,(R u125 Z3208 125),Z1436,Z1436⟩,⟨(R u98 Z1827 98),(R (R Z3919 u15 15) u79 79),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u103 Z1985 103),(R (R Z3966 u15 15) u79 79),(R u65 Z125 65)⟩,⟨Z614,Z2255,Z614,Z614⟩,⟨(R u82 Z1120 82),(R u55 (R u53 Z2712 53) 55),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1510,Z3589,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z233 65),(R u120 (R u103 Z2047 103) 120),Z4055,(R u65 Z233 65)⟩,⟨Z777,(R u125 Z2319 125),Z777,Z777⟩,⟨(R u82 Z1316 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1548,Z3758,Z1548,Z1548⟩⟩,⟨⟨(R Z403 u88 88),(R Z2115 u97 97),Z4132,(R Z403 u88 88)⟩,⟨Z820,Z2374,Z820,Z820⟩,⟨Z1400,(R (R Z3119 u123 123) u128 128),Z1400,Z1400⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3863,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R Z510 u66 66),Z2200,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u115 (R u87 Z961 87) 115),(R (R (R u115 Z2641 115) u119 119) u123 123),(R u115 (R u87 Z961 87) 115),(R u115 (R u87 Z961 87) 115)⟩,⟨Z1440,Z3221,Z1440,Z1440⟩,⟨(R u98 Z1838 98),Z3929,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R u103 Z2008 103) u111 111) u119 119),(R (R Z3978 u15 15) u79 79),(R u65 Z129 65)⟩,⟨Z650,Z2261,Z650,Z650⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R u120 Z2794 120),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩,⟨Z1527,Z3614,Z1527,Z1527⟩⟩,⟨⟨Z287,(R u120 Z2054 120),Z4064,Z287⟩,⟨Z791,Z2333,Z791,Z791⟩,⟨(R u82 Z1328 82),Z2994,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R Z1630 u31 31) u64 64),Z3763,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2151 98),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z825 u79 79),Z2435,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1413,(R u127 (R u125 Z3154 125) 127),Z1413,Z1413⟩,⟨Z1781,Z3875,Z1781,Z1781⟩⟩,⟨⟨Z542,(R (R Z2221 u111 111) u123 123),Z542,Z542⟩,⟨(R u82 Z998 82),Z2647,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3337,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u103 Z1893 103),Z3938,(R u103 Z1893 103),(R u103 Z1893 103)⟩⟩⟩,⟨⟨⟨Z185,(R u103 Z2039 103),Z4035,Z185⟩,⟨Z694,Z2267,Z694,Z694⟩,⟨Z1235,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z1235,Z1235⟩,⟨Z1532,Z3619,Z1532,Z1532⟩⟩,⟨⟨(R Z298 u66 66),Z2076,Z4078,(R Z298 u66 66)⟩,⟨Z795,Z2345,Z795,Z795⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z3015 u114 114),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R (R Z1654 u88 88) u95 95) u128 128),Z3833,(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z1654 u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2160 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z906 82),Z2476,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1426,Z3177,Z1426,Z1426⟩,⟨(R u115 Z1792 115),Z3896,(R u115 Z1792 115),(R u115 Z1792 115)⟩⟩,⟨⟨Z554,Z2230,Z554,Z554⟩,⟨(R u87 Z1051 87),(R u120 (R u115 Z2680 115) 120),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u125 Z1482 125),Z3489,(R u125 Z1482 125),(R u125 Z1482 125)⟩,⟨(R u98 Z1937 98),Z3945,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1948 98),Z3960,(R u65 Z28 65)⟩,⟨Z608,Z2252,Z608,Z608⟩,⟨(R u82 Z1107 82),(R u55 (R u53 Z2703 53) 55),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1502,Z3575,Z1502,Z1502⟩⟩,⟨⟨(R u65 Z227 65),(R u103 Z2044 103),Z4048,(R u65 Z227 65)⟩,⟨Z720,(R (R Z2297 u47 47) u61 61),Z720,Z720⟩,⟨(R Z1287 u81 81),Z2912,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z1540,Z3724,Z1540,Z1540⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z2103,Z4123,(R u103 (R u87 Z345 87) 103)⟩,⟨Z816,Z2368,Z816,Z816⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3096 u59 59) u64 64),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1735 98),Z3859,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z498,(R (R Z2191 u47 47) u59 59),Z498,Z498⟩,⟨(R u87 Z949 87),(R Z2487 u128 128),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1437,(R u125 Z3209 125),Z1437,Z1437⟩,⟨(R u98 Z1828 98),Z3923,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u103 Z1991 103),(R (R Z3970 u15 15) u79 79),(R u65 Z126 65)⟩,⟨Z616,Z2256,Z616,Z616⟩,⟨(R Z1126 u88 88),(R u55 (R u53 Z2713 53) 55),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1513,Z3591,Z1513,Z1513⟩⟩,⟨⟨(R u65 Z237 65),(R u120 Z2051 120),Z4056,(R u65 Z237 65)⟩,⟨Z788,(R Z2324 u111 111),Z788,Z788⟩,⟨(R u82 Z1319 82),(R u125 Z2956 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1551,Z3759,Z1551,Z1551⟩⟩,⟨⟨(R Z404 u88 88),(R u34 Z2132 34),Z4138,(R Z404 u88 88)⟩,⟨Z821,Z2375,Z821,Z821⟩,⟨Z1401,(R (R Z3122 u123 123) u128 128),Z1401,Z1401⟩,⟨Z1746,Z3868,Z1746,Z1746⟩⟩,⟨⟨Z512,Z2211,Z512,Z512⟩,⟨(R u115 (R u87 Z962 87) 115),(R (R (R u115 Z2642 115) u119 119) u123 123),(R u115 (R u87 Z962 87) 115),(R u115 (R u87 Z962 87) 115)⟩,⟨Z1441,(R Z3229 u128 128),Z1441,Z1441⟩,⟨(R u98 Z1839 98),Z3930,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨Z172,(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R Z3979 u15 15) u79 79),Z172⟩,⟨Z651,Z2262,Z651,Z651⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R u120 Z2795 120),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩,⟨Z1528,Z3615,Z1528,Z1528⟩⟩,⟨⟨Z288,Z2055,Z4069,Z288⟩,⟨Z792,Z2339,Z792,Z792⟩,⟨(R u82 Z1329 82),Z3003,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z1631 u31 31) u64 64),Z3764,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2154 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z827 u79 79),(R (R Z2458 u47 47) u64 64),(R Z827 u79 79),(R Z827 u79 79)⟩,⟨Z1421,(R u127 (R u125 Z3162 125) 127),Z1421,Z1421⟩,⟨(R u115 (R u103 Z1789 103) 115),Z3876,(R u115 (R u103 Z1789 103) 115),(R u115 (R u103 Z1789 103) 115)⟩⟩,⟨⟨Z546,(R (R Z2222 u111 111) u123 123),Z546,Z546⟩,⟨(R u82 Z1010 82),(R (R (R Z2670 u50 50) u51 51) u56 56),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3339,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R Z1903 u97 97) u117 117),Z3939,(R (R Z1903 u97 97) u117 117),(R (R Z1903 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R u120 (R u103 Z2040 103) 120),Z4039,(R Z190 u66 66)⟩,⟨Z695,Z2269,Z695,Z695⟩,⟨Z1248,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z1248,Z1248⟩,⟨Z1534,Z3620,Z1534,Z1534⟩⟩,⟨⟨(R u87 Z329 87),Z2091,Z4114,(R u87 Z329 87)⟩,⟨Z796,Z2356,Z796,Z796⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z3016 u114 114),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3835,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R Z483 u2 2),(R u98 Z2161 98),(R Z483 u2 2),(R Z483 u2 2)⟩,⟨(R u82 Z907 82),(R (R Z2482 u111 111) u128 128),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1427,(R (R Z3198 u61 61) u64 64),Z1427,Z1427⟩,⟨(R u34 Z1800 34),(R (R Z3897 u15 15) u79 79),(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨(R Z564 u79 79),Z2233,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u87 Z1052 87),(R u115 Z2681 115),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u125 Z1483 125),Z3493,(R u125 Z1483 125),(R u125 Z1483 125)⟩,⟨(R u98 Z1938 98),Z3946,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1949 98),(R (R Z3964 u15 15) u79 79),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z610,Z2253,Z610,Z610⟩,⟨(R u82 Z1108 82),(R u53 Z2706 53),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1503,Z3578,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z231 65),(R u120 (R u103 Z2045 103) 120),Z4050,(R u65 Z231 65)⟩,⟨Z722,(R (R Z2299 u47 47) u61 61),Z722,Z722⟩,⟨Z1288,(R (R Z2933 u59 59) u61 61),Z1288,Z1288⟩,⟨Z1541,Z3733,Z1541,Z1541⟩⟩,⟨⟨(R Z400 u88 88),Z2106,Z4124,(R Z400 u88 88)⟩,⟨Z818,Z2369,Z818,Z818⟩,⟨Z1394,Z3111,Z1394,Z1394⟩,⟨(R u98 Z1736 98),Z3860,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z501,(R (R Z2193 u47 47) u59 59),Z501,Z501⟩,⟨(R u115 (R u87 Z950 87) 115),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R u115 (R u87 Z950 87) 115),(R u115 (R u87 Z950 87) 115)⟩,⟨Z1438,(R u125 Z3211 125),Z1438,Z1438⟩,⟨(R u98 Z1836 98),Z3924,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z3971 u15 15) u79 79),(R u65 Z127 65)⟩,⟨Z617,Z2257,Z617,Z617⟩,⟨(R u87 Z1167 87),Z2753,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1515,Z3593,Z1515,Z1515⟩⟩,⟨⟨(R u65 Z239 65),Z2052,Z4062,(R u65 Z239 65)⟩,⟨Z789,Z2329,Z789,Z789⟩,⟨(R u82 Z1322 82),Z2965,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1552,Z3760,Z1552,Z1552⟩⟩,⟨⟨(R u1 Z415 1),(R u98 Z2145 98),Z4139,(R u1 Z415 1)⟩,⟨Z822,Z2378,Z822,Z822⟩,⟨Z1404,(R u127 (R u125 Z3151 125) 127),Z1404,Z1404⟩,⟨(R u103 Z1777 103),Z3873,(R u103 Z1777 103),(R u103 Z1777 103)⟩⟩,⟨⟨Z522,(R (R Z2217 u111 111) u123 123),Z522,Z522⟩,⟨(R u18 Z981 18),(R (R (R u115 Z2645 115) u119 119) u123 123),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1442,Z3328,Z1442,Z1442⟩,⟨Z1850,Z3931,Z1850,Z1850⟩⟩⟩,⟨⟨⟨Z176,(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3980 u15 15) u79 79),Z176⟩,⟨Z652,Z2265,Z652,Z652⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2804 u114 114) u117 117),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1529,Z3616,Z1529,Z1529⟩⟩,⟨⟨(R Z295 u66 66),(R u120 Z2056 120),Z4070,(R Z295 u66 66)⟩,⟨Z793,Z2341,Z793,Z793⟩,⟨Z1337,Z3004,Z1337,Z1337⟩,⟨Z1644,Z3794,Z1644,Z1644⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2157 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z828 u79 79),(R (R Z2459 u47 47) u64 64),(R Z828 u79 79),(R Z828 u79 79)⟩,⟨Z1424,(R u127 (R u125 Z3163 125) 127),Z1424,Z1424⟩,⟨(R u103 Z1790 103),Z3879,(R u103 Z1790 103),(R u103 Z1790 103)⟩⟩,⟨⟨Z547,Z2223,Z547,Z547⟩,⟨(R u82 Z1011 82),(R u120 (R u115 Z2678 115) 120),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3417,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u98 Z1932 98),(R (R Z3940 u15 15) u79 79),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u103 Z2041 103),Z4040,(R Z191 u66 66)⟩,⟨Z715,Z2273,Z715,Z715⟩,⟨Z1277,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z1277,Z1277⟩,⟨Z1536,Z3641,Z1536,Z1536⟩⟩,⟨⟨(R u87 Z332 87),Z2093,Z4115,(R u87 Z332 87)⟩,⟨Z797,Z2357,Z797,Z797⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3092 u59 59) u64 64),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R (R (R Z1656 u88 88) u95 95) u128 128),Z3840,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R Z1656 u88 88) u95 95) u128 128)⟩⟩,⟨⟨Z486,(R u98 Z2163 98),Z486,Z486⟩,⟨(R u82 Z910 82),(R (R Z2484 u111 111) u128 128),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1432,(R (R Z3200 u61 61) u64 64),Z1432,Z1432⟩,⟨(R u34 Z1811 34),Z3903,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨Z565,Z2240,Z565,Z565⟩,⟨(R u87 Z1063 87),(R u115 Z2682 115),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u125 Z1493 125),Z3496,(R u125 Z1493 125),(R u125 Z1493 125)⟩,⟨(R u98 Z1942 98),Z3951,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2456241 ok2456241)
