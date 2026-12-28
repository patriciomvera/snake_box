import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2569185 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128655343566906) (lf 155655) (lf 155655)) (lf 132504104607889) (lf 53332287348761) (lf 3293443)) (node (lf 7674638247921714299016) (lf 136902151184537) (lf 63229100089443) (lf 3227973)) (node (lf 12550627475) (lf 56630151028807) (lf 1071986469458493610) (lf 3309941)) (node (lf 126456052375686) (lf 62127843434573) (lf 68727329415253) (lf 131951865233436))) (node (node (node (lf 13355835527) (lf 786499) (lf 13355835527) (lf 13355835527)) (lf 133603213631667) (lf 1117012018828214424) (lf 3473695)) (node (lf 14161240211) (lf 846779546229620890) (lf 1612345848116297798) (lf 3342673)) (node (lf 990895282651873420) (lf 7047028807) (lf 132507057873101) (lf 3473791)) (node (lf 102816082649227) (lf 12470386349580669698066) (lf 66528306077785) (lf 16107044894))) (node (node (node (lf 13624254603) (lf 136353804124246) (lf 13624254603) (lf 13624254603)) (lf 31339772796951) (lf 68725987057749) (lf 3359023)) (node (lf 47832447049751) (lf 139100906021021) (lf 62129454243913) (lf 3162467)) (node (lf 6509813777) (lf 58829174300683) (lf 13577380161132188991568) (lf 136349106503696)) (node (lf 26941189316623) (lf 7852466261) (lf 2072701) (lf 102266258800686))) (node (node (node (lf 43433863536651) (lf 131957099724906) (lf 43433863536651) (lf 43433863536651)) (lf 66524816023607) (lf 1826911) (lf 3506487)) (node (lf 972861642219094152) (lf 12953551024) (lf 1925227) (lf 3244397)) (node (lf 30239724216359) (lf 15906480331) (lf 64329148555315) (lf 133051108442136)) (node (lf 35737416622125) (lf 12617996332616565440534) (lf 8658067577) (lf 12214452278)))) (node (node (node (node (lf 1204363) (lf 138550948364346) (lf 1204363) (lf 1204363)) (lf 63225878470707) (lf 66526426865689) (lf 3482023)) (node (lf 1204243) (lf 33539064422427) (lf 133606435250403) (lf 3211591)) (node (lf 4093878299) (lf 56630151012359) (lf 68727060930667) (lf 3424633)) (node (lf 3825606697) (lf 53331750412305) (lf 13724936103172250566740) (lf 286750))) (node (node (node (lf 84122371432583) (lf 14362001486) (lf 84122371432583) (lf 84122371432583)) (lf 1548467) (lf 14832787659) (lf 3178789)) (node (lf 117108257235091) (lf 35738222026781) (lf 131407277777123) (lf 3342675)) (node (lf 2080595983) (lf 14027399367) (lf 138554371817676) (lf 85771570872336)) (node (lf 102266259726474) (lf 118211795902611) (lf 13872528070710125199416) (lf 11677319203))) (node (node (node (lf 11476885643) (lf 15704342624) (lf 11476885643) (lf 11476885643)) (lf 1396146674501730326) (lf 68725987057693) (lf 3506479)) (node (lf 118207768879251) (lf 16980091037) (lf 66528037642313) (lf 3424615)) (node (lf 6509797393) (lf 13758980235) (lf 132507191877809) (lf 10200834072)) (node (lf 1360113478899384334) (lf 16443416787) (lf 14020102025498824900668) (lf 117659421818926))) (node (node (node (lf 43433863667727) (lf 133057014022256) (lf 43433863667727) (lf 43433863667727)) (lf 66524816023577) (lf 6376054863) (lf 3309881)) (node (lf 972878684850651272) (lf 614467) (lf 1630362445917470794) (lf 3375473)) (node (lf 56628540203047) (lf 14027432077) (lf 1666395641519816754) (lf 10469269532)) (node (lf 35737416622097) (lf 118211661586583) (lf 8658034801) (lf 126456051843126)))) (node (node (node (node (lf 2617368583) (lf 12885688384) (lf 2617368583) (lf 2617368583)) (lf 11289920815357025861650) (lf 119311441764505) (lf 3211535)) (node (lf 3422773267) (lf 1414163272302936090) (lf 827491) (lf 3293515)) (node (lf 86322065875085) (lf 127008023060679) (lf 59930564993069) (lf 3219847)) (node (lf 32438747504683) (lf 62128917192721) (lf 16980549875) (lf 12885426206))) (node (node (node (lf 2885804043) (lf 15704342606) (lf 2885804043) (lf 2885804043)) (lf 1515669) (lf 14966939803) (lf 3309861)) (node (lf 30238650343447) (lf 68723839311917) (lf 1071984270166999238) (lf 3490135)) (node (lf 2080612377) (lf 14564335817) (lf 16175194287) (lf 102264245534736)) (node (lf 3288703019) (lf 133605092909203) (lf 136905641238713) (lf 639011))) (node (node (node (lf 86321394720907) (lf 16912449632) (lf 86321394720907) (lf 86321394720907)) (lf 100617327796375) (lf 16980353237) (lf 3244337)) (node (lf 118209782145171) (lf 4362575929) (lf 108807751488355205353373736) (lf 3178857)) (node (lf 6510092305) (lf 5436448843) (lf 1085498367919587536) (lf 105563317338136)) (node (lf 131403519221927) (lf 16443482325) (lf 139104597410012) (lf 128654538260526))) (node (node (node (lf 79174434898054) (lf 138554706460786) (lf 79174434898054) (lf 79174434898054)) (lf 12416639129) (lf 53332555800657) (lf 3522875)) (node (lf 32437673615371) (lf 696397) (lf 131407546245347) (lf 3482023)) (node (lf 88859811084653856798556166) (lf 8707854109071898132620) (lf 134156727894226) (lf 105563585773596)) (node (lf 62126769446953) (lf 999917878962176150) (lf 8657969217) (lf 136351656640566)))) (node (node (node (node (lf 11208302727) (lf 131954281152576) (lf 11208302727) (lf 11208302727)) (lf 12550824083) (lf 136903762026649) (lf 3244315)) (node (lf 10403111059) (lf 102816351084699) (lf 1892455) (lf 3457359)) (node (lf 121508719730829) (lf 117661167575174) (lf 110016382146554406048989228) (lf 3359103)) (node (lf 58827831894059) (lf 131955422757064) (lf 16712114389) (lf 786462))) (node (node (node (lf 5033517067) (lf 16912449614) (lf 5033517067) (lf 5033517067)) (lf 2007189) (lf 122060556288154) (lf 3260711)) (node (lf 47830836371475) (lf 106115557187741) (lf 1071984270166769830) (lf 3318163)) (node (lf 2080579601) (lf 15638012041) (lf 1974385) (lf 126453501706256)) (node (lf 7315267629) (lf 5973385299) (lf 136905573990584) (lf 16107044899))) (node (node (node (lf 25840603766799) (lf 131956831289446) (lf 25840603766799) (lf 25840603766799)) (lf 101167352037526) (lf 16980353181) (lf 3359031)) (node (lf 963870385950048390) (lf 106115557171377) (lf 136905372803273) (lf 3359083)) (node (lf 417827) (lf 7315529805) (lf 1085498367650955440) (lf 10201333784)) (node (lf 1071953480082866318) (lf 48934106488855) (lf 1139544861982818492) (lf 138550143057966))) (node (node (lf 97316511015049) (lf 136901614297241) (lf 8657838169) (lf 3522881)) (node (lf 10537361555) (lf 1745101) (lf 130307900137643) (lf 3424627)) (node (lf 127005338427527) (lf 12322848423588720590862) (lf 133605831098546) (lf 10469769244)) (node (lf 91882494649641645356941328) (lf 53332287348821) (lf 3195139) (lf 117660227125306))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953878499386) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 131954281685136) (lf 66526426882121) (lf 3326211)) (node (lf 936845489248256140) (lf 1531963) (lf 106993846205060452603936802) (lf 3260741)) (node (lf 12550627467) (lf 56630687899719) (lf 1062978719843958954) (lf 3342709)) (node (lf 3288670247) (lf 53331750412361) (lf 68727597867093) (lf 133051376877596))) (node (node (node (lf 11208417415) (lf 15435874371) (lf 11208417415) (lf 11208417415)) (lf 133602945163411) (lf 14967087315) (lf 3490079)) (node (lf 14161436819) (lf 102816283967642) (lf 1612345848116297766) (lf 3162451)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 139104127639757) (lf 3506559)) (node (lf 129205167055019) (lf 12470512450370236071954) (lf 66528305946681) (lf 16241279006))) (node (node (node (lf 10403045515) (lf 138552827412566) (lf 10403045515) (lf 10403045515)) (lf 30239992635415) (lf 53332555767837) (lf 3408175)) (node (lf 47832446984199) (lf 12953559197) (lf 62129454243881) (lf 3309923)) (node (lf 6510092319) (lf 12175202411205714526218) (lf 13577380161132188991536) (lf 138548129792016)) (node (lf 25841409253391) (lf 7852499029) (lf 68727329366109) (lf 105564793733166))) (node (node (node (lf 25840603750407) (lf 133056611369066) (lf 25840603750407) (lf 25840603750407)) (lf 66524279136297) (lf 6510338135) (lf 3522871)) (node (lf 972878684850667668) (lf 12953518256) (lf 59930565173323) (lf 3309933)) (node (lf 56628003282983) (lf 13758980237) (lf 64329148424243) (lf 136349643374616)) (node (lf 62125695688749) (lf 122610110882003) (lf 8658067569) (lf 117659958689846)))) (node (node (node (node (lf 9799024774) (lf 12885450816) (lf 9799024774) (lf 9799024774)) (lf 63225610002451) (lf 66526963769417) (lf 3514795)) (node (lf 1812127763) (lf 32439015923739) (lf 15705358563) (lf 3293511)) (node (lf 6241361947) (lf 56630687883271) (lf 62129722712109) (lf 3449251)) (node (lf 7046832169) (lf 62127843434513) (lf 139104933028083) (lf 11677319198))) (node (node (node (lf 110511187435657) (lf 786510) (lf 110511187435657) (lf 110511187435657)) (lf 1466517) (lf 14832722075) (lf 3195173)) (node (lf 10537345173) (lf 68723839311931) (lf 128108608643271) (lf 3359063)) (node (lf 2080563215) (lf 14564270279) (lf 138554573168844) (lf 9663922192)) (node (lf 128655344124075) (lf 16309199059) (lf 13872528070710125068344) (lf 12214255651))) (node (node (node (lf 13624369291) (lf 16107044960) (lf 13624369291) (lf 13624369291)) (lf 1396146124410372118) (lf 68725718556701) (lf 3522863)) (node (lf 100615582834823) (lf 1135012671898730652) (lf 66528037642281) (lf 3457383)) (node (lf 6510092317) (lf 15772246155) (lf 132507057856721) (lf 95667712540696)) (node (lf 1360112928808026126) (lf 14295916693) (lf 14020102025498824769596) (lf 11677728814))) (node (node (node (lf 81605370651179753903570950) (lf 136355548954736) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 11511056563710617518104) (lf 6376054815) (lf 3359035)) (node (lf 1269787) (lf 680003) (lf 1630362445917470762) (lf 3408241)) (node (lf 56628003266567) (lf 15906611405) (lf 1666395641519685682) (lf 95667980976156)) (node (lf 62126769446959) (lf 122609976533143) (lf 8658034785) (lf 128655075131446)))) (node (node (node (node (lf 4764852231) (lf 12885729344) (lf 4764852231) (lf 4764852231)) (lf 12550856883) (lf 136903762043081) (lf 3211543)) (node (lf 5570256915) (lf 1414162721943142426) (lf 860261) (lf 3342667)) (node (lf 103914386186381) (lf 118210990497927) (lf 68727060930637) (lf 3375485)) (node (lf 58827026571307) (lf 101553901350691461164236816) (lf 16443662549) (lf 548894))) (node (node (node (lf 5033287691) (lf 16107044942) (lf 5033287691) (lf 5033287691)) (lf 2007225) (lf 14161633435) (lf 3326245)) (node (lf 47830836387863) (lf 68723839311901) (lf 1071984270166999206) (lf 3539287)) (node (lf 2080612369) (lf 15638077641) (lf 16040943847) (lf 105562780467216)) (node (lf 4094009387) (lf 16309182611) (lf 136904835801273) (lf 786467))) (node (node (node (lf 112710479126669) (lf 15435874405) (lf 112710479126669) (lf 112710479126669)) (lf 828762948696850582) (lf 14832803997) (lf 3162419)) (node (lf 118209782145159) (lf 4362575921) (lf 136905372803303) (lf 3211625)) (node (lf 10625612833327407104016) (lf 6241755211) (lf 1085498367919587504) (lf 10201096216)) (node (lf 131403384971431) (lf 16443416725) (lf 139104597409980) (lf 131953073193006))) (node (node (node (lf 1187857) (lf 138555109113976) (lf 1187857) (lf 1187857)) (lf 16711622839) (lf 6510321753) (lf 3326269)) (node (lf 10404098780955983101962) (lf 11953940565911115726914) (lf 131407546245323) (lf 3506545)) (node (lf 88859811120682653817520134) (lf 44535523139655) (lf 134156727894194) (lf 10469531676)) (node (lf 62126769446929) (lf 999917878962077846) (lf 8657838145) (lf 138550679928886)))) (node (node (node (node (lf 13355786375) (lf 133053792796736) (lf 13355786375) (lf 13355786375)) (lf 16308986035) (lf 136903761928345) (lf 3277083)) (node (lf 12013723795) (lf 103366643826858) (lf 57731273482311) (lf 3490127)) (node (lf 846763051944411276) (lf 126457260597382) (lf 110016824868412175078228012) (lf 3383707)) (node (lf 58827026554891) (lf 1728595) (lf 16980549845) (lf 827422))) (node (node (node (lf 9597722763) (lf 14362083414) (lf 9597722763) (lf 9597722763)) (lf 1098981675520901268) (lf 120960373571738) (lf 3309863)) (node (lf 47832446984211) (lf 139101174472891) (lf 1071983720075411622) (lf 3375457)) (node (lf 4362330137) (lf 8560262142083443769480) (lf 70926084186217) (lf 128652524994576)) (node (lf 7315365933) (lf 6241820755) (lf 1121530463204868280) (lf 16241279011))) (node (node (node (lf 43433863553039) (lf 133056342933606) (lf 43433863553039) (lf 43433863553039)) (lf 100617260679318) (lf 139103053717661) (lf 3408183)) (node (lf 1253401) (lf 106115490054320) (lf 131957033582792) (lf 3391851)) (node (lf 811043) (lf 7315628109) (lf 1085497268139327664) (lf 126454038577176)) (node (lf 1071953480082833550) (lf 12617996333166656897094) (lf 25636634718) (lf 102266795671606))) (node (node (lf 97316510998665) (lf 12953526425) (lf 8657838161) (lf 3547567)) (node (lf 102814874558603) (lf 14228750536) (lf 131407411962059) (lf 3473779)) (node (lf 127005875298439) (lf 12322848423038629232654) (lf 2007157) (lf 10469810204)) (node (lf 106114751783057) (lf 66526426882133) (lf 3227907) (lf 12483035194))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 1466419) (lf 66526426882073) (lf 3350935)) (node (lf 936845489248256136) (lf 33539064487979) (lf 106994141352965631956762658) (lf 3293509)) (node (lf 837755303000948874) (lf 56630687948871) (lf 1071985919098699946) (lf 3252619)) (node (lf 3825541159) (lf 62127843434569) (lf 13724918087124272316500) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 15704342595) (lf 13355901063) (lf 13355901063)) (lf 1089973376620322962) (lf 14967087307) (lf 3522847)) (node (lf 7748434236364146507923) (lf 1548349) (lf 1612345848116068390) (lf 3277139)) (node (lf 990895282651824268) (lf 7047094345) (lf 139104396091597) (lf 3539327)) (node (lf 129204361715851) (lf 14430150867) (lf 66527500640313) (lf 16643981342))) (node (node (node (lf 11476787339) (lf 827488) (lf 11476787339) (lf 11476787339)) (lf 1396146674501828646) (lf 68725987057741) (lf 3440943)) (node (lf 84022336846697872777953286) (lf 16980123837) (lf 66527500755017) (lf 3342691)) (node (lf 4362313753) (lf 12175328511995280900106) (lf 13577380161132188794928) (lf 85772107743256)) (node (lf 1360113478899417126) (lf 14564368595) (lf 68727329235005) (lf 11677491246))) (node (node (node (lf 43432789794823) (lf 136355146301546) (lf 43432789794823) (lf 43432789794823)) (lf 66524279136281) (lf 6510338127) (lf 3211577)) (node (lf 7969822186296669536392) (lf 106115490054320) (lf 59930564976683) (lf 3342701)) (node (lf 56628540153895) (lf 14832771277) (lf 63228563054643) (lf 138548666662936)) (node (lf 35737416622121) (lf 119311441748167) (lf 8658067553) (lf 12214599734)))) (node (node (node (node (lf 1105927) (lf 12885540928) (lf 1105927) (lf 1105927)) (lf 63225878437907) (lf 66526963769369) (lf 3547567)) (node (lf 3422740499) (lf 1414163272303001642) (lf 16242229475) (lf 3162443)) (node (lf 51131384569883) (lf 98531217785703672605851654) (lf 68726792478797) (lf 3506553)) (node (lf 7046897705) (lf 62128917192781) (lf 136905641320661) (lf 12214255646))) (node (node (node (lf 1138699) (lf 827470) (lf 1138699) (lf 1138699)) (lf 2007219) (lf 14967005387) (lf 3227941)) (node (lf 117108525703317) (lf 68723570860077) (lf 128108608643239) (lf 3424599)) (node (lf 17044242358287) (lf 15638012103) (lf 16175194347) (lf 95667175669776)) (node (lf 128654538793098) (lf 16309215443) (lf 13872528070709319761976) (lf 12482723875))) (node (node (node (lf 13624500363) (lf 16241279072) (lf 13624500363) (lf 13624500363)) (lf 101717107957927) (lf 12839366271999003951132) (lf 3178801)) (node (lf 118207768879239) (lf 1581121) (lf 108807456308923179341512744) (lf 3506535)) (node (lf 6509764625) (lf 128656552321162) (lf 132507057856689) (lf 100065759117336)) (node (lf 97318524510375) (lf 14832836821) (lf 14020102025498287898684) (lf 11677769774))) (node (node (node (lf 96216999387275) (lf 138554572243056) (lf 96216999387275) (lf 96216999387275)) (lf 11511308769138242289688) (lf 6375989279) (lf 3391803)) (node (lf 32437673631771) (lf 811075) (lf 1630362445917274154) (lf 3441009)) (node (lf 56628540137479) (lf 14832738445) (lf 1666395090623021106) (lf 100066027552796)) (node (lf 62125695688721) (lf 999917878962176198) (lf 8658034753) (lf 131953610063926)))) (node (node (node (node (lf 2617434119) (lf 126456722931776) (lf 2617434119) (lf 2617434119)) (lf 12282388627) (lf 119311441666201) (lf 3277079)) (node (lf 5570453523) (lf 103916399648939) (lf 893029) (lf 3359055)) (node (lf 103914386137229) (lf 127007083520135) (lf 68727060930605) (lf 3391869)) (node (lf 58827831877675) (lf 132505178579089) (lf 139104933028053) (lf 639006))) (node (node (node (lf 2885902347) (lf 16241279054) (lf 2885902347) (lf 2885902347)) (lf 1548437) (lf 122060556353738) (lf 3162407)) (node (lf 47832447000599) (lf 11658630518499585654812) (lf 8781695141208057757862) (lf 3244381)) (node (lf 4362330141) (lf 15638143177) (lf 16040943791) (lf 9664315408)) (node (lf 7315234859) (lf 1089988771796639890) (lf 136905574121688) (lf 15435874339))) (node (node (node (lf 112159850864778) (lf 16107044965) (lf 112159850864778) (lf 112159850864778)) (lf 101167352135846) (lf 16980353229) (lf 3277107)) (node (lf 819738705199775878) (lf 4362543153) (lf 132506789404873) (lf 3309929)) (node (lf 319523) (lf 7315497035) (lf 8892402629997261095088) (lf 10201186328)) (node (lf 792729753094504590) (lf 1761367) (lf 139104597278908) (lf 133052584837166))) (node (node (lf 3288473615) (lf 106115288719513) (lf 6510321745) (lf 3350935)) (node (lf 10404224881745549475850) (lf 1679561) (lf 131407546245291) (lf 3539313)) (node (lf 100617059360903) (lf 12322848423588720623686) (lf 134156727763122) (lf 10469621788)) (node (lf 91880723694654925561987088) (lf 999917328870719638) (lf 3162371) (lf 105565599039546)))) (node (node (node (node (lf 10134610055) (lf 136352327729216) (lf 10134610055) (lf 10134610055)) (lf 16308920467) (lf 1117012018962530504) (lf 3293467)) (node (lf 14161207443) (lf 103366643826842) (lf 57731273482279) (lf 3539279)) (node (lf 990878240020267148) (lf 1646665) (lf 110016824881924623227781164) (lf 3408255)) (node (lf 58827831861259) (lf 63227757764691) (lf 1135043461982863572) (lf 15435874334))) (node (node (node (lf 10403029131) (lf 131955757547606) (lf 10403029131) (lf 10403029131)) (lf 1499191) (lf 122059885199514) (lf 3162411)) (node (lf 30238650327047) (lf 12685107357) (lf 1908841) (lf 3490145)) (node (lf 6509813785) (lf 1663051) (lf 62129722695761) (lf 131951059927056)) (node (lf 1433647) (lf 7852433491) (lf 136904768684216) (lf 16912449571))) (node (node (node (lf 25840603750411) (lf 136354877866086) (lf 25840603750411) (lf 25840603750411)) (lf 1515577) (lf 139103053652125) (lf 3424567)) (node (lf 3825410071) (lf 106115490054320) (lf 136355080093896) (lf 3457387)) (node (lf 1315106069726691362) (lf 14027432139) (lf 1990771) (lf 128653061865496)) (node (lf 1071952929991475342) (lf 12617996333166656897046) (lf 1958111) (lf 105565330604086))) (node (node (lf 792713258540826760) (lf 16711688377) (lf 106390194929471084095537232) (lf 3178821)) (node (lf 10537361547) (lf 1630279) (lf 1071986469458690250) (lf 3539315)) (node (lf 100067236438150) (lf 1712209) (lf 68727597867123) (lf 126454307012636)) (node (lf 132504104607919) (lf 53332287348809) (lf 3260675) (lf 12483076154))))) (node (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 32439284424723) (lf 66526963769429) (lf 3449251)) (node (lf 936845489248239752) (lf 33539064487963) (lf 106994141370980030466244642) (lf 3342661)) (node (lf 1286173) (lf 47834057990151) (lf 1941613) (lf 3375481)) (node (lf 7046766631) (lf 62128917192783) (lf 13724936101522781798484) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 16241279043) (lf 13356032135) (lf 13356032135)) (lf 1515699) (lf 14967087259) (lf 3293473)) (node (lf 86321931657363) (lf 35738222026797) (lf 1612345298024710182) (lf 3293523)) (node (lf 2080595991) (lf 7047159881) (lf 131957302051020) (lf 83572547584016)) (node (lf 129205167022219) (lf 133605092925651) (lf 13872528070710125199448) (lf 16912449566))) (node (node (node (lf 13624270987) (lf 15435874400) (lf 13624270987) (lf 13624270987)) (lf 1396146674501828630) (lf 53332555702301) (lf 3457327)) (node (lf 100615582834835) (lf 139101174472861) (lf 66527500754985) (lf 3359079)) (node (lf 6509797401) (lf 15772262603) (lf 13577380161131920359472) (lf 10200793112)) (node (lf 1360113478899417102) (lf 14832804051) (lf 14020102025498824900700) (lf 11677581358))) (node (node (node (lf 43433863536647) (lf 138554169589866) (lf 43433863536647) (lf 43433863536647)) (lf 66524816023593) (lf 6510338079) (lf 3277113)) (node (lf 972878684850667656) (lf 581699) (lf 58830516477995) (lf 3285391)) (node (lf 30239724199943) (lf 15906513101) (lf 1666395641519816786) (lf 10469228572)) (node (lf 62125695688745) (lf 119311441649815) (lf 8658067521) (lf 12214640694)))) (node (node (node (node (lf 1543626759) (lf 117660629778496) (lf 1543626759) (lf 1543626759)) (lf 11289920813158002606098) (lf 136903762043093) (lf 3383707)) (node (lf 5570224147) (lf 1414163272303001626) (lf 16242262243) (lf 3244363)) (node (lf 6241624093) (lf 98531217821732469624815622) (lf 68726792478765) (lf 3187075)) (node (lf 1400875) (lf 62128917192777) (lf 16712114419) (lf 12482723870))) (node (node (node (lf 1812062219) (lf 15435874382) (lf 1812062219) (lf 1812062219)) (lf 1548473) (lf 14967005339) (lf 3260709)) (node (lf 1237015) (lf 68723570860061) (lf 131407143526567) (lf 3473751)) (node (lf 10551960965571011592206) (lf 13490512009) (lf 16175194343) (lf 100065222246416)) (node (lf 128655344099466) (lf 14430134419) (lf 136905641238745) (lf 12885426211))) (node (node (node (lf 7453250302387237781643) (lf 16643981408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 101717107957911) (lf 12839492372788570325020) (lf 3211569)) (node (lf 118209782161559) (lf 35738222010417) (lf 108807751456828358694338600) (lf 3539303)) (node (lf 6510092313) (lf 1679437) (lf 132507057660081) (lf 102264782405656)) (node (lf 97318524477583) (lf 16443449557) (lf 139104127525053) (lf 126455514972206))) (node (node (node (lf 96216999387271) (lf 136355683172466) (lf 96216999387271) (lf 96216999387271)) (lf 12953526455) (lf 1827031) (lf 3473723)) (node (lf 32437673615379) (lf 630857) (lf 1630361895557480490) (lf 3457393)) (node (lf 88858040197222780681601030) (lf 15906480269) (lf 134706483716275) (lf 102265050841116)) (node (lf 62126769446957) (lf 8191327264458147414166) (lf 8657969249) (lf 133053121708086)))) (node (node (node (node (lf 10134560903) (lf 128655746220096) (lf 10134560903) (lf 10134560903)) (lf 16308953267) (lf 136903762043033) (lf 3162395)) (node (lf 10134659219) (lf 103916399583387) (lf 958565) (lf 3440975)) (node (lf 121506572181645) (lf 127008023044231) (lf 68726792233005) (lf 3416479)) (node (lf 32438747488267) (lf 132505178546321) (lf 16980582645) (lf 14362001438))) (node (node (node (lf 5033385995) (lf 16643981390) (lf 5033385995) (lf 5033385995)) (lf 2007229) (lf 122060556353690) (lf 3211559)) (node (lf 30238650327059) (lf 12953559227) (lf 1044962122311188646) (lf 3342685)) (node (lf 6509813789) (lf 14564270217) (lf 16040911023) (lf 9664462864)) (node (lf 4094042157) (lf 1744981) (lf 136905574121656) (lf 15704342563))) (node (node (node (lf 1171471) (lf 128658296356966) (lf 1171471) (lf 1171471)) (lf 101167352135830) (lf 14832738461) (lf 3309875)) (node (lf 963853893275631750) (lf 11806492703664571351088) (lf 136904835915977) (lf 3342697)) (node (lf 352291) (lf 6241787981) (lf 1085498367919390896) (lf 117657945423896)) (node (lf 1071953480082866342) (lf 48934106587159) (lf 139104060407996) (lf 136351119769646))) (node (node (lf 97316511015053) (lf 136902151184567) (lf 6510288977) (lf 3375425)) (node (lf 102814874558611) (lf 1745097) (lf 130307900334251) (lf 3391859)) (node (lf 127005875364007) (lf 12322848423588720623630) (lf 1099011914909499570) (lf 117658213859356)) (node (lf 91882494582086001678942224) (lf 1777753) (lf 3187075) (lf 12482887738)))) (node (node (node (node (lf 11208351879) (lf 138551351017536) (lf 11208351879) (lf 11208351879)) (lf 102816619585683) (lf 977398781112287384) (lf 3408159)) (node (lf 12013756563) (lf 103366643761306) (lf 56631493189671) (lf 3211601)) (node (lf 990895282651873428) (lf 5436416071) (lf 139104396091627) (lf 3441023)) (node (lf 90068884532266470469812234) (lf 63227757748243) (lf 2039929) (lf 15704342558))) (node (node (node (lf 11476770955) (lf 133055269191766) (lf 11476770955) (lf 11476770955)) (lf 31339772796967) (lf 1810525) (lf 3309867)) (node (lf 47830836371463) (lf 16980091067) (lf 66528037642343) (lf 3514795)) (node (lf 4362330129) (lf 58829174317131) (lf 62129722695729) (lf 133050571571216)) (node (lf 26941189349415) (lf 6241853525) (lf 1121530463204868280) (lf 100067235512366))) (node (node (node (lf 43432789794827) (lf 138553901154406) (lf 43432789794827) (lf 43432789794827)) (lf 35737953558569) (lf 1135028616360984732) (lf 3473719)) (node (lf 828746454143238280) (lf 12953551032) (lf 136355549880520) (lf 3506539)) (node (lf 1368103) (lf 14832738507) (lf 64329148555347) (lf 131951596797976)) (node (lf 1450033) (lf 12617996333166656798742) (lf 1949918) (lf 12214362166))) (node (node (lf 936828446616682632) (lf 16711622809) (lf 1859683) (lf 3195205)) (node (lf 12550643867) (lf 47834058006599) (lf 1071986469458690218) (lf 3277173)) (node (lf 126455515504774) (lf 53331750412365) (lf 66528306159701) (lf 128653330300956)) (node (lf 132503030849681) (lf 66526963769431) (lf 3285391) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b60f681f30f85 0x7b439681eb0e65 0xe1c232837483db 0xb9c17684a083e7) (w 0x5540ad84a290eb 0x21e619882fa90ef 0x191243dc71b0d8d 0x21fe364887d8e16)) (q (w 0x220642384bf109d 0x19e2441c40d0eb5 0x220c42346798c1a 0x1c2c384488390ba) (w 0x1c2438586ec910b 0x1c2624484b08ddb 0x1902443c41505f5 0x12fc2d346418e36))) (q (q (w 0x183c38c85da9113 0x222e38d87068c1f 0x1c62446c71b0d75 0x176c35d888f8e36) (w 0x128443d87069123 0x19aa43dc4bf1112 0x1824365466b8e36 0x1c1a44ac4a71127)) (q (w 0x225e2ed888f911e 0x1ba244cc25d04ad 0x227638c889b8e36 0x1b82312c60d0c49) (w 0xbcc28d86810e0a 0x227e0b481c48a37 0x2286065817504b1 0xa6a451c6410dd1)))) (q (q (q (w 0x1c8c2ed48a58442 0x191c3788620914f 0x1e2c0d1878e9153 0x22b605782569157) (w 0x71a457c0cd07e5 0x22ce3c788b18332 0x4fc39b48b58f16 0x1c3c32948b78286)) (q (w 0x194e0ae820f0c52 0xb5a45cc2610489 0x132c2a148bb8556 0x226c36348bd83ce) (w 0x230628f8550917f 0xbcc35a87050d01 0x5dc259444d889a 0x205429784d31187))) (q (q (w 0x207440c87c30fba 0x231e20b85bc918b 0x2022464c51f09f9 0x1fd2465c81f0572) (w 0x232e46582c70582 0x23363c882c70f4d 0x1a62467c6bf0d79 0xa2c12548d18de2)) (q (w 0x1a6e35f869a91a7 0x181c32e48d58c92 0x235e07e800a8c0f 0x1c5c33648d981f2) (w 0x214230fc61f11b7 0x214246ec7fb0582 0x181434348df8bce 0x176a470c63305e6))))) (q (q (q (q (w 0x104444348e38e3e 0x221e30486468823 0x239623284691075 0x239e3e484630f95) (w 0x23943ca846b1051 0x196638d86589053 0x1ab2472c205051d 0x1c6c35548e98e16)) (q (w 0x23b6378872091d7 0x724323c5db0c8e 0x192e306864a91df 0xbea478c17704b5) (w 0x1c5c38a48f388aa 0x23de305862291eb 0x213a47cc4170b71 0x23ee3f2881104c2))) (q (q (w 0x57433287110c55 0x724305864891fb 0x17fc32a460b8c46 0xbca2ffc62f0422) (w 0x181431946238cfa 0x27421b460582ba 0x19562c585b88c67 0xa6a47fc2bb0539)) (q (w 0xfc2480c29d0092 0x162c2b94903875e 0x241e24484fe920b 0x242642f84d310d9) (w 0x213a485c58b0b69 0x1e92486c5e50bc2 0x213a487c7990bd6 0x2072488c5e90bde)))) (q (q (q (w 0x213a489c8110bd6 0x244e48985f30bda 0x24563f285eb0fe1 0x95232ec87d0cb9) (w 0x1e2a43ec1770452 0x12e248bc7c708da 0x77248cc1770a6e 0xaa43c3491b82ee)) (q (w 0x12fc25242a98556 0x247e240879e923b 0x472490c4811091 0x17ac42e492388ae) (w 0xccc26e4925908e 0x1df2493c5570aa6 0x24a63ff879d01da 0x21aa495c6bf0e45))) (q (q (w 0x2446488884b0bd6 0x24b615b82130535 0x24be063821f04ad 0x24c619883350ab1) (w 0x1f5a304c6090ddd 0x1b62377c7c907fe 0x11b441546d98e36 0x1c2c37c446d8f32)) (q (w 0xfc022807c8df3 0x24d628385529267 0x11b423384650f29 0x11b61d282fa88cf) (w 0xa7249bc7070b59 0x72a49cc227045e 0x1c3c2fa465d8cba 0x57400186291277)))))) (q (q (q (q (q (w 0x24fe0c9819b127b 0x16aa4a0c57f0b55 0x15f43d24943881a 0x251e38b86f6928b) (w 0x205a4a4c1990395 0x1e9a4a5c86504c2 0x17d40014945928a 0x23d437545f58bee)) (q (w 0x1bae2bd85c88bef 0x190a4a6c57d0ad5 0x19b6336894f8e2e 0x254640381990fad) (w 0x250a306c60d0ce1 0x5a4253494384ca 0x255622485c692a7 0x255e02280470a09))) (q (q (w 0x15a24acc51f09fd 0x226c34a495b8af6 0x25762bd85d09137 0x1fea4afc18f03b9) (w 0xa942ea49618412 0x259628f85d092c7 0x23ca4b3c2610f21 0x25a621a88f388a2)) (q (w 0x25ae20880c907dd 0x1bda19dc4bd0675 0x141c4ae46f7929e 0x15ec2ea496d8ace) (w 0x1b7637886dc92df 0x175c4b8c2370ba1 0x25d638b86da92e7 0xf241da49778cb6)))) (q (q (q (w 0x153e2a7852692f3 0xa324bdc5070bad 0x13542a8497d8c1a 0x228e45181c692ff) (w 0x91236dc94f0db5 0x1c3c351494f82d2 0x260625e84a08d47 0x17524c1c70f0d19)) (q (w 0x77c2a249858576 0x1f4c0f4873c930f 0x17324c4c1bd03d6 0x23ac374498b8a12) (w 0x26361d6843c91d7 0x1b224c7c5090a89 0x9c1fa49918e16 0xf3417d49938046))) (q (q (w 0x222e4458694932b 0xd3226ec4dd0aa1 0x12c1a6499786c2 0x16d411985bc9333) (w 0x267620285aa9337 0x267e40a8481102d 0x16f24b6c96d09d1 0x136c2da49a1897a)) (q (w 0x269644381c69347 0xb8a4d3c17f04b5 0x8bc17049a983be 0x24ec33e49ab85c6) (w 0xb7a49dc2f30006 0x26be11389ad8452 0x26c629b85350915 0x59c4d9c2071279))))) (q (q (q (q (w 0x26de25e85b6936b 0x5724dcc2210545 0x17cc40f48e191c2 0xcac18c49bb8bca) (w 0x26fe35f86f2937b 0x10e24e0c3ad07e1 0x22ba4e1c455068e 0x17fc0ae48af8822)) (q (w 0x241e29989068bff 0xd7e21e835f086d 0x95a4e2c2210af1 0x223c2d549c7842a) (w 0x27262be888f8bb6 0x266621b89990869 0x14a24e5c22f0b71 0x15ec2d349cd86d6))) (q (q (w 0x273e2588571097a 0x15624e8c50909d1 0x27562ee89d389a6 0x129c25084c302dd) (w 0x276625e855893af 0xa6a4e6c9cd0aa1 0x16aa4edc22d046e 0x148c27e49dd84ba)) (q (w 0x26fe4df86bc93bf 0x2786260838f0a81 0x14aa4f1c34b0a09 0xb7c1718201058a) (w 0x279e28f87d893cb 0x91a4f4c2270b71 0x128425e85b704ba 0x1ac435f86610d9a)))) (q (q (q (w 0x279c3e949eb87be 0x27b62f485e113cf 0x279a4f7c1370ed5 0x15d24f3c5ef0bca) (w 0x27c62c6840f13d2 0x27aa4f9c3870a81 0x4f43c549eb816a 0x27de028804e93eb)) (q (w 0x1d2a4fcc2c705bd 0x279c3e549f593ea 0x27ee09e874a93cf 0x1ac24fec1230ed5) (w 0xf7c495c5db1256 0x280638e85da93ff 0x280e3b581370f15 0x2792502c5930ae1))) (q (q (w 0x53c39687c304ee 0x1efa503c7cb029a 0x1f1c1828a0713d6 0x27a41fb84190e96) (w 0x15d43e4847f040a 0xbe42c689f10ae2 0x27924f5c7cf08c2 0x1d2c39687c304ea)) (q (w 0x279609e81410286 0x1c724f8c2b905bd 0x1c562ed87150e2e 0x1a1c17947178b8e) (w 0x1c76071874a8d0f 0xbe43df89e50f15 0x281e01480de93cb 0x1e2c4ffc0c113fd))))))) (q (q (q (q (q (q (w 0xc1423086ef13ca 0x17224f2c7c70f92 0x27943e54a098e26 0x27963e789eb08de) (w 0x27924f5c4891409 0x14124f2c9eb13ce 0x23b436549e788fe 0x1f4c25f84a10bb6)) (q (w 0x1c64446847c8d97 0x150445f84a0911b 0x1ac245fc4bf070e 0x183439246b18d7e) (w 0x27ae2ed829311db 0xfb2505c27b05c5 0x19ec3314a0d8636 0x176c12387250cc7))) (q (q (w 0xfb401283f0941f 0x284e12e85a89423 0xf442b884f10bbd 0x177a278c9e5086a) (w 0x13c64f284f109e6 0x13ce2a089bf08f9 0x92a14cc2990351 0x17bc3e549bf8cc6)) (q (w 0x28562f287ca93cb 0x28445064a178fb2 0x77c041872c941b 0x151203ac05700ea) (w 0x8c0bf4a19870e 0xa6250dc25504ae 0x15e428282998092 0x1c7c4c884a0943b)))) (q (q (q (w 0x16dc50fc5db097a 0x107c4ff87bf04f2 0x178c2b789a307ee 0x1f3c3e4878b0fa6) (w 0x163c2ba456f88fe 0x22fc3eb856f1443 0x1f1c1828a1d08fe 0x177423787c90f96)) (q (w 0x141c21a843b08c2 0x1f4c2f1836b06c2 0x14843e785230fb2 0x15e2278c4f105f6) (w 0x122450ec571045a 0xf6a278c4f11447 0xe1c182854111d6 0x37438e48eb8bde))) (q (q (w 0x151403a83788e3b 0x1c6c38586e90d2e 0x118c1ed86ab0d5a 0x163c4d14075870e) (w 0x1f1c182807507ee 0x1f3c278839b0a0e 0x148c3ec85e50fa6 0xbec1b3836f0a42)) (q (w 0x13c41d687c90756 0x23ac3e346ab8f96 0x1aac3eb86ef097e 0xbec23185210fa6) (w 0x1f2c1d683ab0f92 0x1f3c278839b0a0e 0x1ab644e85da8d57 0x128244ec3ab05f5))))) (q (q (q (q (w 0x80450548eb897e 0x1f0c396874b144b 0x289e0a18141027a 0x16e244ec5211139) (w 0x85c2b94a298b1e 0x272c2ea4a2b8b1e 0x162c17d83c5078e 0xa6421c49cb8a46)) (q (w 0xbec1b0836b0a0a 0xa6629984890756 0x15ca340c68105e5 0x13c414c8a2d8b1e) (w 0x27f214cc6ab0912 0x11242b9822b0452 0x12c425e84f30b1e 0xe6c283807505fa))) (q (q (w 0x1f6435585330912 0x27f61c384f11396 0x1004514827f0e95 0xd9c1b789fd07ee) (w 0x1f2417d87cb0f8e 0x10bc1d683ab0846 0x1f4c278829908c2 0x15042fb85c68533)) (q (w 0x12cc01383188bef 0x137c25849fd8962 0xdbc03a87c6945f 0x1f2437782fb06ce) (w 0xe6c28383ad0756 0x28bc17e87d309e2 0x1aac24485330532 0x134c2da40758f96)))) (q (q (q (w 0x13c444e80748533 0x1f5c4e58a1680eb 0x1d6278807513da 0x27d2278c58b0ba1) (w 0x176a355c00b0192 0x1af435f8723122e 0x28341c383f708fa 0x10d421f87c7122e)) (q (w 0x1f2c3e982fb068e 0x227613b87c28e47 0x280a391c46f0e45 0xbec1a3843508ae) (w 0x23cc27849cb8f96 0x4425349ed8fb2 0x1b0c31d848713ae 0xfe417986850d72))) (q (q (w 0x1a6423e837907fa 0x1c2c37886bb0d92 0x1c6438f87210e36 0x118c3e687a90f8a) (w 0x15d238cc387060a 0x12824ebc58f042e 0xcc1a24a1788fe 0x1c3c0f983790d1a)) (q (w 0xbcc378867d0d32 0x176c1fe83f90e42 0x1f343e2838713fe 0xc143e989e509c2) (w 0x884510467d8f9e 0x954155889c8d1b 0x3ac2b7815f0522 0x19c4364843b094e)))))) (q (q (q (q (q (w 0x1c6433d870b087e 0x1f042ed87250e3e 0xc1433e87bf0d1a 0x1f1c3c5847f031e) (w 0xd1c3e584fd0a02 0xbec1a784e10aba 0x1f4c4f287230f92 0x177423087cf00ea)) (q (w 0x15be03a89ed1396 0xc04338c68505e5 0x11fc31884a10d72 0x160c0c4857102ba) (w 0x22242d685470af6 0x1afc38686cd0de6 0x13cc23e85150d7a 0xc061c384bf0bd2))) (q (q (w 0x10fc33dc3470869 0x245c50683f70602 0x1ea43e287cb0f8e 0xbec1a787cf0f9a) (w 0x19f62b787d70fa6 0x1f1c47386ef0601 0xd1c21a843f0f96 0x1f343d487c50cfa)) (q (w 0x1f4c17d834f0f9e 0x257233ec56f0fae 0x1c1c23e8889087e 0x25a2342c5e90d76) (w 0xbec33e87d9068e 0x101c0dc851a8cfb 0x1a142a085470816 0x17a43e687c50dd2)))) (q (q (q (w 0x11f2342c7d9097e 0x1c6c35d86850b86 0x128445f887b0d8e 0x1bbc23f8305070e) (w 0xd1c3e584fd0f8e 0x11842ee846f0f92 0x1f5c2f484bf0cfa 0x1d427087d30ade)) (q (w 0x15be17d834f0f9e 0x134233ec3950aad 0x1a1625084a7030e 0x10341f880c90e95) (w 0x22342ed468d87ee 0x1afe0a1878a8d7b 0x15d4364c2290ba5 0x1c842ed46f38b16))) (q (q (w 0x1c3650f85508e17 0x1c661ca81410e59 0x1e2c18285e50e1a 0x11bc3e487cb0f8e) (w 0x1bcc3ec85df08c2 0x14b41a384fd08fe 0x1c3629685de8de7 0x13743e587190f15)) (q (w 0xbec2b7852d0de6 0x1cb22b7c7cf00ea 0x50c0a087c30402 0x1c6620c85b88de7) (w 0x13ec4d183cd0869 0x40c21e471f8a5a 0x1c8e059878a8e43 0x177a446c8ed0bb5))))) (q (q (q (q (w 0x15bc2c685710e3e 0x285436487d88e3f 0x27ea44ec58d0aea 0x30412348ed8832) (w 0x23b450f85b492bb 0x1f2c3e3878b060a 0x118444e846f0f92 0x16342b8847f0e3e)) (q (w 0x1c7e2b787cf00ea 0x2222365c6cb0f9d 0x1c72445c1f31116 0x16ac1ef825d015e) (w 0x1c6c37887070d5e 0xdf41ba86950d32 0x222c3e9852d09ba 0x28343e486ef060a))) (q (q (w 0x1d421a833d0f8e 0x15ec3e7871f0fae 0x15bc1e883d3079e 0x283447343d18f96) (w 0xf462b783cf07a2 0x10d21e9c51309e5 0xf342b885df09f6 0x11f226ec3d10ade)) (q (w 0x10fc3e586ef070e 0x1b1c38d86bb086a 0x1f2425f83050942 0x13ec3e38a0d0fa6) (w 0x1c7c3eb87cf0a5a 0x13741e8857108fe 0x1f6422885d087a3 0x245c1e885de88a3)))) (q (q (q (w 0x1376446828e87a3 0x12fc180838707a5 0x22fc2e1887a8603 0x1f2a180c3050602) (w 0xc0422843d38bd6 0x1f343d487c50fa6 0x1f3c2b8847f07a6 0x11462e887d88603)) (q (w 0xc043c586f3124d 0x1f5c3e387cb0dde 0xf443e485dd08c2 0x15bc38f87d707a6) (w 0x11bc2b7859300ea 0x1c7c3eb83d307a2 0xf4615c829c8603 0x7ca1e9c43f08f9))) (q (q (w 0x26c00544fb860a 0xc0651183008adf 0x154234ac34705f5 0x8c12a469989a6) (w 0x9dc2dc46c784ae 0x1c6e237898c8de3 0x133238ec5e91111 0x125c2c344cd8926)) (q (w 0xc3e173830e8b0f 0xd0a1a2c2e90689 0x55c0cf434385d2 0x133e24984ce833f) (w 0x1622268c49309a1 0x125c2c24589892e 0x8460ac82108b0b 0x5ba107c159041d)))))))) (q (q (q (q (q (q (q (w 0x125428e416f82aa 0x146624a85188a3b 0xe821d1c2eb0745 0x5540b943a185d6) (w 0x5c60aa817082e7 0x1212186c2e70619 0x56c241448582b6 0x121e0ad84868907)) (q (w 0x22f238fc5eb1285 0x564329487b8bd2 0xb6616c887c8ca7 0x13ca43ec157127d) (w 0x180400144f38bde 0x180e30180028c03 0xa2fcc5f90005 0x17f400145fb8bf6))) (q (q (w 0x17f6314815c8007 0x572314c62b02b9 0x18bc0ae462b8c5a 0x576318815c8c5b) (w 0xbca317c67f05e5 0x1c942ed42f38d06 0x18c638786c08bb7 0x18d230bc70f0c2d)) (q (w 0x1c3c31e46358e1e 0x17e638885f88c7b 0x18ba314c7110c51 0x1c142fd462f8e22) (w 0x18ae382862a8bf7 0x18e233fc7050d01 0x1b9c00146398dce 0x18b6373862c8007)))) (q (q (q (w 0x1872179c6e705e5 0x1ae4313461d8d72 0x1a0635c868a8c4f 0x1a9a341c6b90d21) (w 0x1ae4300468b8d72 0x19c635c86708c03 0x180a339c6750ce5 0xbb424246038cea)) (q (w 0x120e1768482890b 0x1212243c2ed090d 0x124424144858922 0x121e24884868907) (w 0x22ea2a7c3670a9d 0x11ac4ff46758bce 0x100c1fd86708d23 0x1ae600c817e8d4f))) (q (q (w 0x2382360c36b0aad 0x131c47043238646 0x1240d646e7898a 0x1c3e30786768e0b) (w 0x15e2388c6ad0a89 0x177a392c5730792 0x1b7438548898a5e 0x222e3e887d313a2)) (q (w 0xa62446c2b10c09 0x180c354489d8b1a 0x22f613d82de9177 0x95245fc19511c1) (w 0x2732473c5b7095a 0x142438848ed89a6 0x3ac1cd84368e23 0x250e38985ca927f))))) (q (q (q (q (w 0x261a4b4c25d05bd 0x141c27e498d8a0e 0x272e16085d49347 0xf724e6ca2f0f9d) (w 0x6dc47049e5816a 0x15142e484c90996 0x27b637487130a82 0x22b24ffc01f0015)) (q (w 0x19c436a48ad840a 0x287e30186d6942b 0x6ec28c86710dc5 0x18a436984cc8dc7) (w 0x28c604c800a9443 0x2732519c3f11422 0x2a4e6c2fd060a 0x10d421b80990096))) (q (q (w 0xe9451ac3f11422 0x28e6066800a946f 0x144c470496b92d6 0x1ab42a048e18a2a) (w 0x28f628485409477 0x10e251fc5270ba1 0xcf421a4a4181d6 0xf841ba839b1487)) (q (w 0x238c45388e90d36 0x291e2bd85b8948b 0x11422fbc57b0bed 0xfd2228c57b0afa) (w 0x52c3e14a498042 0x174c22e876b058a 0x2732525c5250ba2 0xc143e784890a66)))) (q (q (q (w 0x2736180839b07b6 0x24ea187c013061d 0xe1c35e4a4d80ca 0x29460c684cc949f) (w 0xbea529c88f0b4e 0x175c52ac45b08ba 0x1f0c16282e094af 0x29662a386bf03be)) (q (w 0x1b9252dc387097e 0x53c3a54a5d8c0a 0x151c0c485a894bf 0x19c40ae8a618996) (w 0x101c2e385150a26 0x221447a86090816 0x238c500870b149e 0x171a531c3870afa))) (q (q (w 0x12f45094a658a12 0x1bcc3e1855305ca 0x22f43e14a138286 0x1b8428c4a678d7e) (w 0x14bc26a84b08dc3 0x8b414e4a698622 0x29b6513878a94d7 0xb82537c0cf02f9)) (q (w 0x1dac1638a718402 0x5340a387c30e5a 0xc442584a73829e 0x29de2448a6894eb) (w 0x29e619683290aa1 0x29ee2ab83330aa5 0xdd253ec68b0d85 0x1c22187c377061e)))))) (q (q (q (q (q (w 0x1afc3e147098a66 0xf7c007837a8d7f 0x1bcc3c54a7f860e 0x2a0e24484fc9503) (w 0xb1c1724a858a66 0x2a262c88572950f 0x180a391c7230e95 0xde41ba8033001e)) (q (w 0x2a3617e84b09517 0xf6c1ef808f0745 0x2a4616288bc951f 0x29cc3a5814b0f86) (w 0xf7c1cf8a8a9527 0x1adc33f82ff07b6 0x1e2a35bc44f0d6a 0x2a2c3544a958256))) (q (q (w 0xf6c1ef808f0746 0x2a661c182ff152f 0x1b4c471888514a5 0xc7417946d38c5e) (w 0x2a3c1cd86a50602 0x1f543e287cd07b6 0xbec1d5830094a7 0x169c52885aa9537)) (q (w 0x14bc540855294a3 0x15140db85c89503 0x1324338815d0a2a 0x22142be8a610b4e) (w 0x182450088f511c6 0x170c2d34a9d8e16 0xbf43844a9f8a82 0x1f3454e87d514a6)))) (q (q (q (w 0x238c47487a90f8a 0x15f44f64aa18f9e 0x13ac0d8815c93db 0x14242a289ed090a) (w 0x1f143e68aa10fa2 0x28044ba860f0f52 0x1b0c3e9870b0c12 0x132c2648671097e)) (q (w 0x11142208a9f097a 0x238c44287c50f9a 0x1f4c1c3870b0c12 0x2a7e16282de93db) (w 0x1f0a550c14b0f86 0x15140ef82d5150e 0x1adc551c35b150f 0x1f3412e8aa10ed6))) (q (q (w 0x1f641c387a90f8a 0x1f0c13d874a954b 0x2a9e0a581471542 0x1ea43e287cd0d6e) (w 0xb242ea46b78fb2 0x111c3b5857b1553 0x2a9444786b7087e 0x182434d88e311d2)) (q (w 0x1f641c388a70e16 0x974073874a888f 0xf742d680af01ba 0xe6c25e8339066a) (w 0xbf44e689cf0962 0x111c3ea8a970912 0x23a43d487c50a66 0x229c34d88e3110a))))) (q (q (q (q (w 0x29b44f687d3070e 0x3763eb87c90dde 0x13a454a855f07b9 0x1adc1ad835306ee) (w 0x238c4748aa5111e 0x182434d8a0112ea 0x111e1c388a70e16 0x113e33f86b5089d)) (q (w 0x1ad6550876b1546 0x1f643e287cd04ba 0x19c438085868d6f 0x15c24e6c7c50f9a) (w 0x2a5423f83dd0736 0xd6c1a9837709d2 0x1adc447857b139a 0x1f4422387d51532))) (q (q (w 0x1ea43e287cf01ba 0x28044ba88e311d2 0x229c38586090d36 0x29b44f687d3070e) (w 0x3763eb87c90dde 0x1b2c1ed855f152d 0x37424c83050e3a 0x1f243eb87a90f8a)) (q (w 0x221447483870dde 0x1f4c453869b11c6 0x27e435f40dd94da 0xf0c3b5888f04ba) (w 0x27b43ec80dd0886 0x1f5c3e486ef14da 0x159c04a83a081bb 0x29dc18043a18ad2)))) (q (q (q (w 0x10445194447875a 0x10d421b834b068e 0xd1c27e46b788de 0x264c25c46bf8a42) (w 0xd2c07c800b062e 0x1b2e2378435086e 0x11b24c9c51f12e5 0x14bc54086cb0a42)) (q (w 0x10e41d788d688db 0xc5c365c46f086a 0xcf4236848f0962 0xe0c25e832106ea) (w 0x15f436985a7063a 0x22143e287cd0aba 0x14e4453869b11c6 0xfd2236c52f0932))) (q (q (w 0x108418b88d7819a 0xd2407c8a330016 0x10d421b82f505f2 0x1f541d684471332) (w 0x11bc21f87d708da 0x1dac220844501ba 0x80417144478892 0xdd4019834488db)) (q (w 0x126c24089cd86f2 0x1a3c35184750742 0x169c262867f0c46 0x1be43e287cd0afa) (w 0x229c34d88e3110a 0x1fa4e7c441088a 0x235c3a5436386c6 0x11d41ba813d05fa))))))) (q (q (q (q (q (q (w 0x12c07c878b0016 0xeb421a8437067a 0x11243b5846f087e 0xe1c4e786d291af) (w 0x11143e287cd0706 0x1f3a369c57d0882 0xf543eb8447139e 0x229c34d88d70faa)) (q (w 0x2a743e9444781ba 0x235c3ea86d3088e 0x1f143e684450882 0x3741ea87d70f52) (w 0x113a223c8a70d36 0x13a42bf833f1526 0x29a43e784810ace 0xe6c1d282fb063a))) (q (q (w 0x14943e8848f1332 0x1f344b985070a3e 0x11bc21f87d70f8a 0x25d447186f901ba) (w 0x157422387d91402 0x97426486b48aff 0x1f143e6888f0b4e 0x1c2c30488e3110a)) (q (w 0x1a0418746b58fb2 0x1f0c0f7815d097e 0x1dac22782c706a6 0x151426584c9154e) (w 0x11442ea85070a82 0x1f143e686b50af6 0x182434d843f0f52 0x229c1c387d90e16)))) (q (q (q (w 0x9742838a86861f 0x110c4a089730ed6 0x15fc3e98387061e 0x3741ea843f0fae) (w 0x1c2c30488e3110a 0x2302187c4470fb2 0x3344fa44438a5a 0xbf41fa84478d56)) (q (w 0xcf4025847506ea 0x1f541d68435086e 0x10fc453869b061e 0x22ba06ec0dd08de) (w 0xd2c17d800b0622 0xbea187c46f068e 0x25cc247852514d2 0xbf41f944519326))) (q (q (w 0x37623980dc8aff 0x1a0623783ad1469 0x293c355ca6d0fa5 0x116450146b581ba) (w 0x230630286d68da7 0x117a4a0c3471535 0x1d2a22fc71b01fa 0x172c152840d14ce)) (q (w 0x1f5450088f50afa 0xbd417b845e939f 0x117e1d683010696 0x172c28382a51425) (w 0x238c442878b0b8e 0x27b62978a0111ea 0x168c2ba8205141d 0x122c50e49f58af6))))) (q (q (q (q (w 0x117c4fa89ed1407 0x2bc067800b0f7e 0x1a0434683f11422 0x3742e089cf075a) (w 0x1d2c377846f07ee 0x273e3eb86b5081a 0x22bc1f98a6f0971 0x23cc22a831109aa)) (q (w 0x27b6296846f1326 0x10dc2eb82970351 0x29e44b583ee93eb 0xfbe23789f511e6) (w 0xd2c1f7842912e5 0x123427e84ff068e 0xfbe296851f13da 0x29a44798a3708a1))) (q (q (w 0x25445d442988de 0x5b42b385690742 0x1284253802d0b42 0x33c17e800b0f7e) (w 0x1a341f883ed1422 0xffc1fb87a90f8a 0x10343a5846f080e 0xcfc28884e888a3)) (q (w 0x180c2fa86870bfa 0x2c1058165005a 0xfcc06780cd0f7e 0x128425182fd0612) (w 0xebc2b3856d0b42 0x1f143e684510736 0x101c20583f70f52 0x1204206874b08de)))) (q (q (q (w 0x1be44ba84290f9e 0x123c4718a011322 0xfdc3ea83ef0fa2 0x1ad4206874b0dde) (w 0xc264e787d90fae 0x1f6418486d30d01 0x1ad437783f7139e 0x1adc18888f28613)) (q (w 0x29d21f7c46f07da 0x148c2a082fb097a 0x10a629984fd0a0e 0x11fc2b385a114b1) (w 0xebc1d2830f0852 0x1d2c1fb83ef0736 0x1bbc3ea87d7081a 0xe9652d87ce861f))) (q (q (w 0x1f3453187d9061e 0x1f5c35a87a90f8a 0x1c2c30488e30df2 0xc243e9838701ba) (w 0x15f4532430f8faa 0x7cc4798a4287df 0x11bc1f682fd0622 0x116402881208853)) (q (w 0x1dac39681030576 0x4dc0a087c10f86 0x1efc3c582090286 0x1daa228c0cf088e) (w 0x23cc19e86cb154e 0xbf418b831103e6 0x283c2d1856a8a23 0x2bc06784510f7e)))))) (q (q (q (q (q (w 0x10a41cd851107e6 0x1d2c377846f07ee 0x238c37c86b5081a 0xfbc3ec88a70d36) (w 0x23d43ea830f0fa2 0x37418487d31402 0xfbc3ec83a50fae 0x1f5c3ea830f0fa2)) (q (w 0x1c2c3048a0111ea 0x37618487d301ba 0xcf43b580fd0e35 0xbf43c581f3026e) (w 0xeb41f883ed088e 0x1f4c453869b01ba 0x1bbc23783f70612 0x33c4e040dd8d6a))) (q (q (w 0xc3e29985de8613 0x2a0c03a82f50a55 0xcb425943a58a66 0x3fc14e44298976) (w 0x144602f893a88a3 0x168e1518229053d 0x69c346c0fb053d 0x1ade05380a48d6b)) (q (w 0x1b4e21c80a10769 0x2392377c4bd1519 0x1f0621b857501d6 0xa7245dc39b07b5) (w 0x1c243e748e58e0a 0x99c0f882d692d7 0x17342e5858311c2 0xb7c11a80e89383)))) (q (q (q (w 0x273e2898540846b 0xe6c2b549ed8702 0xd3421c49f5840a 0x26641da80090142) (w 0x28ce2bd888e9427 0x1f2a51ac22104a9 0x77c49a40dd81ba 0x28de0c7828c926b)) (q (w 0x290e22b845305f5 0x296627e836b0a55 0x296e12e857b0b6d 0x298e4e689830c45) (w 0x13ec1fe830506a6 0x133a532c3bf070e 0x9c0be4a67942a 0x29be29285d0804f))) (q (q (w 0x10e41cd833d12d9 0x9c258496d886e 0x89c12c40278966 0x14bc4764a7584b6) (w 0xdf41c387d311db 0x29e6140874a94ef 0x2a061cf80b907c1 0xe741c1837f0a21)) (q (w 0x2a041ed837506f6 0xbea288c30514fe 0xde2207c413081e 0x23441828a450256) (w 0x27ea522c3870e16 0x134c4cd4a7f882e 0x11041fc847c950f 0x4f453c82e2951b))))) (q (q (q (q (w 0x1c2c304854703be 0x16f414089fa94f3 0x50c3e18a79097a 0x2a1c4fdc7d3070e) (w 0x29e606e878b0f96 0x2a4e258832b13f9 0x2a5620d841905f5 0x289c3e54a9d8e96)) (q (w 0x2a8e16182de944f 0x1dac09e874b0502 0x50c52787c30892 0x29e41fb8a270fa6) (w 0x1f643c587cb01ba 0x291438687d2944f 0x29e614082e2948b 0x27ea552c74b0f86))) (q (q (w 0x1f2453f80dd0e1a 0x1e2c3e580dd148a 0x29324fdca270f9e 0x14441bd83f900be) (w 0xdfc1c183051502 0x14ac1a789cc8a23 0x19427e85fb0d1e 0x13ec1bc833d00be)) (q (w 0x2a0453687d3070e 0x177423787c9060a 0x1c2c47488d113f6 0x289c3e7848d11c6) (w 0x1f2c3ea87a90f8a 0x15624fdc4e10f16 0xd9443c4a278de6 0x2a1c5138879879a)))) (q (q (q (w 0x289e29680dd09a6 0x266a522c4d91335 0x4dc3b58a4309ae 0xac14082349337) (w 0x1cb43a587c31486 0x50409e81430ed6 0x1f4c52783f7026e 0x10fc3e580dd0e1a)) (q (w 0x293c1fb899a846b 0x10fc06e8a270fa6 0x12345368a589337 0x8d42ee84251336) (w 0x8d63c587cb13f6 0xb7a212c6d30869 0x1d2c3e182c70502 0x4dc09e81430ed6))) (q (q (w 0xa042de46d381ba 0x1d2c3e184bd1337 0x27ee09e81430a82 0x8d43c586d30f95) (w 0x1b4e22c89ee846b 0x27ee30786e913f5 0x10da513c18b14cd 0x14244fd4a4d81f2)) (q (w 0x2a1c3e9838713f7 0x2a4a536c0dd0fb2 0x37429784d314fe 0x29b63e8848f14da) (w 0x183c37489a90a89 0x50c3a587c30502 0x14241c380dd027a 0x1f643e88a6d0fa6))))))))) (q (q (q (q (q (q (q (q (w 0x1ea43e6860494db 0x11042c085c694ff 0x6c42618a7f0d0e 0x278427585410a8a) (w 0x222c1c38509067e 0x12043e287cd0fa6 0x25d430787130dd2 0x2a922c0c7d11402)) (q (w 0x160409e81430de6 0x3743ec8a6d0f9e 0x8d43c587cb0faa 0x1a6c28883749117) (w 0xb92288c3050d62 0x1d2c3e182c70502 0x4f40a186f30ed6 0xb92379c0dd026e))) (q (q (w 0xb1c14085d7131a 0x50c3b5874b0f86 0x1f4c1c38137027a 0x1f2c30786e90de6) (w 0xb9644580dd0f16 0x16da379c2c70bad 0x18ea445c59704e6 0x61c00a816f0c02)) (q (w 0x2a0434883df0682 0xc1428884a1094e 0x12043d487c50f9a 0x27ec3e9416f8d62) (w 0x1f4406e8a77150e 0x1b54342498d8fb2 0xcfc1fe83f90ce2 0x1f34182851102de)))) (q (q (q (w 0x5be24087a90f8a 0x16045228a4313dd 0x1f5406e898d0f9e 0x29dc35e45118fb2) (w 0x16061fb843f01ba 0x5bc3a584170f91 0x238c5278991027a 0xfdc2c087cf114e)) (q (w 0x1f5406e859f0a22 0xb94369843f0fa2 0x5be3c587cb046a 0x175211ac34713bd) (w 0x14462cb82e5857e 0x12322c0ca5f0f85 0x1be42b346858a66 0x1b4e24086bd91c6))) (q (q (w 0x96a36ac33d1345 0x84c14e498d843e 0xcf428149a3857a 0x1cb4100855a93bf) (w 0x2a4c1f283008e5b 0x1c2424485330656 0x27be1be855687cb 0x11bc180832d07d9)) (q (w 0x25041d249fb875a 0x142427943a589ae 0x134c24544f3870e 0x16bc27985710fa6) (w 0x13ce1fb87d1097a 0x25061b583610869 0x297e065817b04b1 0xeb42378941081d))))) (q (q (q (q (w 0xb24550876a94db 0x14242fb476b8b66 0x134c25587d30ae2 0x12f41968a0d14ee) (w 0xfb421f87d90fa2 0x23b41b282fa8957 0x10fc2e645f78622 0x2836110829c91db)) (q (w 0x5341be872d0f85 0x13cc23e814f0fa6 0x1aec34d88d7149e 0xc043a5860f114e) (w 0xeb4209841714da 0x5bc1fb87cb01ba 0x1f4c1c389cc8827 0x13f4361852d0d06))) (q (q (w 0x224c250847f090e 0xc141ed86af11a2 0xd3c1a38a850f9e 0xc0403a8a9b0736) (w 0x28f203ac55d09c2 0x22ec2b844f3870e 0x134c3e7848b060a 0x1ba435884f30fa6)) (q (w 0x1d43e8860f114e 0x37425e83350b5e 0x1f240b783f70f96 0x110454b40758826) (w 0x229c527869b0d62 0x1c8a341c387060a 0xf7c1cd83010836 0xc1449583f707b6)))) (q (q (q (w 0x5bc06e83e50f9e 0x1d603a84130f92 0x15142228a99144d 0x13cc3418a4f151a) (w 0x1ba435d83870a12 0x229c358869b0c1e 0x1d43e886ab0603 0x1f343ec84130f92)) (q (w 0x15742cf87a90f8a 0xfdc3e580dd02de 0x293c52587d280eb 0x3742c583f70f96) (w 0x2a721f2c16f00ea 0xf9452787d314e6 0x37403a83f70f96 0x1dac11785b687cb))) (q (q (w 0x1f2c1f2843f0baa 0x3740b780750b16 0xf9649583da80eb 0x93e1278a0f0f7d) (w 0x104e13e827f0b01 0xeb434089fb0955 0x117c22344ab88de 0xeb423783f10d02)) (q (w 0x111e0b787cb00ea 0x122c2bc8205049d 0x1f4428487d30bee 0x163412e85c7088e) (w 0x12ac2da85bd0af6 0x11bc1f683f1015e 0x1f2c06e8681075a 0x1c4c0b787d900ea)))))) (q (q (q (q (q (w 0x285c35f424f8c1e 0x14b43e78a9b060a 0xfb625e84d309b2 0x273418283a50f9d) (w 0x2a341fe867f0d1e 0x1f4c1c38a4f13da 0x1f143e684e107da 0x5bc3ec87cb01ba)) (q (w 0x1a6c30786e90d76 0x1f244718991114e 0x2a2a223c4bd049e 0x9e43df80bb08ee) (w 0x10041a786870e96 0xf8417d83fd07f2 0x15c41cd83ab07b6 0x1ea43e287cd0b72))) (q (q (w 0x5bc03a87cb01ba 0x117e245858f060a 0x1f4c26984d90f9e 0x12f422387d109e6) (w 0x1f643e5816f01ba 0x1ac434d860f0dd2 0x93e12787c9114e 0x111e17e830512d5)) (q (w 0x1f2c06e84130b79 0x1a0a127c24f00ea 0x1f441d287cf14ca 0x1f143e6853909e6) (w 0x1f643e5855d0f52 0x229c34d860f0dd2 0x93c21f86810f92 0x12f403a816f01ba)))) (q (q (q (w 0x26441f6845e874b 0x1f2426987cf11c6 0x1ac4127843f0d02 0x5bc03a88a70d36) (w 0x3741d287d309b2 0x1a3c1fe867e874b 0x138422389cd14a6 0xfb62ae87c50f9a)) (q (w 0x1724223c1b70c09 0x1a1c0c585b50af6 0x142418083270a8a 0xe1c1f687d109e6) (w 0x167c3d487c50f9a 0x183c38986e90aba 0x110445386b10d36 0x1f243e587d9088a))) (q (q (w 0x374127843f0d02 0x1aac1d2807502de 0x8bc2e9424f8f96 0x16e420987ca8603) (w 0x5bc03a824f0b16 0x88450d407581ba 0x5be29082fa81bb 0x16e2127c2ef0619)) (q (w 0x18a4327430d8b32 0xbea0fbc1f7074b 0x10044f243ed8b2a 0x16f413c80268827) (w 0x8b411b829c88bf 0x160652184388957 0x2922ecc22d0bb1 0x15f42e540a98152))))) (q (q (q (q (w 0x7bc0f886048bef 0x131c0b284a28c9f 0x1a062b182468cff 0x1612341c27705bd) (w 0x11f2355c6710e02 0xaec45e472386fa 0x1d2e12f815c8e5b 0x15c23b5c58d0ae1)) (q (w 0xbe420e47a98756 0x8dc16f47bf85ea 0x1774269845e8f8b 0x6760ce84ee8f93) (w 0x28ba3e6c3b31499 0x169a3e7c4b1066a 0x14944b947d18e0e 0x235e161811a9177))) (q (q (w 0x1f1a495c20504a9 0xdac2e9407580ea 0xcd42d782fb058a 0x14941f647c7879a) (w 0x136416285d70baa 0x9f42cb85be87db 0xb142cb85d28b7f 0x153413e82dc92d7)) (q (w 0x16fe2df82c512d6 0x16da4b5c2c505b9 0x16d24f2c27d0b2e 0x17524fdc5d110f2) (w 0x16442e94a178b22 0x28be3068290944f 0x154251ec6630491 0x27922a8c2fb06d6)))) (q (q (q (w 0x1f1c4f243ed87da 0x1f5c2f987c307da 0x1f642f787d30bd6 0xfb63e580750bca) (w 0x1f5c3e985bf0fb1 0x17ac2f785e50f86 0xfb403a87cb0be6 0x16fe19a84de80eb)) (q (w 0x16a23e3c58311c1 0x27400547d391f6 0x69428047d78046 0x27960d0829e8fb3) (w 0x1412525c1430f19 0x1c3c33a4a4d8912 0x294e15785cc8e1f 0x299626484cb11c1))) (q (q (w 0x180a536c0910ca5 0x17f2539c0ef01e2 0x57253bc1e103ca 0xa7a53fc1e103ca) (w 0x73c0be4a9981fe 0xf142b841cf803e 0x1bc0ed4a9b879e 0x2a860d2804e953b)) (q (w 0x1752552c4891535 0x6bc0ee4aa78452 0x10e405084349557 0x27be28389ee955b) (w 0x1f92557c3c5086d 0x22f2558c78d027a 0x3dc08f4ab38586 0x14ac5414ab58582))))))) (q (q (q (q (q (q (w 0x2ae619a82fa956f 0x12242998aa51526 0x2af610d8a2c9577 0xa6a55fc5a10b8d) (w 0x1d9a560c29f013e 0x23cc21b41498292 0x263c0cc88a29587 0x2b1628785c89147)) (q (w 0xfd41f8832b0635 0xeb42bc431b875e 0x2b261d68a1c958f 0x962565c1a10b45) (w 0x5f425d4acd82ee 0x2b4615b829e959f 0x29d2569c1a90a09 0x58c49e4ad582fe))) (q (q (w 0x18f42fe4ad782d6 0x2b664a3856a8c7b 0x91256dc64b0389 0x124449e4add8412) (w 0xcf427742ed85da 0x2b862968ad295bf 0x12ea2bfc3f70afd 0xfca571c01f0042)) (q (w 0x116421c4ae58622 0xed41e3843895cf 0x57c49547218e42 0x18340e2828d1257) (w 0xf1c1da4ae98c96 0x2bae0b48846878f 0x2bb617d83ab1585 0x5ba4ecc37d13b1)))) (q (q (q (w 0x14242e44aef9262 0x2bce240856895e3 0x2ae61138ab90b6d 0x16da364c5230d91) (w 0x1b2455c4af5844e 0x27a454d858b0ae6 0x1412364c58b0ae6 0x1e8257bc4ff06c2)) (q (w 0x212c57cc781026e 0x16c034872a95f7 0x1e5402c873495fb 0x245c03a405995fa) (w 0x245e18283788e6b 0x136a57ec38b0a8d 0x2bac3f24aff866a 0x2c0606083dc95d7))) (q (q (w 0x20443c881410e65 0xfb64a783ec9607 0x253e2b98aff15e9 0x6a400289bd159d) (w 0x1e54076877495eb 0x3b43c04b058fee 0x1de2583c8030f42 0x37a584c79901da)) (q (w 0x5e425d80250036 0x8ac57a81a50016 0xbd42d9841f0436 0x10b455b85051526) (w 0x1b24187853307c6 0x2a6c2b985710146 0x1afc55c43e3929e 0x15cc54d83e30a5a))))) (q (q (q (q (w 0xdda1f1c57313d2 0x7ac40645b3870e 0x253e2a08543070e 0x27ca4f4c14b0ecd) (w 0x25f42ed49f38bde 0x1e4254dc2ab12fb 0x206a55cc80d00d2 0x60257ac73f03f6)) (q (w 0x7560ec81d50a6e 0x7640eb804313fd 0x2c2e14f8ac113ff 0x15ca586c10113fd) (w 0x14c40eb4b0f8466 0x2c4e1b385289623 0xc6258ac5530ab2 0x122425d4b178852))) (q (q (w 0x2054182880e9633 0x2c76117829a9637 0x2c7258fc2fd0975 0x26c42b94b1d844e) (w 0x2c8e28f85529643 0x1814592c6c50909 0x10f41af834c964f 0x2cae0ba825a9653)) (q (w 0x218a596c5330971 0x14bc2454b2f8afa 0x162c2e94b318a5a 0x2cd618287e09667) (w 0x149a59bc2b705bd 0x174c0d18b3986d6 0x2cee1198b1d0baa 0x1e7a59ec1a30a09)))) (q (q (q (w 0x2ce42ea4b3f8a12 0x2cec16f4b418ba6 0x284406a4b3b856e 0x5e40ed40d587e2) (w 0x1b40054b4395c6 0x152c1cc4b4580de 0x76a1b3c3670666 0x175a1ccc01d0046)) (q (w 0x2bfc2dc454b91e6 0xd5c1914b478b6e 0x171c2a081b70312 0xc8e2f185430b92) (w 0x2d261a580fd0871 0xa725a5c4670c1d 0x8b411b89db0092 0x2d3e02281ae969b))) (q (q (w 0x12fc2a14b5183b6 0x2d5601580e096a7 0xb725abc2c11531 0x14bc4bf4b598576) (w 0x134c297855292ff 0x1d1c0a7879096b7 0x2d7e0a7874696bb 0x16d25b0c14f0f31)) (q (w 0x23cc2ea45b58b2e 0x13642cb822f16c7 0x2d9e28f85d296cb 0x165c2da8b650b71) (w 0x1d9c0a287908b6b 0x1d1c2ea82c9058a 0x16bc2e88525152a 0x16be2da84d911e6)))))) (q (q (q (q (q (w 0x1d1c13e8b610f21 0x16bc2cb85b704fe 0x5460a887988b5f 0x177a0a6c14d0e8d) (w 0xe5c17d4427884e 0x2d8607f84368b6b 0x28ee2f185091475 0x2443008657041d)) (q (w 0x71c14682910022 0x19dc320866b038a 0xa42107c19905ae 0x190433581c7005e) (w 0x66416b820f0cee 0x19ae0cc84ea841f 0x2d9619a832b0e11 0xbec502c3ab1409))) (q (q (w 0x2c18a834716d3 0x8760268489043a 0xec618b83b10015 0x1a5418a83b30015) (w 0x13410e85790e4a 0xd2c005421d8912 0xc5450e86958766 0x87457b8b690912)) (q (w 0x287210ec4890a66 0x137a1d8c4890762 0x27f450282fb0d7e 0xec25b4c4890a66) (w 0x14145b4871b0092 0xec62448533043a 0x71402c81df0101 0x178438540818396)))) (q (q (q (w 0x85c2b985910f4e 0x1e2c0408887004e 0x1e944ab81a5007e 0xca410e8505031e) (w 0xc44414832f065a 0x14cc1d8842902be 0xecc50e403f8912 0xec418a803f0016)) (q (w 0x2062c7803f8912 0x8762b9821707c5 0xfe01f80810912 0xbea040c4890d91) (w 0x2ada18ac52109aa 0x164418a84df05ea 0x15cc392858f065b 0x6945428acf042e))) (q (q (w 0x12242998005009a 0x2a1d8c03f0e12 0x15cc0d480a302f2 0x1c962c78abd0ae2) (w 0x86c00581790351 0x28e2b885730146 0x1c9405185930659 0x122429984bb09f2)) (q (w 0xcb61d8803f0e12 0x2a0c0d484330539 0x8b450e8237065a 0xfc25d83b10146) (w 0x1a52051c4890a66 0x287405183b182f2 0x2a0c01f84890976 0x161a051c533065a))))) (q (q (q (q (w 0x78c30284090e06 0x150c43d85ad0b52 0x197c32c86090e0e 0x3943a38265048a) (w 0x1e240de8acf0046 0x17a425d815f0f36 0xec43c540e58f1a 0x85c113822b01ca)) (q (w 0x16442b88573040a 0x1e8426f87cf0672 0x1704040851f0f4a 0x1c2425d84bd0aba) (w 0x13fc2838505007e 0x39629984890146 0x394196caf70a55 0x14cc24480a309fe))) (q (q (w 0x394502831481cb 0x28c27f803f0e12 0x1e9201fc5330912 0x28e1fb83ff0b7a) (w 0x243442885eb10e5 0x26ec46f881081cb 0x120444a870a8763 0x14ae13b85bc8813)) (q (w 0x164e1ff84050eb1 0x164c3b18401109d 0x20ec20687568b27 0x1c9620687468d2b) (w 0x164e2c986951081 0x150234ac22d04a9 0x1140eb47cf8dd2 0x20a629a85de808b)))) (q (q (q (w 0x152022c04503b5 0x4942eb803d06de 0xfc3d1403d823e 0x16dc1e78aee86df) (w 0x15ba44ac5bd162a 0x237e14e829f0342 0x1c2a486c5370bbd 0x26ee2f7895791a2)) (q (w 0xd144438039038d 0x2a3431189830e16 0x124c289889105d2 0x1ab42f785470a8a) (w 0x26ec1bb837905fe 0x22461c385ef08ca 0x124c17382ff14cd 0x26ee14089f085cf))) (q (q (w 0x54645b81510e55 0x224244bc8970e39 0x151245bc3870e22 0x293c374843f12f6) (w 0x4924bdc3870c1e 0xe243f04a059486 0x16662cc82fa94cf 0x3a2541c0af01cd)) (q (w 0x166c17d4a858156 0x2a5413f8a8495df 0x1afe29686be96d3 0x2c0a34cc52f0d31) (w 0x178c4c74b0382a2 0x17de2f085f6931f 0x2c024c5c5e31315 0x14b45914b0188d6)))))))) (q (q (q (q (q (q (q (w 0x2cae0698b2a9647 0x2a02546c4631519 0x56c176446b88d6 0x1aae24b86aa85db) (w 0xb9a279c5ef09e5 0x17a444b42e7860a 0x27262f089c8912f 0x2982527c5ef149d)) (q (w 0x12544704a618bd2 0x29962498a6491c3 0x253a3e3c4950f8d 0x55456b494f8bde) (w 0x1b9e24986e69503 0x25ea45bc5e3116d 0x17bc4f0497b88ca 0x2a362f28a8c93c3))) (q (q (w 0x104a4f6c5e313d9 0x11942d9441388c6 0xfbe2f483ee8b67 0x293a55bc533156d) (w 0x179c54d446588ca 0x228e2f188a2949f 0x25ea45bc463116d 0x16c1bc497b8bde)) (q (w 0x118e23183050712 0x2a6e42881370f0d 0x29d2524c01d1491 0x1c0824ad782ea) (w 0x14dc48d4105800a 0x2dae24084a29237 0xb725a8cb5103ad 0xc142524b6d84de)))) (q (q (q (w 0x2dc6114825696df 0x2dce2988177124d 0x2d1a5bac3050f29 0x1244ff4b7782ee) (w 0x12cc21484de93ff 0x12f417e891889bf 0x2dee1c3879496f3 0x2df642f84bf10e5)) (q (w 0x6a25bfc387108d 0x6a627f84fd009a 0x12c2267c8c1099d 0x12bc2b948c1891e) (w 0x2e0611b85b6895f 0x2e0e2db822d04ad 0x12f425f85b70f49 0x2e1e10b848e970b))) (q (q (w 0x21ba196c32d09fd 0x21925c4c85b097e 0x12ea5c5c857097e 0x15f44214b17962e) (w 0x26414e4b8d907e 0xadc472892c971f 0x2e460678256925b 0x21a25c9c221161d)) (q (w 0xb725cac86d0afa 0x12fc2d441cd839a 0x7d61d281f4972f 0xe960d185351615) (w 0x2a62585c1790919 0xeb45084a998572 0x2e6623787e29423 0x24b25cdc0ff0871))))) (q (q (q (q (w 0x1ac41f0492d8426 0x17e430980c4973b 0x14c40ff81d88c27 0x2e8610982a2973f) (w 0x140a5d1c06f03b9 0x1a1619e85010d0a 0x95a5d2c0990545 0x2e9e1108a350046)) (q (w 0x8c5d4c21304ad 0x2eb632786869757 0x26525d7c3990015 0x2ec61f883f50656) (w 0xf34210c32b0841 0x263a5d9c3f107ea 0xcc42de4bb58716 0x5d40ee4bb78666))) (q (q (w 0x2eee10f829a9773 0x10f25dec6e90a85 0x34412b4bbf867a 0x2f0e0bb82549783) (w 0x2f162f087150bed 0x2f143d24bc788ce 0x2a5e1828a969793 0x1e7a4a1c60f1285)) (q (w 0x262a5e5c7a3007e 0x100c2d347158e2a 0x2f362f088e114ca 0xa725e7c209048d) (w 0x13438d4bd1857e 0x17745a14bd38092 0x20bc0b487e09687 0x2f5e10a825497ab)))) (q (q (q (w 0x7125ecc4d3004d 0x22c237bc5690dee 0x162c2db4bdb8c96 0x2f7e1ca82fa97bb) (w 0x5a433589770489 0x9a4bbc2090902 0xaec14d4be18a5e 0xd541de8a1497c7)) (q (w 0x15a4190818b09a2 0x128c25384ef0ada 0x12040cc8977038a 0x197c36e8893110e) (w 0x824122865b128e 0x134c5f0465b82d2 0x285613e8a9e92ef 0x2f9606080b10ead))) (q (q (w 0x1400f81af03b1 0x1d3405987e297cf 0x4f439b40b397ca 0x23541bb47e38272) (w 0xcf427648d5838e 0x81450d4be58a0e 0x2b6e56d85da97d3 0x12ca5f5c0930ad9)) (q (w 0x2ec421b4bed8a5e 0xd7e23783ad06be 0xdea5d8c5e30e15 0x9225f7c30500d2) (w 0x97416d4bf18182 0x2fd609a879897e7 0x20aa5fbc13b0f31 0x2fee3cc8bf980d2)))))) (q (q (q (q (q (w 0x2fbc253833d13cd 0x2fe40e44bfd860a 0x2ffe103824a97f3 0x6140ae408b8116) (w 0x9dc12a4c01892e 0x28e60648a389807 0x30161d885971225 0x301e42885911099)) (q (w 0x3014604c467114d 0x2e3e5c7800a9817 0x95c0118237169a 0x3036116823304aa) (w 0x302a607c58f1099 0x302e119823705be 0x21242e48507120d 0x4bc0c781990512))) (q (q (w 0x1c4c3cc80690396 0x3942ed860f0c96 0x15ec233859110a2 0x95c057825502be) (w 0x1672608c233045a 0x1de408f845908a6 0x1a409780eb01da 0x304441584670f32)) (q (w 0x95c0578239046e 0x30464158233045a 0x301421f82ab1285 0x1de416f811f1022) (w 0x1a409780eb01da 0x8e411b857b08ce 0x21443cc89438466 0x23dc4158c110b2e)))) (q (q (q (w 0x2bc60687fb1816 0x8cc11682571436 0x23ec5074c0b8f96 0x30463f28467180a) (w 0x165c426820905be 0x1f9411982370b22 0xb7c1d84c139816 0x21444a188f7114e)) (q (w 0x8dc23387991826 0x250e3e580af0466 0x77c16e8c05114d 0x188447b8887038e) (w 0x3ac3cc8069025e 0x1fec4ed829d031e 0x8dc11684671286 0x20ac05787cb0466))) (q (q (w 0x250e11982de8c43 0x11bc41d4c13846e 0x305e1048c0e982b 0x16ac2d483270999) (w 0x2252193c84f11f6 0x165c60ccb5b09a6 0x212c42386d7064e 0x7840f581690c0a)) (q (w 0x71c0e581df0306 0x15ec2ee87b3108a 0x192c40887cb0466 0x301447188850bb6) (w 0x119c60587e51826 0x92c60b88fa864f 0x303a60bc7e50492 0x81c2418c110ad2))))) (q (q (q (q (w 0x57430286010d8a 0x20840cb81990322 0x1be42bd87b3108a 0x5a40b3816111c6) (w 0x119c2ed8663182e 0x293a607c7e5180a 0x163c428884d0412 0x301a608c4670b2e)) (q (w 0x304447d8bcf0cea 0x305c60783270382 0x119c2ed86790cc6 0x204460587e50f96) (w 0x1d62603cc13180a 0x223c1fb80e317ee 0x15ec233884f11f6 0x188460582330472))) (q (q (w 0x18866098c051022 0x574300805d0f31 0x59c0e082d70562 0x283c124820b02c2) (w 0x19e43d988451042 0x70623385db0cc6 0x12f430285150a85 0x2f6425986c51096)) (q (w 0x211c2b4847f0906 0x7140af8169047e 0x1f2c2ee87b3108a 0x18242ed864b0fca) (w 0x119c47186f90e16 0x1b941ad85188563 0xb3c30285cb0b92 0x97c15881e103d6)))) (q (q (q (w 0x183c19387130382 0x165c2c78851109a 0x63c0d684e10c42 0x301c3fd8b4d13b6) (w 0x15ec3d9884508ce 0x204460587e50f96 0x20ea0e0cc13180a 0xac623787990182)) (q (w 0x70660587e50382 0x7b64c481ed1031 0x22c43f5816910ad 0x179c38742cf8392) (w 0x1466284866a864f 0xfc2310c1fb05c1 0xe2c388470f8136 0x50c3cb47cb8bc6))) (q (q (w 0x19c24c4c80f1076 0x68c5ab4bf78882 0x273e1c689ce980f 0x302e22284410d0d) (w 0x12125fbc44517ed 0x440b94c0f8d86 0xa72608c1c5038e 0x2fdc6074c138432)) (q (w 0x5600a8170982f 0x181255fcabf08f9 0x257c2754c1b84c6 0x12ec0128b1692bf) (w 0x307e028811a983b 0x30862fe86351821 0x76228dc35b0a35 0x2b8c18c4c23834a))))))) (q (q (q (q (q (q (w 0x2a82612c4290976 0x3f41a5806d00a2 0x309e36e84ea9543 0x27ce4f986d50b65) (w 0x16da614c0f10be9 0x119c5274c2b89a6 0x1b8631586e0985b 0x2ec2617c4bd17d9)) (q (w 0x176a618c509184e 0x63c6164a2f945e 0x30d629885de9867 0x4f43bb8ab30ead) (w 0x187c0974c37826e 0x20ea61dc2911873 0x30de4c48797186e 0x17d261eca730d0d))) (q (q (w 0x227417d40bd817a 0x27541ca8397152a 0x173c53d88f2913b 0x27562c9888e8b9f) (w 0x162261fc287141d 0x18d42fe4589877a 0x310e055823a9883 0x2a52622c0ed051d)) (q (w 0x119c4ea4c4788aa 0x31262c585d493ab 0xb74625c2330ba9 0x313e2f48b96989b) (w 0x1a66283837d0d31 0x241c1f185070dd5 0x129c19084d087c7 0x22c26e46eb8946)))) (q (q (q (w 0x22e2ed8663040e 0x192c193823f0389 0x241e52785e70bb6 0x155c498836b05f5) (w 0xf8e24483e286d7 0x24c613181610489 0x293e0e5812d0495 0xa4a614c0ef1851)) (q (w 0x30a42fe4c399872 0xab40b3816118a3 0x192c4f5828d149e 0x314e2ed860d0cc6) (w 0x26ca05ec0b70179 0x6440cb816702c2 0x315e13e82de98ab 0x15b24bec19912f9))) (q (q (w 0x120c2c4c5690b12 0x17f430286310e06 0x316e0ef81c898b3 0x3176031805d0c01) (w 0xb7a62fc1910389 0x318e12e8c61854a 0x2cce5998b391891 0x1e5a59cc19118b1)) (q (w 0xf341b54c658166 0x256e23f895a86d7 0x12de596848f096d 0xa322dac3950b69) (w 0x85c50d4c678332 0x1141cc856e98d3 0xe660bb8acd04aa 0x2d1a5f4cbe912f9))))) (q (q (q (q (w 0x8cc1804c6b845a 0x195457f8bdc8603 0x312419a8a5495ff 0x2a22636c65517ba) (w 0xe5c4bf4a89842e 0x16b41e0858698df 0x297428e43c18b52 0x14761aa851c8b0f)) (q (w 0x297626a83970ab1 0x16f252bcc6f14ad 0x31be13c84d70836 0x1204500897509dd) (w 0x181436b86ea98e3 0xfdc4d0854698e7 0x8bc12a49a18dd2 0x19b41484c758452))) (q (q (w 0x2a12336c1991162 0x22542a94c7784e2 0x134c0fe8a1a8aa7 0x684346489584ee) (w 0x2e8607f8ba08d1b 0x3d62fd861901e9 0x1cba63cc1030015 0xc144a9472f94ce)) (q (w 0x31ee0d185a294cf 0x1d9a5d1c1a31745 0xd1c54a4c7d8892 0xcf40c789e698ff) (w 0xc145f781cb094e 0x178c42549e782d2 0xf3419a841e9903 0x1d1a641c5b90b6e)))) (q (q (q (w 0x32161ea80b3016a 0x321e2cb827f0b71 0x23ba644c6ad0a8d 0x9c412b48ef82d2) (w 0x5a418284089917 0x323e472829a991b 0x321a051c4bd0145 0x1752288c511188e)) (q (w 0x116416080ff14d6 0x13427c8996988f 0x265e0f58a1889f3 0x28662ee834b0a01) (w 0x29aa648c1eb1571 0xdfc49d4a6b857a 0x3256237880e9927 0x1e8264bc2131915))) (q (q (w 0x16f264cc1eb0b5e 0x147c2eb4c9b89a6 0x172c1ac86e2993b 0x86c64746e38b8e) (w 0x16e41b68a94993f 0xaf4535811f0236 0x2a1b6c0ab04fe 0x39a080c1030202)) (q (w 0x16642dc4a6b87ee 0x16665b48a950056 0xb242cc845d0ba9 0x16f2650c27f0b2e) (w 0x328e54a82fb09b2 0xbea652c0ab0239 0x9e42cc4ca7815a 0x114c056811c9953)))))) (q (q (q (q (q (w 0x32b605580de9957 0xce450d825101cd 0x16e42ca82fb18de 0x32be13c8a950b7a) (w 0xf2658ca95190d 0x116465080ab0592 0x32ce4a88864807b 0x9e45c8822d0b71)) (q (w 0x2ac0714cb5882e 0x32e619286aa996f 0x213c65dc0ff06d9 0x32f60a181350ef2) (w 0x283c10282bd0539 0x1f9447d80c101fe 0x20ec65e85ed0b3e 0x17b60a181350ef2))) (q (q (w 0x268a65ec2711435 0x1de42f689a381fe 0x39a2f6c143026a 0x19741254cbf8046) (w 0x31743a582488cbb 0x6441038c55025e 0x28bc26e88f70cc6 0xaac2f388a70bb6)) (q (w 0x6440b38c508e97 0xc9c48381c904be 0x2fc44da8a0e98a3 0x314416a81e103ca) (w 0x1d2c325866301e2 0x21141d888510bb6 0x1d2e06088210f66 0x58416b81e11365)))) (q (q (q (w 0x2fc40788c3f02ce 0x23dc33c8663025e 0x23ec45385db141e 0x20843d988451226) (w 0x1d2c65087e50182 0x1f9409a81510ef2 0x141c476474b80d2 0x23640288a190242)) (q (w 0x95412c80cb0ade 0x7240c7884902be 0x23b63258ae91162 0x23dc26e88ad025d) (w 0x17745fe48ad914e 0x9e42ee8c18936b 0x23b40af8c749433 0xaac19381c904ba))) (q (q (w 0x176c32587fb10a2 0x23b61d8860f0e26 0x25f4495c92b0395 0x2ff62ed864b0332) (w 0x329a495c92b0519 0x290c090811f00a6 0x6fc4da884714ba 0x2ff4424892b031e)) (q (w 0x1a42ee88ad01d6 0x183432588a70d36 0x77c38588930bb6 0x31c0054c1984e2) (w 0x8a40288257187f 0x297c52e8a43194a 0x63c0df89b5108e 0x2ff449580eb1092))))) (q (q (q (q (w 0x1a6c03485dd115a 0x176c306864b114e 0x30640ef870b1126 0x212c13887fb0762) (w 0x214415588ed03d6 0x1fec415874b00d2 0x54403a883b0bda 0x23b60a181350ef2)) (q (w 0x24ae15281c10ba9 0x15bc02882c90241 0x95412c80eb0196 0x72412e815f115a) (w 0x19e422c87fb05ae 0x3062456c5db0c96 0x22b40f5884b0592 0xf422c89131256))) (q (q (w 0x20ac3a5806911da 0x1d441d85ed0ff6 0x50c09a877902a2 0x1d2e0298ca88bdb) (w 0x1372456c47f163d 0x11bc2f648ed8412 0x24ae54987c88bdb 0x26d63c78cbb13d1)) (q (w 0x3fc58fc21b0539 0x27240a587a30ece 0x1e9c3d2826107fe 0x26d43cb878f0f1a) (w 0x177461249b58bda 0x309662389e89833 0x3092628c3870a8d 0x17b44da878f0bda)))) (w 0x136b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(10,10847144907794660253719),(19,8781695141208057626798),(30,139104932307097),(31,133606435250206),(34,1071953480082833547),(44,9664061455),(58,11677712430),(64,1139547611231772903),(69,38689094485802407912849427),(81,6788874750418276245534),(84,64383048328715367900954771),(89,963870386016215063),(94,117570471175457090184601610),(106,67103352950441142543122578),(110,8966153550553824026798),(114,16913465473),(122,163425615864559321056148537350),(128,12550627462),(130,102265051635847),(164,85768416772113),(166,83569393516561),(168,1179713),(174,1819509227992186914),(183,1085497818096500936),(184,10847144907794660253702),(185,10847144912192706764806),(206,13355924648406880313355),(207,10994736881380184383498),(212,8781713157805590397102),(224,134705141104736),(230,7121289990348647784615),(231,100067437764751),(234,6715407572583371096198),(246,8855301942176215605295),(249,12322934001327489499206),(250,247607352478177998044955688976),(251,277328793753403656305107025936),(263,1427402879245039072605057249968571113923797026),(264,1378164162030886930),(270,1121530463943221474),(282,1139541563380875469),(295,12027736546106740891654),(332,1121530463808970968),(340,1134992872366907451),(344,122601989398551),(359,747786514375139103323181146126),(364,8523265060698026549423),(370,139104597278907),(371,297137346941367964621597106216),(374,3652653506969536118790),(377,14794739153262386675778),(384,16980476089),(388,8966117537701804040345),(390,136903694917816),(391,15772475614),(394,8892398125847945208020),(397,8486502191231237513350),(401,34714767393885933500583382057903757640672481845282),(403,4612109392530448515120),(406,9298240007917839073450),(413,7969930299079226622057),(417,1486230763086635018),(418,1486246156249423882),(431,133605092442262),(433,7674768884196946591880),(435,15906709713),(437,8892402621749917253808),(438,1121499122089803929),(439,129208119345182),(460,8781690611767021273263),(464,111838108835827811588161620),(465,1522279351851835410),(466,1058449279075877039),(472,16913006721),(480,931043344366755122988932988984),(483,1089992620221554834),(488,869297544366366874),(489,106393626163482031922282576),(497,63143380721484705236679081946948542524),(498,4722789869618968805446),(502,767588415002580724163533004850),(503,114852565094406983399596124),(516,38689869460746878073749542),(519,136903762043084),(520,119311441690777),(521,12618009843415447429145),(528,1117012018828206232),(530,8929224051753341321418),(531,15973720219),(532,1071983720075436198),(545,1139543212648366288),(547,15089887045795543580706),(550,247617025508219547944967749660),(551,307039356319737415769300418588),(552,103366643826845),(559,616566079210716153310124294297),(561,100949106403997718168330257),(562,508960090381549647),(563,95),(565,12618090908207934595091),(566,132504104665233),(577,194620672491619),(578,194621209362531),(579,194621209395299),(597,16443203738),(599,9003105614086855344295),(603,1089998668676251814),(614,13282160193960348811304),(615,297137347494842340576483147810),(616,13282196226605859799080),(622,4722789854223926706202),(623,9150666055327894225062),(632,1139547611231781084),(633,111225787599529900205940815),(636,15906463915),(637,100949475365906288218857546),(648,139104932552857),(652,109412398870107956040917039),(653,2515288693821595332952751874785324),(654,13429788193594314154028),(661,1121523865061171383),(677,139104060244156),(679,130307833077937),(680,72846562326917117336223944),(681,76171514199768713013952688),(695,98416425255046),(703,999917324843294791),(704,999910181373714586),(706,1675405039932162132),(707,307042983687564127607688855586),(708,112443752373287390525800498),(713,136353804386393),(716,9187397384196947386513),(721,12550750362),(727,139104932995102),(729,12322934001327489499150),(730,132505379938449),(735,136355549880537),(743,9335137999663945719984),(748,1139540462862303411),(749,28992077918),(758,67404698776950335068446751),(762,14351864145614343323654),(763,14020088512500852293692),(764,14499438098204019736582),(765,14647012050793696149510),(766,1747451633954258978),(767,282280554242609088729612304402),(768,14942159955973048975366),(769,15089733908562725388294),(770,1842027226129039394),(771,3449143),(772,3481969),(773,1292559484488826894),(774,3547451),(775,27717009502),(777,1338772741642229448518014897045510),(779,3186971),(782,3318043),(783,2580767),(784,106115489980561),(785,14315123807345938333762),(786,3547423),(787,3318049),(788,1769969632091111458),(789,1787984030600593442),(790,1805998429110075426),(791,14499591248083033849922),(792,3187043),(793,999920073891307667),(794,3186983),(796,3285287),(798,1346631267118284834),(800,3383599),(803,20335034462),(805,3547439),(807,15089945614032249954338),(809,34458075451054093767082002),(810,1139547611231617208),(812,3383607),(813,163354646046384696539016463816118745096239),(814,16624574905800796888285198),(817,3547447),(821,13355929156955920621615),(822,32340979549718945017839630),(824,14942313105852063088706),(825,3350845),(826,11806479192865622130736),(828,3547457),(829,1058467972988420301),(830,8892402629995448893585),(831,13208413748962376736809),(832,93696068076206599713513494),(833,136902151209143),(834,1090000867967713355),(835,15052993570294320398402),(837,3318099),(838,846779546028187787),(840,4722762847470307696671),(842,134702523932838),(844,1121528813869441105),(845,3514703),(849,3187027),(851,122408203798455938494070850),(853,36272091640008665385730114),(854,24764219486),(856,3514711),(858,1058449279075721355),(859,63475173277808086433841299),(860,126455515504777),(862,4722888963654916227154),(863,132506923581645),(864,8892402621749313249456),(867,101167352135815),(868,1139547611231772898),(869,990910129078771846),(873,38689906390266022139248722),(874,1071985919097937995),(876,3383659),(877,2973999),(878,3481963),(880,277331515939669825595971534882),(881,4237315833064222388369022851401518292576829506),(883,299613227610234533880162254882),(885,891425031574052344718489354278),(886,3088753),(887,1071983720074649671),(888,1121530462130938039),(889,1139540462862344349),(891,287236849347309189185243791398),(892,3449203),(898,128654538793115),(900,1094503917638443206),(901,28455207006),(902,16175161566),(903,8191327264458147258515),(904,38690238422652149052342320),(906,38690238422652149052440636),(907,4722929496601989464156),(908,1121530461929537689),(909,133605092835482),(910,13872496542763753201752),(911,13872496542762679066649),(912,599230082293228958457462407307),(913,106393183441624262893076568),(914,684613670324084766),(918,139101174456473),(919,819734303528853558),(922,1425454),(933,9187302793761097130125),(949,1121529913046376658),(980,134156727894229),(991,136354006221005),(992,777500098112332844916797833275),(994,16443252920),(995,2535600817311215543840439949131810),(996,616566985868164856487181926553),(997,37783101309054662545375249),(998,1094496770006950035),(999,15200693639618629533776),(1000,15200693644017212915800),(1001,7626800087267668160892827654226016),(1003,116009685147786),(1004,8781713157803979694219),(1009,9663930393),(1044,15772401839),(1082,196819561537603),(1083,196819561537571),(1084,14832836817),(1085,13577348635934796931113),(1086,264949393987743655112111964166),(1087,2941231),(1088,1117019159009239136),(1089,1117019161626460249),(1090,3449209),(1091,3481903),(1092,16175128798),(1093,139104932921527),(1094,123617277192009961460531234),(1095,4722911482202540408888),(1096,2535581006945450578930107907694606),(1097,3481959),(1098,75264524651099022461124785),(1099,4464634545523806421080),(1100,100617260548153),(1101,3023183),(1102,616567590700032063271412637841),(1103,11142297321521979711530),(1104,828762948495417479),(1105,309519165923712734181814820878),(1106,1094478076094898346),(1107,28723642462),(1108,2482463),(1109,1058439924568932382),(1110,1071983716048068679),(1111,8191322754810400415879),(1112,11142315338119512449038),(1113,91280762051611474205589518),(1114,91280762353385084899541006),(1115,309519165554809388900131659790),(1116,11437526296992653131814),(1117,139104395952333),(1118,12953551001),(1119,17780452892580513814275794921811410978),(1120,8929296117045168758982),(1121,8781695141208057634991),(1122,559606930624056423382736355374),(1123,1121523864993988761),(1124,9335137999664885547210),(1125,851266649557827642),(1126,851266649557827614),(1127,3514721),(1128,3481935),(1129,93693927983656080322551830),(1130,232756908816962640674497576974),(1131,869281050081263756),(1132,10537361542),(1133,3416379),(1134,851266649558089786),(1135,6936818041062713122950),(1136,309519165997517732023195992098),(1137,28186771550),(1138,8633923006042299809963),(1139,75264635322574957228515506),(1140,3449175),(1141,13208413754460270772294),(1142,38689869402176441069002778),(1143,38689426680315922522431502),(1144,1040432131183337622),(1145,16980353224),(1146,3416445),(1147,3514655),(1148,1121530462063755417),(1149,1116998272918749241),(1150,1409681661901471778),(1151,1139516821147631770),(1152,103366643826827),(1153,999917878961684627),(1154,1139547611231699122),(1155,309513421976448484710434594858),(1156,9298280537558256320614),(1157,1139547611231748312),(1158,15503966383),(1159,16644055070),(1160,16644964481),(1161,16644571265),(1162,136351656714294),(1163,100949106390486919353589774),(1164,1044962120432017583),(1165,1040432130981970062),(1166,13208413754460270542886),(1167,1053905541636317214),(1168,1053905541636317280),(1169,923324245609709708),(1170,136354877939814),(1171,9150670558927857172656),(1172,1035930179346415643),(1173,41377110018849571517495523562409541785),(1174,1053948428227633326),(1175,842274297670213779),(1176,11437526291494759424041),(1177,792727552393306248),(1178,1085498367650144305),(1179,15200693644016407478328),(1180,12550873242),(1181,2028448957264014187361744988487686),(1182,247607956756593337525648572422),(1183,122060555313179),(1184,130307027779789),(1185,16443252924),(1186,1135043453391888414),(1187,3416435),(1188,11142315338119445266446),(1189,9150639008432972570679),(1190,13651153631026661179442),(1191,111228259463236327041671215),(1192,9150422825756194070571),(1193,13208332681418425950255),(1194,114852675792886373586575389),(1195,22482518110),(1196,9335137999664885547178),(1197,1666466567536140338),(1198,11437373169657520209951),(1199,896340525985990490871921729634),(1200,837732759052410931),(1201,139104597278781),(1202,1139544862318485724),(1203,864757652734271518),(1204,12953550905),(1205,139101174431920),(1206,7505387898412310108050120418091106),(1207,139102986403957),(1208,139104060407997),(1209,16980476124),(1210,3416427),(1211,9187564043226314096814),(1212,1103514963975757970),(1213,76471494575357100204613680),(1214,38689574254271261716135983),(1215,1085497268072218825),(1216,1612416766616289350),(1217,3187019),(1218,1139544860908855483),(1219,13577600845760602931280),(1220,14362869846),(1221,14020088508102268911676),(1222,842273746773524627),(1223,13577366650333239574576),(1224,3449191),(1225,139104396075228),(1226,121510599164104),(1227,911162558709718153209076785199),(1228,1053964373361049804),(1229,1121523865061171353),(1230,113643749955257344492765209),(1231,8634112159971199967296),(1232,1020137854792402699188802551856),(1233,12550856861),(1234,1914056233065988110),(1235,8486326530506415587462),(1236,12953518129),(1237,1581232),(1238,12953518259),(1239,1581235),(1240,16040878255),(1241,16616688732438838669006218255830958086),(1242,303567432037052520277367299556588044951610),(1243,136905573728361),(1244,1094477526070542490),(1245,1121502422637977753),(1246,119311374540934),(1247,1950088878576943126),(1248,34714232180086052712446159812967899255549509206050),(1249,1139539913240846490),(1250,1094498968359362743),(1251,101167351906451),(1252,4612231017210527285304),(1253,1139544860908806301),(1254,827043686533885356516693344326),(1255,111225898334040836526579789),(1256,13356005721448725102666),(1257,9187564047074940551344),(1258,74961296707188076745490488),(1259,136905506832567),(1260,1085498363892015185),(1261,16443203754),(1262,13872784779737511657560),(1263,1062978719843696715),(1264,13577312604388663763017),(1265,1071985919098437771),(1266,846779546028163211),(1267,32704823770827755948861650627155967070246954852366),(1268,85768417058846),(1269,4722789853673566847002),(1270,13577366650333038239821),(1271,1085498363892047953),(1272,106115422945437),(1273,61151262720244241241677378726547546126),(1274,1666447872617250931),(1275,61057026490673648194666635),(1276,139101174431901),(1277,9335174031760506552529),(1278,8781695141208057888968),(1279,8781442908837834277003),(1280,27918336094),(1281,133606368133330),(1282,900823290104414348),(1283,6789090952341408063623),(1284,15200693646216236204092),(1285,12953452697),(1286,1094478076094898330),(1287,4722789852024635015190),(1288,1094496769738989703),(1289,73148646162831639058219212),(1290,16980582593),(1291,139104530170044),(1292,623997044324473766865039392921),(1293,1035929081647349934),(1294,16309305554),(1295,13318846477486608433158),(1296,277330306866276256178097160226),(1297,133606435250386),(1298,132504104411281),(1299,139104530301116),(1300,136905506881720),(1301,136905506963639),(1302,136905506963634),(1303,4722789854223926640666),(1304,85222285721734),(1305,9039481123396746149944),(1306,1094477526137757862),(1307,1414224295265525810),(1308,118207768879242),(1309,4612194984016132948048),(1310,1950089428668301334),(1311,9335151511563212128460),(1312,122060556288027),(1313,14832697501),(1314,136905372664009),(1315,136903694680181),(1316,999917328870269063),(1317,100062068219958),(1318,8966189605742276329642),(1319,6288294709540321106910483858055195),(1320,7627077366491404415415201427030088),(1321,114852675792881974466011165),(1322,139103053611165),(1323,76473450484245341574242449),(1324,76171182144862937690120394),(1325,136904767873081),(1326,8892402627246401388689),(1327,1040432681274515591),(1328,113652604392412726822567977),(1329,454634856505791655805331191643960242651202),(1330,309521583996843522005056110626),(1331,108202661326189092844003375),(1332,1085494518957662409),(1333,828746454143139929),(1334,34458075451054093767082011),(1335,1139544862318362829),(1336,132504104698001),(1337,123615100291544634567647238),(1338,12282282134),(1339,14315123796898765725730),(1340,136902151110809),(1341,1085498367919333552),(1342,2908499),(1343,14905419607257471377442),(1344,255045873673460613462607675402),(1345,972878684850552855),(1346,972878685119127688),(1347,136905372786904),(1348,139104530219191),(1349,67963555842068352477073370509482319890),(1350,12987070831177098764368),(1351,846853145309238579751365017670),(1352,16980123801),(1353,8781695141208057913558),(1354,136903761952921),(1355,3813882065134531191873349167826144538537771042),(1356,106115422830749),(1357,138548935098399),(1358,8781442908838572466311),(1359,16980123832),(1360,1058442130236776587),(1361,12953518237),(1362,1094503917571219669),(1363,139104597278899),(1364,139104597278877),(1365,71939720181062681064751242),(1366,122060556288147),(1367,999920078119674010),(1368,12214255641),(1369,12953297049),(1370,9335043396029929128083),(1371,76171292834334579537576138),(1372,105557411618831),(1373,8966176092743431536844),(1374,136905506963643),(1375,517287686348098951613963343134660257087568),(1376,103366643761299),(1377,1139532765609918618),(1378,114852675792886373519163437),(1379,133605831139506),(1380,16309305559),(1381,102816082509963),(1382,1040432681274695830),(1383,71939609680754869359984774),(1384,106115422830746),(1385,71939757254709658328088714),(1386,1035928531287326854),(1387,100617059221639),(1388,1878064824006098994),(1389,4722789847626051567654),(1390,11437499272096421175334),(1391,1630414672719790122),(1392,72846451619420630209118346),(1393,1071983720074961031),(1394,8523395679932774949014),(1395,1139532765072695450),(1396,1072111691360620170398830813226),(1397,1035927976296177703),(1398,9335146998065966678170),(1399,139104664256712),(1400,114852675792886373922201660),(1401,13651113095330943262770),(1402,8929021365024385925136),(1403,1071985919098724522),(1404,131951865233505),(1405,16107405424),(1406,111225898279992691517685777),(1407,9335174031211019157688),(1408,12617969311018801094687),(1409,1573008),(1410,102265051004955),(1411,1080966175620202523),(1412,85768349900827),(1413,1089995916138832007),(1414,8781492448984833540251),(1415,133605830893746),(1416,1085464278964977830),(1417,138554371817681),(1418,9298244511517399384240),(1419,8781690634858845749382),(1420,8966189605742276296870),(1421,8486466149785069477952),(1422,12550873258),(1423,133603280773274),(1424,1099011915781652655),(1425,1139543212648366256),(1426,224308023312483),(1427,34458149445222359743397922),(1428,1053964372689502346),(1429,968374537145409671),(1430,1058473471284658342),(1431,8929278042715825545322),(1432,16175194339),(1433,9335174031211019190460),(1434,819711762869313590),(1435,12953542840),(1436,33798608172834084806772845579603466708435012485154),(1437,1139542660073611439),(1438,8781708649256550097071),(1439,1053911039865626654),(1440,1139544862251368636),(1441,8523413698176957669511),(1442,96217066512527),(1443,1121530463741853880),(1444,1058467972987986059),(1445,3383424),(1446,16443203723),(1447,128655344099471),(1448,8781704123664945242278),(1449,111225898316026438285582384),(1450,7969898747490334834833),(1451,139100771664029),(1452,1139516821147680944),(1453,1121528814205984944),(1454,105563317608478),(1455,83569393803294),(1456,999920077649698973),(1457,139104597115068),(1458,1094503917571219657),(1459,1139544862318485692),(1460,1121508467938631816),(1461,13208386729564038815782),(1462,106115490046128),(1463,13208337187767973437478),(1464,103916198355094),(1465,74962293209700666021634215),(1466,56630687883294),(1467,75264635363083714307678375),(1468,1040432130981437511),(1469,62128917192734),(1470,9298276032309361516649),(1471,1035890043547951183),(1472,136904768463032),(1473,1121523862913605782),(1474,9002839832431151603742),(1475,128658095661235),(1476,9150675058121249792105),(1477,9150639029324163661929),(1478,9298249001915302977622),(1479,6936818042711779131526),(1480,968375087236792473),(1481,1094498966815842487),(1482,9298249016208954138736),(1483,113643749955257346237980728),(1484,122607761014838),(1485,999920077112828061),(1486,15827729801442027421718),(1487,1085463728873414798),(1488,102816619511965),(1489,71939757079054428111249543),(1490,842270998262898835),(1491,1094477526137757831),(1492,102816686727318),(1493,842274297670328455),(1494,2292159898610742275262897157709858),(1495,8781442908837565841546),(1496,233104854622302),(1497,74961592165889465115672726),(1498,111225787599529898527817745),(1499,136903225057464),(1500,8781474434036232470663),(1501,846779546565165203),(1502,15200693639618629533744),(1503,122059884806219),(1504,968375087236792467),(1505,1040432681274720431),(1506,4612231017210527318076),(1507,563016481593065532),(1508,74958013020091076588306462),(1509,127001244287006),(1510,511805451490984386646572047264784639655970),(1511,11437499272096421175318),(1512,139100771729562),(1513,133605092581515),(1514,1035927975088218151),(1515,101167352037523),(1516,75264524673637914204618926),(1517,15975362285431414972430),(1518,1139547611231748280),(1519,1085484072456224913),(1520,8892375605650314936494),(1521,1139516821147631786),(1522,1630433370859986986),(1523,71939720181063231424749703),(1524,38219037295322050627793295970323095599),(1525,13651108582381641228307),(1526,1085495069049110694),(1527,826975079550868842794516340767),(1528,11437373169657520111647),(1529,106115489988665),(1530,6442983453),(1531,122408351372412926619615298),(1532,11142265792476230238239),(1533,6442835983),(1534,3732416491815860061458169032204302),(1535,11437247068317056942099),(1536,14905496164052754554914),(1537,1121502422369714342),(1538,16443244673),(1539,1139539910891790493),(1540,3506304),(1541,123315045737123898500644930),(1542,16443203767),(1543,222109000056931),(1544,747804643539490373091471999016),(1545,103366643630227),(1546,14966063190),(1547,2535583481616714064593564941746242),(1548,8523413698179507732623),(1549,123617129618052973334986786),(1550,8781690634858845749399),(1551,6936682921528617214091),(1552,50180425894264476799241936069575639074),(1553,8781708621766947094667),(1555,1914089222441812010),(1556,117570471193471488694116358),(1557,1121530463808970936),(1558,562985691509047338),(1559,1085494518957260905),(1560,4612194984015730294826),(1561,770184260119650354),(1562,16175055023),(1563,1753174),(1564,232750560886354383060842233870),(1565,232750863449850680044907839502),(1566,16617053857906804222980013733877866502),(1567,824242854582894726),(1568,1328616868608802850),(1569,9002857885867223261337),(1570,11584825526706189361181),(1571,16980074653),(1572,1139547611231649980),(1573,139102986404025),(1574,1139531664957341872),(1575,13872496542763753201720),(1576,111225898279992692725899312),(1577,1427417850506677007530128195947216313386287135),(1579,16711688380),(1580,503638508511097502809358322311511610294306),(1581,1360184397399375886),(1582,122406174417886809864421391),(1583,11142099159290017587238),(1584,12953518141),(1585,12952510521),(1586,963870386016665623),(1587,11585037196439035723823),(1588,1094501165637755054),(1589,1121528264047132851),(1590,9335174031207529119901),(1591,1121523314298642585),(1592,38689869460746878073782314),(1593,59485386977857125842466689593685360674),(1594,12685074598),(1595,972878135363313800),(1596,102814740267142),(1597,129205167055002),(1598,702630267856855070),(1599,1121525514395803801),(1600,131950053400672),(1601,9187577548526832779416),(1602,819738700904062999),(1603,139104932790425),(1604,4722875446808451612720),(1605,100617260572822),(1606,2596433187819015579085188584890415),(1607,1053945679448522926),(1608,864753254150823951),(1609,136129065361747254362354914641224637956102),(1610,122608432103488),(1611,102816619372694),(1612,9335173933341664993310),(1613,1121528813870317752),(1614,1139543212648267964),(1615,1094503364929478830),(1616,1139547605459738769),(1617,9187564032779477254297),(1618,990878240020308108),(1621,959353042628714636),(1622,828748653367836808),(1623,76473745488008943632703641),(1624,139104932692121),(1625,9150639005139001606187),(1626,136903627563161),(1627,972878685119127702),(1628,297140974715045566830726447170),(1629,136901748301977),(1630,1035928531555958937),(1631,7969822193993452159111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569185,get4 s2569185 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569185 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30960a589a30ecd 0x30fa62ac15f15b5 0x17b46124ca78196 0x26d62f689b50f1e) (w 0x10fc2398a330ba9 0x26d623789b49467 0x11f2612c4bd1629 0x1c1c51985ad13b2)) (q (w 0x1774453860f119e 0x28a613f8a289467 0x19f62ee85210cf9 0x13142ac8c0b0e45) (w 0x16b4302879d097a 0x1e8c4678707007e 0x17744e488a70c1e 0x7940f081df0be6))) (q (q (w 0x1e843cd87930f12 0x1e941ff87a703d6 0x2dbe0b48b6e8e47 0x17cc13083ff0b59) (w 0x9841ff8a329953 0xc142534cc18be6 0x26064c085bc9987 0x17b40a582bd0ecd)) (q (w 0x26d64da85ed0f1e 0x331641885091065 0xe1c30789a108c9 0x129405183de9343) (w 0x17f42fa80c30026 0x2b6c193819704be 0x1e6c3c9878911de 0x1c2c44988a70d62)))) (q (q (q (w 0x17cc15581690116 0x106405680e28117 0x15b404980f28147 0x1e8c241820911da) (w 0x17f41f186310c2e 0x66412f879d0f3e 0xc9c045818f032e 0x1e343cd8789120e)) (q (w 0x1be430787130556 0x241c0c885f311c6 0x2dbc3ca408b8f1a 0x154c25e84d30f3a) (w 0x22c0ef81eb0f42 0x224c083878d0bba 0x9fc3d385f30e16 0x1e82056c9890117))) (q (q (w 0x7ac3918ca9184a 0x183c193870703be 0x177405687a504c2 0x1e9c3c689890be6) (w 0x31443ca40ad93d2 0x328c30787a10dd2 0x16e42de8595097a 0x265c3ca43e3952a)) (q (w 0x175c30785070dd2 0x32642f983e308ba 0x27a42d787a104fe 0x16ac376899687c7) (w 0x17542eb857b0a0e 0x9842f9879508b2 0x2f843ce441987fe 0x19ac56d847f093a))))) (q (q (q (q (w 0x141c28f879f0332 0x15ec65485d3097a 0x1c2c44787070dba 0x1e3413085f30c1e) (w 0x1e3420c87a107fe 0x7ac66087a08833 0x1e344c4841903be 0x2b41f189e90f4a)) (q (w 0x2b64da85ed0f16 0x16f21f1c4d31705 0x141c25e850118fe 0x17741c389970a8e) (w 0x140220cc2790be6 0x15ec28385b918fe 0x11762ee85cb0b9a 0x14842e48a95148d))) (q (q (w 0x1d2c09045958a0e 0x10fc2ca85010862 0x1e7c20c87a108ba 0x2ba40a8818f0332) (w 0xaac4f482790bba 0x183c38986e90bb6 0x17b43c589b50f4e 0x2fa43cf445d8be6)) (q (w 0x16f433e85988b7b 0x7a43d0872b1432 0x11742ccc1df03d6 0x1e9c3ca82ab13d2) (w 0x26d405682790be6 0x2f3222ec5ed0f16 0x11944cb8a8d0b86 0x16f61ff85f3070e)))) (q (q (q (w 0x11f42e6837f0dc1 0x11d417f89cc8c2f 0x16f430b844517ee 0x17f40ae89830f2a) (w 0x99c57481990322 0x1e4c3c4832704ba 0x1a6c2ed83ff0f36 0x1c1c37488a7119e)) (q (w 0x1e9c155860f0e26 0x29b451745bd8be6 0x27243cf819912fa 0x7840f282d50e46) (w 0x1e9415583ff0b7a 0x8f42f9879b0f4e 0x17b43c5845d0b7b 0x117605689b51312))) (q (q (w 0x223a01ec03d13d1 0x11642ea857b05a2 0x17cc01e87a507fe 0x1e8230bc14b0ece) (w 0x1e544bd8459193a 0x97457481990f3e 0x52c3b3861705ae 0x19e401e87a507fe)) (q (w 0x28ca30bc5f30bb6 0x77c0f587a105aa 0x1e941ff85f30c2e 0x26242f6878b007a) (w 0xf622e80ad136a 0xa0c4c4808b0595 0x7ac58a87a08117 0xc9c39184bd03be)))))) (q (q (q (q (q (w 0x22c3d282611952 0x183c38385dd0f1a 0x22e2f987a71312 0xd1c3a58cab1945) (w 0x1e842ca85010862 0x63c0cc879f0832 0x176c2ee8ae902a2 0x1e2c30787130dd2)) (q (w 0x17cc4da85ed0f4e 0x9e43ca859904f2 0x1e2c2f9808b0b7a 0xb2c15289890bda) (w 0x22e01e89b50506 0x17b40a582c90ecd 0x15ca01ec08b007a 0x11bc01e408b844e))) (q (q (w 0x2b62c78c2a807b 0xb2e26985dd1255 0x174a193c2a5146d 0xf43cc44198382) (w 0x9fc5ee403d8bda 0x147c4fd84428863 0x139c0e5445d89a6 0x203455c8bef14ce)) (q (w 0x229c34d81690f22 0x1c2c44985db0c96 0x165664a87c3102e 0x92c1cd8b9d0cc1) (w 0x24142c582050ae2 0x16562ca88148b33 0x17744068ab913cd 0x229c34d85bd8f22)))) (q (q (q (w 0x1c2c44985db0c96 0x20622f6c8150fba 0x14144ac833d0b66 0x17b464a45f38bba) (w 0x234444985bc8bdb 0x16f635986af0c96 0x1f743e185ed0b29 0x11ec48b4595807a)) (q (w 0x120453386cd0d36 0x2c6c06085991036 0x203455c846f101e 0xec440a81690f22) (w 0x122c40b88111226 0x166647e826c88f7 0xf7a23dc47b0fb9 0x2c6c06085bd08f2))) (q (q (w 0x1e44406846f101e 0x11ec40887dd102a 0x11e601e87c30b2a 0x4dc5818ca10ee1) (w 0x1656408847b8f22 0x316c04245bd807a 0x12ec571801902be 0x152a00cc5dd159e)) (q (w 0x1164199836712e2 0xbf43b884b10032 0x1a4432581371606 0x2ae440885dd0bb6) (w 0x1e44237880f0f86 0x6439943678fba 0x6617e837d0712 0x11bc40783ff06cd))))) (q (q (q (q (w 0x2b7a1b3c811103a 0x11643fa843b0332 0x1dc4075839b188e 0x1b7409b812f07ba) (w 0x229c38588f70d62 0xffc3e18ab90f22 0x17b640e846f101e 0x203c060836708fe)) (q (w 0x1f7440885bd08de 0xf440b84790f22 0x28ec377837886cf 0x229c40c869b070e) (w 0x20442ee846f0596 0x1f0c55c880d08f2 0x641bb45bd807a 0x10ea00cc7c306f6))) (q (q (w 0x3ac1b9839b07a6 0xffc097869107ba 0xcf4237880f0182 0x1ac4467864b0032) (w 0x229c2ed88f70d36 0x1f7440885bd103a 0x2ae440684790f22 0x20621e9c03d0f86)) (q (w 0x16cc1bb84e90d32 0x229c385869b0dba 0xdb61b687f48b7b 0x185e44e81df1162) (w 0x2a341bc81e705cd 0x20641c38a3b0e22 0x167c2de833f0c2e 0x192c45388cf0d36)))) (q (q (q (w 0x10fc21d45bd8bb6 0xddc23e8617867a 0x6640cd80f48d33 0x24c34c837309de) (w 0x1a441ee83070736 0x3ac2de881d07fe 0x4dc581812f0ee2 0x1a6c35888cf0dba)) (q (w 0x304453870b11ee 0x11fc247846f101e 0x2ae41b3881f07a6 0x204440587af101a) (w 0x205c23c87910fba 0x92a1b3c03d0f86 0x163c2db4373840a 0x6436a894e87a7))) (q (q (w 0x183c34d864b0dd2 0x1f0c2ee88a70bb6 0x2a4c22f45bd901a 0x12f42de445f8bba) (w 0x11bc165881908be 0x2ae41b384791022 0x10ea366c03d0f86 0x2a541ee83470736)) (q (w 0x30422c8c8707ee 0x1f743c8846f101e 0x296c2b446d5807a 0x134c1b68209179e) (w 0x302c0df89a086db 0x29cc1258c5304ba 0x176c3318209179e 0x3d40488bea8ddb))))))) (q (q (q (q (q (q (w 0xdc18382ff0dda 0x20641c385b306f2 0x1dc436a881f06da 0x304097813701d6) (w 0x198c37c846f101e 0x238c47b869b0d62 0x1ebc40988a70bb6 0x20343c888111016)) (q (w 0x206c23f87c31572 0xd9c23c86cd0912 0x206a1b6c03d0fba 0x17242bd857d0f52) (w 0xedc338815d036e 0xe0c28f8315103e 0x16f41bc881906fe 0x12cc25d84bd05fa))) (q (q (w 0x71c0e5815f02c2 0x141427e818f0a0e 0x204c2ee8019067a 0x1f743e1880b0f5e) (w 0x192c453869b101a 0x6630787130bb6 0x295c1bf8c3d1195 0xe6c1ce87710d32)) (q (w 0x2c0c075830705fe 0x4bc34883dd026e 0x11bc40780c107fe 0x202c3d788130a3e) (w 0x23dc40e87911022 0x229c46786b10d36 0x1a6218ac5c11036 0x4bc1ee80eb0736)))) (q (q (q (w 0x11bc40780c107fe 0x204418a8819070e 0x1f0c55c880d0f22 0x1ac434d88f7103a) (w 0x1b8a18ac8a7119e 0xbfc34c838708ea 0xe74097869101d6 0x11bc40780c107fe)) (q (w 0x207c2be85670736 0x11fc244881b062a 0x233c38986f90032 0x183c47188f70d36) (w 0x20444058813114e 0x203427087910fba 0xdb440e87c31572 0x661b38479007a))) (q (q (w 0xb2e16584170f91 0x2f6218ac4d30861 0x301422e43678bba 0x206418a8367091e) (w 0x641d889130bde 0x6601e881108f2 0x5ac0c38a1f09a1 0x102425083410706)) (q (w 0xc145f7891708d6 0x1c2c44988d10902 0x32541b3c8e311d2 0x204440587af0a72) (w 0x203455c87910b3e 0x32521b6c03d0f86 0xdb440c8387122e 0x204455c870b11a2))))) (q (q (q (q (w 0xdb601e880d0f86 0x4ba1dbcab90f85 0x96432680af1852 0x57c0b5816303f2) (w 0x2ff445881cb036e 0x23dc38588870332 0x3743fa4163914e 0x245c231838702c6)) (q (w 0x234440b880b0f5e 0x203c3e188150e16 0x206c1db8791196a 0x64408827906da) (w 0xf44068817102a 0xdb61ce893a81bb 0xd0419f838302d6 0x245c235840907b6))) (q (q (w 0x234418283ff17de 0x325447188e90e16 0x1ebc40987911572 0x10c640687c31016) (w 0x1fd42bd89dd02c5 0xe1c1cd89c50ae2 0x23a41bc846307b6 0x1c2c471870711a2)) (q (w 0x1e4440587af0c1e 0x206c1db83ff060a 0x6424588110862 0x205c40680dd103a) (w 0x325401e88150f86 0xc3465140dd807a 0x20642908a9502c7 0xde419e838709fa)))) (q (q (q (w 0x255c18285dd17de 0x20343c882791022 0xc3601e80190f86 0xedc1868cb5101d) (w 0xf406e88150032 0xb4570430d891a 0x20643438603192e 0xe0c05780bf073a)) (q (w 0xf6c19e838706fe 0x2fbc1bc846b07be 0x1c2c47188d111d2 0x1f0c40587af1026) (w 0xffc55c8791060a 0x206c40688150f86 0xc3464a881d091a 0xf406e80191022))) (q (q (w 0xf6c047861281bb 0x85c65e430d87be 0x72c0c785f286ff 0x3721c1c88711a2) (w 0x1dc206ec01906fe 0x11ec1d8437f826e 0xf440880dd1226 0x72c27285b281bb)) (q (w 0x57c32588d1129e 0x1c2c3748819097a 0xb2c22f8b170bb6 0x1f0c2ee848f0c1e) (w 0x3721dbc817101a 0x10c600c8279015a 0x11bc22f84bd1475 0xb9a22ec80d070e)))))) (q (q (q (q (q (w 0x2a342798479867e 0x233c37485b306f2 0x79c36f86d90d36 0x11ee1c388a30a32) (w 0x2c2568b4d0b6d 0x11ec3fa892f146a 0x10c440c845d08fe 0x2ae41db8595103e)) (q (w 0x1f0c408846f101e 0x37413c8a5f0b3e 0xf440b880d0032 0xc5424782ca876f) (w 0xedc1d885ef1032 0xc5606e803d1022 0x2c5a1dbc27907c5 0x297c2ee8235195e))) (q (q (w 0x8a42eb43e384f2 0x9e412a8cb10a46 0x222a218cc6f11e6 0x32d41f18431095a) (w 0x206425e89f287c7 0x20342ee82cb08be 0x117614581ca8863 0x57c2b487f5025e)) (q (w 0x12e42bd8c0d015e 0x17742698c2b076e 0x297c63783190f86 0x814473431984f2) (w 0xe6c2b3856d0af6 0x1dc452188d90876 0x20642d9833d026e 0x2344218847f0632)))) (q (q (q (w 0x1ba437c864b0c4a 0x183c47185db0e16 0x9e452f8c6f1036 0x1f0c55c8791101a) (w 0x1ba446884308633 0xc64244860f0e16 0xc543e188111572 0x6406e803d196a)) (q (w 0xc641f183b08633 0xc5600c80dd062a 0x2c08182bf053d 0x63c0cc87f5125e) (w 0x2ae42ed864b0396 0x17742478b1702be 0xc543e188171226 0x6406e8a5f007a))) (q (q (w 0xede10b82568633 0x11fc1db80af0bd9 0x6440883191512 0xf418a88171226) (w 0x12f412684b28633 0x1c1c2bd85ad0ae6 0x9742ee860f111e 0x641388318849b)) (q (w 0x2a0c1ef431988de 0x27f425882fd065e 0x15f42d384bd1526 0x203c2ee881b091e) (w 0xb40cc80f4876f 0x72c09b8093060e 0xf741ef812f0016 0x95405780c702be))))) (q (q (q (q (w 0x202c3d7821704ae 0x192c47188e9101a 0x2ae43c885db0c4a 0x6452f83b70f86) (w 0x1c1c40883ff01ba 0x203c47188e90c1e 0x207c18a8913103a 0x9c401e88170632)) (q (w 0x10ea18cc46f0032 0x3ac1a5877108b2 0x4bc00581370736 0x1e4405780c707ba) (w 0x238c47487c31572 0x2a9a1dbc5db0c4a 0x15ec40c8465087e 0x12b40ef85691646))) (q (q (w 0x57c1c181c908fe 0xedc12b8259040a 0xffc40d880d0632 0x2ae4408881d101e) (w 0x6406e8a5f0f86 0x192c47186f90e16 0xc5401e89130bb6 0xd464986988707)) (q (w 0xe7418382ff01d6 0x4bc0e5839b073e 0x2bc0af83dd07be 0x183c35d825704aa) (w 0x189432588e311d2 0xede38588d10bb6 0x2a4c128832f01cd 0x11fc58b84b113fa)))) (q (q (q (w 0x12f41db82050ad2 0xe0c40f857d0b4e 0x183c47187070df2 0x202c3d788130bba) (w 0xffc40d880d1226 0x204418a881d101e 0xf43e18ab90f22 0x9c400c80dd14be)) (q (w 0x2a197c46f0032 0x10b41a585790446 0x2ae40e5818f149a 0x244c3e185db0c96) (w 0x2c5c0af803d062a 0x12242ee801914be 0x93406e8319065e 0x64408880f07fe))) (q (q (w 0xf418a881d1226 0xc6406e832f0912 0x5a44a4401988de 0x216c41a886300d2) (w 0xf640287a30fde 0x2daa06eca9f0031 0x11bc61b424d82d2 0x211c6468c14862b)) (q (w 0x20ac42487e5109a 0xcbe034865c8633 0xcbc3cc43838182 0xcbe0cc82090562) (w 0x3721dbc0c10629 0x20c21f1c01904f6 0x30461b443180d2 0x1e7c104846f0496)))))))) (q (q (q (q (q (q (q (w 0x8243fb445f9002 0x30dc2bd8a670ad2 0x128c25e88c70b6e 0x181c0b4845f0902) (w 0x11ee47186f91322 0x1a42378367186d 0x1fcc24085190f1a 0x1eac3ef87e10fd6)) (q (w 0x28044ba847b0fb6 0x176c325803d0b3e 0x824630897c86cf 0x1fa442b885b08f7) (w 0x181c22f44ad8ffe 0x4b44a244b391c6 0x72c4f5824b0ad2 0x1be430381990412))) (q (q (w 0x13462ed864b11c6 0x13443fb8c8d0629 0xc560b484b30902 0x1e3454080690395) (w 0x15a42878341041a 0x12042be84eb09de 0x1fac3f887f30332 0x1f6c3f387df0fc2)) (q (w 0x25d447186f9062a 0xf42ed864b1402 0x176c32584ad06ce 0x1dfc09b879e807b) (w 0x8dc1168c8e862b 0x2dac18a43678b6e 0x12b6471899102d2 0x120425083051731)))) (q (q (q (w 0x264425687e10fd6 0x4dc3ce44ad91c6 0x20fa256c4ad0efa 0x238c4c88b6f08de) (w 0x12b43f7885b106a 0x1d44dd8367097a 0x20f449a88ee8967 0x210c25f806912aa)) (q (w 0x21043cb8777171a 0x323423784bd0bba 0x1dd2268c60f0e26 0x27c42688795026e) (w 0x8141528c8e89a3 0x15f422485690b96 0x13443f887f30eda 0x1c4c25684b30902))) (q (q (w 0xc5447186f90c1e 0x641f1803d13e2 0x31842e544ad80ea 0x217c3be857d0892) (w 0x183c38984ad10ba 0xf8c01e89f10966 0x1a42256c01900ea 0x20fc3d183ff060a)) (q (w 0x21bc42d883508de 0xf425984ad0fde 0x9ec1f180750032 0xf603a83190032) (w 0x11bc61b83830f4d 0x5a440481990412 0x2a6c3d343198fe6 0x219c18c89bb0707))))) (q (q (q (q (w 0x179442f88711072 0x5a4197431981ca 0x1a462d82e2865f 0x128c367864b0f32) (w 0xcbc3fd8367097a 0x213442381690902 0xc6441588490fca 0xf8c01e80e50502)) (q (w 0x1dfa01ec0750032 0x2f3c09b825d13f2 0x11bc61b879f0182 0x20043f588e30c0e) (w 0x1dbc09b878e8633 0xcbc13d847a865f 0x1d400c83191566 0x2acc09b876c8633))) (q (q (w 0xc6600c83190f1a 0xd9e23d825d179d 0x9400d8a6b07bd 0x12ec58b825d05fa) (w 0x117c060815f179e 0x1fac2378c370f3e 0x23a430385dd1002 0x25142d4445f91c6)) (q (w 0x9c25e83b70f4a 0x11ec12e8281179e 0x183c38380750bba 0xcba1dbc8e30c0e) (w 0x117c00c83b71566 0xc66247803d0632 0xde41be80850e5d 0x2c5c60c82fd0036)))) (q (q (q (w 0x72c0ef815f0976 0x664034846f038e 0xc643ed87e10f1a 0x1c2c32588d108be) (w 0x123c03a85dd0bb6 0xae445e4319807a 0x117e15b88bc876f 0xc6618c847b8032)) (q (w 0x1a445881df1355 0x642ed864b0f46 0xc644318805106a 0x4dc3d144ad80ea) (w 0xc6425683b70f06 0xac41b343198032 0x238c30380190ff6 0x21343f280751092))) (q (q (w 0xc6600c845f0632 0xd9e4338a1510c9 0x30ea1dbca15106d 0x10ec076897912c6) (w 0xd3455981050f0a 0x23cc00280071176 0x19740af8429162e 0x8242378c370182)) (q (w 0x201c488895100d2 0x177450a890f0fe2 0x17ac2f2836700ea 0x64247803d0632) (w 0xc642f58019076e 0x394165886c800f 0x21ba082c5e50bde 0x17ac0828007142a)))))) (q (q (q (q (q (w 0xc6401e848f0032 0x1de40768c38800f 0xac43cc80691566 0x213410481991056) (w 0x178c165884a869b 0x1fea165c85101ca 0x1c42487e5069a 0x412003c0750032)) (q (w 0xf400383190e5a 0x9a082c019091e 0x106413d8b590a9a 0x177415d85111222) (w 0x1c08282cb091e 0x64247803d0632 0xf609b8784800f 0x41609b81410e51))) (q (q (w 0xb2e2c782290ae5 0xb7c16580ad0915 0x8dc2b942cb8502 0x22d418a43198452) (w 0x1642ed864b020a 0x77c1008ab300ea 0x6413d801905c6 0xd3416580e4869b)) (q (w 0xb2e1f180070032 0x21b21a6cab30031 0xe0a1dbc5ef0bca 0x6645178b070a32) (w 0x28044ba8315065e 0xc6423f83b700ea 0x641a688bd054a 0xb2e1f182cb000e)))) (q (q (q (w 0x1c00c82b7193d 0x3b43cc42cb8596 0xa943bc8a2f069b 0x29e41708ab301ca) (w 0xd3433644198ff6 0x16c16f8779054a 0x80439b827b1566 0x664548841903be)) (q (w 0x11fc618434d8ff6 0x6413d82df0632 0xd344258a9110a2 0x1d400c87fb0332) (w 0xb2c424882b000e 0x9d4171400788f6 0x4140a4872a8597 0x5262368ab3020b))) (q (q (w 0x64003834d84ea 0x1fdc034878e8833 0xe1c4c787a68877 0xa445828b070252) (w 0x71437a864311b6 0x12b621d819915d2 0x2c145838387131d 0x19b4097878e8967)) (q (w 0x23dc37483830966 0x12b40e486490c82 0x12ce03487a6895b 0x2dc405784ad0629) (w 0x77c5598c7502be 0x1d416f82e3054a 0xf8c00c800704ea 0xf8e00c845f0832))))) (q (q (q (q (w 0x77c3368ab31611 0x16c16f82e3054a 0x106613a846d0e6e 0x1d420c892d0ff5) (w 0x176a20cc8490032 0xa944288ae90bc6 0x66413a82df1522 0x21243fd82cb03be)) (q (w 0x20ac20c884b0032 0x1e1f18075000e 0x1a165c1330e6d 0x52400c400788f6) (w 0xf8e09987788293 0x106639b87991566 0x52600c846d0292 0x151c4d08a650f49))) (q (q (w 0x1e8463e8a8d0b9a 0x233c3c487a70f26 0x1c4c3858609114e 0x1e0222fc3b70c1e) (w 0x1a41c18137116e 0x2be223dc2a508be 0x30dc559847b070e 0x1d417181df05be)) (q (w 0x11bc06e81490032 0x4dc559877488f7 0x11ee00c847b0f2a 0x11fc24485691099) (w 0x1804507832d1802 0xa2c0c7819102ce 0x71c0e480f101de 0x23dc32586f9025e)))) (q (q (q (w 0xac445385db11c6 0x211c41087b30bba 0x20ac3cc806911de 0x1fec3f2884b0bc6) (w 0x52406e847b10a2 0x1d400382e303be 0xb2c3bc40078032 0x1a06ec1050f32)) (q (w 0x6459b801904f6 0x72a003c01904f6 0xd3420c41498c8e 0x64003827508da) (w 0x1e5c1c3845e8597 0x2ec21a6c7950f42 0x1e0403481c9110e 0xe0c1a681370eea))) (q (q (w 0x1c13a81df00ea 0x22a4097434d8032 0x1de403480ed0392 0xd3441587fb0f32) (w 0x8a40af8257015e 0x9d41628ab318ea 0xb2c1528019000e 0x2e42165c1df00ea)) (q (w 0x1c13a82cb0452 0x1b1c61f42cb8032 0xb2c171434d84ae 0xb7c00c800704ea) (w 0x2cdc00c800704ea 0x1e00c800704ea 0x175200cc5911681 0x1d42165c5971906))))))) (q (q (q (q (q (q (w 0x2d7a20cc143027a 0x9bc16f445f8286 0x4f409b874488f7 0x1d1c0a38766895b) (w 0xc1442c4147895a 0xb2e23782ca89a3 0x51a288c4190f21 0x6f400385218586)) (q (w 0x5040a6452388f6 0x1cac09e8726829b 0x148c2884567829a 0x6a2288c1bd000e) (w 0x2a291c52d0a3e 0x286a069c0d101a6 0x6644334595861e 0x183c49b45bd9012))) (q (q (w 0xfc421083f48bdb 0x17ce25f85ec8843 0x1a0a309c2c314e1 0x132460b46418586) (w 0xe1c51d84651862 0x126401f879f0332 0x1e843d3879b0f26 0x157432087a50c26)) (q (w 0x183c2e187ce8c8f 0xe1c25f889708ca 0x1924323879c8c93 0x184c3d086410f4a) (w 0x191e09e87a70f1e 0xb0c532898705b5 0x110437487070b4e 0x2724232860f04ba)))) (q (q (q (w 0x1e9432387a3128a 0x184c3d083870c82 0x36c0a3814d0e56 0x1e543d387890f26) (w 0xc3c3cf414d827a 0x1e9432081468c27 0x4f406d814d081a 0x19060f1815c829b)) (q (w 0x53406d89f9028d 0x2dec3d0414d84de 0x36c4f881468c8f 0x26f20a6c26f029a) (w 0xb7a1f3c02507ce 0x66462a45218a42 0x2acc3bf876f18ea 0xb7c17181df0a42))) (q (q (w 0xb34288830f026e 0x14407e811a8a43 0x30ac11b86828cdb 0x1b360cc8ada8d33) (w 0x14aa367c0c7138d 0x14544f0452b89a6 0x9ac333862d05e6 0x1c1c38e85ed0b06)) (q (w 0x183c37484bf139e 0x1b6625f8c888dab 0x286a36fc1bd18d1 0x148629081bd135a) (w 0x1cec39e850916a5 0x2e5457946ed8e86 0x2cba377c86910c2 0x15f457846f58a12))))) (q (q (q (q (w 0x217c42d88570e47 0x2acc3a3472790b2 0x1cb6290814d0e53 0xabc44487150f41) (w 0x1e7c39687670892 0x1e9c1668511007e 0x184a01fc5210f1e 0x1e8430787131316)) (q (w 0x2f243d382af0d32 0x2a8c3b38449055e 0xb34288803f0f46 0xfe290878f0f4e) (w 0x11b426d46138dbe 0x1bc42db841b020a 0x2f142e587a50af6 0x1cb43b38449055e))) (q (q (w 0x184c3d1860f0e26 0x1d1c3c787a7007e 0xfe137814d0a42 0x1d1c256826f0e59) (w 0x12044b64521829a 0x9d454f803e8c27 0x142438b403f8a42 0x24040118b8e8a43)) (q (w 0xae41098ba904aa 0x9bc4f8803e8d33 0x296421244ad895a 0x2cda36fc2f9068e) (w 0xfc25686f184ea 0x12b43788746895b 0x225a01fc14d007e 0x1184003414d8afa)))) (q (q (q (w 0x11862378a10800f 0x30020f6c1bd03d9 0x8f464244ad82aa 0x1cb629b88c28e2b) (w 0x2972397c469122d 0x9cc5c1473b8a5e 0x1dde2348bee8e97 0xe623bfc5e3139d)) (q (w 0x17a45a943998a6e 0x1ea61178b708f17 0x1b82267c493099d 0x125428d46e1892a) (w 0x161e24a85868a37 0x32323d5c1591365 0x17ac55f47c988d2 0x1f7e2f889c08f9f))) (q (q (w 0x265a3f0c5351745 0x178c38845f18be2 0x1b7e35f86de8e23 0x2162234c469152d) (w 0x2672377c86b0dde 0x1d7c435883d172a 0x175445d8aee8fcf 0x2a7a3f8c8f30fdf)) (q (w 0x1424424480184de 0x169c53285c8900b 0x2f1444288f50896 0x15f415788e31402) (w 0x143c1ce86e69083 0x120433586bd0a1a 0x143638586dd0afa 0x1e721e8c0ff07a1)))))) (q (q (q (q (q (w 0x1ab43c546e796ea 0x18243c546ad8a12 0x4c434c877890af 0x213c3ac89d504ba) (w 0x1e642be86f1007e 0xfc427884d10a2 0x1e8409887808d33 0x1de412e8aa28de3)) (q (w 0x1fec2c988411392 0x213c3d988511096 0x213434c803f1042 0x6145fc4699807e) (w 0x112c5e68a650b52 0x17dc2e482c30ef2 0x21443cc884b0afa 0xfc41087b31076))) (q (q (w 0x221c30787130e0e 0xb8c0ef82a50e16 0x213c34c827505be 0x112e01f884d007e) (w 0x1de234cc2c305b5 0x97416f81310586 0x1e642c987591392 0xfc427884d10a2)) (q (w 0x1cdc16183e29083 0x9d416f846d0f32 0x112c01f884107c7 0x212411485948897) (w 0x1fec2ed8ae90332 0xa9401f81bd056e 0x1a0c13b82e303be 0x2c9a225c8010896)))) (q (q (q (w 0x142428c887b0922 0x286c25785de88db 0x6f410b823718ea 0x112e137847b0896) (w 0x137a257c21f0015 0x21060bb85958a6e 0x1fe63fc83ff0ff5 0x218e42f82af0e4d)) (q (w 0xcb2436c3230b51 0x11ea43dc5350346 0x7ec06e447b856e 0x2a8a44ec9ab1117) (w 0x1cd444e88a384de 0x7f44d5444b8896 0x177a454c075113b 0xffc42141d183a2))) (q (q (w 0x7ec4d5484390a2 0x1bc6378875e916b 0x213c42886ad1091 0x1d401f884b108e) (w 0x1c8c42446ad83be 0xfc426884b10a2 0xa94427860f0e26 0x1de2391c03f05ba)) (q (w 0x84c12a48b78262 0x231e15b82e09187 0x1ab6356872300e9 0x1c8e3ff88630ef9) (w 0x12fc3c58afd1989 0x21c4240886690c7 0x218e25f88630946 0x1c9c0af86ed0de2))))) (q (q (q (q (w 0xb7c15282c318ea 0x238c37487131322 0x1ab40fd81df0c1e 0x1d043e588368de3) (w 0x1bc4439886b10ca 0x1bc635681df03f6 0x1c8c37788630dd9 0x1ba438989471322)) (q (w 0x2acc3078a0111c6 0x2e4410281fb03be 0x1bc4067825902be 0x11ec22582e30d5a) (w 0x2acc01e884e8d5b 0xb8c37886ad0f4a 0x122c564403d84de 0x2ba201ec03d0896))) (q (q (w 0x20a450d46ad8332 0x9bc01e82df0452 0xc8e4708322807b 0x3112376c3ad0869) (w 0x1b343cf46f1855e 0x4c43a746cd8f1e 0x10c40e447238ede 0x1c8c2ed864b0d5a)) (q (w 0x2e4418780750d9a 0x2cdc63a815f0452 0xb7c17182a503be 0x2434137803d0896) (w 0x1de201ec8a3007a 0xf8c3ac81311146 0x1d401e803f0f32 0x18dc0008172861f)))) (q (q (q (w 0xf8e0ac86290ca6 0x200401e8c35061d 0x20f41ff884a807b 0x1fe4403430f90d6) (w 0x112e10f8bc08863 0x308a314c09911bd 0xe1c39746ad80da 0x106620c8b5c8d9b)) (q (w 0x1c8e40f814d1035 0x72a393c17f04b1 0x20623a0c1c51922 0x276a391c8150e46) (w 0x2c845c98a3503a6 0x10620e9c2211362 0x2c6c40647cb807a 0x31c0bf898c90c7))) (q (q (w 0x1e8c0a687a682ff 0xf439181430f3a 0x232e0a187a0829b 0x53601e8723029a) (w 0x33c1f889f5134d 0x206c407857d0e47 0x223434348df903e 0x144c5e287b51046)) (q (w 0x2e2425f8b7d0996 0x7ac2a385450926 0xffc1fb88de9047 0x11cc23b882291bf) (w 0x1ba403a840b080e 0x28044a388df0c1e 0x1c8c1874823807a 0x251c4118b9510d2))))))))) (q (q (q (q (q (q (q (q (w 0x5341fb87cb1402 0x15f4284886c8e47 0x207c40d8817097e 0x202c40987af102a) (w 0x216c5d6878a9047 0x1bd43bf87bb104e 0x101c24b85a10afa 0x209447046f58816)) (q (w 0x14842e38a610f6e 0x1ba420584070dea 0x1e9c30787130e0e 0x11cc20388230286) (w 0x1c4c38386e908ee 0x1bd601e88290c1e 0xfc4430839b0da5 0x21a41878829019e))) (q (q (w 0x1c8c37a8859172a 0x5363e5814d07ee 0x2032187c8cb1031 0x1b4e40a881f0c92) (w 0x1e2c2a3838f0f8d 0x12fc43a8877112e 0x238c4c8860f0dd2 0x151c13383871072)) (q (w 0x12fc30786e90be6 0x7ac0a1879d0deb 0x1b4e03a803d0da6 0x2ec4284818910ad) (w 0x207c40b86d50be6 0x202c40987af102a 0x17cc16a86f48dab 0x20a436a81430f3a)))) (q (q (q (w 0x1f2c06d823d0da6 0x1b4e01e830f007a 0xfdc1ff83091311 0xf43e5814d0da6) (w 0xc261c3880c829b 0x240a257c4af0539 0x10344c48751019e 0x37a206c3f707fe)) (q (w 0xfc44c446d3814e 0x1e4236ac3f707fe 0x1a4419437f86fe 0x1c8e0d289e28deb) (w 0x50c3b347bb8a6a 0xdfe1bf87cb8296 0x208e114822b183e 0x209640681430f29))) (q (q (w 0x94c0af84a5060a 0x209e22c843684a7 0x94c05783dd0736 0xffc1bf8b031046) (w 0x264445386b11312 0x17cc12e84bf11c6 0x17ca129c98907fe 0x57c12e84a50afe)) (q (w 0x12fc4118a7504ae 0x94c06788e31322 0x1e72129cb030832 0x94c252c8150286) (w 0x1b3c20c42538016 0x94c01e841904e2 0xdfa0a6c14d007a 0x22642f9425381fa))))) (q (q (q (q (w 0x26405086d5094a 0x534129800b013e 0x28601e830f007a 0x1e920a6c5350d59) (w 0x28440e82538286 0x1b45cf40a1807a 0x206c20488168aff 0x279425746ad902a)) (q (w 0x1b563098816895f 0x206a42bc22d154d 0x9aa36ac8150daa 0x15f44e485a7031a) (w 0x207a135c60f0e0e 0x17e4332826b104e 0x218c1ef846b017e 0xb44c483b507fe))) (q (q (w 0x238c47487af1016 0x33c4d3426b9036 0x8f43c8826b08d7 0x10640288cab01b6) (w 0x2c0c005882306fe 0x157c2d5426b807a 0x5ac0e484a705aa 0xf7c1ed830d001e)) (q (w 0x1e4c01683ff16ea 0x2622016c1430f12 0x2644325802d08d6 0x238c2ed870711d2) (w 0x9ac0a187a30c1e 0x2c0c11e800b1046 0x1d4252841901b6 0x5fc20c402d807a)))) (q (q (q (w 0x116429186d482d7 0x974393417f891a 0x25d40bf881f1392 0x10344718a010df2) (w 0xdfc20c80c71036 0xf4050802d02d6 0x141c29681a882ff 0xaac28685c90f3e)) (q (w 0x1e4c4a287a70b4e 0x183c38987070f12 0x9ae1ff878f00ea 0x116429186130f3d) (w 0xc6c4c4430d8f46 0x1be44ba830d04d6 0x50c3d188e31402 0xb4063816b02fe))) (q (q (w 0xdfc20c80a1091a 0x280a016c03d094a 0xf6a0b5c43d0696 0x262447188e910c6) (w 0x50c5ba83e482ff 0xeb44c483ff02fe 0x5ae252816b0736 0xecc11180c70d6d)) (q (w 0x1064016816b0016 0xdfc46c803d06fe 0xac5ef402d807a 0x1b44998cab0106) (w 0x5ae0ff857f00a2 0xb60508c350059 0x1c820bfc39f06d9 0x10f2081c0090206)))))) (q (q (q (q (q (w 0x7ac2a1422387d2 0xc3638a8c6484d7 0xc6e17c83ab1331 0x159c3ac87e30f31) (w 0xf96412882a86db 0x10364248143102d 0xb0c62b446b8f3e 0x1d4409887908a1b)) (q (w 0x4ec3a2457f8ee2 0x119c0b481488c1f 0xd961b286c08293 0x28ea309c2011355) (w 0xe1c23285210b42 0x2cfc3d045a188ce 0x183e09a860e8ccb 0x22ba35bc8051095))) (q (q (w 0x2fd43bc43138626 0x76a360c37f1022 0x7fc39d46d583fe 0x147c2968a7a8e2b) (w 0x1c9e0f582d68e43 0x1d1641585eb106d 0x66465985eb1091 0x1d6233828300ea)) (q (w 0x1d9a3f1c62106d9 0x15fc3078747028a 0x35638780d4828b 0x6b22bfc1791539) (w 0x179441c460f80a2 0x3314275470f9056 0x2142402c8391062 0x68400548238d6e)))) (q (q (q (w 0x21640b487ec904b 0xedc64088509063 0x94e129884e876f 0x152a41bca4b0fc9) (w 0x124452485b8a3e 0x119c1ed486d941a 0x4be233812e87b7 0xf7a23ec46708f9)) (q (w 0x119c1f043df88ce 0xf7623383dc87c3 0xde21bbc46706ed 0x119c1ba437988ce) (w 0xdee233837a86eb 0x283a43ac4671391 0x119c447487788ce 0x176e23385da911f))) (q (q (w 0x280244bc46711c5 0x119c385489988ce 0x229e2338a8a8e17 0x2a3a457c46713d5) (w 0x119c53148cb88ce 0xfb623383ec91bf 0x1022470c4671475 0x119c35e440988ce)) (q (w 0x235623388d48d7b 0x137238bc4670e2d 0x119c5d844dd88ce 0x239e2338c3091c7) (w 0x1c4247ec46712f9 0x119c629471188ce 0x1f3e23387ce9203 0x2b6a481c46718e1))))) (q (q (q (q (w 0x119c477490788ce 0x244e2338a2e91df 0x23b2288c4670a21 0x119c01f48ed88ce) (w 0x17ce23385f2807f 0x1922290c4670a41 0x119c454464988ce 0x17b623385ec9153)) (q (w 0xb201ec4670079 0x119c356402d88ce 0x28623380a08d5b 0x2ee2233c4670db1) (w 0x285443846d9803a 0x1ac41ef49178bca 0x2cc186878c9257 0x60600f8180861b))) (q (q (w 0x24b61be80570e5d 0x16e2497c0510239 0xde234ac2730d2a 0x10fc4c5493380d2) (w 0x24de52a8124926b 0x35a4a8c1430f45 0x24ea06bc0050012 0x712049c3bb0126)) (q (w 0x14bc4e9493b830a 0x6440cb893c92ab 0x7240e3816102ce 0x233c23e493d8c96) (w 0x233e2f583ff1812 0x49443c827b01d1 0x16724abc0ab00fe 0x89411d83cf13f2)))) (q (q (q (w 0x9ec5b480e901fe 0x1e0c08880530586 0x256613d82da879f 0x5c16183cf12ad) (w 0x3f4005801d0196 0x1cfc3b0881b0132 0x2abc20e401d8f06 0x2140748a950662)) (q (w 0x2a00bc017019a 0x45408c80170c66 0x9ec029805105b6 0x20d40348890802f) (w 0x894568860f09c2 0x21c42ce823b0136 0xf34208883f08b2 0x2da4542803f023e))) (q (q (w 0x21a42f780ab0586 0x7ec100807b0faa 0x14c13d801703be 0x235a00bc7830f46) (w 0x1e0c00b80998156 0x26e13d8698802f 0x5c04d80770131 0x1d8439f8783003a)) (q (w 0x1e8c09e8141026e 0x1a6200bc9511036 0x26405580df00f6 0x4dc39f878304f6) (w 0x254440d87a30282 0x1ec06f401d802e 0x266089811105b6 0x37c01582c31409))))))) (q (q (q (q (q (q (w 0x9ec04c80ab04f6 0x50409b873f0f06 0x7400b89511036 0x4f43d140178f46) (w 0x176a00bc0170ec2 0x213200ec12f0c4a 0x1c4c3ef4017802e 0xaac2ed8b4b0cf2)) (q (w 0x23d444c40998bce 0x44600489fe8137 0x21ba08ac199115d 0x2e9208cc5eb122e) (w 0xa9449a421f843e 0x8ee016881c844b 0x2042198c1770975 0x13408143cf8a22))) (q (q (w 0x82437b4103835a 0x6d4148441d82d2 0x12a424542918376 0x1446104824a8953) (w 0x1676292851f1331 0x6aa312c4d90ab1 0x116436041038206 0x4ec40841ab8762)) (q (w 0x301455446338832 0x6ae0d583b10d82 0xb3c3ff88ef0fb5 0xec6102895c859f) (w 0x1a664fe83290961 0xf8237bc6090e15 0x2b6444c473f8d62 0x8dc11485748f07)))) (q (q (q (w 0x55c0ad84ee8fab 0x1f7e034812e8fb7 0x2c2a41ac2b90c41 0x21241fc7e10436) (w 0x21a042c06f0052 0x2e021cac053072a 0x9f41e9486f845e 0x107e003841e87a7)) (q (w 0x2822438c6dd0e15 0x224628485e31696 0x235e32a8a951905 0x6060ec818103ad) (w 0x288248bc5971681 0x8fc37549358316 0x2546132888e8dd7 0x2c7449c851f0e09))) (q (q (w 0xd1c5cd47058602 0x26e04d85cc92af 0x258e1fc83fd0d0d 0x25b61c283810d0d) (w 0xc14495c92b1811 0xac03d893692e3 0x26e155809a80f7 0x1a38bc57d0e2d)) (q (w 0x1e043af8819106a 0x4dc09e81430e7a 0x95a49bc84b0282 0x12ba4bcc213045e) (w 0x5d4080897902ea 0x7360e68bba8203 0x12be29b8ae31235 0x4ee40c813b0f41))))) (q (q (q (q (w 0x406080821304b5 0x1140ee806d0405 0x1d7c137813a84b7 0x25ee12a897984e2) (w 0xa8c4bd817518f1 0x25ee1098101043e 0x1f9a4bec1431095 0x2d2c22582bf0e0e)) (q (w 0x1b1c3af800b04d2 0xa544358979069a 0x25ec0d088190356 0x1f5c24589c484d3) (w 0x6840d18a3502ee 0xa5415b8268852b 0x9a64bd810112f2 0x230a09dc13b0ebd))) (q (q (w 0x73409d444b92f2 0x112c0ba800b018e 0x4044bc81a104d2 0xfdc4c0413b92f6) (w 0x120444b89711322 0x1f5c2bc4269860a 0x9a44348221146a 0x14dc4d8883310b2)) (q (w 0x4ec4bc8101015e 0xa5410f800a8443 0xa564bc8101174e 0x9a442c81771839) (w 0x25e408080af1066 0x21a424783d50276 0x20f44308221052a 0x2a110c10101a6)))) (q (q (q (w 0x14d40d1821f0db2 0x6ac110421f8202 0x8dc0e6421f843e 0x15bc005825516ee) (w 0x7364bc813b0202 0x4040e680231185 0x2262080c21f12f2 0x276c5bb41cd8356)) (q (w 0x4ec08081a10896 0x21c4277410192f2 0x87e4df85da8277 0x22ba110c57d0ad1) (w 0x7ac0e242698412 0x3b430f812e838b 0xee41d142958de2 0x16121eac3df07c2))) (q (q (w 0xaac04d85c90786 0xd8a225cb4b0e26 0x11645cd435d86ba 0xc4e17a831286c7) (w 0xb7a2b7c18f11a9 0xcdc4ca461f844e 0xdea19bc0df01c6 0x21e41b546c780d2)) (q (w 0x1b6629a8b3c86d7 0x1e62378c3870e21 0x1d6a3f3c7a10bde 0x1d6e3ce8847027a) (w 0x10643ac86330f31 0x21a64908846907b 0x3022438c1eb131d 0x208c13548af8356)))))) (q (q (q (q (q (w 0x9ae0d588111096 0x177458b83eb0975 0x2c0c07d892e9243 0x108c2b8492f8d82) (w 0xb8c0fd810492f3 0x322a13ac14704ea 0x9dc171497b842e 0x10b43ec87d69303)) (q (w 0x177418c87d50916 0x102445483b6885b 0x1d623ecc8471092 0x1f64391834d0262) (w 0xc14216884d091a 0x11bc3cc882b1076 0x1de416281bd0bba 0x211c63a815f0586))) (q (q (w 0x9bc11482571786 0x238a1a6c26f05be 0x211c427878b0c12 0x77c11b82d9168e) (w 0xb8c16f88511096 0x141c0de88011152 0x9d216cc26f069a 0xfa13ac2d91146)) (q (w 0x1d6216cc799121e 0x184c1b6434d916e 0x1fea216c275000e 0x1d665980750bd6) (w 0x1c8e3a28a150e1d 0xb2a3a2c5e50f4d 0x1c48883b7058a 0xb2e216826f04ea)))) (q (q (q (w 0x2b21c5c38b06f1 0xc842a040ad84e6 0x2d41ef431f863e 0x27c00547d98802) (w 0x8dc0e88b6c813f 0x74601e827716ee 0x16dc19a890d09b5 0x300c13b8695045a)) (q (w 0x20aa0e8c1d1007a 0x74419ac735007e 0x20cc2f7882a83a3 0x17bc41941d183a2) (w 0x9bc63a82de8d2b 0x20ac391803e84df 0x7460e88c350e6a 0x74413a82cb0669))) (q (q (w 0xb2e22a88ba83a3 0x1cd219ac3ff0e39 0xb1400c48b782ea 0x260e5e180069177) (w 0x11424c3c8270d81 0x4640d549898582 0x1bb623786ec8233 0x6aa319c0db0c65)) (q (w 0x9c436747238e46 0x15fe29b857e931b 0xb24cac8010355 0x8d436f402d8bd6) (w 0x8ee0d5823a8dbf 0x148249ac4931269 0x17a423345218bc6 0x24e175809288cf))))) (q (q (q (q (w 0x19220bfc2eb02fd 0x17ac2d042eb8bde 0xb62cf802c8b43 0x1ab22f1c5e90be5) (w 0x178438b45f38356 0x26e2f3809a8bc3 0x25520b5c0fd02d5 0x1e322f3cb5b1626)) (q (w 0xab4562464992ce 0xf44ca80e48d5b 0xfc1a682d88e2f 0x9d439a88a3000e) (w 0xb662168c3484eb 0x1946315865103f1 0xf238bc42d0e2d 0xf638b891104ea))) (q (q (w 0x247213ac2c5142d 0x1e943d0879d0dce 0x182c09747178f2e 0x200640083b68c17) (w 0x2d1a451c9810079 0xf413b8683046e 0x1a4076860a923b 0x1a0c3d480af0f32)) (q (w 0x1fec13b8aa30ef2 0x5dc39a8801007e 0x744137815f123a 0xf413b89a9007a) (w 0x179401f447b88f6 0x11ec216870c8c17 0x2b41f388c08d07 0x286c44a852f0a56)))) (q (q (q (w 0x11ec01e827704ae 0x211c43484a284af 0x1d2c4268c2b097a 0x95c1288217045a) (w 0x72432289910d06 0x6f413b873700b6 0x8040ef815f03a2 0x16e01e88a308f6)) (q (w 0x46425e8b6b1211 0x95c12882170e96 0x26440de853910ce 0x182c25981c90c8a) (w 0x77c01e847b142a 0x1c340e8803f02be 0x11ec21688a300b6 0xb6439a403d84de))) (q (q (w 0xd3201ec47b007a 0x2c443b403f828e 0x1e643ac884f04ca 0x1d143cc405b8fca) (w 0x213c44087d28233 0x20720e8c9111096 0x19243d2425184a6 0x2064130886a84af)) (q (w 0x324369426f8fda 0xb6637a87a084ef 0x2022052c0c90149 0xaa6154876f0566) (w 0xf6a159c5911551 0xf1c21e434d860a 0x2acc06e43c78872 0x228400543e786da)))))))) (q (q (q (q (q (q (w 0x20ca216c271131a 0x3043ce447b89a2 0x21e42a844b38fd2 0xc2440c43cd879a) (w 0x8762c7821c8613 0xf6c5808b350965 0x12ce1ed86e707ba 0x229212dc1a504b5)) (q (w 0x2ad2268c86d035a 0x20f2295c0a708b2 0xae40a3455185c2 0x1132305c799107a) (w 0x10144b8468386b6 0x154237ac797061a 0x7ec41e45518c16 0x51c3cc45518aa2))) (q (q (w 0x1d160fd88c68c17 0x20fc196474b8d82 0x2b040ff829b0016 0x22ac29a83a50d6a) (w 0x1e6214dc283037a 0x1c444c586b588ea 0x2bc12382d505a2 0xa447a860701be)) (q (w 0x1e340058899112e 0x8141098219044e 0x114405587910356 0x1e7c3d387450f42) (w 0x1d2c15e868d0536 0x2ebc19b429b8aa2 0x24e408f80530432 0x7fc07f811b053a)))) (q (q (q (w 0x1544055829b0a62 0xa6e3a582bd0d1a 0x1e3412b80af10ed 0x24e4102821301be) (w 0x6ac48b80ff17a2 0x1f8219bc0ab057a 0x2c7400580df0046 0xa0c0de88ab1582)) (q (w 0x1d140ff807b066e 0x1ee05582bd0d1a 0xe945a0822d1311 0x14ac51c80d881bf) (w 0xac5aa8c77010a 0x116c52a836b0b6a 0x21219bc5310156 0x2ad42cd800b0b6a))) (q (q (w 0x1ec06f83371396 0xa6c15e868d0156 0x1d1a03dc5510e96 0xf3454340df8dea) (w 0x1a1214dc4d30a5e 0x12044754337831e 0x8c4070436b860a 0x664489423181ce)) (q (w 0x114618383d4874b 0x297a22dc1eb0a89 0x7b45da452b84f2 0x2cda2a8c8190e66) (w 0x317c2fe468584fa 0x522346c25f14ee 0x2ffa37ac19700c2 0xd6427447458176))))) (q (q (q (q (w 0x614251435986a2 0x8fc33a44e9831a 0x2d2c47e89070cee 0x16e23a5c2ab0332) (w 0x604003408b8116 0x66444f47a98bba 0x1f8634d837a8fa7 0x29223f4c5331631)) (q (w 0x932400c46f075a 0xadc58f4809897e 0x21b62c588d6907f 0x22565528b6505f5) (w 0x228e2988b7303b5 0x7b640c81ed131d 0x38237bc6f70a8d 0x129444040e1878a))) (q (q (w 0x6ac0f586f708ce 0x25f43d0425384a6 0xf72129c253078b 0x9c465644678d62) (w 0x3861e580e09103 0x6ac2f585e506cd 0x22960bc84de86cf 0x160c44783bf0b8d)) (q (w 0x19dc16b888d0d0e 0x150c2648b4b0e26 0xc8a2e3cb4b0dd2 0x2b5a191c2670b4a) (w 0x14f42f045a58196 0x22ae5a586bb08fa 0x181459b82ad0edd 0x14f42e4888d0ee2)))) (q (q (q (w 0x63412e87690ef6 0x172422385448a7b 0x302c29e8a651183 0x1dec2d3818d0992) (w 0x11042be87730ed2 0x2d2c38987070dd2 0x306c3b6418d8bd2 0x1dc428a853d807a)) (q (w 0x302c1918a611182 0x1c4c0c6840b08e2 0x1dec5a586e90e0e 0x15f42f487730ed2) (w 0x14f43b8418d8882 0x1dec3b782a9055a 0x1e12154c5c10ed2 0x111c388453d90ea))) (q (q (w 0x1be41d084831122 0x16a45cb84cb112e 0x1b0c3518b4b0e0e 0x11c46058bf70c46) (w 0x63429e83ff0816 0x1da43bd8441088a 0x1e142be85e90ee6 0x29942d4418d8ef2)) (q (w 0xad21d0c57d0bd2 0xe8419182a90506 0x145428986870ce6 0x2f1c2f086e90e26) (w 0x1dcc3b4877b1696 0x2d2c383857d0bd2 0x1e142f484070816 0x1f42154c18d0ef2)))))) (q (q (q (q (q (w 0x6341548b4b1156 0x1e142be85e90ef2 0x227c62e8c0e831b 0x1212154c1991162) (w 0x5743188c5d0292 0xaa40f181e70bfa 0x1de2154c1990a32 0x23843d042b58bca)) (q (w 0x14dc19843238f4e 0xe8602b83788663 0x112a205c89b15f9 0x193c2b084478e06) (w 0x1b7428484eb185a 0x112e155889111c6 0x150a223c64f088d 0x30b422585611972))) (q (q (w 0x238c36e860909d6 0xd5c15588910786 0x22fa238c5090136 0x97c1ab8471064a) (w 0x182433a87110a86 0xf0c2ed867911c6 0x142404d82ab1122 0x11c6237870c86af)) (q (w 0x4f43b08007002d 0xe8a00bc84d0f46 0xffc1ef4515877a 0x14c436a4519860a) (w 0x173e2e789648a7b 0x152a2f4c72110b5 0x2bd4505463194f6 0x50c0a087611036)))) (q (q (q (w 0x5e4268017027a 0x23c2339c6990ab1 0x5c3d14699844e 0x5d40bb802c802f) (w 0x1a8e35483d482eb 0x2f0a0e9c1d30bbd 0x1b560d18213163a 0x35a021c0431461)) (q (w 0x9c448c8c3507d6 0xf428082030a9a 0x2f0c0bb81d711e2 0x246c023806d0a6e) (w 0x46c0a243eb8016 0x25c63a807100ee 0x10c1f58009018e 0x14dc0bb891b03ae))) (q (q (w 0x20f2004c8f1007a 0x240d2800b018e 0x17b2004c03d11e2 0x12f4139881d080a) (w 0x1fa425b8751101e 0x2401280cb1656 0x6ac4788bc304ba 0x18ca004c177007a)) (q (w 0x1c601e8791007a 0xf43e182150011 0xa5408d8770812f 0x15c021803b103e) (w 0x96c3c8891b16ce 0x8a411580af034a 0x25c1168a750016 0x8143fa853702ee))))) (q (q (q (w 0x1c43a885a50012 0x2601e87c30daa 0x2484111403b969e 0xcc429b8177162e) (w 0xf43e18009091e 0x1240268a75000a 0x14dc0bb803b1556 0x84c01e87c30012)) (q (w 0x2c63a86288077 0x4e43c840438342 0x7fc13887330ea2 0x10c26f81af008a) (w 0x23c45e180250a6e 0x2424783310076 0x9601e87c302ee 0x1f0c01d82731785))) (q (w 0xdb2012c025007a 0x7fc2578b17019e 0x75c004848f09be 0x1f0c29b8177004a) (w 0x3b807a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(3,14966702233),(4,1058472918306521134),(10,10847144907794660253719),(11,1982578),(12,1139544312495554748),(14,576477796478664718),(18,8929264563806135648302),(19,8781695141208057626798),(22,8486502173637977514081),(29,74962330080670813625253934),(30,1581239),(31,10470227999),(34,1071953480082833547),(44,9664061455),(45,9150404799263593463858),(58,9150639005139001679915),(61,102816082436126),(64,1139547611231772903),(66,7674638264415126954119),(69,1121530463943147736),(73,2028471242300489109506482273075206),(76,20771641885506027784754795814830170146),(77,563009333223759931),(79,98416693690502),(80,614090803521227667738425557089),(81,9187437916593593720982),(82,64987511238522682488291475),(84,64383048328715367900954771),(86,1121529914053157047),(89,963870386016215063),(94,117570471175457090184601610),(105,118209782145162),(106,67103352950441142543343768),(107,117657945956491),(110,1278096),(111,529893348547321948971647754270),(112,959382729375531144),(114,16913465473),(122,163425615864559321056148537350),(128,1080966727188471920),(129,8929278096048381083819),(130,10470162529),(136,1071953480082743435),(138,4722848400468722704410),(140,16912490526),(151,1288046537603203086),(157,576519582752784426),(163,10470228065),(164,4722830383870988599310),(166,1058442681200550027),(168,1179713),(174,1819509227992186914),(177,9187564034978500509849),(181,8892118859784725340299),(183,1085497818096500936),(184,10847144907794660253702),(185,10847144912192706764806),(186,8191178623677325320289),(191,2332724718724998253256490438705158),(192,8781686107067412504746),(198,9150287690829002579996),(206,13355924648406880313355),(207,10994736881380184383498),(212,8781713157805590397102),(213,1572993),(224,134705141104736),(226,11142342363015744405542),(230,3408064),(231,100067437764751),(232,931005871798895162593184219232),(233,1094496767792570543),(234,6715407572583371096198),(246,7464521003396424265348751452274735),(249,12322934001327489499206),(250,247607352478177998044955688976),(251,277328793753403656305107025936),(263,1427402879245039072605057249968571113923797026),(264,1378164162030886930),(270,136905507037410),(271,576490992228941846),(272,13651153631026661310514),(274,14020520895449146466411),(280,118757524684936),(282,1139541563380875469),(285,614087780911395617997314596928),(294,108203104088588605979025455),(295,12027736546106740891654),(296,16644571256),(297,74962256289195862197280815),(299,1116998272918429726),(301,72544330885508313522684043),(308,4722884429266077171738),(309,911200040096166707217247764527),(311,9150666030035837517881),(314,139104530170049),(315,7932928700348475007112),(328,1414190210337841178),(332,1121530463808970968),(333,1121528813870358728),(340,2219279538096384770845379163306883088590256054524862259218),(344,122601989398551),(345,139104530170013),(346,85770565034012),(357,16980517069),(359,6125867125761287662362824324538382),(364,131948911910927),(370,139104597278907),(371,297137346941367964621597106216),(373,37783396483986388673036367),(374,3652653506969536118790),(377,14794739153262386675778),(384,16980476089),(388,1080969470195408960),(390,117659959230487),(391,131954281152609),(393,999917328266371207),(394,128653330301025),(396,16309305533),(397,1094503367211450581),(399,13577380161132188737607),(401,9298239935891034996766),(403,1414234198319259698),(406,9298240007917839073450),(407,102265051160634),(408,1040455772025577647),(410,113643491678320666228826199),(411,1090000867966935083),(413,7969930299079226622057),(417,1486230763086635018),(418,1486246156249423882),(422,12618036865563303231567),(427,1427417853830132464298362376892951666593497122),(428,1630361895557537869),(430,923349533773119624),(431,133605092442262),(433,1139532765072941213),(434,1085498366912733360),(435,128651518361697),(437,886401642377635721902182555727),(438,1245328),(439,129208119345182),(441,1396214294466838550),(442,1504246261309063238),(443,1504246261309063182),(444,1504246261309030414),(445,1504245711217672206),(447,12886179937),(449,16912711804),(453,12322933991431280402446),(458,8892253978219175354504),(460,1040432681274704047),(464,1504280895992488006),(465,1522279351851835410),(466,4722848401019082498074),(472,11437787517865735675935),(475,16913399937),(480,931043344366755122988932988984),(482,16107044929),(483,8929224048454000656530),(486,8892402627797499715784),(487,1004408282301333551),(488,106115422896285),(489,136905507012801),(490,103375628089502813068115986),(493,1540279456911474758),(494,1540279456911474710),(495,1540279456911376406),(496,1540278906820018198),(497,282281160255058912883243286567),(498,1572942),(499,1581200),(502,93699757690744714754973746),(503,114852565094406983399596124),(516,4722884455657577693222),(517,101252260268172000826359825),(518,128655746220063),(519,136903762043084),(520,119311441690777),(521,12618009843415447429145),(524,12886147169),(526,2353044271366085089298874074783786),(527,8228225255655572308142),(528,74961592138866218084008086),(530,8929224051753341321418),(531,15973720219),(532,1071983720075436198),(534,100617059246218),(536,1117010367815032890),(541,102258474082319),(545,1139543212648366288),(547,174245343485126069527058789795625632669730),(549,174245343485123591833296184078666555539490),(550,247617025508219547944967749660),(551,307039356319737415769300418588),(552,846853145309207049601808482311),(557,111225898279994890608189487),(558,91276076326414622486913038),(559,10201342017),(560,133605160050823),(561,100949106403997718168330257),(562,508960090381549647),(563,1932092624492707862),(564,465561775529117575319551556915063255744546),(565,15705047146),(566,4103829866168578064923504554375589977525682210),(568,16175161559),(572,2434154103344120398951144307089448),(573,1080990361923018823),(574,12987084341976316444752),(577,194620672491619),(578,194621209362531),(579,194621209395299),(594,126456722931809),(596,131407344902371),(597,16443203738),(598,1819518574713471015),(599,8523413676186657964167),(601,12618608874393092939858),(603,1089998668676251814),(614,13282160193960348811304),(615,36271648864101101610532898),(616,8966171565502290649262),(622,576493741612089370),(628,1612345298024603689),(632,1139547611231781084),(633,111225787599529900205940815),(636,15906463915),(637,100949475365906288218857546),(646,16711688349),(648,11437499272096353927190),(650,1522281003132542994),(652,103367622153040725921095702),(653,307042076882487431396084695084),(654,13429788193594314154028),(656,563013732679901276),(657,9335137998015013798062),(661,1121523313090437255),(670,1085463728604979342),(677,139104060244156),(679,130307833077937),(680,7464521003396424265348751385165871),(681,76171514199768713013952688),(691,10201727073),(695,51684530623402246461054990),(703,1040428282691068039),(704,999910181373714586),(706,1675405039932162132),(707,37480832969660159133810722),(708,112443752373287390525800498),(713,136353804386393),(714,9150666051479267565734),(716,297135834935421602510680637464),(718,9335137999114257268946),(720,37783396483988587696324687),(721,12550750362),(722,100617059246215),(727,139104932995102),(729,12322934001327489499150),(730,132505379938449),(734,9298212957725321977899),(735,136355549880537),(739,11693407059937574635498351071363698453276128509986),(743,76473561187231633413480624),(748,1139540462862303411),(749,3539072),(752,563016481593196636),(753,544997684231733304),(755,9298280541963685781680),(756,1139543212648005808),(758,576527279736946744),(760,111225344855148633803726895),(761,73148646198845033249505318),(762,14351864145614343323654),(763,14020088512500852293692),(764,14499438098204019736582),(765,14647012050793696149510),(766,1747451633954258978),(767,282280554242609088729612304402),(768,14942159955973048975366),(769,15089733908562725388294),(770,1842027226129039394),(771,3449143),(772,3481969),(773,10470227998),(774,3547451),(775,8633859946850014077069),(777,16174817425),(779,115459056443467),(782,3318043),(783,12953551027),(784,106115489980561),(785,14315123807345938333762),(786,9187564047073396990128),(787,3318049),(789,1787984030600593442),(790,1805998429110075426),(791,14499591248083033849922),(792,9335137999664952344752),(794,3186983),(796,3285287),(798,1346631267118284834),(800,122105677195625108930363426),(803,131947905556510),(804,864791192133902366),(805,3547439),(807,15089945614032249954338),(808,277328794306819489315275685904),(809,34458075451054093767082002),(810,1139547611231617208),(812,3383607),(813,163354646046384696539016463816118745096239),(814,16624574905800796888285198),(817,3547447),(818,1080992561818869790),(821,13355929156955920621615),(822,846763051541733515),(824,14942313105852063088706),(825,72846562326922615833936048),(826,11806479192865622130736),(828,3547457),(829,1058467972988420301),(830,8892389112049741201553),(831,13208413748962376736809),(832,93696068076206599713513494),(833,269901155251897008759276847132),(834,16711688379),(835,15052993570294320398402),(837,3318099),(838,64473683330876377718920003313610309666),(840,4722762847470307696671),(842,131950053171278),(844,1040433231030509718),(845,3514703),(849,123323051687096784127180818),(851,122408203798455938494070850),(853,36272091640008665385730114),(854,114852675792886373519155245),(856,3514711),(858,6241787934),(859,1080992561818869856),(860,126455515504777),(862,576524531696156754),(863,132506923581645),(864,1573020),(867,12322780866295170981919),(868,1139547611231772898),(869,990910129078771846),(870,100949475365906288218857486),(871,101167351931027),(873,6789108968389319221384),(876,1058470170803527855),(877,2973999),(878,3481963),(879,73148793795334322962219213),(880,33853944816841030470271010),(881,4237315833064222388369022851401518292576829506),(883,126449676247070),(885,59822521210098784730594229708680224808),(886,133605428486346),(887,7505115550093248009750285254524978),(888,4612194984015663063088),(889,1139540462862344349),(890,38689426612764127604891659),(891,576522881690370096),(892,3449203),(898,1139543209426755758),(900,1094503917638443206),(901,3473536),(902,16175161566),(903,16912490574),(904,563012083009585200),(906,1085494517279613073),(907,108208011521560239841525790),(908,1121530461929537689),(909,133605092835482),(910,13872496542763753201752),(911,13872496542762679066649),(912,1139543212648112304),(913,1056846),(914,684613670324084766),(915,96718788444595699669467183),(916,106113408417816),(918,1044962122311065775),(919,12322888959833724805134),(922,1425454),(925,1085494517279621265),(927,1932092074401251350),(928,11142698173774585741350),(930,11437373171306787553299),(933,316950432936816305724792897583),(941,15436284006),(949,1121529913046376658),(955,100949106358957323512569887),(959,13577366650333038387277),(961,576524531696025650),(965,13577348635934797389872),(980,8486506676690668044441),(981,2028404386284037923462673126735878),(989,129207784300683),(991,136354006221005),(992,777500098112332844916797833275),(994,16443252920),(995,2535600817311215543840439949131810),(996,316947410622438421332469669935),(997,10469777473),(998,1094496770006950035),(999,7708187196958688130282974519984208),(1001,91277847448039477437923375),(1002,16309174461),(1003,116009685147786),(1004,12618009843414642122777),(1005,199018785882147),(1007,10551893420373029634070),(1008,1932087675817869326),(1009,106115489980568),(1011,16107184158),(1012,1094503917571063974),(1015,1139543211641471164),(1016,139104395788476),(1020,963872582959571002),(1024,133605092352135),(1026,109417084915129649931599914),(1028,886401642377635721902182293551),(1041,1135039063197065312),(1042,842269349062525062),(1043,1139532765609566362),(1044,15772401839),(1048,8855473083357954695207),(1050,869297544165040273),(1051,12214345782),(1054,1573016),(1055,133603616317594),(1056,9150666051479267631279),(1057,1135024762164027481),(1067,16980345011),(1069,1139543212648104124),(1073,1035945574924869696),(1076,1053968764360220768),(1078,76473745663670222505738424),(1079,16712007869),(1080,111225787599529898595065903),(1082,563016481593032760),(1083,576491542320398358),(1084,14832836817),(1085,9298240006267967332527),(1086,264949393987743655112111964166),(1087,2941231),(1088,824245053740466312),(1089,1117019161626460249),(1090,3449209),(1091,3481903),(1092,16175128798),(1093,106114751783068),(1094,123617277192009961460531234),(1095,576527280542253112),(1096,563013732679901244),(1097,3481959),(1098,1094503917571219660),(1099,3440768),(1100,3408000),(1102,16174817455),(1103,11142297321521979711530),(1104,828762948495417479),(1105,74962293209700666021634190),(1106,74962256325246109491781767),(1107,8296332496021207130562548075782162),(1108,16174817326),(1110,1071983716048068679),(1111,3506368),(1112,11142315338119512449038),(1113,91280762051611474205589518),(1114,12953444497),(1115,100616522227758),(1116,11437526296992653131814),(1117,1139544312495554753),(1118,12953551001),(1121,102816686727334),(1122,559606930624056423382736355374),(1124,9335137999664885547210),(1125,103375628089503363965288518),(1126,851266649557827614),(1127,544988887400505424),(1128,3481935),(1129,93693927983656080322551830),(1130,24181431311148993462222862),(1132,10537361542),(1133,3416379),(1134,851266649558089786),(1135,55497419007051623021921723318199173186),(1136,563012083009781840),(1137,28455182449),(1138,8633923006042299809963),(1139,563012083009732650),(1140,3449175),(1141,13208413754460270772294),(1142,4722884429816101527578),(1143,4722830383871055749134),(1144,1040432131183337622),(1145,16980353224),(1146,3416445),(1147,3514655),(1148,1121530462063755417),(1149,1116998272918749241),(1150,4722848401019082522671),(1151,1139516821147631770),(1152,174245343079359018887799839951105105870879),(1153,4722884455657577725994),(1154,1139547611231699122),(1155,576487143736950822),(1157,1139547611231748312),(1158,15503966383),(1159,16644055070),(1160,16644964481),(1161,576493741612023834),(1162,136351656714294),(1163,1139547611030438076),(1165,1040432130981970062),(1167,1053905541636317214),(1169,923324245609709708),(1170,136354877939814),(1171,9150670558927857172656),(1172,1035930179346415643),(1173,576509136654090262),(1174,12323366372182095224911),(1175,990897483688345739),(1176,11437526291494759424041),(1177,12322785372643577421855),(1178,33853797224871843596697634),(1179,1080986518665691167),(1180,12550873242),(1181,11142090152090762821673),(1182,71946493676244855658828510660783128590),(1183,122060555313179),(1184,130307027779789),(1185,16443252924),(1186,1135043453391888414),(1187,3416435),(1188,11142315338119445266446),(1189,9150639008432972570679),(1190,13651153631026661179442),(1191,111228259463236327041671215),(1192,4722911482202137485337),(1193,13208332681418425950255),(1194,1121528813870252208),(1195,8670969634720803414173),(1196,106115489988761),(1197,1666466567536140338),(1198,11437373169657520209951),(1199,896340525985990490871921729634),(1200,837732759052410931),(1201,123314123386405015691821122),(1202,1139544862318485724),(1204,12953550905),(1205,139101174431920),(1206,123314603015258981840576578),(1207,139102986403957),(1208,4722830402015615115286),(1209,16980476124),(1210,3416427),(1211,9187564043226314096814),(1212,1099011914909606109),(1213,133602944950422),(1215,1085497268072218825),(1217,8523400165938068603033),(1218,1139544860908855483),(1219,1139532765609853082),(1220,139100771729565),(1221,14020088508102268911676),(1222,12282175635),(1224,3449191),(1225,139104396075228),(1228,1053964373361049804),(1229,1121523865061171353),(1231,8634112159971199967296),(1233,12550856861),(1234,1914056233065988110),(1236,12953518129),(1237,1581232),(1239,1581235),(1243,136905573728361),(1244,1094477526070542490),(1245,1121502422637977753),(1249,1139539913240846490),(1256,13356005721448725102666),(1259,136905506832567),(1260,1085498363892015185),(1263,1062978719843696715),(1270,13577366650333038239821),(1271,1085498363892047953),(1275,61057026490673648194666635),(1276,139101174431901),(1283,6789090952341408063623),(1285,12953452697),(1289,73148646162831639058219212),(1290,16980582593),(1294,16309305554),(1297,133606435250386),(1298,132504104411281),(1299,139104530301116),(1300,136905506881689),(1301,136905506963639),(1302,136905506963634),(1310,1950089428668301334),(1311,9335151511563212128460),(1312,122060556288027),(1313,14832697501),(1314,136905372664009),(1316,999917328870269063),(1319,6288294709540321106910483858055195),(1320,7627077366491404415415201427030088),(1321,114852675792881974466011165),(1322,139103053611165),(1324,76171182144862937690120394),(1330,309521583996843522005056110626),(1331,108202661326189092844003375),(1332,1085494518957662409),(1335,1139544862318362829),(1336,132504104698001),(1337,123615100291544634567647238),(1339,14315123796898765725730),(1340,136902151110809),(1342,2908499),(1343,14905419607257471377442),(1344,255045873673460613462607675402),(1350,12987070831177098764368),(1352,16980123801),(1354,136903761952921),(1356,106115422830749),(1357,138548935098399),(1359,16980123832),(1360,1058442130236776587),(1361,12953518237),(1362,1094503917571219669),(1364,139104597278877),(1365,71939720181062681064751242),(1366,122060556288147),(1368,12214255641),(1369,12953297049),(1371,76171292834334579537576138),(1372,105557411618831),(1373,8966176092743431536844),(1374,136905506963643),(1377,1139532765609918618),(1379,133605831139506),(1380,16309305559),(1381,102816082509963),(1382,1040432681274695830),(1383,71939609680754869359984774),(1385,71939757254709658328088714),(1386,1035928531287326854),(1390,11437499272096421175334),(1392,72846451619420630209118346),(1394,8523395679932774949014),(1395,1139532765072695450),(1397,1035927976296177703),(1398,9335146998065966678170),(1403,1071985919098724522),(1405,16107405424),(1407,9335174031211019157688),(1408,12617969311018801094687),(1409,1573008),(1414,8781492448984833540251),(1415,133605830893746),(1416,1085464278964977830),(1419,8781690634858845749382),(1422,12550873258),(1423,133603280773274),(1424,1099011915781652655),(1426,224308023312483),(1428,1053964372689502346),(1430,1058473471284658342),(1432,16175194339),(1433,9335174031211019190460),(1435,12953542840),(1436,33798608172834084806772845579603466708435012485154),(1437,1139542660073611439),(1440,1139544862251368636),(1441,8523413698176957669511),(1442,96217066512527),(1443,1121530463741853880),(1444,1058467972987986059),(1445,3383424),(1448,8781704123664945242278),(1450,7969898747490334834833),(1451,139100771664029),(1456,999920077649698973),(1457,139104597115068),(1459,1139544862318485692),(1460,1121508467938631816),(1461,13208386729564038815782),(1463,108202698242195238399959087),(1468,1040432130981437511),(1471,1035890043547951183),(1474,9002839832431151603742),(1475,128658095661235),(1477,9150639029324163661929),(1485,999920077112828061),(1488,102816619511965),(1493,842274297670328455),(1497,74961592165889465115672726),(1499,136903225057464),(1502,15200693639618629533744),(1503,122059884806219),(1505,1040432681274720431),(1507,563016481593065532),(1509,127001244287006),(1510,511805451490984386646572047264784639655970),(1511,11437499272096421175318),(1513,133605092581515),(1514,1035927975088218151),(1515,101167352037523),(1517,15975362285431414972430),(1518,1139547611231748280),(1520,8892375605650314936494),(1521,1139516821147631786),(1522,1630433370859986986),(1523,71939720181063231424749703),(1526,1085495069049110694),(1528,11437373169657520111647),(1529,106115489988665),(1531,122408351372412926619615298),(1533,6442835983),(1539,1139539910891790493),(1540,3506304),(1541,123315045737123898500644930),(1544,747804643539490373091471999016),(1545,103366643630227),(1548,8523413698179507732623),(1549,123617129618052973334986786),(1552,50180425894264476799241936069575639074),(1555,1914089222441812010),(1556,117570471193471488694116358),(1557,1121530463808970936),(1558,562985691509047338),(1559,1085494518957260905),(1561,770184260119650354),(1562,16175055023),(1563,1753174),(1568,1328616868608802850),(1569,9002857885867223261337),(1572,1139547611231649980),(1573,139102986404025),(1574,1139531664957341872),(1575,13872496542763753201720),(1579,16711688380),(1580,503638508511097502809358322311511610294306),(1582,122406174417886809864421391),(1585,12952510521),(1587,11585037196439035723823),(1589,1121528264047132851),(1590,9335174031207529119901),(1591,1121523314298642585),(1593,59485386977857125842466689593685360674),(1594,12685074598),(1597,129205167055002),(1607,1053945679448522926),(1613,1121528813870317752),(1618,990878240020308108),(1619,100615582834826),(1620,113643491624268673533354039),(1621,959353042628714636),(1622,828748653367836808),(1627,972878685119127702),(1629,136901748301977),(1631,7969822193993452159111),(1633,13208332681419566997542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569185 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14dc0bb80d1162d 0x1ccc205838a8087 0x10c005806d101a 0x8f401d859f118a) (w 0x1cb425e84990356 0x123c257833105fa 0x77c48d80570012 0x14dc0bb802503ae)) (q (w 0x2b32004c03d0f86 0x1f0c00480258d32 0x2de41ef4009807a 0x10e10b8bc28077) (w 0x246a026c03d1605 0x23c4069806d17a6 0xf43e18009042e 0x1ac401d404d809a))) (q (q (w 0x203c2028c090bda 0x9cc3a8881d009a 0x2f0c057825d04e2 0x1f0c0d5821711e2) (w 0xa7a01dc009007a 0xcf40c78439044a 0x13628489d109d6 0x6e40c5853f0b0d)) (q (w 0x1c2c4498b6b120e 0x1c6240813b06aa 0x25e08581090bed 0x34600b83ad0f81) (w 0x2242069c2af178d 0xb542a341398afa 0x1fa400b41458b52 0x88e3648016842b)))) (q (q (q (w 0x1d62112c5070135 0x664480427388be 0x82410382a8852b 0x1c2c14a864b0dba) (w 0x2b1c00b42a98bb6 0x17ac50a8762855f 0x9a449f87828663 0x312c4fc438b8412)) (q (w 0x1d421f5c459058e 0x1d4416182731286 0x29943e7440584e6 0x16a423b8473080e) (w 0x1c1c35d857d10ea 0x25a42f28b4b0e26 0x1d7c3b287530e92 0x1d441f5801714e2))) (q (q (w 0x15d2203c75904e6 0x1d8c20383ad135e 0x315c1398751080a 0x1d4416182730ea2) (w 0x1d640a3836d04e6 0x17941988764880b 0xb840fe8b3a8663 0x17bc3f244078576)) (q (w 0xcc43ac440b8fda 0x2d0427a84268663 0xc0458e8939130a 0xaec16f87050466) (w 0xfc3054301880e 0x1d650a8074884f 0x16f21b3c3671091 0x6ac03a87fb0bca))))) (q (q (q (q (w 0x1d61b38199037a 0xb7a22fc6850355 0x117c07282bb163a 0x1d60c780750356) (w 0x117e42385e510bd 0x12be3a185e50e6d 0x932198c3310355 0x1fca26fc89f10fe)) (q (w 0x6ac01e87e50bca 0x14064db84de89eb 0xf448a80c1121d 0x187c0d5453f8356) (w 0x16f6034890e8b0f 0x1c3a2f2c2e10355 0x201a314c11900d2 0x161a2f5c7fb0bd6))) (q (q (w 0xf4c24745878452 0x18ce01e84d312ee 0x6aa15ac2b50f0d 0x6ac2f2820107ce) (w 0x6ac286803e8d33 0xad2364c11901ca 0x80425782c30266 0x1b2414082e30356)) (q (w 0x6ac07281190d32 0x4ce2bc80168233 0xbec162859b0ba9 0x6aa15ac1ab0a4a) (w 0x1b6c27544af858a 0x14960b484810396 0x12bc2a588f30569 0xb7611982dc856b)))) (q (q (q (w 0x3722a5cc4d0355 0x12bc2a7854b08b2 0xe5e08c82b5072e 0x57c29f85110bd5) (w 0x29a425a8c370602 0x5c2478525124a 0x71c32285910c0e 0xe5c2e9863103be)) (q (w 0xca4257803d122a 0x28541b38075056a 0xb821cbc1190356 0xad419983970a92) (w 0xe5e08c81ab095e 0x15dc1cd853f07c1 0x2b1c61b83050b22 0x72c00b864511d2))) (q (q (w 0x122c49281690a4a 0xd9c391858700ea 0x6ac50a803d122a 0x11fc5f044b58232) (w 0x71c321897509d6 0x6f426a855903be 0x6ac01e836700ea 0xe5e25a852f072e)) (q (w 0xad61cb82b50231 0xe5e257897f0fe1 0x15ec647841d0bd5 0xe5c49284810ba6) (w 0x24541b38587037a 0x5c03a81df007a 0x16f415a8507144e 0x6ac50a84af0e46)))))) (q (q (q (q (q (w 0x323c2f543978232 0x174c2bd85690412 0xe5c1be88d509c6 0x190c4a38a27002e) (w 0x1d40de81df038e 0xf448a83670b0e 0x12bc2de82b50a0e 0x6ac08c8a150e46)) (q (w 0x12bc16e85d2872f 0xad428383970356 0x6ac08c8a150b7a 0x23945f141198e46) (w 0x200c2f787fa856b 0x1e042f7877885bb 0x1f9c0768827072f 0xa4c2b580eb0736))) (q (q (w 0x2ccc00b82dd0412 0x177401e89110816 0x236c08c8b410af6 0x77c0e38643128e) (w 0x161c2f282b500ea 0x4641db81ab037a 0x11fc2b281328527 0x4641db44b58736)) (q (w 0x221c4d481c689c7 0x149603a81ab0cde 0x2f7229fc1191221 0x82400b89050952) (w 0x102c16e8525051a 0x1d401e853f0502 0xaec15281190b0e 0x12a60d5829309c6)))) (q (q (q (w 0xe5c19881310fcd 0xa4c27182c70232 0x2fec098c4a90356 0x4c43f380690d2a) (w 0x15ec28041318232 0x14ec32d841d04ba 0x25d427784eb05d2 0x120426f86430926)) (q (w 0x2162149c59f113e 0xb7a174c8470bde 0x4645a081ab0b62 0xb7414982e9004e) (w 0x77c0988075007a 0x464599848f002e 0x6ac0de8587056a 0x102c1b381ab05c2))) (q (q (w 0xb1408c81ab007a 0xedc08c89110356 0x77c4ec40278232 0x224c0e4872f16de) (w 0x1acc357864b11a2 0xe6c233407582d2 0x13fc19e856e8233 0x1d41ef413189fa)) (q (w 0x9f43e24075860a 0x9f40d542938356 0x1c3c3148074856b 0xad42db40758a5a) (w 0x1d401342dd8526 0xad4615845f09ea 0xfdc0d58a150526 0x1d42388c3680eb))))) (q (q (q (q (w 0x11bc20f4075804e 0x9c0de82f90e1a 0xcc216ec2dd09b2 0x103c54a8c37016a) (w 0x285427a807505ba 0xa4c15a85b90356 0xa4e333826c80eb 0x1d41db82b5153d)) (q (w 0x12bc42d40758356 0x1d407280271222 0x71c19b837685bb 0x1bf437d864b11a2) (w 0x16f44bf837d03be 0x17a451382dd0e46 0x39401384af0a3e 0x17aa170c0751222))) (q (q (w 0x24542b482090602 0x5c5b3857b007a 0x147c0d584af144e 0x1d4488802701ca) (w 0x11fc09842e185c2 0xdf439185bd05c2 0x17a40ef82dd12fe 0x39428f852d095e)) (q (w 0x4c603a8911004e 0x8b40d4842b11fd 0x6ac0de85d716ce 0x244429688c90a3e) (w 0xb76013807501ca 0x6ac16e82bb0a45 0x3944888027037a 0xb1407242bb80ea)))) (q (q (q (w 0x123451381ab00ea 0x39428f81310576 0x9e01380751222 0x6ac50a86991221) (w 0x39403ac1ab058a 0x39415a82e281cb 0x9c39a81ab03fa 0xb8a013c075076e)) (q (w 0x185c4e8407584fa 0x4e440c40e59316 0x17b2098c81f102e 0x13241c2854705aa) (w 0x6ae0138b4b0dd2 0x19f2000c00108a1 0x9cc3a842b583fe 0xdfc15e8c428577))) (q (q (w 0xb7610d827f0b1e 0xb7453c89bb1115 0x51c41a836c85bb 0x20f216ec2dd107a) (w 0xae464742e1800e 0xb7400382e1028e 0x14340a3421b8436 0x1c41e800705bb)) (q (w 0xba616e883c85c3 0xb84021848b1455 0x2c0a021c2e904f2 0x7ec53c42f987ce) (w 0x14245a58bbc8663 0x50c206881f1032 0xd5c3d04337804e 0x1e7c3d3878f0f1a))))))) (q (q (q (q (q (q (w 0x1e443cd87930f12 0x163c2db84bd066e 0x167c0ef81ff04fe 0xbe419880430436) (w 0xcde01382e105d2 0x63c2bf83a103a9 0x62c225879d05ce 0xc8c388879508d2)) (q (w 0x11d423984450882 0x302404d88e90d36 0x15743d08665112e 0xcdc2378c370b3e) (w 0x1e7c3c487930f36 0x86c3c787a70086 0xba417c83310f22 0x28b20eac02705c2))) (q (q (w 0x6040c78c2d040a 0x1e3c0ea85e70916 0x10c2ee87910f4e 0xba417c83310436) (w 0xf720c0c33705c2 0x15c4045839b07ee 0x225c474858f0117 0x75601385e70916)) (q (w 0x15c0af88d3025d 0x17740c781d903ae 0x126c18f84ce83b3 0x1c4447086910316) (w 0x1ab4290847508e6 0x239c23f808b0af6 0x23d4374860703b2 0x2d2c44b88f70d62)))) (q (q (q (w 0x20646048509039a 0x207c3fa80c103aa 0x50c20687dd0f5e 0x30dc2cf83370302) (w 0xcc4021821b08de 0x9c17082e905f2 0x22e01387268087 0x19720c0c0270ded)) (q (w 0x7560ab815902aa 0x27da10dcb8b10c1 0x70c10f406d80da 0x70e01382690412) (w 0x1e9210ec4890439 0xeb400b421f8e4a 0x85e10b801685c3 0x5a174c58f002d))) (q (q (w 0x15cc00b43238b22 0xd9e2b88016866f 0x5a1bbc575002d 0x122400b43858aee) (w 0xe862ae848e872f 0x5a16bc02705ad 0x9c2d543ad8b16 0xf9e01385ac876f)) (q (w 0x16a2205c0270b4d 0xe9c00b440d804e 0xeae1d58016874f 0x5a1dac55d0769) (w 0x9c2a243b38766 0x10760138540881f 0x150a20fc0270b99 0x9c2e4442b804e))))) (q (q (q (q (w 0x112e013847c8883 0x5a228c0270b95 0x9c2a3445f8b1a 0x122638d801688fb) (w 0x5a246c55d0919 0x9c43b448f943a 0x12a627880168937 0x1a42257c9d7002d)) (q (w 0x1c2400b44df804e 0x13c60138b4a89c7 0x294227ac027111d 0x9c2ed4501804e) (w 0x14ee01388968a4b 0x302229fc0271131 0x9c3854541804e 0x15162ae8a128a87))) (q (q (w 0x5a212c55d0849 0x1f3400b4547954a 0x152e56480168a93 0x5a2a7cab7002d) (w 0x2bb400b4565957a 0x15be55d80168ad7 0x1af2204c0270811 0x2c3c00b4571804e)) (q (w 0x15d648280168ae7 0x5a107c027041d 0x118400b45779642 0x15e65e9801688c3) (w 0x5a26ec02709b9 0x9c47e435f86be 0x161e62480168aff 0x5a2c5c655002d)))) (q (q (q (w 0x2bfc00b458d98da 0x164651580168b1f 0xf02040c081002d 0x9c48043c1804e) (w 0x169e01389028b37 0x23ba2d4c027120d 0x9c37145ab804e 0x16c601389128b5b)) (q (w 0x5a2dec0270f91 0x9c47643198632 0x6600c80168b93 0x17b22e5c55d0ddd) (w 0x9c52945cd804e 0x175e2ae86de8ba7 0x2822edc55d0be5 0x9c0a440a1804e))) (q (q (w 0xc6e18d80168293 0x5a2f2c6ed002d 0x157425b45e7963e 0x17ae4dc8016896f) (w 0xb3a081c55d0205 0x242c00b42cf804e 0x9a601382688bdb 0x5a2f7c02712e1)) (q (w 0x9c09d43d387a6 0x17ce3ea80168277 0x24aa00ec0270039 0x2b400b4617804e) (w 0x18a64bc8016815b 0x1ab218fc027063d 0x1dac00b4631804e 0xf1e2ae83c68c87)))))) (q (q (q (q (q (w 0x5a13ac275002d 0x134400b42b38566 0x37e01380de89a3 0x254208ac0270229) (w 0x9c02d4655804e 0x196e01386f480b7 0x5a32ec86d002d 0x9c1d2466f907e)) (q (w 0x19f644a8016874b 0x116a1abc02706ad 0x9c2e3445b804e 0x1a46013874a8b8f) (w 0x5a223c027088d 0x74c00b46959002 0x262ae800883a7 0x512038c02700e1))) (q (q (w 0x9c14a4145804e 0xaa601382a8852b 0x5a013c0270715 0x28a400b438b9176) (w 0x1a664bd80168abb 0x5a021c043002d 0x87400b46ad9446 0x8762be840c802f)) (q (w 0x309a2ddc3f70b75 0x2daa357c5430902 0x9343ee46b3897e 0x126a35ec815102e) (w 0x82408a46c98412 0x1b6e032812e8dab 0x34a36fc1370f19 0x1b7c3b640d38892)))) (q (q (q (w 0x1a0c22046df8fca 0x14ea2fbc57d0bee 0x12f42ad468391d2 0x1b8e12e88748ab7) (w 0x1f72376cab10e99 0x2acc36f46ef906e 0x8141bb46df8dde 0x1bd61cb86288ddf)) (q (w 0x1bb237bc39b06cd 0x7fc31246df8dbe 0x1bb6374842a8c4b 0x22940bc847f12bd) (w 0x224c2a146fb80de 0x1df40a588148dfb 0x1c1607585c88297 0x1fe2384c0ed0b91))) (q (q (w 0x2b743c7470b979e 0x1bac2c4470f97e2 0x18b430286ff0dae 0x79463946eb84be) (w 0x145e28b841e8e37 0x912391c38d0895 0x25aa00ac247002a 0x8043cc814704f6)) (q (w 0xfa123c6c101ba 0x37410082471416 0x178a123c4590d82 0x70c00e472587fe) (w 0xfe22c803e8387 0x182a393c0eb0235 0x15a201fc03f08b2 0x1b02305c483095a))))) (q (q (q (q (w 0x211a396c03f1522 0x15ec377414b8296 0xe741e185708ddf 0xc9418184a0873b) (w 0xa74115811e8607 0xf0e33185248457 0x30ac10147378496 0x2c5c0d283a08e87)) (q (w 0xf3c01d47498016 0x68c1d08c18879f 0x76e2ee81d703b6 0xfdc20081c10b71) (w 0x149433c82d68383 0x4c6098881c8e97 0x1d464c588f50a7d 0x67a3b0c5090d5d))) (q (q (w 0x1a0c1ee476b836a 0x1a0e3cb87a507fe 0x106020804b0239 0x21ca025c73f0a81) (w 0x4f43a7411d9086 0x104360473f8f1e 0xf9c2be811c8083 0x8041ca411d881a)) (q (w 0x2cc41138572872b 0xf9e16185df05be 0x1ba2206c0ab0235 0x1c243fd474f89e2) (w 0x10ac25e82b707a6 0x2a8c0ef82a50ef2 0x1d3c13e82e305be 0x1e6401e87e51046)))) (q (q (q (w 0x25821e9ca151096 0xf43f2838b080e 0x313c2ca8882880f 0x1c261d0857d10ea) (w 0x1d3e0eb81fb06d9 0x77c3c58595108d 0x11fc4d5884f1096 0x15dc3a7818f09d6)) (q (w 0x101c42888230e12 0x1ba44ba824902be 0x14fc02d88850c0e 0x1d64058853b09e2) (w 0x1f9413d8233044e 0xf4424884b0f32 0x8ce12e83d3109e 0xbe21e9c57b06cd))) (q (q (w 0x8cc203c2e303f6 0xec414e4233913a 0x25721d8c2a505a2 0x115432e457791f6) (w 0xecc2f9811e88ab 0x11bc414459581f2 0x6dc09c85e68cbb 0x1d9c0ae82bd01fe)) (q (w 0x1324265844917ee 0x1e2447087110b42 0x1e9c3cc87930f36 0x191c3d087950f3e) (w 0x1ec0a847098f32 0x202c559875282a3 0x47a3a7c143027a 0x20823a9ca4301f2)))))))) (q (q (q (q (q (q (q (w 0x4dc3b9474f8e9e 0x1d3e3c988210e9e 0x11f2396c4590e59 0xaf4609476d870e) (w 0x179e15e85e68edf 0x12e22abc5b50aad 0x4f4428477389aa 0x69c5d5800a8f07)) (q (w 0x2a61d480a88f27 0x2b921d4c7830f4d 0x1e0e23782fb0cfa 0x11bc18b82e107e9) (w 0x1e0c1d383f087eb 0xaba1d3c46f0cfa 0x2bdc2bc835f013e 0xe5c29983f5074e))) (q (q (w 0x19c03085f4813f 0x330c3da42af8e9e 0x15721afc15502b6 0x1bf425143a787ee) (w 0x118e231872a87e3 0x1eec00583b3091d 0x15e62ee8397114a 0xfd401183170429)) (q (w 0xc5e0a087a08047 0xfd6499869b115d 0x206237ec1fb1031 0x1b5c26643c5878a) (w 0x1e0e029811a899b 0x92c256816d0c01 0x1e5e3a780c112ba 0x90e204824307c1)))) (q (q (q (w 0xb6a3d1c2a50519 0x720ebc1d7064e 0x21f216cc7a105b2 0x1d3c35343278e9e) (w 0x17ee3a785fa8d4f 0x1802001c74f0005 0x1d3c30146018e9e 0x113e3a7844e8c07)) (q (w 0x19c2179c74f05e5 0x1d3c31146718e9e 0x1a1e3a786868c47 0x17d2317c74f0c5d) (w 0x1d3c2fc45f58e9e 0x1f063a788a68bf3 0x237a355c74f0d55 0x1d3c22647c38e9e))) (q (q (w 0x1f163a787c6889b 0x2a023e3c74f14e5 0x1d3c10747c98e9e 0x1f363a78bcc841f) (w 0x11a23e7c74f17ed 0x1d3c60544698e9e 0x166e3a7859a8fa3 0x2f23eac74f18b9)) (q (w 0x1d3c3d540bd8e9e 0x1f9e3a78c288f57 0x3d228dc74f0a35 0x1d3c2d640f58e9e) (w 0x2663a780988b5b 0x258a3f4c74f1279 0x1d3c4b647ed8e9e 0xd5e3a783568fe3))))) (q (q (q (q (w 0xaa22e3c74f0b8d 0x1d3c14a42a98e9e 0x17de3a785f6852b 0x17aa3a7ca3d0a49) (w 0x1bbc24d45eb81fe 0xf41e746ef89ea 0x1fce5f38b50879f 0x96a3fcc5371149)) (q (w 0xa240e3425b8a6a 0x20061cd804a8513 0x85a403c20b0495 0x2b344c180c70e92) (w 0x9e448d81770a56 0x1d26003846f0bba 0x207a405c143103d 0x50c1c187651566))) (q (q (w 0x203e42887a7027a 0xd7240dc5f50c45 0x2acc1c148218052 0x160241ac13d0eca) (w 0x158c233483781fa 0x2d432a849b0a82 0x1a041db446784ca 0x1274215456384c2)) (q (w 0x127627885a90dd2 0x1bda340c06f0a79 0x1bde38e834d0af6 0xa3a0cec3410339) (w 0x80a41fc28d006a 0x17f20d2c1a500da 0x7ec2b342038bea 0x1bf22b3c2bb0eb2)))) (q (q (q (w 0xc5c39e46fd83fe 0x1fd40a1878e862f 0x202e40587a68e7b 0x20c04280510015) (w 0x2c0c5a2837f0832 0x95c43a84688107 0x137c34d86b10f12 0xdfe18283ff0a82)) (q (w 0x20e58185b50105 0x18345e782d10519 0x82429d85250c0e 0x210e057824a8833) (w 0xe4a038c0710d5d 0x1502317c62f0d3e 0x1e9a34fc3050fc2 0x2b3439a47e190ea))) (q (q (w 0xb2452a87ee909b 0x33401482308fdf 0x20e0ff80828463 0x2c0c02881111949) (w 0x4f43d241118d82 0x25bc32a485b8ec6 0x21d41d488cd007e 0x9940a3813d059a)) (q (w 0xc6a01fc03d0dbe 0x10845d9875b0a8e 0x81406a80af07da 0x11bc17083770dde) (w 0x35629286630dbe 0x9943f186550af6 0x4f442d821f007e 0x1e3a1d4c03d0dbe)))))) (q (q (q (q (q (w 0x17141b780d10e12 0x18342bd875b087e 0x149432a82eb08ca 0x216c10f879508de) (w 0x4f43d387a10dbe 0x11bc61a80d481a3 0x1954068857b007a 0x99401f83a9058e)) (q (w 0x4f40a3885b043e 0x126a01fc03d0dbe 0x34610485c918c6 0xdb201fc2dd007d) (w 0xfc20240d5916a 0x6440cb87aa807f 0x1494306828f0b62 0xfc32e8232828f))) (q (q (w 0xa3e5758736843f 0x16a163caeb0e9d 0x1a1401e83d1040a 0x1cd401e82c680b7) (w 0xe2c1548850858f 0xb1c01183a99092 0x1fec36488450f66 0x8043cc87351096)) (q (w 0xb0c3cc80b112d2 0x1d6410f89ab00b6 0x8e01e86df007e 0x212c42287b30751) (w 0xfa410a43a98ff6 0xb1c1d486ad013e 0x8c0be89690d92 0x2c4161805b0ff6)))) (q (q (q (w 0x1b7c4d582010f32 0x1cd401f8759007a 0x8e1b68427043e 0xfe3c3818d0f01) (w 0x281a02dc0bd0039 0xac3a9409f819a 0x2a058c0ab04ee 0x2ac04f80b10cda)) (q (w 0x27e161802304f6 0xb842bd822906ed 0xa94278871308a2 0x2f618a88488163) (w 0x8a0bec2e106ed 0xfc0be4215944a 0x34c058421f826e 0x1d9c3c787a50892))) (q (q (w 0x17240be40b18f32 0x87c3bc87fb01da 0xa9401e86df0162 0x8dc11488f90706) (w 0x854011827b058a 0x8c13d82df013e 0x27e011827b166e 0x59c2fe87e700b5)) (q (w 0x7240cb819102c2 0x16e292864b038e 0x27c06e8ab30045 0x27e1a485808047) (w 0x21243fd8bdb0a49 0x2c0c41084108163 0x118401185e5107a 0x105441e417d8d2a))))) (q (q (q (q (w 0x1b04230817d1486 0xc4c521417d8046 0x8c237883d0d82 0x103c3c58b7e842b) (w 0x12dc21983710a0e 0x8400f846f1492 0x2b8444082ce843f 0x12dc10f848d078a)) (q (w 0x8400f80cd000a 0x292421984f10dd2 0x9441f285250c96 0x1cd407f817d082e) (w 0x11bc02b81df00de 0x14c043821500fe 0x20f401486c10822 0x16fa002c0231606))) (q (q (w 0x10cc1b880050a9a 0x105c10a846f1492 0x1044029807f010e 0x2c0c41e80290d82) (w 0x2ac49140058046 0x10440298005003f 0x8c41e8b030d82 0x8c41e8b030462)) (q (w 0x862528846800b 0x2c0a037c73d0ff5 0xa441e417d8046 0x20f20bec02302fa) (w 0x8560118b030462 0x20f210fc7110789 0x5f411786c1195a 0x336011883d019a)))) (q (q (q (w 0xda406680ab0249 0x1b0410a88790822 0x160118005107a 0x33601186c10d96) (w 0x1b416a805b0e69 0x4a4093818f0d92 0xaac10484dd185a 0x1ecc42287991022)) (q (w 0x8c581806f0d82 0x13541888b2c80b7 0x16ac458802108d6 0x1cd402b81df039e) (w 0x16d4041807f010e 0x1b04002800b00a2 0x8c581883d0056 0xbf419d4083847a))) (q (q (w 0x15c0ef837908fa 0x2cb2043c07f010e 0x724010846b02be 0x192c01185ab0de2) (w 0x6fc421417d8a4a 0x1ebc409859b07e6 0x73e23781eb0f22 0x15c55c8c33009d)) (q (w 0x1b0402881cf02fa 0x198c01183e51606 0xa94206404f8a4a 0x1cd4036818f051a) (w 0x21c1998329009e 0x1834041830f070e 0x1494374869b0c96 0x82402d84f10a82))))))) (q (q (q (q (q (q (w 0x14005805100de 0x2c0c41e802b0d82 0x2202027c02307ca 0x114c02786df019e) (w 0x290c01584570822 0x3342448b03107a 0x1b04002800b01fa 0x10445aa404f8046)) (q (w 0x16e06480a71486 0x20f40668457009e 0x13e0118b030d82 0x3e4036c987101d) (w 0x8c360846f075e 0x33640588508107 0x20c00580fd15ce 0x1b04002846f009e))) (q (q (w 0x2ac020404f8046 0x20c066800b08b2 0x8c360883d000a 0x77c10f4041809e) (w 0x1fc03e837d0b6a 0x32ac23582fb0056 0x1441a580470692 0x8c58186c1107a)) (q (w 0x16e22b805a808f 0x29402d8229023d 0x11c00580a7075e 0x2c0c360883d000a) (w 0x13c02088d90046 0x10600280230d82 0x1e7a023c2ab178d 0x156a027c78f074a)))) (q (q (q (w 0x7fc39a405b8a0e 0x2ac15e811a80ff 0x20f402080fb0107 0x20a052c0230d82) (w 0x14052800b01ee 0x8c360883d0082 0xbec10c80a8814b 0x3dc06480a716aa)) (q (w 0x144029800b0822 0x20f43608b03014a 0x1602080050046 0x57423a81b7083d) (w 0x1f14338841d0856 0x1072011c5830efe 0x8c1c788cf0b86 0x1ba438382630816))) (q (q (w 0x14fc27885cd11ea 0x2acc3ae402387fe 0x11ac3cf80bd027a 0x64411f828c8083) (w 0x1fa415785fd0d1a 0x192c16a825f05a2 0x17ec3478344814b 0xab428b82f28153)) (q (w 0x2f613685990cce 0x1022064c1910a35 0x4ea008c0110026 0x24ea01ac035006e) (w 0xb7c15d40cf8312 0x1d6416e82ba81ef 0x70207cc46f0b26 0xdb44d581fb04fa))))) (q (q (q (q (w 0x11bc2c98c37107a 0x12ac2dc40f981f2 0x81425a40fb9272 0x46e0b48a670496) (w 0x119c0bec85b109d 0x30dc41e803d0dbe 0x1de20e0c46f01f2 0xf441e41cf88b2)) (q (w 0x150408c86ee842b 0x3e40be82650233 0x30dc36f80b50382 0xf7205ac46f042a) (w 0x221430388e90ac6 0x7061f5842682fb 0xaea07bc2c301ed 0x1b8c07b4215816a))) (q (q (w 0x3e40e084270eca 0x3de10a80b50ec6 0x2c0416f839b0be5 0x150408c86b104ba) (w 0x1d343ab876301f2 0xf405980b501ee 0x2d43a3846f042a 0x2d61d586428167)) (q (w 0x109a07bc0411091 0x2ce41e80b30a1a 0x1d0a07cc6010c75 0xe64063822d168a) (w 0x9e43a48acd1786 0x7fc39541c18166 0xdf4323838912aa 0x3c400e42158f2a)))) (q (q (q (w 0x5c431b85f900be 0x8245e7824b04c6 0x2a10cc5250cc6 0x1db20bcc1790ede) (w 0x12e40ef86fd097a 0x3fc565817903b6 0xc1c1cf821900de 0x30426f8b0105fa)) (q (w 0x50c3d783cf0fba 0x1c0de85dd07fe 0x2c0c36084990166 0x150435884f10dd2) (w 0x5e623783e5186e 0x2c5c2168aa10741 0x76e0bb85dd0b4a 0x87e23780b3000e))) (q (q (w 0x3fc06683b10bed 0x10c420183fb1312 0x126c5e7817d040a 0x87c36f88fb0182) (w 0x2c0c0bc8811108a 0x1c4c29d86c1020e 0x30dc292866309e2 0x76a0bcc25108de)) (q (w 0x20fa0edc0b308de 0x18dc2ea85f9054a 0x15ec4a2801508b2 0x13d40c380bb0186) (w 0x32a40be820915ba 0x1bc0ed86df04ae 0x1e443cc815107fe 0x6f412881790f12)))))) (q (q (q (q (q (w 0x1b0424c80b3000e 0x13c4383853b1606 0x1494331853f11b6 0x203a00ac46f186e) (w 0x11cc2dc80bd0b2e 0x36c1fb83f907fa 0x167c2378c370166 0x5e612e88130f5e)) (q (w 0xc1c0b886390525 0x92c0c2817909be 0x2cc06d8209179e 0x13c43898499037a) (w 0x3042cf85250cc6 0x5e60a1846f186e 0x1c0bc8cbb00dd 0x1b7c00a83e50166))) (q (q (w 0x5e63608b03043e 0x1e403b801f16d1 0x57c2e481dd01d6 0x92c168818f03b2) (w 0x17741048bcf0832 0x150447b80b3000e 0x30dc06085250cc6 0x14c041401f88de)) (q (w 0x1bc07f80fb152a 0x1b7c0bc8811003e 0x2c0c36080b3043e 0x256c60c4077802a) (w 0x63c0af85b903ba 0x2f3c20c824b04ba 0x198c29f89470bba 0x1e6104846f0a4a)))) (q (q (q (w 0x1b143f6833f0905 0x2ec3e0856d06ea 0xfdc03c83d707b2 0x251c2a0869b0932) (w 0x8242378c370a7e 0x20fc1a780928107 0x2a5418382ff0b92 0x1e430b83dd05a2)) (q (w 0x150435880b3179e 0x1494331853f11b6 0x1e6104846f186e 0x2cc07dc27f196d) (w 0x248c152870482f3 0x2a540558053024a 0x10fc03c80af02f2 0x1bc36f80830896))) (q (q (w 0x1e640a881c1042a 0x1dc3cd87890f22 0x2cc00383e5002a 0x13c435d8b030d82) (w 0x68c5868c7a802b 0x2ca03bc1ff0bba 0x3042884079885a 0x2a5413f81628107)) (q (w 0x8b42db41518166 0x12f40b1c27904aa 0x1024250884f02be 0x20ec059830506d6) (w 0x9e4461417988de 0xdac204884f02be 0x1eec216417d860a 0x5424680b3000e))))) (q (q (q (q (w 0x17740ff8b508347 0xdac0b182508383 0x2cc00381c1061e 0xc14204815f1606) (w 0x54252846f186e 0x128425e89a308d6 0x1b041f28481060a 0x11bc61b8015094a)) (q (w 0x14ec4c881a308d6 0x5e40e0884a82c7 0x5e642480b3000e 0x5f449b816b00f1) (w 0xc14204815f02f2 0x30dc05980071056 0x2c0c3cc884908de 0x68c43488470d82))) (q (q (w 0x5429d899102c6 0x33412b887482c7 0x249c1ff851f09be 0x7fc35f815104a2) (w 0x123405980070bba 0xc1458181630dbe 0x12942378c3707ca 0x4a43c84179802a)) (q (w 0x824134828d05a6 0x5f436c806e82fb 0x1414283818f081e 0xe1c19e872f09fa) (w 0xf940bc830f09f6 0x123405980070bba 0x1ba40b186df186e 0x236c2a0869b09e2)))) (q (q (q (w 0x54252846f0a7e 0x14f4496855882f3 0x15b20bec5dd03fe 0xcfc1a0817f0486) (w 0x5f418784fb0982 0x57c0b68493097a 0xd7c18284090942 0x1b7c61b80b3000e)) (q (w 0x1504358869b02c6 0x14ec4c8853f128e 0x12942408b0308de 0xf940bc846b002a) (w 0x1dc47d870a82f3 0x1c35f815104a2 0x17bc581848d0166 0x1b7c3cc80c11056))) (q (q (w 0x540bc884702c6 0x2f3a03bc46f186e 0x198c408801f11f6 0x30458186c10a4a) (w 0x11bc61b81790f32 0x21ea00fc1630dbe 0x2cc0038077180e 0x1de3608015091a)) (q (w 0x203c46e84590455 0x12f40be884b01ca 0x21a420484a102be 0x3fc03b83b11092) (w 0x12c1cd801f00de 0x2cc003882b060a 0x13c438988471022 0x14fc4ba85410d36))))))))) (q (q (q (q (q (q (q (q (w 0x14ec4c885250cc6 0x30458186c1002a 0x11bc61b81790f32 0xbe200ac1630dbe) (w 0x1c00a801f916a 0x7c00340158166 0x85c12a401f8166 0x54059817704e2)) (q (w 0x9fc1748c2a80ef 0x54600a80b301cb 0xb2419186f50031 0x8a00cc0150566) (w 0x18a42ea4163897e 0x5e600a83190646 0x5f619182c916cd 0x179a0d1c1ff0aad))) (q (q (w 0x7fc5a141c1802a 0x1eec1d9800b0ff2 0x1c00a83970d5a 0x1afc02a41db8166) (w 0x10bc21185790246 0x1ab40ed83190f76 0x2ac0038015072e 0x116415941238166)) (q (w 0x7762ca800a83b7 0x1c540ff8a430fe6 0x2ac2ee8b0302d6 0x5405980070d82) (w 0x1bec08881dc842b 0x168428481df087e 0xf94235830f0de2 0x14fc4ba8b0304a2)))) (q (q (q (w 0x48c10a8019101e 0x2ac00380150bba 0x10a088c6c10166 0x44400b81510032) (w 0x203a088c0150d82 0x77c0ff86750032 0x198c5f8815f16a2 0x48c2928b030cf2)) (q (w 0x204436085dd11f6 0x4443f287990ff6 0x30dc059800700ee 0x111c376407788de) (w 0x208c27884bd101e 0x9fc2db80191096 0x167c00b82e902a2 0x1ecc42287fb00ee))) (q (q (w 0x2cc00a81111022 0x111c1ab40178d82 0x540ed86c08033 0x7fc0a6807880ef) (w 0xd2c0d2814c80f3 0x9c421688a111b2 0x2c0c03c80b3000e 0x1e605980070d82)) (q (w 0xd9a088c0c10dbd 0x15ec3d4892709ee 0x12cc1db81ff0736 0x1ac438387a104ae) (w 0x150427882eb09be 0xf9401083ff060a 0x177458182510dbe 0x30dc0598007002a))))) (q (q (q (q (w 0x203c03c801708de 0x5b43e3412380ee 0x76412486a90b62 0x198c0ef83fb0746) (w 0x464025820711ee 0x126c2a085250e96 0x23ec1558111060a 0x211c415884f0fca)) (q (w 0x20443d987fb0f32 0x1e403b880f0246 0x30dc0598007002a 0x136a03bc01708de) (w 0x106c54a85b7056a 0x2cc2ae82e904fe 0xe9c2f74079802a 0x1dc03c8b028223))) (q (q (w 0x1e00b80b3000e 0x2cc28c80af0d31 0xf941288015186e 0x11bc2a086b10042) (w 0x85c0994077802e 0x206a03cc0150916 0x1a7c397834106a2 0x2e405f83fb0806)) (q (w 0xe6c025834d0256 0xd7c03b884500f2 0x14ec34d86b11322 0x8423583050a82) (w 0x1c61b825107ca 0x1e6203cc01708de 0x13d203bc07900ee 0x12cc12b839b07a6)))) (q (q (q (w 0x1504358801509be 0x8141cd813280f3 0x23ec158849b0096 0x84182807907fe) (w 0x1dc12886df07ca 0x122c2378c37002a 0x164203bc017000e 0xe9c26f4079802a)) (q (w 0x1b7c0bc80430f32 0xf94010830500f2 0x5c003848b00ee 0x54059846f186e) (w 0x1b0407f81c0800f 0x1b12003c01f000e 0x20a200ac4870c06 0x9c41cc4017800e))) (q (q (w 0x5c0d7401f83fe 0x14bc0bb80451622 0x27406c404383fe 0x11607480e30052) (w 0x126a03bc0070e19 0x1e610485c905a2 0x10aa04ec6010cad 0x1032059c493092a)) (q (w 0x12402880d718ea 0x14dc555891b004a 0x1c61a404982ee 0x173c1e48ac281af) (w 0xb2c2f4872105f6 0x180431f40d9800e 0x3a600b873481c7 0x46629980070bbd)))))) (q (q (q (q (q (w 0x1ab2091c8410e69 0x304364414d8756 0x3820a8c6df11f6 0xe743e641798052) (w 0x69627887070afa 0x13c446787130b59 0xbbc17884450afa 0x11640238850835f)) (q (w 0x1bc12886c10286 0x29a42a24047887e 0xe8416587ef05ee 0x3e40b941c1800e) (w 0x57c617811c81f3 0x1a4058894905aa 0xe8400f81c10e6a 0x192c27887070286))) (q (q (w 0x30da00fc0050a4a 0x476002806f02a2 0x1a40a8c1eb0161 0x7c42588410e6a) (w 0x11ac1f28143023a 0x1bc12886c11606 0x4641d08047107a 0x11e29b8734803f)) (q (w 0x2c5c065801b1101 0x2ae44a4815f0976 0x205c3fa83a10012 0x6e29785250c96) (w 0x1b5414a80eb00d9 0xe6c1cf83070432 0x8240608b0109be 0x1461b85410d62)))) (q (q (q (w 0x31040b9406d800e 0xfd40f381e3060e 0x206418488b11292 0x1b7c004801b1572) (w 0x20f436083ff00da 0x14943258005186e 0x207440b8811101a 0x7c3d788130fea)) (q (w 0xa32004c1190932 0x2f5c005401b832a 0x1b60038888803f 0x24320b9c0430e69) (w 0x76639a81c1800e 0x7940f083e30afd 0x2fec058894905a6 0x8f424c80430e6a))) (q (q (w 0x10e292864b108a 0x70439a8bfb02a1 0x11ac0a180431096 0x2408c806f1606) (w 0x13ac23f83368087 0x654318850f0af6 0x1c0c26583c082a3 0x1b6c02f86030f56)) (q (w 0x1c1c1538287003a 0x81c2a088f709e2 0x22c0b841db8936 0x17f435486350002) (w 0x1d2c0f781f10c9e 0x150435884f10cee 0x415581da8003 0x181c5f8806d1096))))) (q (q (q (q (w 0x1ecc42288fb0a76 0xf940a186df0182 0x10c0028c3700de 0x612880090932) (w 0x10e0aa81c50f71 0x3c4077830701f1 0xf8a07cc7df07be 0x49c1d28115036e)) (q (w 0x71c0e5818301f2 0x149447b86b10c96 0x1461b83ff115e 0x2424c880d1572) (w 0x204440e88130f5e 0x1fd401d8199047a 0xee08c8001102e 0xcf423f89d1089d))) (q (q (w 0x266421a848f069e 0x2064232843f0776 0x137c1cd82ff00da 0x30dc09b83ff1602) (w 0x7343588975000a 0x204c004880d0a82 0x204408c8817103a 0x1c000803b0fba)) (q (w 0x12c096869e8003 0x209c21c839b067a 0x3ac076877908b2 0x1f22004c007060a) (w 0x143c275403b841a 0x147409d40f9832a 0x1c0c2c4828509d6 0x1be415386050dca)))) (q (q (q (w 0x1c520412d8a76 0x10fc5e34171867a 0xe6c1438437036f 0x1be42be85710ad2) (w 0x76e00380eb0a76 0x1cd20eec5310e69 0x1c842b541ef81ae 0x1cd20f8c0071386)) (q (w 0xdc05441a38346 0x2a6397837b06a2 0x83624b84950881 0x178c2e182d50f15) (w 0x100c0d542158e3a 0x8520d5c005186e 0x27b404c844d077e 0x13c438386e90356))) (q (q (w 0x241f24099897e 0x18ba004c005186e 0x1a7c20183fb06a2 0x30dc04c85ef0e5e) (w 0xf942a0869b000a 0x49c0948009019a 0x9440108135027e 0x260a188450f66)) (q (w 0xe6c0ff859d1145 0x1f7c1f080570e6a 0x1c35888f7025e 0x856014800a83ff) (w 0x2ab421a80e101fa 0x1a7c19e84250872 0x4740ff80af0256 0x2c0c360883d0a82))))))) (q (q (q (q (q (q (w 0x4d40e787fb0012 0x840a1882b060a 0x1c0028c370002 0x4d40e786c10566) (w 0xe040a240e18286 0xf8402f817f0abe 0x1461b812f0db6 0x23dc27887070dd2)) (q (w 0x4760d585410d62 0x2ab421a81790015 0x4ac34f833d084a 0x21a45a4811d015e) (w 0x1ecc58186c1107a 0x50c09a81cf108a 0x14ec4c888eb097e 0x1461b8021060a))) (q (q (w 0x1384243411d800e 0xd7435389990d86 0x2c1ba80290702 0x261c21a80fd067a) (w 0x17bc1f080570736 0x1ac434d88f7025e 0x23ac581883d0a82 0x30dc182853b1322)) (q (w 0x1c3608549000a 0x180c1a08486828b 0xfec35387f10d86 0x1cbc34f83810dee) (w 0x51409580bf0172 0x212c475847f023a 0x30dc415830501c2 0x1ac434d84f10e0e)))) (q (q (q (w 0x1429d89910a82 0x21143d982510042 0x73c00087fb0012 0x3860668143026a) (w 0xf8402f840302fd 0xc1409785ef0db6 0x1394281846a823b 0x474095869f067a)) (q (w 0x2f1c220835b0a0e 0x1461b848d0afa 0x1ac447b84f10e26 0x4760c780210a82) (w 0x17c04a86030d45 0x23dc09786db07c2 0x139c18140958d62 0x1a4c35083450726))) (q (q (w 0x1a7c1a880390c06 0x4ac05f80b90e5e 0xc1404c811d012a 0x4d409f8005186e) (w 0x14ec4c885410d36 0x50c42287b30042 0xf9415585b109ba 0x1fec128800901c2)) (q (w 0xf52004c0010286 0x2a4354869711d2 0x49c09480ef0f8e 0xe60028c37060a) (w 0x8ec04cc0291101 0x17bc26f80af0dbe 0xffc581883d102a 0x203461b881d1022))))) (q (q (q (q (w 0x2a6003800510c6 0x600480010d82 0x27a004ca590871 0x174204fc00701fa) (w 0x15ec1cd8a3f1282 0x1ef205cc5690ada 0x55c0ad87b711ce 0x3861198734817f)) (q (w 0x19aa08ec0070cf5 0x49e3fd88510d6e 0x1c62097c31d05f5 0x180c592413588be) (w 0x25d40cc87db0276 0xbd404f413f8a7e 0x5e63df867c828b 0x10645880410161))) (q (q (w 0x2c6203828101a9 0x77c0df87a305b5 0x2c041a9809281ab 0x137c23282ff060e) (w 0x24e01b85410d62 0x12da0dfc25d080d 0x1b1430541cf85fa 0x3bc3e381910c02)) (q (w 0x1724633883f051a 0x183429d86f90412 0x7fe0b381550a4a 0x70c10cc1290511) (w 0x1cd406ac0d503fe 0x183412e8083080e 0x149424d86070c96 0x1461b80c10a76)))) (q (q (q (w 0x126401e86df0412 0xcbc559873e8387 0x70e0e181ff8ff6 0x1494306864b01a9) (w 0x824060849b04ba 0x30dc29d86070106 0x35601e86df000a 0xa403e811312b1)) (q (w 0x59c3f385fc8053 0x25243bd818303c6 0x4a407681d5038e 0x30dc292864b0182) (w 0x188a03ec199000a 0x2c0419f849507f2 0x2014093866b05fe 0x10f424283d50736))) (q (q (w 0x1f1c19e86c50d52 0x25240b3813f0fce 0x4a407880ef03aa 0x3dc0cc80c101d6) (w 0x149432585410d62 0x1461b853f12ea 0xaa441c4113800e 0xb643ef80bf105a)) (q (w 0x23dc07b80c10226 0x44e0028c370a82 0x10e422c807d15f5 0x25240b3813f067a) (w 0x3ac09480f101de 0x1f600385250c96 0x70c24c838b0225 0x44e01e86df0e6a)))))) (q (q (q (q (q (w 0x92a004c0070011 0xbec214815f08ba 0x3ac0948009068e 0x14ec30385330182) (w 0x1461b85250c96 0x4cc3eb80e68013 0x92c124820504ba 0xbec214802b02be)) (q (w 0x14cc1a583470ade 0x51456940e7872e 0x1dd43aa80e70a9e 0x2fec02c8137027a) (w 0x304004801d0fbe 0x23dc1cb85330e6a 0x30dc29d86070a82 0xce465f4009800a))) (q (q (w 0xbf42c984e3159e 0x4cc1cd804b1602 0x92c124820504ba 0x5e417d842902be) (w 0x181c0048081046a 0x3042a0853b0d62 0xe5c0028c370dbe 0x70c089814d0a66)) (q (w 0x57c0eb4009807a 0x181c24d824b04ba 0x206292860d0a76 0xbea004c1c10011) (w 0xeac1b282fd0ee6 0x1aa421e843907aa 0x59c09f87c7067a 0x1044a481df02be)))) (q (q (q (w 0x4a407880ef03aa 0x14bc060849901d6 0x192c2a086b101ee 0x1c0028c370a4a) (w 0x160401488d881cf 0x4fc3ba8755067a 0x4dc09e82010e76 0x164031805d040e)) (q (w 0x4543ef805717f6 0x30424c80e7003a 0x3dc00481c30e6a 0x1461b854111ee) (w 0xa6003803d0dbe 0xe5c0a686bf05f5 0x24386802880af 0x26003890d000e))) (q (q (w 0xfdc21884d71335 0x16cc19e80930b02 0x1461b85410d36 0x1eb43fe803d0dbe) (w 0x243fd873f065e 0x10ec00e800701d6 0xf436f80c10fee 0x1cd40048005186e)) (q (w 0xe52014c0091006 0x152417d809f042a 0x80439d8a430636 0xcbc0e18029000e) (w 0x1fec0a087310e7e 0x1cec02b40e78012 0x70c07380290402 0x243fd81410e62))))) (q (q (q (q (w 0x1bca004c007121a 0x5a4041402988b2 0x1461b86df01aa 0x15e29d8607007a) (w 0x35642982a910bd 0x11640148be50871 0x35442c40e7800e 0x6640a481d501ab)) (q (w 0x77c5f982488227 0x354093c7d302d2 0x4541d28159054a 0x14ec30381130252) (w 0xf436f85250c96 0x4a40a4807c81ab 0x93c1a1407d8332 0x1a3c344813f07aa))) (q (q (w 0x17ec2fc81270d4a 0x56410382a50006 0x4541d2806300ba 0x35403e87df003a) (w 0x181c32586df0182 0x14ec29288f70d62 0xf42a58c370a82 0x15c07b80090916)) (q (w 0xd84293407d8e6a 0x24a422c80290872 0x35600380eb0012 0x243ad8ab31251) (w 0x65419e85a68227 0x5541cd8797087a 0x1204041856d0ad2 0x1b7c0028c370412)))) (q (q (q (w 0x3bc07880eb007a 0x127c473413f800e 0x6fc4ae8bf10516 0xf400286df186e) (w 0x1c042c28520828b 0x1a2c23983f907fe 0x3040a283d509be 0x150435886df186e)) (q (w 0x181c37c813f01de 0x4fe01e80050a76 0xcc443585191065 0x20d409f875f062e) (w 0x1f4119813d01ee 0x1ac436f8c370182 0x44c01e80050a82 0x13bc1aa83428227))) (q (q (w 0xf54182849f09d6 0x5b43e386930d52 0x2f3c0ac828b01aa 0x101c12e895d17e2) (w 0x3dc07880ef0226 0x1b7c61b80c100fa 0x14ec30385410d62 0xf4002853f12ea)) (q (w 0x34606080d081ab 0x9744ae82050ae5 0x1b7c0028c37080e 0x14ec303848b007a) (w 0xf436f80d501a2 0x2403e8005186e 0x5206ac01700fb 0x154206401582b6)))))))) (q (q (q (q (q (q (w 0x7ec2b380dd0586 0x14d401e86df0102 0x15407580d080ab 0x30429a87bb0bae) (w 0x123409e8005186e 0x1c01e86df0412 0x15e02b873480ab 0x24c2d9405580aa)) (q (w 0x216442e882f07fe 0x21a068c8530f6a 0x1140158bb7022e 0x10f421c858107ee) (w 0xe1c2d9833d0126 0x24a441787390502 0x30dc42988590eb6 0x13c437481410dbe))) (q (q (w 0xf400285410d36 0x1c09480eb0012 0x5a446981488057 0x30dc01580d0808b) (w 0x142a0869b0dbe 0x1140948009007a 0x30dc060812903aa 0x14ec30387350dbe)) (q (w 0xae01e800501aa 0x128c27484bf04d9 0x1d143ea80150cd2 0x20bc3d88bd50492) (w 0x181c01e82cd05b2 0x23dc3ef853b1322 0x7402e80630a82 0x35439a802b0182)))) (q (q (q (w 0x1f4270813d00aa 0x1b7c0028c370012 0x4a4022402b807a 0x1160028c370182) (w 0x1cd40228bfb0039 0x211c29d8607002e 0x304004807d0056 0xf436f8005186e)) (q (w 0x140b18c36802f 0xa54073885e8057 0x5540b488531252 0x1b5410480eb149e) (w 0x192c29d86070332 0x2429f89750a4a 0x7f404040558e6a 0x30400b853100fb))) (q (q (w 0xf436f8005186e 0x1b7c10480f700aa 0x30403e4055807a 0xf436f8005186e) (w 0xf436f820900ae 0x15600b80550a5a 0x1b140fc848501f1 0x1f9c3e3885f0c9a)) (q (w 0x24a40b0816701ce 0x1140ea81c71292 0x30416680eb0252 0x181c0cc86df186e) (w 0x25d4292864b0a76 0x2401e80050a7e 0xa94093882e80af 0x192c02b83a50fbe))))) (q (q (q (q (w 0x14ec29288f70c0e 0x3dc44e87350a82 0x30400480170a72 0xf436f8005186e) (w 0x5ba02bc0550282 0x4d42a9855709b2 0x1f6100852d0502 0x1b4435485150a01)) (q (w 0xc1c17f87e70f8e 0x137c1ee882f01de 0x7c403e885d07fe 0x1143ad87390402) (w 0x75438386b10c0e 0x14e427885410a76 0x1b7c0028c370182 0x227439a8141007a))) (q (q (w 0x5c02a80570012 0x51a03ec12901d6 0x97427482db054a 0x8043a28249002a) (w 0x164417882d17aa 0x14ec4c88607007a 0x74034806300ba 0x1b7c0028c370182)) (q (w 0x1cd403e801d807a 0x15402b84e1113a 0x16c202ac0170012 0x6640228127054a) (w 0x149439a86070c96 0x30407b82330a76 0xf436f8005186e 0xf0c0224057908e)))) (q (q (q (w 0x1b7c00b80d70e6a 0x2402a8847007a 0xa3c104801c80b3 0x138402c889d0e6a) (w 0x1b7c060805500ae 0x2401e8005186e 0x82c1934009802e 0x2600481fe802f)) (q (w 0x3c03585f90c21 0x1e9c3198664803b 0x15e44e852280ab 0x34c38f87290ecd) (w 0x13c438387a5128a 0x118c39a40598f4e 0x1d1c53c81fd0402 0x11c461b86e70fb2))) (q (q (w 0x150434d86b100b2 0x1e3c3cc87950f3a 0x15e24680570012 0x12a02cc1fd00e9) (w 0x1d1400a80c30236 0x5a41828a670cb6 0x2644292866309c2 0x2a4406f40158a76)) (q (w 0xf43ca87a50f3a 0x174a02eca150012 0x1d6284806b8892 0x4ea03ec0070171) (w 0x1be42b6839b177e 0x10f2040c0070a76 0x1c21a4087800e 0x2e600389408127)))))) (q (q (q (q (q (w 0x2d82068c0070a91 0x1c59440d3800e 0xb6003802c81ab 0x209a050c0070141) (w 0x1c18d40d7800e 0x3be0038b9a81bb 0xf1a081c0070205 0x1c0264113800e)) (q (w 0x45e00381d2809b 0x5d2013c007004d 0x1c4ab4127800e 0x4f600383e6826b) (w 0x20da09fc00706c5 0x11ec4a94007800e 0x51e28389de828b 0x6b20a6c5350e69))) (q (q (w 0x68439a415b837a 0x5be0bb873482c7 0x2b520bac1bd15c1 0x6f40d44177837a) (w 0x60e0de852282f3 0x1cd20d0c7bb0e69 0x6f435c416b82d6 0x6b631087348353)) (q (w 0x40a0dfc1bd0c1d 0x21439a4103837a 0x4060808734810b 0x1cd20e0cbc30e69) (w 0x6f4268407b80f6 0x74e5a287348387 0x1cd20eac25b0e69 0x45c39a41d78b4a)))) (q (q (q (w 0x49e0938734822f 0x1cd20f8c8250e69 0x2d4439a41f98c4a 0x7f6340873483f7) (w 0x152012c0250e69 0x2c439a4055837a 0x16602c87348163 0x1cd20dec4070e69)) (q (w 0x1461b40498092 0x8560b4871683ff 0x1429d899101d2 0x1e9a10fc0090f3a) (w 0x8a63cd87890056 0x8ae28f824712e5 0x37c55986130209 0x1e943ce803d0f2a))) (q (q (w 0x140048799043e 0x2b7412e8a9e81bf 0x243ce81690f1e 0x9f45c283f0843f) (w 0x87c1d6822308fe 0x198c3ce80b102d2 0x243d080df0a4a 0x180c3e880bc843f)) (q (w 0x2b743a284c30982 0x6f40b48b6f00ce 0x2a3401987470502 0x191c36684fb0fb2) (w 0x1e2416687950dce 0x1aec2cf879d0f36 0x149433184f10e26 0x1a6c29d899111d2))))) (q (q (w 0x1e840ff87990a82 0x543ca422f8f4e 0x87c11780e90463 0x7fc004879d0f1e) (w 0x8c402b821f81be 0x243ce878f03fe 0x15e06f821f00b2 0x1c9412e82150379)) (w 0x1e743cc80050f42 0x1e940ff853b1322 0x598012 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(1,1805962143481282566),(2,215),(3,111064097464459),(4,12953534495),(8,517972787932028935),(10,581866276650408881920485548079),(11,2332742053813524032056022133964806),(12,170161124192880507379894968316364545515554),(13,11585037196439035723821),(14,193128923104894284342929514506),(15,828762947891314822),(16,15436611686),(17,2535600816101957642313832660918306),(18,127005875159086),(19,8117089873214856159274),(20,139104060186781),(21,309521583996816497659385143330),(22,1035928528602734689),(26,58830448975883),(28,2312457169237373635319684411908102),(29,2332732150293357322966412684484618),(30,1581239),(31,9298276037809067155484),(32,91282533294832968266014734),(33,11142914320168420458531),(34,93695551315155562946355227),(35,16040910894),(36,4746655840237035087313794199830574),(37,47834259308566),(38,940943844543340039500693594210),(39,8633913929015264264218),(42,623997044066219333335464140830),(43,1058472369222795319),(44,9150666050927297249335),(45,1085481871217631337),(46,1139537163924807866),(53,14020088505352818483229),(54,1974503),(55,12886425658),(56,307043890308155357140560953378),(58,114852565058373787259985949),(59,1974507),(60,4243043903368260173846),(61,102814068359198),(62,916152102484763147368038940722),(63,132503030603822),(64,5682115147490138669098),(65,93695994163116321102151711),(66,7674638252319962095662),(67,14094516378),(69,11806425149670160793647),(73,14765670602),(74,71282163684086375678262412946939527190),(75,14020088512500851777563),(76,6752215480241900101767),(77,563009333223759931),(78,1382623778508455942),(79,112713364906123),(80,9150666050926625734753),(81,9187437916593593720982),(82,589421233734336551205171968250938036338706),(84,9150620994037885698079),(86,1121528813870047346),(88,16711688238),(89,202317723639856),(90,136904366006386),(92,15906521293),(94,34712057846536005809471313895814696332731686862872),(95,138554169499683),(100,2515288693821337037996725352390699),(102,16913006716),(103,1360118426701742121),(104,120956816351346),(105,120960373448861),(106,128656954572938),(107,139102315061402),(108,9335137999664885137562),(110,128657626144882),(112,128655813247022),(113,1346594981489491974),(114,1121528813869801586),(115,109417121596906287424954410),(116,1925166),(119,120959836577949),(122,17530678889124769464139782),(123,1917034),(124,13356005718149585920045),(125,1121515065008398486),(128,1080966727187955758),(129,1053959972025425967),(130,10470162529),(136,75261277488164209456439318),(137,963881381267652723),(138,481917599077490714),(139,102816619053102),(140,1925351),(141,7261870192064704909931283600498710),(142,129207381934285),(145,9150666051479267631150),(147,824250549150687278),(150,33067857354168633469377840186987115144480955891746),(151,14228750409),(152,623996742056138868812214173756),(153,124258908258418),(154,1058466872469971101),(156,4612231017211802509372),(157,58830449360938),(158,132504104444018),(159,139101778436253),(162,7261696918843522156743399553032239),(163,1058470168655405131),(164,463901001343385614),(165,126456723374182),(166,16040943662),(168,940943844211168035737010921517),(173,128654337196079),(174,1819509227992186914),(177,102815813951534),(181,8892037792791872495662),(183,127005875298350),(184,14764564507),(185,8892371077308789956654),(186,72846451619420630208823343),(187,1035928529676582959),(188,8781713157805590396975),(190,1139543212647751794),(191,2332724718724998253256490438705158),(192,62129386946608),(193,9335137998015013797935),(198,9150287690829002579996),(206,13355924648407215857675),(207,10994736881380184383498),(208,129207784005678),(209,8892402629995918401582),(210,20771641890461717578116471400564064290),(212,126455045496879),(213,544997682620997697),(214,106115489734702),(215,2535600816706715727049574304112717),(219,995364245246730300),(222,12953518126),(223,8633846428353745231919),(224,1040432681274720302),(225,8633923006042634862639),(226,11142342363015744405542),(230,3408064),(231,1044962118283976775),(232,931005871798895162593184219232),(233,80274080784430),(234,8855495606857274318894),(235,100615582703662),(236,1892398),(237,4612231017210795483163),(238,16175194158),(246,7464521003396424265348751452274735),(247,1974318),(248,842267148361449518),(249,12322934001327489499206),(250,247607352478177998044955688976),(251,277328793753403656305107025936),(252,75264524673625268142874670),(253,8781704123664945168430),(254,1085458779393286190),(255,86),(257,30224768984006893808730118),(262,208915598712892),(263,18943669318712983088976300106284654626),(264,1378164162030886930),(267,12282388594),(268,91276150149420264703909915),(269,9150666053128802877545),(270,13872514559911175979064),(272,13651153631026661310514),(273,1139547610694828146),(274,1067421837338091579),(276,76166791256750864969687070),(277,16980517099),(291,16980517085),(294,108203104088588605979025455),(296,16644571256),(297,74962256289195862197280815),(299,1116998272918429726),(308,517946396431958042),(309,911200040096166707217247764527),(311,9150666030035837517881),(313,10201079832),(314,139102986444914),(328,1414190210337841178),(332,1121530463808970968),(333,1121528813870358728),(340,2535581007247792588184223685558303),(343,14351922699557398528015),(345,139102986150002),(363,1441187618913452080),(370,139104597278907),(371,297137346941367964621597106216),(374,3652653506969536118790),(380,144),(384,16980123835),(388,1080969470195408960),(390,117659959230487),(391,131954281152609),(399,1657386792527667271),(403,32342455235198897004625926),(406,9298240007917839073450),(410,113643491678320666228826199),(422,12618036865563303231567),(427,20771621603098540048385073601633976354),(428,1630361895557537869),(431,1612415116274950179),(437,886401642377635721902182555727),(439,129208119345182),(441,1396214294466838550),(443,134154512908402),(444,1504246261309030414),(447,2765553771718065055210284430848821331445276727),(449,16912711804),(450,1099002567986659442),(462,517967839459205205),(464,15705333875),(465,1522279351851835410),(466,481918149437284378),(470,139104933027954),(473,14161174642),(474,963886882650996851),(475,1693419988130136120),(482,16107700336),(486,8892402627797499715784),(488,106115422896285),(493,1540279456911474758),(495,1540279456911376406),(496,1540278906820018198),(498,1572942),(503,114852565094406983399596124),(504,57181517660198),(506,7083910055710064762911),(516,517972787932479526),(521,12618009843415447429145),(524,4243043903368260304918),(527,1711436585126035516),(531,1278104),(544,1711436585663037500),(545,1139543212648366288),(547,20771621605576233810990790560308404258),(549,1585320401323098192),(550,30226687684108831536250908),(552,1711436585662906428),(554,9335174019114646044786),(557,13577312604387119996975),(559,136905641074802),(562,508960090381549647),(564,56831271426894235268499945912483307554),(565,15705047146),(566,4103829866168578064923504554375589977525682210),(572,2434154103344120398951144307089448),(577,194620672491619),(578,194621209362531),(579,194621209395299),(582,15436898419),(583,15168323698),(589,30790016974870),(590,34156139364758386114945066),(596,1139547610761887858),(598,1819518574713471015),(599,136903292018802),(601,12618608874393092939858),(614,15053047625036465766440),(615,36271648864101101610532898),(622,32989308665882),(623,396364600662482975),(628,1612345298024603689),(632,413),(633,111225787599529900205940815),(634,66528238829624),(636,15906463915),(637,100949475365906288218857546),(640,931039717331005828323848421448),(646,16711688349),(652,103367622153040725921095702),(656,563013732679901276),(658,432),(661,1121523313090437255),(669,420),(671,416),(672,428),(673,424),(680,7464521003396424265348751385165871),(686,136903694426226),(690,136904365793394),(698,1139547610090455154),(699,6288161053426657768778425201737759),(703,481918149437308975),(707,1139547609687883890),(708,112443752373287390525800498),(709,1139547609419415666),(710,9335174000970690699378),(711,9335174029561080250482),(712,136904365760626),(716,297135834935421602510680637464),(721,12550750362),(723,517972787932512298),(724,26391433527334),(725,463901001410535438),(727,139104932995102),(728,32989308600346),(729,12322934001327489499150),(730,132505379938449),(733,1121530463204606041),(734,34760565381070958293868591),(739,170161290326085189071339062072786997805090),(740,517946946456313882),(741,7505115550093174195750185911320626),(742,66527433523256),(745,14020088505352482938909),(748,1139540462862303411),(749,70730646814484068185931814),(752,563016481593196636),(757,842273747042017394),(758,1139547610493419634),(759,463919145969901590),(760,111225344855148633803726895),(762,1751918947952836614),(766,1747451633954258978),(767,282280554242609088729612304402),(768,1823976541990764550),(769,1841990940500246534),(771,3449143),(772,3481969),(774,3547451),(782,3318043),(783,12953551027),(787,3318049),(789,1787984030600593442),(790,1805998429110075426),(792,14020088509751536082989),(798,1346631267118284834),(800,122105677195625108930363426),(803,131947905556510),(804,864791192133902366),(805,3547439),(808,277328794306819489315275685904),(809,34458075451054093767082002),(812,3383607),(813,3800385095994014294027),(817,3547447),(818,1080992561818869790),(821,13355929156955920621615),(823,106115422699634),(825,72846562326922615833936048),(826,11806479192865622130736),(831,13208413748962376736809),(833,9150548884212012007446),(834,16711688379),(835,1837523629186318408),(837,3318099),(840,37782879758955350617096239),(844,100615582826610),(845,3514703),(847,463918595677175822),(853,4427745561524495286344),(855,517973337956999210),(856,3514711),(857,108203325485551235583762470),(858,6241787934),(862,7261682063566002567025611843829807),(863,132506923581645),(864,1573020),(867,12322780866295170981919),(870,100949475365906288218857486),(871,101167351931027),(873,6789108968389319221384),(874,4243233054552609906714),(878,3481963),(879,1490998),(880,33853944816841030470271010),(883,126449676247070),(885,276899572657911084732245871725231149004965029429477410),(887,63473070155292609173970966),(888,4612194984015663063088),(892,3449203),(903,93698613726890970654892070),(904,563012083009585200),(909,3991996744684384869592983271276634569183641634),(913,12987016787981905887309),(914,4464621029226963460152),(915,846763051541692443),(918,2072797),(919,12322888959833724805134),(928,11142698173774585741350),(930,11437373171306787553299),(933,35738154893360),(936,563012083009683516),(944,4612203994514123972650),(949,10994750418568285085706),(955,100949106358957323512569887),(961,7564011833272860573841),(969,71031291813405979613388946),(971,421969577030705656456758333513648002187274),(993,6774587281134231325918179115991110),(997,10469777473),(999,14942425704640249831496),(1000,15053106169082507141192),(1001,91277847448039477437923375),(1002,14942074387581001416719),(1004,12618009843414642122777),(1007,10551893420373029634070),(1008,9297704011932350480414),(1024,116004315774998),(1027,11437499269896189689875),(1028,886401642377635721902182293551),(1041,1135039063197065312),(1048,8855473083357954695207),(1054,1573016),(1055,1414163272303001611),(1062,1040432681274490926),(1067,16980345011),(1073,1035945574924869696),(1079,16712007869),(1080,111225787599529898595065903),(1082,563016481593032760),(1090,3449209),(1091,3481903),(1094,123617277192009961460531234),(1096,563013732679901244),(1097,3481959),(1103,11142297321521979711530),(1108,16174817326),(1110,1071983716048068679),(1111,3506368),(1112,11142315338119512449038),(1113,91280762051611474205589518),(1115,100616522227758),(1116,11437526296992653131814),(1118,12953551001),(1121,102816686727334),(1125,103375628089503363965288518),(1126,851266649557827614),(1127,544988887400505424),(1128,3481935),(1136,563012083009781840),(1137,28455182449),(1139,563012083009732650),(1140,3449175),(1146,3416445),(1147,3514655),(1149,1116998272918749241),(1163,1139547611030438076),(1167,1053905541636317214),(1175,990897483688345739),(1176,11437526291494759424041),(1178,33853797224871843596697634),(1180,12550873242),(1186,1135043453391888414),(1189,9150639008432972570679),(1190,13651153631026661179442),(1191,111228259463236327041671215),(1198,11437373169657520209951),(1202,1139544862318485724),(1210,3416427),(1220,139100771729565),(1222,12282175635),(1224,3449191),(1225,139104396075228),(1231,8634112159971199967296),(1234,1914056233065988110),(1236,12953518129),(1237,1581232),(1256,13356005721448725102666),(1271,1085498363892047953),(1290,16980582593),(1313,14832697501),(1314,136905372664009),(1322,139103053611165),(1324,76171182144862937690120394),(1331,108202661326189092844003375),(1335,1139544862318362829),(1339,14315123796898765725730),(1342,2908499),(1343,14905419607257471377442),(1350,12987070831177098764368),(1354,136903761952921),(1356,106115422830749),(1357,138548935098399),(1364,139104597278877),(1372,105557411618831),(1390,11437499272096421175334),(1397,1035927976296177703),(1405,16107405424),(1408,12617969311018801094687),(1409,1573008),(1419,8781690634858845749382),(1426,224308023312483),(1436,33798608172834084806772845579603466708435012485154),(1443,1121530463741853880),(1451,139100771664029),(1457,139104597115068),(1463,108202698242195238399959087),(1475,128658095661235),(1488,102816619511965),(1509,127001244287006),(1515,101167352037523),(1526,1085495069049110694),(1528,11437373169657520111647),(1533,6442835983),(1544,747804643539490373091471999016),(1549,123617129618052973334986786),(1552,50180425894264476799241936069575639074),(1558,562985691509047338),(1580,503638508511097502809358322311511610294306),(1589,1121528264047132851),(1591,1121523314298642585),(1594,12685074598),(1613,1121528813870317752),(1619,100615582834826),(1620,113643491624268673533354039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569185 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x107a02ec00500b9 0x180c0dc82ad0fa2 0x196c26284c705da 0x22a43e98b6f14ce) (w 0x12cc28c808f0186 0xf402e87a70f2a 0x1e7c3ce879b0f12 0x149432584f10e26)) (q (w 0x15c29d899111d2 0x1e643d283ff0f1e 0x16602c81ff0012 0xa040de89a90fa5) (w 0x16437387d90e8e 0x149429d864b11d2 0x1e643ce80570f3e 0x15e0ff80090f1e))) (q (q (w 0x76402b40598232 0x77c01788b080bb 0x97430c82db01e6 0x253443a862b073e) (w 0x39c3d389450c62 0x1c4c0cc879b0f12 0x1be4292864b09e2 0x1e9429f89750a76)) (q (w 0x1d9c2bf82a501d6 0x1b542bf89310212 0x149433180f70412 0x7fc3cc87a507fe) (w 0x123c1cd868281bf 0x19ac27a847f0482 0x175428381150af6 0x39c22c802901d6)))) (q (q (q (w 0x66400282cd119a 0xffc29f897501ee 0x37c0ff87990f4a 0x2402e878f00b2) (w 0x42c02740298b82 0x9d2027c009021e 0x13c4678647048e 0x1e640ff80290ece)) (q (w 0x1e3c02c80df0f4a 0x15fa014c00900ba 0x13e1568151040a 0x13c236813d0f41) (w 0x37c38987890f4e 0x1ba407b87a50932 0x39e29f897509e2 0x174c10089ef119d))) (q (q (w 0x39c3b381050892 0x13c23687a10a5e 0x1e2424c80290f4e 0x1c4c37480f70f32) (w 0x7fc29f897509e2 0x1e3c02c80df0f4a 0xa602b800900ba 0x154035850d0ecd)) (q (w 0x1e3c3cc8a150f4e 0x16402e84f10e26 0xa602b80290012 0x2f2c24182090441) (w 0x2514242404f8932 0x13c0ae80f90c62 0x1c4c37c87cf0d86 0x14ec36e84c90996))))) (q (q (q (q (w 0x1194471802309e2 0x1e6c3c484990f2a 0x1e941ff87a70f42 0xa43c6402383fe) (w 0x7fa004c009007a 0x1e943cc87a10e4a 0x2400082570f3a 0x1fc5814029847a)) (q (w 0x63c13480eb01b2 0x1e3c246818309fe 0x147c29680090002 0x5f43e5404f8052) (w 0xa402787910f32 0x1552027c0090002 0xdfc1be8475044a 0xd3425e84f5077a))) (q (q (w 0x7fc0ef8ca907fe 0x15043a587070d62 0x1e84296879509e2 0x13c3d382ab0452) (w 0x1e943ce879104ae 0x411e878f0f32 0xdf4467404f8012 0x12f44b28443087e)) (q (w 0xffc27a85cd0af6 0x15e3a280a480ab 0x2ec1de8a7d0745 0xf7c1ed83b7090e) (w 0x224c358870714ce 0x16632f86610cb2 0x17624b84910ad1 0x2032035c0c30be9)))) (q (q (q (w 0x243fa8815002a 0x37e0a2885881b3 0x2401081690e1d 0x23407140e783fe) (w 0x3c0ab81b3033e 0x2b7412282490062 0x38e0b485ab113e 0xa9c56e816118b1)) (q (w 0x38c3ff87b50412 0xa32084c1eb0116 0x2ae4366410b9672 0x20544088819101a) (w 0x43e2a0869b0012 0x38e0f580e30115 0x1fdc2f8814709f5 0x1ac2fe413d8ff6))) (q (q (w 0x1d140c8805d0496 0x38c12f813d0412 0x227c0188157031e 0x123427081690b56) (w 0x97c085406b83d6 0x214c104810905a2 0x138403587ff0f6a 0x7fc2e0804f0b3e)) (q (w 0x20cc02b8adc80d7 0x1ee442a88031062 0x19dc11e810f00d6 0x198c32584f10dd2) (w 0x150434d85250c1a 0x7fc074853b0df2 0x2453383e480af 0x1ae0ff853b1322)))))) (q (q (q (q (q (w 0x1574254841b14a9 0x53c2f882730a0e 0x1ac423814b105e 0x36427886e90012) (w 0x13c111847f03fe 0x15c111847f01be 0x3a429d899103fe 0xe6c0494057809e)) (q (w 0x30419e804b14b2 0x204440c879103e6 0xcb2035c5410d36 0xc140358c2d031e) (w 0x3340a681ff07ca 0x24010806f0412 0x292049c48d00ae 0x1741f2810f0f12))) (q (q (w 0x5a410480830e8a 0x24010806f01ce 0x1494306866303fe 0x24e049853b0df2) (w 0x2540b280bd0935 0x4a423983fd094e 0x2a3423480c108fe 0xc243c8806b0d9a)) (q (w 0x1aec40988111032 0x1ac434d84f10e26 0x33429d89910a82 0xf94182883d01b6) (w 0x144c3e1406b83fe 0x11a423983fd0136 0x50c1878647151a 0x4ba04ac1ff060a)))) (q (q (q (w 0x144c21f844d023a 0x15ec22f844108a2 0x5b401c40a5841a 0xddc10284dd0496) (w 0x12c1cd83b9014a 0x212c3cc80c109be 0x1ac155820d012a 0x1c4c35d859f09c2)) (q (w 0x1a6c292866309e2 0x41c06685410d62 0xd7c01083050d82 0x7fc29d899107ca) (w 0x24c02b800900de 0xf9201cc14d009e 0x24010806f002a 0x1dc01c81ff0126))) (q (q (w 0x3cc001861a802b 0x137441f80bb0186 0xe6292860d0936 0x52027c00900dd) (w 0x1543f040158232 0x59c125405587fe 0x9fc64d40578186 0x57c0e7406b952a)) (q (w 0x166407880788127 0x25740aa81850f2e 0x149433180c10106 0x1be4104805d03fe) (w 0xb5401c40798a76 0x1e843c482ab06ae 0x15f407c80790f22 0x1742b4853f12ea))))) (q (q (q (q (w 0x1be4240856d073e 0x20e0ff82090a76 0x20c066872d00f9 0x1204104810701b6) (w 0x8402786c1107a 0x14ec37c800908d6 0x44a2407d802a 0x5b410140838012)) (q (w 0x1024250839f030e 0x218c07c819d0ada 0x207c4068817133e 0x25d44c887af102a) (w 0x1be4104805d0a7e 0x76403e40958a76 0x17542bd802680fb 0x207c152877108b2))) (q (q (w 0x66436a857f01da 0x205c3c882090552 0x1fd43d788131032 0x9e00a807d0012) (w 0x7b2021c1570085 0x29640c87330722 0x47c1e580a70769 0x80a053c45901ae)) (q (w 0x71415380bb02c2 0x1b542bf802f0832 0x192c07b80410332 0x15c29d86f900ba) (w 0x5429286630412 0x1e8202bc1eb03fe 0x1b542bf82d30432 0x13c104805710c2)))) (q (q (q (w 0x149432580270086 0x54a013c01500fa 0x1e3a02bc7d90c4e 0x171a03ec0090002) (w 0x43c840bd871a 0xcd40e840d78012 0x34606881d281b3 0xf94232843f0565)) (q (w 0x1b043cc825107fe 0x24000802703fe 0x37e00480010f42 0x20f413f82c90b19) (w 0x9c00480e78d82 0x8c3cc40df81be 0x406f804f0052 0xab40fa40238012))) (q (q (w 0x238438887510986 0x137a014c47708e6 0x13c0a0802910c6 0x205c40c88130f5e) (w 0x140ff8811103e 0x2440a801501be 0x133a014c0090f22 0x11cc1fe8751055a)) (q (w 0x111417340ed83fe 0x62c07684df0896 0xc2437884f3151a 0x8c2cf804f101a) (w 0x207c40b88190f5e 0x1ba435d81ff1022 0x2400a80df09e2 0x243c880290932))))))) (q (q (q (q (q (q (w 0x57418580568053 0xcc0f381e305da 0x5a40a4849d0e8a 0x1ac4292866303fe) (w 0xef435540578a82 0xc7c3e785210e46 0x54c20084130fb2 0x15c24286c30c4e)) (q (w 0x29403a84ed00e6 0x1ba438986b112ea 0x14fc15488e70d76 0x6640ff84f10a82) (w 0x207c40885090052 0x1ebc4098819102e 0x37c02780270012 0xa6011859f002a))) (q (q (w 0x1d4423a84470e21 0xaac10680bf0a12 0x33418784f10e26 0x64428405781ee) (w 0x1ecc422884b1046 0x8c2cf80f700ae 0x54013804f01be 0x7ea00cc0090052)) (q (w 0x57c0ee8b0300fe 0x6429286631172 0x2400087a5002a 0x8e03e80d70412) (w 0x12f42ac80dd0b69 0x91c1ff807f0b9a 0x1e6412b87a51606 0x5411e81ff03ba)))) (q (q (q (w 0x8c00c80090002 0x13b40b883a48047 0x17442ea8507054a 0x91c1ff84f50af6) (w 0x8f412b879903fe 0x25d43c781990f4a 0x64011879f039a 0x8e00a80090002)) (q (w 0x9e0c981e1113d 0x1204096801b0dd5 0x25d44c885250c1a 0x1be4104805d0a7e) (w 0x2d8a00dc25f0a76 0x165c43782990656 0x134c00a83a10962 0xa32014c0190046))) (q (q (w 0x18b40ca86af0376 0x267c2c484e90dfe 0x18343d78817102a 0x1be402e89910a4a) (w 0x25742d740578a76 0x8c29286630032 0x176027820903fe 0xa340ab801b0041)) (q (w 0x82402e805705a2 0x24292860d009e 0x167c2e080190a72 0x6e00a80f70046) (w 0x15d4113845510ad 0x8c00a848b0036 0x14bc014401b800a 0x29ba014c0190036))))) (q (q (q (q (w 0x20f202bc2f5079a 0xeb42f6805700d6 0x6c29784d30052 0x6e00c80090046) (w 0x1724256861d01e5 0xaac03c80390812 0xe7c1af819d060a 0x15b41f280950afa)) (q (w 0x41c06d80f90ad2 0x84360883d0902 0x7fc0028009019a 0x14ec37c899101ee) (w 0x5400d853f12ea 0xf92011c04f0412 0x20f43c880c10222 0x35c004881503fe))) (q (q (w 0x11d404d40298046 0x160c0fb837f0a1e 0x19d41f2818b09ea 0x1e6c0398ca907fe) (w 0x1e6412882570f12 0x8f458180cd0042 0x13c438386770a72 0x6c00c80f703fe)) (q (w 0x240008029002a 0xbc2fa4039809e 0x81c53b8249001e 0x30b40b48149074a) (w 0x1e243cd82ab0d22 0x8f4066802104ae 0xe40cc85250cc6 0x6c0048001009e)))) (q (q (q (w 0x3e014801501ee 0x2e404f83b30015 0x68c0fc80850a52 0x1b040ee80b50b6a) (w 0x122c581807f107a 0x6c01180190012 0x72007c00f002a 0x1140178249055e)) (q (w 0xb540ac820714ee 0x30b40b48149074a 0x1cc155820d0d22 0x1c4c58180cd0042) (w 0x664292866309e2 0x3dc014804f001e 0x3e00a801b0012 0x5842e6818b0b51))) (q (q (w 0xc84465401584c6 0x78453f89350d16 0x7644684cc8037 0x3e00c806d001d) (w 0x16a200cc3a10245 0x24c1bc402382be 0x32c04c40298392 0x284017c00f0dbe)) (q (w 0x1e6441e86c11606 0x24000800f0dbe 0x1b7c65380248073 0x1b7c0b781d5001e) (w 0x96004883d001e 0x16a41ce81a50191 0x12e4258815f08fe 0x19c0bf83db05fa)))))) (q (q (q (q (q (w 0x12f4265802900c2 0x7ac2f8818106b6 0x221c46886b1004a 0x15040d588cf0dd2) (w 0x14cc1b784f10a86 0x1e6c3c4878f09c2 0x191c3ca80090f22 0x960ff879907fe)) (q (w 0x1b7c024801901a1 0x233c21f8005001e 0x2400086470f4a 0x132c610401983fe) (w 0x17c40cc81810a16 0x1824443801903d6 0x191c012846b0a86 0x1e9400787990d82))) (q (q (w 0x1e443cd87890f1e 0x126400480010f2a 0x1e840048b030072 0x2a00cc0090002) (w 0x205c0d08025931a 0x12340eb817f067e 0x204c00786df03fe 0x243c8806500be)) (q (w 0x12c1fe839b095e 0x1b3427d812b0bde 0x3c36f87911022 0xd7c4688305107a) (w 0x841f285431126 0x682014c1ff0012 0x1b7c0eb8025091a 0x96004883d001e)))) (q (q (q (w 0x2bc11685bb0bdd 0x128412c8255097a 0x11ac204848102be 0xc1441e8279004a) (w 0x842a1889307ca 0x1b7c00c81ff0012 0x22dc12c4025801e 0x9e42c740398196)) (q (w 0x2d1a022c00f0dbe 0x33415588910af6 0x20f413c806f008a 0x3c36f80e908d6) (w 0x6401480250012 0xd2c07e8086804b 0x2c057804b0736 0x1b0400786df02ee))) (q (q (w 0x2401083e5060a 0x31d4053402983fe 0x1d840af80fd019a 0xa423581990812) (w 0x1bc36080050016 0xc1400786df107a 0x7fc004802107ca 0x31c0d486d28053)) (q (w 0x1b04017802917ae 0x1b7c004883d04f2 0xa60128019001e 0x1e44408830907e9) (w 0x1e62022c00907ca 0x21a024c77709f6 0x33415584dd01d6 0x12c1fb839b0b16))))) (q (q (q (q (w 0x95405782050bde 0xc1441e827904b2 0x17c2025c33d03fe 0x2fec23585030a0e) (w 0x7240c7819908fe 0xc140378741094e 0x7ac0ff800907ca 0x13c0af804a809f)) (q (w 0xa40228049067a 0x221c4688893004a 0x8418285430c12 0x7fc00483e500de) (w 0x9600c800f0dbe 0x2e1a014c0091605 0x2c5c063800b03aa 0x5bc42681c10072))) (q (q (w 0xf140128005008e 0x2441e82790052 0x11600c800f0dbe 0xf1401481190049) (w 0x1c9c08a40478012 0x2ac005820500a2 0x57c63a825517ae 0x11c23581990e82)) (q (w 0x1b0401480250a56 0x1b7c41e827900de 0x150c4438045001e 0x2e00c8009078a) (w 0x1e64016812703f9 0x1e343d2800b1606 0x6600780090002 0x2a012c0091079)))) (q (q (q (w 0x1e3400c8b0302e6 0x6600780090002 0x1a7c16980370b61 0xc0cb8061038e) (w 0xd3404780c50c2a 0x14942f786b10c96 0x7fc0078009115e 0x1e6401683ff001a)) (q (w 0x1e3c007878d0f4a 0x7fc3ca87910f12 0x24000879d0032 0xe004883d01b6) (w 0x12f41d081df0ce5 0x1e442e6805505ae 0x13c433b800b0a5e 0x2400087a507fe))) (q (q (w 0x6640118b16801b 0x14004846b0742 0x76a011c00b0a5e 0x141c148817908fe) (w 0x20c0d784410dc2 0x8c270822b019a 0x3416a8267005e 0x1e243c787a50a72)) (q (w 0x14bc0ff87910f36 0x149430684f10e26 0x2c0c3cc86c1000a 0x3600580090002) (w 0xe84011817b17d9 0xb442e68055097a 0x1e3c005800d05a6 0xffc007878d0f22)))))))) (q (q (q (q (q (q (q (w 0x43d281ff0f32 0x794329400d8012 0xe94107809103c2 0x61c2d440238afe) (w 0x8c15382d31842 0x664292864b0b9a 0x18ec04886008047 0x15fc1d2806100ce)) (q (w 0xb4413388b31822 0x2f2c0cc802305aa 0x3c3cc83ff001a 0x1e6c3c4878f0f4a) (w 0x192c24c81ff0f22 0x2400087950a4a 0x2441e80030032 0xe0ce803a8003))) (q (q (w 0x7a006c0770015 0x11ac204816b02be 0x1b040108305001a 0x1b7c012827903ae) (w 0x2c0c0ff8001001e 0x66005800907ca 0x19ac0ef805b0941 0x2c23580410902)) (q (w 0x1a00fc00900de 0x1afc0ba8a95148a 0x7c003c00b0002 0xc14397833d06fa) (w 0x20f436080210eee 0x25d4457869b091a 0x192c2a18893039a 0xf9403481ff0a4a)))) (q (q (q (w 0xbea00fc0190012 0xd2c5228ca70146 0x123435f8007152a 0x1b7c41e82790032) (w 0x400486c1001e 0xc2bf40078016 0x11ac48f840901f2 0x16bc3d382ab000e)) (q (w 0x1e443cd878f0016 0x25d4373879d0f2a 0x7fc004801f039a 0x492001c0190002) (w 0x2a5443780ab00a6 0x9e46378c9b0536 0x1b7c004883d0d82 0x2c00184d3001e))) (q (q (w 0x164436f40038002 0x2b4006848b001e 0x436f80290006 0xa0c000c00b001e) (w 0x1e18080008007 0x262422c84f90bb1 0x1b0400082c1027e 0x2d5c3604009800e)) (q (w 0x26004800b8002 0xcf4077400d800e 0x14242f084ed087e 0x204240885d10be) (w 0x3fc1e882050b96 0x14ec37c85430dba 0x1d84439400f8002 0x252c10e401990ba))))) (q (q (q (q (w 0x1fac43288670436 0x1ea00fc4f10e0e 0x644354023826e 0x8e01181048033) (w 0x3dc070800f007e 0xf12007c001031e 0x7fc1f2802106d6 0x63c007801f0032)) (q (w 0x2007c5431126 0x8c00040199532 0x38400c803f0047 0x3e074800d001e) (w 0x7fc1f2836b0041 0x94400f85431126 0x3a4006800f078a 0xadc000400d8162))) (q (q (w 0x7e15f8000801f 0x2012c2bd0001 0x3fc0004029834e 0xbe15c8000805b) (w 0x201dc29f0001 0xa7400040418542 0x11e1608000808b 0x842024c2a30001)) (q (w 0x58c000404b8006 0x14614b8000809f 0x2029c5650001 0x24e4000405781a6) (w 0x176109800080b7 0x202fc00301e9 0x40400040659742 0x1ae497800080cf)))) (q (q (q (w 0x2037c9890001 0x168c00040759186 0x1f600185fe80f3 0x203dc07b0001) (w 0x19bc000407f8386 0x20e1e880008103 0x2026c04d0001 0x45c00040858d0a)) (q (w 0x24e0f88000811f 0x2001c0030ed5 0x17ac0004095826a 0x26e3c980008133) (w 0x204fc13f0001 0x27c066400185ca 0x842d38761067a 0x63c1e280f70d82))) (q (q (w 0x13204fc00d01d2 0x84066802d0902 0x2c1e280f70d82 0x1c4c36e800d013e) (w 0x2e07484f10a86 0x14401681ad0209 0x8a006c0e10102 0x3a40064023820e)) (q (w 0x304400400d8016 0xb403d830501aa 0x1b04581802107ca 0x1b7c0ff804f001a) (w 0x1dec015400d81d2 0xe0c3c2877d0ed2 0x1c00c802315f6 0x98424d402381c2)))))) (q (q (q (q (q (w 0x12406082050152 0x1b04581802d00f6 0x7fc006802304a2 0x2c02980e90dbe) (w 0x23a005c0e90916 0x11406682a50272 0x1b04016806700de 0xf92006c03d04a2)) (q (w 0x944006821706d6 0x150c44980f700ce 0x2c01e802103fe 0xe4049400d81d2) (w 0x3413c80650d9e 0x2c01e883d0d82 0x1f92005c1d903de 0xb4360400d8aee))) (q (q (w 0x20c41378bf08047 0x202440b402b8f42 0xe640a881d0fba 0x92c1f8856101b1) (w 0x20740608169097e 0x13c43838791102a 0x136005853b0c0e 0x50c42388fb01c5)) (q (w 0x38a027c6df0016 0x13c3ce87a50c92 0x19dc4438607009a 0x2c27885430a76) (w 0x102026c6df03fe 0x18f4001404f840a 0x11c0534003836a 0x14641e80050d82)))) (q (q (q (w 0x16a406787d50c81 0x5a42a188870292 0x19e0c7804880cb 0x92c102820b00ca) (w 0x1ebc409816917e2 0x30429d8607102a 0x1be575800a80cb 0x92c0e2820500cd)) (q (w 0x304032814300de 0x150c44386df03fe 0x196005853b0c0e 0xc22d86b5083d) (w 0x724168825f0062 0x5a407181eb038a 0x1e6c3ce87a70f22 0x1b7c27080650f12))) (q (q (w 0x19dc0e688f5078a 0x150c44384f10dd2 0xe005853b0c0e 0x130c125830b002d) (w 0x1af40b487610812 0x2054409881f102e 0x18c193846a802f 0x92c0e4825f0416)) (q (w 0x2cc0378bf1038a 0x30400b81eb0286 0x1ba436f81ff0016 0x150c449888709e2) (w 0x13a00bc53b0c0e 0xcc1014031831e 0x1abc09d80110a1e 0x1942008c3270292))))) (q (q (q (q (w 0xb540c481b11026 0xf92019c5ab0292 0x1cc019404f80d2 0x16ac0ef82e31606) (w 0x1c2019c25d0a72 0x2ec1ec832710ea 0x1e2433f86490492 0x181c2a188930f36)) (q (w 0x5a4204830b0a76 0x1e7c2de879480c7 0x1a60c7807880cb 0x150a037c1690b51) (w 0x2dc4034071934a 0x1be034806e80e7 0x16e007805b05bd 0x2c010804f0b55))) (q (q (w 0x13c037879c809f 0x13e02d86df0016 0x1be4d5820105f1 0xb540ac8ab90065) (w 0x14ec3038bf10496 0x2c060802102d2 0x1e602d86df03fe 0x1e943c18a9501f5)) (q (w 0x1b0402a80250156 0x924057830d0f32 0xb5429d872b0c0e 0x1e743c8816903d2) (w 0x14005805b00f2 0x15602786df03fe 0x207c01980130021 0x204c4cf85db102e)))) (q (q (q (w 0x92c16a818902b2 0x840b48bf100e6 0x14ec30381ff0182 0x18c38d40118016) (w 0x247c3c88169004e 0x1e243cd879d0f3e 0x221c449806f0022 0x2c02780550a86)) (q (w 0x4629c86df03fe 0x10411c806b02b5 0x91c4c988570002 0x2c008801f000e) (w 0x402d80028003 0x4600380208007 0xe001800700a1 0x4e081800f0075))) (q (q (w 0x2c00280030042 0x1400980168067 0xf14032800b0006 0x140ff80010026) (w 0x1b7c00580030066 0x1e9403986008027 0x124c261815d0616 0x10240cd86b30086)) (q (w 0xe40e2824d004e 0x245c0b4802b009a 0x4c00f80070022 0x14ec44388930c0e) (w 0x1b7c00080030a86 0xf82000c00b03fe 0x6fc01d40038236 0x10fc086818d0242))))))) (q (q (q (q (q (q (w 0x154409883ef054a 0x3ac40e88171032 0x4e01180508023 0xc1c089808900bd) (w 0x16cc1fa833d006e 0x1b044088107070e 0x3ac3d781ff000a 0x203455c88190fbe)) (q (w 0x5e2a0869b11ee 0x7e041802f0c3d 0x213c41580970fbd 0xae54d803f026e) (w 0x30404280170015 0x207a00bc1ff0dbe 0x203400987df0022 0x150447b86df0182))) (q (q (w 0x7fc27887130dd2 0x40c00c40118016 0x5c00880070056 0x23dc36f80c1000a) (w 0x46427887130a82 0x1c2008c00b03fe 0x1b045fd802d00d2 0x50c16683c503d6)) (q (w 0x46036800b0022 0x23dc38980850055 0x7fc060854109e2 0x2c36f802d000e) (w 0x200bc0110002 0x5a008c0110046 0x1d2008c01100de 0x174022401784f2)))) (q (q (q (w 0xf4360802d004a 0x4643cf40118022 0x1e843cc87a70de2 0x1e443d081eb0026) (w 0x6600887950016 0x1e7c04d8c6b0091 0x5c367815f0812 0x4008879d04f2)) (q (w 0x191c373802d04a6 0x1b043cc879103fe 0x640058011107a 0x15ec1238aa88033) (w 0x8e43a83b70f4e 0x1e7a015c06d0031 0x5c03b815f0812 0x1e9c0db8056802f))) (q (q (w 0xd3416880130736 0x5c3d283ff0046 0x1e54373802d0002 0x20f436087990f22) (w 0x1c1c2a086b10032 0x44015879d09e2 0x3c16f400183fe 0xffc3d2887504ba)) (q (w 0x7fc3cc80850f4a 0x4400080070f4e 0x2c18280028003 0x20f400f8426800f) (w 0x4e22b80948023 0xe47489910005 0x1b3434e86970cc6 0x2c1f28ab910c6))))) (q (q (q (q (w 0x8440881ff000a 0x1b7c08c81ff0182 0x5e03b83c4800b 0x181c0014005800a) (w 0x2fec18281c90c8a 0x7ac00581ff07ca 0x2bac36f81ff0182 0x46401080050286)) (q (w 0x1572001c0170016 0x1b040088013152a 0x19c0e540058002 0x4e102800b02d2) (w 0x15ec1cd847f0709 0x26441db84b314ce 0x4005888511d2 0x180432b804a802f))) (q (q (w 0x18400940198002 0x30c00b86450032 0x22e41248205011a 0xb41f286e700b2) (w 0x1e443c486c109c2 0x41b7879d02d2 0xffc12b800b0dbe 0x1e640ff800504a2)) (q (w 0x329c00840038006 0x404c80290d32 0xe36080030022 0x16008800101c9) (w 0x402384590b0d 0x2a340c584788027 0x253c37885b307ea 0x7fc1f28ab90612)))) (q (q (q (w 0x13c437486bb1022 0x11ac00283c50a12 0x150c46880cd0b3e 0xc00586c10026) (w 0x8400383e4802f 0x181c0608017000f 0x1b7c29d899111d2 0x584267401783fe)) (q (w 0x2fec03881c90326 0x150c44381430f66 0x9ac0f58871064a 0x167c24c8005078a) (w 0x4c06684f10dd2 0x11ac36080170286 0x1c00586df0006 0x264447486070182))) (q (q (w 0x1e0ff86df0a76 0x21c2009c00101cd 0x1e4400283c50c8e 0x33427886e90f32) (w 0xc23580070026 0x122c02940058016 0x160018001000a 0x1b5c34385830a01)) (q (w 0x27441ac81931836 0x1bbc247847f0276 0x1c1c000800b0932 0x5a41b9400789e2) (w 0x1c24580210266 0x290c19e88cf063a 0xe6c02b8087087e 0x204c40883ff1602)))))) (q (q (q (q (w 0x14128846b0f5e 0x181c0e689750182 0xc005853b11d2 0x1b0401681ff0dbe) (w 0x1e00480cd0002 0x171c4468b2506b1 0x208c0f588710116 0x25d42358001078a)) (q (w 0x13c43748677039a 0x98406680030016 0x211436f800504a2 0x22b436340138f66) (w 0x24402f8341006a 0xf942a188d10fbe 0x5a457580130a5e 0x2fc40af816702c2))) (q (q (w 0x50c13087b3001a 0x41c2358009000e 0x30400282510d82 0x22bc47b853b0c0e) (w 0x7fc36f80030016 0x21c426580bc800f 0x1e241e2866503d6 0xffc2e687910f36)) (q (w 0x13c437481ff0f32 0xc400a400d88d6 0x233c192801d1262 0x6c3a582a50b8a) (w 0x1734000800b005a 0x160c29d88e90c0e 0x272009c3ff09ea 0x234025819b0186)))) (q (q (q (w 0x58449880150492 0x14ec30380010016 0x1e6c00986c0802b 0x33400685390f22) (w 0x1e2412b87990012 0x1b7c0028251000e 0x260ff80030016 0x22e4124808d00f9)) (q (w 0x540048169004e 0x14ec2a18607110e 0x1e443cc825707fe 0x94400387890f36) (w 0x7fc00086df000a 0x16001800b08d6 0x94000807f0015 0x600186c1000a))) (q (w 0x44000800f1179 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h16 h31 h55 h59 h61 h79 h90 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569185 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4060,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1228,Z2230,Z3325⟩,⟨Z402,Z1439,Z2499,Z3635⟩,⟨(R u109 Z663 109),Z1752,(R Z2750 u125 125),Z3848⟩,⟨(R (R Z967 u81 81) u84 84),Z2014,Z2971,Z3957⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4085 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1274,(R Z2275 u112 112),Z3464⟩,⟨(R u65 Z450 65),(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),Z3696⟩,⟨(R Z721 u80 80),(R u34 Z1802 34),Z2782,Z3884⟩,⟨Z1063,(R Z2086 u45 45),Z3085,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4122,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1344,Z2341,Z3536⟩,⟨Z531,Z1536,Z2653,Z3765⟩,⟨(R u16 Z786 16),Z1868,(R Z2880 u55 55),Z3916⟩,⟨Z1135,(R u34 Z2131 34),Z3177,Z4018⟩⟩,⟨⟨⟨Z316,Z4158,Z316,Z316⟩,Z1401,Z2382,Z3578⟩,⟨(R Z613 u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2700,Z3813⟩,⟨Z922,(R u98 Z1937 98),Z2921,Z3937⟩,⟨Z1184,(R Z2196 u59 59),(R u63 Z3265 63),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1248,Z2239,Z3335⟩,⟨Z406,Z1455,Z2525,Z3644⟩,⟨(R u16 Z674 16),Z1765,Z2755,Z3860⟩,⟨(R u18 Z981 18),Z2020,(R Z2991 u26 26),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z172,(R Z4103 u103 103),Z172,Z172⟩,(R u90 (R u82 Z1319 82) 90),(R u109 Z2307 109),Z3488⟩,⟨Z489,Z1503,Z2621,Z3706⟩,⟨(R u16 Z726 16),(R u98 Z1826 98),(R (R Z2804 u86 86) u114 114),Z3896⟩,⟨(R (R Z1070 u81 81) u86 86),Z2094,(R Z3093 u59 59),Z3981⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4136 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1366 u31 31) u59 59),Z2345,Z3542⟩,⟨Z542,(R u90 Z1545 90),Z2664,Z3787⟩,⟨(R u16 Z792 16),(R u109 Z1887 109),Z2895,Z3920⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),(R Z3199 u61 61),Z4023⟩⟩,⟨⟨⟨Z320,Z4162,Z320,Z320⟩,Z1413,(R u63 Z2399 63),Z3586⟩,⟨(R Z617 u80 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨Z935,(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61),Z3941⟩,⟨Z1190,Z2211,(R u63 Z3269 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4070 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1260 u26 26),Z2253,Z3384⟩,⟨(R u1 Z423 1),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3668⟩,⟨Z702,Z1780,Z2763,Z3868⟩,⟨Z1025,Z2031,(R u90 Z2998 90),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4109 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u90 (R u82 Z1328 82) 90),(R u109 Z2317 109),Z3495⟩,⟨Z518,Z1515,(R Z2641 u123 123),Z3722⟩,⟨(R u16 Z778 16),(R u98 Z1836 98),(R u127 Z2841 127),Z3902⟩,⟨(R u18 Z1077 18),Z2106,Z3112,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z275,(R Z4140 u112 112),Z275,Z275⟩,Z1381,(R u109 Z2361 109),Z3547⟩,⟨Z554,(R u16 Z1618 16),Z2673,Z3793⟩,⟨(R u16 Z797 16),(R u34 Z1906 34),(R Z2906 u128 128),Z3925⟩,⟨Z1162,(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128),Z4029⟩⟩,⟨⟨⟨(R (R Z348 u79 79) u103 103),Z4166,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u90 Z1423 90),Z2446,Z3596⟩,⟨Z632,(R u34 Z1723 34),Z2727,Z3830⟩,⟨Z940,Z1955,(R (R Z2959 u123 123) u125 125),Z3946⟩,⟨Z1200,(R Z2219 u123 123),(R u63 Z3273 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4075,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u90 Z1267 90),Z2265,Z3445⟩,⟨(R u65 Z443 65),Z1490,Z2594,Z3684⟩,⟨Z717,(R (R Z1794 u97 97) u103 103),Z2776,Z3880⟩,⟨Z1038,(R (R Z2058 u103 103) u112 112),(R u90 Z3007 90),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4113 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u90 (R u82 Z1334 82) 90),(R (R u109 Z2326 109) u125 125),Z3503⟩,⟨Z525,Z1529,(R Z2645 u123 123),Z3756⟩,⟨(R u16 Z782 16),(R u98 Z1841 98),Z2859,Z3912⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),(R (R Z3120 u123 123) u128 128),Z4009⟩⟩,⟨⟨⟨Z308,Z4154,Z308,Z308⟩,(R (R Z1392 u95 95) u123 123),(R u109 Z2365 109),Z3572⟩,⟨(R Z564 u79 79),Z1643,Z2690,Z3801⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R Z2910 u128 128),(R Z3931 u112 112)⟩,⟨(R Z1179 u95 95),Z2179,(R Z3228 u125 125),Z4033⟩⟩,⟨⟨Z385,Z1430,(R u16 Z2454 16),Z3619⟩,⟨(R u109 Z651 109),(R u98 Z1739 98),Z2736,Z3837⟩,⟨Z962,(R Z1983 u55 55),(R (R Z2964 u123 123) u125 125),(R Z3952 u112 112)⟩,⟨Z1208,Z2224,Z3319,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4061,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1234 u84 84) u86 86),Z2231,Z3327⟩,⟨(R Z403 u80 80),Z1447,Z2511,Z3637⟩,⟨(R u109 Z664 109),Z1754,(R Z2751 u125 125),Z3849⟩,⟨(R u18 Z971 18),Z2016,Z2977,Z3958⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1277,(R u109 Z2303 109),Z3465⟩,⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3697⟩,⟨Z722,(R u34 Z1810 34),Z2787,Z3885⟩,⟨Z1064,(R Z2089 u45 45),Z3087,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4123,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1355,Z2342,Z3538⟩,⟨Z532,(R u90 Z1538 90),Z2654,Z3773⟩,⟨(R u16 Z787 16),(R Z1874 u45 45),(R Z2881 u55 55),Z3917⟩,⟨Z1141,(R u34 Z2134 34),Z3194,Z4019⟩⟩,⟨⟨⟨Z317,Z4159,Z317,Z317⟩,Z1403,(R u63 Z2388 63),Z3579⟩,⟨(R Z614 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2706,Z3816⟩,⟨Z924,(R u98 Z1938 98),Z2922,Z3938⟩,⟨Z1186,Z2197,(R u63 Z3266 63),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4065,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1251,Z2240,Z3337⟩,⟨(R u1 Z417 1),Z1464,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3649⟩,⟨(R u16 Z675 16),Z1766,Z2757,Z3861⟩,⟨(R u18 Z983 18),Z2021,Z2992,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z185,(R (R Z4105 u103 103) u112 112),Z185,Z185⟩,(R u90 (R u82 Z1322 82) 90),(R u109 Z2311 109),Z3489⟩,⟨(R u90 Z497 90),Z1504,Z2623,Z3716⟩,⟨(R u16 Z729 16),(R u98 Z1827 98),(R (R Z2805 u86 86) u114 114),(R Z3897 u79 79)⟩,⟨(R (R Z1071 u81 81) u86 86),(R u109 Z2096 109),(R Z3094 u59 59),Z3983⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4137 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1367 u31 31) u59 59),Z2348,Z3543⟩,⟨Z546,(R Z1550 u86 86),Z2665,Z3789⟩,⟨(R u16 Z793 16),(R u109 Z1898 109),Z2897,Z3922⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),(R Z3200 u61 61),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z322,Z4163,Z322,Z322⟩,(R Z1415 u26 26),(R u63 Z2401 63),Z3589⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),Z3827⟩,⟨Z936,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3943⟩,⟨Z1191,Z2214,(R u63 Z3270 63),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4071,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u90 Z1262 90),Z2257,Z3424⟩,⟨(R u1 Z424 1),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3670⟩,⟨Z705,Z1781,Z2767,Z3873⟩,⟨Z1027,Z2037,(R u90 Z3001 90),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4110 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u90 (R u82 Z1329 82) 90),(R u109 Z2320 109),Z3496⟩,⟨Z519,Z1516,(R Z2642 u123 123),Z3724⟩,⟨(R u16 Z779 16),(R u98 Z1837 98),(R u127 Z2843 127),Z3903⟩,⟨(R u18 Z1081 18),(R u109 Z2109 109),Z3117,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z288,Z4141,Z288,Z288⟩,(R Z1388 u95 95),(R u109 Z2362 109),Z3553⟩,⟨Z558,(R u16 Z1620 16),Z2678,Z3794⟩,⟨(R u16 Z798 16),(R u34 Z1910 34),(R Z2907 u128 128),Z3926⟩,⟨Z1168,(R u98 Z2163 98),(R (R Z3225 u125 125) u128 128),Z4030⟩⟩,⟨⟨⟨Z353,Z4167,Z353,Z353⟩,(R u90 Z1424 90),(R u16 Z2448 16),Z3604⟩,⟨(R Z640 u45 45),(R u34 (R Z1729 u2 2) 34),Z2729,Z3831⟩,⟨Z941,Z1959,(R (R Z2960 u123 123) u125 125),Z3947⟩,⟨Z1202,(R Z2221 u123 123),(R u63 Z3274 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4076,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u90 Z1268 90),Z2269,Z3446⟩,⟨(R u65 Z446 65),(R (R Z1495 u95 95) u125 125),Z2597,Z3686⟩,⟨(R Z718 u80 80),(R (R Z1795 u97 97) u103 103),Z2778,Z3881⟩,⟨Z1039,Z2064,(R u90 Z3010 90),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4115 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u90 Z1337 90),(R (R u109 Z2327 109) u125 125),Z3505⟩,⟨Z528,Z1530,(R Z2646 u123 123),Z3758⟩,⟨(R u16 Z783 16),Z1850,Z2870,Z3913⟩,⟨(R u18 Z1094 18),(R u34 Z2122 34),(R Z3121 u123 123),Z4011⟩⟩,⟨⟨⟨Z310,Z4155,Z310,Z310⟩,(R (R Z1393 u95 95) u123 123),Z2374,Z3574⟩,⟨Z565,(R (R Z1653 u80 80) u95 95),(R (R Z2696 u84 84) u114 114),Z3803⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),(R Z2911 u128 128),Z3934⟩,⟨(R Z1180 u95 95),(R Z2191 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4034⟩⟩,⟨⟨Z391,(R u90 Z1432 90),(R u16 Z2455 16),Z3620⟩,⟨Z652,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2738,Z3839⟩,⟨Z963,(R Z1984 u55 55),Z2965,Z3953⟩,⟨Z1216,Z2226,Z3321,(R Z4056 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1235,Z2233,Z3328⟩,⟨(R Z404 u80 80),Z1452,Z2512,Z3639⟩,⟨(R Z665 u79 79),Z1763,(R Z2752 u125 125),Z3854⟩,⟨(R u18 Z972 18),Z2017,(R Z2989 u26 26),Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1287 u81 81),(R u109 Z2304 109),Z3467⟩,⟨Z455,Z1500,(R (R Z2619 u55 55) u59 59),Z3703⟩,⟨(R Z723 u80 80),(R u34 Z1811 34),Z2793,Z3886⟩,⟨Z1065,(R u109 Z2091 109),Z3091,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4133 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1363 u31 31) u59 59),Z2343,Z3539⟩,⟨Z533,(R u90 Z1539 90),Z2655,Z3774⟩,⟨(R u16 Z789 16),(R Z1877 u45 45),(R Z2883 u55 55),Z3918⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3196,Z4020⟩⟩,⟨⟨⟨Z318,Z4160,Z318,Z318⟩,Z1404,(R u63 Z2390 63),Z3582⟩,⟨Z615,(R (R Z1658 u80 80) u128 128),Z2710,Z3817⟩,⟨Z926,(R u98 Z1942 98),Z2932,Z3939⟩,⟨Z1187,Z2198,(R u63 Z3267 63),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4067 u103 103),Z88,Z88⟩,Z1254,Z2242,Z3339⟩,⟨(R u1 Z420 1),(R (R Z1469 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3661⟩,⟨Z681,Z1769,Z2761,Z3863⟩,⟨(R u18 Z985 18),Z2025,Z2994,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z194,(R Z4106 u103 103),Z194,Z194⟩,(R u90 (R u82 Z1323 82) 90),(R u109 Z2313 109),Z3491⟩,⟨Z498,Z1509,Z2624,Z3719⟩,⟨Z735,(R u98 Z1828 98),(R u127 Z2834 127),Z3900⟩,⟨(R (R Z1072 u81 81) u86 86),(R u109 Z2102 109),(R Z3096 u59 59),Z3985⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4138 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1369,(R Z2351 u45 45),Z3545⟩,⟨Z547,Z1606,Z2670,Z3791⟩,⟨(R u16 Z795 16),(R (R Z1901 u97 97) u103 103),Z2898,Z3923⟩,⟨Z1156,(R u98 Z2154 98),(R Z3201 u61 61),Z4026⟩⟩,⟨⟨⟨Z329,Z4164,Z329,Z329⟩,(R Z1420 u26 26),(R u63 Z2402 63),Z3591⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3828⟩,⟨Z937,(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z3944⟩,⟨Z1192,(R Z2217 u123 123),(R u63 Z3271 63),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4073,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u90 Z1264 90),Z2258,Z3427⟩,⟨(R u1 Z426 1),Z1478,(R u34 (R u18 Z2560 18) 34),Z3680⟩,⟨Z714,Z1782,Z2768,Z3874⟩,⟨Z1032,Z2053,Z3003,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4111 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u90 (R u82 Z1331 82) 90),(R (R u109 Z2323 109) u125 125),Z3498⟩,⟨Z522,(R Z1521 u26 26),Z2643,Z3745⟩,⟨(R u16 Z780 16),(R u98 Z1839 98),(R u127 Z2847 127),(R Z3906 u103 103)⟩,⟨(R u18 Z1083 18),(R Z2114 u97 97),(R (R Z3118 u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4145,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R (R Z1389 u95 95) u123 123),(R u109 Z2363 109),Z3559⟩,⟨(R Z559 u79 79),(R u16 Z1623 16),Z2679,Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1911 34),Z2908,(R Z3928 u103 103)⟩,⟨(R Z1176 u95 95),Z2170,(R (R Z3226 u125 125) u128 128),Z4031⟩⟩,⟨⟨(R u16 Z361 16),Z1426,(R u16 Z2450 16),Z3613⟩,⟨(R Z643 u45 45),(R u98 Z1735 98),Z2730,Z3832⟩,⟨Z960,(R Z1979 u55 55),(R (R Z2961 u123 123) u125 125),(R Z3949 u103 103)⟩,⟨Z1203,(R Z2222 u123 123),Z3317,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4077,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u90 Z1271 90),(R Z2270 u112 112),Z3447⟩,⟨(R u65 Z447 65),(R (R Z1496 u95 95) u125 125),Z2598,Z3688⟩,⟨(R Z719 u80 80),Z1799,Z2779,Z3882⟩,⟨Z1043,Z2067,(R Z3012 u114 114),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4120,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1341,(R (R u109 Z2328 109) u125 125),Z3517⟩,⟨Z529,(R u90 Z1532 90),Z2647,Z3762⟩,⟨(R u16 Z784 16),Z1852,Z2871,Z3914⟩,⟨Z1129,(R u34 Z2125 34),(R (R Z3122 u123 123) u128 128),Z4015⟩⟩,⟨⟨⟨Z314,Z4156,Z314,Z314⟩,Z1394,Z2375,Z3575⟩,⟨(R u16 Z571 16),(R (R Z1654 u95 95) u128 128),(R (R Z2697 u84 84) u114 114),Z3806⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z1932 98),Z2912,Z3935⟩,⟨(R Z1181 u95 95),(R Z2193 u59 59),(R u127 Z3260 127),Z4035⟩⟩,⟨⟨(R Z400 u80 80),(R u90 Z1433 90),Z2456,Z3632⟩,⟨(R u109 Z653 109),Z1746,(R Z2747 u125 125),Z3841⟩,⟨(R (R Z964 u81 81) u84 84),Z2011,Z2966,Z3955⟩,⟨Z1217,Z2228,Z3323,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1247,Z2235,Z3333⟩,⟨(R Z405 u80 80),Z1453,Z2513,Z3641⟩,⟨Z671,Z1764,Z2753,Z3858⟩,⟨(R u18 Z974 18),Z2019,(R Z2990 u26 26),Z3960⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4097,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u90 (R u82 Z1316 82) 90),(R u109 Z2306 109),Z3473⟩,⟨Z486,Z1502,(R (R Z2620 u55 55) u59 59),Z3704⟩,⟨(R u16 Z725 16),(R u34 Z1813 34),(R (R Z2802 u86 86) u114 114),Z3895⟩,⟨Z1069,Z2093,(R Z3092 u59 59),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4135 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1364 u31 31) u59 59),Z2344,Z3540⟩,⟨Z541,Z1542,Z2656,Z3784⟩,⟨(R u16 Z790 16),(R u109 Z1886 109),(R Z2884 u55 55),(R Z3919 u79 79)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),(R Z3198 u61 61),(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z319,Z4161,Z319,Z319⟩,Z1412,(R u63 Z2392 63),Z3585⟩,⟨(R Z616 u80 80),(R u34 (R u1 Z1663 1) 34),Z2719,Z3823⟩,⟨Z934,(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),(R Z3940 u79 79)⟩,⟨Z1189,Z2205,(R u63 Z3268 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4068,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1259 u26 26),Z2252,Z3341⟩,⟨(R u1 Z421 1),(R (R Z1470 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3665⟩,⟨(R u16 Z687 16),Z1770,Z2762,Z3866⟩,⟨Z1023,Z2028,(R u90 Z2995 90),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4108 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u90 (R u82 Z1325 82) 90),(R u109 Z2315 109),Z3493⟩,⟨Z512,Z1510,Z2633,Z3721⟩,⟨(R Z750 u31 31),(R u98 Z1829 98),(R u127 Z2837 127),Z3901⟩,⟨(R (R Z1074 u81 81) u86 86),(R u109 Z2103 109),Z3111,Z3987⟩⟩,⟨⟨⟨Z244,(R Z4139 u112 112),Z244,Z244⟩,Z1370,(R Z2354 u45 45),Z3546⟩,⟨Z548,Z1617,Z2671,Z3792⟩,⟨(R u16 Z796 16),Z1905,Z2901,Z3924⟩,⟨Z1161,(R u98 Z2157 98),Z3223,Z4028⟩⟩,⟨⟨⟨Z332,Z4165,Z332,Z332⟩,(R u90 Z1421 90),(R u127 (R u109 Z2420 109) 127),Z3594⟩,⟨Z630,(R u34 Z1719 34),(R (R Z2726 u55 55) u61 61),Z3829⟩,⟨Z938,(R u98 Z1950 98),Z2947,Z3945⟩,⟨Z1197,Z2218,(R u63 Z3272 63),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4074,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u90 Z1265 90),Z2259,Z3441⟩,⟨(R u65 Z434 65),Z1481,(R u34 (R u18 Z2561 18) 34),Z3683⟩,⟨Z715,Z1792,Z2773,Z3875⟩,⟨Z1037,Z2056,(R u90 Z3004 90),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4112 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u90 (R u82 Z1332 82) 90),(R (R u109 Z2325 109) u125 125),Z3500⟩,⟨Z524,(R u90 Z1527 90),(R Z2644 u123 123),Z3749⟩,⟨(R u16 Z781 16),(R u98 Z1840 98),(R u127 Z2850 127),(R Z3909 u112 112)⟩,⟨(R u18 Z1087 18),Z2117,(R (R Z3119 u123 123) u128 128),Z4007⟩⟩,⟨⟨⟨Z300,Z4153,Z300,Z300⟩,(R (R Z1390 u95 95) u123 123),(R u109 Z2364 109),Z3560⟩,⟨(R Z560 u79 79),(R Z1628 u31 31),Z2681,Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),(R Z2909 u128 128),Z3929⟩,⟨(R Z1177 u95 95),Z2174,(R (R Z3227 u125 125) u128 128),Z4032⟩⟩,⟨⟨Z382,Z1427,(R u16 Z2453 16),Z3614⟩,⟨Z650,(R u98 Z1736 98),Z2733,Z3835⟩,⟨Z961,(R Z1982 u55 55),(R Z2963 u125 125),Z3950⟩,⟨Z1205,Z2223,Z3318,(R Z4053 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1273,(R Z2271 u112 112),Z3462⟩,⟨(R u65 Z449 65),(R (R Z1497 u95 95) u125 125),Z2610,Z3690⟩,⟨(R Z720 u80 80),(R u34 Z1800 34),Z2781,Z3883⟩,⟨Z1048,Z2080,Z3071,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4121,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1343,Z2329,Z3524⟩,⟨Z530,(R u90 Z1533 90),Z2652,Z3763⟩,⟨(R u16 Z785 16),Z1855,Z2872,Z3915⟩,⟨Z1130,(R u34 Z2128 34),(R Z3123 u128 128),Z4017⟩⟩,⟨⟨⟨Z315,Z4157,Z315,Z315⟩,Z1399,(R Z2381 u112 112),Z3577⟩,⟨(R Z612 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2699 u84 84) u114 114),Z3808⟩,⟨Z917,(R u98 Z1936 98),Z2920,Z3936⟩,⟨Z1182,(R Z2195 u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4036⟩⟩,⟨⟨(R Z401 u80 80),(R u90 Z1436 90),Z2488,Z3633⟩,⟨(R u109 Z654 109),Z1751,(R Z2748 u125 125),Z3847⟩,⟨(R (R Z966 u81 81) u84 84),Z2013,Z2968,Z3956⟩,⟨Z1218,Z2229,Z3324,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
